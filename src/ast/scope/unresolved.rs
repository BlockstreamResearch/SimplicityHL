//! Explains the imports that stay unbound after every possible import is resolved.
//!
//! Each error is reported once, where it starts.
//! An import that depends on a failed name stays silent.
//! An import that depends on itself through another name is part of a cycle.
//! Any other import waits for a name that nothing binds, so that name is missing.

use std::collections::HashSet;

use crate::error::Error;
use crate::parse::{self, Visibility};
use crate::str::ModuleName;

use super::components::Components;
use super::imports::{resolve_root, ImportId, ImportItem, ItemStatus, PathState, UseEntry};
use super::modules::{Def, ModuleId, ModuleTree, Namespace, Slot};
use super::wait_graph::WaitGraph;

#[derive(Default)]
pub(super) struct Report<'a> {
    /// Each error with the `use` that it belongs to, in source order.
    pub(super) errors: Vec<(&'a parse::UseDecl, Error)>,
    /// The names that one of `errors` left unbound, directly or through other imports.
    pub(super) failed: Vec<Slot<'a>>,
    /// The types and functions that only privacy kept from being imported under a name.
    pub(super) denied: Vec<(Slot<'a>, Def)>,
}

pub(super) fn explain<'a>(tree: &ModuleTree, uses: &[UseEntry<'a>]) -> Report<'a> {
    if uses.iter().all(UseEntry::is_bound) {
        return Report::default();
    }

    let mut errors = direct_errors(uses);
    let build = build_graph(tree, uses);
    let graph = &build.graph;

    // An import that waits for a failed name in one namespace stays silent in both.
    let depends_on_failed = graph.dependents(build.failed.iter().copied());
    let silent: HashSet<ImportId> = graph
        .nodes()
        .filter(|&node| depends_on_failed[node])
        .filter_map(|node| graph.needed_import(node))
        .collect();
    // The import at a node if it is needed and still lacks an error.
    let unexplained = |node| graph.needed_import(node).filter(|id| !silent.contains(id));
    let roots = graph.nodes().filter(|&node| unexplained(node).is_some());
    let components = Components::from_roots(graph.edges(), roots);

    let mut explained = vec![false; graph.nodes().len()];
    let mut reported_cycles = HashSet::new();
    let mut reported_missing = HashSet::new();
    // Dependencies come first, so an error is reported in the component where it starts.
    for members in components.groups() {
        let mut dependencies = members.iter().flat_map(|&node| &graph.edges()[node]);
        let mut is_explained = dependencies.any(|&next| explained[next]);

        if !is_explained && graph.has_many_names(members) {
            is_explained = true;
            let (id, cycle) = graph.shortest_cycle(&components, members, &silent);
            // Both namespaces can have the same cycle, which is reported once.
            // Duplicate modules share a path, so the printed names cannot tell cycles apart.
            if reported_cycles.insert(cycle.clone()) {
                let qualify = |(module, name)| tree.qualified(module, name);
                let names = cycle.into_iter().map(qualify).collect();
                errors.push((id, Error::ImportCycle { names }));
            }
        }

        if !is_explained {
            for id in members.iter().filter_map(|&node| unexplained(node)) {
                is_explained = true;
                if reported_missing.insert(id) {
                    errors.push((id, missing_name(&uses[id.use_index], id.item_index)));
                }
            }
        }

        for &node in members {
            explained[node] = is_explained;
        }
    }

    let reported = graph.nodes().filter(|&node| explained[node]);
    let is_failed = graph.dependents(build.failed.iter().copied().chain(reported));

    errors.sort_by_key(|&(id, _)| id);
    Report {
        errors: errors
            .into_iter()
            .map(|(id, error)| (uses[id.use_index].decl, error))
            .collect(),
        failed: graph
            .nodes()
            .filter(|&node| is_failed[node])
            .filter_map(|node| graph.slot_at(node))
            .collect(),
        denied: build.denied,
    }
}

/// The errors that the imports ran into themselves.
/// An error in the path belongs to the first item.
fn direct_errors(uses: &[UseEntry<'_>]) -> Vec<(ImportId, Error)> {
    let mut errors = Vec::new();
    for (use_index, entry) in uses.iter().enumerate() {
        let mut report = |item_index, error| {
            let id = ImportId {
                use_index,
                item_index,
            };
            errors.push((id, error));
        };
        match &entry.path {
            PathState::Walking { .. } => {}
            PathState::Private(name) => report(0, Error::ModuleIsPrivate { name: name.clone() }),
            PathState::Invalid(error) => report(0, error.clone()),
            PathState::Resolved(_) => {
                for (item_index, item) in entry.items.iter().enumerate() {
                    match &item.status {
                        ItemStatus::Pending | ItemStatus::Bound => {}
                        ItemStatus::Denied(error) => report(item_index, error.clone()),
                        ItemStatus::AliasesMain => report(item_index, Error::MainCannotBeAlias),
                    }
                }
            }
        }
    }
    errors
}

/// The error of an import that waits for a name that nothing binds.
fn missing_name(entry: &UseEntry<'_>, item_index: usize) -> Error {
    if let PathState::Walking { segment, .. } = entry.path {
        let name = ModuleName::from_ident(&entry.decl.path().segments()[segment]);
        return Error::ModuleNotFound { name };
    }
    let name = entry.items[item_index].source.to_string();
    Error::UnresolvedItem { name }
}

#[derive(Default)]
struct GraphBuild<'a> {
    graph: WaitGraph<'a>,
    /// The nodes of the names that a direct error left unbound.
    failed: Vec<usize>,
    /// See [`Report::denied`].
    denied: Vec<(Slot<'a>, Def)>,
}

fn build_graph<'a>(tree: &ModuleTree, uses: &[UseEntry<'a>]) -> GraphBuild<'a> {
    let mut build = GraphBuild::default();
    for (use_index, entry) in uses.iter().enumerate() {
        let visibility = *entry.decl.visibility();
        if let PathState::Walking { current, segment } = entry.path {
            // Every item of this `use` waits for the same path segment.
            let id = ImportId {
                use_index,
                item_index: 0,
            };
            let source = entry.segment_slot(current, segment);
            let part = visible_part(tree, entry.importer, source);
            let import = build.graph.add_import(id, true, source, part);
            for (_, item) in entry.named_items() {
                for namespace in Namespace::ALL {
                    let local = entry.local_slot(item, namespace);
                    build.graph.add_binder(local, visibility, import);
                }
            }
            continue;
        }

        let target = target_ignoring_privacy(tree, entry);
        for (item_index, item) in entry.named_items() {
            let id = ImportId {
                use_index,
                item_index,
            };
            for namespace in Namespace::ALL {
                let local = entry.local_slot(item, namespace);
                match outcome(tree, entry, target, item, namespace) {
                    Outcome::Bound => {}
                    Outcome::Failed => {
                        build.failed.push(build.graph.slot(local, visibility));
                        // Only privacy fails an import whose target binds the name.
                        let source = target.map(|target| item.source_slot(target, namespace));
                        let binding = source.and_then(|source| tree.binding(source));
                        match binding.map(|binding| binding.def) {
                            Some(def @ (Def::Type(_) | Def::Function(_))) => {
                                build.denied.push((local, def));
                            }
                            // No body uses a module, and it could take the name of a denied type.
                            Some(Def::Module(_)) | None => {}
                        }
                    }
                    Outcome::Waiting { source, needed } => {
                        // Once the other namespace is bound, a `pub use` skips a private binding.
                        let part = match (visibility, needed) {
                            (Visibility::Public, false) => Visibility::Public,
                            _ => visible_part(tree, entry.importer, source),
                        };
                        let import = build.graph.add_import(id, needed, source, part);
                        build.graph.add_binder(local, visibility, import);
                    }
                }
            }
        }
    }
    // The load error already explains every missing name in an unloaded module.
    for node in build.graph.nodes() {
        let Some(slot) = build.graph.slot_at(node) else {
            continue;
        };
        if tree.is_unloaded(slot.module) {
            build.failed.push(node);
        }
    }
    build
}

/// The part of `slot` that `importer` can use, as in [`WaitGraph::slot`].
fn visible_part(tree: &ModuleTree, importer: ModuleId, slot: Slot<'_>) -> Visibility {
    if tree.is_descendant(importer, slot.module) {
        return Visibility::Private;
    }
    Visibility::Public
}

/// The module that a finished path leads to when privacy is ignored.
fn target_ignoring_privacy(tree: &ModuleTree, entry: &UseEntry<'_>) -> Option<ModuleId> {
    match entry.path {
        PathState::Resolved(target) => Some(target),
        PathState::Private(_) => {
            let root = resolve_root(tree, entry.importer, entry.decl.path().root()).ok()?;
            let mut segments = 0..entry.decl.path().segments().len();
            segments.try_fold(root, |module, segment| {
                match tree.binding(entry.segment_slot(module, segment))?.def {
                    Def::Module(next) => Some(next),
                    Def::Type(_) | Def::Function(_) => None,
                }
            })
        }
        PathState::Walking { .. } | PathState::Invalid(_) => None,
    }
}

/// What became of an imported name in one namespace.
enum Outcome<'a> {
    Bound,
    /// The import has an error of its own, which left the name unbound.
    Failed,
    /// The target does not bind `source`.
    /// The import needs it only if the other namespace is unbound too.
    Waiting {
        source: Slot<'a>,
        needed: bool,
    },
}

fn outcome<'a>(
    tree: &ModuleTree,
    entry: &UseEntry<'a>,
    target: Option<ModuleId>,
    item: &ImportItem<'a>,
    namespace: Namespace,
) -> Outcome<'a> {
    let Some(target) = target else {
        return Outcome::Failed;
    };
    let source = item.source_slot(target, namespace);
    let is_bound = tree.binding(source).is_some();
    let other = item.source_slot(target, namespace.other());
    let needed = !is_bound && tree.binding(other).is_none();
    let is_denied =
        matches!(entry.path, PathState::Private(_)) || matches!(item.status, ItemStatus::Denied(_));

    // If the target binds neither namespace, a denied path fails in both.
    if is_denied && (is_bound || needed) {
        return Outcome::Failed;
    }
    if is_bound {
        return Outcome::Bound;
    }
    Outcome::Waiting { source, needed }
}
