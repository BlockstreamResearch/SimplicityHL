//! What the unbound imports wait for.
//!
//! An import points to the name it waits for.
//! A name points to every import that would bind it.

use std::collections::{HashMap, HashSet, VecDeque};
use std::ops::Range;

use crate::parse::Visibility;

use super::components::Components;
use super::imports::ImportId;
use super::modules::{ModuleId, Slot};

enum Node<'a> {
    Slot(Slot<'a>),
    /// An import that is not `needed` is already bound in the other namespace.
    Import {
        id: ImportId,
        needed: bool,
    },
}

/// A module outside the module of a slot can only use the public bindings of that slot.
/// So a slot has two nodes, one for its public bindings and one for all of them.
#[derive(Default)]
pub(super) struct WaitGraph<'a> {
    nodes: Vec<Node<'a>>,
    edges: Vec<Vec<usize>>,
    slot_nodes: HashMap<(Slot<'a>, Visibility), usize>,
}

impl<'a> WaitGraph<'a> {
    fn add(&mut self, node: Node<'a>) -> usize {
        self.nodes.push(node);
        self.edges.push(Vec::new());
        self.nodes.len() - 1
    }

    /// The node for the public bindings of `slot`, or for all of them if `part` is private.
    pub(super) fn slot(&mut self, slot: Slot<'a>, part: Visibility) -> usize {
        if let Some(&node) = self.slot_nodes.get(&(slot, part)) {
            return node;
        }
        let node = self.add(Node::Slot(slot));
        self.slot_nodes.insert((slot, part), node);
        if part == Visibility::Private {
            let public = self.slot(slot, Visibility::Public);
            self.edges[node].push(public);
        }
        node
    }

    /// Add an import that waits for `part` of `source`.
    pub(super) fn add_import(
        &mut self,
        id: ImportId,
        needed: bool,
        source: Slot<'a>,
        part: Visibility,
    ) -> usize {
        let import = self.add(Node::Import { id, needed });
        let source = self.slot(source, part);
        self.edges[import].push(source);
        import
    }

    /// Record that `import` would bind `local`.
    pub(super) fn add_binder(&mut self, local: Slot<'a>, visibility: Visibility, import: usize) {
        let local = self.slot(local, visibility);
        self.edges[local].push(import);
    }

    pub(super) fn nodes(&self) -> Range<usize> {
        0..self.nodes.len()
    }

    pub(super) fn edges(&self) -> &[Vec<usize>] {
        &self.edges
    }

    /// The import at `node`, unless it is already bound in the other namespace.
    pub(super) fn needed_import(&self, node: usize) -> Option<ImportId> {
        match self.nodes[node] {
            Node::Import { id, needed: true } => Some(id),
            Node::Import { needed: false, .. } | Node::Slot(_) => None,
        }
    }

    pub(super) fn slot_at(&self, node: usize) -> Option<Slot<'a>> {
        match self.nodes[node] {
            Node::Slot(slot) => Some(slot),
            Node::Import { .. } => None,
        }
    }

    /// The slot at `node` without its namespace.
    fn name(&self, node: usize) -> Option<(ModuleId, &'a str)> {
        let slot = self.slot_at(node)?;
        Some((slot.module, slot.name))
    }

    /// Whether `members` contains two different names, whatever their namespace.
    pub(super) fn has_many_names(&self, members: &[usize]) -> bool {
        let mut names = members.iter().filter_map(|&node| self.name(node));
        let first = names.next();
        names.any(|name| Some(name) != first)
    }

    /// Mark `sources` and every node that depends on one of them.
    pub(super) fn dependents(&self, sources: impl Iterator<Item = usize>) -> Vec<bool> {
        let mut reversed = vec![Vec::new(); self.nodes.len()];
        for (node, targets) in self.edges.iter().enumerate() {
            for &target in targets {
                reversed[target].push(node);
            }
        }

        let mut marked = vec![false; self.nodes.len()];
        let mut stack: Vec<_> = sources.collect();
        while let Some(node) = stack.pop() {
            if !std::mem::replace(&mut marked[node], true) {
                stack.extend(&reversed[node]);
            }
        }
        marked
    }

    /// Find a shortest cycle through two or more names of the component `members`.
    ///
    /// It starts at the name that the first import of the component waits for.
    /// Imports that are needed and not `silent` come first.
    /// Returns the last import on the cycle and the names along it, with the first one repeated.
    pub(super) fn shortest_cycle(
        &self,
        components: &Components,
        members: &[usize],
        silent: &HashSet<ImportId>,
    ) -> (ImportId, Vec<(ModuleId, &'a str)>) {
        let imports = members.iter().filter_map(|&node| match self.nodes[node] {
            Node::Import { id, needed } => Some((!needed, silent.contains(&id), node)),
            Node::Slot(_) => None,
        });
        let (_, _, first_import) = imports.min().expect("only an import connects two names");
        let start = self.edges[first_import][0];

        // The two nodes of a slot can form a loop that never leaves its name.
        // So each state records whether the path has reached another name since `start`.
        let mut came_from = HashMap::new();
        let mut queue = VecDeque::from([(start, false)]);
        while !came_from.contains_key(&(start, true)) {
            let from @ (node, has_left) = queue.pop_front().expect("the component has a cycle");
            for &next in &self.edges[node] {
                // An import leads on to the one slot that it waits for.
                let (next, import) = match self.nodes[next] {
                    Node::Slot(_) => (next, None),
                    Node::Import { id, .. } => (self.edges[next][0], Some(id)),
                };
                let state = (next, has_left || self.name(next) != self.name(start));
                let is_inside = components.of(next) == components.of(start);
                if is_inside && state != (start, false) && !came_from.contains_key(&state) {
                    came_from.insert(state, (from, import));
                    queue.push_back(state);
                }
            }
        }

        // Walk back from the end of the cycle to its start.
        let mut state = (start, true);
        let mut last_import = None;
        let mut names = Vec::from_iter(self.name(start));
        while let Some(&(from, import)) = came_from.get(&state) {
            last_import = last_import.or(import);
            names.extend(self.name(from.0));
            state = from;
        }
        names.reverse();
        // Both nodes of a slot have the same name.
        names.dedup();
        (
            last_import.expect("only an import connects two names"),
            names,
        )
    }
}
