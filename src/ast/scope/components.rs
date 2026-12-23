//! Strongly connected components of a directed graph.

/// Marks a node that was not reached from the roots.
const UNVISITED: usize = usize::MAX;

/// The strongly connected components that are reachable from a set of roots.
pub(super) struct Components {
    /// The component of each node, or [`UNVISITED`].
    of: Vec<usize>,
    /// The reached nodes grouped by component, dependencies first.
    order: Vec<usize>,
}

/// A node on the current search path, with the next of its edges to follow.
struct Frame {
    node: usize,
    next_edge: usize,
}

impl Components {
    /// Tarjan's algorithm without recursion, in time linear in the reachable part of the graph.
    pub(super) fn from_roots(edges: &[Vec<usize>], roots: impl IntoIterator<Item = usize>) -> Self {
        let node_count = edges.len();
        let mut of = vec![UNVISITED; node_count];
        let mut order = Vec::new();
        let mut component_count = 0;

        let mut index = vec![UNVISITED; node_count];
        let mut low = vec![0; node_count];
        let mut next_index = 0;
        // The visited nodes whose component is not complete yet.
        let mut stack = Vec::new();
        let mut on_stack = vec![false; node_count];
        let mut frames = Vec::new();

        for root in roots {
            if index[root] != UNVISITED {
                continue;
            }
            frames.push(Frame {
                node: root,
                next_edge: 0,
            });
            while let Some(frame) = frames.last_mut() {
                let node = frame.node;
                if index[node] == UNVISITED {
                    index[node] = next_index;
                    low[node] = next_index;
                    next_index += 1;
                    stack.push(node);
                    on_stack[node] = true;
                }

                if let Some(&next) = edges[node].get(frame.next_edge) {
                    frame.next_edge += 1;
                    if on_stack[next] {
                        low[node] = low[node].min(index[next]);
                    }
                    if index[next] == UNVISITED {
                        frames.push(Frame {
                            node: next,
                            next_edge: 0,
                        });
                    }
                    continue;
                }

                frames.pop();
                if let Some(parent) = frames.last() {
                    low[parent.node] = low[parent.node].min(low[node]);
                }
                // `node` was visited before the rest of its component, which is above it.
                if low[node] == index[node] {
                    while on_stack[node] {
                        let member = stack.pop().expect("`node` is on the stack");
                        on_stack[member] = false;
                        of[member] = component_count;
                        order.push(member);
                    }
                    component_count += 1;
                }
            }
        }
        Self { of, order }
    }

    /// The component of a node that was reached from the roots.
    pub(super) fn of(&self, node: usize) -> usize {
        self.of[node]
    }

    /// The nodes of each component, dependencies first.
    pub(super) fn groups(&self) -> impl Iterator<Item = &[usize]> {
        self.order.chunk_by(|&a, &b| self.of[a] == self.of[b])
    }
}

#[cfg(test)]
mod tests {
    use super::{Components, UNVISITED};

    #[test]
    fn from_roots_orders_reachable_components_and_skips_unreachable() {
        let edges = vec![vec![1], vec![2], vec![1], vec![0], vec![], vec![5]];
        let c = Components::from_roots(&edges, [3, 5]);
        assert_eq!(c.groups().count(), 4);
        assert_eq!(c.groups().flatten().count(), 5);
        assert_eq!(c.of(1), c.of(2));
        assert_eq!(c.of(4), UNVISITED);
        assert!(c.of(1) < c.of(0) && c.of(0) < c.of(3) && c.of(5) != UNVISITED);
    }
}
