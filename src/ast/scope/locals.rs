//! The variables of the body that is being analyzed.

use std::collections::HashMap;

use crate::str::Identifier;
use crate::types::ResolvedType;

/// Variables in one block, with read-only access to its enclosing blocks.
#[derive(Default)]
pub(super) struct Locals<'a> {
    variables: HashMap<Identifier, ResolvedType>,
    parent: Option<&'a Locals<'a>>,
}

impl Locals<'_> {
    pub(super) fn child(&self) -> Locals<'_> {
        Locals {
            variables: HashMap::new(),
            parent: Some(self),
        }
    }

    pub(super) fn insert(&mut self, identifier: Identifier, ty: ResolvedType) {
        self.variables.insert(identifier, ty);
    }

    pub(super) fn get(&self, identifier: &Identifier) -> Option<&ResolvedType> {
        std::iter::successors(Some(self), |frame| frame.parent)
            .find_map(|frame| frame.variables.get(identifier))
    }
}

#[test]
fn shadowing_is_local_to_a_block_and_its_children() {
    use crate::types::TypeConstructible;

    let x = Identifier::from_str_unchecked("x");
    let mut outer = Locals::default();
    outer.insert(x.clone(), ResolvedType::u8());
    let mut inner = outer.child();
    inner.insert(x.clone(), ResolvedType::boolean());
    assert_eq!(inner.child().get(&x), Some(&ResolvedType::boolean()));
    assert_eq!(outer.child().get(&x), Some(&ResolvedType::u8()));
}
