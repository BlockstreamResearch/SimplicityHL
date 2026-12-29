use std::fmt;

use crate::ast::{BitcoinJetHinter, CoreJetHinter, ElementsJetHinter, JetHinter};

/// The chain a program is compiled for, named as `simc --target` names it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[cfg_attr(
    feature = "serde",
    derive(serde::Serialize, serde::Deserialize),
    serde(rename_all = "lowercase")
)]
pub enum Target {
    #[default]
    Elements,
    Bitcoin,
    /// Only the jets every chain has.
    Core,
}

impl fmt::Display for Target {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

impl Target {
    /// Every target. Add a new variant here too, or `simc --target` rejects it.
    pub const ALL: [Self; 3] = [Self::Elements, Self::Bitcoin, Self::Core];

    pub const fn name(self) -> &'static str {
        match self {
            Target::Elements => "elements",
            Target::Bitcoin => "bitcoin",
            Target::Core => "core",
        }
    }

    /// Constructs the jet hinter for this compilation target.
    pub fn jet_hinter(self) -> Box<dyn JetHinter> {
        match self {
            Target::Elements => Box::new(ElementsJetHinter::new()),
            Target::Bitcoin => Box::new(BitcoinJetHinter::new()),
            Target::Core => Box::new(CoreJetHinter::new()),
        }
    }
}

#[cfg(all(test, feature = "serde"))]
mod tests {
    use super::*;

    #[test]
    fn serde_uses_the_same_names() {
        for target in Target::ALL {
            let json = format!("\"{target}\"");
            assert_eq!(serde_json::to_string(&target).unwrap(), json);
            assert_eq!(serde_json::from_str::<Target>(&json).unwrap(), target);
        }
    }
}
