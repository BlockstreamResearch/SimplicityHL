//! Compiler adapter for external jet families with the standard Simplicity intrinsics.

use simplicity::jet::{Core, Jet};

use crate::ast::JetHinter;
use crate::jet::JetHL;

/// Use an external family's own resolver for `jet::name` calls, including any
/// application aliases. Every successful lookup returns the same Rust jet type
/// `J`, as required by the Bit Machine's execution environment.
///
/// The family must retain the standard `verify` jet for compiler-generated
/// assertions. The SHA256 context jets used by `raw_hash` are optional.
/// A resolver can expose private jets to the library compiler. Executing them
/// requires a matching jet environment and decoder in the consuming runtime.
///
/// ```
/// use simplicityhl::ast::FamilyJetHinter;
/// use simplicityhl::simplicity::jet::{Bitcoin, Jet};
/// let hinter = FamilyJetHinter::new(|name| Bitcoin::parse(name).ok()).unwrap();
/// ```
#[derive(Debug, Clone)]
pub struct FamilyJetHinter<J> {
    resolve: fn(&str) -> Option<J>,
    verify: J,
}

// Source-level aliases can have application semantics. Only use a named jet
// as a compiler intrinsic when it has the upstream identity and arrow.
fn intrinsic<J: JetHL>(resolve: fn(&str) -> Option<J>, standard: Core) -> Option<J> {
    let candidate = resolve(&standard.to_string())?;
    (candidate.cmr() == standard.cmr()
        && candidate.source_ty().tmr() == standard.source_ty().tmr()
        && candidate.target_ty().tmr() == standard.target_ty().tmr())
    .then_some(candidate)
}

impl<J: JetHL> FamilyJetHinter<J> {
    /// Returns `None` if the resolver lacks the standard `verify` intrinsic.
    pub fn new(resolve: fn(&str) -> Option<J>) -> Option<Self> {
        Some(Self {
            resolve,
            verify: intrinsic(resolve, Core::Verify)?,
        })
    }
}

macro_rules! sha_intrinsic {
    ($method:ident, $standard:ident) => {
        fn $method(&self) -> Option<Box<dyn JetHL>> {
            intrinsic(self.resolve, Core::$standard).map(|j| Box::new(j) as Box<dyn JetHL>)
        }
    };
}

impl<J: JetHL + Clone> JetHinter for FamilyJetHinter<J> {
    fn parse_jet(&self, name: &str) -> Option<Box<dyn JetHL>> {
        (self.resolve)(name).map(|j| Box::new(j) as Box<dyn JetHL>)
    }

    fn construct_verify(&self) -> Box<dyn JetHL> {
        JetHL::clone_box(&self.verify)
    }

    fn conjure(&self, jet: &dyn Jet) -> Option<Box<dyn JetHL>> {
        jet.as_any().downcast_ref::<J>().map(JetHL::clone_box)
    }

    fn clone_box(&self) -> Box<dyn JetHinter> {
        Box::new(self.clone())
    }

    sha_intrinsic!(construct_sha_256_ctx_8_init, Sha256Ctx8Init);
    sha_intrinsic!(construct_sha_256_ctx_8_add_1, Sha256Ctx8Add1);
    sha_intrinsic!(construct_sha_256_ctx_8_add_2, Sha256Ctx8Add2);
    sha_intrinsic!(construct_sha_256_ctx_8_add_4, Sha256Ctx8Add4);
    sha_intrinsic!(construct_sha_256_ctx_8_add_8, Sha256Ctx8Add8);
    sha_intrinsic!(construct_sha_256_ctx_8_add_16, Sha256Ctx8Add16);
    sha_intrinsic!(construct_sha_256_ctx_8_add_32, Sha256Ctx8Add32);
    sha_intrinsic!(construct_sha_256_ctx_8_finalize, Sha256Ctx8Finalize);
}
