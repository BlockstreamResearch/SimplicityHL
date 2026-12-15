use crate::parse;
use crate::types::{ResolvedType, TypeConstructible};

use super::super::recovery::Failure;
use super::super::scope::Scope;
use super::super::{Assignment, Expression, Statement};
use super::AbstractSyntaxTree;

impl Statement {
    pub(super) fn analyze(from: &parse::Statement, scope: &mut Scope) -> Result<Self, Failure> {
        match from {
            parse::Statement::Assignment(assignment) => {
                Assignment::analyze(assignment, scope).map(Self::Assignment)
            }
            parse::Statement::Expression(expression) => {
                Expression::analyze(expression, &ResolvedType::unit(), scope).map(Self::Expression)
            }
        }
    }
}

impl Assignment {
    fn analyze(from: &parse::Assignment, scope: &mut Scope) -> Result<Self, Failure> {
        let ty_expr = scope.resolve_or_never(from.ty(), from);
        let expression = Expression::analyze(from.expression(), &ty_expr, scope);

        // The declared type tells what the pattern binds even if the expression failed,
        // so later statements see the same variables as on success.
        let pattern_matches = match from.pattern().is_of_type(&ty_expr) {
            Ok(typed_variables) => {
                for (identifier, ty) in typed_variables {
                    scope.insert_variable(identifier, ty);
                }
                true
            }
            Err(error) => {
                scope.report(error.with_span(*from.as_ref()));
                for identifier in from.pattern().identifiers() {
                    scope.insert_variable(identifier.clone(), ResolvedType::never());
                }
                false
            }
        };

        match expression? {
            expression if pattern_matches => Ok(Self {
                pattern: from.pattern().clone(),
                expression,
                span: *from.as_ref(),
            }),
            _ => Err(Failure::Reported),
        }
    }
}
