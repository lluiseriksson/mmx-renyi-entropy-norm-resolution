import Lake
open Lake DSL

package «MMXRefutation» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «MMXRefutation» where
  roots := #[`MMXRefutation]

lean_lib «AuditAxioms» where
  roots := #[`AuditAxioms]
