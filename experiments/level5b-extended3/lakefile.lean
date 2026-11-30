import Lake
open Lake DSL

/-! Level 5B Extended3 commands, running the Level 5B Extended2 solver from the
repository root, unchanged. -/
package noFallbackAudit

require «pvsnp-lean» from "../.."

lean_lib Inputs
lean_lib Extended3

@[default_target]
lean_exe noFallbackCheck where
  root := `NoFallbackCheck
