import Lake
open Lake DSL
package noFallbackAudit
lean_lib GuardedPooling
lean_lib NoSearchRefuter
lean_lib Inputs
lean_lib NoFallbackOneInThree
@[default_target]
lean_exe noFallbackCheck where
  root := `Main
