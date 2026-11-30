import Lake
open Lake DSL
package noFallbackAudit
lean_lib GuardedPooling
lean_lib NoSearchRefuter
lean_lib Fixtures
lean_lib NoFallbackOneInThree
@[default_target]
lean_exe noFallbackCheck where
  root := `Main
