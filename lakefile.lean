import Lake
open Lake DSL

package «pvsnp-lean» where
  version := v!"0.1.0"

lean_lib GuardedPooling

@[default_target]
lean_exe «guarded-pooling» where
  root := `Main
