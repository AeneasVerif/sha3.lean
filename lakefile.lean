import Lake
open Lake DSL

-- Important: mathlib imports std4 and quote4: we mustn't add a `require std4` line
require aeneas from git
  "https://github.com/AeneasVerif/aeneas" @ "main" / "backends/lean"

package sha3 {}

@[default_target] lean_lib Sha3 {}

lean_lib Test where
  extraDepTargets := #[`Sha3]

lean_exe TestExec where
  srcDir := "Sha3/Test"
  root := `Main

lean_exe Cli where
  srcDir := "Sha3"
  root := `Cli
