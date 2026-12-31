import Lake
open Lake DSL

package «lean-locke» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.1"

@[default_target]
lean_lib «AmalgamationNim» where
  -- Roots: AmalgamationNim.lean and AmalgamationNim/*.lean
