import Lake
open Lake DSL

package «sun-franel» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.1"

@[default_target]
lean_lib «SunFranel» where
  globs := #[.submodules `SunFranel]
