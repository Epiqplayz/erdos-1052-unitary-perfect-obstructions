import Lake
open Lake DSL

package "erdos1052" where
  version := v!"0.1.0"
  keywords := #["number theory", "unitary perfect numbers", "erdos 1052"]
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]

require "leanprover-community" / "mathlib"

@[default_target]
lean_lib «Erdos1052» where
