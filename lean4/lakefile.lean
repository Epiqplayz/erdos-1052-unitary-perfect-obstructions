import Lake
open Lake DSL

package «omega1052» where
  version := v!"0.1.0"

@[default_target]
lean_lib «Omega1052» where
  roots := #[`Omega1052]
