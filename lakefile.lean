import Lake
open Lake DSL

package Teorema3968DirectoGauss where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib Teorema3968DirectoGauss

lean_lib Teorema3968DirectoGaussVerificado
