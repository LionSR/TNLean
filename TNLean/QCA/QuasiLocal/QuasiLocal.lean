/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.QCA.LocalAlgebra.LocalAlgebra
public import TNLean.QCA.QuasiLocal.SiteQuasiLocal

/-!
# The local and quasi-local algebras of a one-dimensional spin chain

Short names for `SpinSystem.AlgebraicLocalAlgebra`, `SpinSystem.QuasiLocalAlgebra` and their
canonical maps when every site of `ℤ` carries the same alphabet `α`. Their properties are the
theorems of `SpinSystem`, proved in `SiteQuasiLocal.lean` and `SiteQuasiLocalCommutant.lean` for an
arbitrary family of finite alphabets.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2285--2300.
* Schumacher--Werner, quant-ph/0405174, Definition 1.
-/

@[expose] public section

namespace SpinChain

/-- The algebraic local algebra of a spin chain.
Source: arXiv:1703.09188, Appendix, lines 2292--2296. -/
abbrev AlgebraicLocalAlgebra (α : Type*) [Fintype α] [DecidableEq α] :=
  SpinSystem.AlgebraicLocalAlgebra (fun _ : ℤ ↦ α)

/-- Canonical inclusion of the local algebra on `Λ` into `AlgebraicLocalAlgebra α`.
Source: arXiv:1703.09188, Appendix, lines 2292--2295. -/
noncomputable abbrev localObservable (α : Type*) [Fintype α] [DecidableEq α] (Λ : Finset ℤ) :
    LocalAlgebra α Λ →⋆ₐ[ℂ] AlgebraicLocalAlgebra α :=
  SpinSystem.localObservable (fun _ : ℤ ↦ α) Λ

/-- The quasi-local observable algebra is the operator-norm completion of `AlgebraicLocalAlgebra α`.
Source: arXiv:1703.09188, Appendix, lines 2292--2300. -/
abbrev QuasiLocalAlgebra (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :=
  SpinSystem.QuasiLocalAlgebra (fun _ : ℤ ↦ α)

/-- Canonical dense embedding `AlgebraicLocalAlgebra α →⋆ₐ[ℂ] QuasiLocalAlgebra α`.
Source: arXiv:1703.09188, Appendix, lines 2296--2300. -/
noncomputable abbrev algebraicToQuasiLocal (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    AlgebraicLocalAlgebra α →⋆ₐ[ℂ] QuasiLocalAlgebra α :=
  SpinSystem.algebraicToQuasiLocal (fun _ : ℤ ↦ α)

/-- Canonical map from `LocalAlgebra α Λ` into `QuasiLocalAlgebra α`.
Source: arXiv:1703.09188, Appendix, lines 2285--2300. -/
noncomputable abbrev quasiLocalObservable (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (Λ : Finset ℤ) : LocalAlgebra α Λ →⋆ₐ[ℂ] QuasiLocalAlgebra α :=
  SpinSystem.quasiLocalObservable (fun _ : ℤ ↦ α) Λ

/-- Canonical star-algebra homomorphism from ordinary finite-region matrices into
`QuasiLocalAlgebra α`. Sources: arXiv:1703.09188, lines 2292--2298; GNVW, lines 1251--1274. -/
noncomputable abbrev matrixToQuasiLocalObservable (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (Λ : Finset ℤ) :
    Matrix (Config α Λ) (Config α Λ) ℂ →⋆ₐ[ℂ] QuasiLocalAlgebra α :=
  SpinSystem.matrixToQuasiLocalObservable (fun _ : ℤ ↦ α) Λ

end SpinChain
