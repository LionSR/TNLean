/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Unitary.Basic
public import TNLean.QCA.LocalAlgebra.IntervalCoordinates
public import TNLean.QCA.QuasiLocal.QuasiLocal

/-!
# Finite-chain conjugation by a matrix product unitary

This file isolates the finite-size expression
\(U^{(N)} A_L U^{(N)\dagger}\) that occurs before the stabilization limit in
`eq:appendix-1`.  A periodic MPU matrix is reindexed from the cyclic sites
`Fin N` to an integer interval of length `N`; a local observable is extended to
that interval by tensoring with the identity and then conjugated by the
reindexed unitary.

No stabilization, propagation bound, translation covariance, quasi-local
automorphism, or QCA is asserted here.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188,
  equation `eq:appendix-1`, lines 2300--2306.
-/

@[expose] public section

open scoped Matrix

namespace SpinChain

open SpinSystem

/-- The periodic matrix-product operator \(U^{(N)}\), reindexed to the
configuration basis of the chosen finite integer interval.

Source: arXiv:1703.09188, equation `eq:appendix-1`, lines 2300--2306. -/
noncomputable def finiteChainMPOMatrix {d D : ℕ} (U : MPOTensor d D)
    (N : ℕ) (a : ℤ) : LocalAlgebra (Fin d) (finiteChainRegion a N) :=
  CStarMatrix.ofMatrixStarAlgEquiv
    (Matrix.reindex (finiteChainConfigEquiv (Fin d) N a) (finiteChainConfigEquiv (Fin d) N a)
      (MPOTensor.mpo U N))

/-- For the paper's explicit convention `N > 1`, the reindexed finite-chain
operator \(U^{(N)}\) is unitary.

Source: arXiv:1703.09188, equations `UisUnitary` and `eq:appendix-1`,
lines 327--335 and 2300--2306. -/
noncomputable def finiteChainMPUUnitary {d D : ℕ} {U : MPOTensor d D}
    (hU : MPOTensor.IsMPU U) {N : ℕ} (hN : 1 < N) (a : ℤ) :
    unitary (LocalAlgebra (Fin d) (finiteChainRegion a N)) := by
  let e := finiteChainConfigEquiv (Fin d) N a
  let M := Matrix.reindex e e (MPOTensor.mpo U N)
  have hM : M ∈ Matrix.unitaryGroup (Config (Fin d) (finiteChainRegion a N)) ℂ :=
    Matrix.reindex_mem_unitaryGroup e (MPOTensor.mpo U N) (hU.mpo_mem_unitaryGroup hN)
  refine ⟨finiteChainMPOMatrix U N a, ?_⟩
  change star M * M = 1 ∧ M * star M = 1
  exact ⟨Matrix.mem_unitaryGroup_iff'.mp hM, Matrix.mem_unitaryGroup_iff.mp hM⟩

/-- Conjugation by the finite-chain MPU unitary, in the source order
\(A\mapsto U^{(N)} A U^{(N)\dagger}\).

Source: arXiv:1703.09188, equation `eq:appendix-1`, lines 2300--2306. -/
noncomputable def finiteChainConjugation {d D : ℕ} {U : MPOTensor d D}
    (hU : MPOTensor.IsMPU U) {N : ℕ} (hN : 1 < N) (a : ℤ) :
    LocalAlgebra (Fin d) (finiteChainRegion a N) ≃⋆ₐ[ℂ]
      LocalAlgebra (Fin d) (finiteChainRegion a N) :=
  Unitary.conjStarAlgAut ℂ _ (finiteChainMPUUnitary hU hN a)

/-- Finite-chain conjugation has the pointwise formula
\(U^{(N)} A U^{(N)\dagger}\), with the factors in the order used in
`eq:appendix-1`.

Source: arXiv:1703.09188, equation `eq:appendix-1`, lines 2300--2306. -/
@[simp]
lemma finiteChainConjugation_apply {d D : ℕ} {U : MPOTensor d D}
    (hU : MPOTensor.IsMPU U) {N : ℕ} (hN : 1 < N) (a : ℤ)
    (A : LocalAlgebra (Fin d) (finiteChainRegion a N)) :
    finiteChainConjugation hU hN a A =
      finiteChainMPOMatrix U N a * A * star (finiteChainMPOMatrix U N a) :=
  rfl

/-- Include an observable `A` supported on `Λ` into the chosen finite interval,
apply the finite-chain conjugation \(U^{(N)} A_L U^{(N)\dagger}\), and regard the
result as an algebraic local observable.

Source: arXiv:1703.09188, equation `eq:appendix-1`, lines 2300--2306. -/
noncomputable def finiteChainLocalObservable {d D : ℕ} {U : MPOTensor d D}
    (hU : MPOTensor.IsMPU U) {N : ℕ} (hN : 1 < N) (a : ℤ) {Λ : Finset ℤ}
    (hΛ : Λ ⊆ finiteChainRegion a N) :
    LocalAlgebra (Fin d) Λ →⋆ₐ[ℂ] AlgebraicLocalAlgebra (Fin d) :=
  (localObservable (Fin d) (finiteChainRegion a N)).comp
    ((finiteChainConjugation hU hN a).toStarAlgHom.comp
      (localInclusion (X := fun _ : ℤ ↦ Fin d) hΛ))

/-- The local-observable map is exactly the finite-`N` term
\(U^{(N)} A_L U^{(N)\dagger}\) from `eq:appendix-1`.

Source: arXiv:1703.09188, equation `eq:appendix-1`, lines 2300--2306. -/
@[simp]
lemma finiteChainLocalObservable_apply {d D : ℕ} {U : MPOTensor d D}
    (hU : MPOTensor.IsMPU U) {N : ℕ} (hN : 1 < N) (a : ℤ) {Λ : Finset ℤ}
    (hΛ : Λ ⊆ finiteChainRegion a N) (A : LocalAlgebra (Fin d) Λ) :
    finiteChainLocalObservable hU hN a hΛ A =
      localObservable (Fin d) (finiteChainRegion a N)
        (finiteChainMPOMatrix U N a * localInclusion hΛ A *
          star (finiteChainMPOMatrix U N a)) :=
  rfl


/-- Conjugating a nested local inclusion is the same actual finite-chain
map as including directly into that chain. Source: arXiv:1703.09188,
Appendix identity-tensor inclusions in lines 2292--2306. -/
theorem finiteChainLocalObservable_localInclusion {d D : ℕ} {U : MPOTensor d D}
    (hU : MPOTensor.IsMPU U) {N : ℕ} (hN : 1 < N) (a : ℤ) {Λ Γ : Finset ℤ}
    (hΛΓ : Λ ⊆ Γ) (hΓ : Γ ⊆ finiteChainRegion a N) (A : LocalAlgebra (Fin d) Λ) :
    finiteChainLocalObservable hU hN a hΓ (localInclusion hΛΓ A) =
      finiteChainLocalObservable hU hN a (hΛΓ.trans hΓ) A := by
  have h := localInclusion_localInclusion hΛΓ hΓ A
  exact congrArg (fun X ↦ localObservable (Fin d) (finiteChainRegion a N)
    (finiteChainConjugation hU hN a X)) h


/-- In consecutive coordinates, the actual finite-chain matrix is the
original periodic MPO, independently of the integer anchor.
Source: arXiv:1703.09188, eq:appendix-1, lines 2300--2306. -/
theorem intervalCoordinates_finiteChainMPOMatrix {d D : ℕ}
    (U : MPOTensor d D) (N : ℕ) (a : ℤ) :
    intervalCoordinates (Fin d) a N (finiteChainMPOMatrix U N a) = MPOTensor.mpo U N := by
  classical
  ext row col
  change MPOTensor.mpo U N
    ((finiteChainConfigEquiv (Fin d) N a).symm (finiteChainConfigEquiv (Fin d) N a row))
    ((finiteChainConfigEquiv (Fin d) N a).symm (finiteChainConfigEquiv (Fin d) N a col)) = _
  simp only [Equiv.symm_apply_apply]

/-- Actual finite-chain unitary conjugation in consecutive coordinates.
The periodic matrix and its ordering do not depend on the interval anchor.
Source: arXiv:1703.09188, eq:appendix-1, lines 2300--2306. -/
theorem intervalCoordinates_finiteChainConjugation {d D : ℕ} {U : MPOTensor d D}
    (hU : MPOTensor.IsMPU U) {N : ℕ} (hN : 1 < N) (a : ℤ)
    (A : LocalAlgebra (Fin d) (finiteChainRegion a N)) :
    intervalCoordinates (Fin d) a N (finiteChainConjugation hU hN a A) =
      MPOTensor.mpo U N * intervalCoordinates (Fin d) a N A * (MPOTensor.mpo U N)ᴴ := by
  rw [finiteChainConjugation_apply, map_mul, map_mul, map_star,
    intervalCoordinates_finiteChainMPOMatrix, Matrix.star_eq_conjTranspose]

end SpinChain
