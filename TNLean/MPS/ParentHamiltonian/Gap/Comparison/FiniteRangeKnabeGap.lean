/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
import TNLean.MPS.ParentHamiltonian.Gap.Comparison.CyclicWindowOpenHamiltonian
import QICLean.Spectral.Gap.EuclideanFiberwiseGap
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.ManyBody.Hamiltonian.Martingale.AbstractCriterion
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import QICLean.Algebra.Hermitian.ProjectionMatrixRange
import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.Spectral.Gap.EigenvalueGap

/-!
# Finite-range Knabe gap for MPS parent Hamiltonians

A gap of the open-chain parent Hamiltonian on the \(m + R - 1\) sites occupied by \(m\)
consecutive range-\(R\) interactions supplies the local quadratic-form input in the cyclic
finite-range Knabe inequality.  The resulting periodic gap is

\(\delta = (m\gamma - (R - 1)^2)/(m - R + 1)\).

If the open-chain Hamiltonians have a common gap \(\gamma>0\), choosing \(m\) with
\((R-1)^2<m\gamma\) gives a positive periodic gap for all \(N\ge2m\), and the minimum with
the positive gaps at the finitely many shorter lengths gives one for all rings.

## References

* Knabe, J. Stat. Phys. 52, 627 (1988).
* Pérez-García et al., arXiv:quant-ph/0608197, lines 1460--1500.
* Cirac--Perez-García--Schuch--Verstraete, arXiv:2011.12127,
  lines 2184--2188 and 2194--2197.

The arbitrary finite-range coefficient is the TNLean derivation recorded in
`docs/paper-gaps/knabe88_finite_range_coefficient.tex`.
-/

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- A gap of the Hamiltonians of the parent interaction on all sufficiently large rings extends
to all rings by taking the minimum with finitely many positive bounds. The gap is stated above
the kernel: every eigenvalue is `0` or at least the gap. -/
theorem hamiltonian_parentRingInteraction_gap_of_eventual_gap (A : MPTensor α (Fin D)) (R M : ℕ)
    {δ : ℝ} (hδ : 0 < δ)
    (hGap : ∀ (N : ℕ) [NeZero N], M ≤ N → ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentRingInteraction A R N).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentRingInteraction A R N).hamiltonian) μ →
        μ = 0 ∨ (γ : ℂ) ≤ μ :=
  Nat.exists_pos_forall_of_eventually
    (P := fun N γ ↦ ∀ [NeZero N], ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentRingInteraction A R N).hamiltonian) μ → μ = 0 ∨ (γ : ℂ) ≤ μ)
    (fun _ _ _ hγδ h _ ↦ ManyBody.forall_hasEigenvalue_mono hγδ h)
    (fun N ↦ by
      by_cases hN : N = 0
      · exact ⟨1, one_pos, fun {hN'} ↦ absurd hN hN'.out⟩
      · have : NeZero N := ⟨hN⟩
        obtain ⟨η, hη, h⟩ := ManyBody.exists_pos_forall_hasEigenvalue
          (posSemidef_hamiltonian_parentRingInteraction A R N)
        exact ⟨η, hη, h⟩) hδ fun N hN _ ↦ hGap N hN

/-- A gap of the open-chain parent Hamiltonian on the active sites of a
Knabe window gives the finite-range gap of the Hamiltonians of the parent interaction on the
rings. Each gap is stated above the kernel: every eigenvalue is `0` or at least the gap.

Here \(m\) counts local terms, so the active open volume is exactly
\(W = m + R - 1\).  The hypotheses \(R \leq m\) and \(2m \leq N\) imply \(W \leq N\).
The coefficient is the finite-range cyclic Knabe coefficient derived in
`docs/paper-gaps/knabe88_finite_range_coefficient.tex`. -/
theorem hamiltonian_parentRingInteraction_gap_of_hamiltonian_parentChainInteraction_gap
    (A : MPTensor α (Fin D)) {R m : ℕ} (hR : 1 ≤ R) (hmR : R ≤ m)
    {γ : ℝ} (hnum : ((R : ℝ) - 1) ^ 2 < (m : ℝ) * γ)
    (hOpenGap : ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentChainInteraction A R (m + R - 1)).hamiltonian) μ →
        μ = 0 ∨ (γ : ℂ) ≤ μ) :
    let δ : ℝ := ((m : ℝ) * γ - ((R : ℝ) - 1) ^ 2) /
      ((m : ℝ) - (R : ℝ) + 1)
    0 < δ ∧ ∀ (N : ℕ) (hN : 2 * m ≤ N), haveI : NeZero N := ⟨by omega⟩;
      ∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin (parentRingInteraction A R N).hamiltonian) μ →
          μ = 0 ∨ (δ : ℂ) ≤ μ := by
  classical
  dsimp only
  have hm : 0 < m := by omega
  have hγ : 0 < γ := by
    have hsq : 0 ≤ ((R : ℝ) - 1) ^ 2 := sq_nonneg _
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hden : 0 < (m : ℝ) - (R : ℝ) + 1 := by exact_mod_cast (by omega : 0 < m - R + 1)
  have hδ : 0 < ((m : ℝ) * γ - ((R : ℝ) - 1) ^ 2) /
      ((m : ℝ) - (R : ℝ) + 1) := div_pos (sub_pos.mpr hnum) hden
  refine ⟨hδ, ?_⟩
  intro N hN
  have : NeZero N := ⟨by omega⟩
  have hWN : m + R - 1 ≤ N := by omega
  have hPSD := posSemidef_hamiltonian_parentRingInteraction A R N
  let P : ZMod N → EuclideanSpace ℂ (Fin N → α) →ₗ[ℂ] EuclideanSpace ℂ (Fin N → α) := fun s ↦
    Matrix.toEuclideanLin ((parentRingInteraction A R N).term ((ZMod.finEquiv N).symm s))
  have hProj (s : ZMod N) : (P s).IsSymmetricProjection :=
    isSymmetricProjection_toEuclideanLin_parentRingInteraction_term A R _
  have hWindowGap (s : ZMod N) (x : EuclideanSpace ℂ (Fin N → α)) :
      γ * (⟪ProjectionGeometry.cyclicWindowSum P m s x, x⟫_ℂ).re ≤
      (⟪ProjectionGeometry.cyclicWindowSum P m s x,
        ProjectionGeometry.cyclicWindowSum P m s x⟫_ℂ).re := by
    let U := cyclicActiveBlockConfigLinearIsometryEquiv (α := α) (m + R - 1) hWN
      ((ZMod.finEquiv N).symm s)
    -- Caching this instance is load-bearing: without it, synthesizing
    -- `ContinuousSMul ℂ` on this Euclidean space times out in the statements below.
    let : T2Space (EuclideanSpace ℂ (Fin (m + R - 1) → α)) := inferInstance
    let G : EuclideanSpace ℂ (Fin (m + R - 1) → α) →L[ℂ] EuclideanSpace ℂ (Fin (m + R - 1) → α) :=
      LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (parentChainInteraction A R (m + R - 1)).hamiltonian)
    have hFiber :=
      LinearMap.IsPositive.quadraticForm_sq_ge_rightFiberwiseMap_of_forall_hasEigenvalue
        (S := (Fin (N - (m + R - 1)) → α)) G
        (Matrix.isPositive_toEuclideanLin_iff.mpr
          (posSemidef_hamiltonian_parentChainInteraction A R (m + R - 1))) hγ.le hOpenGap
    have hApply : U (ProjectionGeometry.cyclicWindowSum P m s x) =
        ContinuousLinearMap.rightFiberwiseMap (S := (Fin (N - (m + R - 1)) → α)) G (U x) := by
      rw [ManyBody.Interaction.cyclicWindowSum_toEuclideanLin_translationInvariant_term _ hR hWN]
      exact cyclicActiveBlock_toEuclideanLin_translationInvariant_term_apply hWN _ _ x
    have h := hFiber (U x)
    rwa [← hApply, U.inner_map_map, U.inner_map_map] at h
  refine FrustrationFree.forall_hasEigenvalue_of_martingale_of_finiteDimensional hδ
    (Matrix.isPositive_toEuclideanLin_iff.mpr hPSD) fun x ↦ ?_
  have hx := ProjectionGeometry.quadraticForm_sum_projections_of_cyclic_knabe P hProj hN hR hmR
    (fun e heR heN s y ↦ by
      have h := congrArg (fun M ↦ Matrix.toEuclideanLin M y)
        (ManyBody.Interaction.commute_translationInvariant_term_finEquiv_symm_add_of_le
          (LinearMap.toMatrix' (parentInteraction A R))
          (LinearMap.toMatrix' (parentInteraction A R)) heR heN s).eq
      simpa only [P, Matrix.toEuclideanLin_mul, LinearMap.comp_apply] using h)
    (γ := γ) rfl hnum hWindowGap x
  rwa [ManyBody.Interaction.sum_toEuclideanLin_translationInvariant_term_finEquiv_symm] at hx

/-- **A comparison window.** If the open-chain parent Hamiltonians of range \(R\) have a common
gap \(\gamma>0\), some window of \(m\ge R\) interactions satisfies the strict inequality
\((R-1)^2<m\gamma\) of the finite-range Knabe comparison. -/
theorem exists_strict_window_of_parentChainInteraction_gap (A : MPTensor α (Fin D)) {R : ℕ}
    (hR : 1 ≤ R)
    (hOpen : ∃ γ : ℝ, 0 < γ ∧ ∀ N : ℕ, R ≤ N → ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentChainInteraction A R N).hamiltonian) μ →
        μ = 0 ∨ (γ : ℂ) ≤ μ) :
    ∃ m : ℕ, R ≤ m ∧ ∃ γ : ℝ, 0 < γ ∧ ((R : ℝ) - 1) ^ 2 < (m : ℝ) * γ ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin (parentChainInteraction A R (m + R - 1)).hamiltonian) μ →
          μ = 0 ∨ (γ : ℂ) ≤ μ := by
  obtain ⟨γ, hγ, hGap⟩ := hOpen
  obtain ⟨n, hn⟩ := exists_lt_nsmul hγ (((R : ℝ) - 1) ^ 2)
  refine ⟨max n R, le_max_right _ _, γ, hγ, hn.trans_le ?_, hGap _ (by omega)⟩
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) hγ.le

/-- **Periodic gaps from open gaps.** If the open-chain parent Hamiltonians of range \(R\) have a
gap bounded below by a positive constant, so do the parent Hamiltonians of range \(R\) on all
rings. The gaps are stated above the kernels: every eigenvalue is `0` or at least the gap.
The comparison is the finite-range Knabe inequality of
`docs/paper-gaps/knabe88_finite_range_coefficient.tex`. -/
theorem exists_parentRingInteraction_gap_of_parentChainInteraction_gap (A : MPTensor α (Fin D))
    {R : ℕ} (hR : 1 ≤ R)
    (hOpen : ∃ γ : ℝ, 0 < γ ∧ ∀ N : ℕ, R ≤ N → ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentChainInteraction A R N).hamiltonian) μ →
        μ = 0 ∨ (γ : ℂ) ≤ μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) [NeZero N], ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentRingInteraction A R N).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨m, hm, γ, -, hnum, hGap⟩ := exists_strict_window_of_parentChainInteraction_gap A hR hOpen
  obtain ⟨hδ, hRing⟩ :=
    hamiltonian_parentRingInteraction_gap_of_hamiltonian_parentChainInteraction_gap A hR hm hnum
      hGap
  exact hamiltonian_parentRingInteraction_gap_of_eventual_gap A R (2 * m) hδ fun N _ hN ↦ hRing N hN

end MPSTensor
