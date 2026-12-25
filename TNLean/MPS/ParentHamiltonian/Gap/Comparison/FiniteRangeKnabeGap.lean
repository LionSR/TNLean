/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
public import TNLean.Algebra.HasGapAboveKernel
public import QICLean.Spectral.Gap.FiniteRangeKnabe
public import QICLean.ManyBody.Hamiltonian.GroundSpace
import TNLean.MPS.ParentHamiltonian.Gap.Comparison.CyclicWindowOpenHamiltonian
import QICLean.Spectral.Gap.EuclideanFiberwiseGap
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.ManyBody.Hamiltonian.Martingale.AbstractCriterion
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import QICLean.Algebra.Hermitian.ProjectionMatrixRange
import QICLean.Analysis.Projection.MatrixStarProjection
import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.Spectral.Gap.EigenvalueGap

/-!
# The Knabe bound for translation-invariant projections

Let \(P\) be an orthogonal projection on \(R\) consecutive sites. A gap \(\gamma\) of the open
chain of \(m\) translates of \(P\), which occupies \(m + R - 1\) sites, supplies the local input
of the cyclic finite-range Knabe inequality. If \((R - 1)^2 < m\gamma\), the Hamiltonians of the
translates of \(P\) on all rings have a common positive gap, equal to

\(\delta = (m\gamma - (R - 1)^2)/(m - R + 1)\)

on the rings of \(N \ge 2m\) sites. For \(R = 2\) the hypothesis is Knabe's: the gap of the open
chain of \(n = m + 1\) sites exceeds \(1/(n-1)\).

The gaps are stated above the kernel: every eigenvalue is `0` or at least the gap. If the
Hamiltonian is frustration free, its kernel is its ground space and this is the spectral gap. The
criterion itself does not use frustration freeness.

## Main results

* `ManyBody.Interaction.re_inner_cyclicWindowSum_translationInvariant_ge_of_chainTranslates`: the
  gap of the open chain as a quadratic-form inequality for the windows of the ring.
* `ManyBody.Interaction.hasGapAboveKernel_translationInvariant_of_chainTranslates`: the bound on
  long rings.
* `ManyBody.Interaction.exists_hasGapAboveKernel_translationInvariant_of_chainTranslates`: one
  positive gap for all rings.
* `ManyBody.Interaction.exists_isGapped_translationInvariant_of_nearestNeighbor`: Knabe's criterion
  for a frustration-free nearest-neighbour Hamiltonian.
* `MPSTensor.exists_parentRingInteraction_gap_of_parentChainInteraction_gap`: a uniform gap of the
  open parent Hamiltonians gives one on the rings.

## References

* Knabe, J. Stat. Phys. 52, 627 (1988).
* Pérez-García et al., arXiv:quant-ph/0608197, lines 1460--1500.
* Cirac--Perez-García--Schuch--Verstraete, arXiv:2011.12127,
  lines 2184--2188 and 2194--2197.

The arbitrary finite-range coefficient is the TNLean derivation recorded in
`docs/paper-gaps/knabe88_finite_range_coefficient.tex`.
-/

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

namespace ManyBody.Interaction

variable {α : Type*} [Fintype α] [DecidableEq α] {R : ℕ}

/-- A gap of the translates of a positive matrix on all sufficiently long rings extends to all
rings: take the minimum with finitely many positive bounds. The gap is stated above the kernel:
every eigenvalue is `0` or at least the gap. -/
theorem exists_hasGapAboveKernel_translationInvariant_of_eventual
    {h : Matrix (Fin R → α) (Fin R → α) ℂ} (hh : h.PosSemidef) (M : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hGap : ∀ (N : ℕ) [NeZero N], M ≤ N →
      HasGapAboveKernel (translationInvariant N h).hamiltonian δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N],
      HasGapAboveKernel (translationInvariant N h).hamiltonian γ :=
  Nat.exists_pos_forall_of_eventually
    (P := fun N γ ↦ ∀ [NeZero N], HasGapAboveKernel (translationInvariant N h).hamiltonian γ)
    (fun _ _ _ hγδ h _ ↦ forall_hasEigenvalue_mono hγδ h)
    (fun N ↦ by
      by_cases hN : N = 0
      · exact ⟨1, one_pos, fun {hN'} ↦ absurd hN hN'.out⟩
      · have : NeZero N := ⟨hN⟩
        obtain ⟨η, hη, h⟩ := exists_pos_forall_hasEigenvalue
          (posSemidef_hamiltonian_translationInvariant (N := N) hh)
        exact ⟨η, hη, h⟩) hδ fun N hN _ ↦ hGap N hN

/-- On the ring, the sum of `m` consecutive translates of a positive matrix is the open chain of `m`
translates on `m + R - 1` consecutive sites; a gap `γ` of the open chain above its kernel gives
`A² ≥ γ A`, as a quadratic form, for the window sum `A`. -/
theorem re_inner_cyclicWindowSum_translationInvariant_ge_of_chainTranslates
    {h : Matrix (Fin R → α) (Fin R → α) ℂ} (hh : h.PosSemidef) {m : ℕ} (hR : 1 ≤ R) {γ : ℝ}
    (hγ : 0 ≤ γ) (hOpenGap : HasGapAboveKernel (chainTranslates R (m + R - 1) h).hamiltonian γ)
    {N : ℕ} [NeZero N] (hWN : m + R - 1 ≤ N) (s : ZMod N) (x : EuclideanSpace ℂ (Fin N → α)) :
    let A := ProjectionGeometry.cyclicWindowSum (fun s : ZMod N ↦
      Matrix.toEuclideanLin ((translationInvariant N h).term ((ZMod.finEquiv N).symm s))) m s
    γ * (⟪A x, x⟫_ℂ).re ≤ (⟪A x, A x⟫_ℂ).re := by
  intro A
  let U := MPSTensor.cyclicActiveBlockConfigLinearIsometryEquiv (α := α) (m + R - 1) hWN
    ((ZMod.finEquiv N).symm s)
  -- Caching this instance is load-bearing: without it, synthesizing
  -- `ContinuousSMul ℂ` on this Euclidean space times out in the statements below.
  let : T2Space (EuclideanSpace ℂ (Fin (m + R - 1) → α)) := inferInstance
  let G : EuclideanSpace ℂ (Fin (m + R - 1) → α) →L[ℂ] EuclideanSpace ℂ (Fin (m + R - 1) → α) :=
    LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin (chainTranslates R (m + R - 1) h).hamiltonian)
  have hFiber :=
    LinearMap.IsPositive.quadraticForm_sq_ge_rightFiberwiseMap_of_forall_hasEigenvalue
      (S := (Fin (N - (m + R - 1)) → α)) G
      (Matrix.isPositive_toEuclideanLin_iff.mpr
        (posSemidef_hamiltonian_chainTranslates hh (m + R - 1))) hγ hOpenGap
  have hApply : U (A x) =
      ContinuousLinearMap.rightFiberwiseMap (S := (Fin (N - (m + R - 1)) → α)) G (U x) := by
    simp only [A]
    rw [cyclicWindowSum_toEuclideanLin_translationInvariant_term _ hR hWN]
    exact MPSTensor.cyclicActiveBlock_toEuclideanLin_translationInvariant_term_apply hWN _ _ x
  have h' := hFiber (U x)
  rwa [← hApply, U.inner_map_map, U.inner_map_map] at h'

/-- **The finite-range Knabe bound.** Let `P` be an orthogonal projection on `R` consecutive
sites. If the open chain of `m ≥ R` translates of `P` has the gap `γ` and `(R - 1) ^ 2 < m γ`, then
the translates of `P` on every ring of `N ≥ 2 m` sites have the gap
`(m γ - (R - 1) ^ 2) / (m - R + 1)`. Each gap is stated above the kernel: every eigenvalue is `0`
or at least the gap. arXiv:2011.12127, lines 2194--2197, for `R = 2`; the coefficient for general
`R` is derived in `docs/paper-gaps/knabe88_finite_range_coefficient.tex`. -/
theorem hasGapAboveKernel_translationInvariant_of_chainTranslates
    {P : Matrix (Fin R → α) (Fin R → α) ℂ} (hP : IsStarProjection P) {m : ℕ} (hR : 1 ≤ R)
    (hmR : R ≤ m) {γ : ℝ} (hnum : ((R : ℝ) - 1) ^ 2 < (m : ℝ) * γ)
    (hOpenGap : HasGapAboveKernel (chainTranslates R (m + R - 1) P).hamiltonian γ) :
    let δ : ℝ := ((m : ℝ) * γ - ((R : ℝ) - 1) ^ 2) / ((m : ℝ) - (R : ℝ) + 1)
    0 < δ ∧ ∀ (N : ℕ) (hN : 2 * m ≤ N), haveI : NeZero N := ⟨by omega⟩;
      HasGapAboveKernel (translationInvariant N P).hamiltonian δ := by
  classical
  dsimp only
  have hγ : 0 < γ := pos_of_mul_pos_right ((sq_nonneg _).trans_lt hnum) (Nat.cast_nonneg m)
  have hden : 0 < (m : ℝ) - (R : ℝ) + 1 := by exact_mod_cast (by omega : 0 < m - R + 1)
  have hδ := div_pos (sub_pos.mpr hnum) hden
  have hPos : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hP.nonneg
  refine ⟨hδ, fun N hN ↦ ?_⟩
  have : NeZero N := ⟨by omega⟩
  let T : ZMod N → EuclideanSpace ℂ (Fin N → α) →ₗ[ℂ] EuclideanSpace ℂ (Fin N → α) := fun s ↦
    Matrix.toEuclideanLin ((translationInvariant N P).term ((ZMod.finEquiv N).symm s))
  have hProj (s : ZMod N) : (T s).IsSymmetricProjection :=
    Matrix.isSymmetricProjection_toEuclideanLin_iff.mpr
      (isStarProjection_translationInvariant_term hP _)
  refine FrustrationFree.forall_hasEigenvalue_of_martingale_of_finiteDimensional hδ
    (Matrix.isPositive_toEuclideanLin_iff.mpr
      (posSemidef_hamiltonian_translationInvariant hPos)) fun x ↦ ?_
  have hx := ProjectionGeometry.quadraticForm_sum_projections_of_cyclic_knabe T hProj hN hR hmR
    (fun e heR heN s y ↦ by
      have h := congrArg (fun M ↦ Matrix.toEuclideanLin M y)
        (commute_translationInvariant_term_finEquiv_symm_add_of_le P P heR heN s).eq
      simpa only [T, Matrix.toEuclideanLin_mul, LinearMap.comp_apply] using h)
    (γ := γ) rfl (fun s y ↦
      re_inner_cyclicWindowSum_translationInvariant_ge_of_chainTranslates hPos hR hγ.le hOpenGap
        (by omega) s y) x
  rwa [sum_toEuclideanLin_translationInvariant_term_finEquiv_symm] at hx

/-- **The Knabe criterion.** Let `P` be an orthogonal projection on `R` consecutive sites. If the
open chain of `m ≥ R` translates of `P` has a gap `γ` above its kernel with `(R - 1) ^ 2 < m γ`,
then the translates of `P` have a gap above the kernel on all rings, bounded below by one positive
constant. arXiv:2011.12127, lines 2194--2197. -/
theorem exists_hasGapAboveKernel_translationInvariant_of_chainTranslates
    {P : Matrix (Fin R → α) (Fin R → α) ℂ} (hP : IsStarProjection P) {m : ℕ} (hR : 1 ≤ R)
    (hmR : R ≤ m) {γ : ℝ} (hnum : ((R : ℝ) - 1) ^ 2 < (m : ℝ) * γ)
    (hOpenGap : HasGapAboveKernel (chainTranslates R (m + R - 1) P).hamiltonian γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) [NeZero N],
      HasGapAboveKernel (translationInvariant N P).hamiltonian δ :=
  have h := hasGapAboveKernel_translationInvariant_of_chainTranslates hP hR hmR hnum hOpenGap
  exists_hasGapAboveKernel_translationInvariant_of_eventual
    (Matrix.nonneg_iff_posSemidef.mp hP.nonneg) (2 * m) h.1 fun N _ hN ↦ h.2 N hN

/-- **Knabe's criterion for nearest neighbours.** Let `P` be an orthogonal projection on two
neighbouring sites whose translates on every ring of at least two sites are frustration free. If
for some `n > 2` the smallest nonzero eigenvalue of the open chain of `n` sites is larger than
`1 / (n - 1)`, the Hamiltonians on the rings of at least two sites have a spectral gap above the
ground energy `0`, bounded below by one positive constant. arXiv:2011.12127, lines 2194--2197. -/
theorem exists_isGapped_translationInvariant_of_nearestNeighbor
    {P : Matrix (Fin 2 → α) (Fin 2 → α) ℂ} (hP : IsStarProjection P)
    (hff : ∀ (N : ℕ) [NeZero N], 2 ≤ N → groundSpace (translationInvariant N P).hamiltonian 0 ≠ ⊥)
    {n : ℕ} (hn : 2 < n) {γ : ℝ} (hγ : 1 / ((n : ℝ) - 1) < γ)
    (hOpenGap : HasGapAboveKernel (chainTranslates 2 n P).hamiltonian γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) [NeZero N], 2 ≤ N →
      IsGapped (translationInvariant N P).hamiltonian 0 δ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 - 1 := ⟨n - 1, by omega⟩
  have hm : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hcast : ((m + 2 - 1 : ℕ) : ℝ) - 1 = m := by
    rw [show m + 2 - 1 = m + 1 by omega]
    push_cast
    ring
  rw [hcast, div_lt_iff₀ hm, mul_comm] at hγ
  obtain ⟨δ, hδ, h⟩ := exists_hasGapAboveKernel_translationInvariant_of_chainTranslates hP
    one_le_two (show 2 ≤ m by omega) (by norm_num; exact hγ) hOpenGap
  exact ⟨δ, hδ, fun N _ hN ↦ ⟨hff N hN, fun μ hμ ↦ by simpa using h N μ hμ⟩⟩

end ManyBody.Interaction

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- A gap of the open-chain parent Hamiltonian on the active sites of a
Knabe window gives the finite-range gap of the Hamiltonians of the parent interaction on the
rings, `ManyBody.Interaction.hasGapAboveKernel_translationInvariant_of_chainTranslates` for the
parent projection. Here \(m\) counts local terms, so the active open volume is
\(W = m + R - 1\). -/
theorem hamiltonian_parentRingInteraction_gap_of_hamiltonian_parentChainInteraction_gap
    (A : MPTensor α (Fin D)) {R m : ℕ} (hR : 1 ≤ R) (hmR : R ≤ m)
    {γ : ℝ} (hnum : ((R : ℝ) - 1) ^ 2 < (m : ℝ) * γ)
    (hOpenGap : HasGapAboveKernel (parentChainInteraction A R (m + R - 1)).hamiltonian γ) :
    let δ : ℝ := ((m : ℝ) * γ - ((R : ℝ) - 1) ^ 2) /
      ((m : ℝ) - (R : ℝ) + 1)
    0 < δ ∧ ∀ (N : ℕ) (hN : 2 * m ≤ N), haveI : NeZero N := ⟨by omega⟩;
      HasGapAboveKernel (parentRingInteraction A R N).hamiltonian δ :=
  ManyBody.Interaction.hasGapAboveKernel_translationInvariant_of_chainTranslates
    (isStarProjection_toMatrix'_parentInteraction A R) hR hmR hnum hOpenGap

/-- **A comparison window.** If the open-chain parent Hamiltonians of range \(R\) have a common
gap \(\gamma>0\), some window of \(m\ge R\) interactions satisfies the strict inequality
\((R-1)^2<m\gamma\) of the finite-range Knabe comparison. -/
theorem exists_strict_window_of_parentChainInteraction_gap (A : MPTensor α (Fin D)) {R : ℕ}
    (hR : 1 ≤ R)
    (hOpen : ∃ γ : ℝ, 0 < γ ∧ ∀ N : ℕ, R ≤ N → HasGapAboveKernel
      (parentChainInteraction A R N).hamiltonian γ) :
    ∃ m : ℕ, R ≤ m ∧ ∃ γ : ℝ, 0 < γ ∧ ((R : ℝ) - 1) ^ 2 < (m : ℝ) * γ ∧
      HasGapAboveKernel (parentChainInteraction A R (m + R - 1)).hamiltonian γ := by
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
    (hOpen : ∃ γ : ℝ, 0 < γ ∧ ∀ N : ℕ, R ≤ N → HasGapAboveKernel
      (parentChainInteraction A R N).hamiltonian γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) [NeZero N], HasGapAboveKernel
      (parentRingInteraction A R N).hamiltonian δ := by
  obtain ⟨m, hm, γ, -, hnum, hGap⟩ := exists_strict_window_of_parentChainInteraction_gap A hR hOpen
  exact ManyBody.Interaction.exists_hasGapAboveKernel_translationInvariant_of_chainTranslates
    (isStarProjection_toMatrix'_parentInteraction A R) hR hm hnum hGap

end MPSTensor
