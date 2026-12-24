/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Projection.CoordinateRangeProjector
public import QICLean.ManyBody.Hamiltonian.Martingale.DifferenceProjections
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
import QICLean.ManyBody.Hamiltonian.Martingale.AbstractCriterion
import QICLean.Analysis.Projection.CommutingProjectionProduct
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.Algebra.Hermitian.ProjectionMatrixRange
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.Spectral.Gap.EigenvalueGap
import QICLean.Spectral.Gap.PositiveComparisonGap

/-!
# Fixed-ambient open-chain ground projections

This file realizes the projections in Nachtergaele's martingale argument on one
fixed \(N\)-site Hilbert space. The prefix Hamiltonian at level \(n\) contains the
nonwrapping local interactions whose support lies in \([0,n)\). Its kernel
projection is therefore a decreasing family on this fixed ambient Hilbert
space, rather than a family whose ambient type changes with \(n\).

For the local interval \([n-l,n+1)\), the ground projection is the kernel
projection of the sum over starts \(n-l\leq i\) and \(i+L\leq n+1\). We prove the
outside-window commutation used between equations \(Enpsi\) and \(Enpsi2\) in the
proof of Theorem 2.1(i), and the two-interval gap combination for a prefix and
a terminal interval covering an open chain.

## References

* Nachtergaele, arXiv:cond-mat/9410110, equation (En), lines 1060--1073.
* Nachtergaele, arXiv:cond-mat/9410110, Theorem 2.1(i), equations \(Enpsi\)
  and \(Enpsi2\), lines 1206--1220.
* Nachtergaele, arXiv:cond-mat/9410110, Section 6, Lemma `commutation` (ii).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace ComplexOrder
open FrustrationFree.NestedGroundProjections

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- The fixed-ambient ground projection of the prefix \([0,n)\). -/
noncomputable def openPrefixGroundProjectionES (A : MPTensor α (Fin D))
    (L N n : ℕ) :
    EuclideanSpace ℂ (Fin N → α) →ₗ[ℂ] EuclideanSpace ℂ (Fin N → α) :=
  (LinearMap.ker
      (Matrix.toEuclideanLin
          ((parentChainInteraction A L N).restrict fun i ↦ i.val + L ≤
              n).hamiltonian)).starProjection.toLinearMap

/-- The fixed-ambient local ground projection on \([n-l,n+1)\).

Its Hamiltonian sums exactly the starts satisfying \(n-l\leq i\) and
\(i+L\leq n+1\). -/
noncomputable def openIntervalGroundProjectionES (A : MPTensor α (Fin D))
    (L l N n : ℕ) :
    EuclideanSpace ℂ (Fin N → α) →ₗ[ℂ] EuclideanSpace ℂ (Fin N → α) :=
  (LinearMap.ker
    (Matrix.toEuclideanLin
        ((parentChainInteraction A L N).restrict fun i ↦ n + 1 - (l + 1) ≤ i.val ∧ i.val + L ≤ n +
            1).hamiltonian)).starProjection.toLinearMap

/-- Prefix kernels decrease when the prefix grows. -/
theorem ker_hamiltonian_prefix_parentChainInteraction_antitone (A : MPTensor α (Fin D))
    (L N : ℕ) :
    Antitone fun n => LinearMap.ker
        (Matrix.toEuclideanLin
            ((parentChainInteraction A L N).restrict fun i ↦ i.val + L ≤ n).hamiltonian) := by
  intro m n hmn v hv
  rw [ManyBody.Interaction.mem_ker_toEuclideanLin_hamiltonian_restrict_iff
    (posSemidef_parentChainInteraction_term A L N)] at hv ⊢
  exact fun i hi ↦ hv i (hi.trans hmn)

/-- The prefix kernel projections form Nachtergaele's decreasing ground-space
filtration on the single ambient \(N\)-site Hilbert space. -/
noncomputable def fixedAmbientNestedGroundProjectionsES (A : MPTensor α (Fin D))
    (L N : ℕ) :
    FrustrationFree.NestedGroundProjections
      (E := EuclideanSpace ℂ (Fin N → α)) where
  projection := openPrefixGroundProjectionES A L N
  isSymmetricProjection n := by
    exact Submodule.isSymmetricProjection_starProjection _
  antitone_range := by
    intro m n hmn
    simpa only [openPrefixGroundProjectionES, Submodule.range_starProjection] using
      ker_hamiltonian_prefix_parentChainInteraction_antitone A L N hmn

/-- A prefix Hamiltonian ending before a suffix interval starts commutes with
that interval Hamiltonian: every pair of their terms has disjoint windows. -/
theorem hamiltonian_prefix_parentChainInteraction_commute_restrict
    (A : MPTensor α (Fin D)) {L l N m n : ℕ} (hsep : m ≤ n - l) :
    (Matrix.toEuclideanLin
        ((parentChainInteraction A L N).restrict fun i ↦ i.val + L ≤ m).hamiltonian).comp
        (Matrix.toEuclideanLin
            ((parentChainInteraction A L N).restrict fun i ↦ n - l ≤ i.val ∧ i.val + L ≤
                n).hamiltonian) =
      (Matrix.toEuclideanLin
          ((parentChainInteraction A L N).restrict fun i ↦ n - l ≤ i.val ∧ i.val + L ≤
              n).hamiltonian).comp
        (Matrix.toEuclideanLin
            ((parentChainInteraction A L N).restrict fun i ↦ i.val + L ≤ m).hamiltonian) := by
  rw [← Matrix.toEuclideanLin_mul, ← Matrix.toEuclideanLin_mul]
  exact congrArg _ (ManyBody.Interaction.commute_hamiltonian_restrict _ _ fun i j hi hj ↦
    commute_parentChainInteraction_term_of_add_le A (by omega)).eq

/-- Prefix and local-interval ground projections commute when their supporting
Hamiltonians are disjoint.  Hamiltonian commutation makes both kernels and their
orthogonal complements invariant, which yields projection commutation. -/
theorem openPrefixGroundProjectionES_commute_openIntervalGroundProjectionES_of_le
    (A : MPTensor α (Fin D)) {L l N m n : ℕ} (hsep : m ≤ n - l) :
    (openPrefixGroundProjectionES A L N m).comp
        (openIntervalGroundProjectionES A L l N n) =
      (openIntervalGroundProjectionES A L l N n).comp
        (openPrefixGroundProjectionES A L N m) := by
  apply LinearMap.IsSymmetric.kernelProjection_commute_of_commute
    (Matrix.isPositive_toEuclideanLin_iff.mpr
        (posSemidef_hamiltonian_restrict_parentChainInteraction A L N _)).isSymmetric
  exact hamiltonian_prefix_parentChainInteraction_commute_restrict A (by omega)

/-- Once a prefix extends past \(n\), its ground space is contained in the local
ground space on \([n-l,n+1)\). -/
theorem ker_hamiltonian_prefix_parentChainInteraction_le_ker_restrict
    (A : MPTensor α (Fin D)) {L l N m n : ℕ} (hnm : n < m) :
    LinearMap.ker
        (Matrix.toEuclideanLin
            ((parentChainInteraction A L N).restrict fun i ↦ i.val + L ≤ m).hamiltonian) ≤
      LinearMap.ker
          (Matrix.toEuclideanLin
              ((parentChainInteraction A L N).restrict fun i ↦ n + 1 - (l + 1) ≤ i.val ∧ i.val + L ≤
                  n + 1).hamiltonian) := by
  intro v hv
  rw [ManyBody.Interaction.mem_ker_toEuclideanLin_hamiltonian_restrict_iff
    (posSemidef_parentChainInteraction_term A L N)] at hv ⊢
  exact fun i hi ↦ hv i (by omega)

/-- Prefix and local-interval ground projections commute when the local ground
space contains the prefix ground space. -/
theorem openPrefixGroundProjectionES_commute_openIntervalGroundProjectionES_of_lt
    (A : MPTensor α (Fin D)) {L l N m n : ℕ} (hnm : n < m) :
    (openPrefixGroundProjectionES A L N m).comp
        (openIntervalGroundProjectionES A L l N n) =
      (openIntervalGroundProjectionES A L l N n).comp
        (openPrefixGroundProjectionES A L N m) := by
  exact Submodule.starProjection_commute_of_le
    (ker_hamiltonian_prefix_parentChainInteraction_le_ker_restrict
      A hnm)

/-- The physical fixed-ambient martingale difference commutes with the local
ground projection outside the active interval \([n-l,n]\).

For \(m<n-l\), both prefix projections in \(E_m=G_m-G_{m+1}\) are supported to
the left of \([n-l,n+1)\). For \(n<m\), both prefix kernels are contained in the
local interval kernel. -/
theorem fixedAmbient_martingaleDifference_commute_openIntervalGroundProjectionES
    (A : MPTensor α (Fin D)) {L l N m n : ℕ} (hout : m < n - l ∨ n < m) :
    ((fixedAmbientNestedGroundProjectionsES A L N).martingaleDifference m).comp
        (openIntervalGroundProjectionES A L l N n) =
      (openIntervalGroundProjectionES A L l N n).comp
        ((fixedAmbientNestedGroundProjectionsES A L N).martingaleDifference m) := by
  simp only [FrustrationFree.NestedGroundProjections.martingaleDifference,
    fixedAmbientNestedGroundProjectionsES, LinearMap.sub_comp, LinearMap.comp_sub]
  rcases hout with hleft | hright
  · rw [openPrefixGroundProjectionES_commute_openIntervalGroundProjectionES_of_le
        A (by omega),
      openPrefixGroundProjectionES_commute_openIntervalGroundProjectionES_of_le
        A (by omega)]
  · rw [openPrefixGroundProjectionES_commute_openIntervalGroundProjectionES_of_lt
        A hright,
      openPrefixGroundProjectionES_commute_openIntervalGroundProjectionES_of_lt
        A (by omega)]

private theorem half_smul_add_le {M : Type*} [AddCommGroup M] [PartialOrder M]
    [IsOrderedAddMonoid M] [Module ℂ M] [PosSMulMono ℂ M] {κ : ℝ} {P Q S T H : M}
    (hP : (κ : ℂ) • P ≤ S) (hQ : (κ : ℂ) • Q ≤ T) (hS : S ≤ H) (hT : T ≤ H) :
    ((κ / 2 : ℝ) : ℂ) • (P + Q) ≤ H := by
  have h := smul_le_smul_of_nonneg_left ((add_le_add hP hQ).trans (add_le_add hS hT))
    (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hH : ((1 / 2 : ℝ) : ℂ) • (H + H) = H := by
    rw [← two_smul ℂ H, smul_smul]
    norm_num
  rwa [hH, ← smul_add, smul_smul, ← Complex.ofReal_mul, one_div_mul_eq_div] at h

/-- Gaps for a prefix and a terminal interval give a full-chain gap if the
product of their ground projections differs from the full-chain ground
projection by at most \(1/2\). The two interval energies sum to at most twice
the full-chain energy, so a common interval gap \(\kappa\) gives a gap
\(\kappa/16\); each gap says that every eigenvalue is `0` or at least the gap. This is an
auxiliary two-interval consequence of the projector estimate in Nachtergaele,
arXiv:cond-mat/9410110, Section 6, Lemma `commutation` (ii). -/
theorem hamiltonian_parentChainInteraction_gap_of_overlapping_interval_gaps
    (A : MPTensor α (Fin D)) (R N n W : ℕ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hLeft : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
      ((parentChainInteraction A R N).restrict fun i ↦ i.val + R ≤ n).hamiltonian) μ →
        μ = 0 ∨ (κ : ℂ) ≤ μ)
    (hRight : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
      ((parentChainInteraction A R N).restrict
        fun i ↦ N - W ≤ i.val ∧ i.val + R ≤ N).hamiltonian) μ → μ = 0 ∨ (κ : ℂ) ≤ μ)
    (hDefect : ‖(LinearMap.ker
        (Matrix.toEuclideanLin (parentChainInteraction A R N).hamiltonian)).starProjection -
      (LinearMap.ker (Matrix.toEuclideanLin ((parentChainInteraction A R N).restrict
        fun i ↦ i.val + R ≤ n).hamiltonian)).starProjection.comp
        (LinearMap.ker (Matrix.toEuclideanLin ((parentChainInteraction A R N).restrict
          fun i ↦ N - W ≤ i.val ∧ i.val + R ≤ N).hamiltonian)).starProjection‖ ≤
      (1 / 2 : ℝ)) :
    ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentChainInteraction A R N).hamiltonian) μ →
        μ = 0 ∨ ((κ / 16 : ℝ) : ℂ) ≤ μ := by
  have hnn := fun i ↦ Matrix.nonneg_iff_posSemidef.mpr
    (posSemidef_parentChainInteraction_term A R N i)
  have hPL := Matrix.isPositive_toEuclideanLin_iff.mpr
    (posSemidef_hamiltonian_restrict_parentChainInteraction A R N fun i ↦ i.val + R ≤ n)
  have hPR := Matrix.isPositive_toEuclideanLin_iff.mpr
    (posSemidef_hamiltonian_restrict_parentChainInteraction A R N
      fun i ↦ N - W ≤ i.val ∧ i.val + R ≤ N)
  have hLL := Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr
    (ManyBody.Interaction.hamiltonian_restrict_le hnn fun i ↦ i.val + R ≤ n)
  have hLR := Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr
    (ManyBody.Interaction.hamiltonian_restrict_le hnn fun i ↦ N - W ≤ i.val ∧ i.val + R ≤ N)
  have hWU := hPL.ker_le_of_le hLL
  have hWV := hPR.ker_le_of_le hLR
  have hLower : ((κ / 2 : ℝ) : ℂ) •
      ((LinearMap.ker (Matrix.toEuclideanLin ((parentChainInteraction A R N).restrict
          fun i ↦ i.val + R ≤ n).hamiltonian))ᗮ.starProjection.toLinearMap +
        (LinearMap.ker (Matrix.toEuclideanLin ((parentChainInteraction A R N).restrict
          fun i ↦ N - W ≤ i.val ∧ i.val + R ≤ N).hamiltonian))ᗮ.starProjection.toLinearMap) ≤
      Matrix.toEuclideanLin (parentChainInteraction A R N).hamiltonian :=
    half_smul_add_le
      (hPL.smul_orthogonal_ker_projection_le_of_forall_hasEigenvalue hLeft)
      (hPR.smul_orthogonal_ker_projection_le_of_forall_hasEigenvalue hRight) hLL hLR
  exact ManyBody.forall_hasEigenvalue_mono (by linarith only [hκ])
    (FrustrationFree.forall_hasEigenvalue_of_two_ground_projection_bounds _ _ _
      (by positivity) (by norm_num : (1 / 2 : ℝ) < 1) hWU hWV hLower hDefect)

end MPSTensor
