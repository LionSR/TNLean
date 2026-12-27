/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.MPS.AreaLaw.MixedProjector.ClippedApproximation
public import QICLean.Algebra.OperatorSchmidt.Bounds
public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.ManyBody.Sites.Lattice.Chain
public import QICLean.ManyBody.Sites.Config
import QICLean.Analysis.Norm.L2OpNormReindex
import QICLean.Analysis.Parameter.PolynomialFilterParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalPolynomialTensorFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.IndependentFiveRegionResidual

/-!
# Approximation of the ground projector across any chain interval

Long intervals use the actual five-region polynomial and two moving cuts
from ALVV, arXiv:1602.08828v2, Theorem 4.2 and Corollary 4.6.
Transport to the requested interval costs at most two end collars.
On short intervals the exact projector already meets the rank budget.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.MixedProjector

open ManyBody (interval)
open scoped Kronecker MatrixOrder

variable {L q k m n : ℕ}

private theorem norm_sub_cut {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (e : ι' ≃ ι) {X Y : Matrix ι ι ℂ} {s : ℝ}
    (h : ‖X - Y‖ ≤ s) : ‖X.submatrix e e - Y.submatrix e e‖ ≤ s :=
  (Matrix.l2_opNorm_reindex e.symm e.symm (X - Y)).trans_le h

private theorem cut_decomposition {N : ℕ} (J : Finset (Fin L))
    (eA : Fin m ≃ (J → Fin q)) (eB : Fin n ≃ ({v // v ∉ J} → Fin q))
    (W : Fin N → Matrix (J → Fin q) (J → Fin q) ℂ)
    (M : Fin N → Matrix ({v // v ∉ J} → Fin q) ({v // v ∉ J} → Fin q) ℂ)
    (X : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) :
    let c := ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) J
    let tau := c.trans (Equiv.prodComm _ _)
    let e := (eA.prodCongr eB).trans c.symm
    X = (∑ i, M i ⊗ₖ W i).submatrix tau tau →
    operatorSchmidtRank (X.submatrix e e) ≤ N := by
  intro c tau e hX
  apply operatorSchmidtRank_le_of_hasOperatorSchmidtDecomposition
  refine ⟨fun i ↦ (W i).submatrix eA eA, fun i ↦ (M i).submatrix eB eB, ?_⟩
  ext x y
  simp only [hX, submatrix_apply, e, tau, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.prodCongr_apply, Equiv.prodComm_apply, Matrix.sum_apply, kroneckerMap_apply]
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

private theorem short_interval_rank (hq : 2 ≤ q) (hk : 3 ≤ k)
    {p r : ℕ} (hshort : r - p ≤ 4 * k ^ 3) (eA : Fin m ≃ (interval L p r → Fin q))
    (X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    operatorSchmidtRank X ≤ intervalRank q k := by
  have hcard : Fintype.card (Fin m) = q ^ (interval L p r).card := by
    rw [Fintype.card_congr eA, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  refine (operatorSchmidtRank_le_card_sq X).trans ?_
  rw [hcard, intervalRank]
  have hcount : (interval L p r).card ≤ 22 * k ^ 3 :=
    (ManyBody.card_interval_le p r).trans (hshort.trans (by omega))
  have hk' : 1 ≤ k ^ 3 := one_le_pow₀ (by omega)
  have hq' : q ≤ q * (k ^ 3) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by omega : 0 < q) hcount).trans
    (Nat.pow_le_pow_left hq' _)) _

/-- Across any interval and in any product coordinates, approximate the
original spectral projection in operator norm. The only gap is global. -/
theorem exists_interval_approximation (hq : 2 ≤ q)
    {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (hk : UsefulScale g k)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) (mu : ℝ)
    (hmu : mu ∈ spectrum ℝ Φ.hamiltonian)
    (hgap : ∀ x ∈ spectrum ℝ Φ.hamiltonian, x = mu ∨ mu + g ≤ x)
    {p r : ℕ} (hpr : p ≤ r) (hrL : r ≤ L)
    (eA : Fin m ≃ (interval L p r → Fin q))
    (eB : Fin n ≃ ({v // v ∉ interval L p r} → Fin q)) :
    let hH : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    let e := (eA.prodCongr eB).trans
      (ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) (interval L p r)).symm
    ∃ Z : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      operatorSchmidtRank Z ≤ intervalRank q k ∧
      ‖G.starProjectionMatrix.submatrix e e - Z‖ ≤ scaleError g k := by
  classical
  intro hH G e
  let J := interval L p r
  let ell := k ^ 3
  let t := (k : ℝ) ^ 4
  let s := scaleError g k
  have hs : 0 < s := Real.exp_pos _
  by_cases hlong : 4 * ell < r - p
  swap
  · refine ⟨_, short_interval_rank hq hk.1 (not_lt.mp hlong) eA
      (G.starProjectionMatrix.submatrix e e), ?_⟩
    simpa only [sub_self, norm_zero] using hs.le
  have hell : 1 ≤ ell := one_le_pow₀ ((by decide : 1 ≤ 3).trans hk.1)
  have ht : 21 ≤ t := by
    have hk' : 3 ≤ (k : ℝ) := by exact_mod_cast hk.1
    exact (by norm_num : (21 : ℝ) ≤ 3 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hk' _)
  have hτ : s ^ 4 ≤ 1 := pow_le_one₀ hs.le (hk.2.1.trans (by norm_num))
  let a := max p ell - ell
  let b := min r (L - ell) - ell - 1
  obtain ⟨_, _, hab, hb, _, _, _, _, _, _, _, hsub, hcollar⟩ :=
    inward_effective_cuts L ell p r hell hpr hrL hlong
  have htail := hk.2.2.2
  with_reducible_and_instances
    obtain ⟨E, E0, _, _, hE0, _, hnorm, v, lam, heigen, _, _, _, hTG, hGT, hnewgap,
      hwidth⟩ := exists_five_region_independent_scaled_low_cluster L q a b ell t
        (by omega) hell ht (hab.trans (Nat.le_succ b)) (hb.trans (Nat.sub_le L 1))
        Φ h0 h1 mu g (s ^ 4 * g / 1000000) (s ^ 4) hg hg' (by positivity) hτ
        htail le_rfl hmu hgap
  obtain ⟨Q, hQ, herr⟩ := exists_clipped_approximation G _ v lam hg hg' hE0 hk
    hnorm heigen hnewgap hwidth hTG hGT
  let J0 := interval L (a + ell) (b + ell + 1)
  let D0 := (q * ell ^ 2) ^ (18 * ell + 2 * (ell ^ 2 / ell))
  with_reducible_and_instances
    obtain ⟨N, W, hNraw, hdecomp⟩ :=
      exists_actual_regional_clipped_polynomial_family_fin L q a b ell (ell ^ 2)
        hell hq (one_le_pow₀ hell) hab hb Φ E t J
  change N ≤ D0 ^ 2 * q ^ (2 * (J0 \ J).card + 2 * (J \ J0).card) at hNraw
  have hdiff : J0 \ J = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
  have hN : N ≤ intervalRank q k := by
    have hN' : N ≤ D0 ^ 2 * q ^ (2 * (J \ J0).card) := by
      simpa only [hdiff, Finset.card_empty, Nat.mul_zero, Nat.zero_add] using hNraw
    exact hN'.trans (Nat.collar_card_le_square_of_larger_count_base
      q q ell (J \ J0).card (D0 ^ 2) hq le_rfl hell hcollar le_rfl)
  obtain ⟨M, hmatrix, _⟩ := hdecomp Q hQ
  refine ⟨_, (cut_decomposition J eA eB W M _ hmatrix).trans hN, ?_⟩
  exact norm_sub_cut e herr

end TNLean.MPS.AreaLaw.MixedProjector
