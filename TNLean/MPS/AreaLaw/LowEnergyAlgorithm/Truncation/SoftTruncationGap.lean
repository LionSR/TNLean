/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Real.SoftTruncation
public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
public import QICLean.Spectral.LowEnergy.Coordinates
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import TNLean.Algebra.TruncationSpectralComparison
import TNLean.Algebra.MinEigenvalueOrder
import QICLean.Spectral.Eigenvalue.GroundEnergyBounds
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.PhysicalScaledSoftTruncationResidual
import QICLean.ManyBody.Hamiltonian.Chain.ConsecutiveRegions
import QICLean.ManyBody.Hamiltonian.Chain.GapUpperBound
import QICLean.Algebra.Combinatorics.FinSum
import QICLean.Spectral.LowEnergy.ShiftedLowEnergyCoordinates
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Analysis.Norm.ApproximateProjector
import QICLean.Spectral.Filter.EnergyTruncation
import QICLean.Spectral.Filter.ShiftedSoftHardTruncation
import QICLean.Spectral.Filter.SoftTruncationHighProjection
import QICLean.Spectral.Projection.ShiftedDensityTruncation

/-!
# The spectral gap after soft truncation

Let `H` be a nearest-neighbour chain with terms between `0` and `1`, let `A` be the sum of its terms
inside an interval, and replace `A` by its soft truncation `h_{m,t}` of order `m ≥ 2` and scale `t`
above an energy `ε'` within ten below the ground energy of `A`. Lemma `lem:exp-approx` of Arad,
Landau, Vazirani and Vidick, arXiv:1602.08828v2, states that a gap `γ` of `H` becomes a gap between
`γ / 2` and `2 γ` when `t = Ω(1 / γ)`. This module proves the statement.

Write `H = X + R + Y + s`, where `X = A - ε'`, the positive operator `R` commutes with `X`, and `Y`
is the sum of the at most two terms crossing the ends of the interval. Below the scale `t` the
truncation loses at most `2 h(x) ^ 2 / t`, and above it `h ≥ t / 2`. The comparison of
`TNLean/Algebra/TruncationSpectralComparison.lean` gives, for energies within `η` of the ground
energy, that no eigenvalue moves down by more than `(32 + 4 (η + 14) ^ 2) / t`. No eigenvalue moves
up. The energy estimate `eq:exp-approx-0`, from which the source deduces the gap, is false
(`docs/paper-gaps/alvv16_soft_truncation_energy_estimate.tex`) and is not used.

## Main results

* `finrank_spectralSpanLE_softTruncation_le`: the eigenvalue count for commuting `X` and `R`.
* `finrank_spectralSpanLE_softHamiltonian`: the count for the chain.
* `exists_softHamiltonian_cluster_gap`: the gap above a degenerate ground energy.
* `exists_softHamiltonian_spectral_gap`: the gap above a unique ground state, for `t = Ω(1 / γ)`.

## References

* Arad, Landau, Vazirani and Vidick, arXiv:1602.08828v2, lines 1154–1202.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- Up to the scale `t`, the soft truncation of order at least two loses at most `2 / t` times its
square. -/
private theorem sub_softTruncation_le_sq {t x : ℝ} {m : ℕ} (ht : 0 < t) (hm : 2 ≤ m) (hx : 0 ≤ x)
    (hxt : x ≤ t) :
    x - Real.softTruncation t m x ≤ 2 / t * Real.softTruncation t m x ^ 2 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨h0, -, h2, -⟩ := Real.softTruncation_bounds t m x ht (one_le_two.trans hm) hx
  have hy0 : 0 ≤ x / t := div_nonneg hx ht.le
  have hrem : x - Real.softTruncation t m x ≤ x ^ 2 / (2 * t) := by
    calc _ ≤ t / m * (x / t) ^ m := h2
      _ ≤ t / 2 * (x / t) ^ 2 := by
          gcongr ?_ * ?_
          · exact div_le_div_of_nonneg_left ht.le two_pos hm'
          · exact pow_le_pow_of_le_one hy0 ((div_le_one ht).mpr hxt) hm
      _ = x ^ 2 / (2 * t) := by field_simp
  have hhalf : x ≤ 2 * Real.softTruncation t m x := by
    have : x ^ 2 / (2 * t) ≤ x / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    linarith
  calc _ ≤ x ^ 2 / (2 * t) := hrem
    _ ≤ (2 * Real.softTruncation t m x) ^ 2 / (2 * t) := by gcongr
    _ = _ := by field_simp

/-- **Eigenvalue count under soft truncation.** Let `X` and `R` be commuting positive matrices and
`0 ≤ Y ≤ β`. Replacing `X` by its soft truncation of order at least two at the scale
`t ≥ 4 (w + β)` lowers no eigenvalue of `X + R + Y` from above `c + (8 β ^ 2 + 4 (w + β) ^ 2) / t`
to `c`, for every `c ≤ w`. -/
theorem finrank_spectralSpanLE_softTruncation_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X R Y : Matrix ι ι ℂ} (hX : X.PosSemidef) (hR : R.PosSemidef) (hXR : Commute X R)
    (hY : Y.PosSemidef) {β t c w : ℝ} {m : ℕ} (hYβ : ‖Y‖ ≤ β) (hm : 2 ≤ m) (hw : 0 ≤ w)
    (hcw : c ≤ w) (ht : 0 < t) (htw : 4 * (w + β) ≤ t)
    (hH : (X + R + Y).IsHermitian) (hS : (cfc (Real.softTruncation t m) X + R + Y).IsHermitian) :
    Module.finrank ℂ (Submodule.spectralSpanLE hS.eigenvectorBasis hS.eigenvalues c) ≤
      Module.finrank ℂ (Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues
        (c + (8 * β ^ 2 + 4 * (w + β) ^ 2) / t)) := by
  classical
  let T := toEuclideanCLM (n := ι) (𝕜 := ℂ)
  let F := cfc (Real.softTruncation t m) X
  let P := spectralProjectionGE X t
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ X) := X.finite_real_spectrum.continuousOn f
  have hspec : ∀ x ∈ spectrum ℝ X, 0 ≤ x := fun x hx ↦ spectrum_nonneg_of_nonneg hX.nonneg hx
  have hF0 : 0 ≤ F := cfc_nonneg fun x hx ↦
    (Real.softTruncation_bounds t m x ht (one_le_two.trans hm) (hspec x hx)).1
  have hFR : Commute F R := hXR.cfc_real _
  have hPF : Commute P F := cfc_commute_cfc _ _ X
  have hPR : Commute P R := hXR.cfc_real _
  have hP : IsStarProjection P := hX.isHermitian.isStarProjection_spectralProjectionGE t
  -- The low-energy space of `X` below the scale.
  let U : Submodule ℂ (EuclideanSpace ℂ ι) := (T (1 - P)).range
  have hQ : T (1 - P) = U.starProjection :=
    (isStarProjection_iff_eq_starProjection_range.mp (hP.one_sub.map T)).2
  have hfix {u : EuclideanSpace ℂ ι} (hu : u ∈ U) : T (1 - P) u = u := by
    rw [hQ]; exact Submodule.starProjection_eq_self_iff.mpr hu
  have hhigh : (t / 2) • P ≤ F := by
    have h := hX.isHermitian.smul_spectralProjectionGE_le_softTruncation 0 t t m
      (by simpa using hX.nonneg) ht (one_le_two.trans hm) ht.le
    simp only [Complex.ofReal_zero, zero_smul, sub_zero, zero_add, div_self ht.ne', one_pow,
      mul_one] at h
    refine le_trans ?_ h
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : t / 2 ≤ t - t / m := by
      linarith [div_le_div_of_nonneg_left ht.le two_pos hm']
    exact smul_le_smul_of_nonneg_right h1 hP.nonneg
  have hlow : (1 - P) * (X - F) ≤ (2 / t) • (F * F) := by
    have hid : cfc (fun x : ℝ ↦ x) X = X := cfc_id' ℝ X hX.isHermitian.isSelfAdjoint
    have hone : cfc (fun _ : ℝ ↦ (1 : ℝ)) X = 1 := cfc_const_one ℝ X
    have hl : (1 - P) * (X - F) = cfc (fun x : ℝ ↦
        (1 - (if t ≤ x then 1 else 0)) * (x - Real.softTruncation t m x)) X := by
      rw [cfc_mul _ _ X (hc _) (hc _), cfc_sub _ _ X (hc _) (hc _), cfc_sub _ _ X (hc _) (hc _),
        hid, hone]
      rfl
    have hr : (2 / t) • (F * F) = cfc (fun x : ℝ ↦
        (2 / t) • (Real.softTruncation t m x * Real.softTruncation t m x)) X := by
      rw [cfc_smul _ _ X (hc _), cfc_mul _ _ X (hc _) (hc _)]
    rw [hl, hr]
    refine cfc_mono (fun x hx ↦ ?_) (hc _) (hc _)
    split_ifs with hxt
    · simp only [sub_self, zero_mul, smul_eq_mul]
      exact mul_nonneg (by positivity) (mul_self_nonneg _)
    · simpa only [sub_zero, one_mul, smul_eq_mul, sq] using
        sub_softTruncation_le_sq ht hm (hspec x hx) (not_le.mp hxt).le
  have hsq : F * F ≤ (F + R) * (F + R) := by
    have h : (F + R) * (F + R) = F * F + ((2 : ℝ) • (F * R) + R * R) := by
      rw [add_mul, mul_add, mul_add, hFR.symm.eq, two_smul]
      abel
    rw [h]
    exact le_add_of_nonneg_right (add_nonneg
      (smul_nonneg two_pos.le (hFR.mul_nonneg hF0 hR.nonneg))
      ((Commute.refl R).mul_nonneg hR.nonneg hR.nonneg))
  have hform {A B : Matrix ι ι ℂ} (hAB : A ≤ B) (x : EuclideanSpace ℂ ι) :
      (⟪x, T A x⟫_ℂ).re ≤ (⟪x, T B x⟫_ℂ).re := by
    have h := (Matrix.le_iff.mp hAB).re_inner_toEuclideanCLM_nonneg x
    rwa [map_sub, _root_.sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg] at h
  have hsmul (c : ℝ) (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
      (⟪x, T (c • A) x⟫_ℂ).re = c * (⟪x, T A x⟫_ℂ).re := by
    rw [← Complex.coe_smul, map_smul, _root_.smul_apply, inner_smul_right, Complex.re_ofReal_mul]
  have hFRh : (F + R).IsHermitian := hF0.posSemidef.isHermitian.add hR.isHermitian
  have key := Submodule.finrank_spectralSpanLE_le_of_truncation (T (X + R)) (T (F + R)) (T Y) U
    hH.eigenvectorBasis hS.eigenvectorBasis hH.eigenvalues hS.eigenvalues
    (fun j ↦ by rw [← map_add]; exact hH.toEuclideanCLM_eigenvectorBasis j)
    (fun j ↦ by rw [← map_add]; exact hS.toEuclideanCLM_eigenvectorBasis j)
    (β := β) (τ := t / 2) (κ := 2 / t) (w := w)
    (hF0.posSemidef.add hR).isPositive_toEuclideanCLM hY.isPositive_toEuclideanCLM hYβ
    (by
      rw [← hQ]
      exact ((Commute.one_left _).sub_left (hPF.add_right hPR)).map T)
    (by positivity)
    (fun v hv ↦ by
      have hPv : T P v = v := by
        have h : T (1 - P) v = 0 := by
          rw [hQ]; exact (Submodule.starProjection_apply_eq_zero_iff U).mpr hv
        rw [map_sub, map_one, _root_.sub_apply, sub_eq_zero] at h
        exact h.symm
      have h := hform (hhigh.trans (le_add_of_nonneg_right hR.nonneg)) v
      rw [hsmul, hPv] at h
      rwa [← inner_self_eq_norm_sq (𝕜 := ℂ)])
    (fun u hu ↦ by
      have h1 : (⟪u, T ((1 - P) * (X - F)) u⟫_ℂ).re = (⟪u, (T (X + R) - T (F + R)) u⟫_ℂ).re := by
        rw [map_mul, mul_apply_eq_comp,
          ← hP.one_sub.isSelfAdjoint.isHermitian.inner_toEuclideanCLM_left, hfix hu, ← map_sub,
          add_sub_add_right_eq_sub]
      have h2 : (⟪u, T ((F + R) * (F + R)) u⟫_ℂ).re = ‖T (F + R) u‖ ^ 2 := by
        rw [map_mul, mul_apply_eq_comp, ← hFRh.inner_toEuclideanCLM_left]
        exact inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [← h1, ← h2, ← hsmul]
      exact hform (hlow.trans (smul_le_smul_of_nonneg_left hsq (by positivity))) u)
    hw hcw (by positivity) (by linarith)
  rwa [show 2 * (2 * β ^ 2 / (t / 2) + 2 / t * (w + β) ^ 2) =
    (8 * β ^ 2 + 4 * (w + β) ^ 2) / t by field_simp; ring] at key

open ManyBody.BondInteraction (five_region_original_bond_data
  pairwise_commute_sum_internal_consecutive_regions) in
/-- The chain Hamiltonian is the sum of a positive shifted interval term, a positive term commuting
with it, the at most two terms crossing the ends of the interval, and a scalar within twelve below
the ground energy. ALVV, arXiv:1602.08828v2, `eq:decomp-1`, lines 1168–1183. -/
private theorem exists_interval_decomposition {L q p r : ℕ} [NeZero q]
    (hpr : p ≤ r) (hrL : r ≤ L) (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) (hH : Φ.hamiltonian.IsHermitian)
    {A : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hAdef : A = ∑ i ∈ Finset.univ.filter
      (fun i : Fin (L - 1) ↦ p ≤ i.val ∧ i.val + 1 < r), Φ.term i)
    (hA : A.IsHermitian) {ε' : ℝ} (hlo : minEigenvalue hA - 10 ≤ ε')
    (hhi : ε' ≤ minEigenvalue hA) :
    ∃ (R Y : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (s : ℝ),
      (A - (ε' : ℂ) • 1).PosSemidef ∧ R.PosSemidef ∧ Commute (A - (ε' : ℂ) • 1) R ∧
      Y.PosSemidef ∧ ‖Y‖ ≤ 2 ∧ Φ.hamiltonian - (s : ℂ) • 1 = (A - (ε' : ℂ) • 1) + R + Y ∧
      s ≤ minEigenvalue hH ∧ minEigenvalue hH ≤ s + 12 := by
  classical
  let k : Fin 6 → ℕ := ![0, p, r, r, r, L]
  obtain ⟨hk, -, -, -, hY, hYJ, -, hsum⟩ :=
    five_region_original_bond_data L q p r r r hpr le_rfl le_rfl hrL Φ h0 h1
  obtain ⟨e, E0, x, z, hHc, hx1, hx, he, hz1, hz, hElow, hE0, hE2, -⟩ :=
    exists_interval_physical_scaled_soft_truncation_residual L q p r (NeZero.pos q) hpr hrL Φ h0 h1
  have hcomm := pairwise_commute_sum_internal_consecutive_regions k hk Φ
  have hJ2 := Fin.card_filter_two_cut_crossing_le L p r
  simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hY hYJ hsum hJ2
  generalize (∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦ i.val + 1 = p ∨ i.val + 1 = r),
    Φ.term i) = Y at hY hYJ hsum
  let I : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
    ∑ i ∈ Finset.univ.filter
      (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
  have hAI : A = I 1 := hAdef
  replace hsum : Φ.hamiltonian = ∑ j, I j + Y := hsum
  replace hx : I 1 *ᵥ x = (e 1 : ℂ) • x := hx 1
  replace he : ∀ j, (I j - (e j : ℂ) • 1).PosSemidef := he
  replace hcomm : Pairwise fun i j ↦ Commute (I i) (I j) := hcomm
  clear_value I
  subst hAI
  have he1 : minEigenvalue hA = e 1 + 0 :=
    hA.minEigenvalue_eq_add_of_centered_ground 0 (e 1) x hx1
      (by simpa only [Complex.ofReal_zero, zero_smul, sub_zero] using hx)
      (by simpa only [Complex.ofReal_zero, zero_smul, sub_zero] using he 1)
  have hE : minEigenvalue hH = E0 + ∑ j, e j :=
    hH.minEigenvalue_eq_add_of_centered_ground _ E0 z hz1 hz hElow
  have hes : ∑ j, e j = e 1 + ∑ j ∈ Finset.univ.erase 1, e j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Fin 5))).symm
  have hscalar (a : ℂ) (M : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) : Commute (a • 1) M :=
    (Commute.one_left M).smul_left a
  refine ⟨∑ j ∈ Finset.univ.erase 1, (I j - (e j : ℂ) • 1), Y,
    ε' + ∑ j ∈ Finset.univ.erase 1, e j, ?_, posSemidef_sum _ fun j _ ↦ he j, ?_, hY, ?_, ?_,
    by linarith, by linarith⟩
  · have h : ((e 1 - ε' : ℝ) : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) + (I 1 -
        (e 1 : ℂ) • 1) = I 1 - (ε' : ℂ) • 1 := by
      rw [Complex.ofReal_sub, sub_smul]
      abel
    rw [← h]
    refine PosSemidef.add (PosSemidef.one.smul ?_) (he 1)
    exact_mod_cast (by linarith : (0 : ℝ) ≤ e 1 - ε')
  · refine Commute.sub_left ?_ (hscalar _ _)
    refine Commute.sum_right _ _ _ fun j hj ↦ Commute.sub_right ?_ (hscalar _ _).symm
    exact hcomm (Finset.ne_of_mem_erase hj).symm
  · refine ((CStarAlgebra.norm_le_iff_le_algebraMap Y (Nat.cast_nonneg _) hY.nonneg).mpr
      ?_).trans (by exact_mod_cast hJ2)
    simpa only [Algebra.algebraMap_eq_smul_one] using hYJ
  · rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Fin 5))]
    simp only [Finset.sum_sub_distrib, ← Finset.sum_smul, Complex.ofReal_sum, Complex.ofReal_add,
      add_smul]
    abel

/-- **Eigenvalues of the soft-truncated chain Hamiltonian.** Let `H` be a nearest-neighbour chain
with terms between `0` and `1`, let `A` be the sum of the terms inside an interval, let `ε'` be
within ten below the ground energy of `A`, and replace `A` by its soft truncation of order at least
two at the scale `t ≥ 4 (η + 14)`. The soft-truncated operator has at least as many eigenvalues up
to every `c` as `H`, and for `c` at most the ground energy of `H` plus `η` it has at most as many
as `H` has up to `c + (32 + 4 (η + 14) ^ 2) / t`.

ALVV, arXiv:1602.08828v2, `lem:exp-approx`, lines 1195–1202, with an argument that does not use the
energy estimate `eq:exp-approx-0`. -/
theorem finrank_spectralSpanLE_softHamiltonian {L q p r : ℕ} [NeZero q]
    (hpr : p ≤ r) (hrL : r ≤ L) (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) (hH : Φ.hamiltonian.IsHermitian)
    {A Hs : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hAdef : A = ∑ i ∈ Finset.univ.filter
      (fun i : Fin (L - 1) ↦ p ≤ i.val ∧ i.val + 1 < r), Φ.term i)
    (hA : A.IsHermitian) {ε' t η : ℝ} {m : ℕ} (hlo : minEigenvalue hA - 10 ≤ ε')
    (hhi : ε' ≤ minEigenvalue hA) (hm : 2 ≤ m) (hη : 0 ≤ η) (htη : 4 * (η + 14) ≤ t)
    (hHs : Hs = Φ.hamiltonian - A + (ε' : ℂ) • 1 +
      cfc (Real.softTruncation t m) (A - (ε' : ℂ) • 1)) :
    ∃ hS : Hs.IsHermitian, ∀ c : ℝ,
      Module.finrank ℂ (Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues c) ≤
        Module.finrank ℂ (Submodule.spectralSpanLE hS.eigenvectorBasis hS.eigenvalues c) ∧
      (c ≤ minEigenvalue hH + η →
        Module.finrank ℂ (Submodule.spectralSpanLE hS.eigenvectorBasis hS.eigenvalues c) ≤
          Module.finrank ℂ (Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues
            (c + (32 + 4 * (η + 14) ^ 2) / t))) := by
  obtain ⟨R, Y, s, hX, hR, hXR, hY, hY2, hsplit, hs, hs12⟩ :=
    exists_interval_decomposition hpr hrL Φ h0 h1 hH hAdef hA hlo hhi
  have ht : 0 < t := by linarith
  have hsplit' : Hs - (s : ℂ) • 1 =
      cfc (Real.softTruncation t m) (A - (ε' : ℂ) • 1) + R + Y := by
    have h : Φ.hamiltonian = A - (ε' : ℂ) • 1 + R + Y + (s : ℂ) • 1 := sub_eq_iff_eq_add.mp hsplit
    rw [hHs, h]
    abel
  have hSsum := ((cfc_predicate (Real.softTruncation t m) (A - (ε' : ℂ) • 1) :
    IsSelfAdjoint _).isHermitian.add hR.isHermitian).add hY.isHermitian
  have hsh : ((s : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)).IsHermitian :=
    isHermitian_one.smul (by simp [isSelfAdjoint_iff])
  have hS : Hs.IsHermitian := by
    rw [← sub_add_cancel Hs ((s : ℂ) • 1), hsplit']
    exact hSsum.add hsh
  have hle : Hs ≤ Φ.hamiltonian := by
    rw [← sub_le_sub_iff_right ((s : ℂ) • 1), hsplit, hsplit']
    gcongr
    exact (hX.softTruncation_hard_bounds t m ht (by omega)).2
  refine ⟨hS, fun c ↦ ⟨?_, fun hc ↦ ?_⟩⟩
  · refine Submodule.finrank_le_finrank_spectralSpanLE (toEuclideanCLM (𝕜 := ℂ) Hs)
      hS.eigenvectorBasis hS.eigenvalues hS.toEuclideanCLM_eigenvectorBasis fun v hv ↦ ?_
    have h1 := (Matrix.le_iff.mp hle).re_inner_toEuclideanCLM_nonneg v
    rw [map_sub, _root_.sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg] at h1
    exact h1.trans (Submodule.re_inner_apply_le_of_mem_spectralSpanLE hH.eigenvectorBasis
      hH.eigenvalues (toEuclideanCLM (𝕜 := ℂ) Φ.hamiltonian : EuclideanSpace ℂ (Fin L → Fin q) →L[ℂ]
        EuclideanSpace ℂ (Fin L → Fin q)) hH.toEuclideanCLM_eigenvectorBasis c hv)
  · have key {M M' : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ} (hM : M.IsHermitian)
        (hM' : M'.IsHermitian) (h : M = (A - (ε' : ℂ) • 1) + R + Y)
        (h' : M' = cfc (Real.softTruncation t m) (A - (ε' : ℂ) • 1) + R + Y) :
        Module.finrank ℂ (Submodule.spectralSpanLE hM'.eigenvectorBasis hM'.eigenvalues (c - s)) ≤
          Module.finrank ℂ (Submodule.spectralSpanLE hM.eigenvectorBasis hM.eigenvalues
            (c - s + (8 * 2 ^ 2 + 4 * (η + 12 + 2) ^ 2) / t)) := by
      subst h h'
      exact finrank_spectralSpanLE_softTruncation_le hX hR hXR hY hY2 hm (by linarith)
        (by linarith) ht (by linarith) hM hM'
    have h := key (hH.sub hsh) (hS.sub hsh) hsplit hsplit'
    rw [show c - s + (8 * 2 ^ 2 + 4 * (η + 12 + 2) ^ 2) / t =
      c + (32 + 4 * (η + 14) ^ 2) / t - s by ring] at h
    rwa [hS.spectralSpanLE_sub_smul_one s c, hH.spectralSpanLE_sub_smul_one s] at h

/-- Counting the eigenvalues in a closed window: the spectral span has as its dimension the number
of indices in the window. -/
private theorem finrank_spectralSpanLE_eq_card {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : OrthonormalBasis ι ℂ E) (a : ι → ℝ) (c : ℝ) :
    Module.finrank ℂ (Submodule.spectralSpanLE b a c) = (Finset.univ.filter (a · ≤ c)).card := by
  classical
  rw [Submodule.spectralSpanLE, Set.image_eq_range, ← Fintype.card_subtype]
  exact finrank_span_eq_card (b.orthonormal.linearIndependent.comp Subtype.val
    Subtype.val_injective)

/-- Two finite families of reals whose counting functions satisfy `N ≤ N'` everywhere and
`N' c ≤ N (c + ε)` for `c ≤ μ + γ`: if the first family consists of `μ` and of values at least
`μ + γ`, both attained, then the second has as many values near `μ` as the first, no value between
`μ` and `μ + γ - ε`, and a value between `μ + γ - ε` and `μ + γ`. -/
private theorem gap_of_card_le {ι : Type*} [Fintype ι] {a a' : ι → ℝ} {μ γ ε : ℝ} (hεγ : ε < γ)
    (hε : 0 ≤ ε)
    (hup : ∃ i, a i = μ + γ) (hgap : ∀ i, a i = μ ∨ μ + γ ≤ a i)
    (hle : ∀ c, (Finset.univ.filter (a · ≤ c)).card ≤ (Finset.univ.filter (a' · ≤ c)).card)
    (hge : ∀ c ≤ μ + γ,
      (Finset.univ.filter (a' · ≤ c)).card ≤ (Finset.univ.filter (a · ≤ c + ε)).card) :
    (∀ i, (μ - ε ≤ a' i ∧ a' i ≤ μ) ∨ μ + γ - ε ≤ a' i) ∧
      (∃ i, μ + γ - ε ≤ a' i ∧ a' i ≤ μ + γ) ∧
      (Finset.univ.filter (a' · ≤ μ)).card = (Finset.univ.filter (a · ≤ μ)).card := by
  classical
  have hlt {f : ι → ℝ} {x y : ℝ} {i : ι} (hx : x < f i) (hy : f i ≤ y) :
      (Finset.univ.filter (f · ≤ x)).card < (Finset.univ.filter (f · ≤ y)).card := by
    refine Finset.card_lt_card ⟨fun j hj ↦ ?_, fun h ↦ ?_⟩
    · simp only [Finset.mem_filter_univ] at hj ⊢
      exact hj.trans (hx.le.trans hy)
    · exact absurd (Finset.mem_filter_univ i |>.mp (h (Finset.mem_filter_univ i |>.mpr hy)))
        (not_le.mpr hx)
  have hwin {c : ℝ} (hc : c < μ + γ) :
      (Finset.univ.filter (a · ≤ c)).card ≤ (Finset.univ.filter (a · ≤ μ)).card := by
    refine Finset.card_le_card fun j hj ↦ ?_
    simp only [Finset.mem_filter_univ] at hj ⊢
    exact (hgap j).elim le_of_eq fun h ↦ absurd (h.trans hj) (not_le.mpr hc)
  have heq : (Finset.univ.filter (a' · ≤ μ)).card = (Finset.univ.filter (a · ≤ μ)).card :=
    le_antisymm ((hge μ (by linarith)).trans (hwin (by linarith))) (hle μ)
  have hdich (i : ι) : (μ - ε ≤ a' i ∧ a' i ≤ μ) ∨ μ + γ - ε ≤ a' i := by
    by_contra! h
    rcases le_or_gt (a' i) μ with hi | hi
    · have hlow : a' i < μ - ε := not_le.mp fun h' ↦ absurd (h.1 h') (not_lt.mpr hi)
      have h0 : (Finset.univ.filter (a · ≤ a' i + ε)).card = 0 := by
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ↦ not_le.mpr ?_)
        rcases hgap j with hj | hj <;> linarith
      have h1 := (hge (a' i) (by linarith)).trans_eq h0
      exact Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp h1))
        (Finset.mem_univ i) le_rfl
    · have h1 := (hge (a' i) (by linarith)).trans (hwin (by linarith [h.2]))
      exact absurd (heq ▸ hlt hi le_rfl) (not_lt.mpr h1)
  refine ⟨hdich, ?_, heq⟩
  obtain ⟨i, hi⟩ := hup
  have h1 : (Finset.univ.filter (a' · ≤ μ)).card < (Finset.univ.filter (a' · ≤ μ + γ)).card :=
    heq ▸ (hlt (by linarith) hi.le).trans_le (hle _)
  obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
  simp only [Finset.mem_filter_univ] at hj hj'
  exact ⟨j, (hdich j).resolve_left fun h ↦ hj' h.2, hj⟩

/-- **The gap after soft truncation.** Let `H` be a nearest-neighbour chain with terms between `0`
and `1`, with least eigenvalue `μ` of any multiplicity and next eigenvalue `μ + γ`. Replace the sum
`A` of the terms inside an interval by its soft truncation of order at least two above an `ε'`
within ten below the ground energy of `A`. There is a universal constant `C` such that for
`t ≥ C (γ + 1 / γ)` the resulting operator has as many eigenvalues in `[μ - γ / 4, μ]`, with
multiplicity, as `H` has at `μ`; its other eigenvalues are at least `μ + 3 γ / 4`, and one of them
is at most `μ + γ`.

For `γ ≤ 1` the hypothesis is `t = Ω(1 / γ)`, as in ALVV, arXiv:1602.08828v2, `lem:exp-approx`,
line 1201. A gap above one needs a ground energy of multiplicity at least `q`. -/
theorem exists_softHamiltonian_cluster_gap : ∃ C : ℝ, 0 < C ∧
    ∀ {L q p r : ℕ} [NeZero q], p ≤ r → r ≤ L → ∀ Φ : ManyBody.BondInteraction L q,
    (∀ i, 0 ≤ Φ.term i) → (∀ i, Φ.term i ≤ 1) → ∀ (hH : Φ.hamiltonian.IsHermitian)
    {A Hs : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ},
    A = ∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦ p ≤ i.val ∧ i.val + 1 < r), Φ.term i →
    ∀ (hA : A.IsHermitian) {ε' t μ γ : ℝ} {m : ℕ}, minEigenvalue hA - 10 ≤ ε' →
    ε' ≤ minEigenvalue hA → 2 ≤ m → 0 < γ → C * (γ + 1 / γ) ≤ t →
    μ ∈ spectrum ℝ Φ.hamiltonian → μ + γ ∈ spectrum ℝ Φ.hamiltonian →
    (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = μ ∨ μ + γ ≤ z) →
    Hs = Φ.hamiltonian - A + (ε' : ℂ) • 1 +
      cfc (Real.softTruncation t m) (A - (ε' : ℂ) • 1) →
    ∃ hS : Hs.IsHermitian,
      (∀ z ∈ spectrum ℝ Hs, z ∈ Set.Icc (μ - γ / 4) μ ∨ μ + 3 * γ / 4 ≤ z) ∧
      (∃ z ∈ spectrum ℝ Hs, z ∈ Set.Icc (μ + 3 * γ / 4) (μ + γ)) ∧
      Module.finrank ℂ (Submodule.spectralSpanLE hS.eigenvectorBasis hS.eigenvalues μ) =
        Module.finrank ℂ (Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues μ) := by
  refine ⟨3500, by norm_num, ?_⟩
  intro L q p r _ hpr hrL Φ h0 h1 hH A Hs hAdef hA ε' t μ γ m hlo hhi hm hγ hCt hμ hμγ hgap hHs
  have h2 : 2 ≤ γ + 1 / γ := by
    rw [← sub_nonneg, show γ + 1 / γ - 2 = (γ - 1) ^ 2 / γ by field_simp; ring]
    positivity
  have hinv : 0 < 1 / γ := by positivity
  have ht : 0 < t := by linarith
  have hε : (32 + 4 * (γ + 14) ^ 2) / t ≤ γ / 4 := by
    rw [div_le_iff₀ ht]
    have h := mul_le_mul_of_nonneg_left hCt hγ.le
    have h3 : γ * (3500 * (γ + 1 / γ)) = 3500 * γ ^ 2 + 3500 := by field_simp
    nlinarith [sq_nonneg (γ - 1)]
  have hmin : minEigenvalue hH = μ := by
    refine Matrix.IsHermitian.minEigenvalue_eq_of_mem_spectrum_of_le hH μ hμ fun z hz ↦ ?_
    rcases hgap z hz with h | h <;> linarith
  obtain ⟨hS, hcount⟩ := finrank_spectralSpanLE_softHamiltonian (η := γ) hpr hrL Φ h0 h1 hH hAdef hA
    hlo hhi hm hγ.le (by linarith) hHs
  simp only [finrank_spectralSpanLE_eq_card] at hcount
  rw [hmin] at hcount
  rw [hH.spectrum_real_eq_range_eigenvalues] at hμγ hgap
  rw [Set.forall_mem_range] at hgap
  obtain ⟨g1, g2, g3⟩ := gap_of_card_le (a' := hS.eigenvalues) (ε := γ / 4) (by linarith)
    (by positivity) hμγ hgap (fun c ↦ (hcount c).1) fun c hc ↦ ((hcount c).2 hc).trans
      (Finset.card_le_card fun j hj ↦ by
        simp only [Finset.mem_filter_univ] at hj ⊢
        linarith)
  have e34 : μ + γ - γ / 4 = μ + 3 * γ / 4 := by ring
  rw [e34] at g1 g2
  refine ⟨hS, ?_, ?_, ?_⟩
  · simpa only [hS.spectrum_real_eq_range_eigenvalues, Set.forall_mem_range, Set.mem_Icc]
      using g1
  · obtain ⟨i, hi⟩ := g2
    exact ⟨_, hS.eigenvalues_mem_spectrum_real i, hi⟩
  · simpa only [finrank_spectralSpanLE_eq_card] using g3

/-- **The gap of the soft-truncated Hamiltonian.** Let `H` be a nearest-neighbour chain with terms
between `0` and `1`, with a unique ground state of energy `μ` and spectral gap `γ`. There is a
universal constant `C` such that, for truncation order at least two and scale `t ≥ C / γ`, the
soft-truncated Hamiltonian has a unique ground state and a spectral gap between `γ / 2` and `2 γ`.
Here `γ ≤ 1`, by the logarithmic bound on the gap. ALVV, arXiv:1602.08828v2, `lem:exp-approx`,
line 1201. -/
theorem exists_softHamiltonian_spectral_gap : ∃ C : ℝ, 0 < C ∧
    ∀ {L q p r : ℕ} [NeZero q], p ≤ r → r ≤ L → ∀ Φ : ManyBody.BondInteraction L q,
    (∀ i, 0 ≤ Φ.term i) → (∀ i, Φ.term i ≤ 1) → ∀ (hH : Φ.hamiltonian.IsHermitian)
    {A Hs : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ},
    A = ∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦ p ≤ i.val ∧ i.val + 1 < r), Φ.term i →
    ∀ (hA : A.IsHermitian) {ε' t μ γ : ℝ} {m : ℕ}, minEigenvalue hA - 10 ≤ ε' →
    ε' ≤ minEigenvalue hA → 2 ≤ m → 0 < γ → C / γ ≤ t →
    μ ∈ spectrum ℝ Φ.hamiltonian → μ + γ ∈ spectrum ℝ Φ.hamiltonian →
    (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = μ ∨ μ + γ ≤ z) →
    Module.finrank ℂ (Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues μ) = 1 →
    Hs = Φ.hamiltonian - A + (ε' : ℂ) • 1 +
      cfc (Real.softTruncation t m) (A - (ε' : ℂ) • 1) →
    ∃ (hS : Hs.IsHermitian) (μ' γ' : ℝ), γ / 2 ≤ γ' ∧ γ' ≤ 2 * γ ∧
      μ' ∈ spectrum ℝ Hs ∧ μ' + γ' ∈ spectrum ℝ Hs ∧
      (∀ z ∈ spectrum ℝ Hs, z = μ' ∨ μ' + γ' ≤ z) ∧
      Module.finrank ℂ (Submodule.spectralSpanLE hS.eigenvectorBasis hS.eigenvalues μ') = 1 := by
  obtain ⟨C, hC, h⟩ := exists_softHamiltonian_cluster_gap
  refine ⟨2 * C, by positivity, ?_⟩
  intro L q p r _ hpr hrL Φ h0 h1 hH A Hs hAdef hA ε' t μ γ m hlo hhi hm hγ hCt hμ hμγ hgap
    huniq hHs
  have hγ1 : γ ≤ 1 := by
    have h := Φ.gap_le_one_add_log_div_log L q h0 h1 μ (μ + γ) γ hμ hμγ (by linarith) hgap
    simpa only [huniq, Nat.cast_one, Real.log_one, zero_div, add_zero] using h
  replace hCt : C * (γ + 1 / γ) ≤ t := by
    have h1 : γ ≤ 1 / γ := hγ1.trans (one_le_one_div hγ hγ1)
    calc C * (γ + 1 / γ) ≤ C * (1 / γ + 1 / γ) := by gcongr
      _ = 2 * C / γ := by ring
      _ ≤ t := hCt
  obtain ⟨hS, g1, ⟨z, hz, hz1, hz2⟩, g3⟩ :=
    h hpr hrL Φ h0 h1 hH hAdef hA hlo hhi hm hγ hCt hμ hμγ hgap hHs
  rw [huniq, finrank_spectralSpanLE_eq_card] at g3
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp g3
  simp only [Finset.ext_iff, Finset.mem_filter_univ, Finset.mem_singleton] at hi
  have hiμ : hS.eigenvalues i ≤ μ := (hi i).mpr rfl
  have hlow : μ - γ / 4 ≤ hS.eigenvalues i := by
    rcases g1 _ (hS.eigenvalues_mem_spectrum_real i) with h | h
    · exact h.1
    · linarith
  -- The least eigenvalue above `μ`.
  rw [hS.spectrum_real_eq_range_eigenvalues] at g1 hz ⊢
  rw [Set.forall_mem_range] at g1
  obtain ⟨j0, rfl⟩ := hz
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image (Finset.univ.filter (μ < hS.eigenvalues ·))
    hS.eigenvalues ⟨j0, Finset.mem_filter_univ j0 |>.mpr (by linarith)⟩
  rw [Finset.mem_filter_univ] at hj
  have hj1 : μ + 3 * γ / 4 ≤ hS.eigenvalues j :=
    (g1 j).resolve_left fun h ↦ absurd h.2 (not_le.mpr hj)
  have hj2 : hS.eigenvalues j ≤ μ + γ :=
    (hjmin j0 (Finset.mem_filter_univ j0 |>.mpr (by linarith))).trans hz2
  refine ⟨hS, hS.eigenvalues i, hS.eigenvalues j - hS.eigenvalues i, by linarith, by linarith,
    ⟨i, rfl⟩, ⟨j, by ring⟩, ?_, ?_⟩
  · rw [Set.forall_mem_range]
    intro l
    rcases le_or_gt (hS.eigenvalues l) μ with hl | hl
    · exact Or.inl (congrArg _ ((hi l).mp hl))
    · rw [add_sub_cancel]
      exact Or.inr (hjmin l (Finset.mem_filter_univ l |>.mpr hl))
  · rw [finrank_spectralSpanLE_eq_card, Finset.card_eq_one]
    refine ⟨i, Finset.ext fun l ↦ ?_⟩
    rw [Finset.mem_filter_univ, Finset.mem_singleton]
    exact ⟨fun hl ↦ (hi l).mp (hl.trans hiμ), fun hl ↦ hl ▸ le_rfl⟩

end TNLean.MPS.AreaLaw
