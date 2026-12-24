/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Parameter.SpectralWindowPrecision
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Module
public import QICLean.Spectral.Filter.SoftTruncationHighProjection
public import QICLean.Spectral.Filter.ShiftedSoftHardTruncation
public import QICLean.ManyBody.Hamiltonian.Chain.ConsecutiveRegions
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.SoftTruncation.SoftFamilyResiduals
public import QICLean.Analysis.Subspace.ViableSubspace
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.SoftTruncationMPOAccuracy
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalIntervalTransport
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.RetainedCoreFamilies
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
public import QICLean.ManyBody.Sites.Twirl
public import TNLean.MPS.Operator.Periodic.TraceChainHermitian
public import QICLean.Analysis.Norm.PrincipalSubmatrixNorm
public import QICLean.Analysis.Parameter.SoftRegionalEnergyParameters

/-!
# Scalar budgets for physical soft clusters

A bound on the crossing bonds gives residual budgets independent of the
selected soft ground energy. A uniform norm ceiling then fixes the precision
of a Hermitian approximation before its actual spectral windows are known.
These are numerical auxiliaries for ALVV, arXiv:1602.08828v2,
`t:aisefficient`, lines 1373–1420. The residual and perturbation estimates
retain the corrections in `docs/paper-gaps/alvv16_soft_regional_residuals.tex`
and `docs/paper-gaps/alvv16_cluster_approximation.tex`.

It also contains the following results.

* `TNLean.MPS.AreaLaw.ALVV.norm_five_region_soft_three_bulk_le`: bounds for the complete five-region
  soft Hamiltonian.
* `TNLean.MPS.AreaLaw.ALVV.exists_five_region_soft_uniform_clusters`: physical soft clusters with
  uniform numerical precision.
-/

@[expose] public section

section SoftClusterPrecisionSection

section SoftClusterPrecision

namespace TNLean.MPS.AreaLaw.ALVV

private theorem residual_budget_mono {C U V T t : ℝ} {m : ℕ}
    (hC4 : C ≤ 4) (hUV : U ≤ V) :
    3 * (8 * C * Real.exp (-(T - U) / 8) + (t / (m : ℝ)) * (T / t) ^ m) ≤
      3 * (32 * Real.exp (-(T - V) / 8) + (t / (m : ℝ)) * (T / t) ^ m) := by
  gcongr
  · linarith only [hC4]

/-- Coarse residual conditions imply the actual forward and reverse budgets,
without dependence on the selected soft ground energy. Numerical auxiliary
to ALVV, arXiv:1602.08828v2, `t:aisefficient`, lines 1373–1420. -/
theorem soft_cluster_scalar_residual_budgets {C E mu g T0 T1 t tau : ℝ} {m : ℕ}
    (hC4 : C ≤ 4) (hEC : E ≤ C) (hmu : -30 ≤ mu) (hg : 0 < g)
    (hT0 : g / 40 + 24 ≤ T0) (ht : 156 + 2 * g ≤ t)
    (hT1 : 156 + 2 * g ≤ T1)
    (hO : 3 * (32 * Real.exp (-(T0 - g / 40 - 24) / 8) +
      (t / (m : ℝ)) * (T0 / t) ^ m) ≤ tau * g / 1000000)
    (hR : 3 * (32 * Real.exp (-(T1 - 156 - 2 * g) / 8) +
      (t / (m : ℝ)) * (T1 / t) ^ m) ≤ tau * g / 1000000) :
    let U := 2 * (E - mu + 19 * g / 20 + 30 + 3 * C + 2)
    g / 40 + 3 * C + 12 ≤ T0 ∧ U ≤ t ∧ U ≤ T1 ∧
      3 * (8 * C * Real.exp (-(T0 - g / 40 - 3 * C - 12) / 8) +
        (t / (m : ℝ)) * (T0 / t) ^ m) ≤ tau * g / 1000000 ∧
      3 * (8 * C * Real.exp (-(T1 - U) / 8) +
        (t / (m : ℝ)) * (T1 / t) ^ m) ≤ tau * g / 1000000 := by
  intro U
  have hU : U ≤ 156 + 2 * g := by
    dsimp only [U]
    linarith only [hEC, hmu, hC4, hg]
  refine ⟨by linarith only [hC4, hT0], hU.trans ht, hU.trans hT1, ?_, ?_⟩
  · refine le_trans ?_ hO
    simpa only [sub_add_eq_sub_sub] using
      (residual_budget_mono (T := T0) (t := t) (m := m)
        (U := g / 40 + 3 * C + 12) (V := g / 40 + 24) hC4
        (by linarith only [hC4]))
  · refine le_trans ?_ hR
    simpa only [sub_add_eq_sub_sub] using
      (residual_budget_mono (T := T1) (t := t) (m := m)
        (U := U) (V := 156 + 2 * g) hC4 hU)

/-- One explicit precision controls both literal spectral-window counts,
using only a norm ceiling and the original centered energy interval.
Numerical auxiliary to ALVV, arXiv:1602.08828v2, `t:aisefficient`,
lines 1412–1420, with the corrected finite-window comparison. -/
theorem soft_cluster_actual_window_losses {A M E g tau : ℝ}
    (hA : 0 ≤ A) (hAM : A ≤ M) (hE0 : 0 ≤ E) (hE4 : E ≤ 4)
    (hg : 0 < g) (htau : 0 < tau) :
    let xi := min 1 (tau * g ^ 2 / (20000 * (M + g + 8)))
    let V := A + xi
    let nLo := ⌈((E + g / 20) - min (E + g / 20 - 1) (-V)) / (2 * xi)⌉₊
    let nHi := ⌈((E + 3 * g / 4) - min (E + 3 * g / 4 - 1) (-V)) / (2 * xi)⌉₊
    0 < xi ∧ xi ≤ 1 ∧
      (nLo : ℝ) * (2 * xi) ^ 2 / (g / 5 + xi) ^ 2 ≤ tau / 400 ∧
      (nHi : ℝ) * (2 * xi) ^ 2 / (g / 5 + xi) ^ 2 ≤ tau / 400 := by
  intro xi V nLo nHi
  obtain ⟨hxi, hxi1, _hbudget, huniform⟩ :=
    Real.soft_cluster_window_precision_parameters (hA.trans hAM) hg htau
  refine ⟨hxi, hxi1, ?_, ?_⟩
  · exact (Real.finite_window_loss_le_envelope hA hAM
      (by positivity : 0 ≤ E + g / 20)
      (by linarith only [hE4, hg] : E + g / 20 ≤ 4 + g)
      hxi (by positivity : 0 < g / 5)).trans huniform
  · exact (Real.finite_window_loss_le_envelope hA hAM
      (by positivity : 0 ≤ E + 3 * g / 4)
      (by linarith only [hE4, hg] : E + 3 * g / 4 ≤ 4 + g)
      hxi (by positivity : 0 < g / 5)).trans huniform

end TNLean.MPS.AreaLaw.ALVV

end SoftClusterPrecision

section FiveRegionSoftNorm

/-!
## Bounds for the complete five-region soft Hamiltonian

The three softened bulk regions retain their estimated scalar centers.
The two intervening windows and the crossing bonds remain unchanged.
The upper bound retains the logarithmic harmonic cap of each soft term.

Auxiliary to ALVV, arXiv:1602.08828v2, `def:soft-trunc` and
`t:aisefficient`, lines 1178–1185 and 1348–1392.
**Local fix (harmonic cap):** The upper bound retains `1 + log m`, rather
than the false printed `log m` cap. The estimated scalar centers and all
five original regional minima remain in the actual Hamiltonian. See
https://sirui-lu.com/QICLean/paper-gaps/alvv16_soft_truncation_log_bound.pdf
and `docs/paper-gaps/alvv16_soft_regional_residuals.tex`.
-/

open ManyBody (interval)

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.ALVV

private theorem three_bulk_soft_cap {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Fin 5 → Matrix σ σ ℂ) (e p : Fin 5 → ℝ)
    (Y : Matrix σ σ ℂ) (t a b c : ℝ) (m : ℕ)
    (he : ∀ j, 0 ≤ e j)
    (hpu : ∀ j ∈ ({0, 2, 4} : Finset (Fin 5)), p j ≤ e j)
    (hX : ∀ j ∈ ({0, 2, 4} : Finset (Fin 5)),
      (A j - (p j : ℂ) • 1).PosSemidef)
    (ht : 0 < t) (hm : 1 ≤ m)
    (hA1 : A 1 ≤ a • 1) (hA3 : A 3 ≤ b • 1) (hY : Y ≤ c • 1) :
    (∑ j, ((if j ∈ ({0, 2, 4} : Finset (Fin 5)) then (p j : ℂ) • 1 +
      cfc (Real.softTruncation t m) (A j - (p j : ℂ) • 1) else A j) - (e j : ℂ) • 1)) + Y ≤
      (a + 3 * (t * (1 + Real.log (m : ℝ))) + b + c) • 1 := by
  let cap : ℝ := t * (1 + Real.log (m : ℝ))
  with_reducible_and_instances
    have hraw (j : Fin 5) (d : ℝ) (hd : A j ≤ d • 1) :
        A j - (e j : ℂ) • 1 ≤ d • 1 :=
      (sub_le_self (A j) (by
        simpa only [Complex.coe_smul] using
          smul_nonneg (he j) (zero_le_one : (0 : Matrix σ σ ℂ) ≤ 1))).trans hd
  have hsoft (j : Fin 5) (hj : j ∈ ({0, 2, 4} : Finset (Fin 5))) :
      (p j : ℂ) • (1 : Matrix σ σ ℂ) +
        cfc (Real.softTruncation t m) (A j - (p j : ℂ) • 1) - (e j : ℂ) • 1 ≤ cap • 1 := by
    refine le_trans ?_ ((hX j hj).cfc_softTruncation_le_scalar t m ht hm)
    apply sub_le_iff_le_add.mpr
    simpa only [Complex.coe_smul, add_comm] using
      add_le_add_left
        (smul_le_smul_of_nonneg_right (hpu j hj)
          (zero_le_one : (0 : Matrix σ σ ℂ) ≤ 1))
        (cfc (Real.softTruncation t m) (A j - (p j : ℂ) • 1))
  have hpoint (j : Fin 5) :
      ((if j ∈ ({0, 2, 4} : Finset (Fin 5)) then (p j : ℂ) • 1 +
        cfc (Real.softTruncation t m) (A j - (p j : ℂ) • 1) else A j) -
        (e j : ℂ) • 1) ≤ (![cap, a, cap, b, cap] j) • 1 := by
    fin_cases j
    · simpa using hsoft 0 (by decide)
    · simpa using hraw 1 a hA1
    · simpa using hsoft 2 (by decide)
    · simpa using hraw 3 b hA3
    · simpa using hsoft 4 (by decide)
  refine le_trans (_root_.add_le_add (Finset.sum_le_sum (fun j _ ↦ hpoint j)) hY) ?_
  apply le_of_eq
  simp only [cap, ← Finset.sum_smul, Fin.sum_univ_five]
  norm_num
  module

/-- The actual three-bulk soft Hamiltonian has a uniform norm ceiling
from the original bonds, their window widths, and the same supplied
attained regional minima. No spectral gap, residual, norm bound or second
choice of regional minima is assumed. Auxiliary to ALVV,
arXiv:1602.08828v2, `def:soft-trunc` and `t:aisefficient`,
lines 1178–1185 and 1348–1392. -/
theorem norm_five_region_soft_three_bulk_le {L q k1 k2 k3 k4 ell : ℕ}
    (h12 : k1 ≤ k2) (h23 : k2 ≤ k3) (h34 : k3 ≤ k4) (h4L : k4 ≤ L)
    (hwindow1 : k2 - k1 ≤ 2 * ell) (hwindow3 : k4 - k3 ≤ 2 * ell)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let k : Fin 6 → ℕ := ![0, k1, k2, k3, k4, L]
    let I := fun j : Fin 5 ↦ Finset.univ.filter
      (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ)
    let A := fun j : Fin 5 ↦ ∑ i ∈ I j, Φ.term i
    let J := Finset.univ.filter
      (fun i : Fin (L - 1) ↦ i.val + 1 ∈ ({k1, k2, k3, k4} : Finset ℕ))
    let Y := ∑ i ∈ J, Φ.term i
    ∀ (e : Fin 5 → ℝ) (x : (Fin L → Fin q) → ℂ),
      star x ⬝ᵥ x = 1 →
      (∀ j, A j *ᵥ x = (e j : ℂ) • x) →
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) →
    ∀ (p : Fin 5 → ℝ) (t : ℝ) (m : ℕ),
      (∀ j ∈ ({0, 2, 4} : Finset (Fin 5)), e j - 10 ≤ p j) →
      (∀ j ∈ ({0, 2, 4} : Finset (Fin 5)), p j ≤ e j) → 0 < t → 1 ≤ m →
      let B := ∑ j, ((if j ∈ ({0, 2, 4} : Finset (Fin 5)) then (p j : ℂ) • 1 +
        cfc (Real.softTruncation t m) (A j - (p j : ℂ) • 1) else A j) - (e j : ℂ) • 1)
      let G := B + Y
      ‖G‖ ≤ 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34 := by
  classical
  intro k I A J Y e x hx hxe he p t m hpl hpu ht hm B G
  obtain ⟨hk, _hR, _hAs, hA, hY, hYcap, hJ, _hsum⟩ :=
    ManyBody.BondInteraction.five_region_original_bond_data L q k1 k2 k3 k4 h12 h23 h34 h4L Φ h0 h1
  have he0 (j : Fin 5) : 0 ≤ e j :=
    (hA j).1.nonneg_of_normalized_eigenvector (e j) x (hxe j) hx
  have hcomm : Pairwise fun i j : Fin 5 ↦ Commute (A i) (A j) :=
    ManyBody.BondInteraction.pairwise_commute_sum_internal_consecutive_regions k hk Φ
  let S : Finset (Fin 5) := {0, 2, 4}
  obtain ⟨hBpos, _hBle, _hBA, _hproj⟩ := softTruncation_commuting_family_bounds
    A e p S (fun j ↦ (hA j).1.isHermitian) (fun j ↦ le_iff.mpr (he j))
    hpl hpu hcomm t m ht hm
  change (B + ((10 * (S.card : ℝ) : ℝ) : ℂ) • 1).PosSemidef at hBpos
  have hD : 10 * (S.card : ℝ) = 30 := by norm_num [S]
  have hBpos30 : (B + (30 : ℂ) • 1).PosSemidef := by
    simpa only [hD, Complex.ofReal_ofNat] using hBpos
  have hGshift : (G + (30 : ℂ) • 1).PosSemidef := by
    rw [show G + (30 : ℂ) • 1 = (B + (30 : ℂ) • 1) + Y by
      dsimp only [G]
      abel]
    exact hBpos30.add hY
  have hlower : -((30 : ℝ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)) ≤ G :=
    neg_le_iff_add_nonneg.mpr (by
      rw [← Complex.coe_smul]
      simpa only [Complex.ofReal_ofNat, add_comm] using hGshift.nonneg)
  have hG : G.IsHermitian := by
    have hscalar : ((30 : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)).IsHermitian :=
      isHermitian_one.smul (by simp [IsSelfAdjoint])
    simpa only [add_sub_cancel_right] using hGshift.isHermitian.sub hscalar
  have hX (j : Fin 5) (hj : j ∈ S) : (A j - (p j : ℂ) • 1).PosSemidef := by
    have hpe : (p j : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) ≤
        (e j : ℂ) • 1 := by
      simpa only [Complex.coe_smul] using smul_le_smul_of_nonneg_right (hpu j hj)
        (zero_le_one : (0 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) ≤ 1)
    exact le_iff.mp (hpe.trans (le_iff.mpr (he j)))
  have hc1 : (I 1).card ≤ 2 * ell :=
    (ManyBody.card_internal_bonds_le L k1 k2).trans ((Nat.sub_le _ _).trans hwindow1)
  have hc3 : (I 3).card ≤ 2 * ell :=
    (ManyBody.card_internal_bonds_le L k3 k4).trans ((Nat.sub_le _ _).trans hwindow3)
  have hcap1 : A 1 ≤ (2 * (ell : ℝ)) • 1 :=
    (hA 1).2.trans (smul_le_smul_of_nonneg_right (by exact_mod_cast hc1) zero_le_one)
  have hcap3 : A 3 ≤ (2 * (ell : ℝ)) • 1 :=
    (hA 3).2.trans (smul_le_smul_of_nonneg_right (by exact_mod_cast hc3) zero_le_one)
  have hcapY : Y ≤ (4 : ℝ) • 1 :=
    hYcap.trans (smul_le_smul_of_nonneg_right (by exact_mod_cast hJ) zero_le_one)
  let cap := t * (1 + Real.log (m : ℝ))
  let upper := 3 * cap + 4 * (ell : ℝ) + 4
  have hupper : G ≤ upper • 1 := by
    have hcap := three_bulk_soft_cap A e p Y t (2 * (ell : ℝ)) (2 * (ell : ℝ)) 4 m
      he0 hpu hX ht hm hcap1 hcap3 hcapY
    have hcoeff : 2 * (ell : ℝ) + 3 * (t * (1 + Real.log (m : ℝ))) +
        2 * (ell : ℝ) + 4 = upper := by dsimp only [upper, cap]; ring
    simpa only [hcoeff] using hcap
  have hupper0 : 0 ≤ upper := by
    have hlog := Real.log_natCast_nonneg m
    dsimp only [upper, cap]
    positivity
  have : Nonempty (Fin L → Fin q) := by
    by_contra hne
    have : IsEmpty (Fin L → Fin q) := not_nonempty_iff.mp hne
    simp only [dotProduct, Fintype.sum_empty, zero_ne_one] at hx
  have hnorm : ‖G‖ ≤ max 30 upper := by
    have hmax := IsSelfAdjoint.norm_le_max_of_le_of_le hlower hupper hG.isSelfAdjoint
    simpa only [norm_neg, norm_smul, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hupper0, show |(30 : ℝ)| = 30 by norm_num] using hmax
  calc
    ‖G‖ ≤ max 30 upper := hnorm
    _ ≤ upper + 30 := max_le (by linarith only [hupper0]) (by linarith only)
    _ = 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34 := by
      dsimp only [upper, cap]
      ring

end TNLean.MPS.AreaLaw.ALVV

end FiveRegionSoftNorm

section FiveRegionSoftUniformClusters

/-!
## Physical soft clusters with uniform numerical precision

One construction of the original regional minima is retained throughout.
The three bulk regions are softened and the two windows remain unchanged.
The norm ceiling and residual budgets depend only on the prescribed scalar
parameters. They imply the two actual finite-window comparisons for every
Hermitian approximation at the displayed precision.

This is a corrected auxiliary for ALVV, arXiv:1602.08828v2,
`t:aisefficient`, lines 1373–1420. **Scope restriction (numerical budgets):**
The soft order, scale and residual cutoffs satisfy explicit scalar inequalities.
Their existence and the final improving-family construction are separate
steps. No soft gap or subspace comparison is assumed. See
`docs/paper-gaps/alvv16_soft_regional_residuals.tex` and
`docs/paper-gaps/alvv16_cluster_approximation.tex`.
-/

open ManyBody (interval)

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.ALVV

open Classical in
/-- Uniform scalar residual conditions and an explicit norm precision give
an actual invariant low cluster of each Hermitian approximation, of the
original full ground-space dimension. The regional minima are selected once,
before every center and soft parameter. Auxiliary to ALVV,
arXiv:1602.08828v2, `t:aisefficient`, lines 1373–1420. -/
theorem exists_five_region_soft_uniform_clusters {L q k1 k2 k3 k4 ell : ℕ}
    (hq : 0 < q) (h12 : k1 ≤ k2) (h23 : k2 ≤ k3)
    (h34 : k3 ≤ k4) (h4L : k4 ≤ L)
    (hwindow1 : k2 - k1 ≤ 2 * ell) (hwindow3 : k4 - k3 ≤ 2 * ell)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let k : Fin 6 → ℕ := ![0, k1, k2, k3, k4, L]
    let I := fun j : Fin 5 ↦ Finset.univ.filter
      (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ)
    let A := fun j : Fin 5 ↦ Φ.partialHamiltonian (I j)
    let J := Finset.univ.filter
      (fun i : Fin (L - 1) ↦ i.val + 1 ∈ ({k1, k2, k3, k4} : Finset ℕ))
    let Y := Φ.partialHamiltonian J
    J.card ≤ 4 ∧ ∃ (e : Fin 5 → ℝ) (x : (Fin L → Fin q) → ℂ) (E : ℝ),
      star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧ 0 ≤ E ∧ E ≤ (J.card : ℝ) ∧
      ∀ (p : Fin 5 → ℝ) (t : ℝ) (m : ℕ),
        (∀ j ∈ ({0, 2, 4} : Finset (Fin 5)), e j - 10 ≤ p j) →
        (∀ j ∈ ({0, 2, 4} : Finset (Fin 5)), p j ≤ e j) → 0 < t → 2 ≤ m →
        let G := (∑ j, ((if j ∈ ({0, 2, 4} : Finset (Fin 5)) then (p j : ℂ) • 1 +
          cfc (Real.softTruncation t m) (A j - (p j : ℂ) • 1) else A j) - (e j : ℂ) • 1)) + Y
        let M := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
        G.IsHermitian ∧ ‖G‖ ≤ M ∧
        let Hraw := Φ.hamiltonian
        let hRaw : Hraw.IsHermitian :=
          (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
        ∀ mu0 g tau T0 T1 : ℝ, mu0 ∈ spectrum ℝ Hraw → 0 < g →
          0 < tau → tau ≤ 1 →
          (∀ z ∈ spectrum ℝ Hraw, z = mu0 ∨ mu0 + g ≤ z) →
          g / 40 + 24 ≤ T0 → 156 + 2 * g ≤ t → 156 + 2 * g ≤ T1 →
          3 * (32 * Real.exp (-(T0 - g / 40 - 24) / 8) +
            (t / (m : ℝ)) * (T0 / t) ^ m) ≤ tau * g / 1000000 →
          3 * (32 * Real.exp (-(T1 - 156 - 2 * g) / 8) +
            (t / (m : ℝ)) * (T1 / t) ^ m) ≤ tau * g / 1000000 →
          let xi := min 1 (tau * g ^ 2 / (20000 * (M + g + 8)))
          let original := Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues mu0
          0 < xi ∧ xi ≤ 1 ∧ E + ∑ j, e j = mu0 ∧
          ∀ (Bhat : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
            (hBhat : Bhat.IsHermitian), ‖G - Bhat‖ ≤ xi →
            let target := Submodule.spectralSpanLE hBhat.eigenvectorBasis hBhat.eigenvalues
              (E + g / 4)
            target = Submodule.spectralSpanLE hBhat.eigenvectorBasis hBhat.eigenvalues
                (E + 3 * g / 4) ∧
              Module.finrank ℂ target = Module.finrank ℂ original ∧
              Submodule.IsCloseTo (3 * tau / 200) target original ∧
              Submodule.IsCloseTo (3 * tau / 200) original target := by
  intro k I A J Y
  obtain ⟨hJ, e, x, z, E, hx, hxe, he, hz, hHz, hE, hE0, hEC,
    hH, bH, aH, hEigH, hfamily⟩ :=
    exists_five_region_soft_clusters hq h12 h23 h34 h4L Φ h0 h1
  refine ⟨hJ, e, x, E, hx, hxe, he, hE0, hEC, ?_⟩
  intro p t m hpl hpu ht hm G M
  obtain ⟨mu, w, hG, hBpos, hGH, hw, hGw, hGlow, hmuD, hmuE, hmuC,
    bG, aG, hEigG, hforward, hreverse, hclusters⟩ :=
      hfamily {0, 2, 4} p t m hpl hpu ht hm
  change G.IsHermitian at hG
  have hnorm : ‖G‖ ≤ M := norm_five_region_soft_three_bulk_le
    h12 h23 h34 h4L hwindow1 hwindow3 Φ h0 h1
    e x hx hxe he p t m hpl hpu ht (by omega)
  refine ⟨hG, hnorm, ?_⟩
  intro Hraw hRaw mu0 g tau T0 T1 hmu0 hg htau htau1 hgap
    hT0 htt hT1 hO hR xi original
  have hC4 : (J.card : ℝ) ≤ 4 := by exact_mod_cast hJ
  have hmu30 : -30 ≤ mu := by
    norm_num at hmuD
    exact hmuD
  obtain ⟨hT0actual, htactual, hT1actual, hOactual, hRactual⟩ :=
    soft_cluster_scalar_residual_budgets hC4 hEC hmu30 hg hT0 htt hT1 hO hR
  have hS : ({0, 2, 4} : Finset (Fin 5)).card = 3 := by decide
  simp only [hS, Nat.cast_ofNat, show (10 : ℝ) * 3 = 30 by norm_num] at hclusters
  obtain ⟨hshift, _hsoft, _hdim, _hsoftRaw, _hrawSoft, happrox⟩ :=
    hclusters mu0 g tau T0 T1 hmu0 hg htau htau1 hgap
      hT0actual htactual hT1actual hOactual hRactual
  obtain ⟨hxi, hxi1, hLo, hHi⟩ := soft_cluster_actual_window_losses
    (norm_nonneg G) hnorm hE0 (hEC.trans hC4) hg htau
  refine ⟨hxi, hxi1, hshift, ?_⟩
  intro Bhat hBhat herr target
  obtain ⟨hclosed, hdim, htargetOriginal, horiginalTarget⟩ :=
    happrox Bhat hBhat xi hxi herr
      (hLo.trans_lt (by linarith only [htau1] : tau / 400 < 1))
      (hHi.trans_lt (by linarith only [htau1] : tau / 400 < 1))
  refine ⟨hclosed, by convert hdim using 0, ?_, ?_⟩
  · exact htargetOriginal.of_le (by linarith only [hLo])
  · exact horiginalTarget.of_le (by linarith only [hHi])

end TNLean.MPS.AreaLaw.ALVV

end FiveRegionSoftUniformClusters

end SoftClusterPrecisionSection

section SoftGeneratedMiddleApproximation

/-!
## A native middle approximation of the same soft Hamiltonian

The middle soft term is approximated on its actual interval. A fixed exterior
configuration restricts the constructed operator tensors to that interval without
increasing their virtual dimension. Placing the resulting native matrix back on the
original chain preserves the error. The exterior soft terms and the two unchanged
windows are retained exactly.

These operator constructions support ALVV, arXiv:1602.08828v2,
`prop:Cheby-AGSP-eff` and `t:aisefficient`, source lines 1309–1333 and 1373–1420.
They do not assert a spectral gap, an improving family, or a running-time bound.

**Local fix (cluster selector and normalization):** the middle approximation uses
the corrected interaction-label cluster estimate and its energy normalization,
rather than the false printed physical-support estimate; see
`docs/paper-gaps/alvv16_cluster_approximation.tex`.
-/

open ManyBody (interval)

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

/-- The actual soft replacement of an interval has Hermitian native
operator tensors at any prescribed norm accuracy. The virtual dimension is
explicit. Its placement on the original chain approximates precisely the same
soft term. Auxiliary to ALVV, arXiv:1602.08828v2, `lem:exp-approx-eff`,
`prop:Cheby-AGSP-eff`, lines 1262–1268 and 1309–1333.

The lower energy is a scalar parameter satisfying the defining order condition;
no native Hamiltonian, heat approximation, operator tensor or rank bound is supplied. -/
theorem exists_native_soft_middle_mpo_approximation {N q l r m : ℕ}
    (hq : 0 < q) (hlr : l ≤ r) (hrL : r ≤ N + 1) (hm : 0 < m)
    (Φ : ManyBody.BondInteraction (N + 1) q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (p t xi : ℝ)
    (hlo : (p : ℂ) • 1 ≤ Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin N ↦ l ≤ i.val ∧ i.val + 1 < r)))
    (hscale : 3 * (m : ℝ) ≤ t) (hxi : 0 < xi) :
    let A := Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin N ↦ l ≤ i.val ∧ i.val + 1 < r))
    let P := (p : ℂ) • 1 + cfc (Real.softTruncation t m) (A - (p : ℂ) • 1)
    let sigma0 : Fin (N + 1) → Fin q := fun _ ↦ ⟨0, hq⟩
    let insert := insertInterval (L := r - l) l sigma0
    let eJ := intervalShiftOrderIso hlr hrL
    let W := t * (2 : ℝ) ^ (m + 1)
    let b := 2 * (Real.exp (1 / 3 : ℝ) - 1)
    let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
      Real.log (Real.log (1 + xi / W))) / (-Real.log b)⌉₊
    let bond := ((1 + N * q ^ 2) + (order ^ 2 * q ^ order) * (m + 1)) * 2
    ∃ (Acore : Fin (r - l) → MPOTensor q bond)
      (C0 : Matrix (Fin bond) (Fin bond) ℂ),
      let Z := MPOTensor.traceChainOperator Acore C0
      let Zphys := ManyBody.place (X := fun _ ↦ Fin q) (interval (N + 1) l r)
        (ManyBody.placeAlong (X := fun _ ↦ Fin q) eJ.toEquiv.toEmbedding Z)
      Z.IsHermitian ∧ Zphys.IsHermitian ∧
        P = ManyBody.place (X := fun _ ↦ Fin q) (interval (N + 1) l r)
          (ManyBody.placeAlong (X := fun _ ↦ Fin q) eJ.toEquiv.toEmbedding
            (P.submatrix insert insert)) ∧
        ‖P.submatrix insert insert - Z‖ ≤ xi ∧ ‖P - Zphys‖ ≤ xi := by
  classical
  intro A P sigma0 insert eJ W b order bond
  let Ψ := Φ.restrict fun i : Fin N ↦ l ≤ i.val ∧ i.val + 1 < r
  have hgs (i : Fin N) : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
      (Ψ.term i) {i.castSucc, i.succ} :=
    ManyBody.BondInteraction.term_mem_supportedOperators_chainBond Ψ i
  have hsumg : (∑ i, Ψ.term i) = A := ManyBody.Interaction.hamiltonian_restrict Φ _
  obtain ⟨Aglobal, hGlobal⟩ :=
    let hb : ∀ i : Fin N, 0 ≤ Ψ.term i ∧ Ψ.term i ≤ 1 := fun i ↦
      ⟨ManyBody.Interaction.restrict_term_nonneg (h0 i),
        ManyBody.Interaction.restrict_term_le_one (h1 i)⟩
    exists_softTruncatedHamiltonian_mpo_of_accuracy (N := N) (q := q) (m := m)
      (by omega) hm Ψ.term hgs
      (fun i ↦ (hb i).1.posSemidef.isHermitian)
      (fun i ↦ (CStarAlgebra.norm_le_one_iff_of_nonneg (Ψ.term i) (hb i).1).mpr (hb i).2)
      Finset.univ p t xi
      (hlo.trans_eq hsumg.symm) hscale hxi
  have hP : P.IsHermitian :=
    (isHermitian_one.smul (by simp [isSelfAdjoint_iff])).add
      (cfc_predicate (Real.softTruncation t m) (A - (p : ℂ) • 1))
  have hGlobalError : ‖P - MPOTensor.traceChainOperator Aglobal 1‖ ≤ xi := by
    change ‖((∑ i, Ψ.term i) - (∑ i, Ψ.term i) + (p : ℂ) • 1 +
      cfc (Real.softTruncation t m) ((∑ i, Ψ.term i) - (p : ℂ) • 1)) -
      MPOTensor.traceChainOperator Aglobal 1‖ ≤ xi at hGlobal
    rw [sub_self, zero_add, hsumg] at hGlobal
    exact hGlobal
  obtain ⟨Ah, hAh, hAhError⟩ :=
    MPOTensor.exists_hermitian_traceChainOperator_approximation (by omega) hP Aglobal hGlobalError
  have hPs : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
      P (interval (N + 1) l r) := by
    change _ ∈ ManyBody.supportedOperators _ _
    let V := ManyBody.supportedOperators (fun _ ↦ Fin q)
      (interval (N + 1) l r : Finset (Fin (N + 1)))
    have hAs : A ∈ V := ManyBody.BondInteraction.isSupportedOn_sum_internal_bonds (N + 1) q l r Φ
    have hp : (p : ℂ) • (1 : Matrix (Fin (N + 1) → Fin q)
        (Fin (N + 1) → Fin q) ℂ) ∈ V :=
      SMulMemClass.smul_mem _ (one_mem (ManyBody.supportedOperators _ _))
    exact (add_mem hp (ManyBody.cfc_mem_supportedOperators _ (sub_mem hAs hp)))
  obtain ⟨Acore, C0, _hZeq, hZ, hZphys, hRecon, hNativeError, hPlacedError⟩ :=
    exists_native_interval_slice_of_mpo_approximation hq hlr hrL P hPs Ah hAh xi hAhError
  refine ⟨Acore, C0, hZ, ?_, ?_, hNativeError, ?_⟩
  · simpa only [← ManyBody.placeAlong_subtype, ManyBody.placeAlong_placeAlong,
      eJ, insert, sigma0] using hZphys
  · simpa only [← ManyBody.placeAlong_subtype, ManyBody.placeAlong_placeAlong,
      eJ, insert, sigma0] using hRecon
  · simpa only [← ManyBody.placeAlong_subtype, ManyBody.placeAlong_placeAlong,
      eJ, insert, sigma0] using hPlacedError

/-- Replacing only the middle term by its constructed native approximation
preserves the exact exterior soft terms, all unchanged regions and the actual
crossing bonds. The resulting full matrix is Hermitian and has the requested
error from the same five-region soft Hamiltonian. Operator auxiliary to ALVV,
arXiv:1602.08828v2, `t:aisefficient`, source lines 1373–1420.

The regional shifts are arbitrary real scalars. The only lower-energy condition
needed for this representation is that of the middle soft term. In applications
the shifts and this condition are those already constructed by
`exists_five_region_soft_representation`; they are not chosen a second time. -/
theorem exists_five_region_soft_middle_mpo_approximation {N q k1 k2 k3 k4 m : ℕ}
    (hq : 0 < q) (h23 : k2 ≤ k3)
    (h34 : k3 ≤ k4) (h4L : k4 ≤ N + 1) (hm : 0 < m)
    (Φ : ManyBody.BondInteraction (N + 1) q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (e p : Fin 5 → ℝ) (S : Finset (Fin 5)) (h2S : 2 ∈ S)
    (t xi : ℝ)
    (hlo : (p 2 : ℂ) • 1 ≤ Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin N ↦ k2 ≤ i.val ∧ i.val + 1 < k3)))
    (hscale : 3 * (m : ℝ) ≤ t) (hxi : 0 < xi) :
    let k : Fin 6 → ℕ := ![0, k1, k2, k3, k4, N + 1]
    let A := fun j : Fin 5 ↦ Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin N ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ))
    let Y := Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin N ↦ i.val + 1 ∈ ({k1, k2, k3, k4} : Finset ℕ)))
    let F := fun j : Fin 5 ↦ (p j : ℂ) • 1 +
      cfc (Real.softTruncation t m) (A j - (p j : ℂ) • 1)
    let G := (∑ j, ((if j ∈ S then F j else A j) - (e j : ℂ) • 1)) + Y
    let eJ := intervalShiftOrderIso h23 (h34.trans h4L)
    let W := t * (2 : ℝ) ^ (m + 1)
    let b := 2 * (Real.exp (1 / 3 : ℝ) - 1)
    let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
      Real.log (Real.log (1 + xi / W))) / (-Real.log b)⌉₊
    let bond := ((1 + N * q ^ 2) + (order ^ 2 * q ^ order) * (m + 1)) * 2
    ∃ (Acore : Fin (k3 - k2) → MPOTensor q bond)
      (C0 : Matrix (Fin bond) (Fin bond) ℂ),
      let Z := MPOTensor.traceChainOperator Acore C0
      let Zphys := ManyBody.place (X := fun _ ↦ Fin q) (interval (N + 1) k2 k3)
        (ManyBody.placeAlong (X := fun _ ↦ Fin q) eJ.toEquiv.toEmbedding Z)
      let Ghat := (∑ j, ((if j = 2 then Zphys else
        if j ∈ S then F j else A j) - (e j : ℂ) • 1)) + Y
      Z.IsHermitian ∧ G.IsHermitian ∧ Ghat.IsHermitian ∧
        Ghat = G - F 2 + Zphys ∧ ‖G - Ghat‖ ≤ xi := by
  classical
  intro k A Y F G eJ W b order bond
  obtain ⟨Acore, C0, hZ, hZphys, _hRecon, _hNativeError, hMiddleError⟩ :=
    exists_native_soft_middle_mpo_approximation hq h23 (h34.trans h4L) hm
      Φ h0 h1 (p 2) t xi hlo hscale hxi
  let Z := MPOTensor.traceChainOperator Acore C0
  let Zphys := ManyBody.place (X := fun _ ↦ Fin q) (interval (N + 1) k2 k3)
    (ManyBody.placeAlong (X := fun _ ↦ Fin q) eJ.toEquiv.toEmbedding Z)
  change Z.IsHermitian at hZ
  change Zphys.IsHermitian at hZphys
  change ‖F 2 - Zphys‖ ≤ xi at hMiddleError
  have hA (j : Fin 5) : (A j).IsHermitian :=
    (show 0 ≤ A j from Finset.sum_nonneg fun i _ ↦ h0 i).posSemidef.isHermitian
  have hF (j : Fin 5) : (F j).IsHermitian :=
    (isHermitian_one.smul (by simp [isSelfAdjoint_iff])).add
      (cfc_predicate (Real.softTruncation t m) (A j - (p j : ℂ) • 1))
  have hG : G.IsHermitian := by
    apply Matrix.IsHermitian.add
    · apply isHermitian_sum
      intro j _
      apply Matrix.IsHermitian.sub
      · split_ifs
        · exact hF j
        · exact hA j
      · exact isHermitian_one.smul (by simp [isSelfAdjoint_iff])
    · exact isHermitian_sum _ (fun i _ ↦ (h0 i).posSemidef.isHermitian)
  let Ghat := (∑ j, ((if j = 2 then Zphys else
    if j ∈ S then F j else A j) - (e j : ℂ) • 1)) + Y
  have hreplace (j : Fin 5) :
      ((if j = 2 then Zphys else if j ∈ S then F j else A j) - (e j : ℂ) • 1) =
        ((if j ∈ S then F j else A j) - (e j : ℂ) • 1) +
          (if j = 2 then Zphys - F 2 else 0) := by
    by_cases hj : j = 2
    · subst j
      simp only [ite_true, ite_eq_left h2S]
      abel
    · simp only [ite_eq_right hj, add_zero]
  have hhat : Ghat = G - F 2 + Zphys := by
    have hsum : (∑ j, ((if j = 2 then Zphys else
        if j ∈ S then F j else A j) - (e j : ℂ) • 1)) =
        (∑ j, ((if j ∈ S then F j else A j) - (e j : ℂ) • 1)) + (Zphys - F 2) := by
      simp_rw [hreplace]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change (∑ j, ((if j = 2 then Zphys else
      if j ∈ S then F j else A j) - (e j : ℂ) • 1)) + Y = G - F 2 + Zphys
    rw [hsum]
    change _ = ((∑ j, ((if j ∈ S then F j else A j) - (e j : ℂ) • 1)) + Y) - F 2 + Zphys
    abel
  have hGhat : Ghat.IsHermitian := by
    rw [hhat]
    exact (hG.sub (hF 2)).add hZphys
  have hDifference : G - Ghat = F 2 - Zphys := by
    rw [hhat]
    abel
  exact ⟨Acore, C0, hZ, hG, hGhat, hhat,
    (congrArg norm hDifference).le.trans hMiddleError⟩

end TNLean.MPS.AreaLaw.ALVV

end SoftGeneratedMiddleApproximation

section PhysicalSoftMiddleCluster

/-!
## A native soft middle approximation with its actual spectral cluster

The soft order, scale and residual cutoff are selected before the chain.
One tuple of actual regional minima is then retained for every admissible
estimated center. The middle soft term has native operator tensors at an
explicit precision, and replacing this term produces an actual invariant
low spectral cluster of the original full ground-space dimension.

This is an existence auxiliary to ALVV, arXiv:1602.08828v2,
`prop:Cheby-AGSP-eff` and `t:aisefficient`, lines 1309–1333 and 1373–1420.
**Local fix (cluster approximation and residuals):** The construction uses
interaction-label cluster estimates and the corrected physical soft
residuals; see `docs/paper-gaps/alvv16_cluster_approximation.tex` and
`docs/paper-gaps/alvv16_soft_regional_residuals.tex`.
**Scope restriction (natural intervals and center dependence):** The interval
has two full collars and the operator tensors are chosen after the centers.
No center-independent family, adaptive measurability or running time is
asserted; see `docs/paper-gaps/alvv16_soft_regional_residuals.tex`.
-/

open ManyBody (interval)

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

open Classical in
/-- On the natural five-region geometry, actual native tensors approximate
the same middle soft term and give a Hermitian matrix with its own closed
low cluster. The scalar parameters precede the chain, the regional minima
precede every estimated center, and the tensors precede every original
ground spectral value. Auxiliary to ALVV, arXiv:1602.08828v2,
`prop:Cheby-AGSP-eff` and `t:aisefficient`, lines 1309–1333 and 1373–1420. -/
theorem exists_physical_soft_middle_cluster {g tau : ℝ}
    (hg : 0 < g) (htau : 0 < tau) (htau1 : tau ≤ 1) :
    ∃ (m : ℕ) (t T : ℝ), 2 ≤ m ∧ t = 3 * (m : ℝ) ∧
      156 + 2 * g ≤ t ∧ 156 + 2 * g ≤ T ∧ g / 40 + 24 ≤ T ∧
      3 * (32 * Real.exp (-(T - g / 40 - 24) / 8) +
        (t / m) * (T / t) ^ m) ≤ tau * g / 1000000 ∧
      3 * (32 * Real.exp (-(T - 156 - 2 * g) / 8) +
        (t / m) * (T / t) ^ m) ≤ tau * g / 1000000 ∧
    ∀ (N q ell a b : ℕ) (_hq : 2 ≤ q) (_hell : 1 ≤ ell)
      (_hab : a + 2 * ell ≤ b) (_hb : b + 2 * ell ≤ N),
      let M := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
      let xi := min 1 (tau * g ^ 2 / (20000 * (M + g + 8)))
      let W := t * (2 : ℝ) ^ (m + 1)
      let clusterBase := 2 * (Real.exp (1 / 3 : ℝ) - 1)
      let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
        Real.log (Real.log (1 + xi / W))) / (-Real.log clusterBase)⌉₊
      let bond := ((1 + N * q ^ 2) + (order ^ 2 * q ^ order) * (m + 1)) * 2
      ∀ (Φ : ManyBody.BondInteraction (N + 1) q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let cuts : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, N + 1]
      let I := fun j : Fin 5 ↦ Finset.univ.filter
        (fun i : Fin N ↦ cuts j.castSucc ≤ i.val ∧ i.val + 1 < cuts j.succ)
      let A := fun j : Fin 5 ↦ Φ.partialHamiltonian (I j)
      let crossings := Finset.univ.filter
        (fun i : Fin N ↦ i.val + 1 ∈
          ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
      let Y := Φ.partialHamiltonian crossings
      ∃ (e : Fin 5 → ℝ) (x : (Fin (N + 1) → Fin q) → ℂ) (E : ℝ),
        star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
        (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧ 0 ≤ E ∧ E ≤ 4 ∧
        ∀ (p : Fin 5 → ℝ),
          (∀ j ∈ ({0, 2, 4} : Finset (Fin 5)), e j - 10 ≤ p j) →
          (∀ j ∈ ({0, 2, 4} : Finset (Fin 5)), p j ≤ e j) →
          let F := fun j : Fin 5 ↦ (p j : ℂ) • 1 +
            cfc (Real.softTruncation t m) (A j - (p j : ℂ) • 1)
          let G := (∑ j, ((if j ∈ ({0, 2, 4} : Finset (Fin 5)) then F j else A j) -
            (e j : ℂ) • 1)) + Y
          G.IsHermitian ∧ ‖G‖ ≤ M ∧ 0 < xi ∧ xi ≤ 1 ∧ (p 2 : ℂ) • 1 ≤ A 2 ∧
          let hq0 : 0 < q := by omega
          let sigma0 : Fin (N + 1) → Fin q := fun _ ↦ ⟨0, hq0⟩
          let insert := insertInterval (L := (b + 1) - (a + 2 * ell))
            (a + 2 * ell) sigma0
          let eJ := intervalShiftOrderIso
            (by omega : a + 2 * ell ≤ b + 1) (by omega : b + 1 ≤ N + 1)
          ∃ (Acore : Fin ((b + 1) - (a + 2 * ell)) → MPOTensor q bond)
            (C0 : Matrix (Fin bond) (Fin bond) ℂ),
            let Z := MPOTensor.traceChainOperator Acore C0
            let Zphys := ManyBody.place (X := fun _ ↦ Fin q)
              (interval (N + 1) (a + 2 * ell) (b + 1))
              (ManyBody.placeAlong (X := fun _ ↦ Fin q) eJ.toEquiv.toEmbedding Z)
            let Ghat := G - F 2 + Zphys
            ∃ hGhat : Ghat.IsHermitian,
              Z.IsHermitian ∧ Zphys.IsHermitian ∧
              F 2 = ManyBody.place (X := fun _ ↦ Fin q)
                (interval (N + 1) (a + 2 * ell) (b + 1))
                (ManyBody.placeAlong (X := fun _ ↦ Fin q) eJ.toEquiv.toEmbedding
                  ((F 2).submatrix insert insert)) ∧
              ‖(F 2).submatrix insert insert - Z‖ ≤ xi ∧ ‖F 2 - Zphys‖ ≤ xi ∧
              Ghat = G - F 2 + Zphys ∧ ‖G - Ghat‖ ≤ xi ∧ ‖Ghat‖ ≤ M + xi ∧
              let Hraw := Φ.hamiltonian
              let hRaw : Hraw.IsHermitian :=
                (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
              ∀ mu0 : ℝ, mu0 ∈ spectrum ℝ Hraw →
                (∀ z ∈ spectrum ℝ Hraw, z = mu0 ∨ mu0 + g ≤ z) →
                E + ∑ j, e j = mu0 ∧
                let original := Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues mu0
                let target := Submodule.spectralSpanLE hGhat.eigenvectorBasis hGhat.eigenvalues
                  (E + g / 4)
                target = Submodule.spectralSpanLE hGhat.eigenvectorBasis hGhat.eigenvalues
                    (E + 3 * g / 4) ∧
                  Module.finrank ℂ target = Module.finrank ℂ original ∧
                  Submodule.IsCloseTo (3 * tau / 200) target original ∧
                  Submodule.IsCloseTo (3 * tau / 200) original target := by
  obtain ⟨m, t, T, hm, ht, hscale, hT, hTsmall, hO, hR⟩ :=
    Real.exists_soft_cluster_parameters hg htau
  refine ⟨m, t, T, hm, ht, hscale, hT, hTsmall, hO, hR, ?_⟩
  intro N q ell a b hq hell hab hb M xi W clusterBase order bond
    Φ h0 h1 cuts I A crossings Y
  obtain ⟨hcross, e, x, E, hx, hxe, he, hE0, hEC, hfamily⟩ :=
    exists_five_region_soft_uniform_clusters
      (L := N + 1) (q := q) (ell := ell)
      (k1 := a + 1) (k2 := a + 2 * ell) (k3 := b + 1) (k4 := b + 2 * ell)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) Φ h0 h1
  refine ⟨e, x, E, hx, hxe, he, hE0, hEC.trans (by exact_mod_cast hcross), ?_⟩
  intro p hpl hpu F G
  obtain ⟨hG, hnorm, hcomparison⟩ :=
    hfamily p t m hpl hpu (by linarith only [hscale, hg]) hm
  change G.IsHermitian at hG
  change ‖G‖ ≤ M at hnorm
  obtain ⟨hxi, hxi1, _hLo, _hHi⟩ := soft_cluster_actual_window_losses
    (norm_nonneg G) hnorm hE0 (hEC.trans (by exact_mod_cast hcross)) hg htau
  have hp2 : (p 2 : ℂ) • 1 ≤ A 2 :=
    (show (p 2 : ℂ) • (1 : Matrix (Fin (N + 1) → Fin q)
        (Fin (N + 1) → Fin q) ℂ) ≤ (e 2 : ℂ) • 1 from by
      simpa only [Complex.coe_smul] using
        smul_le_smul_of_nonneg_right (hpu 2 (by decide))
          (zero_le_one : (0 : Matrix (Fin (N + 1) → Fin q)
            (Fin (N + 1) → Fin q) ℂ) ≤ 1)).trans (Matrix.le_iff.mpr (he 2))
  refine ⟨hG, hnorm, hxi, hxi1, hp2, ?_⟩
  intro hq0 sigma0 insert eJ
  obtain ⟨Acore, C0, hZ, hZphys, hRecon, hNative, hPlaced⟩ :=
    exists_native_soft_middle_mpo_approximation
      (N := N) (q := q) (l := a + 2 * ell) (r := b + 1) (m := m)
      hq0 (by omega) (by omega) (by omega) Φ h0 h1
      (p 2) t xi hp2 ht.ge hxi
  refine ⟨Acore, C0, ?_⟩
  intro Z Zphys Ghat
  have hF2 : (F 2).IsHermitian :=
    (isHermitian_one.smul (by simp [isSelfAdjoint_iff])).add
      (cfc_predicate (Real.softTruncation t m) (A 2 - (p 2 : ℂ) • 1))
  have hGhat : Ghat.IsHermitian := (hG.sub hF2).add hZphys
  have hDifference : G - Ghat = F 2 - Zphys := by
    dsimp only [Ghat]
    abel
  change ‖F 2 - Zphys‖ ≤ xi at hPlaced
  have hError : ‖G - Ghat‖ ≤ xi := by
    simpa only [hDifference] using hPlaced
  have hNorm : ‖Ghat‖ ≤ M + xi :=
    (norm_le_norm_add_norm_sub G Ghat).trans (add_le_add hnorm hError)
  refine ⟨hGhat, hZ, hZphys, hRecon, hNative, hPlaced, rfl, hError, hNorm, ?_⟩
  intro Hraw hRaw mu0 hmu0 hgap
  obtain ⟨_hxi, _hxi1, hshift, happrox⟩ :=
    hcomparison mu0 g tau T T hmu0 hg htau htau1 hgap
      hTsmall hscale hT hO hR
  exact ⟨hshift, by convert happrox Ghat hGhat hError using 0⟩

end TNLean.MPS.AreaLaw.ALVV

end PhysicalSoftMiddleCluster
