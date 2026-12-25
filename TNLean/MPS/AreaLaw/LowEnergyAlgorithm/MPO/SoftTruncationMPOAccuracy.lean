/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Real.SoftTruncation
public import QICLean.ManyBody.Hamiltonian.Models
public import TNLean.MPS.Operator.Periodic.TraceChainOperator
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.OperatorMPOFromCutRank
import QICLean.Analysis.Real.GeometricOrderPolynomialBound
import TNLean.MPS.Operator.Periodic.TraceChainHermitian
import TNLean.MPS.Operator.Periodic.TraceChainLinearCombination
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A logarithmic cluster order for the actual soft-truncation MPO

A logarithmic ceiling chooses the actual cluster order from the error budget, for any base
dominating every heat-time base. Taking scale at least three times the positive order puts every
required heat time in the strict small-time regime. Supporting a corrected ALVV, arXiv:1602.08828v2,
`lem:exp-approx-eff`, lines 1262–1268.

## The actual soft-truncated Hamiltonian as an approximated operator chain

The selected regional terms are masked from the original nearest-neighbour family. The exterior sum
and scalar are represented exactly, and added to the directly constructed heat sum. Supporting a
corrected ALVV, arXiv:1602.08828v2, `lem:exp-approx-eff`, lines 1262–1268.

## An actual MPO for selected regional soft replacements

The same original nearest-neighbour interactions determine every regional sum, and only the
selected sums are replaced. Each soft replacement is approximated directly, its Hermitian part
is represented by actual tensors, and finite diagonal blocks assemble one Hermitian
approximation, whose bond depends on the number of replacements. That number may be zero. An
arbitrary real scalar shift is represented exactly.
This is an operator-representation auxiliary to ALVV, arXiv:1602.08828v2,
`t:aisefficient` and `t:aisgaplessefficient`, lines 1373–1392 and 1435–1442.

**Local fix (interaction-label cluster estimate):** These MPO constructions use the corrected
interaction-label cluster estimate (with original local terms and scalar shifts kept separate
where applicable) rather than the printed physical-support estimate, and assert no multi-region
original-Hamiltonian comparison, final GEN bounds, or computational running time; see
`docs/paper-gaps/alvv16_cluster_approximation.tex`. Applies to
`exists_softTruncation_mpo_of_accuracy_of_base`,
`exists_softTruncatedHamiltonian_mpo_of_accuracy_of_base`,
`exists_softTruncatedHamiltonian_mpo_of_accuracy`,
`exists_selected_regional_softTruncations_hermitian_mpo_of_accuracy`.

**Scope restriction (scale at least three times the order):** ALVV `lem:exp-approx-eff`, lines
1262–1268, allows any scale with `t′ < (ln 2/2) t`. `softHeat_base_bounds`,
`exists_softTruncatedHamiltonian_mpo_of_accuracy` and
`exists_selected_regional_softTruncations_hermitian_mpo_of_accuracy` take `t ≥ 3m`, while
`exists_softTruncation_mpo_of_accuracy_of_base` and
`exists_softTruncatedHamiltonian_mpo_of_accuracy_of_base` carry no such restriction. See
`docs/paper-gaps/alvv16_cluster_approximation.tex`.
-/

@[expose] public section

section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw

/-- The common heat-time ceiling is strictly inside the cluster-expansion
regime. Numerical auxiliary to ALVV, arXiv:1602.08828v2,
`lem:exp-approx-eff`, lines 1262–1268. -/
theorem softHeat_base_bounds :
    0 < 2 * (Real.exp (1 / 3 : ℝ) - 1) ∧ 2 * (Real.exp (1 / 3 : ℝ) - 1) < 1 := by
  have hl : (1 / 3 : ℝ) < Real.log (3 / 2) := by
    have h := Real.log_lt_sub_one_of_pos (x := (3 / 2 : ℝ)⁻¹)
      (by norm_num) (by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have he : Real.exp (1 / 3 : ℝ) < 3 / 2 :=
    (Real.exp_lt_exp.mpr hl).trans_eq (Real.exp_log (by norm_num))
  have h1 : 1 < Real.exp (1 / 3 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
  constructor <;> linarith

/-- A logarithmic cluster order built from any base `b` dominating the largest heat-time base
`2 (e^{m/t} - 1)` gives actual soft-truncation tensors at any prescribed accuracy. Supporting a
corrected ALVV, arXiv:1602.08828v2, `lem:exp-approx-eff`, lines 1262–1268. -/
theorem exists_softTruncation_mpo_of_accuracy_of_base {N q m : ℕ} (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
      (h i) {i.castSucc, i.succ})
    (hh : ∀ i, (h i).IsHermitian) (hnorm : ∀ i, ‖h i‖ ≤ 1)
    (eps t xi b : ℝ) (hlo : (eps : ℂ) • 1 ≤ ∑ i, h i) (ht : 0 < t) (hxi : 0 < xi)
    (hb0 : 0 < b) (hb1 : b < 1) (hbase : 2 * (Real.exp ((m : ℝ) / t) - 1) ≤ b) :
    let W := t * (2 : ℝ) ^ (m + 1)
    let r := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
      Real.log (Real.log (1 + xi / W))) / (-Real.log b)⌉₊
    ∃ A : Fin (N + 1) → MPOTensor q ((r ^ 2 * q ^ r) * (m + 1)),
      ‖cfc (Real.softTruncation t m) ((∑ i, h i) - (eps : ℂ) • 1) -
        MPOTensor.traceChainOperator A 1‖ ≤ xi := by
  intro W r
  have hbudget := Real.exponential_geometric_tail_order (N : ℝ) W b xi
    (by dsimp only [W]; positivity) hb0 hb1 hxi
  change 0 < r ∧ W * (Real.exp ((N : ℝ) ^ 2 * b ^ r) - 1) ≤ xi at hbudget
  obtain ⟨A, hA⟩ := exists_softTruncation_mpo_of_cluster_order (m := m) hq hbudget.1 h hs hh
    hnorm eps t hlo ht (hbase.trans hb1.le)
  refine ⟨A, hA.trans ?_⟩
  calc
    (t * (2 : ℝ) ^ (m + 1)) *
        (Real.exp ((N : ℝ) ^ 2 * (2 * (Real.exp ((m : ℝ) / t) - 1)) ^ r) - 1)
        ≤ W * (Real.exp ((N : ℝ) ^ 2 * b ^ r) - 1) := by
          dsimp only [W]
          gcongr
          exact mul_nonneg (by norm_num)
            (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
    _ ≤ xi := hbudget.2

end TNLean.MPS.AreaLaw

end

section

open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw

/-- A selected regional soft replacement and its exact exterior have actual operator tensors
at every prescribed accuracy, with the logarithmic cluster order built from any base `b`
dominating the largest heat-time base `2 (e^{m/t} - 1)`. Supporting a corrected ALVV,
arXiv:1602.08828v2, `def:soft-trunc` and `lem:exp-approx-eff`, lines 1178–1185 and 1262–1268. -/
theorem exists_softTruncatedHamiltonian_mpo_of_accuracy_of_base {N q m : ℕ}
    (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
      (h i) {i.castSucc, i.succ})
    (hh : ∀ i, (h i).IsHermitian) (hnorm : ∀ i, ‖h i‖ ≤ 1)
    (I : Finset (Fin N)) (eps t xi : ℝ) (hlo : (eps : ℂ) • 1 ≤ ∑ i ∈ I, h i)
    (b : ℝ) (ht : 0 < t) (hxi : 0 < xi) (hb0 : 0 < b) (hb1 : b < 1)
    (hbase : 2 * (Real.exp ((m : ℝ) / t) - 1) ≤ b) :
    let W := t * (2 : ℝ) ^ (m + 1)
    let r := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
      Real.log (Real.log (1 + xi / W))) / (-Real.log b)⌉₊
    ∃ A : Fin (N + 1) → MPOTensor q
        ((1 + N * q ^ 2) + (r ^ 2 * q ^ r) * (m + 1)),
      ‖((∑ i, h i) - (∑ i ∈ I, h i) + (eps : ℂ) • 1 +
          cfc (Real.softTruncation t m)
            ((∑ i ∈ I, h i) - (eps : ℂ) • 1)) -
        MPOTensor.traceChainOperator A 1‖ ≤ xi := by
  classical
  intro W r
  let g : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
    fun i ↦ if i ∈ I then h i else 0
  have hgs (i : Fin N) : ManyBody.IsSupportedOn (g i) {i.castSucc, i.succ} := by
    by_cases hi : i ∈ I
    · simpa only [g, ite_eq_left hi] using hs i
    · simp [g, hi, ManyBody.IsSupportedOn, ManyBody.IsSupportedOn]
  have hgh (i : Fin N) : (g i).IsHermitian := by
    by_cases hi : i ∈ I <;> simp [g, hi, hh i]
  have hgn (i : Fin N) : ‖g i‖ ≤ 1 := by
    by_cases hi : i ∈ I <;> simp [g, hi, hnorm i]
  have hgsum : (∑ i, g i) = ∑ i ∈ I, h i := by simp [g]
  obtain ⟨A, hA⟩ := exists_softTruncation_mpo_of_accuracy_of_base hq g hgs hgh hgn eps t xi b
    (by simpa only [hgsum] using hlo) ht hxi hb0 hb1 hbase
  rw [hgsum] at hA
  let f : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
    fun i ↦ if i ∈ Iᶜ then h i else 0
  have hfs (i : Fin N) : ManyBody.IsSupportedOn (f i) {i.castSucc, i.succ} := by
    by_cases hi : i ∈ Iᶜ
    · simpa only [f, ite_eq_left hi] using hs i
    · have hiI : i ∈ I := by simpa using hi
      simp [f, hiI, ManyBody.IsSupportedOn, ManyBody.IsSupportedOn]
  have hfsum : (∑ i, f i) = ∑ i ∈ Iᶜ, h i := by
    simp only [f, Finset.sum_ite_mem, Finset.univ_inter]
  have hcomp : (∑ i ∈ Iᶜ, h i) = (∑ i, h i) - ∑ i ∈ I, h i :=
    eq_sub_iff_add_eq.mpr (Finset.sum_compl_add_sum I h)
  obtain ⟨B, hB⟩ := exists_local_sum_add_scalar_mpo hq f hfs (eps : ℂ)
  rw [hfsum, hcomp] at hB
  obtain ⟨C, hC⟩ := MPOTensor.exists_traceChainOperator_add (by omega) B A
  refine ⟨C, ?_⟩
  rw [← hC, ← hB]
  convert hA using 1
  congr 1
  abel

/-- A selected regional soft replacement and its exact exterior have actual operator tensors
at every prescribed accuracy. The cluster order is an explicit logarithmic ceiling, and no
heat approximation or representation is supplied. Supporting a corrected ALVV,
arXiv:1602.08828v2, `def:soft-trunc` and `lem:exp-approx-eff`, lines 1178–1185 and 1262–1268. -/
theorem exists_softTruncatedHamiltonian_mpo_of_accuracy {N q m : ℕ}
    (hq : 1 ≤ q) (hm : 0 < m)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
      (h i) {i.castSucc, i.succ})
    (hh : ∀ i, (h i).IsHermitian) (hnorm : ∀ i, ‖h i‖ ≤ 1)
    (I : Finset (Fin N)) (eps t xi : ℝ) (hlo : (eps : ℂ) • 1 ≤ ∑ i ∈ I, h i)
    (hscale : 3 * (m : ℝ) ≤ t) (hxi : 0 < xi) :
    let W := t * (2 : ℝ) ^ (m + 1)
    let b := 2 * (Real.exp (1 / 3 : ℝ) - 1)
    let r := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
      Real.log (Real.log (1 + xi / W))) / (-Real.log b)⌉₊
    ∃ A : Fin (N + 1) → MPOTensor q
        ((1 + N * q ^ 2) + (r ^ 2 * q ^ r) * (m + 1)),
      ‖((∑ i, h i) - (∑ i ∈ I, h i) + (eps : ℂ) • 1 +
          cfc (Real.softTruncation t m)
            ((∑ i ∈ I, h i) - (eps : ℂ) • 1)) -
        MPOTensor.traceChainOperator A 1‖ ≤ xi := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hscale
  have hratio : (m : ℝ) / t ≤ 1 / 3 := (div_le_iff₀ ht).mpr (by linarith only [hscale])
  have hb := softHeat_base_bounds
  exact exists_softTruncatedHamiltonian_mpo_of_accuracy_of_base hq h hs hh hnorm I eps t xi hlo _
    ht hxi hb.1 hb.2 (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Real.exp_le_exp.mpr hratio) 1) (by norm_num))

/-- A selected family of the original regional sums has an actual Hermitian MPO
approximation. The same finite partial-replacement sum is represented; no regional MPO or
rank estimate is supplied. Auxiliary to ALVV, arXiv:1602.08828v2, `t:aisefficient`,
lines 1373–1392. -/
theorem exists_selected_regional_softTruncations_hermitian_mpo_of_accuracy
    {N q m v : ℕ} (hq : 1 ≤ q) (hm : 0 < m)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
      (h i) {i.castSucc, i.succ})
    (hh : ∀ i, (h i).IsHermitian) (hnorm : ∀ i, ‖h i‖ ≤ 1)
    (I : Fin v → Finset (Fin N)) (p : Fin v → ℝ) (S : Finset (Fin v))
    (t xi z : ℝ) (hlo : ∀ j ∈ S, (p j : ℂ) • 1 ≤ ∑ i ∈ I j, h i)
    (hscale : 3 * (m : ℝ) ≤ t) (hxi : 0 < xi) :
    let R := fun j ↦ ∑ i ∈ I j, h i
    let G := (∑ i, h i) + (z : ℂ) • 1 + ∑ j ∈ S, ((p j : ℂ) • 1 +
      cfc (Real.softTruncation t m) (R j - (p j : ℂ) • 1) - R j)
    let delta := xi / (max 1 S.card : ℕ)
    let W := t * (2 : ℝ) ^ (m + 1)
    let b := 2 * (Real.exp (1 / 3 : ℝ) - 1)
    let r := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
      Real.log (Real.log (1 + delta / W))) / (-Real.log b)⌉₊
    let D0 := 1 + N * q ^ 2
    let D := D0 + ((D0 + (r ^ 2 * q ^ r) * (m + 1)) * 2) * S.card
    ∃ T : Fin (N + 1) → MPOTensor q D,
      G.IsHermitian ∧ (MPOTensor.traceChainOperator T 1).IsHermitian ∧
      ‖G - MPOTensor.traceChainOperator T 1‖ ≤ xi := by
  classical
  intro R G delta W b r D0 D
  let H := ∑ i, h i
  let F := fun j : Fin v ↦ H - R j + (p j : ℂ) • 1 +
    cfc (Real.softTruncation t m) (R j - (p j : ℂ) • 1)
  let c : ℂ := 1 - (S.card : ℂ)
  let sel := S.equivFin.symm
  have hsum : ∑ j : Fin S.card, F (sel j) = ∑ j ∈ S, F j := by
    rw [← S.sum_attach]
    simpa only [Finset.attach_eq_univ] using sel.sum_comp fun j : S ↦ F j
  have hspos : 0 < ((max 1 S.card : ℕ) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 S.card))
  have hdelta : 0 < delta := div_pos hxi hspos
  have hH : H.IsHermitian := isHermitian_sum _ fun i _ ↦ hh i
  have hF (j : Fin v) : (F j).IsHermitian :=
    (((hH.sub (isHermitian_sum _ fun i _ ↦ hh i)).add
      (isHermitian_one.smul (by simp [isSelfAdjoint_iff]))).add
      (cfc_predicate (Real.softTruncation t m) (R j - (p j : ℂ) • 1)))
  have hconstruct (j : Fin S.card) :
      ∃ A : Fin (N + 1) → MPOTensor q ((D0 + (r ^ 2 * q ^ r) * (m + 1)) * 2),
        (MPOTensor.traceChainOperator A 1).IsHermitian ∧
          ‖F (sel j) - MPOTensor.traceChainOperator A 1‖ ≤ delta := by
    obtain ⟨A, hA⟩ := exists_softTruncatedHamiltonian_mpo_of_accuracy
      hq hm h hs hh hnorm (I (sel j)) (p (sel j)) t delta (hlo _ (sel j).property) hscale hdelta
    exact MPOTensor.exists_hermitian_traceChainOperator_approximation (by omega) (hF _) A hA
  choose A hA using hconstruct
  obtain ⟨B, hB⟩ := MPOTensor.exists_traceChainOperator_linearCombination
    (by omega) A (fun _ ↦ (1 : ℂ))
  simp only [one_smul] at hB
  obtain ⟨C, hC⟩ := exists_local_sum_add_scalar_mpo hq (fun i ↦ c • h i)
    (fun i ↦ show _ ∈ ManyBody.supportedOperators _ _ from SMulMemClass.smul_mem c (hs i)) (z : ℂ)
  rw [← Finset.smul_sum] at hC
  have hG : G = c • H + (z : ℂ) • 1 + ∑ j : Fin S.card, F (sel j) := by
    rw [hsum]
    dsimp only [G, F, c]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ]
    module
  have hcore : (c • H + (z : ℂ) • 1).IsHermitian :=
    (hH.smul (by simp [c, isSelfAdjoint_iff])).add
      (isHermitian_one.smul (by simp [isSelfAdjoint_iff]))
  obtain ⟨T, hT⟩ := MPOTensor.exists_traceChainOperator_add (by omega) C B
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [hG]
    exact hcore.add (isHermitian_sum _ (fun j _ ↦ hF _))
  · rw [← hT, ← hC, ← hB]
    exact hcore.add (isHermitian_sum _ (fun j _ ↦ (hA j).1))
  · rw [hG, ← hT, ← hC, ← hB, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _j : Fin S.card, delta := norm_sum_le_of_le _ fun j _ ↦ (hA j).2
      _ = (S.card : ℝ) * delta := by simp [nsmul_eq_mul]
      _ ≤ ((max 1 S.card : ℕ) : ℝ) * delta :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (le_max_right 1 S.card)) hdelta.le
      _ = xi := mul_div_cancel₀ xi hspos.ne'

end TNLean.MPS.AreaLaw

end

namespace TNLean.MPS.AreaLaw.ALVV

/-- Universal lower bound `1 / 5 ≤ -log (2 (exp (1 / 3) - 1))` on the cluster-expansion decay
exponent. Numerical auxiliary to ALVV, arXiv:1602.08828v2, Theorems `t:aisefficient`,
`t:aisgaplessefficient`, and `t:alg2`. -/
theorem neg_log_clusterBase_ge :
    (1 / 5 : ℝ) ≤ -Real.log (2 * (Real.exp (1 / 3 : ℝ) - 1)) := by
  have hbase : 0 < 2 * (Real.exp (1 / 3 : ℝ) - 1) :=
    mul_pos two_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num)))
  have hexp3 : Real.exp (1 / 3 : ℝ) < 1.4 := by
    have hpow : (Real.exp (1 / 3 : ℝ)) ^ 3 < (1.4 : ℝ) ^ 3 := by
      rw [← Real.exp_natCast_mul]
      simpa using Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < (1.4 : ℝ) ^ 3)
    by_contra hge
    push Not at hge
    linarith only [hpow, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.4) hge 3]
  have hlog : Real.log (2 * (Real.exp (1 / 3 : ℝ) - 1)) ≤ Real.log (4 / 5 : ℝ) :=
    Real.log_le_log hbase (by linarith only [hexp3])
  linarith only [hlog, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]

end TNLean.MPS.AreaLaw.ALVV
