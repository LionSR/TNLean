/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.ManyBody.Sites.RegionState
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import QICLean.Analysis.Order.WeylMonotonicity
import QICLean.Entropy.Classical.TailEntropy
import QICLean.Spectral.Eigenvalue.KyFanNorm
import TNLean.MPS.AreaLaw.ChebyshevAGSP.FrustrationFree.FrustrationFreeMPSApproximation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# All positive Schmidt moments of a frustration-free wire

Use the AKLV per-cut approximants at squared errors `exp (-(n+1) * 3 / α)`.
The sublinear logarithmic rank cost fits below `log K + 2 n log 2` for one `K`
independent of the wire length. This gives geometric tails with a ratio small
enough even at order `1/8`. Compare Huang, arXiv:1403.0327, Theorem 1.
-/

@[expose] public section

open Real Filter

namespace TNLean.MPS.AreaLaw.FilteredWires

private theorem log_absorption (u b t : ℝ) (hb : 0 ≤ b) (ht : 0 < t) :
    ∃ B : ℝ, ∀ z : ℝ, 1 ≤ z →
      z ^ (2 / 3 : ℝ) * (b * (u + log (z + 1))) ≤ B + t * z := by
  have hl := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)
  have hc : (fun _ : ℝ ↦ b * (u + log 2)) =o[atTop] (fun z : ℝ ↦ z ^ (1 / 3 : ℝ)) := by
    simpa only [Function.comp_def, id_eq] using
      (Asymptotics.isLittleO_const_id_atTop (b * (u + log 2))).comp_tendsto
        (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num))
  obtain ⟨A, hA⟩ := eventually_atTop.mp ((hc.add (hl.const_mul_left b)).def ht)
  let a := max A 1
  have ha : 1 ≤ a := le_max_right _ _
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  let B := a ^ (2 / 3 : ℝ) * (b * |u + log (a + 1)|)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B, fun z hz ↦ ?_⟩
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  rcases le_total z a with h | h
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg ht.le hz0.le))
    refine mul_le_mul_of_nonneg ?_ ?_ (by positivity) (by positivity)
    · exact rpow_le_rpow hz0.le h (by norm_num)
    · exact mul_le_mul_of_nonneg_left ((add_le_add_right
        (log_le_log (by positivity) (add_le_add_left h 1)) u).trans (le_abs_self _)) hb
  · have hlog : log (z + 1) ≤ log 2 + log z := by
      rw [← log_mul (by norm_num) hz0.ne']
      exact log_le_log (by positivity) (by linarith only [hz])
    have hsmall : b * (u + log (z + 1)) ≤ t * z ^ (1 / 3 : ℝ) := by
      have hh := hA z ((le_max_left A 1).trans h)
      change ‖b * (u + log 2) + b * log z‖ ≤ t * ‖z ^ (1 / 3 : ℝ)‖ at hh
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hz0.le _)] at hh
      refine le_trans ?_ ((le_abs_self _).trans hh)
      linarith only [mul_le_mul_of_nonneg_left hlog hb]
    refine le_trans (mul_le_mul_of_nonneg_left hsmall (by positivity)) ?_
    rw [mul_left_comm, ← rpow_add hz0, show (2 / 3 + 1 / 3 : ℝ) = 1 by norm_num, rpow_one]
    exact le_add_of_nonneg_left hB

private theorem exists_rank_scale {C g α : ℝ} (hC : 0 < C) (hg : 0 < g) (hα : 0 < α)
    (u : ℝ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (n D : ℕ),
      let z := log (128 / (exp (-(3 / α))) ^ (n + 1))
      log (D : ℝ) ≤ C * (u ^ 3 / g + (z ^ 2 / g) ^ ((1 : ℝ) / 3) * (u + log (z + 1))) →
        D ≤ K * 2 ^ (2 * n) := by
  obtain ⟨B, hB⟩ := log_absorption u (C / g ^ (1 / 3 : ℝ)) (α / 3)
    (by positivity) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (exp (C * (u ^ 3 / g) + B + α / 3 * log 128 + 1))
  have hk : 0 < (K : ℝ) := (exp_pos _).trans hK
  refine ⟨K, by exact_mod_cast Nat.one_le_of_lt (Nat.cast_pos.mp hk), ?_⟩
  intro n D z hD
  rcases D.eq_zero_or_pos with rfl | hD0
  · exact Nat.zero_le _
  have hz : z = log 128 + ((n : ℝ) + 1) * (3 / α) := by
    unfold z
    rw [log_div (by norm_num) (by positivity), log_pow, log_exp]
    push_cast
    ring
  have hz1 : 1 ≤ z := by
    have hl : 1 ≤ log 128 := by
      rw [show (128 : ℝ) = 2 ^ 7 by norm_num, log_pow]
      push_cast
      linarith only [log_two_gt_d9]
    rw [hz]
    exact hl.trans (le_add_of_nonneg_right (by positivity))
  have h := hB z hz1
  have he : (z ^ 2 / g) ^ ((1 : ℝ) / 3) = z ^ (2 / 3 : ℝ) / g ^ (1 / 3 : ℝ) := by
    have hz0 := zero_le_one.trans hz1
    rw [div_rpow (by positivity) hg.le, ← rpow_natCast_mul hz0]
    norm_num
  have hx : α / 3 * z = α / 3 * log 128 + n + 1 := by rw [hz]; field_simp; ring
  have hn : (n : ℝ) ≤ 2 * n * log 2 := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      (show 0 ≤ 2 * log 2 - 1 by linarith only [log_two_gt_d9])]
  rw [he] at hD
  rw [hx] at h
  have hk' := (lt_log_iff_exp_lt hk).mpr hK
  suffices (D : ℝ) ≤ K * 2 ^ (2 * n) by exact_mod_cast this
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hk.ne' (by positivity), log_pow]
  push_cast
  simp only [div_eq_mul_inv] at hD h hk'
  linarith only [h, hk', hD, hn]

private theorem ratio_lt_one {α : ℝ} (hα : 0 < α) :
    ((2 : ℝ) ^ 2) ^ (1 - α) * exp (-(3 / α)) ^ α < 1 := by
  rw [← exp_mul, neg_mul, div_mul_cancel₀ _ hα.ne', exp_neg, ← div_eq_mul_inv,
    div_lt_one (exp_pos _)]
  refine (rpow_le_self_of_one_le (by norm_num) (by linarith only [hα])).trans_lt ?_
  linarith only [add_one_lt_exp (show (3 : ℝ) ≠ 0 by norm_num)]

open Matrix ManyBody
open scoped MatrixOrder ComplexOrder

/-- Uniform power sums of the Schmidt probabilities at *every* cut, for every
`0 < α < 1`. The inputs are a frustration-free nearest-neighbour interaction
of positive contractions and a gap above the specified unit ground vector on
the full chain. No hypothesis is made about restrictions to intervals. -/
theorem exists_schmidt_moment_bound {q : ℕ} (hq : 2 ≤ q) {g α : ℝ} (hg : 0 < g)
    (hg1 : g ≤ 1) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℕ} (Φ : BondInteraction L q)
      (Ω : EuclideanSpace ℂ (Fin L → Fin q)),
      (∀ j, 0 ≤ Φ.term j) → (∀ j, Φ.term j ≤ 1) → ‖Ω‖ = 1 →
      Ω ∈ Φ.zeroSpace →
      (Φ.hamiltonian - (g : ℂ) •
        (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef →
      ∀ k : ℕ, k ≤ L →
        ∑ i, (regionState_isHermitian (X := fun _ ↦ Fin q)
          (interval L 0 k) Ω).eigenvalues₀ i ^ α ≤ C := by
  obtain ⟨C, hC, hcut⟩ := exists_aklv_frustrationFree_per_cut_approximation
  obtain ⟨K, hK, hscale⟩ := exists_rank_scale hC hg hα (1 + log q + log (1 / g))
  let x := exp (-(3 / α))
  have hx : 0 < x := exp_pos _
  have hx1 : x ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  refine ⟨max 1 ((K : ℝ) ^ (1 - α) / (1 - ((2 : ℝ) ^ 2) ^ (1 - α) * x ^ α)),
    le_max_left _ _, ?_⟩
  intro L Φ Ω h0 h1 hΩ hzero hgap k hk
  let H := regionState_isHermitian (X := fun _ ↦ Fin q) (interval L 0 k) Ω
  have hp := (regionState_posSemidef (X := fun _ ↦ Fin q) (interval L 0 k) Ω).eigenvalues₀_nonneg
  have hs : ∑ i, H.eigenvalues₀ i = 1 := by
    have h := H.sum_eigenvalues₀_filter_le 0
    rw [trace_regionState_eq_one hΩ, Complex.one_re] at h
    simpa only [Nat.zero_le, Finset.filter_true, Matrix.IsHermitian.kyFanNorm_zero,
      sub_zero] using h
  have hr : ((↑(2 : ℕ) : ℝ) ^ 2) ^ (1 - α) * x ^ α < 1 := by
    simpa [x] using ratio_lt_one hα
  refine le_trans ?_ (le_max_right _ _)
  have ht := Entropy.sum_rpow_le_of_geometric_tails H.eigenvalues₀ hp hs.le hK
    (le_refl 2) hα hα1 hr
  simp only [Nat.cast_ofNat] at ht
  apply ht
  intro n
  obtain ⟨D, hD, happrox⟩ := hcut L q Φ g Ω hq h0 h1 hΩ hzero hgap hg hg1
    (x ^ (n + 1)) (pow_pos hx _) (pow_le_one₀ hx.le hx1)
  obtain ⟨y, hy, he, hyD⟩ := happrox k hk
  rw [H.sum_eigenvalues₀_filter_le, trace_regionState_eq_one hΩ, Complex.one_re]
  exact one_sub_kyFanNorm_le_of_unit_cut_rank_approximation Ω y hΩ hy he
    (hyD.trans (hscale n D hD))

end TNLean.MPS.AreaLaw.FilteredWires
