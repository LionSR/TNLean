/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.MomentDecay
public import TNLean.MPS.AreaLaw.ProjectorFactorization.BodyStrength

/-!
# Spatial moments by interaction order

Project consequences of the time cone estimates for Hastings, arXiv:0705.2024v4,
lines 96–112. Each support containing `i` contributes one diagonal entry and
at most `|X|-1` off-diagonal entries at distance at most `R`. Singletons never
contribute, regardless of their norms.
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {L q R : ℕ} {μ b : ℝ} {f : ℕ → ℝ}

/-- Moment contribution of the allowed norm of one term. -/
def momentProfile (R : ℕ) (μ : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 1 < n then (1 + (n - 1 : ℕ) * exp (μ * R)) * f n else 0

/-- An exponential moment bound in terms of the order profile. -/
def orderMoment (R : ℕ) (μ : ℝ) (f : ℕ → ℝ) : ℝ :=
  orderSiteStrength R (momentProfile R μ f)

theorem momentProfile_nonneg (R : ℕ) (μ : ℝ) (hf : ∀ n, 0 ≤ f n) (n : ℕ) :
    0 ≤ momentProfile R μ f n := by
  unfold momentProfile
  have := hf n
  split <;> positivity

theorem orderMoment_nonneg (R : ℕ) (μ : ℝ) (hf : ∀ n, 0 ≤ f n) : 0 ≤ orderMoment R μ f := by
  unfold orderMoment orderSiteStrength orderStrength
  exact sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (momentProfile_nonneg _ _ hf _)

namespace ChainInteraction

variable {h : ChainInteraction L q R}

/-- Larger allowances preserve the moment condition. -/
theorem HasSiteMoment.mono (hm : h.HasSiteMoment μ b) {c : ℝ} (hc : b ≤ c) :
    h.HasSiteMoment μ c := ⟨hm.nonneg.trans hc, fun i ↦ (hm.row i).trans hc⟩

/-- Changing energy units rescales the moment by the same factor. -/
theorem HasSiteMoment.div (hm : h.HasSiteMoment μ b) {Δ : ℝ} (hΔ : 0 < Δ) :
    (Δ⁻¹ • h).HasSiteMoment μ (b / Δ) := by
  refine ⟨div_nonneg hm.nonneg hΔ.le, fun i ↦ ?_⟩
  rw [couplingMatrix_row, div_eq_inv_mul]
  have hi := hm.row i
  rw [couplingMatrix_row] at hi
  simp only [LocalInteraction.norm_smul_term, abs_of_pos (inv_pos.mpr hΔ), mul_assoc,
    ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hΔ.le)

private theorem sum_exp_le {i : Fin L} {X : ChainSupport L R}
    (hi : i ∈ X.val) (hμ : 0 ≤ μ) :
    ∑ j ∈ X.val, exp (μ * Nat.dist i.val j.val) ≤
      1 + (X.val.card - 1 : ℕ) * exp (μ * R) := by
  rw [← add_sum_erase _ _ hi, Nat.dist_self, Nat.cast_zero, mul_zero, exp_zero,
    ← card_erase_of_mem hi, ← nsmul_eq_mul, ← sum_const]
  refine add_le_add le_rfl (sum_le_sum fun j hj ↦ exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hμ))
  have hj' := mem_of_mem_erase hj
  have := X.property.2 _ hi _ hj'
  have := X.property.2 _ hj' _ hi
  unfold Nat.dist
  omega

/-- A row bound using the actual norms at a site and their support sizes. -/
theorem hasSiteMoment_of_multiAt (h : ChainInteraction L q R)
    (hμ : 0 ≤ μ) (hb : 0 ≤ b)
    (hs : ∀ i : Fin L, ∑ X ∈ multiAt R i,
      (1 + (X.val.card - 1 : ℕ) * exp (μ * R)) * ‖h.term X‖ ≤ b) :
    h.HasSiteMoment μ b := by
  refine ⟨hb, fun i ↦ ?_⟩
  rw [couplingMatrix_row]
  refine le_trans (sum_le_sum fun X hX ↦ ?_) (hs i)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_exp_le (mem_filter.mp hX).2.1 hμ) (norm_nonneg _)

/-- Only the terms with more than one site need individual bounds. -/
theorem hasSiteMoment_of_order (h : ChainInteraction L q R)
    (hμ : 0 ≤ μ) (hf : ∀ n, 0 ≤ f n)
    (hterm : ∀ X, 1 < X.val.card → ‖h.term X‖ ≤ f X.val.card) :
    h.HasSiteMoment μ (orderMoment R μ f) := by
  refine h.hasSiteMoment_of_multiAt hμ (orderMoment_nonneg R μ hf) ?_
  intro i
  let S := univ.filter (fun X : ChainSupport L R ↦ i ∈ X.val)
  have hn := momentProfile_nonneg R μ hf
  calc
    _ ≤ ∑ X ∈ multiAt R i, momentProfile R μ f X.val.card := by
      refine sum_le_sum fun X hX ↦ ?_
      have hx := (mem_filter.mp hX).2.2
      rw [momentProfile, ite_eq_left hx]
      exact mul_le_mul_of_nonneg_left (hterm X hx) (by positivity)
    _ ≤ ∑ X ∈ S, momentProfile R μ f X.val.card := by
      exact sum_le_sum_of_subset_of_nonneg
        (fun X hX ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hX).2.1⟩) (fun _ _ _ ↦ hn _)
    _ ≤ _ := by
      rw [ChainSupport.sum_by_order, orderMoment, orderSiteStrength]
      refine orderStrength_mono (fun k _ ↦ ?_) hn (fun _ _ ↦ le_rfl)
      unfold S
      rw [filter_filter, ← chainSiteProfile_eq]
      exact ChainSupport.card_incident_profile_le (· = k + 1) _

/-- The order profile controls both the area-law energy budget and a
site-based time rate. -/
theorem HasOrderBound.moment (hb : h.HasOrderBound f) (hμ : 0 ≤ μ) :
    h.HasSiteMoment μ (orderMoment R μ f) :=
  h.hasSiteMoment_of_order hμ hb.nonneg fun X _ ↦ hb.term X

end ChainInteraction

/-- For field plus fixed-order interactions the moment contains one binomial
coefficient. In particular for pairs the bound is `2 R (1 + exp(μ R)) b`. -/
theorem orderMoment_fieldAndBody (R k : ℕ) (μ a b : ℝ) :
    orderMoment R μ (fieldAndBody k a b) =
      ((k + 2 : ℕ) : ℝ) * R.choose (k + 1) *
        ((1 + ((k + 1 : ℕ) : ℝ) * exp (μ * R)) * b) := by
  have he : momentProfile R μ (fieldAndBody k a b) =
      fieldAndBody k 0 ((1 + ((k + 1 : ℕ) : ℝ) * exp (μ * R)) * b) := by
    funext n
    unfold momentProfile fieldAndBody
    by_cases h : n = k + 2
    · subst n
      simp
    by_cases hn : n = 1
    · simp [hn]
    · simp [h, hn]
  rw [orderMoment, he, orderSiteStrength_fieldAndBody, zero_add]

private theorem moment_succ_le (n : ℕ) {J z E : ℝ} (hJ : 0 ≤ J) (hz : 0 ≤ z)
    (hE : exp (μ * (n.succ : ℝ)) = E)
    (h : ∀ k ≤ n, f (k + 2) ≤ J * z ^ (k + 1)) :
    orderMoment (n + 1) μ f ≤
      (n + 1) * z * ((2 + E) * orderEndpointStrength n (fun m ↦ J * z ^ (m - 1)) +
        E * orderSiteStrength n (fun m ↦ J * z ^ (m - 1))) := by
  have he : 0 < E := hE ▸ exp_pos _
  unfold orderMoment orderEndpointStrength orderSiteStrength orderStrength
  rw [sum_range_succ' (n := n + 1)]
  simp only [momentProfile, Nat.lt_irrefl, ite_false, mul_zero, add_zero, Nat.add_sub_cancel,
    Nat.succ_lt_succ_iff, Nat.succ_pos, ite_true, hE]
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, Finset.mul_sum]
  refine sum_le_sum fun k hk ↦ ?_
  have hke : ((k + 1 : ℕ) : ℝ) * (n + 1).choose (k + 1) = ((n + 1 : ℕ) : ℝ) * n.choose k := by
    exact_mod_cast (mul_comm (k + 1) ((n + 1).choose (k + 1))).trans
      (Nat.add_one_mul_choose_eq n k).symm
  have hkn := h k (Nat.le_of_lt_succ (mem_range.mp hk))
  push_cast at hke ⊢
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hkn (by positivity)).trans ?_
  rw [pow_succ]
  have hp : 0 ≤ k * ((n + 1).choose (k + 1) : ℝ) * J * z ^ k * z := by positivity
  linear_combination ((2 + E) + E * (k + 1)) * J * z ^ k * z * hke + hp

/-- Uniform moment under inverse-range suppression of each additional site.
The estimate vanishes with the strength of multi-site interactions. -/
theorem orderMoment_geometric_le (R : ℕ) (μ : ℝ) {J u : ℝ} (hJ : 0 ≤ J) (hu : 0 ≤ u)
    (h : ∀ k < R, f (k + 2) ≤ J * (u / R) ^ (k + 1)) :
    orderMoment R μ f ≤
      u * J * exp u * (2 + (2 + u) * exp (μ * R)) := by
  cases R with
  | zero =>
    rw [show orderMoment 0 μ f = 0 by
      simp [orderMoment, orderSiteStrength, orderStrength, momentProfile]]
    positivity
  | succ n =>
    let z := u / (n.succ : ℝ)
    have hz : 0 ≤ z := by unfold z; positivity
    have hw : (n.succ : ℝ) * z = u := by unfold z; field_simp
    have hx : (n : ℝ) * z ≤ u := by
      refine le_trans ?_ hw.le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast n.le_succ) hz
    have he (k : ℕ) (hk : k ≤ n.succ) : (1 + z) ^ k ≤ exp u :=
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + z) hk).trans
        (Real.one_add_div_pow_le_exp ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans hu))
    have hp := moment_succ_le (μ := μ) n hJ hz rfl
      (fun k hk ↦ h k (Nat.lt_succ_of_le hk))
    rw [orderEndpointStrength_geometric, orderSiteStrength_geometric] at hp
    rw [Nat.cast_succ] at hw
    rw [hw] at hp
    refine hp.trans ?_
    calc
      _ ≤ u * ((2 + exp (μ * n.succ)) * (J * exp u) +
          exp (μ * n.succ) * (J * exp u + u * (J * exp u))) := by
        gcongr <;> apply he <;> omega
      _ = _ := by ring

end ManyBody
