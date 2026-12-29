/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.BodyStrength
public import TNLean.MPS.AreaLaw.ProjectorFactorization.ChainScale

/-!
# Area-law scales at fixed interaction order

Project consequences of the chain estimates for Hastings, arXiv:0705.2024v4,
lines 96–112. The area-law length depends polynomially on the range for bounded
order. The budget is in the same units as the unrestricted per-term parameter.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {L q R : ℕ} {f : ℕ → ℝ} {b a : ℝ}

/-- Smallest nonnegative range budget certified by nonnegative cut and
endpoint bounds `b,a`. A zero range has no crossing terms. -/
def rangeBudget (R : ℕ) (b a : ℝ) : ℝ :=
  max (b / chainCutCount R) (a / 2 ^ R)

/-- The range budget certified by individual term bounds by order. -/
def orderBudget (R : ℕ) (f : ℕ → ℝ) : ℝ :=
  rangeBudget R (orderCutStrength R f) (orderEndpointStrength R f)

/-- The two separately measurable norm bounds suffice for a range budget. -/
theorem ChainInteraction.HasCutBound.rangeBudget {h : ChainInteraction L q R}
    (hb : h.HasCutBound b) (ha : 0 ≤ a)
    (he : ∀ (right : Bool) (i : ℕ),
      ∑ X ∈ univ.filter (fun X : ChainSupport L R ↦ (X.endpoint right).val = i),
        ‖h.term X‖ ≤ a) :
    h.HasRangeBudget (ManyBody.rangeBudget R b a) := by
  have hl := le_max_left (b / chainCutCount R) (a / 2 ^ R)
  have hr := le_max_right (b / chainCutCount R) (a / 2 ^ R)
  refine ⟨le_trans (by positivity) hr, ?_, fun right i ↦ (he right i).trans ?_⟩
  · intro j
    by_cases hR : R = 0
    · have hc := ChainSupport.card_crossing_le L R j
      rw [show chainCutCount R = 0 by rw [hR, chainCutCount_zero]] at hc
      have he' : ChainSupport.crossing L R j = ∅ :=
        card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
      simp [he', show chainCutCount R = 0 by rw [hR, chainCutCount_zero]]
    · have hc : (0 : ℝ) < chainCutCount R := by
        exact_mod_cast chainCutCount_pos (Nat.pos_of_ne_zero hR)
      rw [mul_comm]
      exact (hb j).trans ((div_le_iff₀ hc).mp hl)
  · rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ R)).mp hr

/-- A nonnegative order profile gives a nonnegative allowance at a fixed endpoint. -/
theorem orderEndpointStrength_nonneg (R : ℕ) (hf : ∀ n, 0 ≤ f n) :
    0 ≤ orderEndpointStrength R f := by
  unfold orderEndpointStrength orderStrength
  exact sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hf _)

/-- A bound by order discharges the energy hypotheses of the area law. -/
theorem ChainInteraction.HasOrderBound.budget {h : ChainInteraction L q R}
    (hb : h.HasOrderBound f) : h.HasRangeBudget (orderBudget R f) :=
  hb.cut.rangeBudget (orderEndpointStrength_nonneg R hb.nonneg) hb.endpoint

/-- The unrestricted cut count is bounded by `R` windows, also when `R=0`. -/
theorem chainCutCount_le (R : ℕ) : chainCutCount R ≤ R * 2 ^ R := by
  have : 1 ≤ 2 ^ R := Nat.one_le_two_pow
  have := chainCutCount_add R
  omega

/-- A uniform endpoint allowance removes the exponential count in the
energy scale. -/
theorem rangeBudget_mul_count_le (R : ℕ) (ha : 0 ≤ a) (hb : b ≤ R * a) :
    ((max 1 (chainCutCount R) : ℕ) : ℝ) * rangeBudget R b a ≤ rangeStep R * a := by
  unfold rangeBudget
  rw [mul_max_of_nonneg _ _ (by positivity)]
  refine max_le ?_ ?_
  · rcases Nat.eq_zero_or_pos R with rfl | hR
    · simp [rangeStep, ha]
    · have hc : (0 : ℝ) < chainCutCount R := by exact_mod_cast chainCutCount_pos hR
      rw [max_eq_right (chainCutCount_pos hR), mul_div_cancel₀ _ hc.ne']
      refine hb.trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_rangeStep R) ha
  · have hr : max 1 (chainCutCount R) ≤ rangeStep R * 2 ^ R := by
      refine max_le (Nat.one_le_iff_ne_zero.mpr (by have := one_le_rangeStep R; positivity))
        ((chainCutCount_le R).trans (Nat.mul_le_mul_right _ (le_rangeStep R)))
    rw [mul_div_left_comm]
    refine (mul_le_mul_of_nonneg_left
      (show ((max 1 (chainCutCount R) : ℕ) : ℝ) / 2 ^ R ≤ rangeStep R from
        (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hr)) ha).trans_eq ?_
    rw [mul_comm]

/-- Inverse-range suppression gives an endpoint bound uniform in the range. -/
theorem orderEndpointStrength_geometric_le (R : ℕ) (hf : ∀ n, 0 ≤ f n)
    {J u : ℝ} (hJ : 0 ≤ J) (hu : 0 ≤ u) (h : ∀ k ≤ R, f (k + 1) ≤ J * (u / R) ^ k) :
    orderEndpointStrength R f ≤ J * Real.exp u := by
  have he : orderEndpointStrength R f ≤ orderEndpointStrength R (fun n ↦ J * (u / R) ^ (n - 1)) :=
    orderStrength_mono (fun _ _ ↦ le_rfl) hf fun k hk ↦ h k hk
  rw [orderEndpointStrength_geometric] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (Real.one_add_div_pow_le_exp (m := R) ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans hu)) hJ)

/-- Multiplying the order budget by the unrestricted count cancels the
exponential in the range. The only remaining counts are the active orders. -/
theorem orderBudget_mul_count_le (R : ℕ) (hf : ∀ n, 0 ≤ f n) :
    ((max 1 (chainCutCount R) : ℕ) : ℝ) * orderBudget R f ≤
      rangeStep R * orderEndpointStrength R f :=
  rangeBudget_mul_count_le R (orderEndpointStrength_nonneg R hf) (orderCutStrength_le R hf)

/-- Nonnegativity of the range budget, including for an empty chain. -/
theorem orderBudget_nonneg (R : ℕ) (hf : ∀ n, 0 ≤ f n) : 0 ≤ orderBudget R f :=
  le_trans (div_nonneg (orderEndpointStrength_nonneg R hf) (by positivity)) (le_max_right _ _)

end ManyBody

open ManyBody

namespace TNLean.MPS.AreaLaw

/-- For fixed order `k+1` the rate grows at most as `R^(k+1)`. -/
theorem chainTimeRate_orderBudget_le (R : ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    chainTimeRate R (orderBudget R f) ≤
      2 * (rangeStep R * orderEndpointStrength R f) * Real.exp 1 := by
  rw [chainTimeRate, abs_of_nonneg (orderBudget_nonneg R hf)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (orderBudget_mul_count_le R hf) zero_le_two) (by positivity)

/-- The length in the projector approximation and the area law grows at most
as `R^(k+2)` at fixed order `k+1`, fixed term strength and fixed positive gap. -/
theorem lemmaOneLength_orderBudget_le (R : ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    lemmaOneLength R (orderBudget R f) Δ ≤
      max (8 * (rangeStep R : ℝ))
        (8 * rangeStep R ^ 2 * orderEndpointStrength R f * Real.exp 1 / Δ) := by
  rw [lemmaOneLength_eq_sourceLength R _ hΔ, max_comm]
  refine max_le_max le_rfl ?_
  unfold chainLRVelocity
  have h := chainTimeRate_orderBudget_le R hf
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
      zero_le_two) zero_le_two) hΔ.le).trans_eq ?_
  ring

/-- An explicit range polynomial with the factorial denominator for fields
and interactions of one fixed order. -/
theorem lemmaOneLength_fieldAndBody_le (R k : ℕ) {a b Δ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hΔ : 0 < Δ) :
    lemmaOneLength R (orderBudget R (fieldAndBody k a b)) Δ ≤
      max (8 * (rangeStep R : ℝ))
        (8 * rangeStep R ^ 2 * (a + (R : ℝ) ^ (k + 1) / (k + 1).factorial * b) *
          Real.exp 1 / Δ) := by
  refine (lemmaOneLength_orderBudget_le R (fieldAndBody_nonneg k ha hb) hΔ).trans ?_
  rw [orderEndpointStrength_fieldAndBody]
  gcongr
  exact Nat.choose_le_pow_div _ _

/-- Suppressing each additional site by a factor `u/R` gives a quadratic
length bound even with unbounded interaction order. -/
theorem lemmaOneLength_geometric_le (R : ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    {J u Δ : ℝ} (hJ : 0 ≤ J) (hu : 0 ≤ u) (hΔ : 0 < Δ)
    (h : ∀ k ≤ R, f (k + 1) ≤ J * (u / R) ^ k) :
    lemmaOneLength R (orderBudget R f) Δ ≤
      max (8 * (rangeStep R : ℝ))
        (8 * rangeStep R ^ 2 * (J * Real.exp u) * Real.exp 1 / Δ) := by
  have hb := orderEndpointStrength_geometric_le R hf hJ hu h
  refine (lemmaOneLength_orderBudget_le R hf hΔ).trans ?_
  gcongr

end TNLean.MPS.AreaLaw
