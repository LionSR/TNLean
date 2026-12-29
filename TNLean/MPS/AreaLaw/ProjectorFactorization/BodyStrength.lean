/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.InteractionWeights

/-!
# From bounds by interaction order to local strengths

Project estimates for the finite-range extension of Hastings, arXiv:0705.2024v4,
lines 88–96. `f n` bounds the norm of any term on exactly `n` sites. All three
local strengths are linear in these bounds, so the order of a perturbation and
its magnitude both enter the estimates.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {L q R : ℕ} {f g : ℕ → ℝ}

/-- Sum a norm bound by order, with `c k` choices at order `k+1`. -/
def orderStrength (R : ℕ) (c : ℕ → ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (R + 1), c k * f (k + 1)

/-- Total norm through one cut, with zero weight on all one-site terms. -/
def orderCutStrength (R : ℕ) (f : ℕ → ℝ) : ℝ :=
  orderStrength R (fun k ↦ k * (R + 1).choose (k + 1)) f

/-- Total norm of terms with a given first or last site. -/
def orderEndpointStrength (R : ℕ) (f : ℕ → ℝ) : ℝ :=
  orderStrength R (Nat.choose R) f

/-- Total norm incident at one site. -/
def orderSiteStrength (R : ℕ) (f : ℕ → ℝ) : ℝ :=
  orderStrength R (fun k ↦ (k + 1) * R.choose k) f

/-- Increasing any multiplicity or any term bound increases the sum. -/
theorem orderStrength_mono {c d : ℕ → ℕ} (hc : ∀ k ≤ R, c k ≤ d k)
    (hf : ∀ k, 0 ≤ f k) (hfg : ∀ k ≤ R, f (k + 1) ≤ g (k + 1)) :
    orderStrength R c f ≤ orderStrength R d g := by
  apply sum_le_sum
  intro k hk
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  exact mul_le_mul (Nat.cast_le.mpr (hc k hk')) (hfg k hk') (hf _) (Nat.cast_nonneg _)

/-- One larger active order costs precisely its binomial multiplicity. -/
theorem orderStrength_single (R k : ℕ) (c : ℕ → ℕ) (hc : R < k → c k = 0) (J : ℝ) :
    orderStrength R c (fun n ↦ if n = k + 1 then J else 0) = c k * J := by
  unfold orderStrength
  rw [sum_eq_single k]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hk
    simp [hc (by rw [mem_range] at hk; omega)]

/-- At most `R` possible minima contribute to any cut. -/
theorem orderCutStrength_le (R : ℕ) (hf : ∀ k, 0 ≤ f k) :
    orderCutStrength R f ≤ R * orderEndpointStrength R f := by
  unfold orderCutStrength orderEndpointStrength orderStrength
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro k hk
  have h : k * (R + 1).choose (k + 1) ≤ R * R.choose k := by
    rw [← chainCutProfile_eq, chainCutProfile]
    calc
      _ ≤ ∑ _i ∈ range R, R.choose k := by
        apply sum_le_sum
        intro i _
        rw [profileCount_eq_choose]
        exact Nat.sub_le _ _
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (hf _)

/-- Admitting a field of size `a` and interactions of order `k+2` of size
`b`. All other terms must vanish. -/
def fieldAndBody (k : ℕ) (a b : ℝ) (n : ℕ) : ℝ :=
  (if n = 1 then a else 0) + if n = k + 2 then b else 0

/-- Nonnegative strengths give a valid profile. -/
theorem fieldAndBody_nonneg (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ fieldAndBody k a b n := by
  unfold fieldAndBody
  split_ifs <;> positivity

private theorem orderStrength_fieldAndBody (R k : ℕ) (c : ℕ → ℕ) (hc : R < k + 1 → c (k + 1) = 0)
    (a b : ℝ) : orderStrength R c (fieldAndBody k a b) = c 0 * a + c (k + 1) * b := by
  rw [← orderStrength_single R 0 c (by omega) a, ← orderStrength_single R _ c hc b]
  simp only [orderStrength, fieldAndBody, mul_add, sum_add_distrib]

/-- Sharp cut weight at order `k+2`. The field strength is irrelevant. -/
theorem orderCutStrength_fieldAndBody (R k : ℕ) (a b : ℝ) :
    orderCutStrength R (fieldAndBody k a b) =
      ((k + 1 : ℕ) : ℝ) * (R + 1).choose (k + 2) * b := by
  rw [orderCutStrength, orderStrength_fieldAndBody]
  · simp
  · intro hk
    rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]

/-- Sharp endpoint weight at order `k+2`. -/
theorem orderEndpointStrength_fieldAndBody (R k : ℕ) (a b : ℝ) :
    orderEndpointStrength R (fieldAndBody k a b) = a + R.choose (k + 1) * b := by
  rw [orderEndpointStrength, orderStrength_fieldAndBody _ _ _ Nat.choose_eq_zero_of_lt]
  simp

/-- Sharp incident weight at order `k+2`. -/
theorem orderSiteStrength_fieldAndBody (R k : ℕ) (a b : ℝ) :
    orderSiteStrength R (fieldAndBody k a b) =
      a + ((k + 2 : ℕ) : ℝ) * R.choose (k + 1) * b := by
  rw [orderSiteStrength, orderStrength_fieldAndBody]
  · simp [add_assoc, one_add_one_eq_two]
  · intro hk
    rw [Nat.choose_eq_zero_of_lt hk, mul_zero]

/-- For a pair interaction one cut is crossed by the triangular number of
possible pairs, even when fields are present. -/
theorem orderCutStrength_pairs (R : ℕ) (a b : ℝ) :
    orderCutStrength R (fieldAndBody 0 a b) = R * ((R : ℝ) + 1) / 2 * b := by
  rw [orderCutStrength_fieldAndBody, Nat.cast_choose_two]
  push_cast
  ring

/-- If every additional site multiplies the norm by `z`, the endpoint sum
is the binomial polynomial. -/
theorem orderEndpointStrength_geometric (R : ℕ) (J z : ℝ) :
    orderEndpointStrength R (fun n ↦ J * z ^ (n - 1)) = J * (1 + z) ^ R := by
  unfold orderEndpointStrength orderStrength
  rw [add_comm 1 z, add_pow, Finset.mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [one_pow, Nat.add_sub_cancel]
  ring

/-- Exact cut polynomial without dividing by `z`. -/
theorem orderCutStrength_geometric (R : ℕ) (J z : ℝ) :
    z * orderCutStrength R (fun n ↦ J * z ^ (n - 1)) + J * (1 + z) ^ (R + 1) =
      J + (R + 1) * z * (J * (1 + z) ^ R) := by
  rw [← orderEndpointStrength_geometric (R + 1), ← orderEndpointStrength_geometric R]
  unfold orderCutStrength orderStrength orderEndpointStrength
  unfold orderStrength
  rw [sum_range_succ' (n := R + 1)]
  simp only [Nat.add_sub_cancel, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.zero_add,
    tsub_self, pow_zero, mul_one]
  rw [← add_assoc, add_comm _ J, add_left_cancel_iff, Finset.mul_sum, Finset.mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  have he : ((R + 1 : ℕ) : ℝ) * R.choose k = ((R + 1).choose (k + 1) : ℝ) * (k + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq R k
  push_cast at he ⊢
  rw [pow_succ]
  linear_combination -z * J * z ^ k * he

/-- A site can be the minimum, or can be forced into a tail at one of
`R` possible starts. -/
theorem orderSiteStrength_geometric (R : ℕ) (J z : ℝ) :
    orderSiteStrength R (fun n ↦ J * z ^ (n - 1)) =
      J * (1 + z) ^ R + R * z * (J * (1 + z) ^ (R - 1)) := by
  rw [← orderEndpointStrength_geometric R, ← orderEndpointStrength_geometric (R - 1)]
  unfold orderSiteStrength orderEndpointStrength orderStrength
  have he (k : ℕ) : (((k + 1) * R.choose k : ℕ) : ℝ) * (J * z ^ (k + 1 - 1)) =
      R.choose k * (J * z ^ (k + 1 - 1)) + k * R.choose k * (J * z ^ k) := by
    rw [Nat.add_sub_cancel]; push_cast; ring
  rw [sum_congr rfl (fun k _ ↦ he k), sum_add_distrib, add_right_inj]
  cases R with
  | zero => simp
  | succ n =>
    rw [sum_range_succ', Nat.succ_sub_one, Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    refine sum_congr rfl fun k _ ↦ ?_
    have h : ((k + 1 : ℕ) : ℝ) * n.succ.choose (k + 1) = (n.succ : ℝ) * n.choose k := by
      exact_mod_cast (mul_comm (k + 1) (n.succ.choose (k + 1))).trans
        (Nat.add_one_mul_choose_eq n k).symm
    rw [h, pow_succ]
    ring

namespace ChainSupport

/-- Group a family of supports by their nonzero sizes. -/
theorem sum_by_order (S : Finset (ChainSupport L R)) (f : ℕ → ℝ) :
    ∑ X ∈ S, f X.val.card =
      orderStrength R (fun k ↦ (S.filter fun X ↦ X.val.card = k + 1).card) f := by
  have hs (X : ChainSupport L R) : 0 < X.val.card := card_pos.mpr X.property.1
  have hm (X : ChainSupport L R) (_ : X ∈ S) : X.val.card - 1 ∈ range (R + 1) := by
    have := X.property.card_le
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to (g := fun X ↦ X.val.card - 1) hm, orderStrength]
  refine sum_congr rfl fun k _ ↦ ?_
  have he : (S.filter fun X ↦ X.val.card - 1 = k) =
      S.filter fun X ↦ X.val.card = k + 1 := filter_congr fun X _ ↦ by have := hs X; omega
  rw [he, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun X hX ↦ congrArg f (mem_filter.mp hX).2

/-- At an interior cut the full sum of the allowances is attained. -/
theorem sum_crossing_of_interior (j : ℕ) (hl : R ≤ j) (hr : j + R ≤ L) (f : ℕ → ℝ) :
    ∑ X ∈ crossing L R j, f X.val.card = orderCutStrength R f := by
  rw [sum_by_order, orderCutStrength]
  congr 1
  funext k
  rw [card_crossing_profile_eq_of_interior (· = k + 1) j hl hr, chainCutProfile_eq]

/-- At an interior site the full sum of the allowances is attained. -/
theorem sum_incident_of_interior (x : Fin L) (hl : R ≤ x.val) (hr : x.val + R < L) (f : ℕ → ℝ) :
    ∑ X ∈ univ.filter (fun X : ChainSupport L R ↦ x ∈ X.val), f X.val.card =
      orderSiteStrength R f := by
  rw [sum_by_order, orderSiteStrength]
  congr 1
  funext k
  rw [filter_filter, card_incident_profile_eq_of_interior (· = k + 1) x hl hr,
    chainSiteProfile_eq]

/-- At a fixed minimum the bound is attained as soon as the full tail fits. -/
theorem sum_start_of_interior (x : Fin L) (hr : x.val + R < L) (f : ℕ → ℝ) :
    ∑ X ∈ univ.filter (fun X : ChainSupport L R ↦ X.start = x.val), f X.val.card =
      orderEndpointStrength R f := by
  rw [sum_by_order, orderEndpointStrength]
  congr 1
  funext k
  rw [filter_comm, card_start_filter x (fun S ↦ S.card = k + 1)]
  have he (S : Finset (Fin L)) (hS : S ∈ (tailWindow L R x.val).powerset) :
      (insert x S).card = k + 1 ↔ S.card = k := by
    have hx : x ∉ S := fun hx ↦ by
      have := mem_interval.mp (mem_powerset.mp hS hx)
      omega
    rw [card_insert_of_notMem hx, Nat.add_right_cancel_iff]
  rw [filter_congr he, ← powersetCard_eq_filter, card_powersetCard, card_tailWindow,
    min_eq_left (by omega)]

end ChainSupport

namespace ChainInteraction

variable {h : ChainInteraction L q R}

/-- A bound depending only on the number of sites in each support. -/
structure HasOrderBound (h : ChainInteraction L q R) (f : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ f n
  term : ∀ X, ‖h.term X‖ ≤ f X.val.card

namespace HasOrderBound

/-- The total norm at a cut is bounded by the weighted cut count. -/
theorem cut (hb : h.HasOrderBound f) : h.HasCutBound (orderCutStrength R f) := by
  intro j
  refine (sum_le_sum fun X _ ↦ hb.term X).trans ?_
  rw [ChainSupport.sum_by_order, orderCutStrength]
  refine orderStrength_mono (fun k _ ↦ ?_) hb.nonneg (fun _ _ ↦ le_rfl)
  rw [← chainCutProfile_eq]
  exact ChainSupport.card_crossing_profile_le (· = k + 1) _ _ _

/-- Both orientations of an endpoint have the same allowance. -/
theorem endpoint (hb : h.HasOrderBound f) (right : Bool) (a : ℕ) :
    ∑ X ∈ univ.filter (fun X : ChainSupport L R ↦ (X.endpoint right).val = a),
      ‖h.term X‖ ≤ orderEndpointStrength R f := by
  refine (sum_le_sum fun X _ ↦ hb.term X).trans ?_
  rw [ChainSupport.sum_by_order, orderEndpointStrength]
  refine orderStrength_mono (fun k _ ↦ ?_) hb.nonneg (fun _ _ ↦ le_rfl)
  rw [filter_filter, ← profileCount_eq_choose k 1 R]
  exact ChainSupport.card_endpoint_profile_le (· = k + 1) _ _ _ _

/-- A site has only `(k+1) binom(R,k)` incident terms of order `k+1`. -/
theorem incident (hb : h.HasOrderBound f) (x : Fin L) :
    ∑ X ∈ univ.filter (fun X : ChainSupport L R ↦ x ∈ X.val),
      ‖h.term X‖ ≤ orderSiteStrength R f := by
  refine (sum_le_sum fun X _ ↦ hb.term X).trans ?_
  rw [ChainSupport.sum_by_order, orderSiteStrength]
  refine orderStrength_mono (fun k _ ↦ ?_) hb.nonneg (fun _ _ ↦ le_rfl)
  rw [filter_filter, ← chainSiteProfile_eq]
  exact ChainSupport.card_incident_profile_le (· = k + 1) _

end HasOrderBound
end ChainInteraction
end ManyBody
