/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Normalization

/-!
# Choosing the cell length before the gate strength

Count clean defects and gate summands separately. The number of neighbouring
defects is bounded independently of the sweep length. The number of neighbouring
gate summands may grow arbitrarily with this length, provided it is uniform in
the box. Each of the two kinds of events spends half the available budget.
-/

@[expose] public section

noncomputable section

open Finset Real

namespace TNLean.MPS.AreaLaw.FilteredWires

/-- Activity per event of a given kind. -/
def budget (k : ℕ) : ℝ := 1 / (32 * (k + 1))

theorem budget_pos (k : ℕ) : 0 < budget k := by unfold budget; positivity

theorem budget_le (k : ℕ) : budget k ≤ 2 := by
  rw [budget, div_le_iff₀ (by positivity)]
  linarith only [Nat.cast_nonneg (α := ℝ) k]

/-- First choose a number of sweeps using just the full gap and the two
degree bounds. The gate budget can then be chosen strictly positive. -/
theorem exists_scale {g : ℝ} (hg : 0 < g) (d M : ℕ) (gates : ℕ → ℕ) :
    ∃ t : ℕ, (√(1 + g / ((d : ℝ) + 1) ^ 2))⁻¹ ^ t ≤ (budget M) ^ 2 / 2 ∧
      0 < budget (gates t) := by
  have hr : 1 < √(1 + g / ((d : ℝ) + 1) ^ 2) := by
    simpa only [Real.sqrt_one] using sqrt_lt_sqrt (x := 1) (by norm_num)
      (lt_add_of_pos_right 1 (show 0 < g / ((d : ℝ) + 1) ^ 2 by positivity))
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one
    (show 0 < (budget M) ^ 2 / 2 from by have := budget_pos M; positivity)
    (inv_lt_one_of_one_lt₀ hr)
  exact ⟨t, ht.le, budget_pos _⟩

variable {V : Type*} [DecidableEq V] {a : V → ℂ} {N : V → Finset V}

omit [DecidableEq V] in
private theorem sum_budget {A : Finset V} {k : ℕ} (h : A.card ≤ k)
    (ha : ∀ i ∈ A, ‖a i‖ ≤ budget k) : ∑ i ∈ A, ‖a i‖ ≤ 1 / 32 := by
  refine (sum_le_card_nsmul A (fun x ↦ ‖a x‖) _ ha).trans ?_
  rw [nsmul_eq_mul, budget, ← mul_div_assoc, le_div_iff₀ (by norm_num), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  linarith only [(Nat.cast_le (α := ℝ)).mpr h]

/-- Check the high-temperature condition with counts in each closed
neighbourhood. `G` is the set of all gate alternatives. -/
theorem weak_of_counts {G : Finset V} {M k : ℕ}
    (hd : ∀ x, (insert x (N x) \ G).card ≤ M)
    (hg : ∀ x, (insert x (N x) ∩ G).card ≤ k)
    (had : ∀ x ∉ G, ‖a x‖ ≤ budget M)
    (hag : ∀ x ∈ G, ‖a x‖ ≤ budget k) : Weak N a := by
  intro x
  rw [← sum_inter_add_sum_sdiff _ G]
  exact (add_le_add (sum_budget (hg x) (fun i hi ↦ hag i (mem_inter.mp hi).2))
    (sum_budget (hd x) (fun i hi ↦ had i (mem_sdiff.mp hi).2))).trans (by norm_num)

/-- A union of the neighbourhoods of at most two private variables per
crossing wire has activity at most one eighth of the area. -/
theorem Weak.mark_budget (h : Weak N a) {Z B : Finset V} {R : ℕ}
    (hc : Z.card ≤ 2 * R ^ 2) (hb : B ⊆ Z.biUnion N) :
    ∑ i ∈ B, ‖a i‖ ≤ 1 / 8 * (R : ℝ) ^ 2 := by
  have hs (S : Finset V) : ∑ i ∈ S.biUnion N, ‖a i‖ ≤ S.card * (1 / 16 : ℝ) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih =>
      have hx' : ∑ i ∈ N x, ‖a i‖ ≤ 1 / 16 :=
        (sum_le_sum_of_subset_of_nonneg (subset_insert x (N x))
          (fun i _ _ ↦ norm_nonneg _)).trans (h x)
      rw [biUnion_insert, card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
      refine (le_add_of_nonneg_right (sum_nonneg (s := N x ∩ S.biUnion N)
        (fun i _ ↦ norm_nonneg (a i)))).trans ?_
      rw [sum_union_inter]
      exact (add_le_add hx' ih).trans_eq (by ring)
  refine (sum_le_sum_of_subset_of_nonneg hb (fun i _ _ ↦ norm_nonneg _)).trans ((hs Z).trans ?_)
  have hc' : (Z.card : ℝ) ≤ 2 * (R : ℝ) ^ 2 := by exact_mod_cast hc
  linarith only [hc']

end TNLean.MPS.AreaLaw.FilteredWires

end
