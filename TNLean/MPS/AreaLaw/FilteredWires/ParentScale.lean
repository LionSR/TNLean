/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.ParentCircuit

/-!
# A uniform neighbourhood for the local parent

Only the number of retained gates matters. First choose the overlap
length, then choose the gate tolerance, even if the cone size depends
on that length.
-/

@[expose] public section

noncomputable section

open Finset Matrix ContinuousLinearMap InnerProductSpace ManyBody
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.MPS.AreaLaw.FilteredWires.Parent

variable {W : Type*} [Fintype W] [DecidableEq W] {L q : ℕ} {l : List (Gate W L q)}
  {ε : ℝ} {m n : ℕ}

/-- A linear bound on the deviation of a short product. -/
theorem applyAll_deviation (he : 0 ≤ ε) (hw : ∀ h ∈ l, ‖h.matrix - 1‖ ≤ ε)
    (hs : 2 * l.length * ε ≤ 1) : ‖applyAll l - 1‖ ≤ 2 * l.length * ε := by
  induction l with
  | nil => simp [applyAll]
  | cons h l ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one] at hs ⊢
    have hs' : 2 * l.length * ε ≤ 1 := by linarith only [hs, he]
    have hn := ih (fun i hi ↦ hw _ (List.mem_cons_of_mem _ hi)) hs'
    have hh := (action_deviation h).trans (hw _ (List.mem_cons_self ..))
    have ha : ‖action h‖ ≤ ε + 1 :=
      (norm_le_norm_sub_add _ 1).trans (add_le_add hh norm_id_le)
    have heq : applyAll (h :: l) - 1 = action h * (applyAll l - 1) + (action h - 1) := by
      simp [applyAll, mul_sub]
    rw [heq]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul ha hn (norm_nonneg _) (by positivity))) hh).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left hs' he]

/-- The gate tolerance controls every retained product in the circuit. -/
structure Tolerance (m n : ℕ) (ε : ℝ) : Prop where
  pos : 0 < ε
  half : ε ≤ 1 / 2
  small : 2 * n * ε ≤ 1 / (24 * m)

omit [Fintype W] [DecidableEq W] in
theorem exists_tolerance (hm : 0 < m) (n : ℕ) : ∃ ε : ℝ, Tolerance m n ε := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  refine ⟨1 / (48 * m * (n + 1)), by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hm', mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hn]
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hm']

omit [Fintype W] [DecidableEq W] in
theorem half_of_degree (hm : 0 < m) : (1 : ℝ) / (24 * m) ≤ 1 / 2 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hm']

theorem Tolerance.injective (h : Tolerance m n ε) (hw : ∀ i ∈ l, ‖i.matrix - 1‖ ≤ ε) :
    ∀ i ∈ l, Function.Injective (action i) := by
  intro i hi
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  have hb := lower ((action_deviation i).trans (hw _ hi)) h.half x
  simpa [hx] using hb

theorem Tolerance.close {S : Finset (W × Fin L)} (h : Tolerance m n ε) (hm : 0 < m)
    (hw : ∀ i ∈ l, ‖i.matrix - 1‖ ≤ ε) (hc : (cone S l).2.length ≤ n) :
    ‖applyAll (cone S l).2 - 1‖ ≤ 1 / (24 * m) := by
  have he := h.pos.le
  have hs : 2 * ((cone S l).2.length : ℝ) * ε ≤ 1 / (24 * m) :=
    le_trans (by gcongr) h.small
  exact (applyAll_deviation he (fun i hi ↦ hw i (cone_subset hi))
    (hs.trans ((half_of_degree hm).trans (by norm_num)))).trans hs

end TNLean.MPS.AreaLaw.FilteredWires.Parent

end
