/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Precision

/-!
# Cost of shortening and then extracting

The two square-root losses in gluing and the further square-root
loss in entropy continuity leave an exponential estimate uniform in
all side lengths at most a fixed multiple of the buffer.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSeams
open Filter

theorem ExpBound.seam {f : ℝ → ℝ} (h : ExpBound f) :
    ExpBound (fun s ↦ 2 * seamError (f s)) :=
  (((h.scale zero_le_two).sqrt.scale zero_le_two).sqrt.add
    (h.sqrt.sqrt.scale zero_le_two)).scale zero_le_two

theorem ExpBound.entropy {f : ℝ → ℝ} (h : ExpBound f) (q : ℕ) (D : ℝ) :
    ExpBound (fun s ↦ 12 * √(f s / 2) * (1 + (D * s) ^ 2 * Real.log q)) := by
  have hl := Real.log_natCast_nonneg q
  have h' : ExpBound (fun s ↦ √(f s / 2)) := by
    refine (h.scale (by norm_num : (0 : ℝ) ≤ 1 / 2)).sqrt.mono ?_
    exact Eventually.of_forall fun s ↦ by rw [one_div, inv_mul_eq_div]
  have he := (h'.scale (by norm_num : (0 : ℝ) ≤ 12)).add
    (h'.polynomial (show 0 ≤ 12 * D ^ 2 * Real.log q by positivity) 2)
  exact he.mono (Eventually.of_forall fun s ↦ le_of_eq (by ring))

/-- Both the entropy threshold and the total trace error hold at
the same buffer scale, uniformly over the size of the square. -/
theorem extraction_cost {f g : ℝ → ℝ} (hf : ExpBound f) (hg : ExpBound g)
    (q : ℕ) (D : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ n : ℕ, (n : ℝ) ≤ D * s →
      let e := g s + 12 * √(f s / 2) * (1 + (n : ℝ) ^ 2 * Real.log q)
      e < Real.log 2 ∧ f s + 2 * e ≤ Real.exp (-(a * s)) := by
  have hb := hg.add (hf.entropy q D)
  obtain ⟨a, ha, he⟩ := hf.add (hb.scale zero_le_two)
  obtain ⟨s₀, hs⟩ := eventually_atTop.mp
    ((hb.small (Real.log_pos one_lt_two)).and he)
  refine ⟨a, ha, s₀, ?_⟩
  intro s h n hn e
  obtain ⟨hl, hu⟩ := hs s h
  have he' : e ≤ g s + 12 * √(f s / 2) * (1 + (D * s) ^ 2 * Real.log q) := by
    have := Real.log_natCast_nonneg q
    unfold e
    gcongr
  exact ⟨he'.trans_lt hl, (add_le_add le_rfl (mul_le_mul_of_nonneg_left he' zero_le_two)).trans hu⟩

end TNLean.PEPS.TorusSeams
