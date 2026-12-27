/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.ColouredCurrent.Anisotropic.Harmonic

/-!
# The signed periodic combination

The four terms of Hobrecht and Hucht, arXiv:1803.10155v3, Eq. (4.9).
The signed even-minus product contributes only to the first derivative
at the critical point.
-/

@[expose] public section

noncomputable section

open Filter Topology Real

namespace TNLean.PEPS.ColouredCurrent.Anisotropic

namespace TorusIsing

/-- Product over the nonzero modes of the indicated parity. -/
def block (L : ℕ) (k : ℝ) (odd plus : Bool) (t : ℝ) :=
  ∏ i ∈ Finset.range (size L odd), mode L k (sine L odd i) plus t

/-- The entire four-term sum, including the two zero-mode factors. -/
def periodic (L : ℕ) (k t : ℝ) :=
  block L k true true t + block L k true false t +
    2 * cosh (L*t) * block L k false true t +
    (-2) * sinh (L*t) * block L k false false t

variable {L : ℕ} {k : ℝ}

private theorem block_pos (hL : 1 < L) (hk : 0 < k) (o b : Bool) :
    0 < block L k o b 0 :=
  Finset.prod_pos fun _ hi ↦ mode_pos (by omega) hk (sine_pos (Finset.mem_range.mp hi)) b

private theorem block_le (hL : 1 < L) (hk : 0 < k) :
    block L k false false 0 ≤ block L k false true 0 := by
  apply Finset.prod_le_prod₀
  · exact fun _ hi ↦ (mode_pos (by omega) hk (sine_pos (Finset.mem_range.mp hi)) false).le
  · intro i _
    exact mul_le_mul_of_nonneg_left (sinh_lt_cosh _).le (by norm_num)

private theorem block_jet (hL : 1 < L) (hk : 0 < k) (o b : Bool) :
    ∃ c, Jet (block L k o b) (block L k o b 0) 0 c ∧
      lower L k * block L k o b 0 ≤ c := by
  let A (i : ℕ) := mode L k (sine L o i) b 0
  let C (i : ℕ) := curvature L k (sine L o i) b
  let S := Finset.range (size L o)
  refine ⟨(∏ i ∈ S, A i) * ∑ i ∈ S, C i, ?_, ?_⟩
  · have h := Jet.prod S (F := fun i ↦ mode L k (sine L o i) b)
      (A := A) (B := fun _ ↦ 0) (C := C) (by
        intro i hi
        simpa [A, C] using mode_jet (by omega : 0 < L) hk (sine_pos
          (o := o) (Finset.mem_range.mp hi)) b)
    simpa [block, S, A] using! h
  · rw [mul_comm (lower _ _)]
    exact mul_le_mul_of_nonneg_left (sum_lower hL hk o b) (block_pos hL hk o b).le

/-- The second derivative can only gain from the even-plus zero mode. The
first derivative, entirely from the even-minus term, costs at most one area. -/
theorem periodic_jet (hL : 1 < L) (hk : 0 < k) :
    ∃ d e, Jet (periodic L k) (periodic L k 0) d e ∧
      d ^ 2 ≤ L ^ 2 * periodic L k 0 ^ 2 ∧ lower L k * periodic L k 0 ≤ e := by
  obtain ⟨c₁,h₁,r₁⟩ := block_jet hL hk true true
  obtain ⟨c₂,h₂,r₂⟩ := block_jet hL hk true false
  obtain ⟨c₃,h₃,r₃⟩ := block_jet hL hk false true
  obtain ⟨_,h₄,_⟩ := block_jet hL hk false false
  have hp : Jet (fun t ↦ 2 * cosh (L*t)) 2 0 (2 * L ^ 2) := by
    simpa using ((Jet.id.scale L).cosh.scale 2)
  have hn : Jet (fun t ↦ (-2) * sinh (L*t)) 0 (-2 * L) 0 := by
    simpa using ((Jet.id.scale L).sinh.scale (-2))
  have he : periodic L k 0 =
      block L k true true 0 + block L k true false 0 + 2 * block L k false true 0 := by
    simp [periodic]
  have h := (((h₁.add h₂).add (hp.mul h₃)).add (hn.mul h₄))
  simp only [zero_mul, mul_zero, add_zero, zero_add, ← he] at h
  have ha := block_pos hL hk true true
  have hb := block_pos hL hk true false
  have hc := block_pos hL hk false true
  have hd := block_pos hL hk false false
  refine ⟨_, _, h, ?_, ?_⟩
  · have hle : 2 * block L k false false 0 ≤ periodic L k 0 := by
      rw [he]
      linarith [block_le hL hk]
    have hs := pow_le_pow_left₀ (by positivity) hle 2
    convert mul_le_mul_of_nonneg_left hs (sq_nonneg (L : ℝ)) using 1
    ring
  · rw [he]
    linarith only [r₁,r₂,r₃, mul_nonneg (sq_nonneg (L : ℝ)) hc.le]

end TorusIsing

end TNLean.PEPS.ColouredCurrent.Anisotropic
