/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Bound

/-!
# The two retained pieces

Keep the columns between the central gap and a second, movable
gap. In both the raw and rearranged descriptions, the two pieces
are separated. The first piece is fixed pointwise.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {m n H b c : ℕ} [NeZero m] [NeZero n] [NeZero H]

variable {q R : ℕ} {J Δ D μ : ℝ}
  {Ω : EuclideanSpace ℂ (TorusVertex n H → Fin q)}

/-- Low columns between the two gaps. -/
def front (n H b c : ℕ) [NeZero n] [NeZero H] : Finset (TorusVertex n H) :=
  Finset.univ.filter fun i ↦ b ≤ i.1.val ∧ i.1.val < c

/-- High columns between the two gaps. -/
def back (m n H b c : ℕ) [NeZero n] [NeZero H] : Finset (TorusVertex n H) :=
  Finset.univ.filter fun i ↦ n - m + c + b ≤ i.1.val ∧ i.1.val < n - b

variable {i : TorusVertex n H}

@[simp] theorem mem_front : i ∈ front n H b c ↔ b ≤ i.1.val ∧ i.1.val < c := by
  simp [front]

omit [NeZero m] in
@[simp] theorem mem_back : i ∈ back m n H b c ↔
    n - m + c + b ≤ i.1.val ∧ i.1.val < n - b := by
  simp [back]

omit [NeZero m] in
theorem arms_disjoint : Disjoint (front n H b c) (back m n H b c) := by
  rw [Finset.disjoint_left]
  intro i h₁ h₂
  rw [mem_front] at h₁
  rw [mem_back] at h₂
  omega

theorem front_fixed (hm : m ≤ n) (hc : c ≤ m) (hi : i ∈ front n H b c) :
    arrange hm c i = i :=
  low hm hc (mem_front.mp hi).2

theorem pre_back (hm : m ≤ n) (hc : c + b ≤ m) (hi : arrange hm c i ∈ back m n H b c) :
    c + b ≤ i.1.val := by
  by_contra! h
  rw [mem_back, (arrange_val hm c i (h.trans_le hc)).1] at hi
  split_ifs at hi <;> omega

theorem BandBound.arms (hi : BandBound Ω b μ) (hc : c + b ≤ n)
    {E : Finset (TorusVertex n H)} (he : ∀ i ∈ E, c + b ≤ i.1.val) :
    regionMutualInformation Ω (front n H b c) E ≤ μ := by
  refine hi (show 0 + (c + b) ≤ n by omega) ?_ ?_ ?_
  · intro i h
    rw [mem_front] at h
    rw [mem_band]
    omega
  · intro i h
    rw [Finset.mem_compl, mem_band]
    have := he i h
    have := i.1.val_lt
    omega
  · intro i h j h'
    rw [mem_front] at h
    exact band_clearance h' (by omega)

theorem BandBound.arranged (hi : BandBound Ω b μ) (hm : m ≤ n) (hc : c + b ≤ m) :
    regionMutualInformation (move (arrange hm c) Ω) (front n H b c) (back m n H b c) ≤ μ := by
  let E := Finset.univ.filter fun i ↦ arrange hm c i ∈ back m n H b c
  have he (i : TorusVertex n H) : i ∈ E ↔ arrange hm c i ∈ back m n H b c := by
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
  have ha (i : TorusVertex n H) : i ∈ front n H b c ↔ arrange hm c i ∈ front n H b c := by
    constructor
    · intro h
      rwa [front_fixed hm (by omega) h]
    · intro h
      have hh := (arrange hm c).injective (front_fixed hm (by omega) h)
      rwa [← hh]
  rw [information_move ha he]
  exact hi.arms (hc.trans hm) fun i h ↦ pre_back hm hc ((he i).mp h)

end TNLean.PEPS.TorusSeams
