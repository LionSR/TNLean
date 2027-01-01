/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.Iteration
import QICLean.ManyBody.Entropy.RegionStrongSubadditivity

/-!
# Exponential decoupling outside the low part of the profile

At sufficiently large scale all centers have been removed. Induct
back to the desired resolution. Only one region loses centers,
so the other region can extend all the way to the marked points.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

open AngularGrid

variable {m k : ℕ} {D s : ℝ} {h : SquareLatticeVertex m m → ℝ}
  {U E : Finset (SquareLatticeVertex m m)}


variable {q R : ℕ} {J Δ : ℝ} {Ω : EuclideanSpace ℂ (SquareLatticeVertex m m → Fin q)}

private theorem empty_target (ht : ∀ x ∈ U, h x < s) : target h s U = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨z, hz, -⟩ := mem_core.mp hx
  obtain ⟨hu, hh⟩ := Finset.mem_filter.mp hz
  exact (ht z hu).not_ge hh

/-- Exponential decay for the entire region outside the tips.
The threshold and rate are independent of the ground state and side length. -/
theorem exterior (k : ℕ) (D : ℝ) (R : ℕ) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ s₀ : ℝ, 2 ≤ s₀ ∧ ∀ s ≥ s₀, ∀ {m : ℕ}
      {Ω : EuclideanSpace ℂ (SquareLatticeVertex m m → Fin q)}
      {h : SquareLatticeVertex m m → ℝ} {U E : Finset (SquareLatticeVertex m m)},
      IsRangeSquareGroundState q R J Δ m Ω → Profile h k D → Separated h U E →
      regionMutualInformation Ω (retained h s U) E ≤ decay c s := by
  obtain ⟨c, hc, s₀, hs₀, step⟩ := exists_step k D R hq hJ hΔ
  refine ⟨c, hc, s₀, hs₀, ?_⟩
  intro s hs m Ω h U E hΩ g he
  have claim (n : ℕ) (t : ℝ) (ht : s₀ ≤ t) (hn : ∀ x ∈ U, h x < (n + 1 : ℝ) * t) :
      regionMutualInformation Ω (target h t U) (core h t E) ≤ decay c t := by
    induction n generalizing t with
    | zero =>
      rw [empty_target (by simpa using hn), regionMutualInformation,
        regionEntropy_empty (fun _ ↦ Fin q) Ω hΩ.norm_eq_one, Finset.empty_union,
        zero_add, sub_self]
      exact decay_nonneg _ _
    | succ n ih =>
      refine step t ht hΩ g he (ih (2 * t) (by linarith) ?_)
      intro x hx
      refine (hn x hx).trans_le ?_
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (show 0 ≤ t by linarith)]
  obtain ⟨b, hb⟩ := Finite.bddAbove_range h
  obtain ⟨n, hn⟩ := exists_nat_gt b
  have hl : 1 ≤ s := by linarith
  have hall : ∀ x ∈ U, h x < (n + 1 : ℝ) * s :=
    fun x _ ↦ (lt_of_le_of_lt (hb (Set.mem_range_self x)) hn).trans_le (by
      nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)])
  have hcol := collars g he (hs₀.trans hs)
  have hd : Disjoint (target h s U) (core h s E) := hcol.disjoint.mono hcol.left hcol.right
  have hsub : retained h s U ⊆ target h s U := core_contains g hl
  exact (regionMutualInformation_mono_right (fun _ ↦ Fin q) Ω
    (core_contains g hl) (hd.mono_left hsub)).trans
    ((regionMutualInformation_mono_left (fun _ ↦ Fin q) Ω _ _ _ hsub hd).trans
      (claim n s hs hall))

end TNLean.PEPS.Approximation.Tips
