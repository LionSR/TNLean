/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Action.ParticleThreshold

/-!
# Recovering the soft fusion subcategory at finite resolution

A measurement at resolution δ cannot separate the labels of price
strictly below δ. Close these labels under fusion. A high threshold
still rules out membership in this closure. The loss in resolution
is bounded by one fewer than the number of simple labels.

The proof gives price zero to cheap letters and one to every other
letter. The shortest-configuration theorem then applies unchanged,
including for noncommutative fusion and multiple allowed outputs.
-/

@[expose] public section

noncomputable section

namespace MPOTensor.ChargeResolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι} {p : ι → ℝ} {δ : ℝ}

/-- The smallest set containing the unit and all cheap simple labels
and closed under every output of ordered fusion. -/
def generated (N : ι → ι → ι → ℕ) (e : ι) (p : ι → ℝ) (δ : ℝ) : Set ι :=
  {a | ∀ s : Set ι, e ∈ s → (∀ i, p i < δ → i ∈ s) →
    (∀ i j k, 0 < N i j k → i ∈ s → j ∈ s → k ∈ s) → a ∈ s}

open particleCosts

/-- A label is generated exactly when a word of at most rank minus one
can make it with no letters of price at least δ. -/
theorem generated_iff (hN : IsFusionRing N e dual) (p : ι → ℝ) (δ : ℝ) (a : ι) :
    a ∈ generated N e p δ ↔
      0 ∈ particleCosts N e (fun i ↦ if p i < δ then 0 else 1) (Fintype.card ι - 1) a := by
  let q : ι → ℝ := fun i ↦ if p i < δ then 0 else 1
  have hq (i) : 0 ≤ q i := by unfold q; split <;> norm_num
  constructor
  · intro h
    have run : ∃ n, (0 : ℝ) ∈ particleCosts N e q n a := by
      refine h {i | ∃ n, (0 : ℝ) ∈ particleCosts N e q n i}
        ⟨0, mem_zero.mpr ⟨rfl, rfl⟩⟩ ?_ ?_
      · intro i hi
        have hz : q i = 0 := by simp [q, hi]
        exact ⟨1, hz ▸ one hN q i⟩
      · rintro i j k edge ⟨n, hn⟩ ⟨m, hm⟩
        exact ⟨m+n, by simpa using fuse hN hn hm edge⟩
    obtain ⟨_, hn⟩ := run
    obtain ⟨y, hy, le⟩ := shorten hq hn
    rw [le_antisymm le (nonneg hq hy)] at hy
    exact hy
  · intro h s unit cheap join
    suffices ∀ (n : ℕ) (i : ι), 0 ∈ particleCosts N e q n i → i ∈ s from this _ a h
    intro n
    induction n with
    | zero =>
      intro i hi
      exact (mem_zero.mp hi).1.symm ▸ unit
    | succ n ih =>
      intro i hi
      rcases mem_succ.mp hi with old | ⟨j, k, edge, y, hy, eq⟩
      · exact ih i old
      have y0 : y = 0 := by linarith [nonneg hq hy, hq j]
      have hj : p j < δ := by
        by_contra hn
        simp [q, hn, y0] at eq
      exact join j k i edge (cheap j hj) (ih k (y0 ▸ hy))

/-- Closing the low-price set loses at most one resolution unit
per step in a simple path. -/
theorem price_le (hN : IsFusionRing N e dual) (unit : p e = 0)
    (sub : ∀ i j k, 0 < N i j k → p k ≤ p i + p j)
    (hd : 0 < δ) {a : ι} (ha : a ∈ generated N e p δ) :
    p a ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * δ := by
  let q : ι → ℝ := fun i ↦ if p i < δ then 0 else 1
  have hq (i) : 0 ≤ q i := by unfold q; split <;> norm_num
  have bound : ∀ (n : ℕ) (b : ι), 0 ∈ particleCosts N e q n b → p b ≤ n * δ := by
    intro n
    induction n with
    | zero =>
      intro b hb
      simp [(mem_zero.mp hb).1, unit]
    | succ n ih =>
      intro b hb
      rw [Nat.cast_succ, add_mul, one_mul]
      rcases mem_succ.mp hb with old | ⟨i, j, edge, y, hy, eq⟩
      · exact (ih b old).trans (le_add_of_nonneg_right hd.le)
      have y0 : y = 0 := by linarith [nonneg hq hy, hq i]
      have hi : p i < δ := by
        by_contra hn
        simp [q, hn, y0] at eq
      linarith [sub i j b edge, ih j (y0 ▸ hy)]
  exact bound _ a ((generated_iff hN p δ a).mp ha)

/-- A bulk label with a sector below resolution has a small full
threshold, even when the detected sector itself is a fused product. -/
theorem full_lt (hN : IsFusionRing N e dual) (unit : p e = 0)
    (sub : ∀ i j k, 0 < N i j k → p k ≤ p i + p j)
    (hd : 0 < δ) {g M : ℝ} (hM : Fintype.card ι ≤ M)
    (hit : ∃ a ∈ generated N e p δ, g ≤ p a) :
    g < M * δ := by
  obtain ⟨a, ha, le⟩ := hit
  have lt : ((Fintype.card ι - 1 : ℕ) : ℝ) < (Fintype.card ι : ℝ) := by
    have pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨e⟩
    exact_mod_cast Nat.sub_lt pos (by decide : 0 < 1)
  exact (le.trans (price_le hN unit sub hd ha)).trans_lt
    (mul_lt_mul_of_pos_right (lt.trans_le hM) hd)

end MPOTensor.ChargeResolution
