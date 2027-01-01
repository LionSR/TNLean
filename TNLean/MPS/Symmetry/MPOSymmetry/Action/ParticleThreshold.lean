/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Action.SoftCharge

/-!
# Thresholds of a gas with prescribed fusion costs

A configuration has an ordered list of particles and a chosen fusion
channel. The true threshold at a label is obtained by minimizing over
all configurations, including the empty vacuum word.

We compute the minimum by a finite recursion. With nonnegative costs
one fewer particle than the number of labels suffices. Associativity
shows that the resulting table is precisely the largest table below
the input prices obeying every fusion inequality and zero at the unit.
No commutativity or equality of prices of dual particles is assumed.
-/

@[expose] public section

noncomputable section

open Finset

namespace MPOTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι} {p : ι → ℝ}

/-- Possible sums of the prices p with at most n particles and a
prescribed total label. Add a particle on the left at every step. -/
def particleCosts (N : ι → ι → ι → ℕ) (e : ι) (p : ι → ℝ) : ℕ → ι → Finset ℝ
  | 0, b => if b = e then {0} else ∅
  | n + 1, b => particleCosts N e p n b ∪
      univ.biUnion fun a ↦ (univ.filter fun i ↦ 0 < N a i b).biUnion fun i ↦
        (particleCosts N e p n i).image (p a + ·)

namespace particleCosts

variable {n m : ℕ} {a b c : ι} {x y : ℝ}

theorem mem_zero : x ∈ particleCosts N e p 0 b ↔ b = e ∧ x = 0 := by
  by_cases h : b = e <;> simp [particleCosts, h]

theorem mem_succ : x ∈ particleCosts N e p (n+1) b ↔
    x ∈ particleCosts N e p n b ∨
    ∃ a i, 0 < N a i b ∧ ∃ y ∈ particleCosts N e p n i, p a + y = x := by
  simp only [particleCosts, mem_union, mem_biUnion, mem_filter, mem_univ, true_and, mem_image]

theorem mono (h : n ≤ m) : particleCosts N e p n b ⊆ particleCosts N e p m b := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact fun _ hx ↦ mem_succ.mpr (.inl (ih hx))

theorem one (hN : IsFusionRing N e dual) (p : ι → ℝ) (a : ι) :
    p a ∈ particleCosts N e p 1 a :=
  mem_succ.mpr (.inr ⟨a, e, by simp [hN.unit_right], 0, mem_zero.mpr ⟨rfl, rfl⟩,
    add_zero _⟩)

theorem nonneg (hp : ∀ a, 0 ≤ p a) (hx : x ∈ particleCosts N e p n b) : 0 ≤ x := by
  induction n generalizing b x with
  | zero => exact (mem_zero.mp hx).2.symm.le
  | succ n ih =>
    rcases mem_succ.mp hx with h | ⟨a, i, _, z, hz, rfl⟩
    · exact ih h
    · exact add_nonneg (hp a) (ih hz)

/-- A strictly improving configuration must visit a new label at
each step. The set records the labels and witnesses a prefix reaching
each of them at no greater cost. -/
private theorem labels (hp : ∀ a, 0 ≤ p a) (hx : x ∈ particleCosts N e p n b)
    (first : ∀ k < n, ∀ y ∈ particleCosts N e p k b, x < y) :
    ∃ s : Finset ι, s.card = n+1 ∧
      ∀ a ∈ s, ∃ k ≤ n, ∃ y ∈ particleCosts N e p k a, y ≤ x := by
  induction n generalizing b x with
  | zero =>
    refine ⟨{b}, card_singleton _, fun a ha ↦ ?_⟩
    rw [mem_singleton.mp ha]
    exact ⟨0, le_rfl, x, hx, le_rfl⟩
  | succ n ih =>
    rcases mem_succ.mp hx with h | ⟨a, i, hstep, z, hz, rfl⟩
    · exact (lt_irrefl _ (first n (by omega) x h)).elim
    have early (k : ℕ) (hk : k < n) (u : ℝ) (hu : u ∈ particleCosts N e p k i) :
        z < u := by
      exact lt_of_add_lt_add_left (first (k+1) (by omega) (p a+u)
        (mem_succ.mpr (.inr ⟨a, i, hstep, u, hu, rfl⟩)))
    obtain ⟨s, hs, prev⟩ := ih hz early
    have fresh : b ∉ s := by
      intro hb
      obtain ⟨k, hk, u, hu, le⟩ := prev _ hb
      exact (first k (by omega) u hu).not_ge (le.trans (le_add_of_nonneg_left (hp _)))
    refine ⟨insert b s, by rw [card_insert_of_notMem fresh, hs], fun j hj ↦ ?_⟩
    rcases mem_insert.mp hj with rfl | h
    · exact ⟨_, le_rfl, _, hx, le_rfl⟩
    · obtain ⟨k, hk, u, hu, le⟩ := prev _ h
      exact ⟨k, by omega, u, hu, le.trans (le_add_of_nonneg_left (hp _))⟩

/-- A price reachable with arbitrarily many particles can be matched
or improved with fewer particles than there are simple labels. -/
theorem shorten (hp : ∀ a, 0 ≤ p a) (hx : x ∈ particleCosts N e p n b) :
    ∃ y ∈ particleCosts N e p (Fintype.card ι - 1) b, y ≤ x := by
  classical
  have ex : ∃ k, ∃ y ∈ particleCosts N e p k b, y ≤ x := ⟨n, x, hx, le_rfl⟩
  obtain ⟨y, hy, le⟩ := Nat.find_spec ex
  have first (k : ℕ) (hk : k < Nat.find ex) (z : ℝ) (hz : z ∈ particleCosts N e p k b) :
      y < z := by
    exact lt_of_not_ge fun h ↦ Nat.find_min ex hk ⟨z, hz, h.trans le⟩
  obtain ⟨s, hs, _⟩ := labels hp hy first
  have card := card_le_univ s
  exact ⟨y, mono (by omega) hy, le⟩


private lemma reroute (hN : IsFusionRing N e dual) {j k : ι}
    (ha : 0 < N j k a) (hc : 0 < N a b c) :
    ∃ i, 0 < N k b i ∧ 0 < N j i c := by
  by_contra h
  have hzero : ∑ i, N k b i * N j i c = 0 := by
    refine sum_eq_zero fun i _ ↦ ?_
    by_cases hi : 0 < N k b i
    · have hj : N j i c = 0 := Nat.eq_zero_of_not_pos fun hj ↦ h ⟨i, hi, hj⟩
      rw [hj, mul_zero]
    · rw [Nat.eq_zero_of_not_pos hi, zero_mul]
  rw [← hN.assoc] at hzero
  exact (Nat.mul_pos ha hc).ne' ((Finset.sum_eq_zero_iff.1 hzero) _ (mem_univ a))

/-- Joining two configurations reaches every allowed final label,
even for an ordered product with more than one output. -/
theorem fuse (hN : IsFusionRing N e dual)
    (hx : x ∈ particleCosts N e p n a) (hy : y ∈ particleCosts N e p m b)
    (edge : 0 < N a b c) :
    x + y ∈ particleCosts N e p (m+n) c := by
  induction n generalizing x a c with
  | zero =>
    obtain ⟨rfl, rfl⟩ := mem_zero.mp hx
    have he : b = c := by
      by_contra h
      rw [(hN.isFusionUnit b c).1] at edge
      simp [Ne.symm h] at edge
    simpa [he] using hy
  | succ n ih =>
    rcases mem_succ.mp hx with h | ⟨j, k, ha, z, hz, rfl⟩
    · exact mem_succ.mpr (.inl (ih h edge))
    obtain ⟨i, hb, hi⟩ := reroute hN ha edge
    exact mem_succ.mpr (.inr ⟨j, i, hi, _, ih hz hb, (add_assoc _ _ _).symm⟩)

/-- A subadditive table below the raw costs bounds the energy of every
configuration with the chosen total label. -/
theorem lower {t : ι → ℝ} (unit : t e = 0)
    (sub : ∀ i j k, 0 < N i j k → t k ≤ t i + t j)
    (le : t ≤ p) (hx : x ∈ particleCosts N e p n b) : t b ≤ x := by
  induction n generalizing x b with
  | zero =>
    obtain ⟨rfl, rfl⟩ := mem_zero.mp hx
    exact unit.le
  | succ n ih =>
    rcases mem_succ.mp hx with h | ⟨a, i, edge, z, hz, rfl⟩
    · exact ih h
    exact (sub _ _ _ edge).trans (add_le_add (le _) (ih hz))

/-- Threshold on the entire configuration space. -/
def floorEnergy (N : ι → ι → ι → ℕ) (e : ι) (p : ι → ℝ) (a : ι) : ℝ :=
  sInf {x | ∃ n, x ∈ particleCosts N e p n a}

theorem least (hN : IsFusionRing N e dual) (hp : ∀ i, 0 ≤ p i) (a : ι) :
    IsLeast {x | ∃ n, x ∈ particleCosts N e p n a} (floorEnergy N e p a) ∧
      floorEnergy N e p a ∈ particleCosts N e p (Fintype.card ι - 1) a := by
  let s := particleCosts N e p (Fintype.card ι - 1) a
  obtain ⟨z, hz, _⟩ := shorten hp (one hN p a)
  have ne : s.Nonempty := ⟨z, hz⟩
  have hmin : IsLeast {x | ∃ n, x ∈ particleCosts N e p n a} (s.min' ne) := by
    refine ⟨⟨_, min'_mem _ _⟩, ?_⟩
    rintro x ⟨n, hn⟩
    obtain ⟨y, hy, le⟩ := shorten hp hn
    exact (min'_le s y hy).trans le
  rw [floorEnergy, hmin.csInf_eq]
  exact ⟨hmin, min'_mem _ _⟩

/-- The actual threshold is the largest fusion-compatible table
dominated by the prices, with every optimum attained at finite length. -/
theorem greatest (hN : IsFusionRing N e dual) (hp : ∀ i, 0 ≤ p i) :
    IsGreatest {t : ι → ℝ | t e = 0 ∧ t ≤ p ∧
      ∀ a b c, 0 < N a b c → t c ≤ t a + t b} (floorEnergy N e p) := by
  have min (a : ι) := (least hN hp a).1.2
  have mem (a : ι) := (least hN hp a).2
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact le_antisymm (min e ⟨0, mem_zero.mpr ⟨rfl, rfl⟩⟩) (nonneg hp (mem e))
  · intro a
    exact min a ⟨1, one hN p a⟩
  · exact fun a b c edge ↦ min c ⟨_, fuse hN (mem a) (mem b) edge⟩
  · rintro t ⟨unit, le, sub⟩ a
    exact lower unit sub le (mem a)

/-- A proposed price for each type is its actual threshold exactly when
the vacuum has price zero and no fusion of two particles gives a cheaper
way to reach an output. -/
theorem exact_iff (hN : IsFusionRing N e dual) (hp : ∀ i, 0 ≤ p i) :
    floorEnergy N e p = p ↔
      p e = 0 ∧ ∀ a b c, 0 < N a b c → p c ≤ p a + p b := by
  have h := greatest hN hp
  constructor
  · intro eq
    rw [eq] at h
    exact ⟨h.1.1, h.1.2.2⟩
  · rintro ⟨unit, sub⟩
    exact le_antisymm h.1.2.1 (h.2 ⟨unit, le_rfl, sub⟩)

/-- When the unit has price zero, each capped cost has an actual
configuration with exactly n particles. Here w lists particle types
and s records every intermediate channel, including the vacuum. -/
theorem path_iff (hN : IsFusionRing N e dual) (he : p e = 0) :
    x ∈ particleCosts N e p n a ↔
    ∃ w s : ℕ → ι, s 0 = e ∧ s n = a ∧
      (∀ k < n, 0 < N (w k) (s k) (s (k+1))) ∧ (∑ k ∈ range n, p (w k)) = x := by
  induction n generalizing a x with
  | zero =>
    rw [mem_zero]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨fun _ ↦ a, fun _ ↦ a, by simp⟩
    · rintro ⟨w, s, h, k, _, sum⟩
      exact ⟨k.symm.trans h, by simpa using sum.symm⟩
  | succ n ih =>
    constructor
    · intro hx
      have step : ∃ j i, 0 < N j i a ∧ ∃ z ∈ particleCosts N e p n i, p j + z = x := by
        rcases mem_succ.mp hx with hold | hnew
        · exact ⟨e, a, by simp [hN.unit_left], x, hold, by simp [he]⟩
        · exact hnew
      obtain ⟨j, i, edge, z, hz, rfl⟩ := step
      obtain ⟨w, s, start, stop, edges, sum⟩ := ih.mp hz
      let w' := fun k ↦ if k = n then j else w k
      let s' := fun k ↦ if k = n+1 then a else s k
      refine ⟨w', s', by simp [s', start], by simp [s'], ?_, ?_⟩
      · intro k hk
        by_cases h : k = n
        · subst k
          simpa [w', s', stop] using edge
        · simpa [w', s', h, show k ≠ n+1 by omega] using edges k (by omega)
      · have same : ∑ k ∈ range n, p (w' k) = ∑ k ∈ range n, p (w k) := by
          exact sum_congr rfl fun k hk ↦ by rw [show w' k = w k by
            simp [w', (mem_range.mp hk).ne]]
        rw [sum_range_succ, same, sum, add_comm]
        simp [w']
    · rintro ⟨w, s, start, stop, edges, sum⟩
      refine mem_succ.mpr (.inr ⟨w n, s n, stop ▸ edges n (by omega), _, ih.mpr
        ⟨w, s, start, rfl, fun k hk ↦ edges k (by omega), rfl⟩, ?_⟩)
      rw [add_comm, ← sum_range_succ]
      exact sum

/-- Unlike membership in a cost set with a cap, band width uses the
actual particle count. Zero-price padding realizes that count.
For any positive single-particle bandwidth the union is the full ray. -/
theorem union_bands (hN : IsFusionRing N e dual) (hp : ∀ i, 0 ≤ p i)
    (he : p e = 0) {width : ℝ} (hw : 0 < width) (a : ι) :
    {E : ℝ | ∃ n : ℕ, ∃ w s : ℕ → ι, s 0 = e ∧ s n = a ∧
      (∀ k < n, 0 < N (w k) (s k) (s (k+1))) ∧
        E ∈ Set.Icc (∑ k ∈ range n, p (w k)) ((∑ k ∈ range n, p (w k)) + n * width)} =
      Set.Ici (floorEnergy N e p a) := by
  ext E
  constructor
  · rintro ⟨n, w, s, start, stop, edges, le, _⟩
    exact ((least hN hp a).1.2 ⟨n, (path_iff hN he).mpr
      ⟨w, s, start, stop, edges, rfl⟩⟩).trans le
  · intro low
    obtain ⟨k, hk⟩ := exists_nat_gt ((E - floorEnergy N e p a) / width)
    have le := (div_lt_iff₀ hw).mp hk
    have mem : floorEnergy N e p a ∈ particleCosts N e p (Fintype.card ι - 1 + k) a :=
      mono (by omega) (least hN hp a).2
    obtain ⟨w, s, start, stop, edges, sum⟩ := (path_iff hN he).mp mem
    refine ⟨_, w, s, start, stop, edges, ?_⟩
    rw [sum]
    refine ⟨low, ?_⟩
    rw [Nat.cast_add, add_mul]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι - 1)) hw.le]

/-- Fusion with a zero-threshold type preserves the price in **every**
output. This gives the lower bound after the diagonal extension. -/
theorem soft_fusion (hN : IsFusionRing N e dual) (hp : ∀ i, 0 ≤ p i)
    (soft : floorEnergy N e p a = 0) (edge : 0 < N a b c) :
    floorEnergy N e p c = floorEnergy N e p b := by
  have le (i j : ι) (h : 0 < N a i j) : floorEnergy N e p j ≤ floorEnergy N e p i := by
    simpa only [soft, zero_add] using (greatest hN hp).1.2.2 a i j h
  exact le_antisymm (le b c edge)
    (hN.backward_closed a (fun j ↦ floorEnergy N e p j ≤ floorEnergy N e p c)
      (fun i j h hi ↦ (le i j h).trans hi) edge le_rfl)

end particleCosts

end MPOTensor
