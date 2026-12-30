/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Erase

/-!
# A finite count for coupled dimensions

For each state `i` the observed dimension `g i n` has a capacity `c i`.
Every state has a successor `f i` of at least as large a capacity, and
fullness at the successor propagates back one step. Along equal-capacity
edges dimensions propagate monotonically and equality persists. On a
permutation the total must therefore increase strictly until it reaches
its final value. Transient states cost at most one step each.

Project result used for the two quantum Wielandt indices.
-/

@[expose] public section

namespace MPSTensor.WordGrowth

variable {ι : Type*} {f : ι → ι} {c : ι → ℕ} {g : ι → ℕ → ℕ} {N : ℕ}

/-- On a permutation, a single equality in the total dimension forces it
to be constant from then on. Thus at step `k` either it has stabilized
or the next dimension is at least the initial dimension plus `k+1`. -/
theorem growth_on_cycles [DecidableEq ι] (s : Finset ι)
    (hp : s.image f = s) (hcap : ∀ i, c i ≤ c (f i))
    (hzero : ∀ i, g i 0 = 1)
    (hstep : ∀ i n, c i = c (f i) → g (f i) n ≤ g i (n + 1))
    (hstay : ∀ i n, c i = c (f i) → g (f i) n = g i (n + 1) →
      g (f i) (n + 1) = g i (n + 2)) (k : ℕ) :
    let G n := ∑ i ∈ s, g i n
    Monotone G ∧ ((∀ n ≥ k, G n = G k) ∨ s.card + k + 1 ≤ G (k + 1)) := by
  intro G
  have hinj : Set.InjOn f ↑s := Finset.card_image_iff.mp (congrArg Finset.card hp)
  have hperm (w : ι → ℕ) : ∑ i ∈ s, w (f i) = ∑ i ∈ s, w i :=
    (Finset.sum_image (f := w) hinj).symm.trans (by rw [hp])
  have hc : ∀ i ∈ s, c i = c (f i) :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hcap i)).mp (hperm c).symm
  have hmono (n : ℕ) : G n ≤ G (n + 1) :=
    (hperm (fun i ↦ g i n)).symm.le.trans
      (Finset.sum_le_sum fun i hi ↦ hstep i n (hc i hi))
  have heq (n : ℕ) (he : G n = G (n + 1)) : G (n + 1) = G (n + 2) := by
    have hh : ∀ i ∈ s, g (f i) n = g i (n + 1) :=
      (Finset.sum_eq_sum_iff_of_le (fun i hi ↦ hstep i n (hc i hi))).mp
        ((hperm (fun i ↦ g i n)).trans he)
    exact (hperm (fun i ↦ g i (n + 1))).symm.trans
      (Finset.sum_congr rfl fun i hi ↦ hstay i n (hc i hi) (hh i hi))
  have hm : Monotone G := monotone_nat_of_le_succ hmono
  refine ⟨hm, ?_⟩
  by_cases he : ∃ n ≤ k, G n = G (n + 1)
  · obtain ⟨j, hj, h⟩ := he
    have hconst (n : ℕ) (hn : j ≤ n) : G n = G j ∧ G n = G (n + 1) := by
      induction n, hn using Nat.le_induction with
      | base => exact ⟨rfl, h⟩
      | succ n _ ih => exact ⟨ih.2.symm.trans ih.1, heq n ih.2⟩
    exact Or.inl fun n hn ↦ (hconst n (hj.trans hn)).1.trans (hconst k hj).1.symm
  have h (n : ℕ) (hn : n ≤ k + 1) : s.card + n ≤ G n := by
    induction n with
    | zero => simp [G, hzero]
    | succ n ih =>
      have hlt := lt_of_le_of_ne (hmono n) (fun e ↦ he ⟨n, by omega, e⟩)
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt hlt)
  exact Or.inr (h (k + 1) le_rfl)

/-- A transient state costs one step to remove and one unit of initial
dimension. The scale `m` allows a total cost to be amortized over a
period, with rounding performed only once on the whole sum. -/
theorem saturated_of_cycles [DecidableEq ι] {m b : ℕ} {p : ι → ℕ → Prop}
    (hc : ∀ i, 2 * m ≤ c i)
    (hback : ∀ i n, p (f i) n → p i (n + 1))
    (hcycle : ∀ t : Finset ι, t.image f = t → ∀ k, b + ∑ i ∈ t, c i < m * (t.card + k + 1) →
      ∀ i ∈ t, p i k)
    (s : Finset ι) (hs : ∀ i ∈ s, f i ∈ s) (k : ℕ)
    (hk : b + ∑ i ∈ s, c i < m * (s.card + k + 1)) :
    ∀ i ∈ s, p i k := by
  induction s using Finset.strongInductionOn generalizing k with
  | _ s ih =>
    by_cases hp : s.image f = s
    · exact hcycle s hp k hk
    obtain ⟨a, ha, hmiss⟩ : ∃ a ∈ s, a ∉ s.image f := by
      by_contra! hz
      exact hp (Finset.Subset.antisymm (Finset.image_subset_iff.mpr hs) hz)
    have hmem (i : ι) (hi : i ∈ s) : f i ∈ s.erase a :=
      Finset.mem_erase.mpr ⟨fun he ↦ hmiss (he ▸ Finset.mem_image_of_mem f hi), hs i hi⟩
    have hle : s.card * (2 * m) ≤ ∑ i ∈ s, c i := by
      simpa using (Finset.sum_le_sum (s := s) (f := fun _ ↦ 2 * m) (g := c) (fun i _ ↦ hc i))
    have hk' : 0 < k := by
      by_contra! h
      have hpos := Finset.card_pos.mpr ⟨a, ha⟩
      have hh : m * (s.card + k + 1) ≤ s.card * (2 * m) := by
        rw [← mul_assoc, mul_comm _ m]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hh := hc a
    have he : b + ∑ i ∈ s.erase a, c i < m * ((s.erase a).card + (k - 1) + 1) := by
      rw [← Finset.sum_erase_add _ _ ha] at hk
      have hcard := Finset.card_erase_add_one ha
      rw [show s.card + k + 1 = (s.erase a).card + (k - 1) + 1 + 2 by omega,
        Nat.mul_add, Nat.mul_comm m 2] at hk
      omega
    have hi := ih (s.erase a) (Finset.erase_ssubset ha)
      (fun i h ↦ hmem i (Finset.mem_of_mem_erase h)) (k - 1) he
    intro i hi'
    rw [← Nat.sub_add_cancel hk']
    exact hback i _ (hi _ (hmem i hi'))

/-- Saturation on any finite set closed under the transition. Each state
contributes at most its capacity minus one steps. -/
theorem saturated_of_capacity (s : Finset ι) (hs : ∀ i ∈ s, f i ∈ s)
    (htwo : ∀ i, 2 ≤ c i) (hcap : ∀ i, c i ≤ c (f i))
    (hzero : ∀ i, g i 0 = 1) (hle : ∀ i n, g i n ≤ c i)
    (hevent : ∀ i n, N ≤ n → g i n = c i)
    (hback : ∀ i n, g (f i) n = c (f i) → g i (n + 1) = c i)
    (hstep : ∀ i n, c i = c (f i) → g (f i) n ≤ g i (n + 1))
    (hstay : ∀ i n, c i = c (f i) → g (f i) n = g i (n + 1) →
      g (f i) (n + 1) = g i (n + 2)) (k : ℕ)
    (hk : ∑ i ∈ s, c i ≤ s.card + k) :
    ∀ i ∈ s, g i k = c i := by
  classical
  refine saturated_of_cycles (c := c) (f := f) (m := 1) (b := 0)
    (p := fun i n ↦ g i n = c i) htwo hback ?_ s hs k (by simpa using Nat.lt_succ_of_le hk)
  intro t hp j hj
  obtain ⟨_, hg⟩ := growth_on_cycles t hp hcap hzero hstep hstay j
  have hle' (n : ℕ) : ∑ i ∈ t, g i n ≤ ∑ i ∈ t, c i :=
    Finset.sum_le_sum fun i _ ↦ hle i n
  apply (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ t) ↦ hle i j)).mp
  rcases hg with he | he
  · exact (he (j + N) (by omega)).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ hevent i _ (by omega))
  · simp only [zero_add, one_mul] at hj
    exact (hj.not_ge (he.trans (hle' _))).elim

end MPSTensor.WordGrowth
