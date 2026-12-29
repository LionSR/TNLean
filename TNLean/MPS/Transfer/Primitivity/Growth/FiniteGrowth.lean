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

private theorem saturated_of_permutation [DecidableEq ι] (s : Finset ι)
    (hp : s.image f = s) (hcap : ∀ i, c i ≤ c (f i))
    (hzero : ∀ i, g i 0 = 1) (hle : ∀ i n, g i n ≤ c i)
    (hevent : ∀ i n, N ≤ n → g i n = c i)
    (hstep : ∀ i n, c i = c (f i) → g (f i) n ≤ g i (n + 1))
    (hstay : ∀ i n, c i = c (f i) → g (f i) n = g i (n + 1) →
      g (f i) (n + 1) = g i (n + 2)) (k : ℕ)
    (hk : ∑ i ∈ s, c i ≤ s.card + k) :
    ∀ i ∈ s, g i k = c i := by
  have hinj : Set.InjOn f ↑s := Finset.card_image_iff.mp (congrArg Finset.card hp)
  have hperm (w : ι → ℕ) : ∑ i ∈ s, w (f i) = ∑ i ∈ s, w i :=
    (Finset.sum_image (f := w) hinj).symm.trans (by rw [hp])
  have hc : ∀ i ∈ s, c i = c (f i) :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hcap i)).mp (hperm c).symm
  let G (n : ℕ) := ∑ i ∈ s, g i n
  have hmono (n : ℕ) : G n ≤ G (n + 1) :=
    (hperm (fun i ↦ g i n)).symm.le.trans
      (Finset.sum_le_sum fun i hi ↦ hstep i n (hc i hi))
  have heq (n : ℕ) (he : G n = G (n + 1)) : G (n + 1) = G (n + 2) := by
    have hh : ∀ i ∈ s, g (f i) n = g i (n + 1) :=
      (Finset.sum_eq_sum_iff_of_le (fun i hi ↦ hstep i n (hc i hi))).mp
        ((hperm (fun i ↦ g i n)).trans he)
    exact (hperm (fun i ↦ g i (n + 1))).symm.trans
      (Finset.sum_congr rfl fun i hi ↦ hstay i n (hc i hi) (hh i hi))
  have hfinal (n : ℕ) (he : G n = G (n + 1)) : G n = ∑ i ∈ s, c i := by
    have hconst (m : ℕ) : G n = G (n + m) ∧ G (n + m) = G (n + m + 1) := by
      induction m with
      | zero => exact ⟨rfl, he⟩
      | succ m ih => exact ⟨ih.1.trans ih.2, heq _ ih.2⟩
    exact (hconst N).1.trans (Finset.sum_congr rfl fun i _ ↦ hevent i _ (by omega))
  have hbound (n : ℕ) : (∑ i ∈ s, c i) ≤ G n ∨ s.card + n ≤ G n := by
    induction n with
    | zero => exact Or.inr (by simp [G, hzero])
    | succ n ih =>
      rcases ih with h | h
      · exact Or.inl (h.trans (hmono n))
      rcases (hmono n).eq_or_lt with he | he
      · exact Or.inl (by rw [← he, hfinal n he])
      · exact Or.inr (by omega)
  have hl : (∑ i ∈ s, c i) ≤ G k := (hbound k).elim id (hk.trans ·)
  exact (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i k)).mp
    (le_antisymm (Finset.sum_le_sum fun i _ ↦ hle i k) hl)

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
  induction s using Finset.strongInductionOn generalizing k with
  | _ s ih =>
    by_cases hp : s.image f = s
    · exact saturated_of_permutation s hp hcap hzero hle hevent hstep hstay k hk
    obtain ⟨a, ha, hmiss⟩ : ∃ a ∈ s, a ∉ s.image f := by
      by_contra! hz
      exact hp (Finset.Subset.antisymm (Finset.image_subset_iff.mpr hs) hz)
    have hmem (i : ι) (hi : i ∈ s) : f i ∈ s.erase a := by
      exact Finset.mem_erase.mpr
        ⟨fun he ↦ hmiss (he ▸ Finset.mem_image_of_mem f hi), hs i hi⟩
    have hle' : (s.erase a).card ≤ ∑ i ∈ s.erase a, c i := by
      simpa using (Finset.sum_le_sum (s := s.erase a) (f := fun _ ↦ 1)
        (g := c) (fun i _ ↦ by have := htwo i; omega))
    have he : (s.erase a).card + 1 = s.card :=
      Finset.card_erase_add_one ha
    rw [← Finset.sum_erase_add _ _ ha] at hk
    have hh := htwo a
    have hk' : 0 < k := by omega
    have hi := ih (s.erase a) (Finset.erase_ssubset ha)
      (fun i h ↦ hmem i (Finset.mem_of_mem_erase h)) (k - 1) (by omega)
    intro i hi'
    rw [← Nat.sub_add_cancel hk']
    exact hback i _ (hi _ (hmem i hi'))

end MPSTensor.WordGrowth
