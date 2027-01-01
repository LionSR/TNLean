/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.Complex.Basic
import QICLean.Algebra.Polynomial.ScalarPowerSumIdentity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Finite character test at the self-dual circle

An SO(4) element has two SU(2) traces, defined up to a simultaneous
change of sign. Character sums of bidegree (j,k) for j+k even through
twice the group order recover the complete multiset of trace pairs
modulo that sign. Tensors of Chebyshev characters are the measured
multiplicities after dividing by the group order. The proof combines
their recursion with the finite power-sum identity.

See the size theorem for common circle fields in TNLean #11725.
-/

@[expose] public section

noncomputable section

namespace ChargeSpectrum.Circle

open Polynomial

variable {ι : Type*} [Fintype ι]

/-- A trace pair up to simultaneous sign, encoded by the three
quadratic monomials. -/
def rotationData (z : ℂ × ℂ) : ℂ × ℂ × ℂ := (z.1 ^ 2, z.1 * z.2, z.2 ^ 2)

/-- The (j,k) character sum in the trace coordinates of the two lifts. -/
def rotationCharacter (x : ι → ℂ × ℂ) (j k : ℤ) : ℂ :=
  ∑ i, (Chebyshev.S ℂ j).eval (x i).1 * (Chebyshev.S ℂ k).eval (x i).2

private def moment (x : ι → ℂ × ℂ) (t : ℂ) (m : ℕ) (j k : ℤ) : ℂ :=
  ∑ i, ((x i).1 + t * (x i).2) ^ m *
    (Chebyshev.S ℂ j).eval (x i).1 * (Chebyshev.S ℂ k).eval (x i).2

private theorem moment_succ (x : ι → ℂ × ℂ) (t : ℂ) (m : ℕ) (j k : ℤ) :
    moment x t (m + 1) j k = moment x t m (j + 1) k + moment x t m (j - 1) k +
      t * (moment x t m j (k + 1) + moment x t m j (k - 1)) := by
  unfold moment
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ, Chebyshev.S_add_one ℂ j, Chebyshev.S_add_one ℂ k]
  simp only [eval_sub, eval_mul, eval_X]
  ring

private theorem moment_eq {x y : ι → ℂ × ℂ}
    (h : ∀ j k : ℤ, 0 ≤ j → 0 ≤ k → (j + k) % 2 = 0 → j + k ≤ 2 * Fintype.card ι →
      rotationCharacter x j k = rotationCharacter y j k)
    (t : ℂ) (m : ℕ) (j k : ℤ) (hj : -1 ≤ j) (hk : -1 ≤ k)
    (even : (j + k + m) % 2 = 0) (bound : j + k + m ≤ 2 * Fintype.card ι) :
    moment x t m j k = moment y t m j k := by
  induction m generalizing j k with
  | zero =>
    by_cases lj : j = -1
    · simp [moment, lj]
    by_cases lk : k = -1
    · simp [moment, lk]
    simpa [moment, rotationCharacter] using h j k (by omega) (by omega) (by omega) (by omega)
  | succ m ih =>
    by_cases lj : j = -1
    · simp [moment, lj]
    by_cases lk : k = -1
    · simp [moment, lk]
    rw [moment_succ, moment_succ,
      ih (j + 1) k (by omega) hk (by omega) (by omega),
      ih (j - 1) k (by omega) hk (by omega) (by omega),
      ih j (k + 1) hj (by omega) (by omega) (by omega),
      ih j (k - 1) hj (by omega) (by omega) (by omega)]

private theorem projected_multiset {x y : ι → ℂ × ℂ}
    (h : ∀ j k : ℤ, 0 ≤ j → 0 ≤ k → (j + k) % 2 = 0 → j + k ≤ 2 * Fintype.card ι →
      rotationCharacter x j k = rotationCharacter y j k)
    (t : ℂ) :
    Finset.univ.val.map (fun i ↦ ((x i).1 + t * (x i).2) ^ 2) =
      Finset.univ.val.map (fun i ↦ ((y i).1 + t * (y i).2) ^ 2) := by
  apply Matrix.sum_pow_eq_implies_multiset_eq_of_le_card
  intro m _ hm
  simpa [moment, pow_mul] using moment_eq h t (2 * m) 0 0 (by decide) (by decide)
    (by omega) (by omega)

private theorem same_first {z w : ℂ × ℂ} (e : rotationData z = rotationData w)
    (h : z.1 = w.1) : z = w ∨ z = -w := by
  have left : z.1 * z.2 = w.1 * w.2 := congrArg (fun a ↦ a.2.1) e
  rw [h] at left
  by_cases hz : w.1 = 0
  · have right : z.2 ^ 2 = w.2 ^ 2 := congrArg (fun a ↦ a.2.2) e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp right with h' | h'
    · exact Or.inl (Prod.ext h h')
    · exact Or.inr (Prod.ext (by simp [h, hz]) h')
  exact Or.inl (Prod.ext h (mul_left_cancel₀ hz left))

/-- No independent sign change is implicit. The two lifts have the
same conjugacy data exactly up to the diagonal central involution. -/
theorem rotationData_eq_iff {z w : ℂ × ℂ} :
    rotationData z = rotationData w ↔ z = w ∨ z = -w := by
  constructor
  · intro h
    have left : z.1 ^ 2 = w.1 ^ 2 := congrArg Prod.fst h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp left with h' | h'
    · exact same_first h h'
    · have eq : rotationData z = rotationData (-w) := by rw [h]; simp [rotationData]
      simpa only [neg_neg] using (same_first eq h').symm
  · rintro (rfl | rfl) <;> simp [rotationData]


private theorem exists_readout (s : Set (ℂ × ℂ)) (hs : s.Finite) :
    ∃ (t : ℂ) (f : ℂ → ℂ × ℂ × ℂ),
      ∀ z ∈ s, f ((z.1 + t * z.2) ^ 2) = rotationData z := by
  classical
  let u := s ∪ (fun z : ℂ × ℂ ↦ -z) '' s
  let bad (zw : (ℂ × ℂ) × (ℂ × ℂ)) := (zw.2.1 - zw.1.1) / (zw.1.2 - zw.2.2)
  have hu : u.Finite := hs.union (hs.image _)
  obtain ⟨t, ht⟩ := ((hs.prod hu).image bad).exists_notMem
  have inj (z : ℂ × ℂ) (hz : z ∈ s) (w : ℂ × ℂ) (hw : w ∈ u)
      (e : z.1 + t * z.2 = w.1 + t * w.2) : z = w := by
    by_cases h : z.2 = w.2
    · rw [h] at e
      exact Prod.ext (add_right_cancel e) h
    apply False.elim
    apply ht
    refine ⟨(z, w), ⟨hz, hw⟩, ?_⟩
    change (w.1 - z.1) / (z.2 - w.2) = t
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    linear_combination -e
  have single (z w : ℂ × ℂ) (hz : z ∈ s) (hw : w ∈ s)
      (e : (z.1 + t * z.2) ^ 2 = (w.1 + t * w.2) ^ 2) :
      rotationData z = rotationData w := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h | h
    · rw [inj z hz w (Or.inl hw) h]
    · have eq : z = -w := inj z hz (-w) (Or.inr ⟨w, hw, rfl⟩) (by
        simpa [neg_add, mul_neg, add_comm] using h)
      simp [eq, rotationData]
  have choose_one (v : ℂ) : ∃ a, ∀ z ∈ s,
      (z.1 + t * z.2) ^ 2 = v → a = rotationData z := by
    by_cases h : ∃ w ∈ s, (w.1 + t * w.2) ^ 2 = v
    · obtain ⟨w, hw, rfl⟩ := h
      exact ⟨rotationData w, fun z hz e ↦ single w z hw hz e.symm⟩
    exact ⟨0, fun z hz e ↦ (h ⟨z, hz, e⟩).elim⟩
  choose f hf using choose_one
  exact ⟨t, f, fun z hz ↦ hf _ z hz rfl⟩

/-- The joint character table through total degree twice the cardinality
determines the whole multiset of conjugacy data. The two finite groups
can be indexed in any order. -/
theorem rotationData_eq_of_characters {x y : ι → ℂ × ℂ}
    (h : ∀ j k : ℤ, 0 ≤ j → 0 ≤ k → (j + k) % 2 = 0 → j + k ≤ 2 * Fintype.card ι →
      rotationCharacter x j k = rotationCharacter y j k) :
    Finset.univ.val.map (fun i ↦ rotationData (x i)) =
      Finset.univ.val.map (fun i ↦ rotationData (y i)) := by
  obtain ⟨t, f, hf⟩ := exists_readout (Set.range x ∪ Set.range y)
    ((Set.finite_range _).union (Set.finite_range _))
  have hx (i : ι) := hf (x i) (Or.inl ⟨i, rfl⟩)
  have hy (i : ι) := hf (y i) (Or.inr ⟨i, rfl⟩)
  have e := congrArg (Multiset.map f) (projected_multiset h t)
  simpa only [Multiset.map_map, Function.comp_def, hx, hy] using e

end ChargeSpectrum.Circle

end
