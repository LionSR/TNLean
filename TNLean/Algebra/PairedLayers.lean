/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.CyclicBuffers

/-!
# Local averages at half filling

Choose one member of each pair by an independent fair bit. Every
function observing at most one member of each pair has the same
average as for completely independent bits. This includes functions
on a half-ring, with the pairing by the antipodal involution.
-/

@[expose] public section

noncomputable section

open Finset

namespace Finset

variable {V ι : Type*} [Fintype V] [DecidableEq V] {p : Equiv.Perm V} {U D : Finset V}

private def pairedSet (p : Equiv.Perm V) (U A : Finset V) :=
  univ.filter fun i ↦ if i ∈ U then i ∈ A else p i ∉ A

private theorem card_pairedSet (hp : Function.Involutive p)
    (hu : ∀ i, p i ∈ U ↔ i ∉ U) (A : Finset V) :
    2 * (pairedSet p U A).card = Fintype.card V := by
  let f (i : V) : ℕ := if i ∈ pairedSet p U A then 1 else 0
  have h (i) : f i + f (p i) = 1 := by
    unfold f pairedSet
    by_cases hi : i ∈ U
    · by_cases h : i ∈ A <;> simp [hu i, hi, hp i, h]
    · by_cases h : p i ∈ A <;> simp [hu i, hi, h]
  calc
    _ = (∑ i, f i) + ∑ i, f (p i) := by rw [Equiv.sum_comp p f]; simp [f, two_mul]
    _ = _ := by rw [← sum_add_distrib]; simp [h]

private theorem paired_sum (hp : Function.Involutive p)
    (hd : ∀ i ∈ D, p i ∉ D)
    {f : Finset V → ℝ} (hf : IsLocalOn f D) :
    ∑ A, f (pairedSet p U A) = ∑ A, f A := by
  let τ (i : V) := if (i ∉ U ∧ i ∈ D) ∨ (p i ∉ U ∧ p i ∈ D) then p i else i
  have hτ : Function.Involutive τ := by
    intro i
    unfold τ
    split
    · simp only [hp i]
      split <;> tauto
    · rfl
  let g (A : Finset V) := univ.filter fun i ↦ if i ∈ U then τ i ∈ A else τ i ∉ A
  have hg : Function.Injective g := by
    intro A B he
    ext i
    have h := (Finset.ext_iff.mp he) (τ i)
    by_cases ht : τ i ∈ U
    · simpa [g, ht, hτ i] using h
    · exact not_iff_not.mp (by simpa [g, ht, hτ i] using h)
  let e : Equiv.Perm (Finset V) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  rw [← Equiv.sum_comp e f]
  refine sum_congr rfl fun A _ ↦ hf _ (g A) ?_
  intro i hi
  by_cases h : i ∈ U <;> simp [g, pairedSet, τ, h, hi, hd i hi]

omit [DecidableEq V] in
/-- If no support sees both members of a matched pair, a sum constant
on the middle layer has that same average on the whole cube. -/
theorem sum_eq_of_paired_layer [Fintype ι] {T : ι → Finset V} {f : ι → Finset V → ℝ}
    (hp : Function.Involutive p) (hfix : ∀ i, p i ≠ i)
    (hT : ∀ t, ∀ i ∈ T t, p i ∉ T t) (hf : ∀ t, IsLocalOn (f t) (T t))
    {k : ℕ} (hk : Fintype.card V = 2 * k) {E : ℝ}
    (hc : ∀ A : Finset V, A.card = k → ∑ t, f t A = E) :
    (∑ A : Finset V, ∑ t, f t A) = Fintype.card (Finset V) * E := by
  classical
  let e := Fintype.equivFin V
  let U := univ.filter fun i ↦ e i < e (p i)
  have hu (i) : p i ∈ U ↔ i ∉ U := by
    have h := e.injective.ne (hfix i)
    simp [U, hp i]
    omega
  have h (A) : ∑ t, f t (pairedSet p U A) = E := by
    apply hc
    have := card_pairedSet hp hu A
    omega
  rw [sum_comm]
  conv_lhs =>
    arg 2; ext t
    rw [← paired_sum (U := U) hp (hT t) (hf t)]
  rw [sum_comm]
  simp [h]

end Finset

namespace ZMod

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {N L : ℕ} [NeZero N]
  {e : V ≃ ZMod N} {T : ι → Finset V} {f : ι → Finset V → ℝ}

/-- Exactly at half filling, a sum of functions on intervals of at
most half the ring has the same uniform mean as its constant value
on the middle layer. -/
theorem FitsCyclicInterval.sum_eq_half [Fintype V] (hN : N = 2 * L)
    (hT : ∀ t, FitsCyclicInterval e (T t) L) (hf : ∀ t, IsLocalOn (f t) (T t))
    {E : ℝ} (hc : ∀ A : Finset V, A.card = L → ∑ t, f t A = E) :
    (∑ A : Finset V, ∑ t, f t A) = Fintype.card (Finset V) * E := by
  let p := (e.trans (Equiv.addRight (L : ZMod N))).trans e.symm
  have he (i) : e (p i) = e i + L := by simp [p]
  have hn := NeZero.pos N
  have hp : Function.Involutive p := by
    intro i
    apply e.injective
    rw [he, he, add_assoc, ← Nat.cast_add, show L + L = N by omega, natCast_self, add_zero]
  refine sum_eq_of_paired_layer hp ?_ ?_ hf ((Fintype.card_congr e).trans
    ((ZMod.card N).trans hN)) hc
  · intro i hi
    have h := he i
    rw [hi] at h
    have hv := congrArg ZMod.val (add_left_cancel ((add_zero (e i)).trans h))
    rw [val_zero, val_natCast_of_lt (by omega)] at hv
    omega
  · exact fun t i hi h ↦ (hT t).not_both (le_refl L) (by omega) (he i) ⟨hi, h⟩

end ZMod
