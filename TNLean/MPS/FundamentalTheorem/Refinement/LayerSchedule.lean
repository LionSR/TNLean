/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sets
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Coordinates on marked cycles of a layer permutation

Every layer visits a mark once in \(p\) steps. Group the layers according
to which mark they visit and label each group by the step in the cycle.
-/

@[expose] public section

open Finset

namespace MPSTensor.LayerCycles

variable {ι γ : Type*} {u : ι → γ} [DecidableEq ι] {p : ℕ}

/-- A permutation preserving the layer labels, with one marked position in
each orbit of length \(p\). The last two conditions force every orbit to
have length exactly \(p\), as witnessed by the equivalence below. -/
structure Schedule (u : ι → γ) (p : ℕ) where
  perm : Equiv.Perm ι
  marks : Finset ι
  preserve : ∀ i, u (perm i) = u i
  period : perm ^ p = 1
  visits : ∀ i, ∑ r ∈ range p, (if (perm ^ r) i ∈ marks then 1 else 0 : ℕ) = 1

theorem Schedule.ext {s s' : Schedule u p} (h : s.perm = s'.perm)
    (h' : s.marks = s'.marks) : s = s' := by
  cases s
  cases s'
  simp_all

instance [Finite ι] : Finite (Schedule u p) := by
  let := Fintype.ofFinite ι
  exact Finite.of_injective (fun s : Schedule u p ↦ (s.perm, s.marks))
    (fun _ _ h ↦ Schedule.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)

theorem Schedule.card_marks [Fintype ι] (s : Schedule u p) :
    s.marks.card * p = Fintype.card ι := by
  let f (i : ι) : ℕ := if i ∈ s.marks then 1 else 0
  calc
    s.marks.card * p = ∑ _r ∈ range p, ∑ i, f i := by simp [f, mul_comm]
    _ = ∑ r ∈ range p, ∑ i, f ((s.perm ^ r) i) :=
      sum_congr rfl fun r _ ↦ (Equiv.sum_comp (s.perm ^ r) f).symm
    _ = Fintype.card ι := by rw [sum_comm]; simp [f, s.visits]

variable [NeZero p]

/-- Label every layer by the marked layer in its cycle and the number of
steps since that mark. -/
noncomputable def Schedule.slots [Finite ι] (s : Schedule u p) : s.marks × Fin p ≃ ι := by
  let := Fintype.ofFinite ι
  refine Equiv.ofBijective (fun z ↦ (s.perm ^ z.2.val) z.1.val)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, by simpa using s.card_marks⟩)
  intro i
  obtain ⟨r, hr, hn⟩ := exists_ne_zero_of_sum_ne_zero ((s.visits i).trans_ne one_ne_zero)
  have hm : (s.perm ^ r) i ∈ s.marks := by_contra fun h ↦ hn (ite_eq_right h)
  refine ⟨(⟨_, hm⟩, ⟨(p - r) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩), ?_⟩
  change (s.perm ^ ((p - r) % p)) ((s.perm ^ r) i) = i
  rw [← pow_eq_pow_mod _ s.period, ← Equiv.Perm.mul_apply, ← pow_add,
    Nat.sub_add_cancel (mem_range.mp hr).le, s.period]
  rfl

theorem Schedule.slots_label [Finite ι] (s : Schedule u p) (a : s.marks) (r : Fin p) :
    u (s.slots (a, r)) = u a := by
  change u ((s.perm ^ r.val) a.val) = _
  generalize r.val = n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, s.preserve, ih]

theorem Schedule.slots_zero [Finite ι] (s : Schedule u p) (a : s.marks) :
    s.slots (a, 0) = a := by
  change (s.perm ^ (0 : ℕ)) a.val = _
  simp

open Fin.NatCast in
theorem Schedule.slots_next [Finite ι] (s : Schedule u p) (a : s.marks) (r : Fin p) :
    s.perm (s.slots (a, r)) = s.slots (a, r + 1) := by
  change s.perm ((s.perm ^ r.val) a.val) = (s.perm ^ (r + 1).val) a.val
  have hr : (r + 1).val = (r.val + 1) % p := by
    rw [← Fin.val_natCast, Nat.cast_add, Nat.cast_one, Fin.cast_val_eq_self]
  rw [← Equiv.Perm.mul_apply, ← pow_succ', hr, pow_eq_pow_mod (r.val + 1) s.period]

/-- The number of marks in each label class is independent of the schedule. -/
theorem Schedule.card_fiber [Finite ι] (s : Schedule u p) (c : γ) :
    Nat.card {i : s.marks // u i.val = c} * p = Nat.card {i // u i = c} := by
  classical
  let := Fintype.ofFinite ι
  let f (i : ι) : ℕ := if u i = c then 1 else 0
  have h := Equiv.sum_comp s.slots f
  rw [Fintype.sum_prod_type] at h
  simp only [f, s.slots_label, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum, sum_boole, Nat.cast_id] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, mul_comm]
  exact h

/-- Any two marked cross sections admit a label-preserving matching. -/
theorem Schedule.exists_matching [Finite ι] (s t : Schedule u p) :
    ∃ e : s.marks ≃ t.marks, ∀ i, u (e i).val = u i.val := by
  classical
  have h (c : γ) : Nat.card {i : s.marks // u i.val = c} =
      Nat.card {i : t.marks // u i.val = c} :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne p))
      ((s.card_fiber c).trans (t.card_fiber c).symm)
  let e (c : γ) : {i : s.marks // u i.val = c} ≃ {i : t.marks // u i.val = c} :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h c)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

end MPSTensor.LayerCycles
