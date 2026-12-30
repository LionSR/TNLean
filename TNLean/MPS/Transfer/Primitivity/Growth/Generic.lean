/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Commutator
import TNLean.MPS.Transfer.Primitivity.Growth.RankPencil
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Common witnesses for left and right shift disagreement

At each positive level before saturation, either the word span is
invariant under conjugation by every invertible letter or there is
an invertible letter separating the two shifts. The latter witnesses
can all be chosen equal. This is a finite rank-avoidance argument.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {k n N : ℕ}

private def shifts (T : Submodule F (End F V)) (X : End F V) :
    (T × T) →ₗ[F] End F V :=
  ((mulLeft F X).comp T.subtype).coprod ((mulRight F X).comp T.subtype)

private theorem shift_rank (hu : IsUnit X) :
    Separates S X X n ↔ finrank F (S ^ n : Submodule F (End F V)) <
      finrank F (range (shifts (S ^ n) X)) := by
  unfold shifts
  rw [range_coprod, range_comp, range_comp, Submodule.range_subtype,
    ← finrank_map_mulLeft (S ^ n) hu]
  exact ⟨fun h ↦ Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne le_sup_left fun he ↦ h (he.symm ▸ le_sup_right)),
    fun h he ↦ (lt_irrefl _ (by rwa [sup_eq_left.mpr he] at h))⟩

omit [Module.Finite F V] in
private lemma shifts_sub (T : Submodule F (End F V)) (X Y : End F V) (t : F) :
    shifts T (t • X - Y) = t • shifts T X - shifts T Y := by
  apply LinearMap.ext
  rintro ⟨A, B⟩
  change (t • X - Y) * A.val + B.val * (t • X - Y) =
    t • (X * A.val + B.val * X) - (Y * A.val + B.val * Y)
  rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add]
  abel

/-- A single-level separation is preserved along a pencil through
the separating unit outside a finite exceptional set. -/
theorem finite_lose_shift (Y : End F V) (hu : IsUnit X)
    (h : Separates S X X n) :
    {t : F | IsUnit (t • X - Y) ∧ ¬ Separates S (t • X - Y) (t • X - Y) n}.Finite := by
  refine (finite_rank_drop (shifts (S ^ n) X) (shifts (S ^ n) Y)).subset ?_
  rintro t ⟨ht, hs⟩
  have hm := le_of_not_gt (mt (shift_rank ht).mpr hs)
  rw [shifts_sub] at hm
  exact hm.trans_lt ((shift_rank hu).mp h)

/-- Vary a unit within its line with a second operator. Only finitely many
parameters produce a singular matrix. -/
theorem finite_not_isUnit (hu : IsUnit X) (Y : End F V) :
    {t : F | ¬ IsUnit (t • X - Y)}.Finite := by
  refine (finite_rank_drop X Y).subset ?_
  intro t ht
  have hb := Submodule.finrank_lt (mt (isUnit_iff_range_eq_top _).mpr ht)
  change finrank F (range (t • X - Y)) < finrank F (range X)
  rw [(isUnit_iff_range_eq_top _).mp hu, finrank_top]
  exact hb

/-- Over an infinite field, if at each of finitely many lengths a unit
separates the shifts, a single unit separates them all. -/
theorem exists_common_separator [Infinite F] (hx : X ∈ S) (hu : IsUnit X)
    (s : Finset ℕ) (h : ∀ n ∈ s, ∃ Y ∈ S, IsUnit Y ∧ Separates S Y Y n) :
    ∃ Y ∈ S, IsUnit Y ∧ ∀ n ∈ s, Separates S Y Y n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨X, hx, hu, by simp⟩
  | insert n s _ ih =>
    obtain ⟨A, ha, hau, has⟩ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    obtain ⟨B, hb, hbu, hbs⟩ := h n (Finset.mem_insert_self _ _)
    let bad (j : ℕ) := {t : F | IsUnit (t • A - B) ∧ ¬ Separates S (t • A - B) (t • A - B) j}
    have hs := (s.finite_toSet.biUnion (t := bad) fun j hj ↦ finite_lose_shift B hau (has j hj))
    have hnew : {t : F | IsUnit (t • A - B) ∧
        ¬ Separates S (t • A - B) (t • A - B) n}.Finite := by
      refine (finite_rank_drop_const (shifts (S ^ n) A) (shifts (S ^ n) B)).subset ?_
      rintro t ⟨ht, ht'⟩
      have hm := le_of_not_gt (mt (shift_rank ht).mpr ht')
      rw [shifts_sub] at hm
      exact hm.trans_lt ((shift_rank hbu).mp hbs)
    obtain ⟨t, ht⟩ := ((hs.union hnew).union (finite_not_isUnit hau B)).exists_notMem
    have htu : IsUnit (t • A - B) := not_not.mp fun h ↦ ht (.inr h)
    refine ⟨_, S.sub_mem (S.smul_mem t ha) hb, htu, ?_⟩
    intro j hj
    by_contra hc
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ht (.inl (.inr ⟨htu, hc⟩))
    · exact ht (.inl (.inl (Set.mem_iUnion₂.mpr ⟨j, hj, htu, hc⟩)))

/-- In every space containing a unit, at least one positive power
up to the companion length is invariant under conjugation by every
invertible letter. -/
theorem exists_normalized_power [Infinite F] (hx : X ∈ S) (hu : IsUnit X)
    (hk : finrank F V * (finrank F V - 1) + 1 ≤ k) :
    ∃ n, 0 < n ∧ n ≤ k ∧ ∀ Y ∈ S, IsUnit Y →
      (S ^ n).map (mulRight F Y) ≤ (S ^ n).map (mulLeft F Y) := by
  by_contra! h
  let s := (Finset.range k).image Nat.succ
  obtain ⟨A, ha, hau, has⟩ := exists_common_separator hx hu s (by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    exact h _ (Nat.succ_pos _) (Finset.mem_range.mp hm))
  have hl := (card_separates_le ha ha hau s has).trans (finrank_commutator_le A)
  rw [show s.card = k by simp [s, Finset.card_image_of_injective _ Nat.succ_injective]] at hl
  omega

end MPSTensor.WordGrowth
