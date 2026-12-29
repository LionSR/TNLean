/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Centralizer
public import TNLean.MPS.Transfer.Primitivity.Growth.RowImage
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Counting the disagreement between left and right shifts

For letters `X,Y` with `X` invertible, consider the intersection of
`S^n` with the image of the Sylvester map `Z ↦ XZ - ZY`. Its dimension
cannot decrease, and increases whenever `S^n Y` is not contained in
`X S^n`. All such increases take place inside a single subspace. In
particular at most `D(D−1)` of them are possible when `Y=X`.

Project argument for the exact-length spanning problem.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {E : Type*} [Ring E] [Algebra F E] [Module.Finite F E]
  {S T : Submodule F E} {X Y : E} {k n N : ℕ}

/-- Disagreement between a right shift by `Y` and a left shift by `X`. -/
def Separates (S : Submodule F E) (X Y : E) (n : ℕ) : Prop :=
  ¬ (S ^ n).map (mulRight F Y) ≤ (S ^ n).map (mulLeft F X)

/-- The portion of an exact power lying in the image of a Sylvester map. -/
def shiftDim (S : Submodule F E) (X Y : E) (n : ℕ) : ℕ :=
  finrank F ↥(S ^ n ⊓ range (sylvester (F := F) X Y) : Submodule F E)

omit [Module.Finite F E] in
/-- Left multiplication by a unit preserves the dimension of a subspace. -/
theorem finrank_map_mulLeft (T : Submodule F E) (hu : IsUnit X) :
    finrank F (T.map (mulLeft F X)) = finrank F T := by
  have h := finrank_range_of_inj (f := (mulLeft F X).comp T.subtype)
    (fun _ _ h ↦ Subtype.ext (hu.mul_left_cancel h))
  rwa [range_comp, Submodule.range_subtype] at h

omit [Module.Finite F E] in
private theorem shift_subspace_le (T : Submodule F E) (hX : X ∈ S) (Y : E) :
    (T ⊓ range (sylvester (F := F) X Y) : Submodule F E).map (mulLeft F X) ≤
      S * T ⊓ range (sylvester (F := F) X Y) := by
  rintro _ ⟨Z, ⟨hz, W, rfl⟩, rfl⟩
  refine ⟨Submodule.mul_mem_mul hX hz, X * W, ?_⟩
  simp only [sylvester_apply, mulLeft_apply, mul_sub, mul_assoc]

/-- Growth inside the fixed Sylvester image under one extra letter. -/
theorem shiftDim_le (hX : X ∈ S) (hu : IsUnit X) (Y : E) (n : ℕ) :
    shiftDim S X Y n ≤ shiftDim S X Y (n + 1) := by
  unfold shiftDim
  rw [pow_succ', ← finrank_map_mulLeft _ hu]
  exact Submodule.finrank_mono (shift_subspace_le _ hX Y)

/-- A right shift outside the left shift produces a new independent
direction inside the Sylvester image. -/
theorem Separates.shiftDim_lt (h : Separates S X Y n) (hX : X ∈ S) (hY : Y ∈ S)
    (hu : IsUnit X) : shiftDim S X Y n < shiftDim S X Y (n + 1) := by
  unfold shiftDim
  rw [pow_succ', ← finrank_map_mulLeft _ hu]
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (shift_subspace_le _ hX Y) ?_
  intro he
  apply h
  rintro _ ⟨Z, hz, rfl⟩
  have hzy : Z * Y ∈ S * S ^ n := by
    rw [← pow_succ', pow_succ]
    exact Submodule.mul_mem_mul hz hY
  have hd : X * Z - Z * Y ∈ (S ^ n).map (mulLeft F X) := by
    have hm : X * Z - Z * Y ∈ S * S ^ n ⊓ range (sylvester (F := F) X Y) :=
      ⟨Submodule.sub_mem _ (Submodule.mul_mem_mul hX hz) hzy, Z, rfl⟩
    rw [← he] at hm
    exact Submodule.map_mono inf_le_left hm
  have hz' : X * Z ∈ (S ^ n).map (mulLeft F X) := ⟨Z, hz, rfl⟩
  rw [mulRight_apply]
  simpa using Submodule.sub_mem _ hz' hd

/-- Every level before `k` separating the two shifts contributes at
least one dimension to their Sylvester image at level `k`. -/
theorem card_separates_le_shiftDim (hX : X ∈ S) (hY : Y ∈ S) (hu : IsUnit X)
    (t : Finset ℕ) (h : ∀ n ∈ t, Separates S X Y n) (k : ℕ) :
    (∀ n ∈ t, n < k) → t.card ≤ shiftDim S X Y k := by
  induction k generalizing t with
  | zero =>
    intro he
    have ht : t = ∅ := Finset.eq_empty_of_forall_notMem (fun n hn ↦ (Nat.not_lt_zero n) (he n hn))
    simp [ht]
  | succ k ih =>
    intro he
    by_cases hk : k ∈ t
    · have hle := ih (t.erase k) (fun n hn ↦ h n (Finset.mem_of_mem_erase hn)) (by
        intro n hn
        have := he n (Finset.mem_of_mem_erase hn)
        have := (Finset.mem_erase.mp hn).1
        omega)
      have := (h k hk).shiftDim_lt hX hY hu
      have := Finset.card_erase_add_one hk
      omega
    · refine (ih t h ?_).trans (shiftDim_le hX hu Y k)
      intro n hn
      have : n ≠ k := fun heq ↦ hk (heq ▸ hn)
      have := he n hn
      omega

/-- At most `rank(Z ↦ XZ - ZY)` distinct levels separate the two shifts.
This estimate also applies to non-normal spaces. -/
theorem card_separates_le (hX : X ∈ S) (hY : Y ∈ S) (hu : IsUnit X)
    (t : Finset ℕ) (h : ∀ n ∈ t, Separates S X Y n) :
    t.card ≤ finrank F (range (sylvester (F := F) X Y)) := by
  exact (card_separates_le_shiftDim hX hY hu t h (t.sup _root_.id + 1)
    (fun n hn ↦ Nat.lt_succ_of_le (Finset.le_sup (f := _root_.id) hn))).trans
      (Submodule.finrank_mono inf_le_right)

/-- A single letter with distinct left and right shifts at every
positive proper power gives the companion length bound. -/
theorem full_of_separates [Infinite F] {S : Submodule F (End F V)} {X : End F V}
    (hx : X ∈ S) (hu : IsUnit X)
    (hs : ∀ n, 0 < n → S ^ n ≠ ⊤ → Separates S X X n)
    (hk : finrank F V * (finrank F V - 1) + 1 ≤ k) : S ^ k = ⊤ := by
  by_contra h
  have hh (n : ℕ) (hn : 0 < n) (hle : n ≤ k) : S ^ n ≠ ⊤ := by
    intro ht
    exact h (Wielandt.submodule_pow_eq_top_of_le hn ht hle)
  let t := (Finset.range k).image Nat.succ
  have hr : t.card ≤ finrank F V * (finrank F V - 1) := by
    refine (card_separates_le hx hx hu t ?_).trans (finrank_commutator_le X)
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    exact hs _ (Nat.succ_pos _) (hh _ (Nat.succ_pos _) (Finset.mem_range.mp hm))
  rw [show t.card = k by simp [t, Finset.card_image_of_injective _ Nat.succ_injective]] at hr
  omega

end MPSTensor.WordGrowth
