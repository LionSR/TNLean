/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TNLean.MPS.Transfer.Primitivity.Growth.RankPencil
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The kernel of an element of maximum rank

The elementary range inclusion for spaces of bounded rank, often called
Flanders' lemma. Project proof over an infinite field, using only a
projection and avoidance of a finite spectrum. It supplies the kernel
vector needed for the exact-length estimate for singular spaces.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth

variable {F V W : Type*} [Field F]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- A matrix space has a member of maximum rank, including the zero space. -/
theorem exists_max_rank (S : Submodule F (End F V)) :
    ∃ X ∈ S, ∀ Y ∈ S, finrank F (range Y) ≤ finrank F (range X) := by
  let s := (fun Y : End F V ↦ finrank F (range Y)) '' (↑S : Set (End F V))
  have hb : BddAbove s := by
    refine ⟨finrank F V, ?_⟩
    rintro _ ⟨Y, _, rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨X, hx, hr⟩ := Nat.sSup_mem (s := s) ⟨_, 0, S.zero_mem, rfl⟩ hb
  exact ⟨X, hx, fun Y hy ↦ (le_csSup hb ⟨Y, hy, rfl⟩).trans_eq hr.symm⟩

omit [Module.Finite F V] in
private theorem projection_killing (U : Submodule F V) {v : V} (hv : v ∉ U) :
    ∃ p : V →ₗ[F] U, (∀ w : U, p w = w) ∧ p v = 0 := by
  let L := Submodule.span F {v}
  have hi : ker (L.mkQ.comp U.subtype) = ⊥ := by
    refine ker_eq_bot'.mpr fun w hw ↦ Subtype.ext ?_
    have hl : (w : V) ∈ ker L.mkQ := mem_ker.mpr hw
    rw [Submodule.ker_mkQ] at hl
    exact Submodule.disjoint_def.mp (Submodule.disjoint_span_singleton_of_notMem hv) w w.property hl
  obtain ⟨q, hq⟩ := exists_leftInverse_of_injective _ hi
  refine ⟨q.comp L.mkQ, fun w ↦ LinearMap.congr_fun hq w, ?_⟩
  have h : v ∈ ker L.mkQ := by rw [Submodule.ker_mkQ]; exact Submodule.mem_span_singleton_self _
  rw [comp_apply, mem_ker.mp h, map_zero]

/-- Flanders' kernel-to-range inclusion. On every line through a
maximum-rank member `X`, the direction sends `ker X` into `range X`. -/
theorem map_ker_le_range_of_max_rank [Infinite F] {S : Submodule F (End F V)}
    {X Y : End F V} (hx : X ∈ S)
    (hm : ∀ T ∈ S, finrank F (range T) ≤ finrank F (range X)) (hy : Y ∈ S) :
    (ker X).map Y ≤ range X := by
  rintro _ ⟨z, hz, rfl⟩
  by_contra hc
  obtain ⟨p, hp, hk⟩ := projection_killing _ hc
  obtain ⟨t, ht⟩ := (finite_not_surjective_on_pencil X Y p hp).exists_notMem
  let B := t • X - Y
  let g := p.comp (range B).subtype
  have hs : Function.Surjective g := not_not.mp ht
  have hi : Function.Injective g :=
    (injective_iff_surjective_of_finrank_eq_finrank
      ((hm B (S.sub_mem (S.smul_mem t hx) hy)).antisymm
        (finrank_le_finrank_of_surjective hs))).mpr hs
  have hb : B z = -Y z := by simp [B, mem_ker.mp hz]
  have he : (⟨B z, mem_range_self B z⟩ : range B) = 0 := by
    apply hi
    rw [map_zero]
    change p (B z) = 0
    rw [hb, map_neg, hk, neg_zero]
  have hzero : B z = 0 := congrArg Subtype.val he
  rw [hb, neg_eq_zero] at hzero
  exact hc (hzero ▸ (range X).zero_mem)

/-- If `A` is injective, a fixed vector outside its range can belong to
the images of `tA-B` for only finitely many scalars. -/
theorem finite_mem_range_pencil {A : V →ₗ[F] W} (ha : Function.Injective A)
    (B : V →ₗ[F] W) {w : W} (hw : w ∉ range A) :
    {t : F | w ∈ range (t • A - B)}.Finite := by
  obtain ⟨p, hp, hz⟩ := projection_killing _ hw
  refine (finite_not_surjective_on_pencil A B p hp).subset ?_
  intro t ht hs
  let g := p.comp (range (t • A - B)).subtype
  have hle : finrank F (range (t • A - B)) ≤ finrank F (range A) := by
    rw [finrank_range_of_inj ha]
    exact finrank_range_le _
  have hi : Function.Injective g :=
    (injective_iff_surjective_of_finrank_eq_finrank
      (hle.antisymm (finrank_le_finrank_of_surjective hs))).mpr hs
  have h0 : (⟨w, ht⟩ : range (t • A - B)) = 0 := by
    apply hi
    rw [map_zero]
    exact hz
  have : w = 0 := congrArg Subtype.val h0
  exact hw (this ▸ (range A).zero_mem)

end MPSTensor.WordGrowth
