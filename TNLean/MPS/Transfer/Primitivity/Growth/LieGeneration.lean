/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Normalizer
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import QICLean.Kraus.Wielandt.Shitov.HeadQuotients

/-!
# A rank-one idempotent forces the whole Lie normalizer

An irreducible Lie algebra of operators containing a rank-one idempotent
contains all operators. Here we use the stronger available hypothesis
that some power of its linear span is full. The argument only uses
commutators, the rank-one compression formula and a two-sided span.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}
variable {P : End F V}

/-- Multiplication on both sides by a rank-one operator reduces an
arbitrary operator to a scalar multiple of the rank-one operator. -/
theorem sandwich_scalar (hr : finrank F (range P) = 1) (X : End F V) :
    ∃ c : F, P * X * P = c • P := by
  obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show range P ≠ ⊥ from fun h ↦ by rw [h, finrank_bot] at hr; omega)
  have hlin : Submodule.span F {u} = range P :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
      (by rw [finrank_span_singleton hne, hr])
  have hw (w : V) : ∃ c : F, c • u = P w := Submodule.mem_span_singleton.mp
    (by rw [hlin]; exact mem_range_self _ _)
  obtain ⟨c, hc⟩ := hw (X u)
  refine ⟨c, LinearMap.ext fun z ↦ ?_⟩
  obtain ⟨d, hd⟩ := hw z
  change P (X (P z)) = c • P z
  rw [← hd, map_smul, map_smul, ← hc, smul_comm]

private theorem split_idempotent [CharZero F] (hp : P ∈ lieNormalizer T) (he : P * P = P)
    (hr : finrank F (range P) = 1) (hx : X ∈ lieNormalizer T) :
    X * P ∈ lieNormalizer T ∧ P * X ∈ lieNormalizer T := by
  let L := lieNormalizer T
  have hh := commutator_mem_lieNormalizer hx hp
  have h₂ := commutator_mem_lieNormalizer hh hp
  obtain ⟨c, hc⟩ := sandwich_scalar hr X
  have hs : X * P + P * X ∈ L := by
    have hm := L.add_mem h₂ (L.add_mem (L.smul_mem c hp) (L.smul_mem c hp))
    rw [← hc, sub_mul, mul_sub, ← mul_assoc P X, mul_assoc X P, he, ← mul_assoc P P, he] at hm
    convert hm using 1
    abel
  have hz : (2 : F) ≠ 0 := two_ne_zero
  constructor
  · apply (L.smul_mem_iff hz).mp
    rw [two_smul]
    convert L.add_mem hs hh using 1
    abel
  · apply (L.smul_mem_iff hz).mp
    rw [two_smul]
    convert L.sub_mem hs hh using 1
    abel

private theorem corner (hp : P ∈ lieNormalizer T) (he : P * P = P)
    (hr : finrank F (range P) = 1) (hx : X * P ∈ lieNormalizer T)
    (hy : P * Y ∈ lieNormalizer T) : X * P * Y ∈ lieNormalizer T := by
  obtain ⟨c, hc⟩ := sandwich_scalar hr (Y * X)
  have h := commutator_mem_lieNormalizer hx hy
  rw [← mul_assoc, mul_assoc X P, he, mul_assoc P Y, ← mul_assoc Y X,
    ← mul_assoc P (Y * X), hc] at h
  exact (lieNormalizer T).sub_mem_iff_left ((lieNormalizer T).smul_mem c hp) |>.mp h

private theorem products_idempotent [CharZero F] (hp : P ∈ lieNormalizer T)
    (he : P * P = P) (hr : finrank F (range P) = 1) (n : ℕ)
    (hx : X ∈ lieNormalizer T ^ n) :
    X * P ∈ lieNormalizer T ∧ P * X ∈ lieNormalizer T := by
  let L := lieNormalizer T
  induction n generalizing X with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span] at hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    exact ⟨L.smul_mem c hp, L.smul_mem c hp⟩
  | succ n ih =>
    constructor
    · rw [pow_succ'] at hx
      refine Submodule.mul_induction_on hx (C := fun A ↦ A * P ∈ L) ?_ ?_
      · intro A ha B hb
        have h₁ := (ih hb).1
        have h₂ := (split_idempotent hp he hr ha).2
        rw [mul_assoc]
        exact (L.sub_mem_iff_left (corner hp he hr h₁ h₂)).mp
          (commutator_mem_lieNormalizer ha h₁)
      · intro A B ha hb
        rw [add_mul]
        exact L.add_mem ha hb
    · rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx (C := fun A ↦ P * A ∈ L) ?_ ?_
      · intro A ha B hb
        have h₁ := (ih ha).2
        have h₂ := (split_idempotent hp he hr hb).1
        rw [← mul_assoc]
        have h₃ := corner hp he hr h₂ h₁
        rw [mul_assoc] at h₃
        exact (L.sub_mem_iff_left h₃).mp (commutator_mem_lieNormalizer h₁ hb)
      · intro A B ha hb
        rw [mul_add]
        exact L.add_mem ha hb

/-- A full power and a rank-one idempotent promote the Lie normalizer
to the whole endomorphism algebra. -/
theorem lieNormalizer_eq_top_of_idempotent [CharZero F] (hp : P ∈ lieNormalizer T)
    (he : P * P = P) (hr : finrank F (range P) = 1) (hN : lieNormalizer T ^ N = ⊤) :
    lieNormalizer T = ⊤ := by
  have hall (X : End F V) := products_idempotent (X := X) hp he hr N
    (by rw [hN]; exact Submodule.mem_top)
  obtain ⟨u, ⟨v, rfl⟩, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show range P ≠ ⊥ from fun h ↦ by rw [h, finrank_bot] at hr; omega)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F hne
  let A := fun X : End F V ↦ X * P
  have ht : (⊤ : Submodule F V) ≤ ⨆ X, range (A X) := by
    intro y _
    exact Submodule.mem_iSup_of_mem (p := fun X ↦ range (A X)) (f.smulRight y)
      ⟨v, by simp [A, hf]⟩
  have hl : (⨆ X, range (Wielandt.postcomp V (A X))) ≤ lieNormalizer T := by
    refine iSup_le fun X ↦ ?_
    rintro _ ⟨Y, rfl⟩
    exact corner hp he hr (hall X).1 (hall Y).2
  apply top_unique
  intro X _
  exact hl ((Wielandt.mem_iSup_range_postcomp_iff A X).mpr (le_top.trans ht))

end MPSTensor.WordGrowth
