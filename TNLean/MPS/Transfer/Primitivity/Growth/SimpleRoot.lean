/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.LieGeneration
import TNLean.MPS.Transfer.Primitivity.Growth.MaxRank
import TNLean.MPS.Transfer.Primitivity.Growth.RankPencil
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A one-dimensional kernel and invariant powers

Let `X` have nullity one and `B` be a unit in the same letter space.
If `B` takes `ker X` into `range X`, the ordered kernel bound applies
directly. Otherwise the Lie normalizer of every normalized power contains
a rank-one idempotent. The construction extracts the spectral projection
at zero of `B⁻¹ X` by a finite-rank specialization.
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

private lemma finite_not_unit_const (X : End F V) (hu : IsUnit Y) :
    {t : F | ¬ IsUnit (t • X - Y)}.Finite := by
  refine (finite_rank_drop_const X Y).subset ?_
  intro t ht
  have hb := Submodule.finrank_lt (mt (isUnit_iff_range_eq_top _).mpr ht)
  change finrank F (range (t • X - Y)) < finrank F (range Y)
  rw [(isUnit_iff_range_eq_top _).mp hu, finrank_top]
  exact hb

variable {B : (End F V)ˣ}

omit [Module.Finite F V] in
private theorem inverse_commutes (B : (End F V)ˣ) (A : (End F V)ˣ)
    {t : F} (ht : t ≠ 0) (ha : A.val = t • X - B.val) :
    (B⁻¹).val * X * ((A⁻¹).val * B.val) =
      (A⁻¹).val * B.val * ((B⁻¹).val * X) := by
  let Y := (B⁻¹).val * X
  let Z := (A⁻¹).val * B.val
  have he : t • Y - 1 = (B⁻¹).val * A.val := by
    rw [ha, mul_sub, mul_smul_comm, Units.inv_mul]
  have hh : (t • Y - 1) * Z = Z * (t • Y - 1) := by
    rw [he]
    simp [Z, mul_assoc]
  rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at hh
  exact smul_right_injective _ ht (sub_left_inj.mp hh)

/-- A singular member forces a nonzero operator in the Lie normalizer
supported on its kernel, commuting with the relative operator. -/
theorem IsNormalizedBy.exists_kernel_map [Infinite F] (h : IsNormalizedBy T S)
    (hb : B.val ∈ S) (hx : X ∈ S) (hu : ¬IsUnit X) :
    ∃ P ∈ lieNormalizer T, P ≠ 0 ∧ X * P = 0 ∧ P * ((B⁻¹).val * X) = 0 := by
  let R := (B⁻¹).val * X
  let L := lieNormalizer T ⊓ ker (sylvester (F := F) R R)
  let f := (mulLeft F X).comp L.subtype
  let g := (mulLeft F B.val).comp L.subtype
  have hn : B.val ∉ range f := by
    rintro ⟨P, he⟩
    apply hu
    rw [isUnit_iff_range_eq_top]
    have hle : range B.val ≤ range X := by
      rw [← he]
      exact range_comp_le_range _ _
    rw [(isUnit_iff_range_eq_top _).mp B.isUnit] at hle
    exact top_unique hle
  have hk : ker f ≠ ⊥ := by
    intro hi
    have he := finite_mem_range_pencil (ker_eq_bot.mp hi) g hn
    obtain ⟨t, ht⟩ := ((he.union (finite_not_unit_const X B.isUnit)).insert 0).exists_notMem
    have ht0 : t ≠ 0 := fun e ↦ ht (.inl e)
    have ht' : IsUnit (t • X - B.val) := not_not.mp fun h ↦ ht (.inr (.inr h))
    let A := ht'.unit
    have ha : A.val ∈ S := S.sub_mem (S.smul_mem t hx) hb
    have hz : (A⁻¹).val * B.val ∈ L := by
      exact ⟨h.relative_mem ha hb, mem_ker.mpr
        (sub_eq_zero.mpr (inverse_commutes B A ht0 ht'.unit_spec))⟩
    refine ht (.inr (.inl ⟨⟨_, hz⟩, ?_⟩))
    change t • (X * ((A⁻¹).val * B.val)) - B.val * ((A⁻¹).val * B.val) = B.val
    rw [← smul_mul_assoc, ← sub_mul, ← ht'.unit_spec]
    exact Units.mul_inv_cancel_left A _
  obtain ⟨P, hp, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hzero : X * P.val = 0 := mem_ker.mp hp
  have hc : R * P.val = P.val * R := sub_eq_zero.mp (mem_ker.mp P.property.2)
  refine ⟨P.val, P.property.1, fun he ↦ hn (Subtype.ext he), hzero, ?_⟩
  change P.val * R = 0
  rw [← hc, show R = _ from rfl, mul_assoc, hzero, mul_zero]

/-- A simple zero eigenvalue of the relative operator yields the whole
Lie normalizer. Simplicity here means that the kernel is a line and
has zero intersection with the relative range. -/
theorem IsNormalizedBy.lie_eq_top_of_simple [CharZero F] (h : IsNormalizedBy T S)
    (hb : B.val ∈ S) (hx : X ∈ S) (he : S ^ N = ⊤)
    (hr : finrank F (ker X) = 1) (hd : ¬ (ker X).map B.val ≤ range X) :
    lieNormalizer T = ⊤ := by
  have hu : ¬IsUnit X := fun h ↦ by
    rw [(isUnit_iff_ker_eq_bot _).mp h, finrank_bot] at hr
    omega
  obtain ⟨P, hp, hn, hxp, hpx⟩ := h.exists_kernel_map hb hx hu
  have hrP : range P = ker X := by
    refine Submodule.eq_of_le_of_finrank_le (range_le_ker_iff.mpr hxp) ?_
    rw [hr]
    exact Nat.pos_of_ne_zero fun h ↦ hn (range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
  let R := (B⁻¹).val * X
  have hkR : ker R = ker X := by
    change ker ((B⁻¹).val.comp X) = _
    rw [ker_comp, (isUnit_iff_ker_eq_bot _).mp (B⁻¹).isUnit, Submodule.comap_bot]
  have hr' : finrank F (range P) = 1 := hrP ▸ hr
  have hrR : range R = ker P := by
    apply Submodule.eq_of_le_of_finrank_le (range_le_ker_iff.mpr hpx)
    change finrank F (ker P) ≤ finrank F (range R)
    have hr₁ := R.finrank_range_add_finrank_ker
    rw [hkR, hr] at hr₁
    have := P.finrank_range_add_finrank_ker
    omega
  obtain ⟨c, hc⟩ := sandwich_scalar hr' 1
  rw [mul_one] at hc
  have hc0 : c ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hc
    have hl : range P ≤ ker P := range_le_ker_iff.mpr hc
    rw [hrP, ← hrR] at hl
    apply hd
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨z, rfl⟩ := hl hv
    exact ⟨z, by change X z = (B.val * (B⁻¹).val * X) z; rw [Units.mul_inv, one_mul]⟩
  apply lieNormalizer_eq_top_of_idempotent ((lieNormalizer T).smul_mem c⁻¹ hp) _ _
    (h.lie_pow_eq_top hb he)
  · rw [smul_mul_assoc, mul_smul_comm, hc, inv_smul_smul₀ hc0]
  · rw [LinearMap.range_smul _ _ (inv_ne_zero hc0), hr']

end MPSTensor.WordGrowth
