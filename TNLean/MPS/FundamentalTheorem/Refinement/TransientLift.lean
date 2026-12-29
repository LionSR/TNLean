/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausCPTP
public import QICLean.Channel.KrausMap.KrausRank
public import TNLean.MPS.FundamentalTheorem.Refinement.OrthogonalInputRank
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import QICLean.Channel.KrausMap.CompletelyPositiveClosure
import QICLean.Channel.KrausMap.KrausRectangular

/-!
# A jump sharing the coherent Kraus operator

Suppose a channel has a single unitary evolution on its output corner.
The complementary input normally goes straight to that corner. Send a
part of it through a square-zero jump first, using the same Kraus label
as the unitary evolution. The direct and delayed paths combine at step
two, and there is no path with two jumps. The direct part now needs at
most the product of the corner dimensions minus one Kraus operator.
-/

@[expose] public section

/-!
## Removing one Kraus direction by a transient jump

A full-rank rectangular operation permits subtraction of a small positive
multiple of any fixed completely positive operation. At the maximal
multiple, the difference loses rank. For the transient input corner the
direction is a single square-zero jump followed by the original operation
and the inverse coherent evolution on the output.
-/

open Matrix ChoiRectangular
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MPSTensor.Transient

private theorem positive_interval {ι : Type} [Finite ι]
    {A B : Matrix ι ι ℂ} (ha : A.PosDef) (hb : B.PosSemidef) (hne : B ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → ((A - s • B).PosSemidef ↔ s ≤ r) := by
  classical
  let := Fintype.ofFinite ι
  let R := ha.posSemidef.supportInvSqrt
  have hu : IsUnit R := by
    apply isUnit_of_mul_isUnit_left (y := CFC.sqrt A)
    unfold R
    rw [ha.posSemidef.supportInvSqrt_mul_sqrt, ha.supportProj_eq_one]
    exact isUnit_one
  have hpos : 0 < ‖R * B * R‖ := norm_pos_iff.mpr fun hz ↦ hne <|
    hu.mul_left_cancel (hu.mul_right_cancel (by rwa [Matrix.mul_zero, Matrix.zero_mul]))
  refine ⟨1 / ‖R * B * R‖, by positivity, fun s hs ↦ ?_⟩
  rw [le_div_iff₀ hpos]
  apply ha.posSemidef.sub_smul_posSemidef_iff hb hs
  intro v hv
  have hz : v = 0 := Matrix.mulVec_injective_of_isUnit ha.isUnit (by rwa [Matrix.mulVec_zero])
  rw [hz, Matrix.mulVec_zero]

private theorem exists_pos_rank_drop {ι : Type} [Fintype ι]
    {A B : Matrix ι ι ℂ} (ha : A.PosDef) (hb : B.PosSemidef) (hne : B ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (A - r • B).PosSemidef ∧ (A - r • B).rank < Fintype.card ι := by
  classical
  obtain ⟨r, hr, h⟩ := positive_interval ha hb hne
  have hp := (h r hr).2 le_rfl
  refine ⟨r, hr, hp, ?_⟩
  by_contra! hge
  have he := le_antisymm (Matrix.rank_le_card_width _) hge
  have hd : (A - r • B).PosDef := hp.posDef_iff_isUnit.mpr
    (Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr he))
  obtain ⟨s, hs, hs'⟩ := positive_interval hd hb hne
  have ht := (hs' s hs).2 le_rfl
  rw [sub_sub, ← add_smul] at ht
  exact (not_le_of_gt (lt_add_of_pos_right r hs)) ((h _ (add_pos hr hs)).mp ht)

variable {t h : ℕ}

/-- A completely positive map of full rectangular Choi rank loses at
least one direction at the largest admissible subtraction of a nonzero
completely positive operation. -/
theorem exists_sub_choiRank_lt {A B : Matrix (Fin t) (Fin t) ℂ →ₗ[ℂ] Matrix (Fin h) (Fin h) ℂ}
    (ha : IsCPMap A) (hb : IsCPMap B) (hne : B ≠ 0)
    (hr : Channel.choiRank A = t * h) :
    ∃ r : ℝ, 0 < r ∧ IsCPMap (A - (r : ℂ) • B) ∧
      Channel.choiRank (A - (r : ℂ) • B) < t * h := by
  have hp := (isCPMap_iff_choiMatrix_posSemidef A).mp ha
  have hcard : Fintype.card (Fin h × Fin t) = t * h := by simp [mul_comm]
  have he : (choiMatrix A).rank = Fintype.card (Fin h × Fin t) := hr.trans hcard.symm
  have hd := hp.posDef_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr he))
  have hz : choiMatrix B ≠ 0 := fun h ↦ hne <|
    choiMatrix_injective (h.trans (map_zero choiMatrixLinearMap).symm)
  obtain ⟨r, hr, hrp, hlt⟩ :=
    exists_pos_rank_drop hd ((isCPMap_iff_choiMatrix_posSemidef B).mp hb) hz
  have heq : choiMatrix (A - (r : ℂ) • B) = choiMatrix A - r • choiMatrix B := by
    rw [sub_eq_add_neg, choiMatrix_add, choiMatrix_neg, choiMatrix_smul, ← sub_eq_add_neg]
    ext i j
    simp [Complex.real_smul]
  refine ⟨r, hr, (isCPMap_iff_choiMatrix_posSemidef _).mpr (by rwa [heq]), ?_⟩
  rw [Channel.choiRank, heq, ← hcard]
  exact hlt

/-- A rectangular channel \(B\) admits a direct part \(C\) of Choi rank
less than \(th\) and a square-zero jump. At full Choi rank a nonzero jump
compensates the subtraction from \(B\) at the second step. -/
theorem exists_jump (ht : 2 ≤ t)
    {B : Matrix (Fin t) (Fin t) ℂ →ₗ[ℂ] Matrix (Fin h) (Fin h) ℂ} (hB : IsChannel B)
    {V : Matrix (Fin h) (Fin h) ℂ} (hv : V * Vᴴ = 1) :
    ∃ (Z : Matrix (Fin t) (Fin t) ℂ)
      (C : Matrix (Fin t) (Fin t) ℂ →ₗ[ℂ] Matrix (Fin h) (Fin h) ℂ),
      Z * Z = 0 ∧ IsCPMap C ∧ Channel.choiRank C < t * h ∧
      ∀ Y, V * C Y * Vᴴ + C (Z * Y * Zᴴ) = V * B Y * Vᴴ := by
  rcases (choiRank_le_mul B).eq_or_lt with hr | hr
  swap
  · exact ⟨0, B, by simp, hB.cp, hr, fun Y ↦ by simp⟩
  let a : Fin t := ⟨0, by omega⟩
  let b : Fin t := ⟨1, by omega⟩
  let W := Matrix.single a b (1 : ℂ)
  have hw : W * W = 0 := single_mul_single_of_ne (1 : ℂ) a b a (by simp [a, b]) 1
  let L := (singleKrausMap Vᴴ).comp (B.comp (singleKrausMap W))
  have hp : IsCPMap L := (singleKrausMap_isCPMap _).comp (hB.cp.comp (singleKrausMap_isCPMap _))
  have hne : L ≠ 0 := by
    have hz : (L 1).trace = 1 := by
      simp only [L, LinearMap.comp_apply, singleKrausMap_apply, conjTranspose_conjTranspose,
        Matrix.mul_one]
      rw [Matrix.trace_mul_cycle, hv, Matrix.one_mul, hB.tp]
      simp [W, single_mul_single_same]
    intro he
    simp [he] at hz
  obtain ⟨r, hr₀, hC, hlt⟩ := exists_sub_choiRank_lt hB.cp hp hne hr
  let Z := (Real.sqrt r : ℂ) • W
  let C := B - (r : ℂ) • L
  have hzz : Z * Z = 0 := by simp only [Z, Matrix.mul_smul, Matrix.smul_mul, hw, smul_zero]
  have he (Y) : C Y = B Y - Vᴴ * B (Z * Y * Zᴴ) * V := by
    simp only [Z, C, L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      singleKrausMap_apply, conjTranspose_conjTranspose, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hr₀.le, map_smul]
  refine ⟨Z, C, hzz, hC, hlt, fun Y ↦ ?_⟩
  have he' : C (Z * Y * Zᴴ) = B (Z * Y * Zᴴ) := by
    rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hzz, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.zero_mul, map_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
  rw [he', he, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc V _ V,
    ← Matrix.mul_assoc V Vᴴ, hv,
    Matrix.one_mul, Matrix.mul_assoc _ V Vᴴ, hv, Matrix.mul_one, sub_add_cancel]

end MPSTensor.Transient

/-!
## A jump sharing the coherent Kraus operator
-/

noncomputable section

open Matrix

namespace MPSTensor.Transient

variable {D h t : ℕ}
  {U : Matrix (Fin D) (Fin h) ℂ} {J : Matrix (Fin D) (Fin t) ℂ}
  {V : Matrix (Fin h) (Fin h) ℂ} {Z : Matrix (Fin t) (Fin t) ℂ}
  {B C : Matrix (Fin t) (Fin t) ℂ →ₗ[ℂ] Matrix (Fin h) (Fin h) ℂ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

private def step (U : Matrix (Fin D) (Fin h) ℂ) (J : Matrix (Fin D) (Fin t) ℂ)
    (V : Matrix (Fin h) (Fin h) ℂ) (Z : Matrix (Fin t) (Fin t) ℂ)
    (C : Matrix (Fin t) (Fin t) ℂ →ₗ[ℂ] Matrix (Fin h) (Fin h) ℂ) :
    Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) :=
  singleKrausMap (U * V * Uᴴ + J * Z * Jᴴ) +
    (singleKrausMap U).comp (C.comp (singleKrausMap Jᴴ))

private theorem step_apply (Y : Mat) :
    step U J V Z C Y =
      (U * V * Uᴴ + J * Z * Jᴴ) * Y * (U * V * Uᴴ + J * Z * Jᴴ)ᴴ +
        U * C (Jᴴ * Y * J) * Uᴴ := by
  simp only [step, LinearMap.add_apply, LinearMap.comp_apply, singleKrausMap_apply,
    conjTranspose_conjTranspose]

private theorem push {M : Mat} (he : M * U = U * V) (Y : Matrix (Fin h) (Fin h) ℂ) :
    M * (U * Y * Uᴴ) * Mᴴ = U * (V * Y * Vᴴ) * Uᴴ := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ, ← conjTranspose_mul,
    he, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem step_on_corner (hu : Uᴴ * U = 1) (ho : Jᴴ * U = 0)
    (V : Matrix (Fin h) (Fin h) ℂ) (Z : Matrix (Fin t) (Fin t) ℂ)
    (C : Matrix (Fin t) (Fin t) ℂ →ₗ[ℂ] Matrix (Fin h) (Fin h) ℂ)
    (Y : Matrix (Fin h) (Fin h) ℂ) :
    step U J V Z C (U * Y * Uᴴ) = U * (V * Y * Vᴴ) * Uᴴ := by
  have hm : (U * V * Uᴴ + J * Z * Jᴴ) * U = U * V := by
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc (J * Z), hu, ho,
      Matrix.mul_zero, Matrix.mul_one, add_zero]
  rw [step_apply, push hm, ← Matrix.mul_assoc Jᴴ, ← Matrix.mul_assoc Jᴴ, ho]
  simp

private theorem step_square (hu : Uᴴ * U = 1) (hj : Jᴴ * J = 1) (ho : Jᴴ * U = 0)
    (V : Matrix (Fin h) (Fin h) ℂ) (hz : Z * Z = 0)
    (C : Matrix (Fin t) (Fin t) ℂ →ₗ[ℂ] Matrix (Fin h) (Fin h) ℂ) (Y : Mat) :
    (step U J V Z C ^ 2) Y =
      (U * V * V * Uᴴ) * Y * (U * V * V * Uᴴ)ᴴ +
        U * (V * C (Jᴴ * Y * J) * Vᴴ + C (Z * (Jᴴ * Y * J) * Zᴴ)) * Uᴴ := by
  let M := U * V * Uᴴ + J * Z * Jᴴ
  have ho' : Uᴴ * J = 0 := by simpa using congrArg conjTranspose ho
  have hm : M * U = U * V := by
    unfold M
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc (J * Z), hu, ho,
      Matrix.mul_zero, Matrix.mul_one, add_zero]
  have hmj : M * J = J * Z := by
    unfold M
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc (J * Z), ho', hj,
      Matrix.mul_zero, Matrix.mul_one, zero_add]
  have hjm : Jᴴ * M = Z * Jᴴ := by
    unfold M
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, ho, hj, Matrix.zero_mul, Matrix.one_mul,
      zero_add]
  have hmm : M * M = U * V * V * Uᴴ := by
    conv_lhs => rhs; unfold M
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hm,
      ← Matrix.mul_assoc M, ← Matrix.mul_assoc M, hmj, Matrix.mul_assoc J Z Z,
      hz, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have ht : Jᴴ * step U J V Z C Y * J = Z * (Jᴴ * Y * J) * Zᴴ := by
    rw [step_apply]
    change Jᴴ * (M * Y * Mᴴ + _) * J = _
    rw [Matrix.mul_add, ← Matrix.mul_assoc Jᴴ (U * _), ← Matrix.mul_assoc Jᴴ U, ho,
      Matrix.zero_mul, Matrix.zero_mul,
      add_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hjm, Matrix.mul_assoc _ Mᴴ,
      ← conjTranspose_conjTranspose J, ← conjTranspose_mul Jᴴ M, hjm]
    simp only [Matrix.mul_assoc, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [pow_two, mul_apply_eq_comp, step_apply, ht, step_apply]
  change M * (M * Y * Mᴴ + U * _ * Uᴴ) * Mᴴ + _ = _
  rw [Matrix.mul_add M, Matrix.add_mul, push hm, ← Matrix.mul_assoc M, ← Matrix.mul_assoc M M,
    Matrix.mul_assoc _ Mᴴ, ← conjTranspose_mul, hmm, add_assoc,
    ← Matrix.add_mul, ← Matrix.mul_add]

/-- If a channel is already unitary on its output and discards coherences
between input corners, the square admits a root costing at most the
product of the two corner dimensions. It agrees on the output corner. -/
theorem exists_step_replacement (ht : 2 ≤ t)
    (hu : Uᴴ * U = 1) (hj : Jᴴ * J = 1) (ho : Jᴴ * U = 0)
    (hv : V * Vᴴ = 1) (hb : IsChannel B)
    {G : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hg : IsChannel G)
    (he : ∀ Y, G Y = U * (V * (Uᴴ * Y * U) * Vᴴ + B (Jᴴ * Y * J)) * Uᴴ) :
    ∃ H : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ), IsChannel H ∧
      H ^ 2 = G ^ 2 ∧ Channel.choiRank H ≤ t * h ∧
      ∀ X, H (U * X * Uᴴ) = G (U * X * Uᴴ) := by
  obtain ⟨Z, C, hz, hc, hr, heq⟩ := exists_jump ht hb hv
  let H := step U J V Z C
  have hg' : G = step U J V 0 B := by
    apply LinearMap.ext
    intro Y
    rw [he, step_apply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_add, Matrix.add_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hp : H ^ 2 = G ^ 2 := by
    apply LinearMap.ext
    intro Y
    unfold H
    rw [hg', step_square hu hj ho V hz, step_square hu hj ho V (Matrix.zero_mul _),
      heq, Matrix.zero_mul, Matrix.zero_mul, map_zero, add_zero]
  have ha X : H (U * X * Uᴴ) = G (U * X * Uᴴ) := by
    unfold H
    rw [hg', step_on_corner hu ho, step_on_corner hu ho]
  have ht' (Y) : (H Y).trace = Y.trace := by
    have htp (X) : ((H ^ 2) X).trace = X.trace := by
      rw [hp, pow_two, mul_apply_eq_comp, hg.tp, hg.tp]
    have ham : H (G (G Y)) = G (G (G Y)) := by
      conv_lhs => rw [he (G Y)]
      rw [ha, ← he]
    rw [← htp (H Y), ← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hp,
      pow_two, mul_apply_eq_comp, ham, hg.tp, hg.tp, hg.tp]
  let A := U * V * Uᴴ + J * Z * Jᴴ
  have hh := (singleKrausMap_isCPMap U).comp (hc.comp (singleKrausMap_isCPMap Jᴴ))
  have h1 : Channel.choiRank (singleKrausMap A) ≤ 1 := by
    refine Channel.choiRank_le_of_hasKrausCard ⟨fun _ ↦ A, fun Y ↦ ?_⟩
    simp
  refine ⟨H, ⟨(singleKrausMap_isCPMap A).add hh, ht'⟩, hp, ?_, ha⟩
  exact (choiRank_add_le (singleKrausMap_isCPMap A) hh).trans
    ((Nat.add_le_add h1 (choiRank_sandwich_le hc U Jᴴ)).trans (by omega))

end MPSTensor.Transient
