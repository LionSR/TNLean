/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.TwoSidedZipper
import QICLean.Kraus.NormalCommutant
import TNLean.MPS.Operator.Fusion.ZipperUniqueness

/-!
# Comparing two broken zippers

For each pair of choices, there is one comparison matrix `H` with
`L A(w) R' = C(w) H = H C'(w)` as soon as the physical word has length at least
the zipper range. It intertwines even the individual letters. No normality or
common choice of gauge on the target bonds is required.

## References

Inamura, arXiv:2602.12053v3, Definitions V.1–V.3.
Bultinck et al., arXiv:1511.08090v2, §3.2, for the strict zipper setting.
-/

@[expose] public section

noncomputable section

open MPTensor MPSTensor Matrix
open scoped Matrix ComplexOrder

namespace MPOTensor

variable {d D r s k : ℕ} {A : MPOTensor d D} {C : MPOTensor d r} {B : MPOTensor d s}
  {X Y : Matrix (Fin D) (Fin D) ℂ}

namespace ZipperPair

variable [NeZero d] (F : ZipperPair A C X Y k) (G : ZipperPair A B X Y k)

include F in
/-- The target words at *any* length admit a left and a right resolution of
the identity with matrix coefficients. Both follow from the two fixed forms. -/
private theorem resolutions (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (w : I → List (Fin d × Fin d))
      (l t : I → Matrix (Fin r) (Fin r) ℂ),
      (∀ i, (w i).length = n) ∧ (∑ i, l i * Kraus.evalWord C (w i)) = 1 ∧
        (∑ i, Kraus.evalWord C (w i) * t i) = 1 := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hY : ∑ p, (C p)ᴴ * F.leftForm * C p = (d : ℂ) • F.leftForm := by
    rw [← sum_gramEnd_daggerTensor]
    simpa only [sum_gramEnd] using F.left.fixed
  have hX := F.right.fixed
  let P := (d : ℂ) • F.leftForm
  let Q := (d : ℂ) • F.rightForm
  have hP : IsUnit P := F.left.pos.isUnit.smul (Units.mk0 (d : ℂ) hd)
  have hQ : IsUnit Q := F.right.pos.isUnit.smul (Units.mk0 (d : ℂ) hd)
  let l := fun p => (↑hP.unit⁻¹ : Matrix (Fin r) (Fin r) ℂ) * ((C p)ᴴ * F.leftForm)
  let t := fun p => (F.rightForm * (C p)ᴴ) * (↑hQ.unit⁻¹ : Matrix (Fin r) (Fin r) ℂ)
  have hl : ∑ p, l p * C p = 1 := by
    simp only [l, Matrix.mul_assoc, ← Matrix.mul_sum]
    simp only [Matrix.mul_assoc] at hY
    rw [hY]
    exact hP.unit.inv_val
  have ht : ∑ p, C p * t p = 1 := by
    simp only [t, ← Matrix.mul_assoc, ← Matrix.sum_mul, hX]
    exact hQ.unit.val_inv
  induction n with
  | zero => exact ⟨Unit, inferInstance, fun _ => [], fun _ => 1, fun _ => 1,
      fun _ => rfl, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨I, iI, w, a, b, hw, ha, hb⟩ := ih
    refine ⟨(Fin d × Fin d) × I, inferInstance, fun i => i.1 :: w i.2,
      fun i => a i.2 * l i.1, fun i => b i.2 * t i.1, fun i => by simp [hw], ?_, ?_⟩
    · rw [Fintype.sum_prod_type_right]
      conv_rhs => rw [← ha]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc, Kraus.evalWord_cons,
        Matrix.mul_one] using congrArg (fun M => a i * M * Kraus.evalWord C (w i)) hl
    · rw [Fintype.sum_prod_type]
      conv_rhs => rw [← ht]
      refine Finset.sum_congr rfl fun p _ => ?_
      simpa only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc, Kraus.evalWord_cons,
        Matrix.one_mul] using congrArg (fun M => C p * M * t p) hb

/-- Representatives of the two maps on the part of the bond reached
from both sides. The annihilator clauses say that the left map kills
the common kernel and the right map lands in the span of the images. -/
structure Restriction (F : ZipperPair A C X Y k) where
  L : Matrix (Fin r) (Fin D) ℂ
  R : Matrix (Fin D) (Fin r) ℂ
  left : ∀ w : List (Fin d × Fin d),
    k ≤ w.length → L * Kraus.evalWord A w = F.L * Kraus.evalWord A w
  right : ∀ w : List (Fin d × Fin d),
    k ≤ w.length → Kraus.evalWord A w * R = Kraus.evalWord A w * F.R
  killLeft : ∀ {n : ℕ} (M : Matrix (Fin D) (Fin n) ℂ),
    (∀ w : List (Fin d × Fin d), k ≤ w.length → Kraus.evalWord A w * M = 0) → L * M = 0
  killRight : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin D) ℂ),
    (∀ w : List (Fin d × Fin d), k ≤ w.length → M * Kraus.evalWord A w = 0) → M * R = 0
  retract : L * F.R = 1

theorem nonempty_restriction : Nonempty F.Restriction := by
  obtain ⟨I, iI, w, l, t, hw, hl, ht⟩ := F.resolutions k
  refine ⟨⟨∑ i, l i * (F.L * Kraus.evalWord A (w i)),
    ∑ i, Kraus.evalWord A (w i) * F.R * t i, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro v hv
    simpa only [Matrix.sum_mul, Matrix.mul_assoc, ← Matrix.mul_assoc F.L, F.pull _ _ hv,
      Matrix.one_mul] using congrArg (· * (F.L * Kraus.evalWord A v)) hl
  · intro v hv
    simpa only [Matrix.mul_sum, ← Matrix.mul_assoc, F.push v _ hv, Matrix.mul_one] using
      congrArg (Kraus.evalWord A v * F.R * ·) ht
  · intro n M hM
    simp only [Matrix.sum_mul, Matrix.mul_assoc, hM _ (hw _).ge, Matrix.mul_zero,
      Finset.sum_const_zero]
  · intro n M hM
    simp only [Matrix.mul_sum, ← Matrix.mul_assoc, hM _ (hw _).ge, Matrix.zero_mul,
      Finset.sum_const_zero]
  · simpa only [Matrix.sum_mul, Matrix.mul_assoc, ← Matrix.mul_assoc F.L, F.reduction.2] using hl

/-- Fix representatives for the comparison. Its value below is characterized
by the mixed contractions alone. -/
def restriction : F.Restriction := Classical.choice F.nonempty_restriction

/-- The overlap seen across a word, a map from the target of `G` to that of `F`. -/
def overlap : Matrix (Fin r) (Fin s) ℂ := F.restriction.L * G.R

theorem overlap_eq_left_mul_right :
    F.overlap G = F.L * G.restriction.R := by
  have h₁ : F.restriction.L * (G.R - G.restriction.R) = 0 := by
    apply F.restriction.killLeft
    intro w hw
    rw [Matrix.mul_sub, G.restriction.right w hw, sub_self]
  have h₂ : (F.restriction.L - F.L) * G.restriction.R = 0 := by
    apply G.restriction.killRight
    intro w hw
    rw [Matrix.sub_mul, F.restriction.left w hw, sub_self]
  rw [Matrix.mul_sub, sub_eq_zero] at h₁
  rw [Matrix.sub_mul, sub_eq_zero] at h₂
  exact h₁.trans h₂

theorem overlap_self : F.overlap F = 1 := F.restriction.retract

/-- The mixed product with both representatives has the same comparison. -/
theorem overlap_eq_restricted : F.overlap G = F.restriction.L * G.restriction.R := by
  rw [overlap]
  apply sub_eq_zero.mp
  rw [← Matrix.mul_sub]
  apply F.restriction.killLeft
  intro w hw
  rw [Matrix.mul_sub, G.restriction.right w hw, sub_self]

theorem word_mul_restricted (w : List (Fin d × Fin d)) :
    F.L * Kraus.evalWord A w * G.restriction.R =
      Kraus.evalWord C w * F.overlap G := by
  rw [overlap_eq_left_mul_right, ← Matrix.mul_assoc]
  apply sub_eq_zero.mp
  rw [← Matrix.sub_mul]
  apply G.restriction.killRight
  intro v hv
  rw [Matrix.sub_mul, F.pull w v hv, sub_self]

theorem restricted_mul_word (w : List (Fin d × Fin d)) :
    F.restriction.L * Kraus.evalWord A w * G.R =
      F.overlap G * Kraus.evalWord B w := by
  rw [overlap, Matrix.mul_assoc, Matrix.mul_assoc]
  apply sub_eq_zero.mp
  rw [← Matrix.mul_sub]
  apply F.restriction.killLeft
  intro u hu
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, G.push u w hu, Matrix.mul_assoc, sub_self]

/-- A comparison across one spectator block intertwines all words, even
those shorter than the block. -/
theorem overlap_intertwines (w : List (Fin d × Fin d)) :
    Kraus.evalWord C w * F.overlap G = F.overlap G * Kraus.evalWord B w := by
  rw [← word_mul_restricted, ← restricted_mul_word]
  trans F.restriction.L * Kraus.evalWord A w * G.restriction.R
  · apply sub_eq_zero.mp
    rw [← Matrix.sub_mul]
    apply G.restriction.killRight
    intro v hv
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Kraus.evalWord_append,
      F.restriction.left _ (by simp; lia), sub_self]
  · apply sub_eq_zero.mp
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_sub]
    apply F.restriction.killLeft
    intro u hu
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Kraus.evalWord_append,
      G.restriction.right _ (by simp; lia), sub_self]

/-- Distinct normal sectors cannot mix after a spectator. -/
theorem overlap_zero_of_separated (hC : Kraus.IsNormal C) (hB : Kraus.IsNormal B)
    (hne : ¬ IsGaugeRelated C B) : F.overlap G = 0 := by
  refine (eq_zero_or_isGaugeRelated_of_intertwines hC hB ?_).resolve_right hne
  intro p
  simpa using F.overlap_intertwines G [p]

/-- Every comparison between copies of a normal sector acts only on multiplicity. -/
theorem overlap_scalar (H : ZipperPair A C X Y k) (hC : Kraus.IsNormal C) :
    ∃ z : ℂ, F.overlap H = z • 1 := by
  apply hC.eq_smul_one_of_commute
  intro p
  simpa using (F.overlap_intertwines H [p]).symm

/-- The contribution measured with one spectator word. -/
theorem mixed_word (w : List (Fin d × Fin d)) (hw : k ≤ w.length) :
    F.L * Kraus.evalWord A w * G.R = Kraus.evalWord C w * F.overlap G := by
  rw [← F.restriction.left w hw, restricted_mul_word, overlap_intertwines]

/-- Even the words of the exact range determine the comparison uniquely. -/
theorem overlap_unique {H : Matrix (Fin r) (Fin s) ℂ}
    (h : ∀ w : List (Fin d × Fin d), w.length = k →
      F.L * Kraus.evalWord A w * G.R = Kraus.evalWord C w * H) :
    F.overlap G = H := by
  obtain ⟨I, iI, w, l, _, hw, hl, -⟩ := F.resolutions k
  have he (i) := (F.mixed_word G (w i) (hw i).ge).symm.trans (h (w i) (hw i))
  calc
    _ = (∑ i, l i * Kraus.evalWord C (w i)) * F.overlap G := by rw [hl, Matrix.one_mul]
    _ = (∑ i, l i * Kraus.evalWord C (w i)) * H := by
      simp only [Matrix.sum_mul, Matrix.mul_assoc, he]
    _ = _ := by rw [hl, Matrix.one_mul]

/-- Any complete family can be inserted between two comparisons. This
includes repeated target tensors, with one term for each occurrence. -/
theorem overlap_comp {ι : Type*} [Fintype ι] {dim : ι → ℕ}
    {Z : ∀ i, MPOTensor d (dim i)} (P : ∀ i, ZipperPair A (Z i) X Y k)
    (hc : ∀ u v : List (Fin d × Fin d), k ≤ u.length → k ≤ v.length →
      Kraus.evalWord A u * (∑ i, (P i).R * (P i).L) * Kraus.evalWord A v =
        Kraus.evalWord A u * Kraus.evalWord A v) :
    ∑ i, F.overlap (P i) * (P i).overlap G = F.overlap G := by
  have he : F.restriction.L * (∑ i, (P i).R * (P i).L) * G.restriction.R =
      F.restriction.L * G.restriction.R := by
    apply sub_eq_zero.mp
    rw [← Matrix.sub_mul]
    apply G.restriction.killRight
    intro v hv
    rw [Matrix.sub_mul, Matrix.mul_assoc, ← Matrix.mul_sub]
    apply F.restriction.killLeft
    intro u hu
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hc u v hu hv, sub_self]
  conv_rhs => rw [overlap_eq_restricted, ← he]
  simp only [overlap_eq_left_mul_right (G := G)]
  simp only [overlap, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_assoc]

section Families

variable {ι κ τ : Type*} {u : ι → ℕ} {v : κ → ℕ} {t : τ → ℕ}
  {U : ∀ i, MPOTensor d (u i)} {V : ∀ i, MPOTensor d (v i)}
  {T : ∀ i, MPOTensor d (t i)}
  (P : ∀ i, ZipperPair A (U i) X Y k) (Q : ∀ i, ZipperPair A (V i) X Y k)
  (S : ∀ i, ZipperPair A (T i) X Y k)

/-- Equation (V.3), indexed directly by the finite set of occurrences. -/
def Complete [Fintype ι] (P : ∀ i, ZipperPair A (U i) X Y k) : Prop :=
  ∀ a b : List (Fin d × Fin d), k ≤ a.length → k ≤ b.length →
    Kraus.evalWord A a * (∑ i, (P i).R * (P i).L) * Kraus.evalWord A b =
      Kraus.evalWord A a * Kraus.evalWord A b

/-- A complete family expands every other left map after one spectator block. -/
theorem left_change [Fintype ι] (hP : Complete P) (w : List (Fin d × Fin d))
    (hw : k ≤ w.length) :
    F.L * Kraus.evalWord A w = ∑ i, F.overlap (P i) * ((P i).L * Kraus.evalWord A w) := by
  have he : F.restriction.L * (∑ i, (P i).R * (P i).L) * Kraus.evalWord A w =
      F.restriction.L * Kraus.evalWord A w := by
    rw [Matrix.mul_assoc]
    apply sub_eq_zero.mp
    rw [← Matrix.mul_sub]
    apply F.restriction.killLeft
    intro u hu
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hP u w hu hw, sub_self]
  rw [← F.restriction.left w hw, ← he]
  simp only [overlap, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

/-- The corresponding expansion of the right map uses the reverse comparison. -/
theorem right_change [Fintype ι] (hP : Complete P) (w : List (Fin d × Fin d))
    (hw : k ≤ w.length) :
    Kraus.evalWord A w * F.R = ∑ i, Kraus.evalWord A w * (P i).R * (P i).overlap F := by
  have he : Kraus.evalWord A w * (∑ i, (P i).R * (P i).L) * F.restriction.R =
      Kraus.evalWord A w * F.restriction.R := by
    apply sub_eq_zero.mp
    rw [← Matrix.sub_mul]
    apply F.restriction.killRight
    intro v hv
    rw [Matrix.sub_mul, hP w v hw hv, sub_self]
  rw [← F.restriction.right w hw, ← he]
  simp only [overlap_eq_left_mul_right, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

/-- All comparisons, including every multiplicity, assembled into one block matrix. -/
def comparison : Matrix (Σ i, Fin (u i)) (Σ j, Fin (v j)) ℂ :=
  fun i j => ((P i.1).overlap (Q j.1)) i.2 j.2

/-- Inserting a complete family does not change the comparison matrix. -/
theorem comparison_mul [Fintype κ] (hQ : Complete Q) :
    comparison P Q * comparison Q S = comparison P S := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simpa only [Matrix.mul_apply, comparison, Fintype.sum_sigma, Matrix.sum_apply] using
    congrArg (fun M => M a b) ((P i).overlap_comp (S j) Q hQ)

/-- A comparison with itself is idempotent with every diagonal block the
identity. The trace of its complementary idempotent is zero. -/
theorem comparison_self [Fintype ι] [DecidableEq ι] (hP : Complete P) :
    comparison P P = 1 := by
  let M := comparison P P
  have he : M * M = M := comparison_mul P P P hP
  have h : IsIdempotentElem (1 - M) := by
    change (1 - M) * (1 - M) = 1 - M
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, he, sub_self, sub_zero]
  have ht : (1 - M).trace = 0 := by
    refine Finset.sum_eq_zero fun ⟨i, a⟩ _ => ?_
    simp [Matrix.diag_apply, M, comparison, overlap_self]
  have hl : IsIdempotentElem (1 - M).mulVecLin := by
    change (1 - M).mulVecLin ∘ₗ (1 - M).mulVecLin = _
    rw [← Matrix.mulVecLin_mul, h.eq]
  have hz := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hl (by
    rw [Matrix.trace_mulVecLin_eq, ht])
  exact (sub_eq_zero.mp (Matrix.mulVecLin_injective (hz.trans Matrix.mulVecLin_zero.symm))).symm

/-- Two complete families give mutually inverse comparison matrices. The
families may have different index sets and different target tensors. -/
theorem comparison_inverse [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hP : Complete P) (hQ : Complete Q) :
    comparison P Q * comparison Q P = 1 ∧ comparison Q P * comparison P Q = 1 :=
  ⟨(comparison_mul P Q P hQ).trans (comparison_self P hP),
    (comparison_mul Q P Q hP).trans (comparison_self Q hQ)⟩

theorem overlap_eq_zero_of_ne [Fintype ι] (hP : Complete P) {i j : ι} (hij : i ≠ j) :
    (P i).overlap (P j) = 0 := by
  classical
  ext a b
  have hn : (⟨i, a⟩ : Σ m, Fin (u m)) ≠ ⟨j, b⟩ := fun h => hij (congrArg Sigma.fst h)
  have ht := congrArg (fun M => M ⟨i, a⟩ ⟨j, b⟩) (comparison_self P hP)
  simpa only [comparison, Matrix.one_apply_ne hn, Matrix.zero_apply] using ht

end Families

end ZipperPair
end MPOTensor
