/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TNLean.MPS.FundamentalTheorem.Refinement.NondecreasingExpansion
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import QICLean.Algebra.Matrix.MatrixTracePairing

/-!
# Word expansion from a matrix whose rank is stable under squaring

For a matrix \(X\) of the same rank as its square, multiplication on the
right by a positive power of \(X\) sees all columns on its image. On the
kernel of this operation, multiplication on the left sees the remaining
rows. These two images are disjoint. If no nonzero element is killed from
both sides, this proves word expansion at every length.

The same argument works for a projection onto a corner even when the
projection lies outside the original span. The operations on the corner
must shrink no subspace. Multiplying the two images by their words
preserves the lower bound on dimension and keeps the images disjoint.

This provides a Kraus rank comparison for the converse of arXiv:1708.00029,
Theorem 4.1, lines 812--818, even for some singular transfer maps whose
ranges contain decaying modes.
-/

@[expose] public section

open Module Submodule
open LinearMap (ker range mem_ker)

namespace Matrix

variable {D p : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

private theorem range_mul_eq {A B : Mat} (hr : A.rank ≤ (A * B).rank) :
    range (A * B).mulVecLin = range A.mulVecLin := by
  refine Submodule.eq_of_le_of_finrank_le ?_ (by simpa only [finrank_range_mulVecLin] using hr)
  rw [mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

private theorem mul_zero_of_mul_sq {X Y : Mat} (hr : (X ^ 2).rank = X.rank)
    (he : Y * (X ^ 2) = 0) : Y * X = 0 := by
  rw [pow_two] at hr he
  apply mulVecLin_injective
  rw [mulVecLin_mul, mulVecLin_zero]
  apply LinearMap.ext
  intro v
  have hv : X.mulVecLin v ∈ range (X * X).mulVecLin :=
    (range_mul_eq hr.ge).symm ▸ (LinearMap.mem_range_self X.mulVecLin v)
  obtain ⟨w, hw⟩ := hv
  rw [LinearMap.comp_apply, ← hw, ← LinearMap.comp_apply, ← mulVecLin_mul, he, mulVecLin_zero]
  rfl

private theorem mul_zero_of_mul_pow {X Y : Mat} (hr : (X ^ 2).rank = X.rank) (hp : 0 < p)
    (he : Y * X ^ p = 0) : Y * X = 0 := by
  induction p, hp using Nat.le_induction with
  | base => simpa using he
  | succ n hn ih =>
    have hz : Y * X ^ (n - 1) * X ^ 2 = 0 := by
      rw [Matrix.mul_assoc, ← pow_add, show n - 1 + 2 = n + 1 by omega, he]
    have h := mul_zero_of_mul_sq hr hz
    rw [Matrix.mul_assoc, ← pow_succ, Nat.sub_add_cancel hn] at h
    exact ih h

private theorem zero_mul_of_pow_mul {X Y : Mat} (hr : (X ^ 2).rank = X.rank) (hp : 0 < p)
    (he : X ^ p * Y = 0) : X * Y = 0 := by
  have hr' : (Xᵀ ^ 2).rank = (Xᵀ).rank := by
    rw [← transpose_pow, rank_transpose, hr, rank_transpose]
  have he' : Yᵀ * Xᵀ ^ p = 0 := by rw [← transpose_pow, ← transpose_mul, he, transpose_zero]
  apply transpose_injective
  rw [transpose_mul, transpose_zero]
  exact mul_zero_of_mul_pow hr' hp he'

private theorem finrank_le_pow_mul {T : Submodule ℂ Mat}
    (hT : ∀ U : Submodule ℂ Mat, finrank ℂ U ≤ finrank ℂ ↥(T * U))
    (K : Submodule ℂ Mat) (n : ℕ) : finrank ℂ K ≤ finrank ℂ ↥(T ^ n * K) := by
  induction n with
  | zero => rw [pow_zero, one_mul]
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact ih.trans (hT _)

private theorem finrank_le_mul_right {T : Submodule ℂ Mat}
    (hT : ∀ U : Submodule ℂ Mat, finrank ℂ U ≤ finrank ℂ ↥(T * U))
    (K : Submodule ℂ Mat) : finrank ℂ K ≤ finrank ℂ ↥(K * T) := by
  let B := traceBilinForm (Fin D)
  have he : T * B.orthogonal (K * T) ≤ B.orthogonal K := by
    refine Submodule.mul_le.mpr fun A ha Z hz Y hy ↦ ?_
    change (Y * (A * Z)).trace = 0
    rw [← Matrix.mul_assoc]
    exact hz _ (mul_mem_mul hy ha)
  have hle := (hT _).trans (finrank_mono he)
  simp only [B, LinearMap.BilinForm.finrank_orthogonal traceBilinForm_nondegenerate] at hle
  have := K.finrank_le
  omega

private theorem pow_mul_mem {X : Mat} {S T : Submodule ℂ Mat}
    (hc : ∀ Z ∈ T, Commute X Z) (hs : ∀ Z ∈ T, X * Z ∈ S)
    (n : ℕ) (Y : Mat) (hy : Y ∈ T ^ n) : Commute X Y ∧ X ^ n * Y ∈ S ^ n := by
  induction n generalizing Y with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span, mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    exact ⟨(Commute.one_right X).smul_right c, by
      rw [pow_zero X, Matrix.one_mul, pow_zero, Submodule.one_eq_span, mem_span_singleton]
      exact ⟨c, rfl⟩⟩
  | succ n ih =>
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on hy (fun A ha Z hz ↦ ?_) (fun A Z ha hz ↦ ?_)
    · obtain ⟨hcA, hmA⟩ := ih _ ha
      refine ⟨hcA.mul_right (hc _ hz), ?_⟩
      rw [pow_succ, pow_succ, Matrix.mul_assoc, ← Matrix.mul_assoc X, hcA.eq,
        Matrix.mul_assoc A, ← Matrix.mul_assoc]
      exact mul_mem_mul hmA (hs _ hz)
    · rw [Matrix.mul_add]
      exact ⟨ha.1.add_right hz.1, Submodule.add_mem _ ha.2 hz.2⟩

/-- A matrix whose rank survives squaring detects independent directions
at both ends of words. Its products with a commuting space that does
not decrease dimensions suffice, even if the matrix itself is absent. -/
theorem finrank_le_wordExpand_of_commute_rank_sq {S K T : Submodule ℂ Mat} {X : Mat}
    (hT : ∀ U : Submodule ℂ Mat, finrank ℂ U ≤ finrank ℂ ↥(T * U))
    (hc : ∀ Z ∈ T, Commute X Z) (hs : ∀ Z ∈ T, X * Z ∈ S)
    (hr : (X ^ 2).rank = X.rank)
    (hK : ∀ Y ∈ K, Y * X = 0 → X * Y = 0 → Y = 0) (hp : 0 < p) :
    finrank ℂ K ≤ finrank ℂ (wordExpand S K p) := by
  obtain _ | n := p
  · omega
  by_cases hn : n = 0
  · rw [hn, zero_add, wordExpand_one]
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  let f := (LinearMap.mulRight ℂ (X ^ n)).comp K.subtype
  let g := ((LinearMap.mulLeft ℂ (X ^ n)).comp K.subtype).comp (ker f).subtype
  have hf (A : K) : f A = A.val * X ^ n := rfl
  have hg (A : ker f) : g A = X ^ n * A.val.val := rfl
  have hk (A : ker f) : A.val.val * X = 0 :=
    mul_zero_of_mul_pow hr hn' (mem_ker.mp A.property)
  have hinj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).2
    intro A hA
    exact Subtype.ext (Subtype.ext (hK _ A.val.property (hk A) (zero_mul_of_pow_mul hr hn' hA)))
  let U := range f * T ^ n
  let V := T ^ n * range g
  have hd : Disjoint U V := by
    have hU : U ≤ range (LinearMap.mulRight ℂ (X ^ n)) := by
      refine Submodule.mul_le.mpr ?_
      rintro _ ⟨A, rfl⟩ Z hz
      exact ⟨A.val * Z, by
        change A.val * Z * X ^ n = f A * Z
        rw [hf, Matrix.mul_assoc, Matrix.mul_assoc, ((pow_mul_mem hc hs n Z hz).1.pow_left n).eq]⟩
    have hV : V ≤ ker (LinearMap.mulRight ℂ X) := by
      refine Submodule.mul_le.mpr ?_
      rintro Z _ _ ⟨A, rfl⟩
      change Z * g A * X = 0
      rw [hg, Matrix.mul_assoc, Matrix.mul_assoc, hk, Matrix.mul_zero, Matrix.mul_zero]
    refine Disjoint.mono hU hV (Submodule.disjoint_def.mpr ?_)
    rintro _ ⟨A, rfl⟩ h
    change A * X ^ n * X = 0 at h
    rw [Matrix.mul_assoc, ← pow_succ] at h
    change A * X ^ n = 0
    rw [← Nat.sub_add_cancel hn', pow_succ', ← Matrix.mul_assoc,
      mul_zero_of_mul_pow hr (by omega) h, Matrix.zero_mul]
  have hle : U ⊔ V ≤ wordExpand S K (n + 1) := by
    apply sup_le
    · refine le_iSup_of_le (⟨0, by omega⟩ : Fin (n + 1)) ?_
      simp only [pow_zero, Submodule.one_mul, Nat.add_sub_cancel, tsub_zero]
      refine Submodule.mul_le.mpr ?_
      rintro _ ⟨A, rfl⟩ Z hz
      rw [hf, Matrix.mul_assoc]
      exact mul_mem_mul A.property (pow_mul_mem hc hs n Z hz).2
    · refine le_iSup_of_le (⟨n, by omega⟩ : Fin (n + 1)) ?_
      simp only [Nat.add_sub_cancel, tsub_self, pow_zero, Submodule.mul_one]
      refine Submodule.mul_le.mpr ?_
      rintro Z hz _ ⟨A, rfl⟩
      obtain ⟨hZ, hm⟩ := pow_mul_mem hc hs n Z hz
      rw [hg, ← Matrix.mul_assoc, ← (hZ.pow_left n).eq]
      exact mul_mem_mul hm A.val.property
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [hd.eq_bot, finrank_bot, add_zero] at hdim
  have hpow := fun K ↦ finrank_le_pow_mul hT K n
  have hbound := Nat.add_le_add (finrank_le_mul_right hpow (range f)) (hpow (range g))
  rw [LinearMap.finrank_range_of_inj hinj, LinearMap.finrank_range_add_finrank_ker] at hbound
  exact hbound.trans (hdim.symm.trans_le (finrank_mono hle))

/-- If the two-sided annihilator of a matrix whose rank survives squaring
misses a subspace, its dimensions persist in every word expansion. -/
theorem finrank_le_wordExpand_of_rank_sq {S K : Submodule ℂ Mat} {X : Mat}
    (hx : X ∈ S) (hr : (X ^ 2).rank = X.rank)
    (hK : ∀ Y ∈ K, Y * X = 0 → X * Y = 0 → Y = 0) (hp : 0 < p) :
    finrank ℂ K ≤ finrank ℂ (wordExpand S K p) := by
  refine finrank_le_wordExpand_of_commute_rank_sq (T := 1) (fun U ↦ ?_) ?_ ?_ hr hK hp
  · rw [Submodule.one_mul]
  · intro Z hz
    rw [Submodule.one_eq_span, mem_span_singleton] at hz
    obtain ⟨c, rfl⟩ := hz
    exact (Commute.one_right X).smul_right c
  · intro Z hz
    rw [Submodule.one_eq_span, mem_span_singleton] at hz
    obtain ⟨c, rfl⟩ := hz
    rw [Matrix.mul_smul, Matrix.mul_one]
    exact S.smul_mem _ hx

/-- A stable element of maximal matrix rank gives word expansion,
including when every element is singular. -/
theorem hasWordExpansion_of_maximal_rank_sq {S : Submodule ℂ Mat} {X : Mat}
    (hx : X ∈ S) (hr : (X ^ 2).rank = X.rank) (hm : ∀ A ∈ S, A.rank ≤ X.rank) :
    HasWordExpansion S := by
  intro p hp K hK
  refine finrank_le_wordExpand_of_rank_sq hx hr (fun Y hY hy hy' ↦ ?_) hp
  rw [pow_two] at hr
  have hxy : (X + Y) * X = X * X := by rw [Matrix.add_mul, hy, add_zero]
  have hle : (X + Y).rank ≤ ((X + Y) * X).rank := by
    rw [hxy, hr]
    exact hm _ (S.add_mem hx (hK hY))
  have he := range_mul_eq hle
  rw [hxy, range_mul_eq hr.ge] at he
  have hk : ker (X * X).mulVecLin = ker X.mulVecLin := by
    symm
    refine Submodule.eq_of_le_of_finrank_le (by rw [mulVecLin_mul]; apply LinearMap.ker_le_ker_comp)
      ?_
    have h₁ := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
    have h₂ := LinearMap.finrank_range_add_finrank_ker (X * X).mulVecLin
    rw [finrank_range_mulVecLin] at h₁ h₂
    omega
  apply mulVecLin_injective
  rw [mulVecLin_zero]
  apply LinearMap.ext
  intro v
  have hv : Y.mulVecLin v ∈ range X.mulVecLin := by
    have h₁ : (X + Y).mulVecLin v ∈ range X.mulVecLin := he.symm ▸ LinearMap.mem_range_self _ _
    rw [mulVecLin_add, LinearMap.add_apply] at h₁
    exact (Submodule.add_mem_iff_right _ (LinearMap.mem_range_self _ _)).mp h₁
  obtain ⟨w, hw⟩ := hv
  rw [← hw]
  change w ∈ ker X.mulVecLin
  rw [← hk, mem_ker, mulVecLin_mul, LinearMap.comp_apply, hw, ← LinearMap.comp_apply,
    ← mulVecLin_mul, hy', mulVecLin_zero]
  rfl

/-- All extensions of elements on the chosen corner by arbitrary
operators on the complementary corner. -/
def cornerExtension (S : Submodule ℂ Mat) (P : Mat) : Submodule ℂ Mat where
  carrier := {Z | Commute P Z ∧ P * Z ∈ S}
  zero_mem' := ⟨Commute.zero_right _, by rw [Matrix.mul_zero]; exact S.zero_mem⟩
  add_mem' := fun h h' ↦ ⟨h.1.add_right h'.1, by rw [Matrix.mul_add]; exact S.add_mem h.2 h'.2⟩
  smul_mem' := fun c _ h ↦ ⟨h.1.smul_right c, by rw [Matrix.mul_smul]; exact S.smul_mem _ h.2⟩

/-- An invertible element certifies that a matrix space shrinks no subspace. -/
theorem finrank_le_map₂_of_isUnit_mem {S : Submodule ℂ Mat} {X : Mat}
    (hx : X ∈ S) (hu : IsUnit X) (U : Submodule ℂ (Fin D → ℂ)) :
    finrank ℂ U ≤ finrank ℂ (Submodule.map₂ (mulVecBilin ℂ ℂ) S U) := by
  have hi : Function.Injective X.mulVecLin := Matrix.mulVec_injective_of_isUnit hu
  rw [(Submodule.equivMapOfInjective X.mulVecLin hi U).finrank_eq]
  refine finrank_mono ?_
  rintro _ ⟨x, h, rfl⟩
  exact Submodule.apply_mem_map₂ (mulVecBilin ℂ ℂ) hx h

/-- If a corner shrinks no subspace, every independent direction detected
on either side of that corner contributes to the dimension of every power. -/
theorem finrank_le_pow_of_corner {S K : Submodule ℂ Mat} {P : Mat}
    (hP : P * P = P)
    (hn : ∀ U : Submodule ℂ (Fin D → ℂ),
      finrank ℂ U ≤ finrank ℂ (Submodule.map₂ (mulVecBilin ℂ ℂ) (cornerExtension S P) U))
    (hKS : K ≤ S) (hK : ∀ Y ∈ K, Y * P = 0 → P * Y = 0 → Y = 0) (hp : 0 < p) :
    finrank ℂ K ≤ finrank ℂ (S ^ p : Submodule ℂ Mat) := by
  have hle : wordExpand S K p ≤ wordExpand S S p := by
    refine iSup_le fun a ↦ le_iSup_of_le a ?_
    gcongr
  rw [wordExpand_self_eq_pow S hp] at hle
  refine le_trans (finrank_le_wordExpand_of_commute_rank_sq
    (finrank_le_mul_of_nondecreasing _ hn) (fun _ h ↦ h.1) (fun _ h ↦ h.2)
    ?_ hK hp) (finrank_mono hle)
  rw [pow_two, hP]

/-- Count independent directions by retaining a family whose elements
start or end at the given corner. -/
theorem card_le_finrank_pow_of_corner {ι : Type*} [Fintype ι]
    {S : Submodule ℂ Mat} {P : Mat} {B : ι → Mat}
    (hPP : P * P = P)
    (hn : ∀ U : Submodule ℂ (Fin D → ℂ),
      finrank ℂ U ≤ finrank ℂ (Submodule.map₂ (mulVecBilin ℂ ℂ) (cornerExtension S P) U))
    (hb : LinearIndependent ℂ B) (hs : ∀ i, B i ∈ S)
    (hP : ∀ i, P * B i = B i ∨ B i * P = B i) (hp : 0 < p) :
    Fintype.card ι ≤ finrank ℂ (S ^ p : Submodule ℂ Mat) := by
  rw [← finrank_span_eq_card hb]
  refine finrank_le_pow_of_corner hPP hn (span_le.mpr (Set.range_subset_iff.mpr hs))
    (fun Y hY hy hy' ↦ ?_) hp
  have he : (1 - P) * Y * (1 - P) = 0 := by
    clear hy hy'
    induction hY using Submodule.span_induction with
    | mem Y h =>
      obtain ⟨i, rfl⟩ := h
      rcases hP i with h | h
      · rw [Matrix.sub_mul, Matrix.one_mul, h, sub_self, Matrix.zero_mul]
      · rw [Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, h, sub_self, Matrix.mul_zero]
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [Matrix.mul_add, Matrix.add_mul, h₁, h₂, add_zero]
    | smul _ _ _ h => rw [Matrix.mul_smul, Matrix.smul_mul, h, smul_zero]
  simpa only [Matrix.sub_mul, Matrix.one_mul, hy', sub_zero, Matrix.mul_sub, Matrix.mul_one,
    hy] using he

end Matrix
