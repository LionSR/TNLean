/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.ZipperOverlap

/-!
# Lifts of a zipper at an exposed bond

When two maps agree after multiplication by any sufficiently long word, they
have the same Gram contractions. At a bare cut the ambiguity is exactly a
product of maps annihilating the long words on the two sides.

## References

Inamura, arXiv:2602.12053v3, (V.2)–(V.6).
-/

@[expose] public section

noncomputable section

open MPTensor MPSTensor Matrix
open scoped Matrix ComplexOrder

namespace MPOTensor

variable {d D r s k : ℕ} {A : MPOTensor d D} {C : MPOTensor d r} {B : MPOTensor d s}
  {X Y : Matrix (Fin D) (Fin D) ℂ}

private theorem gram_eq_of_long {L L' : Matrix (Fin r) (Fin D) ℂ}
    (h : ∀ w : List (Fin d × Fin d), k ≤ w.length →
      L * Kraus.evalWord A w = L' * Kraus.evalWord A w)
    (w : List (Fin d × Fin d)) (hw : k ≤ w.length) :
    L * wordMap (gramEnd A) w X * Lᴴ = L' * wordMap (gramEnd A) w X * L'ᴴ := by
  suffices ∀ u v : List (Fin d × Fin d), k ≤ u.length + w.length → k ≤ v.length + w.length →
      L * Kraus.evalWord A u * wordMap (gramEnd A) w X *
        (Kraus.evalWord A v)ᴴ * Lᴴ =
      L' * Kraus.evalWord A u * wordMap (gramEnd A) w X *
        (Kraus.evalWord A v)ᴴ * L'ᴴ by
    simpa using this [] [] (by simpa using hw) (by simpa using hw)
  clear hw
  induction w with
  | nil =>
    intro u v hu hv
    simp only [List.length_nil, add_zero] at hu hv
    rw [h u hu, Matrix.mul_assoc _ _ Lᴴ, ← Matrix.conjTranspose_mul, h v hv,
      Matrix.conjTranspose_mul, ← Matrix.mul_assoc _ _ L'ᴴ]
  | cons p w ih =>
    intro u v hu hv
    rw [List.length_cons] at hu hv
    rw [wordMap_cons, gramEnd_apply]
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil,
      Matrix.mul_one, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
      ih (u ++ [(p.1, i)]) (v ++ [(p.2, i)]) (by simp; lia) (by simp; lia)

theorem IsZipperEnd.congr {Z : Matrix (Fin r) (Fin r) ℂ}
    {L L' : Matrix (Fin r) (Fin D) ℂ} (e : IsZipperEnd A C X Z L k)
    (h : ∀ w : List (Fin d × Fin d), k ≤ w.length →
      L' * Kraus.evalWord A w = L * Kraus.evalWord A w) :
    IsZipperEnd A C X Z L' k := by
  refine ⟨e.pos, e.fixed, fun w hw => (gram_eq_of_long h w hw).trans (e.direct w hw), ?_⟩
  have hc : ∀ w : List (Fin d × Fin d), k ≤ w.length →
      conjMat L' * Kraus.evalWord (physicalAdjointTensor A) w =
      conjMat L * Kraus.evalWord (physicalAdjointTensor A) w := by
    intro w hw
    rw [evalWord_physicalAdjointTensor_eq_conjMat, ← conjMat_mul, ← conjMat_mul,
      h _ (by simpa using hw)]
  exact fun w hw => (gram_eq_of_long hc w hw).trans (e.adjoint w hw)

namespace ZipperPair

variable (F : ZipperPair A C X Y k) (G : ZipperPair A B X Y k)

/-- Agreement on both sides of every physical word at or beyond the range. -/
structure Agree (F F' : ZipperPair A C X Y k) : Prop where
  left : ∀ w : List (Fin d × Fin d), k ≤ w.length →
    F'.L * Kraus.evalWord A w = F.L * Kraus.evalWord A w
  right : ∀ w : List (Fin d × Fin d), k ≤ w.length →
    Kraus.evalWord A w * F'.R = Kraus.evalWord A w * F.R

/-- When moving the two maps without changing the long contractions, only
the reduction identities still have to be checked. -/
theorem change_maps {L : Matrix (Fin r) (Fin D) ℂ} {R : Matrix (Fin D) (Fin r) ℂ}
    (hL : ∀ w : List (Fin d × Fin d), k ≤ w.length →
      L * Kraus.evalWord A w = F.L * Kraus.evalWord A w)
    (hR : ∀ w : List (Fin d × Fin d), k ≤ w.length →
      Kraus.evalWord A w * R = Kraus.evalWord A w * F.R)
    (h : IsReduction A C L R) :
    ∃ F' : ZipperPair A C X Y k, F'.L = L ∧ F'.R = R ∧ F.Agree F' ∧
      F'.leftForm = F.leftForm ∧ F'.rightForm = F.rightForm := by
  refine ⟨⟨L, R, _, _, h, ?_, ?_, F.right.congr hL, F.left.congr ?_⟩, rfl, rfl, ⟨hL, hR⟩,
    rfl, rfl⟩
  · intro u v hu
    rw [hR u hu, ← Kraus.evalWord_append, hR _ (by simp; lia), Kraus.evalWord_append,
      F.push u v hu]
  · intro u v hv
    rw [Matrix.mul_assoc, ← Kraus.evalWord_append, hL _ (by simp; lia), Kraus.evalWord_append,
      ← Matrix.mul_assoc, F.pull u v hv, Matrix.mul_assoc, Matrix.mul_assoc, hL v hv]
  · intro w hw
    have he := congrArg Matrix.conjTranspose (hR (w.reverse.map Prod.swap) (by simpa using hw))
    have hswap : (Prod.swap ∘ Prod.swap : Fin d × Fin d → _) = id := rfl
    simpa only [Matrix.conjTranspose_mul, evalWord_daggerTensor, ← List.map_reverse,
      List.reverse_reverse, List.map_map, hswap, List.map_id_fun, id_eq] using he

variable [NeZero d]

theorem Agree.overlap_eq {F F' : ZipperPair A C X Y k} {G G' : ZipperPair A B X Y k}
    (hF : F.Agree F') (hG : G.Agree G') : F'.overlap G' = F.overlap G := by
  apply overlap_unique
  intro w hw
  rw [hF.left w hw.ge, Matrix.mul_assoc, hG.right w hw.ge, ← Matrix.mul_assoc,
    mixed_word _ _ w hw.ge]

/-- The left and right restrictions remove precisely the components that
can contribute to a discrepancy at the bare cut. -/
theorem overlap_defect :
    F.L * G.R - F.overlap G =
      (F.L - F.restriction.L) * (G.R - G.restriction.R) := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, ← overlap_eq_left_mul_right,
    ← overlap_eq_restricted]
  change _ = _ - (F.overlap G - F.overlap G)
  rw [sub_self, sub_zero]

theorem restricted_word (w : List (Fin d × Fin d)) :
    F.restriction.L * Kraus.evalWord A w * G.restriction.R =
      Kraus.evalWord C w * F.overlap G := by
  rw [← word_mul_restricted]
  apply sub_eq_zero.mp
  rw [← Matrix.sub_mul]
  apply G.restriction.killRight
  intro v hv
  rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Kraus.evalWord_append,
    F.restriction.left _ (by simp; lia), sub_self]

/-- A left perturbation invisible to long words can be added freely when
the opposite end uses the restriction. Both transported forms are unchanged. -/
theorem add_left {M : Matrix (Fin r) (Fin D) ℂ}
    (hM : ∀ w : List (Fin d × Fin d), k ≤ w.length → M * Kraus.evalWord A w = 0) :
    ∃ F' : ZipperPair A C X Y k, F'.L = F.restriction.L + M ∧ F'.R = F.restriction.R ∧
      F.Agree F' ∧ F'.leftForm = F.leftForm ∧ F'.rightForm = F.rightForm := by
  refine F.change_maps (fun w hw => ?_) F.restriction.right ⟨?_, ?_⟩
  · rw [Matrix.add_mul, F.restriction.left w hw, hM w hw, add_zero]
  · rw [Matrix.add_mul, F.restriction.killRight M hM, add_zero, ← overlap_eq_restricted,
      overlap_self]
  · intro w
    rw [Matrix.add_mul, Matrix.add_mul, restricted_word, overlap_self, Matrix.mul_one]
    refine add_eq_left.mpr (F.restriction.killRight _ fun v hv => ?_)
    rw [Matrix.mul_assoc, ← Kraus.evalWord_append, hM _ (by simp; lia)]

/-- The right perturbation is independent of the left one when used in
a separate choice of maps. -/
theorem add_right {N : Matrix (Fin D) (Fin r) ℂ}
    (hN : ∀ w : List (Fin d × Fin d), k ≤ w.length → Kraus.evalWord A w * N = 0) :
    ∃ F' : ZipperPair A C X Y k, F'.L = F.restriction.L ∧ F'.R = F.restriction.R + N ∧
      F.Agree F' ∧ F'.leftForm = F.leftForm ∧ F'.rightForm = F.rightForm := by
  refine F.change_maps F.restriction.left (fun w hw => ?_) ⟨?_, ?_⟩
  · rw [Matrix.mul_add, F.restriction.right w hw, hN w hw, add_zero]
  · rw [Matrix.mul_add, F.restriction.killLeft N hN, add_zero, ← overlap_eq_restricted,
      overlap_self]
  · intro w
    rw [Matrix.mul_add, restricted_word, overlap_self, Matrix.mul_one, Matrix.mul_assoc]
    refine add_eq_left.mpr (F.restriction.killLeft _ fun v hv => ?_)
    rw [← Matrix.mul_assoc, ← Kraus.evalWord_append, hN _ (by simp; lia)]

section Families

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {u : ι → ℕ} {v : κ → ℕ}
  {U : ∀ i, MPOTensor d (u i)} {V : ∀ i, MPOTensor d (v i)}
  {P P' : ∀ i, ZipperPair A (U i) X Y k} {Q Q' : ∀ j, ZipperPair A (V j) X Y k}

omit [NeZero d] in
/-- The completeness condition is unchanged by agreement on long words. -/
theorem Complete.congr (hP : Complete P) (he : ∀ i, (P i).Agree (P' i)) :
    Complete P' := by
  intro a b ha hb
  rw [← hP a b ha hb]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc _ (P i).R, (he i).right a ha,
    Matrix.mul_assoc, Matrix.mul_assoc, (he i).left b hb]
  simp only [Matrix.mul_assoc]

/-- A simultaneous choice of zippers for the same family with the same
long contractions and the same transported forms. -/
structure Relift (P P' : ∀ i, ZipperPair A (U i) X Y k) : Prop where
  agree : ∀ i, (P i).Agree (P' i)
  forms : ∀ i, (P' i).leftForm = (P i).leftForm ∧ (P' i).rightForm = (P i).rightForm
  orthogonal : ∀ i j, i ≠ j → (P' i).L * (P' j).R = 0
  complete : Complete P'

theorem Relift.comparison_eq (hP : Relift P P') (hQ : Relift Q Q') :
    comparison P' Q' = comparison P Q := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M => M a b) ((hP.agree i).overlap_eq (hQ.agree j))

/-- **All errors at the bare cut.** A family of block matrices occurs as
the difference between the bare and physical comparisons if and only if it
factors through one left and one right annihilator of the long words.
The construction retains every Gram identity and simultaneous completeness. -/
theorem exists_relift_iff (hP : Complete P) (hQ : Complete Q)
    (E : ∀ i j, Matrix (Fin (u i)) (Fin (v j)) ℂ) :
    (∃ P' Q', Relift P P' ∧ Relift Q Q' ∧
      ∀ i j, (P' i).L * (Q' j).R - (P i).overlap (Q j) = E i j) ↔
    ∃ (M : ∀ i, Matrix (Fin (u i)) (Fin D) ℂ) (N : ∀ j, Matrix (Fin D) (Fin (v j)) ℂ),
      (∀ i (w : List (Fin d × Fin d)), k ≤ w.length → M i * Kraus.evalWord A w = 0) ∧
      (∀ j (w : List (Fin d × Fin d)), k ≤ w.length → Kraus.evalWord A w * N j = 0) ∧
      ∀ i j, M i * N j = E i j := by
  constructor
  · rintro ⟨P', Q', hp, hq, h⟩
    refine ⟨fun i => (P' i).L - (P' i).restriction.L,
      fun j => (Q' j).R - (Q' j).restriction.R, ?_, ?_, ?_⟩
    · intro i w hw
      rw [Matrix.sub_mul, (P' i).restriction.left w hw, sub_self]
    · intro j w hw
      rw [Matrix.mul_sub, (Q' j).restriction.right w hw, sub_self]
    · intro i j
      rw [← overlap_defect, (hp.agree i).overlap_eq (hq.agree j), h]
  · rintro ⟨M, N, hM, hN, he⟩
    choose P' hL hR hA hY hX using fun i => (P i).add_left (hM i)
    choose Q' gL gR gA gY gX using fun j => (Q j).add_right (hN j)
    refine ⟨P', Q', ⟨hA, fun i => ⟨hY i, hX i⟩, ?_, hP.congr hA⟩,
      ⟨gA, fun j => ⟨gY j, gX j⟩, ?_, hQ.congr gA⟩, ?_⟩
    · intro i j hij
      rw [hL, hR, Matrix.add_mul, (P j).restriction.killRight _ (hM i), add_zero,
        ← overlap_eq_restricted, overlap_eq_zero_of_ne _ hP hij]
    · intro i j hij
      rw [gL, gR, Matrix.mul_add, (Q i).restriction.killLeft _ (hN j), add_zero,
        ← overlap_eq_restricted, overlap_eq_zero_of_ne _ hQ hij]
    · intro i j
      rw [hL, gR, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        (P i).restriction.killLeft _ (hN j), (Q j).restriction.killRight _ (hM i),
        add_zero, zero_add, ← overlap_eq_restricted, he, add_sub_cancel_left]

end Families

end ZipperPair
end MPOTensor
