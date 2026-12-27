/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.ZipperLift

/-!
# Exact rank of the ambiguity at an exposed bond

Let `R` be the sum of the images, and `N` the common kernel, of the words of
length `k`. At an exposed cut, all variations of the comparison are precisely
the matrices of rank at most `dim(N / (R ∩ N))`. They preserve the two-sided
zipper equations and every contraction with a spectator word of length `k`.
-/

@[expose] public section

noncomputable section

open MPTensor MPSTensor Matrix
open scoped Matrix ComplexOrder

namespace MPOTensor

variable {d D k : ℕ} {A : MPOTensor d D}

/-- Sum of images of words of the exact zipper range. -/
def wordImages (A : MPOTensor d D) (k : ℕ) : Submodule ℂ (Fin D → ℂ) :=
  ⨆ w : List (Fin d × Fin d), ⨆ (_ : w.length = k), (Kraus.evalWord A w).mulVecLin.range

/-- Common kernel of words of the exact zipper range. -/
def wordKernels (A : MPOTensor d D) (k : ℕ) : Submodule ℂ (Fin D → ℂ) :=
  ⨅ w : List (Fin d × Fin d), ⨅ (_ : w.length = k), (Kraus.evalWord A w).mulVecLin.ker

/-- Dimension of the common kernel modulo its intersection with the sum of images. -/
def cutDefect (A : MPOTensor d D) (k : ℕ) : ℕ :=
  Module.finrank ℂ (LinearMap.range ((wordImages A k).mkQ.comp (wordKernels A k).subtype))

variable {m n : Type*}

theorem wordImages_le_ker (M : Matrix m (Fin D) ℂ) :
    wordImages A k ≤ M.mulVecLin.ker ↔
      ∀ w : List (Fin d × Fin d), k ≤ w.length → M * Kraus.evalWord A w = 0 := by
  simp only [wordImages, iSup_le_iff, LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul,
    ← Matrix.mulVecLin_zero, Matrix.mulVecLin_injective.eq_iff]
  constructor
  · intro h w hw
    have he := h (w.take k) (by simp [hw])
    rw [← List.take_append_drop k w, Kraus.evalWord_append, ← Matrix.mul_assoc, he, Matrix.zero_mul]
  · exact fun h w hw => h w hw.ge

theorem range_le_wordKernels [Fintype n] (N : Matrix (Fin D) n ℂ) :
    N.mulVecLin.range ≤ wordKernels A k ↔
      ∀ w : List (Fin d × Fin d), k ≤ w.length → Kraus.evalWord A w * N = 0 := by
  simp only [wordKernels, le_iInf_iff, LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul,
    ← Matrix.mulVecLin_zero, Matrix.mulVecLin_injective.eq_iff]
  constructor
  · intro h w hw
    have he := h (w.drop (w.length - k)) (by simp; lia)
    rw [← List.take_append_drop (w.length - k) w, Kraus.evalWord_append, Matrix.mul_assoc,
      he, Matrix.mul_zero]
  · exact fun h w hw => h w hw.ge

private theorem factor_through_subquotient [Finite m] [Fintype n]
    (R N : Submodule ℂ (Fin D → ℂ)) (E : Matrix m n ℂ) :
    (∃ (M : Matrix m (Fin D) ℂ) (Q : Matrix (Fin D) n ℂ),
       R ≤ M.mulVecLin.ker ∧ Q.mulVecLin.range ≤ N ∧ M * Q = E) ↔
      E.rank ≤ Module.finrank ℂ (LinearMap.range (R.mkQ.comp N.subtype)) := by
  classical
  let f := E.mulVecLin
  let p := R.mkQ.comp N.subtype
  rw [← Matrix.finrank_range_mulVecLin]
  constructor
  · rintro ⟨M, Q, hM, hQ, rfl⟩
    let g := R.liftQ M.mulVecLin hM
    have he : (M * Q).mulVecLin = g.comp (R.mkQ.comp Q.mulVecLin) := by
      rw [Matrix.mulVecLin_mul]
      rfl
    rw [he, LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_comp,
      Submodule.range_subtype]
    exact (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono (Submodule.map_mono hQ))
  · intro h
    obtain ⟨i, hi⟩ := (finrank_le_iff_exists_linearMap (R := ℂ)
      (M := LinearMap.range f) (M' := LinearMap.range p)).mp h
    obtain ⟨s, hs⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
    let j := p.range.subtype.comp i
    have hj : j.ker = ⊥ := LinearMap.ker_eq_bot.mpr
      (Submodule.subtype_injective _ |>.comp hi)
    let L := (f.range.subtype.comp j.leftInverse).comp R.mkQ
    let T := N.subtype.comp (s.comp (i.comp f.rangeRestrict))
    have hL : R ≤ L.ker := by
      have he := LinearMap.ker_le_ker_comp R.mkQ (f.range.subtype.comp j.leftInverse)
      rw [Submodule.ker_mkQ] at he
      exact he
    have hT : T.range ≤ N := fun x ⟨y, hy⟩ => hy ▸ (s (i (f.rangeRestrict y))).property
    have hLT : L.comp T = f := by
      apply LinearMap.ext
      intro x
      have hh : p.rangeRestrict (s (i (f.rangeRestrict x))) = i (f.rangeRestrict x) :=
        DFunLike.congr_fun hs (i (f.rangeRestrict x))
      change f.range.subtype (j.leftInverse
        (p.range.subtype (p.rangeRestrict (s (i (f.rangeRestrict x)))))) = f x
      rw [hh]
      change f.range.subtype (j.leftInverse (j (f.rangeRestrict x))) = f x
      rw [LinearMap.leftInverse_apply_of_inj hj]
      rfl
    refine ⟨L.toMatrix', T.toMatrix', ?_, ?_, ?_⟩
    · rwa [LinearMap.mulVecLin_toMatrix']
    · rwa [LinearMap.mulVecLin_toMatrix']
    · rw [← LinearMap.toMatrix'_comp, hLT]
      exact Matrix.toMatrix'_mulVecLin E

/-- A matrix factors through the two annihilators exactly up to the
dimension of the common kernel visible in the quotient by the images. -/
theorem cutDefect_factorization [Finite m] [Finite n] (E : Matrix m n ℂ) :
    (∃ (M : Matrix m (Fin D) ℂ) (Q : Matrix (Fin D) n ℂ),
       (∀ w : List (Fin d × Fin d), k ≤ w.length → M * Kraus.evalWord A w = 0) ∧
       (∀ w : List (Fin d × Fin d), k ≤ w.length → Kraus.evalWord A w * Q = 0) ∧ M * Q = E) ↔
      E.rank ≤ cutDefect A k := by
  let := Fintype.ofFinite n
  simp only [← wordImages_le_ker, ← range_le_wordKernels]
  exact factor_through_subquotient _ _ _

/-- The defect counts removable virtual states. A common zero block of size
`t` is the image of a rank-`t` idempotent with no incoming or outgoing
transitions at the given range. Its complement need not be orthogonal. -/
theorem le_cutDefect_iff_zero_block {t : ℕ} :
    t ≤ cutDefect A k ↔ ∃ P : Matrix (Fin D) (Fin D) ℂ,
      IsIdempotentElem P ∧ P.rank = t ∧
      ∀ w, k ≤ List.length w → P * Kraus.evalWord A w = 0 ∧ Kraus.evalWord A w * P = 0 := by
  constructor
  · intro h
    obtain ⟨M, N, hM, hN, he⟩ :=
      (cutDefect_factorization (A := A) (k := k) (1 : Matrix (Fin t) (Fin t) ℂ)).mpr
        (by simpa using h)
    refine ⟨N * M, ?_, ?_, ?_⟩
    · change N * M * (N * M) = N * M
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, he, Matrix.one_mul]
    · apply le_antisymm
      · exact (Matrix.rank_mul_le_left N M).trans (by simpa using Matrix.rank_le_card_width N)
      · have hr := (Matrix.rank_mul_le_left (M * (N * M)) N).trans
          (Matrix.rank_mul_le_right M (N * M))
        simpa only [← Matrix.mul_assoc, he, Matrix.one_mul, Matrix.rank_one, Fintype.card_fin]
          using hr
    · intro w hw
      constructor
      · rw [Matrix.mul_assoc, hM w hw, Matrix.mul_zero]
      · rw [← Matrix.mul_assoc, hN w hw, Matrix.zero_mul]
  · rintro ⟨P, hp, rfl, h⟩
    exact (cutDefect_factorization P).mp
      ⟨P, P, fun w hw => (h w hw).1, fun w hw => (h w hw).2, hp.eq⟩

theorem cutDefect_eq_zero_iff :
    cutDefect A k = 0 ↔ wordKernels A k ≤ wordImages A k := by
  rw [cutDefect, Submodule.finrank_eq_zero, LinearMap.range_eq_bot,
    ← LinearMap.range_le_ker_iff, Submodule.range_subtype, Submodule.ker_mkQ]

namespace ZipperPair

variable {ι κ : Type*} {u : ι → ℕ} {v : κ → ℕ}
  {U : ∀ i, MPOTensor d (u i)} {V : ∀ i, MPOTensor d (v i)}
  {X Y : Matrix (Fin D) (Fin D) ℂ}
  {P : ∀ i, ZipperPair A (U i) X Y k} {Q : ∀ j, ZipperPair A (V j) X Y k}

/-- Direct contraction at a bare bond, without a spectator. -/
def bareComparison (P : ∀ i, ZipperPair A (U i) X Y k) (Q : ∀ j, ZipperPair A (V j) X Y k) :
    Matrix (Σ i, Fin (u i)) (Σ j, Fin (v j)) ℂ :=
  fun i j => ((P i.1).L * (Q j.1).R) i.2 j.2

variable [NeZero d] [Fintype ι] [Fintype κ]

/-- **Exact ambiguity of a bare comparison.** Among all choices with
unchanged contractions across physical words, the bare comparison matrices
are exactly the canonical comparison plus a perturbation of rank bounded
by `cutDefect`. The bound is joint across all channels and multiplicities. -/
theorem exists_relift_iff_rank_le (hP : Complete P) (hQ : Complete Q)
    (E : Matrix (Σ i, Fin (u i)) (Σ j, Fin (v j)) ℂ) :
    (∃ P' Q', Relift P P' ∧ Relift Q Q' ∧ bareComparison P' Q' = comparison P Q + E) ↔
    E.rank ≤ cutDefect A k := by
  let e := fun i j => E.submatrix (Sigma.mk i) (Sigma.mk j)
  have he (P' : ∀ i, ZipperPair A (U i) X Y k) (Q' : ∀ j, ZipperPair A (V j) X Y k) :
      bareComparison P' Q' = comparison P Q + E ↔
        ∀ i j, (P' i).L * (Q' j).R - (P i).overlap (Q j) = e i j := by
    constructor
    · intro h i j
      rw [sub_eq_iff_eq_add, add_comm]
      exact congrArg (fun M => M.submatrix (Sigma.mk i) (Sigma.mk j)) h
    · intro h
      ext ⟨i, a⟩ ⟨j, b⟩
      exact congrArg (fun M => M a b) ((sub_eq_iff_eq_add.mp (h i j)).trans (add_comm _ _))
  simp only [he]
  rw [exists_relift_iff hP hQ, ← cutDefect_factorization]
  constructor
  · rintro ⟨M, N, hM, hN, h⟩
    refine ⟨(fun i j => M i.1 i.2 j), (fun i j => N j.1 i j.2), ?_, ?_, ?_⟩
    · intro w hw
      ext ⟨i, a⟩ b
      exact congrArg (fun Z => Z a b) (hM i w hw)
    · intro w hw
      ext a ⟨i, b⟩
      exact congrArg (fun Z => Z a b) (hN i w hw)
    · ext ⟨i, a⟩ ⟨j, b⟩
      exact congrArg (fun Z => Z a b) (h i j)
  · rintro ⟨M, N, hM, hN, h⟩
    refine ⟨fun i a b => M ⟨i, a⟩ b, fun j a b => N a ⟨j, b⟩, ?_, ?_, ?_⟩
    · intro i w hw
      ext a b
      exact congrArg (fun Z => Z ⟨i, a⟩ b) (hM w hw)
    · intro j w hw
      ext a b
      exact congrArg (fun Z => Z a ⟨j, b⟩) (hN w hw)
    · intro i j
      ext a b
      exact congrArg (fun Z => Z ⟨i, a⟩ ⟨j, b⟩) h

omit [Fintype ι] [Fintype κ] in
/-- If every vector in the common kernel lies in the span of the images,
a direct contraction already equals the word comparison. -/
theorem bareComparison_eq (h : wordKernels A k ≤ wordImages A k)
    (P : ∀ i, ZipperPair A (U i) X Y k) (Q : ∀ j, ZipperPair A (V j) X Y k) :
    bareComparison P Q = comparison P Q := by
  ext ⟨i, a⟩ ⟨j, b⟩
  suffices (P i).L * (Q j).R = (P i).overlap (Q j) from congrArg (fun M => M a b) this
  rw [← sub_eq_zero, overlap_defect]
  have h₁ := (wordImages_le_ker (A := A) (k := k) ((P i).L - (P i).restriction.L)).mpr
    (fun w hw => by rw [Matrix.sub_mul, (P i).restriction.left w hw, sub_self])
  have h₂ := (range_le_wordKernels (A := A) (k := k) ((Q j).R - (Q j).restriction.R)).mpr
    (fun w hw => by rw [Matrix.mul_sub, (Q j).restriction.right w hw, sub_self])
  apply Matrix.mulVecLin_injective
  rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_zero, ← LinearMap.range_le_ker_iff]
  exact h₂.trans (h.trans h₁)

/-- A singular bare overlap is possible precisely when the common kernel
contains a vector outside the span of the images. The two families can have
identical contractions and transported forms. -/
theorem exists_singular_iff [DecidableEq ι] [Nonempty (Σ i, Fin (u i))] (hP : Complete P) :
    (∃ P' P'', Relift P P' ∧ Relift P P'' ∧ ¬ IsUnit (bareComparison P' P'')) ↔
      ¬ wordKernels A k ≤ wordImages A k := by
  classical
  constructor
  · rintro ⟨P', P'', h₁, h₂, hn⟩ h
    rw [bareComparison_eq h, h₁.comparison_eq h₂, comparison_self _ hP] at hn
    exact hn isUnit_one
  · intro h
    have hk : 1 ≤ cutDefect A k := Nat.pos_of_ne_zero (mt cutDefect_eq_zero_iff.mp h)
    let I := Σ i, Fin (u i)
    let i : I := Classical.arbitrary I
    let v : I → ℂ := fun j => if j = i then -1 else 0
    have hr : (Matrix.diagonal v).rank ≤ cutDefect A k := by
      rw [Matrix.rank_diagonal]
      refine le_trans (Fintype.card_le_one_iff.mpr ?_) hk
      intro j l
      have he (b : {a // v a ≠ 0}) : b.val = i := by
        by_contra hne
        exact b.property (ite_eq_right hne)
      exact Subtype.ext ((he j).trans (he l).symm)
    obtain ⟨P', P'', h₁, h₂, he⟩ := (exists_relift_iff_rank_le hP hP _).mpr hr
    refine ⟨P', P'', h₁, h₂, ?_⟩
    rw [he, comparison_self _ hP]
    have hv : (1 : Matrix I I ℂ) + Matrix.diagonal v = Matrix.diagonal (1 + v) := by
      ext a b
      by_cases hab : a = b <;> simp [hab]
    rw [hv, Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro hc
    simpa [v] using hc i

end ZipperPair

end MPOTensor
