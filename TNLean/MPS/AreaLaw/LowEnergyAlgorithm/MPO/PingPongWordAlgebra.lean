/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Tactic.NormNum.BigOperators

/-!
# Cone-separated matrices, word isolators, and overlap Gram matrices

This module collects the algebraic building blocks for the `B ≥ 2` Ping-Pong MPO counterexample to
the printed `B ^ k` middle-bond bound of ALVV, arXiv:1602.08828v2, Proposition 5.7
(`prop:Cheby-AGSP-eff`, lines 1311–1333); see `docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`.

1. **Pairwise cone-separated positive definite matrices:** for each `b : ℕ`,
   `coneMatrixReal b = ![![ (4*b+2)^2 + 1, 4*b+2 ], ![ 4*b+2, 1 ]]` is real symmetric positive
   definite of determinant `1` and maps the positive quadrant into the cone `(4*b+2, 4*b+3)`.
   Consequently, distinct words of all lengths map `![1, 1]` to pairwise non-proportional vectors.
2. **Lagrange dual word-isolator functionals:** embedding `coneMatrixReal b` into the top-left
   `2 × 2` block of `Fin q` (`q ≥ 2`) and forming product functionals across `wordSiteCount B k`
   bulk sites isolates a unique word of length at most `k` while annihilating every other word.
3. **Subset-overlap Gram matrix:** `overlapGramMatrix n r` has entries `2 ^ |A ∩ B|` on
   `r`-element subsets of `Fin n` and satisfies `M - I ≥ 0`, hence is positive definite and
   invertible.
4. **Endpoint projections:** `pinProj hq a` is the projection `|a⟩⟨a|` and `pinWindowOp hq` the
   projection `|+⟩⟨+|` on `{0, 1} ⊆ Fin q`.
-/

@[expose] public section

open Matrix
open scoped BigOperators ComplexOrder Matrix

noncomputable section

namespace TNLean.MPS.AreaLaw

/-! ## Pairwise cone-separated real symmetric positive definite matrices -/

/-- The real symmetric positive definite `2 × 2` matrix
`A_b = ![![ (4*b + 2)^2 + 1, 4*b + 2 ], ![ 4*b + 2, 1 ]]` of determinant `1`. -/
def coneMatrixReal (b : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let t : ℝ := (4 * b + 2 : ℕ)
  Matrix.of ![![t ^ 2 + 1, t], ![t, 1]]

/-- The real matrix `[[4b + 2, 1], [1, 0]]`, the `b`-th generator of the ping-pong cone. -/
def coneFactorReal (b : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![((4 * b + 2 : ℕ) : ℝ), 1], ![1, 0]]

private theorem coneMatrixReal_eq_mul_transpose (b : ℕ) :
    coneMatrixReal b = coneFactorReal b * (coneFactorReal b)ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [coneMatrixReal, coneFactorReal, Fin.sum_univ_two, sq]

/-- Action of a word of cone matrices on the initial vector `![1, 1]`. -/
def coneWordVec : List ℕ → (Fin 2 → ℝ)
  | [] => ![1, 1]
  | b :: w => coneMatrixReal b *ᵥ coneWordVec w

private theorem coneWordVec_pos (w : List ℕ) :
    0 < coneWordVec w 0 ∧ 0 < coneWordVec w 1 := by
  induction w with
  | nil =>
    simp [coneWordVec]
  | cons b w ih =>
    obtain ⟨h0, h1⟩ := ih
    have ht : (2 : ℝ) ≤ ((4 * b + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ 4 * b + 2 by omega)
    simp only [coneWordVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, coneMatrixReal,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> nlinarith

private theorem coneMatrixReal_cone_bounds (b : ℕ) {v : Fin 2 → ℝ}
    (hv0 : 0 < v 0) (hv1 : 0 < v 1) :
    ((4 * b + 2 : ℕ) : ℝ) * (coneMatrixReal b *ᵥ v) 1 < (coneMatrixReal b *ᵥ v) 0 ∧
      (coneMatrixReal b *ᵥ v) 0 < ((4 * b + 3 : ℕ) : ℝ) * (coneMatrixReal b *ᵥ v) 1 := by
  have ht : (2 : ℝ) ≤ ((4 * b + 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ 4 * b + 2 by omega)
  have ht1 : ((4 * b + 3 : ℕ) : ℝ) = ((4 * b + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coneMatrixReal, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, ht1]
  constructor <;> nlinarith

private theorem coneMatrixReal_det_preserve (b : ℕ) (u v : Fin 2 → ℝ) :
    (coneMatrixReal b *ᵥ u) 0 * (coneMatrixReal b *ᵥ v) 1 -
        (coneMatrixReal b *ᵥ u) 1 * (coneMatrixReal b *ᵥ v) 0 =
      u 0 * v 1 - u 1 * v 0 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coneMatrixReal, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem coneWordVec_eq_of_cross_eq {w₁ w₂ : List ℕ}
    (h : coneWordVec w₁ 0 * coneWordVec w₂ 1 = coneWordVec w₁ 1 * coneWordVec w₂ 0) :
    w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons b r =>
      have hr := coneWordVec_pos r
      have hb := coneMatrixReal_cone_bounds b hr.1 hr.2
      have hpos := coneWordVec_pos (b :: r)
      have ht : (2 : ℝ) ≤ ((4 * b + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ≤ 4 * b + 2 by omega)
      simp only [coneWordVec, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h hpos
      nlinarith only [hpos, ht, h, hb.1]
  | cons b₁ r₁ ih =>
    cases w₂ with
    | nil =>
      have hr := coneWordVec_pos r₁
      have hb := coneMatrixReal_cone_bounds b₁ hr.1 hr.2
      have hpos := coneWordVec_pos (b₁ :: r₁)
      have ht : (2 : ℝ) ≤ ((4 * b₁ + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ≤ 4 * b₁ + 2 by omega)
      simp only [coneWordVec, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h hpos
      nlinarith only [hpos, ht, h, hb.1]
    | cons b₂ r₂ =>
      by_cases hbb : b₁ = b₂
      · subst hbb
        have hpres := coneMatrixReal_det_preserve b₁ (coneWordVec r₁) (coneWordVec r₂)
        have hsub : coneWordVec r₁ 0 * coneWordVec r₂ 1 =
            coneWordVec r₁ 1 * coneWordVec r₂ 0 := by
          simp only [coneWordVec] at h
          linarith
        exact congrArg (b₁ :: ·) (ih hsub)
      · have hr₁ := coneWordVec_pos r₁
        have hr₂ := coneWordVec_pos r₂
        have hb₁ := coneMatrixReal_cone_bounds b₁ hr₁.1 hr₁.2
        have hb₂ := coneMatrixReal_cone_bounds b₂ hr₂.1 hr₂.2
        have hp₁ := coneWordVec_pos (b₁ :: r₁)
        have hp₂ := coneWordVec_pos (b₂ :: r₂)
        simp only [coneWordVec] at h hp₁ hp₂
        rcases lt_or_gt_of_ne hbb with hlt | hgt
        · have hsep : ((4 * b₁ + 3 : ℕ) : ℝ) ≤ ((4 * b₂ + 2 : ℕ) : ℝ) := by
            exact_mod_cast (show 4 * b₁ + 3 ≤ 4 * b₂ + 2 by omega)
          have h1 := mul_lt_mul_of_pos_right hb₁.2 hp₂.2
          have h2 := mul_lt_mul_of_pos_left hb₂.1 hp₁.2
          have h3 := mul_le_mul_of_nonneg_right hsep (mul_pos hp₁.2 hp₂.2).le
          linarith
        · have hsep : ((4 * b₂ + 3 : ℕ) : ℝ) ≤ ((4 * b₁ + 2 : ℕ) : ℝ) := by
            exact_mod_cast (show 4 * b₂ + 3 ≤ 4 * b₁ + 2 by omega)
          have h1 := mul_lt_mul_of_pos_right hb₂.2 hp₁.2
          have h2 := mul_lt_mul_of_pos_left hb₁.1 hp₂.2
          have h3 := mul_le_mul_of_nonneg_right hsep (mul_pos hp₁.2 hp₂.2).le
          linarith

/-! ## Embedding into `Fin q` and Lagrange dual word-isolator functionals -/

private theorem sum_fin_ge_two {q : ℕ} (hq : 2 ≤ q) (f : Fin q → ℂ)
    (hf : ∀ k : Fin q, ¬k.val < 2 → f k = 0) :
    ∑ k : Fin q, f k = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  have hne : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, by omega⟩ := by
    intro h; exact absurd (congrArg Fin.val h) (by norm_num)
  refine Finset.sum_eq_add (⟨0, by omega⟩ : Fin q) (⟨1, by omega⟩ : Fin q) hne ?_
    (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)
  intro k _ ⟨hk0, hk1⟩
  apply hf k
  intro hlt
  have h0 : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
  have h1 : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext h)
  omega

/-- A `2 × 2` matrix placed in the upper left corner of a `q × q` matrix. -/
def padMat2 {q : ℕ} (_hq : 2 ≤ q) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin q) (Fin q) ℂ :=
  fun i j ↦
    if hi : i.val < 2 then if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0

/-- A vector of length two extended by zero to length `q`. -/
def padVec2 {q : ℕ} (_hq : 2 ≤ q) (v : Fin 2 → ℂ) : Fin q → ℂ :=
  fun i ↦ if hi : i.val < 2 then v ⟨i.val, hi⟩ else 0

private theorem padMat2_mul {q : ℕ} (hq : 2 ≤ q) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    padMat2 hq A * padMat2 hq B = padMat2 hq (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, padMat2]
  by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
  · simp only [dite_eq_left hi, dite_eq_left hj, Fin.sum_univ_two]
    rw [sum_fin_ge_two hq]
    · simp
    · intro k hk; simp [hk]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

private theorem padMat2_conjTranspose {q : ℕ} (hq : 2 ≤ q) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (padMat2 hq A)ᴴ = padMat2 hq Aᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, padMat2]
  by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;> simp [hi, hj]

private theorem padMat2_mulVec_padVec2 {q : ℕ} (hq : 2 ≤ q)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    padMat2 hq A *ᵥ padVec2 hq v = padVec2 hq (A *ᵥ v) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, padMat2, padVec2]
  by_cases hi : i.val < 2
  · simp only [dite_eq_left hi, Fin.sum_univ_two]
    rw [sum_fin_ge_two hq]
    · simp
    · intro k hk; simp [hk]
  · simp [hi]

private theorem dotProduct_padVec2 {q : ℕ} (hq : 2 ≤ q) (u v : Fin 2 → ℂ) :
    padVec2 hq u ⬝ᵥ padVec2 hq v = u ⬝ᵥ v := by
  simp only [dotProduct, padVec2, Fin.sum_univ_two]
  rw [sum_fin_ge_two hq]
  · simp
  · intro k hk; simp [hk]

/-- The `q × q` positive semidefinite embedding of `coneMatrixReal b` in the top-left `2 × 2`
block. -/
def coneMat {q : ℕ} (hq : 2 ≤ q) (b : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  padMat2 hq ((coneMatrixReal b).map Complex.ofReal)

/-- The `q × q` Cholesky-like factor `C_b` with `coneMat hq b = C_b * C_bᴴ`. -/
def coneFactorC {q : ℕ} (hq : 2 ≤ q) (b : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  padMat2 hq ((coneFactorReal b).map Complex.ofReal)

/-- Factorization `coneMat hq b = coneFactorC hq b * (coneFactorC hq b)ᴴ`. -/
theorem coneMat_eq_factor_mul_conjTranspose {q : ℕ} (hq : 2 ≤ q) (b : ℕ) :
    coneMat hq b = coneFactorC hq b * (coneFactorC hq b)ᴴ := by
  rw [coneFactorC, padMat2_conjTranspose, padMat2_mul, coneMat]
  congr 1
  ext i j
  have h := congrFun (congrFun (coneMatrixReal_eq_mul_transpose b) i) j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, Complex.star_def, Complex.conj_ofReal] at h ⊢
  exact_mod_cast h

/-- The `(0, 0)` entry of `coneMat hq b` is `(4 * b + 2) ^ 2 + 1`. -/
theorem coneMat_apply_zero_zero {q : ℕ} (hq : 2 ≤ q) (b : ℕ) :
    coneMat hq b ⟨0, by omega⟩ ⟨0, by omega⟩ = ((4 * b + 2 : ℂ) ^ 2 + 1) := by
  simp [coneMat, padMat2, coneMatrixReal]

/-- Initial positive vector `|0⟩ + |1⟩` in `ℂ ^ q`. -/
def coneInitVec {q : ℕ} (hq : 2 ≤ q) : Fin q → ℂ :=
  padVec2 hq ![1, 1]

/-- Ordered matrix product of embedded cone matrices along a word `w : List ℕ`. -/
def wordProdMat {q : ℕ} (hq : 2 ≤ q) (w : List ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  (w.map (coneMat hq)).prod

private theorem wordProdMat_mulVec_init {q : ℕ} (hq : 2 ≤ q) (w : List ℕ) :
    wordProdMat hq w *ᵥ coneInitVec hq = padVec2 hq (fun i ↦ (coneWordVec w i : ℂ)) := by
  induction w with
  | nil =>
    simp only [wordProdMat, List.map_nil, List.prod_nil, Matrix.one_mulVec, coneInitVec]
    congr 1
    ext i; fin_cases i <;> simp [coneWordVec]
  | cons b r ih =>
    rw [wordProdMat, List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
    change coneMat hq b *ᵥ (wordProdMat hq r *ᵥ coneInitVec hq) = _
    rw [ih, coneMat, padMat2_mulVec_padVec2]
    congr 1
    ext i
    simp only [coneWordVec, Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_two]
    push_cast
    rfl

/-- Words of length at most `k` over alphabet `Fin B`. -/
abbrev BoundedWord (B k : ℕ) : Type :=
  Σ r : Fin (k + 1), Fin r.val → Fin B

/-- Conversion of a bounded word to a `List ℕ`. -/
def boundedWordList {B k : ℕ} (w : BoundedWord B k) : List ℕ :=
  List.ofFn fun i ↦ (w.2 i).val

private theorem boundedWordList_injective {B k : ℕ} :
    Function.Injective (boundedWordList (B := B) (k := k)) := by
  rintro ⟨r₁, f₁⟩ ⟨r₂, f₂⟩ h
  have hlen : r₁.val = r₂.val := by
    have := congrArg List.length h
    simpa [boundedWordList] using this
  have hr : r₁ = r₂ := Fin.ext hlen
  subst hr
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  have hi := congrArg (fun l : List ℕ ↦ l[i.val]?) h
  simp only [boundedWordList, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hi
  exact Fin.ext hi

/-- Number of bulk sites used by the Lagrange dual word-isolator over alphabet `Fin B` up to
length `k`. -/
def wordSiteCount (B k : ℕ) : ℕ :=
  Fintype.card (BoundedWord B k)

/-- The word-isolator site count is always positive (at least the empty word). -/
theorem wordSiteCount_pos (B k : ℕ) : 0 < wordSiteCount B k := by
  have : Nonempty (BoundedWord B k) := ⟨⟨⟨0, Nat.succ_pos k⟩, Fin.elim0⟩⟩
  exact Fintype.card_pos

/-- An enumeration of the words over `Fin B` of length at most `k`. -/
def wordSiteEquiv (B k : ℕ) : Fin (wordSiteCount B k) ≃ BoundedWord B k :=
  (Fintype.equivFin (BoundedWord B k)).symm

/-- Lagrange dual bra vector at bulk site `site` isolating the word `target`. -/
def wordIsolatorBra {q : ℕ} (hq : 2 ≤ q) (B k : ℕ) (target : BoundedWord B k)
    (site : Fin (wordSiteCount B k)) : Fin q → ℂ :=
  let other := wordSiteEquiv B k site
  if other = target then coneInitVec hq
  else
    let v := coneWordVec (boundedWordList other)
    padVec2 hq ![(v 1 : ℂ), -(v 0 : ℂ)]

/-- The Lagrange dual product functional annihilates every word `w ≠ target` of length `≤ k`. -/
theorem wordIsolator_prod_eq_zero_of_ne {q : ℕ} (hq : 2 ≤ q) {B k : ℕ}
    {target w : BoundedWord B k} (hne : w ≠ target) :
    ∏ site : Fin (wordSiteCount B k),
      (wordIsolatorBra hq B k target site ⬝ᵥ
        (wordProdMat hq (boundedWordList w) *ᵥ coneInitVec hq)) = 0 := by
  let site₀ : Fin (wordSiteCount B k) := (wordSiteEquiv B k).symm w
  refine Finset.prod_eq_zero (Finset.mem_univ site₀) ?_
  have hother : wordSiteEquiv B k site₀ = w := (wordSiteEquiv B k).apply_symm_apply w
  simp only [wordIsolatorBra, hother, ite_eq_right hne, wordProdMat_mulVec_init]
  rw [dotProduct_padVec2]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The Lagrange dual product functional evaluates to a nonzero scalar on `target`. -/
theorem wordIsolator_prod_ne_zero_self {q : ℕ} (hq : 2 ≤ q) {B k : ℕ}
    (target : BoundedWord B k) :
    ∏ site : Fin (wordSiteCount B k),
      (wordIsolatorBra hq B k target site ⬝ᵥ
        (wordProdMat hq (boundedWordList target) *ᵥ coneInitVec hq)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro site _
  rw [wordProdMat_mulVec_init]
  by_cases heq : wordSiteEquiv B k site = target
  · simp only [wordIsolatorBra, ite_eq_left heq, coneInitVec]
    rw [dotProduct_padVec2]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    have hpos := coneWordVec_pos (boundedWordList target)
    have hsum : (0 : ℝ) < coneWordVec (boundedWordList target) 0 +
        coneWordVec (boundedWordList target) 1 := by linarith
    exact_mod_cast hsum.ne'
  · simp only [wordIsolatorBra, ite_eq_right heq]
    rw [dotProduct_padVec2]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    intro hz
    have hreal : coneWordVec (boundedWordList (wordSiteEquiv B k site)) 1 *
        coneWordVec (boundedWordList target) 0 -
        coneWordVec (boundedWordList (wordSiteEquiv B k site)) 0 *
        coneWordVec (boundedWordList target) 1 = 0 := by
      have hz' : ((coneWordVec (boundedWordList (wordSiteEquiv B k site)) 1 *
          coneWordVec (boundedWordList target) 0 -
          coneWordVec (boundedWordList (wordSiteEquiv B k site)) 0 *
          coneWordVec (boundedWordList target) 1 : ℝ) : ℂ) = 0 := by
        push_cast; linear_combination hz
      exact Complex.ofReal_eq_zero.mp hz'
    have hcross : coneWordVec (boundedWordList (wordSiteEquiv B k site)) 0 *
        coneWordVec (boundedWordList target) 1 =
        coneWordVec (boundedWordList (wordSiteEquiv B k site)) 1 *
        coneWordVec (boundedWordList target) 0 := by linarith
    exact heq (boundedWordList_injective (coneWordVec_eq_of_cross_eq hcross))

/-! ## Subset-overlap Gram matrix `M_{A, B} = 2 ^ |A ∩ B| ≥ I` -/

/-- The subset-overlap Gram matrix `M_{A, B} = 2 ^ |A ∩ B|` on `r`-element subsets of `Fin n`. -/
def overlapGramMatrix (n r : ℕ) :
    Matrix {A : Finset (Fin n) // A.card = r} {A : Finset (Fin n) // A.card = r} ℂ :=
  fun A B ↦ (2 : ℂ) ^ (A.val ∩ B.val).card

/-- The subset-overlap Gram matrix satisfies `M - I ≥ 0` (positive semidefinite),
hence `M ≥ I`: `2 ^ |A ∩ B|` counts the common subsets of `A` and `B`, and a common subset with
`r` elements exists only for `A = B`. -/
theorem overlapGramMatrix_sub_one_posSemidef (n r : ℕ) :
    (overlapGramMatrix n r - 1).PosSemidef := by
  let inc : Matrix {A : Finset (Fin n) // A.card = r} (Finset (Fin n)) ℂ :=
    fun A S ↦ if S ⊂ A.val then 1 else 0
  have hfac : overlapGramMatrix n r - 1 = inc * incᴴ := by
    ext A B
    have hsum : (inc * incᴴ) A B =
        ((Finset.univ.filter fun S ↦ S ⊂ A.val ∧ S ⊂ B.val).card : ℂ) := by
      rw [Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Matrix.conjTranspose_apply]
      by_cases hA : S ⊂ A.val <;> by_cases hB : S ⊂ B.val <;> simp [inc, hA, hB]
    rw [hsum, Matrix.sub_apply, overlapGramMatrix, sub_eq_iff_eq_add]
    by_cases hAB : A = B
    · subst hAB
      have h : (Finset.univ.filter fun S ↦ S ⊂ A.val ∧ S ⊂ A.val) = A.val.ssubsets := by
        ext S; simp
      rw [h, Finset.ssubsets, Finset.card_erase_of_mem (Finset.mem_powerset_self _),
        Finset.card_powerset, Finset.inter_self, Matrix.one_apply_eq,
        Nat.cast_sub Nat.one_le_two_pow]
      push_cast; ring
    · have hne : A.val ≠ B.val := fun h ↦ hAB (Subtype.ext h)
      have hcard := A.property.trans B.property.symm
      have h : (Finset.univ.filter fun S ↦ S ⊂ A.val ∧ S ⊂ B.val) =
          (A.val ∩ B.val).powerset := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
          Finset.subset_inter_iff]
        refine ⟨fun h ↦ ⟨h.1.subset, h.2.subset⟩, fun h ↦ ⟨h.1.ssubset_of_ne ?_,
          h.2.ssubset_of_ne ?_⟩⟩ <;> rintro rfl
        · exact hne (Finset.eq_of_subset_of_card_le h.2 hcard.ge)
        · exact hne (Finset.eq_of_subset_of_card_le h.1 hcard.le).symm
      rw [h, Finset.card_powerset, Matrix.one_apply_ne hAB]
      push_cast; ring
  rw [hfac]
  exact Matrix.posSemidef_self_mul_conjTranspose inc

/-- The subset-overlap Gram matrix `overlapGramMatrix n r` has injective action (`ker = 0`). -/
theorem overlapGramMatrix_mulVec_injective (n r : ℕ) :
    Function.Injective (overlapGramMatrix n r).mulVec := by
  intro x y hxy
  have hsub : overlapGramMatrix n r *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  suffices h0 : x - y = 0 from sub_eq_zero.mp h0
  let v := x - y
  have hpsd := overlapGramMatrix_sub_one_posSemidef n r
  have hnonneg : 0 ≤ (star v ⬝ᵥ ((overlapGramMatrix n r - 1) *ᵥ v)).re := by
    have h := hpsd.dotProduct_mulVec_nonneg v
    exact (RCLike.nonneg_iff.mp h).1
  have hval : star v ⬝ᵥ ((overlapGramMatrix n r - 1) *ᵥ v) = -(star v ⬝ᵥ v) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hsub, zero_sub, dotProduct_neg]
  have hre : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hval, Complex.neg_re, hre] at hnonneg
  have hsum0 : ∑ i, ‖v i‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  funext i
  have hi : ‖v i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

/-! ## Endpoint projections -/

/-- Single-site diagonal rank-one projection `|a⟩⟨a|` (`a ∈ {0, 1}`) on `Fin q`. -/
def pinProj {q : ℕ} (hq : 2 ≤ q) (a : Fin 2) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.single ⟨a.val, by omega⟩ ⟨a.val, by omega⟩ 1

/-- `pinProj hq a` is an orthogonal projection factor `P = P * Pᴴ`. -/
theorem pinProj_eq_mul_conjTranspose {q : ℕ} (hq : 2 ≤ q) (a : Fin 2) :
    pinProj hq a = pinProj hq a * (pinProj hq a)ᴴ := by
  ext i j
  simp only [pinProj, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single ⟨a.val, by omega⟩]
  · by_cases hi : (⟨a.val, by omega⟩ : Fin q) = i <;>
      by_cases hj : (⟨a.val, by omega⟩ : Fin q) = j <;> simp [hi, hj]
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The rank-one orthogonal projection `|+⟩⟨+|` on the top-left `2 × 2` block of `Fin q`. -/
def pinWindowOp {q : ℕ} (hq : 2 ≤ q) : Matrix (Fin q) (Fin q) ℂ :=
  padMat2 hq (Matrix.of ![![(1 / 2 : ℂ), 1 / 2], ![1 / 2, 1 / 2]])

/-- `pinWindowOp hq` is a Hermitian orthogonal projection satisfying
`0 ≤ pinWindowOp hq ≤ 1`. -/
theorem pinWindowOp_properties {q : ℕ} (hq : 2 ≤ q) :
    (pinWindowOp hq).IsHermitian ∧
      pinWindowOp hq * pinWindowOp hq = pinWindowOp hq ∧
      (pinWindowOp hq).PosSemidef ∧
      (1 - pinWindowOp hq).PosSemidef := by
  have hherm : (pinWindowOp hq).IsHermitian := by
    change (pinWindowOp hq)ᴴ = pinWindowOp hq
    rw [pinWindowOp, padMat2_conjTranspose]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hidem : pinWindowOp hq * pinWindowOp hq = pinWindowOp hq := by
    rw [pinWindowOp, padMat2_mul]
    congr 1
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> ring
  have hpsd : (pinWindowOp hq).PosSemidef := by
    have h : pinWindowOp hq = pinWindowOp hq * (pinWindowOp hq)ᴴ := by
      rw [hherm.eq, hidem]
    rw [h]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have hle1 : (1 - pinWindowOp hq).PosSemidef := by
    have h : 1 - pinWindowOp hq = (1 - pinWindowOp hq) * (1 - pinWindowOp hq)ᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hherm.eq,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.sub_mul, Matrix.one_mul, hidem]
      abel
    rw [h]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  exact ⟨hherm, hidem, hpsd, hle1⟩

end TNLean.MPS.AreaLaw

end
