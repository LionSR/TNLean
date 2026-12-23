/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.MiddleBondOne
import Mathlib.LinearAlgebra.Matrix.PosDef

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
4. **Endpoint projections and parity words:** `pinWindowOp hq` is the rank-one orthogonal
   projection `|+⟩⟨+|` on `{0, 1} ⊆ Fin q`, and `parityWord A` forces a pin bounce at every
   transition gap `u ∈ A`.
-/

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

private def coneFactorReal (b : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![((4 * b + 2 : ℕ) : ℝ), 1], ![1, 0]]

private theorem coneMatrixReal_eq_mul_transpose (b : ℕ) :
    coneMatrixReal b = coneFactorReal b * (coneFactorReal b)ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [coneMatrixReal, coneFactorReal, Fin.sum_univ_two, sq]

/-- Every cone matrix `coneMatrixReal b` has determinant `1`. -/
theorem coneMatrixReal_det (b : ℕ) : (coneMatrixReal b).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [coneMatrixReal]
  ring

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

private def padMat2 {q : ℕ} (_hq : 2 ≤ q) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin q) (Fin q) ℂ :=
  fun i j ↦
    if hi : i.val < 2 then if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0

private def padVec2 {q : ℕ} (_hq : 2 ≤ q) (v : Fin 2 → ℂ) : Fin q → ℂ :=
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

/-- Every embedded cone matrix `coneMat hq b` is Hermitian positive semidefinite. -/
theorem coneMat_posSemidef {q : ℕ} (hq : 2 ≤ q) (b : ℕ) :
    (coneMat hq b).PosSemidef := by
  rw [coneMat_eq_factor_mul_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose _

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

private def wordSiteEquiv (B k : ℕ) : Fin (wordSiteCount B k) ≃ BoundedWord B k :=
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

private theorem two_pow_card_inter_eq_sum (n : ℕ) (A B : Finset (Fin n)) :
    ((2 : ℂ) ^ (A ∩ B).card) =
      ∑ S : Finset (Fin n),
        (if S ⊆ A then (1 : ℂ) else 0) * (if S ⊆ B then (1 : ℂ) else 0) := by
  have hterm (S : Finset (Fin n)) :
      (if S ⊆ A then (1 : ℂ) else 0) * (if S ⊆ B then (1 : ℂ) else 0) =
        if S ∈ (A ∩ B).powerset then 1 else 0 := by
    by_cases hA : S ⊆ A <;> by_cases hB : S ⊆ B <;>
      simp [hA, hB, Finset.mem_powerset]
  simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_powerset]
  push_cast
  rfl

/-- The subset-overlap Gram matrix satisfies `M - I ≥ 0` (positive semidefinite),
hence `M ≥ I`. -/
theorem overlapGramMatrix_sub_one_posSemidef (n r : ℕ) :
    (overlapGramMatrix n r - 1).PosSemidef := by
  let inc : Matrix {A : Finset (Fin n) // A.card = r} (Finset (Fin n)) ℂ :=
    fun A S ↦ if S ⊆ A.val ∧ S.card < r then 1 else 0
  have hfac : overlapGramMatrix n r - 1 = inc * incᴴ := by
    ext A B
    rw [Matrix.sub_apply, Matrix.mul_apply]
    simp_rw [Matrix.conjTranspose_apply]
    simp only [overlapGramMatrix, Matrix.one_apply, inc]
    rw [two_pow_card_inter_eq_sum]
    have hsplit :
        ∑ S : Finset (Fin n),
            (if S ⊆ A.val then (1 : ℂ) else 0) * (if S ⊆ B.val then (1 : ℂ) else 0) =
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card < r),
            (if S ⊆ A.val then (1 : ℂ) else 0) * (if S ⊆ B.val then (1 : ℂ) else 0)) +
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ¬S.card < r),
            (if S ⊆ A.val then (1 : ℂ) else 0) * (if S ⊆ B.val then (1 : ℂ) else 0)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hge :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ¬S.card < r),
            (if S ⊆ A.val then (1 : ℂ) else 0) * (if S ⊆ B.val then (1 : ℂ) else 0)) =
          if A = B then 1 else 0 := by
      by_cases hAB : A = B
      · subst hAB
        rw [ite_eq_left rfl, Finset.sum_eq_single A.val]
        · simp
        · intro S hS hSA
          have hcard : r ≤ S.card := Nat.le_of_not_lt (Finset.mem_filter.mp hS).2
          have hnot : ¬S ⊆ A.val := fun hsub ↦
            hSA (Finset.eq_of_subset_of_card_le hsub (A.property.symm ▸ hcard))
          simp [hnot]
        · intro hmem
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) hmem
      · rw [ite_eq_right hAB]
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hcard : r ≤ S.card := Nat.le_of_not_lt (Finset.mem_filter.mp hS).2
        by_cases hSA : S ⊆ A.val
        · have heqA : S = A.val := Finset.eq_of_subset_of_card_le hSA (A.property.symm ▸ hcard)
          have hnotB : ¬S ⊆ B.val := fun hSB ↦ by
            have heqB : S = B.val := Finset.eq_of_subset_of_card_le hSB (B.property.symm ▸ hcard)
            exact hAB (Subtype.ext (heqA.symm.trans heqB))
          simp [hnotB]
        · simp [hSA]
    have hlt :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card < r),
            (if S ⊆ A.val then (1 : ℂ) else 0) * (if S ⊆ B.val then (1 : ℂ) else 0)) =
          ∑ S : Finset (Fin n),
            (if S ⊆ A.val ∧ S.card < r then (1 : ℂ) else 0) *
              star (if S ⊆ B.val ∧ S.card < r then (1 : ℂ) else 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun S : Finset (Fin n) ↦ S.card < r)]
      have h0 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ¬S.card < r),
          (if S ⊆ A.val ∧ S.card < r then (1 : ℂ) else 0) *
            star (if S ⊆ B.val ∧ S.card < r then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hn : ¬S.card < r := (Finset.mem_filter.mp hS).2
        simp [hn]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hc : S.card < r := (Finset.mem_filter.mp hS).2
      by_cases hA : S ⊆ A.val <;> by_cases hB : S ⊆ B.val <;> simp [hc, hA, hB]
    rw [hsplit, hge, hlt, add_sub_cancel_right]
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

/-! ## Ping-Pong endpoint projections, parity words, and gap products -/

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

private theorem pinWindowOp_pow_entry {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (a b : Fin 2) :
    (pinWindowOp hq ^ m) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ =
      if m = 0 then (if a = b then 1 else 0) else (1 / 2 : ℂ) := by
  cases m with
  | zero =>
    simp only [pow_zero, ↓reduceIte, Matrix.one_apply, Fin.mk.injEq]
    by_cases h : a = b
    · subst h; simp
    · have hv : a.val ≠ b.val := fun hv ↦ h (Fin.ext hv)
      simp [h, hv]
  | succ m =>
    have hpow : pinWindowOp hq ^ (m + 1) = pinWindowOp hq := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, (pinWindowOp_properties hq).2.1]
    rw [hpow]
    simp only [Nat.succ_ne_zero, ↓reduceIte, pinWindowOp, padMat2, a.isLt, b.isLt, ↓reduceDIte]
    fin_cases a <;> fin_cases b <;> simp

/-- Interleaved endpoint product
`h ^ (μ 0) * P_{α 0} * h ^ (μ 1) * ⋯ * P_{α (j-1)} * h ^ (μ j)`. -/
def pinGapProduct {q j : ℕ} (hq : 2 ≤ q)
    (α : Fin j → Fin 2) (μ : Fin (j + 1) → ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  pinWindowOp hq ^ (μ 0) *
    (List.ofFn fun t : Fin j ↦ pinProj hq (α t) * pinWindowOp hq ^ (μ t.succ)).prod

private def extWord {j : ℕ} (a₀ a₁ : Fin 2) (α : Fin j → Fin 2)
    (u : Fin (j + 2)) : Fin 2 :=
  if h0 : u.val = 0 then a₀
  else if hj : u.val ≤ j then α ⟨u.val - 1, by omega⟩
  else a₁

private theorem pinGapProduct_entry {q j : ℕ} (hq : 2 ≤ q) (a₀ a₁ : Fin 2)
    (α : Fin j → Fin 2) (μ : Fin (j + 1) → ℕ) :
    pinGapProduct hq α μ ⟨a₀.val, by omega⟩ ⟨a₁.val, by omega⟩ =
      ∏ u : Fin (j + 1),
        if μ u = 0 then
          (if extWord a₀ a₁ α u.castSucc = extWord a₀ a₁ α u.succ then (1 : ℂ) else 0)
        else (1 / 2 : ℂ) := by
  induction j generalizing a₀ with
  | zero =>
    simp only [pinGapProduct, List.ofFn_zero, List.prod_nil, Matrix.mul_one]
    rw [Fin.prod_univ_one, pinWindowOp_pow_entry hq (μ 0) a₀ a₁]
    simp [extWord]
  | succ j ih =>
    have hsplit :
        pinGapProduct hq α μ =
          (pinWindowOp hq ^ (μ 0) * pinProj hq (α 0)) *
            pinGapProduct hq (fun t ↦ α t.succ) (fun u ↦ μ u.succ) := by
      simp only [pinGapProduct, List.ofFn_succ, List.prod_cons, Matrix.mul_assoc]
    rw [hsplit, Matrix.mul_apply]
    have hmul (k : Fin q) :
        (pinWindowOp hq ^ (μ 0) * pinProj hq (α 0)) ⟨a₀.val, by omega⟩ k =
          if k = ⟨(α 0).val, by omega⟩ then
            (pinWindowOp hq ^ (μ 0)) ⟨a₀.val, by omega⟩ ⟨(α 0).val, by omega⟩
          else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨(α 0).val, by omega⟩]
      · by_cases hk : k = ⟨(α 0).val, by omega⟩
        · subst hk; simp [pinProj]
        · simp [pinProj, hk, Ne.symm hk]
      · intro r _ hr; simp [pinProj, Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_eq_single ⟨(α 0).val, by omega⟩]
    · rw [hmul, ite_eq_left rfl, ih (α 0) (fun t ↦ α t.succ) (fun u ↦ μ u.succ),
        pinWindowOp_pow_entry hq (μ 0) a₀ (α 0)]
      conv_rhs => rw [Fin.prod_univ_succ]
      refine congrArg₂ (· * ·) ?_ ?_
      · simp [extWord]
      · refine Finset.prod_congr rfl fun u _ ↦ ?_
        have h1 : extWord (α 0) a₁ (fun t ↦ α t.succ) u.castSucc =
            extWord a₀ a₁ α u.succ.castSucc := by
          unfold extWord
          by_cases hu : u.val = 0
          · simp [hu]
          · have hle : u.val ≤ j := Nat.le_of_lt_succ u.isLt
            have h1' : u.val + 1 ≠ 0 := by omega
            have h2' : u.val + 1 ≤ j + 1 := by omega
            simp only [Fin.val_castSucc, Fin.val_succ, dite_eq_right hu, dite_eq_left hle,
              dite_eq_right h1', dite_eq_left h2']
            congr 1; apply Fin.ext; dsimp; omega
        have h2 : extWord (α 0) a₁ (fun t ↦ α t.succ) u.succ =
            extWord a₀ a₁ α u.succ.succ := by
          unfold extWord
          by_cases hu : u.val + 1 ≤ j
          · have h1' : u.val + 1 ≠ 0 := by omega
            have h2' : u.val + 2 ≠ 0 := by omega
            have h3' : u.val + 2 ≤ j + 1 := by omega
            simp only [Fin.val_succ, dite_eq_right h1', dite_eq_left hu,
              dite_eq_right h2', dite_eq_left h3']
            congr 1
          · have h3' : ¬u.val + 2 ≤ j + 1 := by omega
            simp [hu, h3']
        rw [h1, h2]
    · intro k _ hk; simp [hmul, hk]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Prefix-parity binary word whose transitions occur precisely at the elements of `A`. -/
def parityWord {j : ℕ} (A : Finset (Fin (j + 1))) : Fin j → Fin 2 :=
  fun t ↦ ⟨(A.filter fun u ↦ u.val ≤ t.val).card % 2, Nat.mod_lt _ (by omega)⟩

private theorem extWord_parityWord_ne_iff {j s : ℕ} (A : Finset (Fin (j + 1)))
    (hA : A.card = 2 * s) (u : Fin (j + 1)) :
    extWord 0 0 (parityWord A) u.castSucc ≠ extWord 0 0 (parityWord A) u.succ ↔ u ∈ A := by
  by_cases hu0 : u.val = 0
  · have hu : u = 0 := Fin.ext hu0
    subst hu
    by_cases hj : j = 0
    · subst hj
      have hAe : A = ∅ := by
        have hle : A.card ≤ 1 := (Finset.card_le_univ A).trans_eq (by simp)
        exact Finset.card_eq_zero.mp (by omega)
      subst hAe
      simp [extWord]
    · have hfilt : (A.filter fun v : Fin (j + 1) ↦ v.val ≤ 0) =
          if (0 : Fin (j + 1)) ∈ A then {0} else ∅ := by
        ext v
        by_cases h0 : (0 : Fin (j + 1)) ∈ A
        · rw [ite_eq_left h0]
          simp only [Finset.mem_filter, Nat.le_zero, Finset.mem_singleton, Fin.ext_iff,
            Fin.val_zero]
          exact ⟨fun h ↦ h.2, fun hv ↦ ⟨(Fin.ext hv : v = 0) ▸ h0, hv⟩⟩
        · rw [ite_eq_right h0]
          simp only [Finset.mem_filter, Nat.le_zero, Finset.notMem_empty, iff_false, not_and]
          intro hv hv0
          exact h0 ((Fin.ext hv0 : v = 0) ▸ hv)
      simp only [extWord, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, ↓reduceDIte,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, show 1 ≤ j by omega, parityWord,
        Nat.sub_self, hfilt]
      by_cases h0 : (0 : Fin (j + 1)) ∈ A <;> simp [h0]
  · by_cases huj : u.val < j
    · have hfilt :
          (A.filter fun v : Fin (j + 1) ↦ v.val ≤ u.val) =
            (if u ∈ A then insert u (A.filter fun v ↦ v.val ≤ u.val - 1)
             else A.filter fun v ↦ v.val ≤ u.val - 1) := by
        ext v
        by_cases huA : u ∈ A
        · simp only [Finset.mem_filter, ite_eq_left huA, Finset.mem_insert]
          constructor
          · intro ⟨hvA, hle⟩
            by_cases hvu : v = u
            · exact Or.inl hvu
            · have hne : v.val ≠ u.val := fun h ↦ hvu (Fin.ext h)
              exact Or.inr ⟨hvA, by omega⟩
          · rintro (rfl | ⟨hvA, hle⟩)
            · exact ⟨huA, le_rfl⟩
            · exact ⟨hvA, by omega⟩
        · simp only [Finset.mem_filter, ite_eq_right huA]
          refine and_congr_right fun hvA ↦ ⟨fun hle ↦ ?_, fun hle ↦ by omega⟩
          have hne : v.val ≠ u.val := fun h ↦ huA (Fin.ext h ▸ hvA)
          omega
      have hnotmem : u ∉ A.filter (fun v : Fin (j + 1) ↦ v.val ≤ u.val - 1) := by
        simp only [Finset.mem_filter, not_and]; intro _; omega
      have hcard :
          (A.filter fun v : Fin (j + 1) ↦ v.val ≤ u.val).card =
            (A.filter fun v : Fin (j + 1) ↦ v.val ≤ u.val - 1).card +
              if u ∈ A then 1 else 0 := by
        rw [hfilt]
        by_cases huA : u ∈ A
        · rw [ite_eq_left huA, ite_eq_left huA, Finset.card_insert_of_notMem hnotmem]
        · rw [ite_eq_right huA, ite_eq_right huA, add_zero]
      have h1 : u.val ≤ j := by omega
      have h2 : u.val + 1 ≠ 0 := by omega
      have h3 : u.val + 1 ≤ j := by omega
      simp only [extWord, Fin.val_castSucc, Fin.val_succ, dite_eq_right hu0, dite_eq_left h1,
        dite_eq_right h2, dite_eq_left h3, parityWord, Nat.add_sub_cancel, ne_eq, Fin.ext_iff]
      rw [hcard]
      by_cases huA : u ∈ A
      · simp only [huA, ↓reduceIte, iff_true]; omega
      · simp [huA]
    · have huj_eq : u.val = j := by omega
      have hu : u = Fin.last j := Fin.ext huj_eq
      subst hu
      have hj0 : j ≠ 0 := by simpa using hu0
      have hfilt :
          (A.filter fun v : Fin (j + 1) ↦ v.val ≤ j - 1) = A.erase (Fin.last j) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Fin.ext_iff, Fin.val_last]
        have hv := v.isLt
        constructor
        · rintro ⟨hvA, hle⟩; exact ⟨by omega, hvA⟩
        · rintro ⟨hne, hvA⟩; exact ⟨hvA, by omega⟩
      have hL : extWord 0 0 (parityWord A) (Fin.last j).castSucc =
          ⟨(A.erase (Fin.last j)).card % 2, Nat.mod_lt _ (by omega)⟩ := by
        simp only [extWord, Fin.val_castSucc, Fin.val_last, dite_eq_right hj0,
          dite_eq_left (le_refl j), parityWord]
        apply Fin.ext
        simp only [hfilt]
      have hR : extWord 0 0 (parityWord A) (Fin.last j).succ = 0 := by
        have h4 : ¬j + 1 ≤ j := by omega
        simp [extWord, h4]
      rw [hL, hR, ne_eq, Fin.ext_iff]
      simp only [Fin.val_zero]
      by_cases hlast : Fin.last j ∈ A
      · rw [Finset.card_erase_of_mem hlast, hA]
        have hs : 1 ≤ 2 * s := by
          have := Finset.card_pos.mpr ⟨Fin.last j, hlast⟩; omega
        simp [hlast]; omega
      · rw [Finset.erase_eq_of_notMem hlast, hA]
        simp [hlast]

/-- Missing a pin bounce at any transition gap `u ∈ A` annihilates the `(0, 0)` entry of
`pinGapProduct`. -/
theorem pinGapProduct_parityWord_eq_zero {q j s : ℕ} (hq : 2 ≤ q)
    {A : Finset (Fin (j + 1))} (hA : A.card = 2 * s) {μ : Fin (j + 1) → ℕ}
    (hmiss : ∃ u ∈ A, μ u = 0) :
    pinGapProduct hq (parityWord A) μ ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
  have h := pinGapProduct_entry hq 0 0 (parityWord A) μ
  change pinGapProduct hq (parityWord A) μ ⟨0, by omega⟩ ⟨0, by omega⟩ = _ at h
  rw [h]
  obtain ⟨u, huA, hμ⟩ := hmiss
  refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
  have hne := (extWord_parityWord_ne_iff A hA u).mpr huA
  simp [hμ, hne]

/-- Inserting a single pin bounce at each transition gap `u ∈ A` evaluates to
`(1 / 2) ^ (2 * s)`. -/
theorem pinGapProduct_parityWord_indicator {q j s : ℕ} (hq : 2 ≤ q)
    {A : Finset (Fin (j + 1))} (hA : A.card = 2 * s) :
    pinGapProduct hq (parityWord A) (fun u ↦ if u ∈ A then 1 else 0)
        ⟨0, by omega⟩ ⟨0, by omega⟩ =
      (1 / 2 : ℂ) ^ (2 * s) := by
  have h := pinGapProduct_entry hq 0 0 (parityWord A) (fun u ↦ if u ∈ A then 1 else 0)
  change pinGapProduct hq (parityWord A) _ ⟨0, by omega⟩ ⟨0, by omega⟩ = _ at h
  rw [h]
  have hterm (u : Fin (j + 1)) :
      (if (if u ∈ A then 1 else 0) = 0 then
        if extWord 0 0 (parityWord A) u.castSucc = extWord 0 0 (parityWord A) u.succ
        then (1 : ℂ) else 0
      else (1 / 2 : ℂ)) = if u ∈ A then (1 / 2 : ℂ) else 1 := by
    by_cases hu : u ∈ A
    · simp [hu]
    · have heq : extWord 0 0 (parityWord A) u.castSucc = extWord 0 0 (parityWord A) u.succ :=
        not_ne_iff.mp (mt (extWord_parityWord_ne_iff A hA u).mp hu)
      simp [hu, heq]
  simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter, hA]

end TNLean.MPS.AreaLaw

end
