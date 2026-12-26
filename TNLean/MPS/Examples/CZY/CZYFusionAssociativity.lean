/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.Examples.CZY.CZYFusion
import TNLean.MPS.FundamentalTheorem.Compression.SparseEvaluation

/-!
# Associativity of the CZY fusion maps on the physical images

**Local fix (associativity):** The printed relation of arXiv:2509.03600, Section II and
Appendix B, for every triple fails on the full virtual space. At `(0,0,0)` no complex scalar
relates the two maps. After a change of normalization the expected phase relation holds on the
images of the three-layer physical letters. This corrected statement is proved over the integers
and complexes and extends to all nonempty physical words; the scalar is `-1` exactly at
`(1,1,1)`. The source assertion, counterexample and corrected formulation are recorded in
`docs/paper-gaps/lmsvkl25_czy_associator.tex`.
-/

@[expose] public section

noncomputable section

open scoped Matrix Kronecker BigOperators

namespace CZYCompression

open MPSTensor CZXCompression

/-- Bond dimensions of the existing tensors `A₀` and `A₁`. -/
def czyDim : Fin 2 → ℕ
  | 0 => 3
  | 1 => 2

/-- The existing integer tensors of arXiv:2509.03600, Section II, main.tex lines 203–240. -/
def czyFamilyInt (a : Fin 2) : Fin 2 × Fin 2 → Matrix (Fin (czyDim a)) (Fin (czyDim a)) ℤ :=
  match a with
  | 0 => czyReducedIntTensor
  | 1 => czyIntTensor

/-- An integer normalization of the fusion maps: `F₀₀ = Y₀₀`, `F₀₁ = 2Y₀₁`,
`F₁₀ = 2Y₁₀`, and `F₁₁ = 2√2 Y₁₁`, with product bond coordinates.
The scalar associator relation holds after one physical-site contraction; see
`docs/paper-gaps/lmsvkl25_czy_associator.tex` for the correction to arXiv:2509.03600,
Section II, main.tex lines 283–294. -/
def czyFusionInt (a b : Fin 2) :
    Matrix (Fin (czyDim (a + b))) (Fin (czyDim a) × Fin (czyDim b)) ℤ :=
  match a, b with
  | 0, 0 => czyY00Int.submatrix id finProdFinEquiv
  | 0, 1 => (2 • czyY01Int).submatrix id finProdFinEquiv
  | 1, 0 => (2 • czyY10Int).submatrix id finProdFinEquiv
  | 1, 1 => (2 • czyY11Int).submatrix id finProdFinEquiv

/-- The three-layer tensor with bond order `((a,b),c)`. -/
def czyTripleInt (a b c i k : Fin 2) :
    Matrix ((Fin (czyDim a) × Fin (czyDim b)) × Fin (czyDim c))
      ((Fin (czyDim a) × Fin (czyDim b)) × Fin (czyDim c)) ℤ :=
  ∑ j : Fin 2, ∑ l : Fin 2,
    (czyFamilyInt a (i, j) ⊗ₖ czyFamilyInt b (j, l)) ⊗ₖ czyFamilyInt c (l, k)

/-- The left fusion `Fₐ₊ᵦ,𝒸 (Fₐ,ᵦ ⊗ I𝒸)` in the product bond coordinates. -/
def czyLeftInt (a b c : Fin 2) :
    Matrix (Fin (czyDim (a + b + c)))
      ((Fin (czyDim a) × Fin (czyDim b)) × Fin (czyDim c)) ℤ :=
  czyFusionInt (a + b) c * (czyFusionInt a b ⊗ₖ (1 : Matrix (Fin (czyDim c)) _ ℤ))

/-- The right fusion `Fₐ,ᵦ₊𝒸 (Iₐ ⊗ Fᵦ,𝒸)`, with both bond orders identified. -/
def czyRightInt (a b c : Fin 2) :
    Matrix (Fin (czyDim (a + b + c)))
      ((Fin (czyDim a) × Fin (czyDim b)) × Fin (czyDim c)) ℤ :=
  (czyFusionInt a (b + c) * ((1 : Matrix (Fin (czyDim a)) _ ℤ) ⊗ₖ czyFusionInt b c)).submatrix
    (Fin.cast (congrArg czyDim (add_assoc a b c))) (fun x => (x.1.1, x.1.2, x.2))

/-- The fusion maps intertwine the stacked product of two tensors with the fused tensor. -/
private theorem czyFusionInt_mul (a b i k : Fin 2) :
    czyFusionInt a b * ∑ j, czyFamilyInt a (i, j) ⊗ₖ czyFamilyInt b (j, k) =
      czyFamilyInt (a + b) (i, k) * czyFusionInt a b := by
  revert a b i k
  decide_sparse [czyFusionInt, Matrix.mul_eq_sum_sparseMulEntry]

private theorem czyLeftInt_mul (a b c i k : Fin 2) :
    czyLeftInt a b c * czyTripleInt a b c i k =
      czyFamilyInt (a + b + c) (i, k) * czyLeftInt a b c := by
  have hT : czyTripleInt a b c i k = ∑ l,
      (∑ j, czyFamilyInt a (i, j) ⊗ₖ czyFamilyInt b (j, l)) ⊗ₖ czyFamilyInt c (l, k) := by
    rw [czyTripleInt, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by simp only [Fin.sum_univ_two, Matrix.add_kronecker]
  have hF : (czyFusionInt a b ⊗ₖ (1 : Matrix (Fin (czyDim c)) _ ℤ)) * czyTripleInt a b c i k =
      (∑ l, czyFamilyInt (a + b) (i, l) ⊗ₖ czyFamilyInt c (l, k)) *
        (czyFusionInt a b ⊗ₖ 1) := by
    rw [hT, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, czyFusionInt_mul,
        Matrix.one_mul, Matrix.mul_one]
  rw [czyLeftInt, Matrix.mul_assoc, hF, ← Matrix.mul_assoc, czyFusionInt_mul, Matrix.mul_assoc]

private theorem czyRightInt_mul (a b c i k : Fin 2) :
    czyRightInt a b c * czyTripleInt a b c i k =
      czyFamilyInt (a + b + c) (i, k) * czyRightInt a b c := by
  let σ := Equiv.prodAssoc (Fin (czyDim a)) (Fin (czyDim b)) (Fin (czyDim c))
  let T := ∑ j, czyFamilyInt a (i, j) ⊗ₖ
    (∑ l, czyFamilyInt b (j, l) ⊗ₖ czyFamilyInt c (l, k))
  let G : Matrix (Fin (czyDim a) × Fin (czyDim (b + c)))
      (Fin (czyDim a) × Fin (czyDim b) × Fin (czyDim c)) ℤ :=
    (1 : Matrix (Fin (czyDim a)) (Fin (czyDim a)) ℤ) ⊗ₖ czyFusionInt b c
  have hT : czyTripleInt a b c i k = T.submatrix σ σ := by
    ext x y
    simp only [T, czyTripleInt, Matrix.submatrix_apply, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
  have hF : czyFusionInt a (b + c) * G * T =
      czyFamilyInt (a + (b + c)) (i, k) * (czyFusionInt a (b + c) * G) := by
    have h1 : G * T = (∑ j, czyFamilyInt a (i, j) ⊗ₖ czyFamilyInt (b + c) (j, k)) * G := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, czyFusionInt_mul,
          Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, czyFusionInt_mul, Matrix.mul_assoc]
  have hcast : ∀ {p q : Fin 2} (h : p = q) {β β' : Type} (M : Matrix (Fin (czyDim q)) β ℤ)
      (τ : β' → β), (czyFamilyInt q (i, k) * M).submatrix (Fin.cast (congrArg czyDim h)) τ =
        czyFamilyInt p (i, k) * M.submatrix (Fin.cast (congrArg czyDim h)) τ := by
    rintro p _ rfl β β' M τ
    rfl
  rw [hT]
  have hF' := congrArg
    (fun M => M.submatrix (Fin.cast (congrArg czyDim (add_assoc a b c))) σ) hF
  exact (Matrix.submatrix_mul_equiv (czyFusionInt a (b + c) * G) T _ σ σ).trans
    (hF'.trans (hcast (add_assoc a b c) _ σ))

/-- The first column of every letter of `A₀` vanishes. -/
private theorem czyFamilyInt_apply_eq_zero (q i k : Fin 2) (r s : Fin (czyDim q)) :
    czyFamilyInt q (i, k) r s = 0 ∨ q = 1 ∨ (s : ℕ) ≠ 0 := by
  have h : ∀ (i k : Fin 2) (r : Fin 3), czyReducedIntTensor (i, k) r 0 = 0 := by decide
  match q, r, s with
  | 0, r, ⟨0, _⟩ => exact Or.inl (h i k r)
  | 0, _, ⟨n + 1, _⟩ => exact Or.inr (Or.inr n.succ_ne_zero)
  | 1, _, _ => exact Or.inr (Or.inl rfl)

/-- The two fusions of three tensors agree up to the phase on the rows which the letters see. -/
private theorem czyLeftInt_apply : ∀ (a b c : Fin 2) (s : Fin (czyDim (a + b + c)))
    (x : (Fin (czyDim a) × Fin (czyDim b)) × Fin (czyDim c)), a + b + c = 1 ∨ (s : ℕ) ≠ 0 →
    czyLeftInt a b c s x =
      (if a = 1 ∧ b = 1 ∧ c = 1 then (-1 : ℤ) else 1) * czyRightInt a b c s x := by
  decide_sparse [czyLeftInt, czyRightInt, czyFusionInt, Matrix.mul_eq_sum_sparseMulEntry]

/-- The normalized fusion maps have phase `-1` exactly at the nontrivial triple
after contraction with a physical letter. This is the restricted correction to
arXiv:2509.03600, Section II, main.tex lines 283–294, described in
`docs/paper-gaps/lmsvkl25_czy_associator.tex`. -/
theorem czyFusion_supported_associativity_int (a b c i k : Fin 2) :
    czyLeftInt a b c * czyTripleInt a b c i k =
      (if a = 1 ∧ b = 1 ∧ c = 1 then (-1 : ℤ) else 1) •
        (czyRightInt a b c * czyTripleInt a b c i k) := by
  rw [czyLeftInt_mul, czyRightInt_mul, ← Matrix.mul_smul]
  ext r x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases czyFamilyInt_apply_eq_zero (a + b + c) i k r s with h | h
  · rw [h, zero_mul, zero_mul]
  · rw [czyLeftInt_apply a b c s x h, Matrix.smul_apply, smul_eq_mul]

/-- Complex form of the normalized associator relation on one physical-site image.
This is the corrected formulation documented in
`docs/paper-gaps/lmsvkl25_czy_associator.tex`. -/
theorem czyFusion_supported_associativity (a b c i k : Fin 2) :
    complexOfInt (czyLeftInt a b c) * complexOfInt (czyTripleInt a b c i k) =
      (if a = 1 ∧ b = 1 ∧ c = 1 then (-1 : ℂ) else 1) •
        (complexOfInt (czyRightInt a b c) * complexOfInt (czyTripleInt a b c i k)) := by
  have h := congrArg complexOfInt (czyFusion_supported_associativity_int a b c i k)
  split_ifs at h ⊢ <;>
    simpa only [complexOfInt_zsmul, complexOfInt_mul, Int.cast_neg, Int.cast_one] using h

/-- The corrected scalar relation holds after contraction with every nonempty physical
word. Thus it holds on the sum of their image subspaces; see
`docs/paper-gaps/lmsvkl25_czy_associator.tex`. -/
theorem czyFusion_supported_associativity_word (a b c : Fin 2) (w : List (Fin 2 × Fin 2))
    (hw : w ≠ []) :
    complexOfInt (czyLeftInt a b c) *
      (w.map fun p => complexOfInt (czyTripleInt a b c p.1 p.2)).prod =
    (if a = 1 ∧ b = 1 ∧ c = 1 then (-1 : ℂ) else 1) •
      (complexOfInt (czyRightInt a b c) *
      (w.map fun p => complexOfInt (czyTripleInt a b c p.1 p.2)).prod) := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons p w =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc, czyFusion_supported_associativity,
      Matrix.smul_mul, Matrix.mul_assoc]

end CZYCompression
