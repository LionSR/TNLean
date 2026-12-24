/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.BoundaryTransport
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TNLean.MPS.Tensor.Gauge.JointOneSiteSpan
import TNLean.Tactic.MatrixReciprocalSmul
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Block-scalar physical Gram and action multiplicity Gram matrices

Develops the blockwise physical-Gram predicate `IsBlockScalarPhysicalGram` and the action
multiplicity Gram matrix `blockActionGramMatrix` without assuming equal block bond dimensions
(`D x = D y`) or pre-isometric action intertwiners (`V = Wᴴ`):

* `IsBlockScalarPhysicalGram`: blockwise positive scalar physical Gram condition
  `∑ i, star (A x i a b) * A y i u v = δ_{x,y} δ_{a,u} δ_{b,v} γ x` with `γ x > 0`, together with
  automatic one-site simultaneous spanning (`wordTupleSpanTop_one`), block injectivity/normality,
  and alphabet positivity (`alphabet_pos`).
* `blockActionGramMatrix`: multiplicity Gram matrix
  `G_{x,y}(μ, ν) = (D y)⁻¹ Tr((W x y μ)ᴴ * W x y ν)`.
* `actionGram_and_complete_of_blockScalarGram`: without assuming isometric action maps, derives
  `γ y * D y = γ x * D x` on nonempty transitions, positive definiteness of `blockActionGramMatrix`,
  block orthogonality `(W x y μ₁)ᴴ * W x y μ₂ = G_{x,y}(μ₁, μ₂) • 1` and
  `(W x y₁ μ₁)ᴴ * W x y₂ μ₂ = 0` (`y₁ ≠ y₂`), the explicit inversion formula
  `V x y μ = ∑ ν, G_{x,y}⁻¹ μ ν • (W x y ν)ᴴ`, and action completeness
  `∑ y, ∑ μ, W x y μ * V x y μ = 1`.
* `fusion_complete_of_unitary`: automatic fusion completeness
  `∑ c, ∑ μ, WF a b c μ * VF a b c μ = 1` from column-unitary MPOs and isometric fusion maps.

## References
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 (`REsubmission.tex`,
  lines 1600--1631 and 1708--1724).
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker ComplexOrder
open MPTensor
open MPOTensor (actTensor mulTensor)

noncomputable section

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section BlockScalarGram

variable {d s χ : ℕ} {D : Fin s → ℕ} {M : Fin s → Fin s → ℕ}

/-- Block-scalar physical Gram condition for a multi-block MPS family `A`: each block `x` has a
positive real physical Gram constant `γ x > 0` and distinct blocks have orthogonal physical matrix
elements `∑ i, star (A x i a b) * A y i u v = δ_{x,y} δ_{a,u} δ_{b,v} γ x`.
Source: Garre-Rubio--Lootens--Molnár, `arXiv:2203.12563v3`, Section 5. -/
def IsBlockScalarPhysicalGram {d s : ℕ} {D : Fin s → ℕ}
    (A : ∀ x : Fin s, MPSTensor d (D x)) (γ : Fin s → ℝ) : Prop :=
  (∀ x, 0 < γ x) ∧
  ∀ (x y : Fin s) (a b : Fin (D x)) (u v : Fin (D y)),
    ∑ i : Fin d, star (A x i a b) * A y i u v =
      if h : x = y then if h ▸ a = u ∧ h ▸ b = v then (γ x : ℂ) else 0 else 0

/-- A block-scalar physical Gram family spans `∏ x, Matrix (Fin (D x)) (Fin (D x)) ℂ`
at length 1. -/
theorem IsBlockScalarPhysicalGram.wordTupleSpanTop_one {A : ∀ x : Fin s, MPSTensor d (D x)}
    {γ : Fin s → ℝ} (hGram : IsBlockScalarPhysicalGram A γ) :
    MPSTensor.WordTupleSpanTop A 1 := by
  rw [MPSTensor.wordTupleSpanTop_one_iff]
  refine top_unique fun X _ ↦ ?_
  have hmem (x : Fin s) (a b : Fin (D x)) :
      Pi.single x (Matrix.single a b (1 : ℂ)) ∈
        Submodule.span ℂ (Set.range fun i : Fin d ↦ fun y ↦ A y i) := by
    have hsum : ∑ i : Fin d, ((γ x : ℂ)⁻¹ * star (A x i a b)) • (fun y ↦ A y i) =
        Pi.single x (Matrix.single a b (1 : ℂ)) := by
      funext y; ext u v
      rw [Finset.sum_apply, Matrix.sum_apply]
      simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
        hGram.2 x y a b u v]
      have hγ : (γ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hGram.1 x).ne'
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceDIte, Pi.single_eq_same, Matrix.single_apply, mul_ite, mul_zero,
          inv_mul_cancel₀ hγ]
      · simp [hxy]
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hX : X = ∑ x : Fin s, ∑ a : Fin (D x), ∑ b : Fin (D x),
      X x a b • Pi.single x (Matrix.single a b (1 : ℂ)) := by
    funext y; ext u v
    simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single y (fun x hxy ↦ by simp [Pi.single_eq_of_ne (Ne.symm hxy)])]
    simp only [Pi.single_eq_same, Matrix.single_apply]
    rw [Fintype.sum_eq_single u (fun a hau ↦ by simp [hau]),
      Fintype.sum_eq_single v (fun b hbv ↦ by simp [hbv])]
    simp
  rw [hX]
  exact Submodule.sum_mem _ fun x _ ↦ Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
    Submodule.smul_mem _ _ (hmem x a b)

/-- Each block of a `IsBlockScalarPhysicalGram` family is one-site injective. -/
theorem IsBlockScalarPhysicalGram.isInjective {A : ∀ x : Fin s, MPSTensor d (D x)}
    {γ : Fin s → ℝ} (hGram : IsBlockScalarPhysicalGram A γ) (x : Fin s) :
    Kraus.IsInjective (A x) := by
  refine top_unique fun X _ ↦ ?_
  have hmem (a b : Fin (D x)) :
      Matrix.single a b (1 : ℂ) ∈ Submodule.span ℂ (Set.range (A x)) := by
    have hsum : ∑ i : Fin d, ((γ x : ℂ)⁻¹ * star (A x i a b)) • A x i =
        Matrix.single a b (1 : ℂ) := by
      ext u v
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
        hGram.2 x x a b u v, ↓reduceDIte, Matrix.single_apply, mul_ite, mul_zero,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hGram.1 x).ne')]
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hX : X = ∑ a, ∑ b, X a b • Matrix.single a b (1 : ℂ) := by
    ext u v
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single u (fun a hau ↦ by simp [hau]),
      Fintype.sum_eq_single v (fun b hbv ↦ by simp [hbv])]
    simp
  rw [hX]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
    Submodule.smul_mem _ _ (hmem a b)

/-- Each block of a `IsBlockScalarPhysicalGram` family is normal. -/
theorem IsBlockScalarPhysicalGram.isNormal {A : ∀ x : Fin s, MPSTensor d (D x)}
    {γ : Fin s → ℝ} (hGram : IsBlockScalarPhysicalGram A γ) (x : Fin s) :
    Kraus.IsNormal (A x) :=
  (hGram.isInjective x).isNormal

/-- Positivity of the physical alphabet dimension `d` from `IsBlockScalarPhysicalGram` on any
positive-bond block. -/
theorem IsBlockScalarPhysicalGram.alphabet_pos {A : ∀ x : Fin s, MPSTensor d (D x)}
    {γ : Fin s → ℝ} (hGram : IsBlockScalarPhysicalGram A γ) (x : Fin s) (hDx : 0 < D x) :
    0 < d := by
  by_contra hd; have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd; subst hd0
  have h := hGram.2 x x ⟨0, hDx⟩ ⟨0, hDx⟩ ⟨0, hDx⟩ ⟨0, hDx⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, ↓reduceDIte, and_self, ↓reduceIte] at h
  exact Complex.ofReal_ne_zero.mpr (hGram.1 x).ne' h.symm

/-- Multiplicity Gram matrix `G_{x,y}(μ, ν) = (D y)⁻¹ Tr((W x y μ)ᴴ * W x y ν)` of block-action
synthesis maps. Source: GLM23, Section 5. -/
def blockActionGramMatrix {s χ : ℕ} {D : Fin s → ℕ} {M : Fin s → Fin s → ℕ}
    (W : ∀ x y, Fin (M x y) → Matrix (Fin (χ * D x)) (Fin (D y)) ℂ) (x y : Fin s) :
    Matrix (Fin (M x y)) (Fin (M x y)) ℂ :=
  fun μ ν ↦ (D y : ℂ)⁻¹ * Matrix.trace ((W x y μ)ᴴ * W x y ν)

private theorem blockScalarGram_conj_mul_same {A : ∀ x : Fin s, MPSTensor d (D x)}
    {γ : Fin s → ℝ} (hGram : IsBlockScalarPhysicalGram A γ) (y : Fin s)
    (B : Matrix (Fin (D y)) (Fin (D y)) ℂ) :
    (∑ i : Fin d, (A y i)ᴴ * B * A y i) = ((γ y : ℂ) * Matrix.trace B) • 1 := by
  ext a b; rw [Matrix.sum_apply]
  have hterm (i : Fin d) : ((A y i)ᴴ * B * A y i) a b =
      ∑ r : Fin (D y), ∑ t : Fin (D y), B r t * (star (A y i r a) * A y i t b) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  have h1 : (∑ r, ∑ i : Fin d, ∑ t, B r t * (star (A y i r a) * A y i t b)) =
      ∑ r, ∑ t, B r t * (∑ i : Fin d, star (A y i r a) * A y i t b) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
  rw [h1]
  simp only [hGram.2 y y, ↓reduceDIte, mul_ite, mul_zero, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag, Finset.mul_sum]
  by_cases hab : a = b
  · subst hab; simp only [and_true, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ, mul_one]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · simp [hab]

private theorem blockScalarGram_conj_mul_ne {A : ∀ x : Fin s, MPSTensor d (D x)}
    {γ : Fin s → ℝ} (hGram : IsBlockScalarPhysicalGram A γ) {y₁ y₂ : Fin s} (hy : y₁ ≠ y₂)
    (B : Matrix (Fin (D y₁)) (Fin (D y₂)) ℂ) :
    (∑ i : Fin d, (A y₁ i)ᴴ * B * A y₂ i) = 0 := by
  ext a b; rw [Matrix.sum_apply, Matrix.zero_apply]
  have hterm (i : Fin d) : ((A y₁ i)ᴴ * B * A y₂ i) a b =
      ∑ r : Fin (D y₁), ∑ t : Fin (D y₂), B r t * (star (A y₁ i r a) * A y₂ i t b) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_comm.trans <| Finset.sum_eq_zero fun t _ ↦ ?_
  rw [← Finset.mul_sum, hGram.2 y₁ y₂ r a t b, dite_eq_right hy, mul_zero]

private theorem actTensor_gram_eq_smul_one {A : ∀ x : Fin s, MPSTensor d (D x)}
    {γ : Fin s → ℝ} (hGram : IsBlockScalarPhysicalGram A γ) {O : MPOTensor d χ}
    (hO_col : ∀ i j, ∑ k, (O (k, i))ᴴ * O (k, j) = if i = j then 1 else 0) (x : Fin s) :
    (∑ i : Fin d, (actTensor O (A x) i)ᴴ * actTensor O (A x) i) =
      (((γ x * (D x : ℝ) : ℝ) : ℂ)) • 1 := by
  ext p q
  obtain ⟨⟨α, a⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨β, b⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [Matrix.sum_apply]
  have hact (i : Fin d) (γ' : Fin χ) (c : Fin (D x)) (u : Fin χ) (v : Fin (D x)) :
      actTensor O (A x) i (finProdFinEquiv (γ', c)) (finProdFinEquiv (u, v)) =
        ∑ k : Fin d, O (i, k) γ' u * A x k c v := by
    simp [actTensor, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  have hstep (i : Fin d) :
      ((actTensor O (A x) i)ᴴ * actTensor O (A x) i)
          (finProdFinEquiv (α, a)) (finProdFinEquiv (β, b)) =
        ∑ k₁ : Fin d, ∑ k₂ : Fin d,
          ((O (i, k₁))ᴴ * O (i, k₂)) α β * (∑ c : Fin (D x), star (A x k₁ c a) * A x k₂ c b) := by
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [Matrix.conjTranspose_apply, hact, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap (c : Fin (D x)) :
        (∑ γ' : Fin χ, ∑ k₁ : Fin d, ∑ k₂ : Fin d,
            star (O (i, k₁) γ' α) * star (A x k₁ c a) * (O (i, k₂) γ' β * A x k₂ c b)) =
          ∑ k₁ : Fin d, ∑ k₂ : Fin d,
            ((O (i, k₁))ᴴ * O (i, k₂)) α β * (star (A x k₁ c a) * A x k₂ c b) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.conjTranspose_apply]; ring
    simp_rw [hswap]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
  simp_rw [hstep]; rw [Finset.sum_comm]
  have h2 : (∑ k₁, ∑ i : Fin d, ∑ k₂, ((O (i, k₁))ᴴ * O (i, k₂)) α β *
        (∑ c : Fin (D x), star (A x k₁ c a) * A x k₂ c b)) =
      ∑ k₁, ∑ k₂, ((∑ i : Fin d, (O (i, k₁))ᴴ * O (i, k₂)) α β) *
        (∑ c : Fin (D x), star (A x k₁ c a) * A x k₂ c b) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, Matrix.sum_apply]
  rw [h2]; simp_rw [hO_col]
  have hcol : (∑ k₁ : Fin d, ∑ k₂ : Fin d,
        ((if k₁ = k₂ then (1 : Matrix (Fin χ) (Fin χ) ℂ) else 0) α β) *
          (∑ c : Fin (D x), star (A x k₁ c a) * A x k₂ c b)) =
      (if α = β then (1 : ℂ) else 0) *
        ∑ c : Fin (D x), ∑ k : Fin d, star (A x k c a) * A x k c b := by
    have hk (k₁ : Fin d) :
        (∑ k₂ : Fin d, ((if k₁ = k₂ then (1 : Matrix (Fin χ) (Fin χ) ℂ) else 0) α β) *
            (∑ c : Fin (D x), star (A x k₁ c a) * A x k₂ c b)) =
          (if α = β then (1 : ℂ) else 0) * ∑ c : Fin (D x), star (A x k₁ c a) * A x k₁ c b := by
      rw [Fintype.sum_eq_single k₁ (fun _ hne ↦ by simp [Ne.symm hne])]
      simp [Matrix.one_apply]
    simp_rw [hk, ← Finset.mul_sum]; exact congrArg _ Finset.sum_comm
  rw [hcol]
  simp only [hGram.2 x x, ↓reduceDIte, true_and, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Matrix.smul_apply, Matrix.one_apply,
    finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  by_cases hαβ : α = β <;> by_cases hab : a = b <;> simp [hαβ, hab, mul_comm]

private theorem blockActionGramMatrix_isHermitian
    (W : ∀ x y, Fin (M x y) → Matrix (Fin (χ * D x)) (Fin (D y)) ℂ) (x y : Fin s) :
    (blockActionGramMatrix W x y).IsHermitian := by
  ext μ ν
  simp only [Matrix.conjTranspose_apply, blockActionGramMatrix]
  rw [star_mul', star_inv₀, star_natCast, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_comm]

/-- A nonzero complex matrix has positive Hilbert--Schmidt norm. -/
private theorem re_trace_conjTranspose_mul_self_pos {m n : Type*} [Fintype m] [Fintype n]
    {N : Matrix m n ℂ} (hN : N ≠ 0) : 0 < (Matrix.trace (Nᴴ * N)).re := by
  have hre : (Matrix.trace (Nᴴ * N)).re = ∑ u : n, ∑ p : m, ‖N p u‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [hre]
  obtain ⟨p, u, hpu⟩ : ∃ p u, N p u ≠ 0 := by
    by_contra h; push Not at h; exact hN (Matrix.ext fun p u ↦ h p u)
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hpu))
    ((Finset.single_le_sum (fun p' _ ↦ sq_nonneg ‖N p' u‖) (Finset.mem_univ p)).trans
      (Finset.single_le_sum (f := fun u' ↦ ∑ p' : m, ‖N p' u'‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ u)))

/-- **Action Gram positive definiteness, inversion, and completeness without isometric actions.**
From positive bond dimensions, `IsBlockScalarPhysicalGram A γ`, column-unitary `O`, and exact
biorthogonal action decompositions `(V, W)`, derives:
1. `γ y * D y = γ x * D x` whenever `0 < M x y`;
2. `(blockActionGramMatrix W x y).PosDef` for all `x, y`;
3. `(W x y μ₁)ᴴ * W x y μ₂ = (blockActionGramMatrix W x y μ₁ μ₂) • 1`, and
   `(W x y₁ μ₁)ᴴ * W x y₂ μ₂ = 0` for `y₁ ≠ y₂`;
4. `V x y μ = ∑ ν, (blockActionGramMatrix W x y)⁻¹ μ ν • (W x y ν)ᴴ`;
5. Action completeness `∑ y, ∑ μ, W x y μ * V x y μ = 1`.
Source: GLM23, Section 5. -/
theorem actionGram_and_complete_of_blockScalarGram
    (hD : ∀ x, 0 < D x) {A : ∀ x : Fin s, MPSTensor d (D x)} {γ : Fin s → ℝ}
    (hGram : IsBlockScalarPhysicalGram A γ) {O : MPOTensor d χ}
    (hO_col : ∀ i j, ∑ k, (O (k, i))ᴴ * O (k, j) = if i = j then 1 else 0)
    {V : ∀ x y, Fin (M x y) → Matrix (Fin (D y)) (Fin (χ * D x)) ℂ}
    {W : ∀ x y, Fin (M x y) → Matrix (Fin (χ * D x)) (Fin (D y)) ℂ}
    (hA : ∀ x, IsBiorthogonalDecomposition (actTensor O (A x))
      (fun q : (y : Fin s) × Fin (M x y) ↦ A q.1)
      (fun q ↦ V x q.1 q.2) (fun q ↦ W x q.1 q.2)) :
    (∀ x y, 0 < M x y → γ y * (D y : ℝ) = γ x * (D x : ℝ)) ∧
    (∀ x y, (blockActionGramMatrix W x y).PosDef) ∧
    (∀ x y μ₁ μ₂, (W x y μ₁)ᴴ * W x y μ₂ = (blockActionGramMatrix W x y μ₁ μ₂) • 1) ∧
    (∀ x y₁ y₂ μ₁ μ₂, y₁ ≠ y₂ → (W x y₁ μ₁)ᴴ * W x y₂ μ₂ = 0) ∧
    (∀ x y μ, V x y μ = ∑ ν, (blockActionGramMatrix W x y)⁻¹ μ ν • (W x y ν)ᴴ) ∧
    (∀ x, ∑ y, ∑ μ, W x y μ * V x y μ = 1) := by
  let G := blockActionGramMatrix W
  have hγD_ne (x : Fin s) : ((γ x * (D x : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (hGram.1 x) (Nat.cast_pos.mpr (hD x))).ne'
  have hMaster (x : Fin s) :
      ((γ x * (D x : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin (χ * D x)) (Fin (χ * D x)) ℂ) =
        ∑ y : Fin s, ∑ μ₁ : Fin (M x y), ∑ μ₂ : Fin (M x y),
          (((γ y * (D y : ℝ) : ℝ) : ℂ) * G x y μ₁ μ₂) • ((V x y μ₁)ᴴ * V x y μ₂) := by
    rw [← actTensor_gram_eq_smul_one hGram hO_col x]
    have hletter (i : Fin d) :
        (actTensor O (A x) i)ᴴ * actTensor O (A x) i =
          ∑ y₁ : Fin s, ∑ μ₁ : Fin (M x y₁), ∑ y₂ : Fin s, ∑ μ₂ : Fin (M x y₂),
            (V x y₁ μ₁)ᴴ * ((A y₁ i)ᴴ * ((W x y₁ μ₁)ᴴ * W x y₂ μ₂) * A y₂ i) * V x y₂ μ₂ := by
      rw [(hA x).letter i, Matrix.conjTranspose_sum, Fintype.sum_sigma, Fintype.sum_sigma,
        Matrix.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_; rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun μ₁ _ ↦ ?_; rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ ↦ ?_; rw [Matrix.mul_sum]
      exact Finset.sum_congr rfl fun μ₂ _ ↦ by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [hletter]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ₁ _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_eq_single y₁]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ₂ _ ↦ ?_
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, blockScalarGram_conj_mul_same hGram y₁]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      congr 1
      have hDy : (D y₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hD y₁).ne'
      simp only [G, blockActionGramMatrix, Complex.ofReal_mul, Complex.ofReal_natCast]
      field_simp [hDy]
    · intro y₂ _ hy₂
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun μ₂ _ ↦ ?_
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, blockScalarGram_conj_mul_ne hGram (Ne.symm hy₂),
        Matrix.mul_zero, Matrix.zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hSandSame (x y : Fin s) (ν₁ ν₂ : Fin (M x y)) :
      ((γ x * (D x : ℝ) : ℝ) : ℂ) • ((W x y ν₁)ᴴ * W x y ν₂) =
        (((γ y * (D y : ℝ) : ℝ) : ℂ) * G x y ν₁ ν₂) • 1 := by
    have hmul := congrArg (fun Z ↦ (W x y ν₁)ᴴ * Z * W x y ν₂) (hMaster x)
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_sum,
      Matrix.sum_mul] at hmul
    rw [hmul, Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single ν₁]
      · rw [Finset.sum_eq_single ν₂]
        · rw [← Matrix.mul_assoc (W x y ν₁)ᴴ, ← Matrix.conjTranspose_mul, (hA x).retract ⟨y, ν₁⟩,
            Matrix.conjTranspose_one, Matrix.one_mul, (hA x).retract ⟨y, ν₂⟩]
        · intro μ₂ _ hμ₂
          simp only [Matrix.mul_assoc]
          rw [(hA x).orthogonal ⟨y, μ₂⟩ ⟨y, ν₂⟩ (fun hq ↦ hμ₂ (by simpa using hq)),
            Matrix.mul_zero, Matrix.mul_zero, smul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro μ₁ _ hμ₁; refine Finset.sum_eq_zero fun _ _ ↦ ?_
        rw [← Matrix.mul_assoc (W x y ν₁)ᴴ, ← Matrix.conjTranspose_mul,
          (hA x).orthogonal ⟨y, μ₁⟩ ⟨y, ν₁⟩ (fun hq ↦ hμ₁ (by simpa using hq)),
          Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro y' _ hy'; refine Finset.sum_eq_zero fun μ₁ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
      rw [← Matrix.mul_assoc (W x y ν₁)ᴴ, ← Matrix.conjTranspose_mul,
        (hA x).orthogonal ⟨y', μ₁⟩ ⟨y, ν₁⟩ (fun hq ↦ hy' (congrArg Sigma.fst hq)),
        Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hSandNe (x y₁ y₂ : Fin s) (ν₁ : Fin (M x y₁)) (ν₂ : Fin (M x y₂)) (hy : y₁ ≠ y₂) :
      (W x y₁ ν₁)ᴴ * W x y₂ ν₂ = 0 := by
    have hmul := congrArg (fun Z ↦ (W x y₁ ν₁)ᴴ * Z * W x y₂ ν₂) (hMaster x)
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_sum,
      Matrix.sum_mul] at hmul
    have h0 : ((γ x * (D x : ℝ) : ℝ) : ℂ) • ((W x y₁ ν₁)ᴴ * W x y₂ ν₂) = 0 := by
      rw [hmul]; refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun μ₁ _ ↦
        Finset.sum_eq_zero fun μ₂ _ ↦ ?_
      by_cases hy1 : y = y₁
      · subst hy1; simp only [Matrix.mul_assoc]
        rw [(hA x).orthogonal ⟨y, μ₂⟩ ⟨y₂, ν₂⟩ (fun hq ↦ hy (congrArg Sigma.fst hq)),
          Matrix.mul_zero, Matrix.mul_zero, smul_zero]
      · rw [← Matrix.mul_assoc (W x y₁ ν₁)ᴴ, ← Matrix.conjTranspose_mul,
          (hA x).orthogonal ⟨y, μ₁⟩ ⟨y₁, ν₁⟩ (fun hq ↦ hy1 (congrArg Sigma.fst hq)),
          Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
    exact smul_right_injective _ (hγD_ne x) (by simpa using h0)
  have hProd (x y : Fin s) (hM : 0 < M x y) : γ y * (D y : ℝ) = γ x * (D x : ℝ) := by
    let ν : Fin (M x y) := ⟨0, hM⟩
    have htr := congrArg Matrix.trace (hSandSame x y ν ν)
    simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
    have htr_pos : 0 < (Matrix.trace ((W x y ν)ᴴ * W x y ν)).re := by
      refine re_trace_conjTranspose_mul_self_pos fun h0 ↦ ?_
      have h1 := congrFun (congrFun ((hA x).retract ⟨y, ν⟩) ⟨0, hD y⟩) ⟨0, hD y⟩
      simp [h0] at h1
    have hGtr : G x y ν ν * (D y : ℂ) = Matrix.trace ((W x y ν)ᴴ * W x y ν) := by
      simp only [G, blockActionGramMatrix]; field_simp [Nat.cast_ne_zero.mpr (hD y).ne']
    rw [mul_assoc, hGtr] at htr
    have htr_ne : Matrix.trace ((W x y ν)ᴴ * W x y ν) ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_re] at htr_pos; exact lt_irrefl 0 htr_pos
    exact Complex.ofReal_injective (mul_right_cancel₀ htr_ne htr.symm)
  have hGramSame (x y : Fin s) (μ₁ μ₂ : Fin (M x y)) :
      (W x y μ₁)ᴴ * W x y μ₂ = G x y μ₁ μ₂ • 1 := by
    have hs := hSandSame x y μ₁ μ₂
    rw [hProd x y (Nat.zero_lt_of_lt μ₁.isLt), ← smul_smul] at hs
    exact smul_right_injective _ (hγD_ne x) hs
  have hPosDef (x y : Fin s) : (G x y).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (blockActionGramMatrix_isHermitian W x y)
      fun c hc ↦ ?_
    let S : Matrix (Fin (χ * D x)) (Fin (D y)) ℂ := ∑ μ, c μ • W x y μ
    have hSS : Sᴴ * S = (star c ⬝ᵥ (G x y *ᵥ c)) • 1 := by
      simp only [S, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum,
        Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hGramSame,
        ← Finset.sum_smul]
      refine congrArg (fun z : ℂ ↦ z • (1 : Matrix (Fin (D y)) (Fin (D y)) ℂ)) ?_
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    let u₀ : Fin (D y) := ⟨0, hD y⟩
    have hval : star c ⬝ᵥ (G x y *ᵥ c) = ((∑ p : Fin (χ * D x), ‖S p u₀‖ ^ 2 : ℝ) : ℂ) := by
      have h0 := congrFun (congrFun hSS u₀) u₀
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_sum] at h0
      exact h0.symm
    rw [hval, Complex.zero_lt_real]
    obtain ⟨ν, hν⟩ : ∃ ν, c ν ≠ 0 := Function.ne_iff.mp hc
    have hcol_ne : ∃ p : Fin (χ * D x), S p u₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have hVS : (V x y ν * S) u₀ u₀ = c ν := by
        simp only [S, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single ν]
        · rw [(hA x).retract ⟨y, ν⟩]; simp
        · intro μ _ hμ
          rw [(hA x).orthogonal ⟨y, ν⟩ ⟨y, μ⟩ (fun hq ↦ hμ (by simpa using hq.symm))]; simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hVS0 : (V x y ν * S) u₀ u₀ = 0 := by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun p _ ↦ by rw [hall p, mul_zero]
      exact hν (hVS.symm.trans hVS0)
    obtain ⟨p, hp⟩ := hcol_ne
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hp))
      (Finset.single_le_sum (fun p' _ ↦ sq_nonneg ‖S p' u₀‖) (Finset.mem_univ p))
  have hMaster1 (x : Fin s) :
      (1 : Matrix (Fin (χ * D x)) (Fin (χ * D x)) ℂ) =
        ∑ y : Fin s, ∑ μ₁ : Fin (M x y), ∑ μ₂ : Fin (M x y),
          G x y μ₁ μ₂ • ((V x y μ₁)ᴴ * V x y μ₂) := by
    have hm := hMaster x
    have hrhs : (∑ y : Fin s, ∑ μ₁ : Fin (M x y), ∑ μ₂ : Fin (M x y),
          (((γ y * (D y : ℝ) : ℝ) : ℂ) * G x y μ₁ μ₂) • ((V x y μ₁)ᴴ * V x y μ₂)) =
        ((γ x * (D x : ℝ) : ℝ) : ℂ) • ∑ y : Fin s, ∑ μ₁ : Fin (M x y), ∑ μ₂ : Fin (M x y),
          G x y μ₁ μ₂ • ((V x y μ₁)ᴴ * V x y μ₂) := by
      simp_rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun μ₁ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by rw [hProd x y (Nat.zero_lt_of_lt μ₁.isLt), smul_smul]
    rw [hrhs] at hm
    exact smul_right_injective _ (hγD_ne x) hm
  have hW_eq (x y : Fin s) (ν : Fin (M x y)) :
      (W x y ν)ᴴ = ∑ μ₂ : Fin (M x y), G x y ν μ₂ • V x y μ₂ := by
    have hmul := congrArg (fun Z ↦ (W x y ν)ᴴ * Z) (hMaster1 x)
    simp only [Matrix.mul_one, Matrix.mul_sum, Matrix.mul_smul] at hmul
    rw [hmul, Fintype.sum_eq_single y]
    · rw [Finset.sum_eq_single ν]
      · refine Finset.sum_congr rfl fun μ₂ _ ↦ ?_
        rw [← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, (hA x).retract ⟨y, ν⟩,
          Matrix.conjTranspose_one, Matrix.one_mul]
      · intro μ₁ _ hμ₁; refine Finset.sum_eq_zero fun _ _ ↦ ?_
        rw [← Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
          (hA x).orthogonal ⟨y, μ₁⟩ ⟨y, ν⟩ (fun hq ↦ hμ₁ (by simpa using hq)),
          Matrix.conjTranspose_zero, Matrix.zero_mul, smul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro y' hy'; refine Finset.sum_eq_zero fun μ₁ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
      rw [← Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
        (hA x).orthogonal ⟨y', μ₁⟩ ⟨y, ν⟩ (fun hq ↦ hy' (congrArg Sigma.fst hq)),
        Matrix.conjTranspose_zero, Matrix.zero_mul, smul_zero]
  have hV_inv (x y : Fin s) (μ : Fin (M x y)) :
      V x y μ = ∑ ν, (G x y)⁻¹ μ ν • (W x y ν)ᴴ := by
    have hGinv : (G x y)⁻¹ * G x y = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hPosDef x y).det_pos.ne')
    calc V x y μ = ∑ μ₂, (if μ = μ₂ then (1 : ℂ) else 0) • V x y μ₂ := by simp
      _ = ∑ μ₂, (∑ ν, (G x y)⁻¹ μ ν * G x y ν μ₂) • V x y μ₂ := by
          refine Finset.sum_congr rfl fun μ₂ _ ↦ congrArg (· • _) ?_
          simpa only [Matrix.mul_apply, Matrix.one_apply] using
            (congrFun (congrFun hGinv μ) μ₂).symm
      _ = ∑ ν, (G x y)⁻¹ μ ν • (W x y ν)ᴴ := by
          simp_rw [Finset.sum_smul, ← smul_smul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ν _ ↦ by rw [← Finset.smul_sum, hW_eq x y ν]
  have hComp (x : Fin s) : ∑ y, ∑ μ, W x y μ * V x y μ = 1 := by
    have h2 : (∑ y : Fin s, ∑ μ : Fin (M x y), W x y μ * V x y μ)ᴴ = 1 := by
      rw [hMaster1 x]; simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun μ₁ _ ↦ ?_
      rw [hW_eq x y μ₁, Matrix.mul_sum]; simp only [Matrix.mul_smul]
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose h2
  exact ⟨hProd, hPosDef, hGramSame, hSandNe, hV_inv, hComp⟩

/-- **Automatic fusion completeness from column-unitary MPOs and isometric fusion maps.**
Source: GLM23, Section 5. -/
theorem fusion_complete_of_unitary {r : ℕ} {χ : Fin r → ℕ} {N : Fin r → Fin r → Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)} (hd : 0 < d)
    (hO_col : ∀ a i j, ∑ k, (O a (k, i))ᴴ * O a (k, j) = if i = j then 1 else 0)
    {VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
    {WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    (hIsoF : ∀ a b c μ, VF a b c μ = (WF a b c μ)ᴴ) (a b : Fin r) :
    ∑ c, ∑ μ, WF a b c μ * VF a b c μ = 1 := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hLHS :
      ∑ k : Fin d, (mulTensor (O a) (O b) (k, i₀))ᴴ * mulTensor (O a) (O b) (k, i₀) = 1 := by
    have hk (k : Fin d) :
        (mulTensor (O a) (O b) (k, i₀))ᴴ * mulTensor (O a) (O b) (k, i₀) =
          ∑ m₁ : Fin d, ∑ m₂ : Fin d,
            (((O a (k, m₁))ᴴ * O a (k, m₂)) ⊗ₖ ((O b (m₁, i₀))ᴴ * O b (m₂, i₀))).submatrix
              finProdFinEquiv.symm finProdFinEquiv.symm := by
      rw [MPOTensor.mulTensor_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
        Matrix.conjTranspose_sum, Matrix.sum_mul]
      have hsub (f : Fin d → Matrix (Fin (χ a) × Fin (χ b)) (Fin (χ a) × Fin (χ b)) ℂ) :
          (∑ m, f m).submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
            ∑ m, (f m).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
        ext p q; simp [Matrix.sum_apply]
      rw [hsub]; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Matrix.mul_sum, hsub]; refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      congr 1
      have hck : (O a (k, m₁) ⊗ₖ O b (m₁, i₀))ᴴ = (O a (k, m₁))ᴴ ⊗ₖ (O b (m₁, i₀))ᴴ := by
        ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
        simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
      rw [hck, ← Matrix.mul_kronecker_mul]
    simp_rw [hk]; rw [Finset.sum_comm]
    have h1 : (∑ m₁ : Fin d, ∑ k : Fin d, ∑ m₂ : Fin d,
          (((O a (k, m₁))ᴴ * O a (k, m₂)) ⊗ₖ ((O b (m₁, i₀))ᴴ * O b (m₂, i₀))).submatrix
            finProdFinEquiv.symm finProdFinEquiv.symm) =
        ∑ m₁ : Fin d, ∑ m₂ : Fin d,
          (((∑ k : Fin d, (O a (k, m₁))ᴴ * O a (k, m₂)) ⊗ₖ
            ((O b (m₁, i₀))ᴴ * O b (m₂, i₀))).submatrix
              finProdFinEquiv.symm finProdFinEquiv.symm) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ by
        ext p q; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
    rw [h1]; simp_rw [hO_col a]
    have h2 : (∑ m₁ : Fin d, ∑ m₂ : Fin d,
          (((if m₁ = m₂ then (1 : Matrix (Fin (χ a)) (Fin (χ a)) ℂ) else 0) ⊗ₖ
            ((O b (m₁, i₀))ᴴ * O b (m₂, i₀))).submatrix
              finProdFinEquiv.symm finProdFinEquiv.symm)) =
        (((1 : Matrix (Fin (χ a)) (Fin (χ a)) ℂ) ⊗ₖ
          (∑ m : Fin d, (O b (m, i₀))ᴴ * O b (m, i₀))).submatrix
            finProdFinEquiv.symm finProdFinEquiv.symm) := by
      have hm (m₁ : Fin d) :
          (∑ m₂ : Fin d, (((if m₁ = m₂ then (1 : Matrix (Fin (χ a)) (Fin (χ a)) ℂ) else 0) ⊗ₖ
              ((O b (m₁, i₀))ᴴ * O b (m₂, i₀))).submatrix
                finProdFinEquiv.symm finProdFinEquiv.symm)) =
            (((1 : Matrix (Fin (χ a)) (Fin (χ a)) ℂ) ⊗ₖ
              ((O b (m₁, i₀))ᴴ * O b (m₁, i₀))).submatrix
                finProdFinEquiv.symm finProdFinEquiv.symm) := by
        rw [Fintype.sum_eq_single m₁ (fun _ hne ↦ by simp [Ne.symm hne])]; simp
      simp_rw [hm]; ext p q; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
    rw [h2, hO_col b i₀ i₀]; simp
  have hRHS : ∑ k : Fin d, (mulTensor (O a) (O b) (k, i₀))ᴴ * mulTensor (O a) (O b) (k, i₀) =
      ∑ c, ∑ μ, WF a b c μ * VF a b c μ := by
    have hk (k : Fin d) :
        (mulTensor (O a) (O b) (k, i₀))ᴴ * mulTensor (O a) (O b) (k, i₀) =
          ∑ c : Fin r, ∑ μ : Fin (N a b c),
            WF a b c μ * ((O c (k, i₀))ᴴ * O c (k, i₀)) * VF a b c μ := by
      rw [(hF a b).letter (k, i₀), Matrix.conjTranspose_sum, Matrix.sum_mul,
        (Fintype.sum_sigma (fun q : (c : Fin r) × Fin (N a b c) ↦
          WF a b q.1 q.2 * ((O q.1 (k, i₀))ᴴ * O q.1 (k, i₀)) * VF a b q.1 q.2)).symm]
      refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [Matrix.mul_sum, Finset.sum_eq_single q₁]
      · simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hIsoF a b q₁.1 q₁.2, Matrix.conjTranspose_conjTranspose,
          ← Matrix.mul_assoc (WF a b q₁.1 q₁.2)ᴴ (WF a b q₁.1 q₁.2)]
        have hret : (WF a b q₁.1 q₁.2)ᴴ * WF a b q₁.1 q₁.2 = 1 := by
          simpa only [hIsoF a b q₁.1 q₁.2] using (hF a b).retract q₁
        rw [hret, Matrix.one_mul]
      · intro q₂ _ hq
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (WF a b q₁.1 q₁.2)ᴴ (WF a b q₂.1 q₂.2)]
        have horth : (WF a b q₁.1 q₁.2)ᴴ * WF a b q₂.1 q₂.2 = 0 := by
          simpa only [hIsoF a b q₁.1 q₁.2] using (hF a b).orthogonal q₁ q₂ (Ne.symm hq)
        simp [horth]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hk]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hO_col c i₀ i₀, ite_eq_left rfl, Matrix.mul_one]
  exact hRHS.symm.trans hLHS

end BlockScalarGram

end MPSTensor.MPOSymmetry
