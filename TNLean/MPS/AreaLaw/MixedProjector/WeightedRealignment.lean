/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.MixedProjector.WeightedSpectrum
public import QICLean.Algebra.Kronecker.MatrixRealignment
public import QICLean.Algebra.OperatorSchmidt.Bounds
import QICLean.Channel.Schwarz.WhitenedChoi
import QICLean.Analysis.TraceNorm.WeightedRectangular
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Weighted realignment for ground-space projectors

In marginal eigenbases, let `C(Z)` be the transpose of the realignment of `Z`.
The reduced state on the doubled right system is `C(ρ) * C(P)ᴴ` for `ρ = P / g`.
Move the inverse marginal weights onto `C(ρ)`, where QICLean's weighted channel
contraction absorbs them. The ordinary weights on `C(P)` turn an operator-norm
error into a Frobenius error. The resulting product is similar to the reduced
state. Its eigenvalue moments are controlled by the preceding spectral lemma.

Reference for the weighted contraction is Beigi, arXiv:1306.5920. The comparison
is with Arad, Firanko and Jain, arXiv:2310.19028v2, Corollary 2.5.
-/

@[expose] public section

open Matrix Finset Majorization
open scoped Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.MixedProjector

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
private theorem gram_column (M : Matrix α β ℂ) :
    (Mᴴ * M).trace.re = M.frobeniusNormSq := by
  rw [frobeniusNormSq_eq_re_trace_mul_conjTranspose, trace_mul_comm]

private theorem matrix_units_norm (α : Type*) [Fintype α]
    (X : Matrix α α ℂ) :
    ∑ i, ‖((stdBasis ℂ α α).repr X) i‖ ^ 2 = (Xᴴ * X).trace.re := by
  classical
  rw [gram_column, frobeniusNormSq_eq_sum_norm_sq, Fintype.sum_prod_type]
  simp [stdBasis, Module.Basis.map_repr, Pi.basis_repr, Pi.basisFun_repr]

omit [DecidableEq β] in
private theorem contract_columns (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (hΦ : IsHilbertSchmidtContraction Φ) {ι : Type*} [Fintype ι]
    (M : Matrix (α × α) ι ℂ) :
    ((linearMapMatrix Φ * M)ᴴ * (linearMapMatrix Φ * M)).trace.re ≤
      (Mᴴ * M).trace.re := by
  classical
  rw [trace_conjTranspose_mul_self_re_eq_sum_norm_sq,
    trace_conjTranspose_mul_self_re_eq_sum_norm_sq]
  refine sum_le_sum fun j _ ↦ ?_
  let b := stdBasis ℂ α α
  let X := b.equivFun.symm (M.col j)
  have hx : b.repr X = M.col j := b.equivFun.apply_symm_apply (M.col j)
  have hout : linearMapMatrix Φ *ᵥ M.col j = (stdBasis ℂ β β).repr (Φ X) := by
    rw [← hx]
    simpa [linearMapMatrix, b] using LinearMap.toMatrix_mulVec_repr b (stdBasis ℂ β β) Φ X
  change ∑ i, ‖(linearMapMatrix Φ *ᵥ M.col j) i‖ ^ 2 ≤ ∑ i, ‖M.col j i‖ ^ 2
  rw [hout, ← hx, matrix_units_norm, matrix_units_norm]
  exact hΦ X

private theorem contract_whitened (ρ : Matrix (α × β) (α × β) ℂ) (p : α → ℝ)
    (hρ : ρ.PosSemidef) (hp : ∀ i, 0 < p i)
    (hA : partialTraceRight ρ = diagonal fun i ↦ (p i : ℂ))
    (hB : (partialTraceLeft ρ).PosDef) {ι : Type*} [Fintype ι]
    (M : Matrix (α × α) ι ℂ) :
    let N := (realign (supportedMarginalWhitenedState ρ p (partialTraceLeft ρ)))ᵀ
    ((N * M)ᴴ * (N * M)).trace.re ≤ (Mᴴ * M).trace.re := by
  have hd : (diagonal fun i ↦ (p i : ℂ)).PosDef := by
    rw [posDef_diagonal_iff]
    intro i
    exact_mod_cast hp i
  have hc := weightedHilbertSchmidtMap_isHilbertSchmidtContraction
    (supportedMarginalMap_isChannel ρ p hρ hp hA) hd hB (supportedMarginalMap_diagonal ρ p hp)
  rw [supportedMarginalWhitenedState_eq_rectangularChoi ρ p _ hp]
  exact contract_columns _ hc M

private noncomputable def root (p : α → ℝ) (i : α) : ℝ := √(√(p i))

private def prodWeight (p : α → ℝ) (q : β → ℝ) (i : α × β) := p i.1 * q i.2

private noncomputable def pair (p : α → ℝ) : Matrix (α × α) (α × α) ℂ :=
  diagonal fun i ↦ (↑(p i.1) : ℂ) * ↑(p i.2)

omit [Fintype α] in
private theorem pair_star (p : α → ℝ) : (pair p)ᴴ = pair p := by
  ext i j
  by_cases h : i = j
  · subst i
    simp [pair]
  · simp [pair, h, Ne.symm h]

private theorem pair_cancel (p : α → ℝ) (hp : ∀ i, 0 < p i) :
    pair p * pair p⁻¹ = 1 := by
  rw [pair, pair, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  simp only [Pi.inv_apply, Complex.ofReal_inv]
  have h₁ : (p i.1 : ℂ) ≠ 0 := by exact_mod_cast (hp i.1).ne'
  have h₂ : (p i.2 : ℂ) ≠ 0 := by exact_mod_cast (hp i.2).ne'
  field_simp

private theorem inv_probabilityQuarter (p : α → ℝ) (hp : ∀ i, 0 < p i) :
    (probabilityQuarter p)⁻¹ = diagonal fun i ↦ (↑((root p i)⁻¹) : ℂ) := by
  apply Matrix.inv_eq_right_inv
  rw [probabilityQuarter, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rw [Complex.ofReal_inv]
  exact mul_inv_cancel₀ (by exact_mod_cast (show 0 < root p i by
    unfold root
    exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hp i))).ne')

private theorem realign_diagonal (p : α → ℝ) (q : β → ℝ)
    (Z : Matrix (α × β) (α × β) ℂ) :
    (realign (singleKrausMap
      ((diagonal fun i ↦ (p i : ℂ)) ⊗ₖ (diagonal fun j ↦ (q j : ℂ))) Z))ᵀ =
      pair q * (realign Z)ᵀ * pair p := by
  ext ⟨i, j⟩ ⟨a, b⟩
  rw [singleKrausMap_apply, diagonal_kronecker_diagonal]
  simp [pair, realign, diagonal_mul, mul_diagonal, diagonal_conjTranspose]
  ring

private theorem realign_quarter (p : α → ℝ) (q : β → ℝ)
    (hp : ∀ i, 0 < p i) (Z : Matrix (α × β) (α × β) ℂ) :
    (realign (quarterWeighted (prodWeight p q) (prodWeight p q) Z))ᵀ =
      pair (root q) * (realign Z)ᵀ * pair (root p) := by
  have hd : probabilityQuarter (prodWeight p q) =
      (diagonal fun i ↦ (root p i : ℂ)) ⊗ₖ diagonal fun j ↦ (root q j : ℂ) := by
    rw [probabilityQuarter, diagonal_kronecker_diagonal]
    congr 1
    funext i
    simp [prodWeight, root, Real.sqrt_mul (hp _).le, Real.sqrt_mul (Real.sqrt_nonneg _)]
  rw [← realign_diagonal, ← hd, singleKrausMap_apply, probabilityQuarter_conjTranspose]
  rfl

omit [DecidableEq α] [DecidableEq β] in
private theorem realign_gram (Z : Matrix (α × β) (α × β) ℂ) :
    ((realign Z)ᵀ * (realign Z)ᵀᴴ).trace.re = Z.frobeniusNormSq := by
  rw [← frobeniusNormSq_eq_re_trace_mul_conjTranspose, frobeniusNormSq_eq_sum_norm_sq,
    frobeniusNormSq_eq_sum_norm_sq]
  simp only [Fintype.sum_prod_type, transpose_apply, realign]
  conv_lhs =>
    arg 2
    ext b
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [sum_comm]

private theorem weighted_norm (p : α → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (Z : Matrix α α ℂ) :
    (quarterWeighted p p Z).frobeniusNormSq ≤ ‖Z‖ ^ 2 := by
  by_cases h : Z = 0
  · simp [h, quarterWeighted, frobeniusNormSq_eq_sum_norm_sq]
  have hpos : 0 < ‖Z‖ := norm_pos_iff.mpr h
  have hn : ‖(‖Z‖ : ℂ)⁻¹ • Z‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      inv_mul_cancel₀ hpos.ne']
  have hb := frobeniusNormSq_quarterWeighted_le_one p p _ hp hp hs hs hn
  rw [show quarterWeighted p p ((‖Z‖ : ℂ)⁻¹ • Z) =
      (‖Z‖ : ℂ)⁻¹ • quarterWeighted p p Z by
    rw [quarterWeighted, Matrix.mul_smul, Matrix.smul_mul, quarterWeighted]] at hb
  rw [frobeniusNormSq_eq_sum_norm_sq] at hb ⊢
  simp only [Matrix.smul_apply, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hpos.le, mul_pow, ← mul_sum, inv_pow] at hb
  exact (inv_mul_le_iff₀ (by positivity : 0 < ‖Z‖ ^ 2)).mp hb |>.trans_eq (mul_one _)

private noncomputable def weighted (p : α → ℝ) (q : β → ℝ)
    (Z : Matrix (α × β) (α × β) ℂ) :=
  (realign (quarterWeighted (prodWeight p q) (prodWeight p q) Z))ᵀ

private noncomputable def whitened (ρ : Matrix (α × β) (α × β) ℂ) (p : α → ℝ) :=
  (realign (supportedMarginalWhitenedState ρ p (partialTraceLeft ρ)))ᵀ

private theorem weighted_rank (p : α → ℝ) (q : β → ℝ) (hp : ∀ i, 0 < p i)
    (Z : Matrix (α × β) (α × β) ℂ) :
    (weighted p q Z).rank ≤ operatorSchmidtRank Z := by
  rw [weighted, realign_quarter p q hp, operatorSchmidtRank_eq_rank_realignment]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_transpose _).le)

private theorem weighted_contraction (ρ : Matrix (α × β) (α × β) ℂ)
    (p : α → ℝ) (q : β → ℝ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hA : partialTraceRight ρ = diagonal fun i ↦ (p i : ℂ))
    (hB : partialTraceLeft ρ = diagonal fun i ↦ (q i : ℂ))
    (Z : Matrix (α × β) (α × β) ℂ) :
    let L := whitened ρ p * (weighted p q Z)ᴴ
    (Lᴴ * L).trace.re ≤ ‖Z‖ ^ 2 := by
  have hb : (partialTraceLeft ρ).PosDef := by
    rw [hB, posDef_diagonal_iff]
    intro i
    exact_mod_cast hq i
  have hsp : ∑ i, p i = 1 := by
    have e := trace_partialTraceRight ρ
    rw [hA, ht, trace_diagonal] at e
    simpa using congrArg Complex.re e
  have hsq : ∑ i, q i = 1 := by
    have e := trace_partialTraceLeft ρ
    rw [hB, ht, trace_diagonal] at e
    simpa using congrArg Complex.re e
  have hs : ∑ i, prodWeight p q i = 1 := by
    simp [Fintype.sum_prod_type, prodWeight, ← mul_sum, hsp, hsq]
  dsimp only
  have hw := contract_whitened ρ p hρ hp hA hb (weighted p q Z)ᴴ
  unfold whitened
  apply le_trans hw
  rw [conjTranspose_conjTranspose, weighted, realign_gram]
  exact weighted_norm (prodWeight p q) (fun i ↦ mul_nonneg (hp i.1).le (hq i.2).le) hs Z

private theorem weighted_sub (p : α → ℝ) (q : β → ℝ) (Z W : Matrix (α × β) (α × β) ℂ) :
    weighted p q (Z - W) = weighted p q Z - weighted p q W := by
  rw [weighted, quarterWeighted, mul_sub, sub_mul]
  rfl

private theorem whitened_eq (ρ : Matrix (α × β) (α × β) ℂ)
    (p : α → ℝ) (q : β → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hB : partialTraceLeft ρ = diagonal fun i ↦ (q i : ℂ)) :
    whitened ρ p = pair (root q)⁻¹ * (realign ρ)ᵀ * pair (root p)⁻¹ := by
  rw [whitened, supportedMarginalWhitenedState, hB, sqrt_sqrt_diagonal_eq_probabilityQuarter q hq,
    inv_probabilityQuarter p hp, inv_probabilityQuarter q hq]
  exact realign_diagonal (root p)⁻¹ (root q)⁻¹ ρ

/-- The right reduced matrix of the vectorized projector, with `ρ = P / tr P`.
Writing the normalization on one side avoids square roots of the degeneracy. -/
noncomputable def doubledRight (ρ P : Matrix (α × β) (α × β) ℂ) :=
  (realign ρ)ᵀ * (realign P)ᵀᴴ

omit [Fintype α] [DecidableEq α] in
private theorem root_pos {p : α → ℝ} (hp : ∀ i, 0 < p i) (i : α) : 0 < root p i :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hp i))

private theorem cyclic_identity (ρ P : Matrix (α × β) (α × β) ℂ)
    (p : α → ℝ) (q : β → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hB : partialTraceLeft ρ = diagonal fun i ↦ (q i : ℂ)) :
    whitened ρ p * (weighted p q P)ᴴ =
      pair (root q)⁻¹ * doubledRight ρ P * pair (root q) := by
  have hc : pair (root p)⁻¹ * pair (root p) = 1 :=
    mul_eq_one_comm.mp (pair_cancel _ (root_pos hp))
  rw [whitened_eq ρ p q hp hq hB, weighted, realign_quarter p q hp,
    conjTranspose_mul, conjTranspose_mul, pair_star, pair_star, doubledRight]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (pair (root p)⁻¹) (pair (root p)), hc, Matrix.mul_one]

private theorem moment_similar {H Y W L : Matrix α α ℂ}
    (hH : H.PosSemidef) (hYW : Y * W = 1)
    (hL : L = W * H * Y) (hs : (Lᴴ * L).trace.re ≤ 1) {D : ℕ} (hD : 2 ≤ D)
    {δ t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hu : ((D : ℝ) ^ 2) ^ (1 - t) * δ ^ t < 1)
    (happrox : ∀ n : ℕ, ∃ Z : Matrix α α ℂ,
      Z.rank ≤ D ^ (2 * (n + 1)) ∧ ((L - Z)ᴴ * (L - Z)).trace.re ≤ δ ^ (n + 1)) :
    ∑ i, hH.isHermitian.eigenvalues i ^ (2 * t) ≤
      ((D : ℝ) ^ 2) ^ (1 - t) / (1 - ((D : ℝ) ^ 2) ^ (1 - t) * δ ^ t) := by
  have he : Y * (W * H) = H := by rw [← Matrix.mul_assoc, hYW, Matrix.one_mul]
  have h : (Y * (W * H)).PosSemidef := he.symm ▸ hH
  have hm := moment_le_of_cyclic_approximations h (D := D) (p := t) (δ := δ)
  rw [← hL] at hm
  have ht := hm hs hD ht ht' hu happrox
  simpa only [he] using ht

/-- Dimension-free spectral moment of the right half of the vectorized
projector. Both marginals are expressed in positive eigenbases. -/
theorem moment_doubledRight_le_of_approximations
    {ρ P : Matrix (α × β) (α × β) ℂ} {p : α → ℝ} {q : β → ℝ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hA : partialTraceRight ρ = diagonal fun i ↦ (p i : ℂ))
    (hB : partialTraceLeft ρ = diagonal fun i ↦ (q i : ℂ))
    (hH : (doubledRight ρ P).PosSemidef)
    (hP : ‖P‖ ≤ 1) {D : ℕ} (hD : 2 ≤ D)
    {δ t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hu : ((D : ℝ) ^ 2) ^ (1 - t) * δ ^ t < 1)
    (happrox : ∀ n : ℕ, ∃ Z : Matrix (α × β) (α × β) ℂ,
      operatorSchmidtRank Z ≤ D ^ (2 * (n + 1)) ∧ ‖P - Z‖ ^ 2 ≤ δ ^ (n + 1)) :
    ∑ i, hH.isHermitian.eigenvalues i ^ (2 * t) ≤
      ((D : ℝ) ^ 2) ^ (1 - t) / (1 - ((D : ℝ) ^ 2) ^ (1 - t) * δ ^ t) := by
  have hw := weighted_contraction ρ p q hρ htr hp hq hA hB
  refine moment_similar hH (pair_cancel _ (root_pos hq))
    (cyclic_identity ρ P p q hp hq hB) ?_ hD ht ht' hu ?_
  · exact (hw P).trans (pow_le_one₀ (norm_nonneg P) hP)
  · intro n
    obtain ⟨Z, hr, he⟩ := happrox n
    refine ⟨whitened ρ p * (weighted p q Z)ᴴ, ?_, ?_⟩
    · exact (rank_mul_le_right _ _).trans ((rank_conjTranspose _).le.trans
        ((weighted_rank p q hp Z).trans hr))
    · have h := (hw (P - Z)).trans he
      rw [weighted_sub, conjTranspose_sub, Matrix.mul_sub] at h
      exact h

/-- Dimension-free entropy estimate from independent approximants to the projector.
Work on the marginal supports in their eigenbases. Neither the size of the ground
space nor the ambient dimension appears in the bound. The parameter `δ` is the
squared error at the first scale of product rank `D²`. -/
theorem entropy_doubledRight_le_of_approximations
    {ρ P : Matrix (α × β) (α × β) ℂ} {p : α → ℝ} {q : β → ℝ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hA : partialTraceRight ρ = diagonal fun i ↦ (p i : ℂ))
    (hB : partialTraceLeft ρ = diagonal fun i ↦ (q i : ℂ))
    (hH : (doubledRight ρ P).PosSemidef) (htH : (doubledRight ρ P).trace = 1)
    (hP : ‖P‖ ≤ 1) {D : ℕ} (hD : 2 ≤ D)
    {δ t : ℝ} (ht : 0 < t) (ht' : 2 * t < 1)
    (hu : ((D : ℝ) ^ 2) ^ (1 - t) * δ ^ t < 1)
    (happrox : ∀ n : ℕ, ∃ Z : Matrix (α × β) (α × β) ℂ,
      operatorSchmidtRank Z ≤ D ^ (2 * (n + 1)) ∧ ‖P - Z‖ ^ 2 ≤ δ ^ (n + 1)) :
    vonNeumannEntropy _ hH.isHermitian ≤
      Real.log (((D : ℝ) ^ 2) ^ (1 - t) / (1 - ((D : ℝ) ^ 2) ^ (1 - t) * δ ^ t)) /
        (1 - 2 * t) := by
  have hd : 0 < D := by omega
  exact entropy_le_of_moment hH htH ht ht' (div_pos (by positivity) (sub_pos.mpr hu))
    (moment_doubledRight_le_of_approximations hρ htr hp hq hA hB hH hP hD ht (by linarith)
      hu happrox)

end TNLean.MPS.AreaLaw.MixedProjector
