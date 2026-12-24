/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import QICLean.Algebra.OperatorSchmidt.Basic
public import QICLean.Algebra.PartialTrace
public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import QICLean.Analysis.Norm.CStarCompletion
public import QICLean.Analysis.Norm.FrobeniusHilbert

/-!
# Two-operator simultaneous SVD and bipartite rank-two controlled sectors

This module proves two structural lemmas for rank-two matrix product unitaries:

1. **Two-operator simultaneous SVD**: square complex matrices `E, F` with
   `Eᴴ * E + Fᴴ * F = 1` and `E * Eᴴ + F * Fᴴ = 1` admit unitaries `L, R` and
   diagonal `D_E, D_F` with `E = L * D_E * R` and `F = L * D_F * R`.
2. **Bipartite rank-two controlled sectors**: every bipartite unitary `U` of
   operator Schmidt rank two is locally unitarily equivalent to a diagonal
   operator with a rank-two unit-modulus coefficient matrix `M`, and hence
   (after possibly swapping factors) decomposes as `A₀ ⊗ B₀ + A₁ ⊗ B₁` with
   `A₀, A₁` unitary in the first Schmidt space, `B± = B₀ ± B₁` unitary in the
   second Schmidt space, and `B₊ᴴ * B₋` a Hermitian involution.

## Main declarations

* `Matrix.exists_unitary_diagonal_of_isHermitian_commute_unitary`
* `Matrix.exists_simultaneous_svd_of_two_kraus`
* `Matrix.exists_local_unitary_diagonal_of_operatorSchmidtRank_two`
* `Matrix.exists_two_projective_row_or_col_types_of_rank_le_two`
* `Matrix.HasTwoControlledSectors`
* `Matrix.exists_two_controlled_sectors_of_operatorSchmidtRank_two`

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Sections 1--2
(Lemmas `lem:two-kraus`, `lem:bipartite-diagonal`, `lem:circle`, `lem:two-sectors`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexOrder Kronecker Matrix MatrixOrder

namespace Matrix

private theorem unitary_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitaryGroup n ℂ) : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  simpa only [Unitary.coe_star, star_eq_conjTranspose] using Unitary.coe_mul_star_self U

private theorem unitary_conjTranspose_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitaryGroup n ℂ) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  simpa only [Unitary.coe_star, star_eq_conjTranspose] using Unitary.coe_star_mul_self U

private theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private theorem star_mul_self_mul {a b : ℂ} (ha : star a * a = 1) (hb : star b * b = 1) :
    star (a * b) * (a * b) = 1 := by
  calc star (a * b) * (a * b) = (star a * a) * (star b * b) := by rw [star_mul']; ring
    _ = 1 := by rw [ha, hb, mul_one]

private theorem star_mul_self_of_mul_unit {a b : ℂ}
    (hb : star b * b = 1) (hab : star (a * b) * (a * b) = 1) : star a * a = 1 := by
  have h : (star a * a) * (star b * b) = 1 := by
    simpa only [star_mul', mul_assoc, mul_left_comm] using hab
  rwa [hb, mul_one] at h

/-! ### Simultaneous unitary diagonalization and two-operator SVD -/

private theorem exists_unitary_diagonal_of_pairwise_commute_three
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Fin 3 → Matrix n n ℂ) (hH : ∀ k, (A k).IsHermitian)
    (hcomm : ∀ j k, Commute (A j) (A k)) :
    ∃ (S : unitaryGroup n ℂ) (d : Fin 3 → n → ℝ),
      ∀ k, A k = (S : Matrix n n ℂ) * diagonal (fun j ↦ (d k j : ℂ)) *
        (S : Matrix n n ℂ)ᴴ := by
  classical
  let T : Fin 3 → Module.End ℂ (EuclideanSpace ℂ n) := fun k ↦ toEuclideanLin (A k)
  have hT : ∀ k, (T k).IsSymmetric := fun k ↦ isSymmetric_toEuclideanLin_iff.mpr (hH k)
  let V : (Fin 3 → ℂ) → Submodule ℂ (EuclideanSpace ℂ n) :=
    fun α ↦ ⨅ k : Fin 3, Module.End.eigenspace (T k) (α k)
  have hint' := (DirectSum.isInternal_ne_bot_iff (A := V)).mpr
    (LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hT fun j k _ ↦ by
      change T j * T k = T k * T j
      ext v i; simp [T, toLpLin_apply, mulVec_mulVec, (hcomm j k).eq])
  have hfin : Set.Finite {α : Fin 3 → ℂ | V α ≠ ⊥} := by
    have hf : Function.Injective (fun α : Fin 3 → ℂ ↦ (α 0, α 1, α 2)) :=
      fun _ _ h ↦ funext fun k ↦ by
        fin_cases k
        · exact congrArg Prod.fst h
        · exact congrArg (fun p ↦ p.2.1) h
        · exact congrArg (fun p ↦ p.2.2) h
    have hprod := (Module.End.finite_hasEigenvalue (T 0)).prod
      ((Module.End.finite_hasEigenvalue (T 1)).prod (Module.End.finite_hasEigenvalue (T 2)))
    refine (hprod.preimage (Set.injOn_of_injective hf)).subset fun α hα ↦ ?_
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα
    have hvk (k : Fin 3) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨(Submodule.mem_iInf _).mp hv k, hv0⟩
    exact ⟨hvk 0, hvk 1, hvk 2⟩
  have : Fintype {α : Fin 3 → ℂ // V α ≠ ⊥} := hfin.fintype
  have hortho := (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT).comp
    (Subtype.val_injective (p := fun α ↦ V α ≠ ⊥))
  have hn : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
  let e := Fintype.equivFin n
  let b := (hint'.subordinateOrthonormalBasis hn hortho).reindex e.symm
  let idx := fun j ↦ hint'.subordinateOrthonormalBasisIndex hn (e j) hortho
  have hmem : ∀ j, b j ∈ V (idx j).val := fun j ↦ by
    simpa [b, idx] using hint'.subordinateOrthonormalBasis_subordinate hn (e j) hortho
  have hreal : ∀ k j, ((((idx j).val k).re : ℝ) : ℂ) = (idx j).val k := fun k j ↦
    Complex.conj_eq_iff_re.mp ((hT k).conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨(Submodule.mem_iInf _).mp (hmem j) k, b.orthonormal.ne_zero j⟩))
  let U : Matrix n n ℂ := (EuclideanSpace.basisFun n ℂ).toBasis.toMatrix b.toBasis
  have hUu : U ∈ unitaryGroup n ℂ :=
    (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary b
  have hU : ∀ i j, U i j = b j i := fun i j ↦ by simp [U, Module.Basis.toMatrix_apply]
  refine ⟨⟨U, hUu⟩, fun k j ↦ ((idx j).val k).re, fun k ↦ ?_⟩
  have hTU : A k * U = U * diagonal (fun j ↦ (((idx j).val k).re : ℂ)) := by
    ext i j
    have h := congrArg (fun v : EuclideanSpace ℂ n ↦ v i)
      (Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp (hmem j) k))
    simp only [T, toLpLin_apply, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply, mulVec,
      dotProduct] at h
    rw [mul_diagonal, Matrix.mul_apply, hU, hreal k j]; simp only [hU]; rw [h, mul_comm]
  calc A k = A k * (U * Uᴴ) := by rw [unitary_mul_conjTranspose ⟨U, hUu⟩, Matrix.mul_one]
    _ = U * diagonal (fun j ↦ (((idx j).val k).re : ℂ)) * Uᴴ := by
      rw [← Matrix.mul_assoc, hTU]

/-- Simultaneous unitary diagonalization of a Hermitian matrix and a commuting unitary
matrix, obtained by decomposing the unitary into its commuting Hermitian real and
imaginary parts.

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, proof of Lemma `lem:two-kraus`. -/
theorem exists_unitary_diagonal_of_isHermitian_commute_unitary
    {n : Type*} [Fintype n] [DecidableEq n]
    {H Q : Matrix n n ℂ} (hH : H.IsHermitian)
    (hQ : Q ∈ unitaryGroup n ℂ) (hHQ : Commute H Q) :
    ∃ (S : unitaryGroup n ℂ) (h : n → ℝ) (q : n → ℂ),
      H = (S : Matrix n n ℂ) * diagonal (fun j ↦ (h j : ℂ)) * (S : Matrix n n ℂ)ᴴ ∧
      Q = (S : Matrix n n ℂ) * diagonal q * (S : Matrix n n ℂ)ᴴ := by
  let Qre : Matrix n n ℂ := (1 / 2 : ℂ) • (Q + Qᴴ)
  let Qim : Matrix n n ℂ := (Complex.I / 2 : ℂ) • (Qᴴ - Q)
  have hQre : Qre.IsHermitian := by
    change Qreᴴ = Qre; simp [Qre, add_comm]
  have hQim : Qim.IsHermitian := by
    change Qimᴴ = Qim; simp only [Qim, conjTranspose_smul, conjTranspose_sub,
      conjTranspose_conjTranspose, star_div₀, star_ofNat, RCLike.star_def, Complex.conj_I,
      neg_div, neg_smul, smul_sub]; module
  have hQsplit : Q = Qre + Complex.I • Qim := by
    have hI2 : Complex.I * (Complex.I / 2) = -(1 / 2 : ℂ) := by
      rw [mul_div_assoc', Complex.I_mul_I]; ring
    simp only [Qre, Qim, smul_add, smul_sub, smul_smul, hI2]; module
  have hHQh : Commute H Qᴴ := by
    change H * Qᴴ = Qᴴ * H
    simpa only [conjTranspose_mul, hH.eq] using (congrArg conjTranspose hHQ.eq).symm
  have hQQh : Commute Q Qᴴ :=
    (unitary_mul_conjTranspose ⟨Q, hQ⟩).trans (unitary_conjTranspose_mul ⟨Q, hQ⟩).symm
  have hH_Qre : Commute H Qre := (hHQ.add_right hHQh).smul_right _
  have hH_Qim : Commute H Qim := (hHQh.sub_right hHQ).smul_right _
  have hQre_Qim : Commute Qre Qim :=
    (((hQQh.add_left (Commute.refl Qᴴ)).sub_right
      ((Commute.refl Q).add_left hQQh.symm)).smul_left _).smul_right _
  clear_value Qre Qim
  obtain ⟨S, d, hd⟩ := exists_unitary_diagonal_of_pairwise_commute_three ![H, Qre, Qim]
    (fun k ↦ by fin_cases k <;> assumption)
    (fun j k ↦ by
      fin_cases j <;> fin_cases k <;>
        first | exact Commute.refl _ | exact hH_Qre | exact hH_Qre.symm | exact hH_Qim |
          exact hH_Qim.symm | exact hQre_Qim | exact hQre_Qim.symm)
  refine ⟨S, d 0, fun j ↦ (d 1 j : ℂ) + Complex.I * (d 2 j : ℂ), hd 0, ?_⟩
  rw [hQsplit, show Qre = _ from hd 1, show Qim = _ from hd 2, ← Matrix.smul_mul,
    ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add, ← diagonal_smul, diagonal_add]
  rfl

section TwoKrausSVD

open scoped Matrix.Norms.L2Operator

private theorem cfc_sqrt_of_posSemidef_unitary_conj_diagonal
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (S : unitaryGroup n ℂ) (a : n → ℝ)
    (hdiag : A = (S : Matrix n n ℂ) * diagonal (fun j ↦ (a j : ℂ)) *
      (S : Matrix n n ℂ)ᴴ) :
    CFC.sqrt A = (S : Matrix n n ℂ) * diagonal (fun j ↦ (Real.sqrt (a j) : ℂ)) *
      (S : Matrix n n ℂ)ᴴ := by
  have ha : ∀ j, 0 ≤ a j := by
    have hconj := hA.conjTranspose_mul_mul_same (S : Matrix n n ℂ)
    rw [hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary_conjTranspose_mul S,
      Matrix.one_mul, Matrix.mul_assoc, unitary_conjTranspose_mul S, Matrix.mul_one] at hconj
    intro j; exact_mod_cast (posSemidef_diagonal_iff.mp hconj) j
  have hB : ((S : Matrix n n ℂ) * diagonal (fun j ↦ (Real.sqrt (a j) : ℂ)) *
      (S : Matrix n n ℂ)ᴴ).PosSemidef :=
    (posSemidef_diagonal_iff.mpr fun j ↦ by
      exact_mod_cast Real.sqrt_nonneg (a j)).mul_mul_conjTranspose_same _
  refine (CFC.sqrt_eq_iff _ _ hA.nonneg hB.nonneg).mpr ?_
  let Sm : Matrix n n ℂ := S
  let Ds : Matrix n n ℂ := diagonal (fun j ↦ (Real.sqrt (a j) : ℂ))
  have hsq : Ds * Ds = diagonal (fun j ↦ (a j : ℂ)) := by
    rw [diagonal_mul_diagonal]; congr 1; funext j; exact_mod_cast Real.mul_self_sqrt (ha j)
  calc (Sm * Ds * Smᴴ) * (Sm * Ds * Smᴴ)
      = Sm * Ds * (Smᴴ * Sm) * Ds * Smᴴ := by simp only [Matrix.mul_assoc]
    _ = Sm * (Ds * Ds) * Smᴴ := by
        rw [unitary_conjTranspose_mul S, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = A := by rw [hsq, hdiag]

/-- **Two-operator simultaneous singular-value decomposition.**
If square complex matrices `E, F` satisfy `Eᴴ * E + Fᴴ * F = 1` and
`E * Eᴴ + F * Fᴴ = 1`, then there exist unitaries `L, R` and diagonal matrices
`diagonal dE`, `diagonal dF` such that `E = L * diagonal dE * R` and
`F = L * diagonal dF * R`.

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Lemma `lem:two-kraus`. -/
theorem exists_simultaneous_svd_of_two_kraus
    {n : Type*} [Fintype n] [DecidableEq n]
    (E F : Matrix n n ℂ)
    (htrace : Eᴴ * E + Fᴴ * F = 1) (hunital : E * Eᴴ + F * Fᴴ = 1) :
    ∃ (L R : unitaryGroup n ℂ) (dE dF : n → ℂ),
      E = (L : Matrix n n ℂ) * diagonal dE * (R : Matrix n n ℂ) ∧
      F = (L : Matrix n n ℂ) * diagonal dF * (R : Matrix n n ℂ) := by
  obtain ⟨V, W, hE, hF, hcomm⟩ := exists_commuting_unitary_polar_factors E F htrace hunital
  have hQ_mem : (V : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ) ∈ unitaryGroup n ℂ := by
    simpa only [Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose] using
      (star V * W).property
  obtain ⟨S, h, q, hH_diag, hQ_diag⟩ := exists_unitary_diagonal_of_isHermitian_commute_unitary
    (posSemidef_conjTranspose_mul_self E).isHermitian hQ_mem hcomm
  have hFF : Fᴴ * F = (S : Matrix n n ℂ) * diagonal (fun j ↦ ((1 - h j : ℝ) : ℂ)) *
      (S : Matrix n n ℂ)ᴴ := by
    rw [eq_sub_of_add_eq' htrace, hH_diag,
      show (1 : Matrix n n ℂ) = (S : Matrix n n ℂ) * 1 * (S : Matrix n n ℂ)ᴴ by
        rw [Matrix.mul_one, unitary_mul_conjTranspose S], ← Matrix.sub_mul, ← Matrix.mul_sub,
      ← diagonal_one, diagonal_sub]
    congr 2; funext j; simp
  have hsqrtE := cfc_sqrt_of_posSemidef_unitary_conj_diagonal
    (posSemidef_conjTranspose_mul_self E) S h hH_diag
  have hsqrtF := cfc_sqrt_of_posSemidef_unitary_conj_diagonal
    (posSemidef_conjTranspose_mul_self F) S (fun j ↦ 1 - h j) hFF
  refine ⟨V * S, star S, fun j ↦ (Real.sqrt (h j) : ℂ),
    fun j ↦ q j * (Real.sqrt (1 - h j) : ℂ), ?_, ?_⟩
  · rw [hE, hsqrtE]
    simp only [Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose, Matrix.mul_assoc]
  · rw [hF, show (W : Matrix n n ℂ) = (V : Matrix n n ℂ) * ((V : Matrix n n ℂ)ᴴ * W) by
      rw [← Matrix.mul_assoc, unitary_mul_conjTranspose V, Matrix.one_mul], hQ_diag, hsqrtF]
    simp only [Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose]
    let Vm : Matrix n n ℂ := V; let Sm : Matrix n n ℂ := S
    let Df : Matrix n n ℂ := diagonal (fun j ↦ (Real.sqrt (1 - h j) : ℂ))
    calc Vm * (Sm * diagonal q * Smᴴ) * (Sm * Df * Smᴴ)
        = Vm * Sm * diagonal q * (Smᴴ * Sm) * Df * Smᴴ := by simp only [Matrix.mul_assoc]
      _ = Vm * Sm * (diagonal q * Df) * Smᴴ := by
          rw [unitary_conjTranspose_mul S, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [diagonal_mul_diagonal]

end TwoKrausSVD

/-! ### Local unitary diagonalization of rank-two bipartite unitaries -/

private theorem nonempty_of_operatorSchmidtRank_pos
    {m n : Type*} [Fintype m] [Finite n]
    {U : Matrix (m × n) (m × n) ℂ} (hpos : 0 < operatorSchmidtRank U) :
    Nonempty m ∧ Nonempty n := by
  have hzero : U ≠ 0 := fun hU0 ↦ by
    have := operatorSchmidtRank_le_of_hasOperatorSchmidtDecomposition
      (ρ := U) ⟨Fin.elim0, Fin.elim0, by simpa using hU0⟩; omega
  refine ⟨by_contra fun h ↦ hzero ?_, by_contra fun h ↦ hzero ?_⟩
  · have := not_nonempty_iff.mp h; ext ⟨i, _⟩; exact isEmptyElim i
  · have := not_nonempty_iff.mp h; ext ⟨_, j⟩; exact isEmptyElim j

private theorem diagonal_mem_unitaryGroup_of_star_mul_self
    {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℂ}
    (hd : ∀ i, star (d i) * d i = 1) : diagonal d ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simpa [one_apply_eq] using hd i
  · simp [diagonal_apply_ne _ hij, one_apply_ne hij]

private theorem kronecker_mem_unitaryGroup
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A ∈ unitaryGroup m ℂ) (hB : B ∈ unitaryGroup n ℂ) :
    A ⊗ₖ B ∈ unitaryGroup (m × n) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul,
    unitary_conjTranspose_mul ⟨A, hA⟩, unitary_conjTranspose_mul ⟨B, hB⟩, one_kronecker_one]

private theorem partialTraceRight_two_sum_eq_one
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Nonempty n] (X₀ X₁ Y₀ Y₁ : Matrix m m ℂ) (Z₀ Z₁ W₀ W₁ : Matrix n n ℂ)
    (hprod : (X₀ ⊗ₖ Z₀ + X₁ ⊗ₖ Z₁) * (Y₀ ⊗ₖ W₀ + Y₁ ⊗ₖ W₁) = 1)
    (h00 : (Z₀ * W₀).trace = (Fintype.card n : ℂ)) (h01 : (Z₀ * W₁).trace = 0)
    (h10 : (Z₁ * W₀).trace = 0) (h11 : (Z₁ * W₁).trace = (Fintype.card n : ℂ)) :
    X₀ * Y₀ + X₁ * Y₁ = 1 := by
  have hpt := congrArg partialTraceRight hprod
  rw [partialTraceRight_one, add_mul, mul_add, mul_add, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul] at hpt
  simp only [partialTraceRight_add, partialTraceRight_kronecker, h00, h01, h10, h11,
    zero_smul, add_zero, zero_add, ← smul_add] at hpt
  exact smul_right_injective (Matrix m m ℂ) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hpt

open scoped Matrix.Norms.Frobenius in
private theorem exists_left_simultaneous_svd_of_operatorSchmidtRank_two
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (U : Matrix (m × n) (m × n) ℂ)
    (hU : U ∈ unitaryGroup (m × n) ℂ) (hrank : operatorSchmidtRank U = 2) :
    ∃ (A : Fin 2 → Matrix m m ℂ) (B : Fin 2 → Matrix n n ℂ)
      (L R : unitaryGroup m ℂ) (dA : Fin 2 → m → ℂ),
      U = A 0 ⊗ₖ B 0 + A 1 ⊗ₖ B 1 ∧ (∀ t, B t ∈ operatorBlockSpan U) ∧
      (∀ t, A t = (L : Matrix m m ℂ) * diagonal (dA t) * (R : Matrix m m ℂ)) ∧
      (∀ X ∈ operatorBlockSpan (U.reindex (Equiv.prodComm m n) (Equiv.prodComm m n)),
        ∃ d : m → ℂ, X = (L : Matrix m m ℂ) * diagonal d * (R : Matrix m m ℂ)) := by
  have ⟨_, hn_ne⟩ := nonempty_of_operatorSchmidtRank_pos (by omega : 0 < operatorSchmidtRank U)
  have hcard_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let S : Submodule ℂ (EuclideanSpace ℂ (n × n)) :=
    (operatorBlockSpan U).map (frobeniusEquivEuclidean n n).toLinearEquiv.toLinearMap
  have hS_dim : Module.finrank ℂ S = 2 := by
    rw [(frobeniusEquivEuclidean n n).toLinearEquiv.finrank_map_eq (operatorBlockSpan U),
      ← operatorSchmidtRank_eq_finrank_operatorBlockSpan, hrank]
  let bS : OrthonormalBasis (Fin 2) ℂ S := (stdOrthonormalBasis ℂ S).reindex (finCongr hS_dim)
  let c : ℂ := (Real.sqrt (Fintype.card n) : ℂ)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hcard_pos)
  have hc_sq : star c * c = (Fintype.card n : ℂ) := by
    simp only [c, Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hcard_pos)
  let B : Fin 2 → Matrix n n ℂ :=
    fun t ↦ c • (frobeniusEquivEuclidean n n).symm (bS t : EuclideanSpace ℂ (n × n))
  have hB_mem : ∀ t, B t ∈ operatorBlockSpan U := fun t ↦ by
    obtain ⟨Y, hY, hYe⟩ := (bS t).property
    rw [show B t = c • Y by
      simp only [B, show (frobeniusEquivEuclidean n n).symm (bS t : EuclideanSpace ℂ (n × n)) = Y
        from hYe ▸ (frobeniusEquivEuclidean n n).symm_apply_apply Y]]
    exact Submodule.smul_mem _ _ hY
  have hB_span : ∀ i j, operatorBlock U i j ∈ Submodule.span ℂ (Set.range B) := fun i j ↦ by
    let xS : S := ⟨frobeniusEquivEuclidean n n (operatorBlock U i j),
      ⟨operatorBlock U i j, Submodule.subset_span ⟨(i, j), rfl⟩, rfl⟩⟩
    have hrepr' := congrArg
      (fun x : S ↦ (frobeniusEquivEuclidean n n).symm (x : EuclideanSpace ℂ (n × n)))
      (bS.sum_repr xS)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, xS,
      LinearIsometryEquiv.symm_apply_apply] at hrepr'
    rw [← hrepr']
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    rw [show bS.repr xS t •
        (frobeniusEquivEuclidean n n).symm (bS t : EuclideanSpace ℂ (n × n)) =
        (bS.repr xS t * c⁻¹) • B t by
      simp only [B, smul_smul, mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have hB_ortho : ∀ s t : Fin 2,
      ((B s)ᴴ * B t).trace = if s = t then (Fintype.card n : ℂ) else 0 := fun s t ↦ by
    rw [← inner_frobeniusEquivEuclidean (B s) (B t)]
    simp only [B, map_smul, LinearIsometryEquiv.apply_symm_apply, inner_smul_left,
      inner_smul_right, show inner ℂ (bS s : EuclideanSpace ℂ (n × n))
        (bS t : EuclideanSpace ℂ (n × n)) = if s = t then 1 else 0 by
      simpa only [Submodule.coe_inner] using orthonormal_iff_ite.mp bS.orthonormal s t]
    split_ifs
    · rw [mul_one, ← RCLike.star_def, mul_comm, hc_sq]
    · simp
  obtain ⟨A, hU_eq⟩ := exists_left_factors_of_operatorBlock_mem_span U B hB_span
  have hU_sum : U = A 0 ⊗ₖ B 0 + A 1 ⊗ₖ B 1 := by simpa only [Fin.sum_univ_two] using hU_eq
  have hUh_sum : Uᴴ = (A 0)ᴴ ⊗ₖ (B 0)ᴴ + (A 1)ᴴ ⊗ₖ (B 1)ᴴ := by
    rw [hU_sum, conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker]
  have htrace_A : (A 0)ᴴ * A 0 + (A 1)ᴴ * A 1 = 1 :=
    partialTraceRight_two_sum_eq_one _ _ _ _ _ _ _ _
      (by rw [← hUh_sum, ← hU_sum]; exact unitary_conjTranspose_mul ⟨U, hU⟩)
      (by simpa using hB_ortho 0 0) (by simpa using hB_ortho 0 1)
      (by simpa using hB_ortho 1 0) (by simpa using hB_ortho 1 1)
  have hunital_A : A 0 * (A 0)ᴴ + A 1 * (A 1)ᴴ = 1 :=
    partialTraceRight_two_sum_eq_one _ _ _ _ _ _ _ _
      (by rw [← hU_sum, ← hUh_sum]; exact unitary_mul_conjTranspose ⟨U, hU⟩)
      (by rw [trace_mul_comm]; simpa using hB_ortho 0 0)
      (by rw [trace_mul_comm]; simpa using hB_ortho 1 0)
      (by rw [trace_mul_comm]; simpa using hB_ortho 0 1)
      (by rw [trace_mul_comm]; simpa using hB_ortho 1 1)
  obtain ⟨L, R, d0, d1, hA0, hA1⟩ :=
    exists_simultaneous_svd_of_two_kraus (A 0) (A 1) htrace_A hunital_A
  let diagMap : (m → ℂ) →ₗ[ℂ] Matrix m m ℂ :=
    { toFun := fun d ↦ (L : Matrix m m ℂ) * diagonal d * (R : Matrix m m ℂ)
      map_add' := fun u v ↦ by rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]; rfl
      map_smul' := fun a u ↦ by
        simp only [RingHom.id_apply, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul] }
  have hdiag_le : operatorBlockSpan (U.reindex (Equiv.prodComm m n) (Equiv.prodComm m n)) ≤
      LinearMap.range diagMap := Submodule.span_le.mpr fun _ ⟨⟨k, l⟩, hk⟩ ↦
    ⟨fun i ↦ B 0 k l * d0 i + B 1 k l * d1 i, by
      rw [← hk]
      change (L : Matrix m m ℂ) * diagonal _ * (R : Matrix m m ℂ) =
        operatorBlock (U.reindex (Equiv.prodComm m n) (Equiv.prodComm m n)) k l
      rw [show operatorBlock (U.reindex (Equiv.prodComm m n) (Equiv.prodComm m n)) k l =
          B 0 k l • A 0 + B 1 k l • A 1 by
        ext i j; simp [operatorBlock, reindex_apply, hU_sum, mul_comm], hA0, hA1,
        ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
        ← Matrix.add_mul, ← Matrix.mul_add, ← diagonal_smul, ← diagonal_smul, diagonal_add]
      rfl⟩
  exact ⟨A, B, L, R, ![d0, d1], hU_sum, hB_mem, fun t ↦ by fin_cases t <;> assumption,
    fun X hX ↦ by obtain ⟨d, hd⟩ := hdiag_le hX; exact ⟨d, hd.symm⟩⟩

/-- The operator Schmidt rank of a diagonal bipartite operator is the rank of
the coefficient matrix indexed by the two factors. -/
theorem operatorSchmidtRank_diagonal_prod
    {m n : Type*} [Fintype m] [DecidableEq m] [Finite n] [DecidableEq n]
    (M : Matrix m n ℂ) :
    operatorSchmidtRank (diagonal (fun p : m × n ↦ M p.1 p.2)) = M.rank := by
  let D : Matrix (m × n) (m × n) ℂ := diagonal (fun p : m × n ↦ M p.1 p.2)
  let f : (n → ℂ) →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := diagonal
      map_add' := fun u v ↦ (diagonal_add u v).symm
      map_smul' := diagonal_smul }
  have hf_inj : Function.Injective f := fun u v h ↦ funext fun j ↦ by
    simpa [f] using congrFun (congrFun h j) j
  have hblk : ∀ i, operatorBlock D i i = f (M.row i) := fun i ↦ by
    ext j₁ j₂; simp only [D, f, operatorBlock, diagonal_apply, Prod.mk.injEq, true_and]; rfl
  have hspan : operatorBlockSpan D = (Submodule.span ℂ (Set.range M.row)).map f := by
    rw [Submodule.map_span, ← Set.range_comp]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨⟨i₁, i₂⟩, rfl⟩; dsimp only
      by_cases h : i₁ = i₂
      · subst h; rw [hblk i₁]; exact Submodule.subset_span ⟨i₁, rfl⟩
      · rw [show operatorBlock D i₁ i₂ = 0 by
          ext j₁ j₂; simp [D, operatorBlock, show (i₁, j₁) ≠ (i₂, j₂) by simp [h]]]
        exact Submodule.zero_mem _
    · rintro _ ⟨i, rfl⟩; dsimp only [Function.comp_apply]
      rw [← hblk i]; exact Submodule.subset_span ⟨(i, i), rfl⟩
  rw [operatorSchmidtRank_eq_finrank_operatorBlockSpan, hspan,
    (Submodule.equivMapOfInjective f hf_inj _).finrank_eq.symm, ← Matrix.finrank_span_range_row]

/-- Every bipartite unitary of operator Schmidt rank two is locally unitarily equivalent
to a diagonal operator whose unit-modulus coefficient matrix has rank two.

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Lemma `lem:bipartite-diagonal`. -/
theorem exists_local_unitary_diagonal_of_operatorSchmidtRank_two
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (U : Matrix (m × n) (m × n) ℂ)
    (hU : U ∈ unitaryGroup (m × n) ℂ) (hrank : operatorSchmidtRank U = 2) :
    ∃ (LA RA : unitaryGroup m ℂ) (LB RB : unitaryGroup n ℂ) (M : Matrix m n ℂ),
      (∀ i j, star (M i j) * M i j = 1) ∧ M.rank = 2 ∧
      U = ((LA : Matrix m m ℂ) ⊗ₖ (LB : Matrix n n ℂ)) *
          diagonal (fun p : m × n ↦ M p.1 p.2) *
          ((RA : Matrix m m ℂ) ⊗ₖ (RB : Matrix n n ℂ)) := by
  obtain ⟨A, B, LA, RA, dA, hU_sum, hB_mem, hA_diag, _⟩ :=
    exists_left_simultaneous_svd_of_operatorSchmidtRank_two U hU hrank
  obtain ⟨_, _, LB, RB, _, _, _, _, hB_diag_all⟩ :=
    exists_left_simultaneous_svd_of_operatorSchmidtRank_two
      (U.reindex (Equiv.prodComm m n) (Equiv.prodComm m n))
      (reindex_mem_unitaryGroup (Equiv.prodComm m n) U hU)
      (by rw [operatorSchmidtRank_reindex_prodComm, hrank])
  have hswap2 : (U.reindex (Equiv.prodComm m n) (Equiv.prodComm m n)).reindex
      (Equiv.prodComm n m) (Equiv.prodComm n m) = U := by ext ⟨i, j⟩ ⟨k, l⟩; rfl
  obtain ⟨dB0, hB0⟩ := hB_diag_all (B 0) (hswap2.symm ▸ hB_mem 0)
  obtain ⟨dB1, hB1⟩ := hB_diag_all (B 1) (hswap2.symm ▸ hB_mem 1)
  let M : Matrix m n ℂ := fun i j ↦ dA 0 i * dB0 j + dA 1 i * dB1 j
  let D : Matrix (m × n) (m × n) ℂ := diagonal (fun p : m × n ↦ M p.1 p.2)
  have hU_fac : U = ((LA : Matrix m m ℂ) ⊗ₖ (LB : Matrix n n ℂ)) * D *
      ((RA : Matrix m m ℂ) ⊗ₖ (RB : Matrix n n ℂ)) := by
    have hdiag_eq :
        D = diagonal (dA 0) ⊗ₖ diagonal dB0 + diagonal (dA 1) ⊗ₖ diagonal dB1 := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [D, M, Matrix.add_apply, kroneckerMap_apply, diagonal_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
    rw [hdiag_eq, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, ← hA_diag 0, ← hA_diag 1, ← hB0, ← hB1,
      hU_sum]
  let LU : unitaryGroup (m × n) ℂ := ⟨_, kronecker_mem_unitaryGroup LA.property LB.property⟩
  let RU : unitaryGroup (m × n) ℂ := ⟨_, kronecker_mem_unitaryGroup RA.property RB.property⟩
  have hD_eq : D = (LU : Matrix (m × n) (m × n) ℂ)ᴴ * U *
      (RU : Matrix (m × n) (m × n) ℂ)ᴴ := by
    rw [hU_fac]
    calc D = ((LU : Matrix (m × n) (m × n) ℂ)ᴴ * (LU : Matrix (m × n) (m × n) ℂ)) * D *
            ((RU : Matrix (m × n) (m × n) ℂ) * (RU : Matrix (m × n) (m × n) ℂ)ᴴ) := by
          rw [unitary_conjTranspose_mul LU, unitary_mul_conjTranspose RU,
            Matrix.one_mul, Matrix.mul_one]
      _ = _ := by dsimp only [LU, RU]; simp only [Matrix.mul_assoc]
  have hD_u : D ∈ unitaryGroup (m × n) ℂ :=
    hD_eq ▸ mul_mem (mul_mem (Unitary.star_mem LU.property) hU) (Unitary.star_mem RU.property)
  have hM_unit : ∀ i j, star (M i j) * M i j = 1 := fun i j ↦ by
    simpa only [D, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_apply_eq, one_apply_eq, Pi.star_apply] using
      congrFun (congrFun (mem_unitaryGroup_iff'.mp hD_u) (i, j)) (i, j)
  have hM_rank : M.rank = 2 := by
    rw [← operatorSchmidtRank_diagonal_prod M, ← hrank]
    refine le_antisymm ?_ (hU_fac ▸ operatorSchmidtRank_local_mul_le _ _ _ _ D)
    change operatorSchmidtRank D ≤ operatorSchmidtRank U
    rw [hD_eq, conjTranspose_kronecker, conjTranspose_kronecker]
    exact operatorSchmidtRank_local_mul_le _ _ _ _ U
  exact ⟨LA, RA, LB, RB, M, hM_unit, hM_rank, hU_fac⟩

/-! ### Unit-modulus matrices of rank at most two -/

private theorem eq_zero_of_three_unit_circle_line
    {w C t₁ t₂ t₃ : ℂ}
    (ht₁ : star t₁ * t₁ = 1) (ht₂ : star t₂ * t₂ = 1) (ht₃ : star t₃ * t₃ = 1)
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃)
    (heq₁ : w * t₁ + star w * star t₁ = C) (heq₂ : w * t₂ + star w * star t₂ = C)
    (heq₃ : w * t₃ + star w * star t₃ = C) : w = 0 := by
  have h12' : (t₁ - t₂) * (w * (t₁ + t₂) - C) = 0 := by
    linear_combination t₁ * heq₁ - t₂ * heq₂ - star w * ht₁ + star w * ht₂
  have h13' : (t₁ - t₃) * (w * (t₁ + t₃) - C) = 0 := by
    linear_combination t₁ * heq₁ - t₃ * heq₃ - star w * ht₁ + star w * ht₃
  have hs12 : w * (t₁ + t₂) - C = 0 := (mul_eq_zero.mp h12').resolve_left (sub_ne_zero.mpr h12)
  have hs13 : w * (t₁ + t₃) - C = 0 := (mul_eq_zero.mp h13').resolve_left (sub_ne_zero.mpr h13)
  have hdiff : w * (t₂ - t₃) = 0 := by linear_combination hs12 - hs13
  exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr h23)

private theorem exists_fin2_cover_of_card_le_two
    {n : Type*} [Fintype n] [Nonempty n] (t : n → ℂ)
    (hcard : (Finset.univ.image t).card ≤ 2) :
    ∃ (μ : Fin 2 → ℂ) (q : n → Fin 2),
      (∀ s, ∃ j, t j = μ s) ∧ ∀ j, t j = μ (q j) := by
  classical
  set S : Finset ℂ := Finset.univ.image t
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hmem_t (j : n) : t j ∈ S := Finset.mem_image_of_mem t (Finset.mem_univ j)
  obtain ⟨x₁, hx₁⟩ := Finset.card_le_one_iff_subset_singleton.mp
    (by have := Finset.card_erase_of_mem (hmem_t j₀); omega : (S.erase (t j₀)).card ≤ 1)
  have hother (j : n) (hj : t j ≠ t j₀) : t j = x₁ :=
    Finset.mem_singleton.mp (hx₁ (Finset.mem_erase.mpr ⟨hj, hmem_t j⟩))
  by_cases hmem : x₁ ∈ S
  · obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp hmem
    refine ⟨![t j₀, x₁], fun j ↦ if t j = t j₀ then 0 else 1, ?_, fun j ↦ ?_⟩
    · intro s; fin_cases s
      · exact ⟨j₀, rfl⟩
      · exact ⟨j₁, hj₁⟩
    · by_cases hj : t j = t j₀
      · simp [hj]
      · dsimp only; simp only [hj, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact hother j hj
  · refine ⟨![t j₀, t j₀], fun _ ↦ 0, fun s ↦ ⟨j₀, by fin_cases s <;> rfl⟩,
      fun j ↦ by_contra fun hj ↦ hmem (hother j hj ▸ hmem_t j)⟩

/-- **Circle--line dichotomy for unit-modulus rank-two matrices.**
If a nonempty finite complex matrix `M` has unit-modulus entries and rank at most two,
then either its rows fall into at most two projective types or its columns fall into at
most two projective types, with unit-modulus representatives and scalings.

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Lemma `lem:circle`
(`RankTwoMPUCircuits2026`, Lemma 3). -/
theorem exists_two_projective_row_or_col_types_of_rank_le_two
    {m n : Type*} [Finite m] [Finite n] [Nonempty m] [Nonempty n]
    (M : Matrix m n ℂ)
    (hunit : ∀ i j, star (M i j) * M i j = 1) (hrank : M.rank ≤ 2) :
    (∃ (p : m → Fin 2) (g : m → ℂ) (r : Fin 2 → n → ℂ),
      (∀ i, star (g i) * g i = 1) ∧ (∀ s j, star (r s j) * r s j = 1) ∧
      ∀ i j, M i j = g i * r (p i) j) ∨
    (∃ (q : n → Fin 2) (h : n → ℂ) (c : Fin 2 → m → ℂ),
      (∀ j, star (h j) * h j = 1) ∧ (∀ s i, star (c s i) * c s i = 1) ∧
      ∀ i j, M i j = c (q j) i * h j) := by
  classical
  have := Fintype.ofFinite n
  obtain ⟨i₀⟩ := ‹Nonempty m›; obtain ⟨j₀⟩ := ‹Nonempty n›
  have hrow0_ne : M.row i₀ ≠ 0 := fun h0 ↦ by
    have hz : M i₀ j₀ = 0 := congrFun h0 j₀
    have := hunit i₀ j₀; rw [hz, star_zero, zero_mul] at this; exact zero_ne_one this
  by_cases h1 : ∀ i : m, M.row i ∈ Submodule.span ℂ ({M.row i₀} : Set (n → ℂ))
  · left
    choose g hg using fun i ↦ Submodule.mem_span_singleton.mp (h1 i)
    refine ⟨fun _ ↦ 0, g, fun _ j ↦ M i₀ j, fun i ↦ ?_, fun _ j ↦ hunit i₀ j,
      fun i j ↦ (congrFun (hg i) j).symm⟩
    exact star_mul_self_of_mul_unit (hunit i₀ j₀)
      (by rw [show g i * M i₀ j₀ = M i j₀ from congrFun (hg i) j₀]; exact hunit i j₀)
  · push Not at h1; obtain ⟨i₁, hi₁⟩ := h1
    have hli : LinearIndependent ℂ ![M.row i₀, M.row i₁] := by
      rw [Fintype.linearIndependent_iff]; intro f hf; rw [Fin.sum_univ_two] at hf
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hf
      have hf1 : f 1 = 0 := by_contra fun hne ↦ hi₁ <| Submodule.mem_span_singleton.mpr
        ⟨-(f 1)⁻¹ * f 0, by
          rw [show -(f 1)⁻¹ * f 0 = (f 1)⁻¹ * -(f 0) by ring, mul_smul, neg_smul,
            ← eq_neg_of_add_eq_zero_right hf, smul_smul, inv_mul_cancel₀ hne, one_smul]⟩
      have hf0 : f 0 = 0 :=
        (smul_eq_zero.mp (by rwa [hf1, zero_smul, add_zero] at hf)).resolve_right hrow0_ne
      intro k; fin_cases k <;> assumption
    have hspan_eq : Submodule.span ℂ (Set.range M.row) =
        Submodule.span ℂ ({M.row i₀, M.row i₁} : Set (n → ℂ)) := by
      have hle : Submodule.span ℂ ({M.row i₀, M.row i₁} : Set (n → ℂ)) ≤
          Submodule.span ℂ (Set.range M.row) := Submodule.span_le.mpr fun x hx ↦ by
        rcases hx with rfl | rfl
        · exact Submodule.subset_span ⟨i₀, rfl⟩
        · exact Submodule.subset_span ⟨i₁, rfl⟩
      have hdim2 : Module.finrank ℂ
          (Submodule.span ℂ ({M.row i₀, M.row i₁} : Set (n → ℂ))) = 2 := by
        have hrange :
            ({M.row i₀, M.row i₁} : Set (n → ℂ)) = Set.range ![M.row i₀, M.row i₁] := by
          ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_insert_iff,
            Set.mem_singleton_iff]; tauto
        rw [hrange, finrank_span_eq_card hli, Fintype.card_fin]
      exact (Submodule.eq_of_le_of_finrank_le hle
        (by rw [Matrix.finrank_span_range_row, hdim2]; exact hrank)).symm
    have hpair : ∀ i : m, ∃ a b : ℂ, ∀ j : n,
        M i j = a * M i₀ j + b * M i₁ j := fun i ↦ by
      have hmem : M.row i ∈ Submodule.span ℂ ({M.row i₀, M.row i₁} : Set (n → ℂ)) :=
        hspan_eq ▸ Submodule.subset_span ⟨i, rfl⟩
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
      exact ⟨a, b, fun j ↦ by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hab j).symm⟩
    choose a b hab using hpair
    let t : n → ℂ := fun j ↦ M i₁ j * star (M i₀ j)
    have hstar0 : ∀ j, star (star (M i₀ j)) * star (M i₀ j) = 1 := fun j ↦ by
      rw [star_star, mul_comm]; exact hunit i₀ j
    have ht_unit : ∀ j, star (t j) * t j = 1 := fun j ↦
      star_mul_self_mul (hunit i₁ j) (hstar0 j)
    have hM_t : ∀ i j, M i j * star (M i₀ j) = a i + b i * t j := fun i j ↦ by
      rw [hab i j, add_mul, mul_assoc, mul_assoc, mul_comm (M i₀ j), hunit i₀ j, mul_one]
    have hnorm_ab : ∀ i j, star (a i + b i * t j) * (a i + b i * t j) = 1 := fun i j ↦ by
      rw [← hM_t i j]; exact star_mul_self_mul (hunit i j) (hstar0 j)
    by_cases hcard : (Finset.univ.image t).card ≤ 2
    · right
      obtain ⟨μ, q, hμ_mem, hq⟩ := exists_fin2_cover_of_card_le_two t hcard
      refine ⟨q, fun j ↦ M i₀ j, fun s i ↦ a i + b i * μ s,
        fun j ↦ hunit i₀ j, fun s i ↦ ?_, fun i j ↦ ?_⟩
      · obtain ⟨j, hj⟩ := hμ_mem s; dsimp only; rw [← hj]; exact hnorm_ab i j
      · dsimp only; rw [← hq j, ← hM_t i j, mul_assoc, hunit i₀ j, mul_one]
    · left
      obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23⟩ :=
        Finset.two_lt_card.mp (by omega : 2 < (Finset.univ.image t).card)
      obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp hx₁
      obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp hx₂
      obtain ⟨j₃, _, hj₃⟩ := Finset.mem_image.mp hx₃
      have hab_zero : ∀ i, a i = 0 ∨ b i = 0 := fun i ↦ by
        have hlin : ∀ j, (star (a i) * b i) * t j + star (star (a i) * b i) * star (t j) =
            1 - star (a i) * a i - star (b i) * b i := fun j ↦ by
          have h1' := hnorm_ab i j; have htj := ht_unit j
          simp only [star_add, star_mul', star_star] at h1' ⊢
          linear_combination h1' - star (b i) * b i * htj
        exact (mul_eq_zero.mp (eq_zero_of_three_unit_circle_line (ht_unit j₁) (ht_unit j₂)
          (ht_unit j₃) (hj₁.trans_ne (h12.trans_eq hj₂.symm))
          (hj₁.trans_ne (h13.trans_eq hj₃.symm)) (hj₂.trans_ne (h23.trans_eq hj₃.symm))
          (hlin j₁) (hlin j₂) (hlin j₃))).imp star_eq_zero.mp id
      refine ⟨fun i ↦ if b i = 0 then 0 else 1, fun i ↦ if b i = 0 then a i else b i,
        ![M.row i₀, M.row i₁], fun i ↦ ?_, fun s j ↦ by fin_cases s <;> exact hunit _ j,
        fun i j ↦ ?_⟩
      · by_cases hb : b i = 0
        · simp only [hb, ↓reduceIte]; simpa [hb] using hnorm_ab i j₀
        · simp only [hb, ↓reduceIte]
          exact star_mul_self_of_mul_unit (ht_unit j₀)
            (by simpa [(hab_zero i).resolve_right hb] using hnorm_ab i j₀)
      · by_cases hb : b i = 0
        · simp [hb, hab i j]
        · simp [hb, (hab_zero i).resolve_right hb, hab i j]

/-! ### Two controlled sectors in the Schmidt spaces -/

/-- A bipartite operator admits a two-sector controlled decomposition with unitary
first-factor operators in the first Schmidt space, unitary sum and difference
second-factor operators in the second Schmidt space, and Hermitian involution
`R = (B₀ + B₁)ᴴ * (B₀ - B₁)`.

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Lemma `lem:two-sectors`. -/
def HasTwoControlledSectors {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (U : Matrix (m × n) (m × n) ℂ) : Prop :=
  ∃ (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ),
    A₀ ∈ unitaryGroup m ℂ ∧ A₁ ∈ unitaryGroup m ℂ ∧
    U = A₀ ⊗ₖ B₀ + A₁ ⊗ₖ B₁ ∧
    B₀ + B₁ ∈ unitaryGroup n ℂ ∧ B₀ - B₁ ∈ unitaryGroup n ℂ ∧
    ((B₀ + B₁)ᴴ * (B₀ - B₁)).IsHermitian ∧
    ((B₀ + B₁)ᴴ * (B₀ - B₁)) * ((B₀ + B₁)ᴴ * (B₀ - B₁)) = 1 ∧
    A₀ ∈ operatorBlockSpan (U.reindex (Equiv.prodComm m n) (Equiv.prodComm m n)) ∧
    A₁ ∈ operatorBlockSpan (U.reindex (Equiv.prodComm m n) (Equiv.prodComm m n)) ∧
    B₀ + B₁ ∈ operatorBlockSpan U ∧ B₀ - B₁ ∈ operatorBlockSpan U

private theorem operatorBlockSpan_eq_span_fin2_of_rank_two
    {m n : Type*} [Fintype m] [Finite n]
    {U : Matrix (m × n) (m × n) ℂ} (hrank : operatorSchmidtRank U = 2)
    (A : Fin 2 → Matrix m m ℂ) (B : Fin 2 → Matrix n n ℂ)
    (hU : U = A 0 ⊗ₖ B 0 + A 1 ⊗ₖ B 1) :
    operatorBlockSpan U = Submodule.span ℂ (Set.range B) := by
  have hle : operatorBlockSpan U ≤ Submodule.span ℂ (Set.range B) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩; dsimp only
    rw [show operatorBlock U i j = A 0 i j • B 0 + A 1 i j • B 1 by
      ext k l; simp [operatorBlock, hU]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hdim : Module.finrank ℂ (Submodule.span ℂ (Set.range B)) ≤
      Module.finrank ℂ (operatorBlockSpan U) := by
    rw [← operatorSchmidtRank_eq_finrank_operatorBlockSpan, hrank]
    change (Set.range B).finrank ℂ ≤ 2
    simpa only [Fintype.card_fin] using finrank_range_le_card (R := ℂ) B
  exact Submodule.eq_of_le_of_finrank_le hle hdim

private theorem hasTwoControlledSectors_of_diagonal_col_types
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (U : Matrix (m × n) (m × n) ℂ) (hrank : operatorSchmidtRank U = 2)
    (LA RA : unitaryGroup m ℂ) (LB RB : unitaryGroup n ℂ) (M : Matrix m n ℂ)
    (hU_fac : U = ((LA : Matrix m m ℂ) ⊗ₖ (LB : Matrix n n ℂ)) *
        diagonal (fun p : m × n ↦ M p.1 p.2) *
        ((RA : Matrix m m ℂ) ⊗ₖ (RB : Matrix n n ℂ)))
    (q : n → Fin 2) (h : n → ℂ) (c : Fin 2 → m → ℂ)
    (hh : ∀ j, star (h j) * h j = 1) (hc : ∀ s i, star (c s i) * c s i = 1)
    (hM : ∀ i j, M i j = c (q j) i * h j) : HasTwoControlledSectors U := by
  let LAm : Matrix m m ℂ := LA; let RAm : Matrix m m ℂ := RA
  let LBm : Matrix n n ℂ := LB; let RBm : Matrix n n ℂ := RB
  let A : Fin 2 → Matrix m m ℂ := fun s ↦ LAm * diagonal (c s) * RAm
  let P : Fin 2 → Matrix n n ℂ :=
    fun s ↦ diagonal (fun j ↦ if q j = s then (1 : ℂ) else 0)
  let B : Fin 2 → Matrix n n ℂ := fun s ↦ LBm * diagonal h * P s * RBm
  have hA_u : ∀ s, A s ∈ unitaryGroup m ℂ := fun s ↦
    mul_mem (mul_mem LA.property (diagonal_mem_unitaryGroup_of_star_mul_self (hc s))) RA.property
  have hU_eq : U = A 0 ⊗ₖ B 0 + A 1 ⊗ₖ B 1 := by
    have hmid : diagonal (fun p : m × n ↦ M p.1 p.2) =
        diagonal (c 0) ⊗ₖ (diagonal h * P 0) + diagonal (c 1) ⊗ₖ (diagonal h * P 1) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [P, diagonal_mul_diagonal, Matrix.add_apply, kroneckerMap_apply, diagonal_apply,
        Prod.mk.injEq]
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
      · subst hi; subst hj; rcases fin2_eq_zero_or_one (q j₁) with hq | hq <;> simp [hM, hq]
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
    rw [hU_fac, hmid, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [A, B, LAm, RAm, LBm, RBm, Matrix.mul_assoc]
  let S : Matrix n n ℂ := diagonal (fun j ↦ if q j = 0 then (1 : ℂ) else -1)
  have hP_add : P 0 + P 1 = 1 := by
    rw [← diagonal_one, diagonal_add]; congr 1; funext j
    rcases fin2_eq_zero_or_one (q j) with hq | hq <;> simp [hq]
  have hP_sub : P 0 - P 1 = S := by
    rw [diagonal_sub]; congr 1; funext j
    rcases fin2_eq_zero_or_one (q j) with hq | hq <;> simp [hq]
  have hS_herm : S.IsHermitian := by
    change Sᴴ = S; rw [diagonal_conjTranspose]; congr 1; funext j
    by_cases hq : q j = 0 <;> simp [hq]
  have hS_sq : S * S = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext j; split_ifs <;> simp
  have hS_u : S ∈ unitaryGroup n ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hS_herm.eq, hS_sq]
  have hBplus_eq : B 0 + B 1 = LBm * diagonal h * RBm := by
    simp only [B, ← Matrix.add_mul, ← Matrix.mul_add, hP_add, Matrix.mul_one]
  have hBminus_eq : B 0 - B 1 = LBm * diagonal h * S * RBm := by
    simp only [B, ← Matrix.sub_mul, ← Matrix.mul_sub, hP_sub]
  have hdh_u : diagonal h ∈ unitaryGroup n ℂ := diagonal_mem_unitaryGroup_of_star_mul_self hh
  have hR_eq : (B 0 + B 1)ᴴ * (B 0 - B 1) = RBmᴴ * S * RBm := by
    rw [hBplus_eq, hBminus_eq]
    calc (LBm * diagonal h * RBm)ᴴ * (LBm * diagonal h * S * RBm)
        = RBmᴴ * ((diagonal h)ᴴ * ((LBmᴴ * LBm) * diagonal h)) * S * RBm := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = RBmᴴ * S * RBm := by
          rw [unitary_conjTranspose_mul LB, Matrix.one_mul,
            unitary_conjTranspose_mul ⟨diagonal h, hdh_u⟩, Matrix.mul_one]
  have hR_herm : ((B 0 + B 1)ᴴ * (B 0 - B 1)).IsHermitian := by
    rw [hR_eq]; change (RBmᴴ * S * RBm)ᴴ = _
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hS_herm.eq, Matrix.mul_assoc]
  have hR_sq : ((B 0 + B 1)ᴴ * (B 0 - B 1)) * ((B 0 + B 1)ᴴ * (B 0 - B 1)) = 1 := by
    rw [hR_eq]
    calc (RBmᴴ * S * RBm) * (RBmᴴ * S * RBm)
        = RBmᴴ * (S * ((RBm * RBmᴴ) * S)) * RBm := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [unitary_mul_conjTranspose RB, Matrix.one_mul, hS_sq, Matrix.mul_one,
            unitary_conjTranspose_mul RB]
  have hB_span_eq := operatorBlockSpan_eq_span_fin2_of_rank_two hrank A B hU_eq
  have hA_span_eq := operatorBlockSpan_eq_span_fin2_of_rank_two
    (by rw [operatorSchmidtRank_reindex_prodComm, hrank]) B A
    (by ext ⟨k, i⟩ ⟨l, j⟩; simp [reindex_apply, hU_eq, mul_comm])
  have hB0_mem : B 0 ∈ operatorBlockSpan U := hB_span_eq ▸ Submodule.subset_span ⟨0, rfl⟩
  have hB1_mem : B 1 ∈ operatorBlockSpan U := hB_span_eq ▸ Submodule.subset_span ⟨1, rfl⟩
  exact ⟨A 0, A 1, B 0, B 1, hA_u 0, hA_u 1, hU_eq,
    hBplus_eq ▸ mul_mem (mul_mem LB.property hdh_u) RB.property,
    hBminus_eq ▸ mul_mem (mul_mem (mul_mem LB.property hdh_u) hS_u) RB.property,
    hR_herm, hR_sq, hA_span_eq ▸ Submodule.subset_span ⟨0, rfl⟩,
    hA_span_eq ▸ Submodule.subset_span ⟨1, rfl⟩,
    Submodule.add_mem _ hB0_mem hB1_mem, Submodule.sub_mem _ hB0_mem hB1_mem⟩

/-- **Two controlled sectors in the Schmidt spaces.**
Every bipartite unitary `U` of operator Schmidt rank two admits, after possibly
interchanging the two tensor factors, a decomposition `U = A₀ ⊗ B₀ + A₁ ⊗ B₁`
with unitaries `A₀, A₁` in the first Schmidt space, unitaries `B± = B₀ ± B₁`
in the second Schmidt space, and Hermitian involution `R = B₊ᴴ * B₋`.

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Lemma `lem:two-sectors`. -/
theorem exists_two_controlled_sectors_of_operatorSchmidtRank_two
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (U : Matrix (m × n) (m × n) ℂ)
    (hU : U ∈ unitaryGroup (m × n) ℂ) (hrank : operatorSchmidtRank U = 2) :
    HasTwoControlledSectors U ∨
      HasTwoControlledSectors (U.reindex (Equiv.prodComm m n) (Equiv.prodComm m n)) := by
  have ⟨hm_ne, hn_ne⟩ :=
    nonempty_of_operatorSchmidtRank_pos (by omega : 0 < operatorSchmidtRank U)
  obtain ⟨LA, RA, LB, RB, M, hM_unit, hM_rank, hU_fac⟩ :=
    exists_local_unitary_diagonal_of_operatorSchmidtRank_two U hU hrank
  rcases exists_two_projective_row_or_col_types_of_rank_le_two M hM_unit hM_rank.le with
    ⟨p, g, r, hg, hr, hM⟩ | ⟨q, h, c, hh, hc, hM⟩
  · right
    have hswap_fac : U.reindex (Equiv.prodComm m n) (Equiv.prodComm m n) =
        ((LB : Matrix n n ℂ) ⊗ₖ (LA : Matrix m m ℂ)) *
        diagonal (fun x : n × m ↦ Mᵀ x.1 x.2) *
        ((RB : Matrix n n ℂ) ⊗ₖ (RA : Matrix m m ℂ)) := by
      ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩; rw [hU_fac]
      simp only [reindex_apply, submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
        Prod.swap_prod_mk]
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [mul_diagonal, kroneckerMap_apply, transpose_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    exact hasTwoControlledSectors_of_diagonal_col_types _
      (by rw [operatorSchmidtRank_reindex_prodComm, hrank])
      LB RB LA RA Mᵀ hswap_fac p g r hg hr (fun j i ↦ by rw [transpose_apply, hM i j, mul_comm])
  · left
    exact hasTwoControlledSectors_of_diagonal_col_types U hrank LA RA LB RB M hU_fac q h c hh hc hM

end Matrix

end
