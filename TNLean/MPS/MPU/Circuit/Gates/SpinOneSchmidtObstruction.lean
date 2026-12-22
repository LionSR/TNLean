/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.OperatorSchmidt.Basic
import QICLean.Algebra.SpinCover.Basic
import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.LinearCombination

/-!
# A Schmidt space without a basis of unitary matrices

The Cartesian spin-one matrices give a six-dimensional bipartite reflection.
Its left operator space consists of scalar matrices plus complex skew-symmetric
matrices. The only unitary matrices in that space are scalar matrices. Thus a
recursive construction for arbitrary matrix product unitaries cannot require
that the Schmidt factors themselves form a basis of unitary matrices.

The mathematical argument is recorded in
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

open scoped Matrix BigOperators Kronecker

open Matrix

namespace MPUSchmidtObstruction

noncomputable section

/-- The Cartesian spin-one angular momentum matrices. -/
def spinOne : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => !![0, 0, 0; 0, 0, -Complex.I; 0, Complex.I, 0]
  | 1 => !![0, 0, Complex.I; 0, 0, 0; -Complex.I, 0, 0]
  | 2 => !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]

/-- The spin-one/spin-half coupling, with Pauli rather than spin-half normalization. -/
def coupling : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ :=
  ∑ k : Fin 3, (spinOne k).kronecker (SpinCover.pauli k)

/-- The reflection with eigenvalues `1` and `-1` on the two total-spin sectors. -/
def reflection : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ :=
  (1 / 3 : ℂ) • (1 + (2 : ℂ) • coupling)

/-- The spin-one matrices with Gaussian integer entries. -/
private def gaussianSpinOne : Fin 3 → Matrix (Fin 3) (Fin 3) GaussianInt
  | 0 => !![0, 0, 0; 0, 0, ⟨0, -1⟩; 0, ⟨0, 1⟩, 0]
  | 1 => !![0, 0, ⟨0, 1⟩; 0, 0, 0; ⟨0, -1⟩, 0, 0]
  | 2 => !![0, ⟨0, -1⟩, 0; ⟨0, 1⟩, 0, 0; 0, 0, 0]

/-- The Pauli matrices with Gaussian integer entries. -/
private def gaussianPauli : Fin 3 → Matrix (Fin 2) (Fin 2) GaussianInt
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, ⟨0, -1⟩; ⟨0, 1⟩, 0]
  | 2 => !![1, 0; 0, -1]

/-- The spin coupling with Gaussian integer entries. -/
private def gaussianCoupling : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) GaussianInt :=
  Matrix.of fun p q ↦ ∑ k : Fin 3, gaussianSpinOne k p.1 q.1 * gaussianPauli k p.2 q.2

private theorem gaussianCoupling_conjTranspose : gaussianCouplingᴴ = gaussianCoupling := by
  decide +kernel

private theorem gaussianCoupling_sq :
    ∀ p q, ∑ r, gaussianCoupling p r * gaussianCoupling r q =
      2 * (if p = q then 1 else 0) - gaussianCoupling p q := by
  decide +kernel

private theorem coupling_apply (p q : Fin 3 × Fin 2) :
    coupling p q = GaussianInt.toComplex (gaussianCoupling p q) := by
  have hs (k i j : Fin 3) : spinOne k i j = GaussianInt.toComplex (gaussianSpinOne k i j) := by
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [spinOne, gaussianSpinOne, GaussianInt.toComplex_def]
  have hp (k : Fin 3) (i j : Fin 2) :
      SpinCover.pauli k i j = GaussianInt.toComplex (gaussianPauli k i j) := by
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [gaussianPauli, GaussianInt.toComplex_def]
  simp only [coupling, gaussianCoupling, Matrix.sum_apply, Matrix.of_apply, map_sum, map_mul,
    ← hs, ← hp]
  rfl

/-- The spin coupling is Hermitian. -/
theorem coupling_conjTranspose : couplingᴴ = coupling := by
  ext p q
  have h : star (gaussianCoupling q p) = gaussianCoupling p q :=
    congrFun (congrFun gaussianCoupling_conjTranspose p) q
  rw [Matrix.conjTranspose_apply, coupling_apply, coupling_apply, ← h, GaussianInt.toComplex_star]
  rfl

/-- The spin coupling satisfies its quadratic minimal-polynomial identity. -/
theorem coupling_sq : coupling * coupling = (2 : ℂ) • 1 - coupling := by
  ext p q
  have h := congrArg GaussianInt.toComplex (gaussianCoupling_sq p q)
  simp only [map_sum, map_mul, map_sub, ← coupling_apply, apply_ite GaussianInt.toComplex,
    map_one, map_zero, map_ofNat] at h
  rw [Matrix.mul_apply, h, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

/-- The bipartite reflection is unitary. -/
theorem reflection_mem_unitaryGroup :
    reflection ∈ Matrix.unitaryGroup (Fin 3 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hr : reflectionᴴ = reflection := by
    simp [reflection, coupling_conjTranspose]
  rw [hr]
  unfold reflection
  simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one,
    coupling_sq]
  module

/-- A scalar matrix plus an arbitrary complex skew-symmetric three-dimensional matrix. -/
def scalarSkew (a : ℂ) (v : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![a, -v 2, v 1; v 2, a, -v 0; -v 1, v 0, a]

private theorem scalarSkew_zero (a : ℂ) : scalarSkew a 0 = a • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalarSkew]

private theorem spinOne_eq_scalarSkew (k : Fin 3) :
    spinOne k = scalarSkew 0 (fun j ↦ if j = k then Complex.I else 0) := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [scalarSkew, spinOne]

/-- The skew coefficient vector is an eigenvector of the scalar-plus-skew matrix. -/
theorem scalarSkew_mulVec (a : ℂ) (v : Fin 3 → ℂ) : scalarSkew a v *ᵥ v = a • v := by
  ext i
  fin_cases i <;> simp [scalarSkew, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
private theorem unitary_preserves_star_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (hX : X ∈ unitaryGroup n ℂ) (v : n → ℂ) :
    star (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = star v ⬝ᵥ v := by
  rw [Matrix.star_mulVec, dotProduct_mulVec, vecMul_vecMul,
    ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hX, vecMul_one]
/-- A scalar-plus-skew-symmetric three-dimensional unitary has zero skew part. -/
theorem eq_zero_of_scalarSkew_mem_unitaryGroup (a : ℂ) (v : Fin 3 → ℂ)
    (h : scalarSkew a v ∈ unitaryGroup (Fin 3) ℂ) : v = 0 := by
  have hi := unitary_preserves_star_dotProduct (scalarSkew a v) h v
  rw [scalarSkew_mulVec] at hi
  simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hi
  have hic := congrArg Complex.re hi
  simp only [RCLike.star_def, dotProduct, Pi.star_apply, Fin.sum_univ_three,
    Fin.isValue, Complex.mul_re, Complex.conj_re, Complex.add_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add, Complex.add_im, Complex.mul_im] at hic
  have hrel : (Complex.normSq a - 1) *
      (Complex.normSq (v 0) + Complex.normSq (v 1) + Complex.normSq (v 2)) = 0 := by
    simp only [Complex.normSq_apply]
    linear_combination hic
  have hgram := Matrix.mem_unitaryGroup_iff'.mp h
  have h00 := congrArg Complex.re (congrFun (congrFun hgram 0) 0)
  have h11 := congrArg Complex.re (congrFun (congrFun hgram 1) 1)
  simp only [scalarSkew, Fin.isValue, star_eq_conjTranspose, Matrix.mul_apply,
    conjTranspose_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    RCLike.star_def, Fin.sum_univ_three, cons_val_one, cons_val, map_neg, mul_neg,
    neg_mul, neg_neg, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    sub_neg_eq_add, one_apply_eq, Complex.one_re] at h00 h11
  have h00' : Complex.normSq a + Complex.normSq (v 2) + Complex.normSq (v 1) = 1 := by
    simpa [Complex.normSq_apply] using h00
  have h11' : Complex.normSq (v 2) + Complex.normSq a + Complex.normSq (v 0) = 1 := by
    simpa [Complex.normSq_apply] using h11
  have hn0 := Complex.normSq_nonneg (v 0)
  have hn1 := Complex.normSq_nonneg (v 1)
  have hn2 := Complex.normSq_nonneg (v 2)
  have hs : Complex.normSq (v 0) + Complex.normSq (v 1) + Complex.normSq (v 2) = 0 := by
    rcases mul_eq_zero.mp hrel with ha | hs
    · have ha' := sub_eq_zero.mp ha
      linarith
    · exact hs
  have hv0 : Complex.normSq (v 0) = 0 := by linarith
  have hv1 : Complex.normSq (v 1) = 0 := by linarith
  have hv2 : Complex.normSq (v 2) = 0 := by linarith
  ext i
  apply Complex.normSq_eq_zero.mp
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2
/-- The linear parametrization of the scalar-plus-skew-symmetric operator space. -/
def scalarSkewLinearMap : (ℂ × (Fin 3 → ℂ)) →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ where
  toFun p := scalarSkew p.1 p.2
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scalarSkew] <;> ring
  map_smul' c p := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scalarSkew]

private theorem spinOne_eq_map (k : Fin 3) :
    spinOne k = scalarSkewLinearMap (0, Pi.single k Complex.I) := by
  rw [spinOne_eq_scalarSkew]
  exact congrArg (scalarSkew 0) (funext fun j ↦ (Pi.single_apply k Complex.I j).symm)

/-- The left operator space of the spin-one/spin-half reflection. -/
def leftOperatorSpace : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) := scalarSkewLinearMap.range

/-- Every unitary matrix in the left operator space is scalar. -/
theorem eq_smul_one_of_mem_leftOperatorSpace_of_unitary (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : X ∈ leftOperatorSpace)
    (hu : X ∈ unitaryGroup (Fin 3) ℂ) : ∃ a : ℂ, X = a • 1 := by
  obtain ⟨⟨a, v⟩, h⟩ := hX
  change scalarSkew a v = X at h
  have hv := eq_zero_of_scalarSkew_mem_unitaryGroup a v (h ▸ hu)
  exact ⟨a, by rw [← h, hv, scalarSkew_zero]⟩

/-- The first Cartesian spin matrix belongs to the left operator space. -/
theorem spinOne_zero_mem_leftOperatorSpace : spinOne 0 ∈ leftOperatorSpace := by
  exact ⟨_, (spinOne_eq_map 0).symm⟩

/-- The left operator space is not spanned by its unitary matrices. -/
theorem leftOperatorSpace_not_spanned_by_unitaries :
    Submodule.span ℂ {X | X ∈ leftOperatorSpace ∧ X ∈ unitaryGroup (Fin 3) ℂ} ≠
      leftOperatorSpace := by
  intro heq
  have hle : Submodule.span ℂ {X | X ∈ leftOperatorSpace ∧ X ∈ unitaryGroup (Fin 3) ℂ} ≤
      Submodule.span ℂ {(1 : Matrix (Fin 3) (Fin 3) ℂ)} := by
    apply Submodule.span_le.mpr
    intro X hX
    obtain ⟨a, rfl⟩ := eq_smul_one_of_mem_leftOperatorSpace_of_unitary X hX.1 hX.2
    exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)
  have hspin := hle (heq.symm ▸ spinOne_zero_mem_leftOperatorSpace)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hspin
  have h12 := congrFun (congrFun ha 1) 2
  norm_num [Matrix.one_apply, spinOne] at h12

/-- The four-dimensional operator-space parametrization obtained by adjoining an
identity sector to the reflection. Its active scalar is one third of its added scalar. -/
def paddedScalarSkew (a : ℂ) (v : Fin 3 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![a / 3, -v 2, v 1, 0; v 2, a / 3, -v 0, 0;
    -v 1, v 0, a / 3, 0; 0, 0, 0, a]

private theorem paddedScalarSkew_castSucc_castSucc (a : ℂ) (v : Fin 3 → ℂ) (i j : Fin 3) :
    paddedScalarSkew a v i.castSucc j.castSucc = scalarSkew (a / 3) v i j := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem paddedScalarSkew_castSucc_last (a : ℂ) (v : Fin 3 → ℂ) (i : Fin 3) :
    paddedScalarSkew a v i.castSucc 3 = 0 := by
  fin_cases i <;> rfl

private theorem paddedScalarSkew_last_castSucc (a : ℂ) (v : Fin 3 → ℂ) (j : Fin 3) :
    paddedScalarSkew a v 3 j.castSucc = 0 := by
  fin_cases j <;> rfl

private theorem paddedScalarSkew_last_last (a : ℂ) (v : Fin 3 → ℂ) :
    paddedScalarSkew a v 3 3 = a := rfl

/-- No matrix in the padded scalar-plus-skew operator space is unitary. -/
theorem paddedScalarSkew_not_mem_unitaryGroup (a : ℂ) (v : Fin 3 → ℂ) :
    paddedScalarSkew a v ∉ unitaryGroup (Fin 4) ℂ := by
  intro h
  have hg := mem_unitaryGroup_iff'.mp h
  have ht : scalarSkew (a / 3) v ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    have hij := congrFun (congrFun hg i.castSucc) j.castSucc
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_castSucc] at hij
    simp only [Matrix.conjTranspose_apply, paddedScalarSkew_castSucc_castSucc,
      show Fin.last 3 = 3 from rfl, paddedScalarSkew_last_castSucc, mul_zero, add_zero,
      Matrix.one_apply, Fin.castSucc_inj] at hij
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hij
  have hv := eq_zero_of_scalarSkew_mem_unitaryGroup (a / 3) v ht
  have h00 := congrArg Complex.re (congrFun (congrFun hg 0) 0)
  have h33 := congrArg Complex.re (congrFun (congrFun hg 3) 3)
  simp only [paddedScalarSkew, hv, Fin.isValue, Pi.zero_apply, neg_zero,
    star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, of_apply, cons_val',
    cons_val_zero, cons_val_fin_one, RCLike.star_def, Fin.sum_univ_four, map_div₀,
    cons_val_one, map_zero, mul_zero, add_zero, cons_val, Complex.mul_re,
    Complex.div_ofNat_re, Complex.div_ofNat_im, one_apply_eq, Complex.one_re,
    zero_add, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add] at h00 h33
  change (star a / star (3 : ℂ)).re * (a.re / 3) -
    (star a / star (3 : ℂ)).im * (a.im / 3) = 1 at h00
  norm_num [Complex.star_def] at h00
  nlinarith

/-- The linear parametrization of the left operator space of the qubit embedding. -/
def paddedScalarSkewLinearMap :
    (ℂ × (Fin 3 → ℂ)) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun p := paddedScalarSkew p.1 p.2
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [paddedScalarSkew] <;> ring
  map_smul' c p := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [paddedScalarSkew] <;> ring

/-- The left operator space obtained after adjoining the identity sector. -/
def qubitLeftOperatorSpace : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) :=
  paddedScalarSkewLinearMap.range

/-- The left operator space of the qubit embedding contains no unitary matrix. -/
theorem not_mem_unitaryGroup_of_mem_qubitLeftOperatorSpace
    (X : Matrix (Fin 4) (Fin 4) ℂ) (hX : X ∈ qubitLeftOperatorSpace) :
    X ∉ unitaryGroup (Fin 4) ℂ := by
  obtain ⟨⟨a, v⟩, rfl⟩ := hX
  exact paddedScalarSkew_not_mem_unitaryGroup a v

/-- The Cartesian spin-one matrices with a zero fourth row and column. -/
def paddedSpinOne (k : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  paddedScalarSkew 0 (fun j => if j = k then Complex.I else 0)

private theorem paddedSpinOne_eq_map (k : Fin 3) :
    paddedSpinOne k = paddedScalarSkewLinearMap (0, Pi.single k Complex.I) :=
  congrArg (paddedScalarSkew 0) (funext fun j ↦ (Pi.single_apply k Complex.I j).symm)

/-- The three-qubit reflection obtained by adjoining an identity sector. -/
def qubitReflection : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
  (paddedScalarSkew 1 0).kronecker 1 + (2 / 3 : ℂ) •
    ∑ k : Fin 3, (paddedSpinOne k).kronecker (SpinCover.pauli k)

/-- The embedded three-qubit reflection is unitary. -/
theorem qubitReflection_mem_unitaryGroup :
    qubitReflection ∈ unitaryGroup (Fin 4 × Fin 2) ℂ := by
  let f : ((Fin 3 × Fin 2) ⊕ Fin 2) → Fin 4 × Fin 2 :=
    Sum.elim (fun p => (p.1.castSucc, p.2)) (fun j => (3, j))
  have hf : Function.Bijective f := by
    dsimp only [f]
    decide +kernel
  let e := Equiv.ofBijective f hf
  have hd : fromBlocks reflection 0 0 (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈
      unitaryGroup ((Fin 3 × Fin 2) ⊕ Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose,
      fromBlocks_multiply]
    have hr : reflection * reflectionᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using
        mem_unitaryGroup_iff.mp reflection_mem_unitaryGroup
    simp [hr, ← Matrix.fromBlocks_one]
  have hm : reindex e.symm e.symm qubitReflection =
      fromBlocks reflection 0 0 (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext a b
    have hsub : reindex e.symm e.symm qubitReflection a b = qubitReflection (f a) (f b) := rfl
    have happly (i k : Fin 4) (j l : Fin 2) : qubitReflection (i, j) (k, l) =
        paddedScalarSkew 1 0 i k * (1 : Matrix (Fin 2) (Fin 2) ℂ) j l +
          (2 / 3 : ℂ) * ∑ m, paddedSpinOne m i k * SpinCover.pauli m j l := by
      simp only [qubitReflection, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul]
      rfl
    rw [hsub]
    rcases a with ⟨i, j⟩ | j <;> rcases b with ⟨k, l⟩ | l <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr, happly, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, paddedSpinOne,
        paddedScalarSkew_castSucc_castSucc, paddedScalarSkew_castSucc_last,
        paddedScalarSkew_last_castSucc, paddedScalarSkew_last_last, zero_mul, one_mul,
        Finset.sum_const_zero, mul_zero, add_zero]
    have hone : (1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) (i, j) (k, l) =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) i k * (1 : Matrix (Fin 2) (Fin 2) ℂ) j l := by
      rw [← one_kronecker_one]
      rfl
    have hc : coupling (i, j) (k, l) = ∑ m, spinOne m i k * SpinCover.pauli m j l := by
      rw [coupling, Matrix.sum_apply]
      rfl
    simp only [zero_div, ← spinOne_eq_scalarSkew, scalarSkew_zero, reflection, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul, hone, hc]
    ring
  have hu : reindex e.symm e.symm qubitReflection ∈ unitaryGroup _ ℂ := hm.symm ▸ hd
  have hu' := reindex_mem_unitaryGroup e _ hu
  simpa using hu'

end

private def pauliBasis : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => SpinCover.pauli 0
  | 2 => SpinCover.pauli 1
  | 3 => SpinCover.pauli 2

private theorem pauliBasis_independent : LinearIndependent ℂ pauliBasis := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have h00 := congrFun (congrFun hc 0) 0
  have h11 := congrFun (congrFun hc 1) 1
  have h01 := congrFun (congrFun hc 0) 1
  have h10 := congrFun (congrFun hc 1) 0
  norm_num [Fin.sum_univ_four, pauliBasis, Matrix.smul_apply, smul_eq_mul] at h00 h11 h01 h10
  fin_cases k
  · change c 0 = 0
    linear_combination (h00 + h11) / 2
  · change c 1 = 0
    linear_combination (h01 + h10) / 2
  · change c 2 = 0
    linear_combination (Complex.I / 2) * (h01 - h10) + c 2 * Complex.I_sq
  · change c 3 = 0
    linear_combination (h00 - h11) / 2

private theorem leftBasis_independent {n : Type*}
    (F : (ℂ × (Fin 3 → ℂ)) →ₗ[ℂ] Matrix n n ℂ) (hF : Function.Injective F)
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    LinearIndependent ℂ (Fin.cons (F (a, 0)) fun k : Fin 3 ↦ F (0, Pi.single k b)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  rw [Fin.sum_univ_succ] at hc
  simp only [Fin.cons_zero, Fin.cons_succ, ← map_smul, ← map_sum, ← map_add,
    ← F.map_zero] at hc
  have hp := hF hc
  rw [Fin.sum_univ_three] at hp
  refine Fin.cases ?_ (fun u ↦ ?_) k
  · have h := congrArg Prod.fst hp
    simp [smul_eq_mul] at h
    exact h.resolve_right ha
  · have h := congrFun (congrArg Prod.snd hp) u
    fin_cases u <;> norm_num [Pi.single_apply, smul_eq_mul] at h ⊢
    all_goals exact h.resolve_right hb

private theorem pauliBasis_eq_cons (k : Fin 4) :
    pauliBasis k =
      Fin.cons (α := fun _ : Fin 4 ↦ Matrix (Fin 2) (Fin 2) ℂ) 1 SpinCover.pauli k := by
  fin_cases k <;> rfl

private theorem rank_and_leftBlockSpan_of_pauliExpansion {n : Type*} [Fintype n]
    (F : (ℂ × (Fin 3 → ℂ)) →ₗ[ℂ] Matrix n n ℂ) (hF : Function.Injective F)
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {M : Matrix (n × Fin 2) (n × Fin 2) ℂ}
    (hM : M = F (a, 0) ⊗ₖ 1 + ∑ k : Fin 3, F (0, Pi.single k b) ⊗ₖ SpinCover.pauli k) :
    Matrix.operatorSchmidtRank M = 4 ∧
      Matrix.operatorBlockSpan (M.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)) = F.range := by
  classical
  let L : Fin 4 → Matrix n n ℂ := Fin.cons (F (a, 0)) fun k : Fin 3 ↦ F (0, Pi.single k b)
  have hML : M = ∑ k, L k ⊗ₖ pauliBasis k := by
    symm
    rw [Fin.sum_univ_succ, hM]
    simp only [L, pauliBasis_eq_cons, Fin.cons_zero, Fin.cons_succ]
  have hrank : Matrix.operatorSchmidtRank M = 4 := le_antisymm
    (Matrix.operatorSchmidtRank_le_of_hasOperatorSchmidtDecomposition ⟨L, pauliBasis, hML⟩)
    (by simpa only [Fintype.card_fin] using
      (Matrix.card_le_operatorSchmidtRank_of_linearIndependent
        hML (leftBasis_independent F hF ha hb) pauliBasis_independent))
  refine ⟨hrank, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change Matrix.operatorBlock _ i j ∈ F.range
    have hblock : Matrix.operatorBlock
        (M.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)) i j =
        ∑ k, pauliBasis k i j • L k := by
      ext u v
      simp [hML, Matrix.operatorBlock, Matrix.reindex_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, mul_comm]
    rw [hblock]
    apply Submodule.sum_mem
    intro k _
    apply Submodule.smul_mem
    refine Fin.cases ?_ (fun u ↦ ?_) k
    · exact ⟨(a, 0), rfl⟩
    · exact ⟨(0, Pi.single u b), rfl⟩
  · rw [← Matrix.operatorSchmidtRank_eq_finrank_operatorBlockSpan,
      Matrix.operatorSchmidtRank_reindex_prodComm, hrank, LinearMap.finrank_range_of_inj hF]
    simp

private theorem scalarSkewLinearMap_injective : Function.Injective scalarSkewLinearMap := by
  intro p q hpq
  refine Prod.ext ?_ ?_
  · simpa [scalarSkewLinearMap, scalarSkew] using
      congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ ↦ A 0 0) hpq
  · funext i
    fin_cases i
    · simpa [scalarSkewLinearMap, scalarSkew] using
        congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ ↦ A 2 1) hpq
    · simpa [scalarSkewLinearMap, scalarSkew] using
        congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ ↦ A 0 2) hpq
    · simpa [scalarSkewLinearMap, scalarSkew] using
        congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ ↦ A 1 0) hpq

private theorem paddedScalarSkewLinearMap_injective :
    Function.Injective paddedScalarSkewLinearMap := by
  intro p q hpq
  refine Prod.ext ?_ ?_
  · simpa [paddedScalarSkewLinearMap, paddedScalarSkew] using
      congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ ↦ A 3 3) hpq
  · funext i
    fin_cases i
    · simpa [paddedScalarSkewLinearMap, paddedScalarSkew] using
        congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ ↦ A 2 1) hpq
    · simpa [paddedScalarSkewLinearMap, paddedScalarSkew] using
        congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ ↦ A 0 2) hpq
    · simpa [paddedScalarSkewLinearMap, paddedScalarSkew] using
        congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ ↦ A 1 0) hpq

/-- The spin-one reflection has Schmidt rank four, and its left Schmidt space
is the space of scalar-plus-skew matrices. See Section 1 of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem reflection_schmidt_rank_and_leftSpace :
    Matrix.operatorSchmidtRank reflection = 4 ∧
      Matrix.operatorBlockSpan (reflection.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)) =
        leftOperatorSpace := by
  apply rank_and_leftBlockSpan_of_pauliExpansion scalarSkewLinearMap
    scalarSkewLinearMap_injective (a := 1 / 3) (b := (2 / 3) * Complex.I)
  · norm_num
  · exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hscalar : scalarSkewLinearMap (1 / 3, 0) =
      (1 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := scalarSkew_zero _
  have hspin (k : Fin 3) : scalarSkewLinearMap (0, Pi.single k ((2 / 3) * Complex.I)) =
      (2 / 3 : ℂ) • spinOne k := by
    rw [spinOne_eq_map, ← map_smul, Prod.smul_mk, smul_zero, ← Pi.single_smul', smul_eq_mul]
  simp only [reflection, coupling, hscalar, hspin, smul_kronecker, one_kronecker_one, smul_add,
    smul_smul, Finset.smul_sum]
  norm_num

/-- The qubit extension of the spin-one reflection has Schmidt rank four and
left Schmidt space equal to the padded scalar-plus-skew space. See Section 1
of `docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem qubitReflection_schmidt_rank_and_leftSpace :
    Matrix.operatorSchmidtRank qubitReflection = 4 ∧
      Matrix.operatorBlockSpan
        (qubitReflection.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)) =
        qubitLeftOperatorSpace := by
  apply rank_and_leftBlockSpan_of_pauliExpansion paddedScalarSkewLinearMap
    paddedScalarSkewLinearMap_injective (a := 1) (b := (2 / 3) * Complex.I)
  · norm_num
  · exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hspin (k : Fin 3) : paddedScalarSkewLinearMap (0, Pi.single k ((2 / 3) * Complex.I)) =
      (2 / 3 : ℂ) • paddedSpinOne k := by
    rw [paddedSpinOne_eq_map, ← map_smul, Prod.smul_mk, smul_zero, ← Pi.single_smul', smul_eq_mul]
  simp only [qubitReflection, hspin, smul_kronecker, Finset.smul_sum]
  rfl

end MPUSchmidtObstruction
