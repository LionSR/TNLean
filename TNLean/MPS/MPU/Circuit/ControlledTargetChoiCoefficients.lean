/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetChoiRescaling
public import TNLean.MPS.Tensor.VaryingBond.MinimalPhysicalCuts
import TNLean.MPS.MPU.Circuit.ControlledTargetFixedPointContraction
import QICLean.Analysis.Norm.KroneckerOperatorNorm
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Fixed-point evaluation of Choi coefficients

The prefix contraction of an open-boundary tensor is a column vector.
It is updated by the transpose of the next chosen letter. The left
boundary is the exactly represented scalar one, and the unique right
coordinate is the tensor coefficient. Combining this identification
with the fixed-width error bounds gives a uniform approximation of
selected physical operator blocks.

This realizes the Choi coefficient step of Proposition
`prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace MPUCircuit

private theorem norm_rectangular_transpose_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) : ‖Aᵀ‖ = ‖A‖ := by
  have he : (Aᵀ)ᴴ * Aᵀ = (A * Aᴴ)ᵀ := by
    rw [transpose_mul, conjTranspose_transpose_eq_transpose_conjTranspose]
  have hs : ‖Aᵀ‖ * ‖Aᵀ‖ = ‖A‖ * ‖A‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, he, l2_opNorm_transpose]
    have h := l2_opNorm_conjTranspose_mul_self Aᴴ
    simpa only [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] using h
  exact (mul_self_inj_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp hs

end MPUCircuit

namespace OBCChainTensor

open MPUCircuit

variable {d D N : ℕ}

/-- The selected letter acts on a column vector of prefix coefficients. -/
def forwardLetter (A : OBCChainTensor d D N) (k : ℕ) (i : Fin d) :
    Matrix (Fin (A.bondDimNat (k + 1))) (Fin (A.bondDimNat k)) ℂ :=
  if h : k < N then (A.siteTensor ⟨k, h⟩ i)ᵀ else 0

/-- A contractive site remains contractive as a forward column operation. -/
theorem norm_forwardLetter_le_one (A : OBCChainTensor d D N)
    (hA : ∀ i j, ‖A.tensor i j‖ ≤ 1) (k : ℕ) (j : Fin d) : ‖A.forwardLetter k j‖ ≤ 1 := by
  unfold forwardLetter
  split
  · rename_i h
    rw [norm_rectangular_transpose_eq]
    exact (l2_opNorm_submatrix_le_of_injective (A.tensor ⟨k, h⟩ j)
      (Fin.cast_injective _) (Fin.cast_injective _)).trans (hA ⟨k, h⟩ j)
  · simp

/-- The transposed product of the first `k` site matrices along the word `σ`. -/
noncomputable def forwardPrefix (A : OBCChainTensor d D N) (σ : ℕ → Fin d) (k : ℕ) :
    Matrix (Fin (A.bondDimNat 0)) (Fin (A.bondDimNat k)) ℂ :=
  Kraus.Chain.eval (fun _ ↦ Fin d) (fun i ↦ Fin (A.bondDimNat i))
    (fun i j ↦ (A.forwardLetter i.val j)ᵀ) (fun i ↦ σ i.val)

/-- The vector of exact partial coefficients with the left boundary contracted. -/
noncomputable def forwardVector (A : OBCChainTensor d D N) (σ : ℕ → Fin d) (k : ℕ) :
    EuclideanSpace ℂ (Fin (A.bondDimNat k)) :=
  WithLp.toLp 2 (A.forwardPrefix σ k ⟨0, by rw [bondDimNat_zero, A.left_dim]; decide⟩)

/-- Prefix coefficients are updated by the corresponding rectangular letter. -/
theorem forwardVector_succ (A : OBCChainTensor d D N) (σ : ℕ → Fin d) (k : ℕ) :
    A.forwardVector σ (k + 1) = toEuclideanLin (A.forwardLetter k (σ k)) (A.forwardVector σ k) := by
  ext j
  change (A.forwardPrefix σ (k + 1)) _ j = _
  rw [forwardPrefix, Kraus.Chain.eval_succ']
  simp only [Matrix.mul_apply, Matrix.transpose_apply, toLpLin_apply, PiLp.toLp_apply,
    mulVec, dotProduct, forwardVector]
  simp only [forwardPrefix]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- At the left boundary the partial vector is constantly one. -/
theorem forwardVector_zero (A : OBCChainTensor d D N) (σ : ℕ → Fin d) :
    A.forwardVector σ 0 = WithLp.toLp 2 (fun _ : Fin (A.bondDimNat 0) ↦ (1 : ℂ)) := by
  let : Subsingleton (Fin (A.bondDimNat 0)) := Fin.subsingleton_iff_le_one.mpr (by
    rw [bondDimNat_zero, A.left_dim])
  ext j
  simp [forwardVector, forwardPrefix, Subsingleton.elim _ j]

/-- At the unique right boundary the partial vector gives the tensor coefficient. -/
theorem forwardVector_last (A : OBCChainTensor d D N) (σ : ℕ → Fin d) (s : Fin N → Fin d)
    (hs : ∀ j : Fin N, σ j.val = s j) :
    A.forwardVector σ N ⟨0, by rw [bondDimNat_last, A.right_dim]; decide⟩ = A.coeff s := by
  have he : A.forwardPrefix σ N =
      Kraus.Chain.eval (fun _ ↦ Fin d) (fun i ↦ Fin (A.bondDimNat i)) A.siteTensor s := by
    apply Kraus.Chain.eval_congr (fun _ ↦ Fin d) (fun i ↦ Fin (A.bondDimNat i))
    intro i
    simp only [forwardLetter, dite_eq_left i.isLt, transpose_transpose, hs]
  rw [forwardVector, PiLp.toLp_apply, he, coeff, eval, Matrix.submatrix_apply]
  rfl

private theorem norm_forwardVector_le_one (A : OBCChainTensor d D N) (σ : ℕ → Fin d)
    (hA : ∀ i j, ‖A.tensor i j‖ ≤ 1) (k : ℕ) : ‖A.forwardVector σ k‖ ≤ 1 := by
  induction k with
  | zero =>
    rw [forwardVector_zero, EuclideanSpace.norm_eq]
    simp [A.left_dim]
  | succ k ih =>
    rw [forwardVector_succ]
    exact (norm_toEuclideanLin_apply_le_of_norm_le_one
      (A.norm_forwardLetter_le_one hA k _) _).trans ih

/-- The fixed-point contraction through the quantized letters, read at the
right boundary. Values of the extended word beyond the chain are unused. -/
noncomputable def roundedCoefficient (A : OBCChainTensor d D N) (σ : ℕ → Fin d) (w f : ℕ) :
    ComplexWord w :=
  ComplexWord.contract (b := A.bondDimNat) f
    (fun k i j ↦ ComplexWord.quantize w f (A.forwardLetter k (σ k) i j))
    (fun _ ↦ (BitVec.ofInt w (2 ^ f), 0)) N ⟨0, by rw [bondDimNat_last, A.right_dim]; decide⟩

/-- Only the physical letters on the chain affect its rounded coefficient. -/
theorem roundedCoefficient_congr (A : OBCChainTensor d D N) (σ τ : ℕ → Fin d)
    (h : ∀ k : Fin N, σ k.val = τ k.val) (w f : ℕ) :
    A.roundedCoefficient σ w f = A.roundedCoefficient τ w f := by
  have he (k : ℕ) : A.forwardLetter k (σ k) = A.forwardLetter k (τ k) := by
    by_cases hk : k < N
    · rw [h ⟨k, hk⟩]
    · simp [forwardLetter, hk]
  simp only [roundedCoefficient, he]

/-- The fixed-width contraction approximates the coefficient of an actual
open-boundary chain. It starts at the exactly represented left boundary and
ends at the unique right boundary. -/
theorem norm_decode_roundedCoefficient_sub_le (A : OBCChainTensor d D N)
    (hA : ∀ i j, ‖A.tensor i j‖ ≤ 1) (σ : ℕ → Fin d) (s : Fin N → Fin d)
    (hs : ∀ j : Fin N, σ j.val = s j) (w f : ℕ) (hf : 1 ≤ f)
    (hcoeff : 2 * ((2 ^ f : ℝ) + 1) < 2 ^ w) (hwidth : (2 : ℤ) ^ (2 * f + 4) * D < 2 ^ w) :
    let κ := 2 * (2 ^ f : ℝ)⁻¹
    let E := ((D : ℝ) + Real.sqrt D) * κ * N * Real.exp 1
    N * ((D : ℝ) * κ) ≤ 1 → E ≤ 1 →
    ‖(A.roundedCoefficient σ w f).decode f‖ ≤ 2 ∧
      ‖(A.roundedCoefficient σ w f).decode f - A.coeff s‖ ≤ E := by
  intro κ E hδN hsmall
  have hD : 1 ≤ D := A.left_dim ▸ A.bondDim_le 0
  have hb (i : ℕ) : A.bondDimNat i ≤ D := by
    unfold bondDimNat
    split
    · exact A.bondDim_le _
    · exact hD
  let u : Fin (A.bondDimNat 0) → ComplexWord w := fun _ ↦ (BitVec.ofInt w (2 ^ f), 0)
  have hone (i : Fin (A.bondDimNat 0)) : (u i).decode f = 1 := by
    have hb' : (2 : ℝ) * 2 ^ f < 2 ^ w := lt_of_le_of_lt (by linarith) hcoeff
    have hi : 2 * |(2 : ℤ) ^ f| < (2 : ℤ) ^ w := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hb'
    simp [u, ComplexWord.decode, ComplexWord.toGaussian, GaussianInt.toComplex_def',
      ComplexWord.toInt_ofInt_of_abs_lt hi, Int.cast_pow]
  have h0 : WithLp.toLp 2 (fun j ↦ (u j).decode f) = A.forwardVector σ 0 := by
    rw [A.forwardVector_zero]
    ext i
    exact hone i
  have ht := ComplexWord.norm_decode_contract_quantize_sub_le hb
    (fun k ↦ A.forwardLetter k (σ k)) u (A.forwardVector σ)
    (fun k ↦ A.norm_forwardLetter_le_one hA k _) hf hcoeff hwidth h0
    (A.norm_forwardVector_le_one σ hA 0) (A.forwardVector_succ σ) N hδN hsmall N le_rfl
  let j : Fin (A.bondDimNat N) := ⟨0, by rw [bondDimNat_last, A.right_dim]; decide⟩
  have he := (PiLp.norm_apply_le _ j).trans ht
  change ‖(A.roundedCoefficient σ w f).decode f - A.forwardVector σ N j‖ ≤ E at he
  have htarget : A.forwardVector σ N j = A.coeff s := A.forwardVector_last σ s hs
  rw [htarget] at he
  refine ⟨?_, he⟩
  have href : ‖A.coeff s‖ ≤ 1 := by
    rw [← htarget]
    exact (PiLp.norm_apply_le _ j).trans (A.norm_forwardVector_le_one σ hA N)
  have hsum : ‖(A.roundedCoefficient σ w f).decode f‖ ≤
      ‖(A.roundedCoefficient σ w f).decode f - A.coeff s‖ + ‖A.coeff s‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le ((A.roundedCoefficient σ w f).decode f - A.coeff s) (A.coeff s)
  linarith [he.trans hsmall]

end OBCChainTensor

namespace MPUCircuit

/-- The sitewise paired letters of an output and input basis configuration.
The extension outside the chain is unused by the contraction. -/
def pairedQubitWord {N : ℕ} (a b : Fin N → Fin 2) (k : ℕ) : Fin 4 :=
  if h : k < N then finProdFinEquiv (a ⟨k, h⟩, b ⟨k, h⟩) else 0

/-- The word matrix obtained by contracting the normalized Choi tensor and
rescaling its entries. The maps `a` and `b` select a family of output and
input configurations, respectively. -/
noncomputable def roundedOperatorBlock {D N : ℕ} {ρ : Type*}
    (B : OBCChainTensor 4 D N) (a b : ρ → Fin N → Fin 2) (w f : ℕ) :
    Matrix ρ ρ (ComplexWord w) :=
  Matrix.of fun i j ↦ ComplexWord.rescaleChoi f N
    (B.roundedCoefficient (pairedQubitWord (a i) (b j)) w f)

/-- Quantizing the contractive Choi letters, contracting, and undoing the
normalization approximates every selected operator block. The same choice
of letters and precision works for all configurations and all blocks. -/
theorem norm_decode_roundedOperatorBlock_sub_le {D N : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) (hU : ‖U‖ ≤ 1)
    (B : OBCChainTensor 4 D N) (hB : ∀ i j, ‖B.tensor i j‖ ≤ 1)
    (hcoeff : B.coeff = (choiScale N)⁻¹ • operatorCoefficientTensor U)
    (a b : ρ → Fin N → Fin 2) (ha : Function.Injective a) (hb : Function.Injective b)
    (w f : ℕ) (hf : 1 ≤ f) (hletter : 2 * ((2 ^ f : ℝ) + 1) < 2 ^ w)
    (hwidth : (2 : ℤ) ^ (2 * f + 4) * D < 2 ^ w) (hscale : 2 * f + (N + 1) / 2 + 2 < w) :
    let κ := 2 * (2 ^ f : ℝ)⁻¹
    let E := ((D : ℝ) + Real.sqrt D) * κ * N * Real.exp 1
    N * ((D : ℝ) * κ) ≤ 1 → E ≤ 1 →
    ‖(Matrix.of fun i j ↦ (roundedOperatorBlock B a b w f i j).decode f) - U.submatrix a b‖ ≤
      (Fintype.card ρ : ℝ) * (choiScale N * E + 3 * (2 ^ f : ℝ)⁻¹) := by
  intro κ E hδN hsmall
  let u : Matrix ρ ρ (ComplexWord w) := Matrix.of fun i j ↦
    B.roundedCoefficient (pairedQubitWord (a i) (b j)) w f
  have hu (i j : ρ) : ‖(u i j).decode f‖ ≤ 2 ∧
      ‖(u i j).decode f - (((choiScale N)⁻¹ : ℝ) : ℂ) * U (a i) (b j)‖ ≤ E := by
    let s (k : Fin N) : Fin 4 := finProdFinEquiv (a i k, b j k)
    have he := B.norm_decode_roundedCoefficient_sub_le hB (pairedQubitWord (a i) (b j)) s
      (fun k ↦ by simp only [pairedQubitWord, dite_eq_left k.isLt, s])
      w f hf hletter hwidth hδN hsmall
    have hBs : B.coeff s = (((choiScale N)⁻¹ : ℝ) : ℂ) * U (a i) (b j) := by
      rw [hcoeff, Pi.smul_apply, Complex.real_smul, operatorCoefficientTensor_apply]
    rwa [← hBs]
  exact ComplexWord.norm_decode_rescaleChoiMatrix_sub_le u (U.submatrix a b)
    ((l2_opNorm_submatrix_le_of_injective U ha hb).trans hU) (fun i j ↦ (hu i j).1)
    hscale (by positivity) (fun i j ↦ (hu i j).2)

end MPUCircuit

namespace MPUCircuit.ArctanCircuit

open Std.Internal.Sat

variable {α : Type} [Hashable α] [DecidableEq α] {aig : AIG α}

/-- Read one physical operator entry from rounded Choi letter references.
Contraction and rescaling extend a common graph. The last scalar is read at
its unique right endpoint and returned at the original fixed-point scale. -/
noncomputable def roundedChoiCoefficient {D N w : ℕ} (B : OBCChainTensor 4 D N) (f : ℕ)
    (σ : (α → Bool) → ℕ → Fin 4) (r : ∀ k i j, ComplexWordRef aig
      (fun a ↦ ComplexWord.quantize w f (B.forwardLetter k (σ a k) i j))) :
    Built aig (N * D ^ 2 * (60 * w ^ 2 + 72 * w) + (30 * w ^ 2 + 6 * w))
      (fun g ↦ ComplexWordRef g (fun a ↦ ComplexWord.rescaleChoi f N
        (B.roundedCoefficient (σ a) w f))) := by
  let u := fun _ : Fin (B.bondDimNat 0) ↦
    (⟨constant aig (BitVec.ofInt w (2 ^ f)), constant aig (0 : BitVec w)⟩ : ComplexWordRef aig
      (fun _ ↦ (BitVec.ofInt w (2 ^ f), 0)))
  have hb (i : ℕ) : B.bondDimNat i ≤ D := by
    unfold OBCChainTensor.bondDimNat
    split
    · exact B.bondDim_le _
    · exact B.left_dim ▸ B.bondDim_le 0
  let out := complexContract f r u N
  let counted : Built aig (N * D ^ 2 * (60 * w ^ 2 + 72 * w))
      (fun g ↦ ∀ i, ComplexWordRef g (fun a ↦ ComplexWord.contract f
        (fun k i j ↦ ComplexWord.quantize w f (B.forwardLetter k (σ a k) i j))
        (fun _ ↦ (BitVec.ofInt w (2 ^ f), 0)) N i)) :=
    ⟨out.graph, out.preserves, (complexContract_correct_with_size f r u N D hb).1, out.output⟩
  exact counted.bind fun _ v ↦ rescaleChoi f N
    (v ⟨0, by rw [OBCChainTensor.bondDimNat_last, B.right_dim]; decide⟩)

end MPUCircuit.ArctanCircuit
