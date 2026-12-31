/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.KitaevChain.Bosonic
public import TNLean.MPS.Tensor.Graded
public import QICLean.Algebra.SpinCover.Basic
public import TNLean.Algebra.QubitBasics
public import QICLean.Circuit.Gate.TwoLevel
import QICLean.Analysis.Real.ComplexSqrt
import QICLean.Representation.ZMod2Representation
import Mathlib.Analysis.CStarAlgebra.Classes
public import QICLean.Algebra.Combinatorics.ZModTwo
import QICLean.Entropy.Relative.PauliDissipation

/-!
# The Kitaev chain as a fermionic `ℤ₂`-graded matrix product state

The tensor of the Kitaev chain is graded-injective of odd type, hence graded-irreducible; its two
bosonic summands mix fermion parity; and the graded product of two chains reduces to the tensor
`{1, -iσz, -iσx, Y}`, which is graded-injective of even type. The general theory of graded
tensors is in `TNLean.MPS.Tensor.Graded`.

**Sources.**
* Bultinck, Williamson, Haegeman, Verstraete 2017 (arXiv:1610.07849), Sections II.C and II.D
  (lines 278–397).
* Cirac, Pérez-García, Schuch, Verstraete 2021 (arXiv:2011.12127), Section II.B.4 (lines 465–482)
  and Section III.A.4 (lines 1252–1268).

Resolves `docs/paper-gaps/rmp_kitaev_chain_bosonic_scope.tex`.
-/

@[expose] public section

open MPTensor Matrix
open scoped Matrix Kronecker BigOperators

namespace MPSTensor

/-! ### Kitaev chain: odd-type graded injectivity and bosonic parity mixing -/

/-- Source: arXiv:1610.07849, lines 206, 278–281. `ℤ₂` parity `|0| = 0`, `|1| = 1`. -/
def kitaevParity : Fin 2 → ZMod 2 | 0 => 0 | 1 => 1

/-- The Kitaev-chain virtual parity matrix is `𝒫 = diag(1, -1) = σz`. -/
@[simp] theorem parityMatrix_kitaevParity : parityMatrix kitaevParity = (SpinCover.pauli 2) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [parityMatrix, kitaevParity, SpinCover.pauli_two]

/-- Source: arXiv:1610.07849, lines 227, 278–281. `kitaevTensor` is an even `ℤ₂`-graded
MPS tensor for `𝒫 = diag(1, -1)`. -/
theorem kitaevTensor_isGradedMPSTensor :
    IsGradedMPSTensor kitaevParity kitaevParity kitaevTensor := fun i => by
  rw [parityMatrix_kitaevParity]; ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [kitaevParity, SpinCover.pauli_two, QuantumCircuit.quarterTwo, Matrix.mul_apply,
        Fin.sum_univ_two]

/-- Source: arXiv:1610.07849, lines 255, 280. `QuantumCircuit.quarterTwo` is odd (`𝒫 Y 𝒫 = -Y`). -/
theorem kitaevTwist_isOddGradedMatrix : IsOddGradedMatrix kitaevParity QuantumCircuit.quarterTwo :=
    by
  rw [IsOddGradedMatrix, parityMatrix_kitaevParity]; ext a b
  fin_cases a <;> fin_cases b <;> simp [SpinCover.pauli_two, QuantumCircuit.quarterTwo,
      Matrix.mul_apply,
      Fin.sum_univ_two]

/-- Source: arXiv:1610.07849, Section II.C, lines 278–281, 344–351. `{1, Y}` spans the
commutant of `Y` in `M₂(ℂ)` (the Clifford superalgebra `ℂℓ₁`). -/
theorem kitaevTensor_span_eq_matrixCommutant :
    Submodule.span ℂ (Set.range kitaevTensor) = matrixCommutant QuantumCircuit.quarterTwo := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ =>
      hi ▸ (kitaevTwist_mul_kitaevTensor i).symm) fun M hM => ?_
  change M * QuantumCircuit.quarterTwo = QuantumCircuit.quarterTwo * M at hM
  have h00 : M 0 0 = M 1 1 := by
    simpa [QuantumCircuit.quarterTwo, Matrix.mul_apply] using (congrFun (congrFun hM 1) 0).symm
  have h10 : M 1 0 = -M 0 1 := by
    simpa [QuantumCircuit.quarterTwo, Matrix.mul_apply] using (congrFun (congrFun hM 0) 0).symm
  rw [show M = M 0 0 • kitaevTensor 0 + M 0 1 • kitaevTensor 1 by
    ext a b; fin_cases a <;> fin_cases b <;> simp [QuantumCircuit.quarterTwo, h00, h10]]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- Source: arXiv:1610.07849, Section II.C; arXiv:2011.12127, lines 477–478, 1266–1267.
The Kitaev-chain tensor is odd-type graded-injective. -/
theorem kitaevTensor_isOddGradedInjective :
    IsOddGradedInjective kitaevParity kitaevParity kitaevTensor :=
  ⟨kitaevTensor_isGradedMPSTensor, QuantumCircuit.quarterTwo, kitaevTwist_isOddGradedMatrix,
    ⟨-1, neg_ne_zero.mpr one_ne_zero, by simpa using QuantumCircuit.quarterTwo_mul_self⟩,
    kitaevTensor_span_eq_matrixCommutant⟩

/-- Source: arXiv:2011.12127, lines 477–478. The Kitaev-chain tensor is graded-injective. -/
theorem kitaevTensor_isGradedInjective :
    IsGradedInjective kitaevParity kitaevParity kitaevTensor :=
  Or.inr kitaevTensor_isOddGradedInjective

/-- Source: arXiv:1610.07849, Section II.C; arXiv:2011.12127, lines 477–478. Unlike its
bosonic reducibility, the Kitaev-chain tensor is graded-irreducible. -/
theorem kitaevTensor_isGradedIrreducible : IsGradedIrreducible kitaevParity kitaevTensor :=
  kitaevTensor_isOddGradedInjective.isGradedIrreducible

/-- Source: arXiv:1610.07849, line 324. The even-parity periodic contraction `tr(𝒫 A^w)`
of the Kitaev chain vanishes identically, leaving only the odd `Y`-twisted state. -/
theorem kitaevTensor_gradedCoeff_eq_zero (w : List (Fin 2)) :
    gradedCoeff kitaevParity kitaevTensor w = 0 :=
  kitaevTensor_isOddGradedInjective.gradedCoeff_eq_zero w

/-- On `N` spinless fermions, `physicalParityAction kitaevParity` acts as `Z^{⊗ N}`. -/
theorem physicalParityAction_kitaevParity_eq_prod_pauliZ {N : ℕ}
    (ψ : (Fin N → Fin 2) → ℂ) (σ : Fin N → Fin 2) :
    physicalParityAction kitaevParity ψ σ = (∏ k : Fin N, (SpinCover.pauli 2) (σ k) (σ k)) * ψ σ :=
        by
  unfold physicalParityAction; congr 1
  have hprod : ∀ l : List (Fin 2),
      paritySign (wordParity kitaevParity l) = (l.map fun i => (SpinCover.pauli 2) i i).prod :=
          fun l => by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [wordParity_cons, paritySign_add, ih, List.map_cons, List.prod_cons]
      congr 1; fin_cases i <;> simp [kitaevParity, SpinCover.pauli_two]
  rw [hprod (List.ofFn σ), List.map_ofFn, List.prod_ofFn]; rfl

/-- Source: arXiv:2011.12127, Section III.A.4, lines 1263–1266. For `c ≠ 0` and `N ≥ 1`
(in particular `a_+` and `a_-`), the bosonic sector state is not an eigenstate of `Z^{⊗ N}`. -/
theorem kitaevSectorTensor_not_parity_eigenstate {c : ℂ} (hc : c ≠ 0) {N : ℕ} (hN : 0 < N) :
    ¬ ∃ lam : ℂ,
      physicalParityAction kitaevParity (mpv (kitaevSectorTensor c) (N := N)) =
        lam • mpv (kitaevSectorTensor c) (N := N) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'; rintro ⟨lam, hlam⟩
  have hpar : ∀ k : ℕ, wordParity kitaevParity (List.replicate k (0 : Fin 2)) = 0 := fun k => by
    induction k with | zero => rfl | succ k ih => rw [List.replicate_succ, wordParity_cons, ih]; rfl
  have h0 : List.ofFn (fun _ : Fin (m + 1) => (0 : Fin 2)) = List.replicate (m + 1) 0 :=
    List.ofFn_const (m + 1) 0
  have h1 : List.ofFn (Fin.cons (1 : Fin 2) (fun _ : Fin m => 0)) = 1 :: List.replicate m 0 := by
    rw [List.ofFn_succ]; simp [List.ofFn_const]
  have hev0 := congrFun hlam (fun _ => 0); have hev1 := congrFun hlam (Fin.cons 1 (fun _ => 0))
  have hm0 : mpv (kitaevSectorTensor c) (fun _ : Fin (m + 1) => 0) = 1 := by
    rw [mpv_eq, coeff_eq, kitaevSectorTensor_evalWord, h0]; simp [List.count_replicate]
  have hm1 : mpv (kitaevSectorTensor c) (Fin.cons 1 (fun _ : Fin m => 0)) = c := by
    rw [mpv_eq, coeff_eq, kitaevSectorTensor_evalWord, h1]; simp [List.count_replicate]
  simp only [physicalParityAction, Pi.smul_apply, smul_eq_mul, h0, hpar, paritySign_zero,
    hm0, mul_one] at hev0
  simp only [physicalParityAction, Pi.smul_apply, smul_eq_mul, h1, wordParity_cons, hpar,
    add_zero, show kitaevParity 1 = 1 from rfl, paritySign_one, neg_one_mul, hm1] at hev1
  rw [← hev0, one_mul] at hev1
  exact hc ((mul_eq_zero.mp (show (2 : ℂ) * c = 0 by linear_combination -hev1)).resolve_left
    two_ne_zero)

/-! ### Stacking two Kitaev chains -/

/-- Source: arXiv:1610.07849, lines 393–396. Reduced bond-dimension-two even-type graded
MPS tensor of two stacked Kitaev chains: `{1, -iσz, -iσx, Y}`. -/
def kitaevDoubleReducedTensor : MPTensor (Fin 2 × Fin 2) (Fin 2)
  | (0, 0) => 1 | (1, 1) => (-Complex.I) • (SpinCover.pauli 2)
  | (0, 1) => (-Complex.I) • (SpinCover.pauli 0) | (1, 0) => QuantumCircuit.quarterTwo

/-- Source: arXiv:1610.07849, lines 393–397. The reduced two-Kitaev tensor
`{1, -iσz, -iσx, Y}` is an even-type graded-injective fermionic MPS tensor. -/
theorem kitaevDoubleReducedTensor_isEvenGradedInjective :
    IsEvenGradedInjective (prodParity kitaevParity kitaevParity) kitaevParity
      kitaevDoubleReducedTensor := by
  refine ⟨fun ⟨i, j⟩ => ?_, ?_⟩
  · rw [parityMatrix_kitaevParity]
    fin_cases i <;> fin_cases j <;>
      simp [kitaevDoubleReducedTensor, prodParity, kitaevParity, SpinCover.pauli_two,
          SpinCover.pauli_zero,
        QuantumCircuit.quarterTwo, Matrix.one_fin_two, (CharTwo.add_self_eq_zero (1 : ZMod 2))]
  · rw [Kraus.IsInjective, eq_top_iff]; intro M _
    have hI := Complex.I_mul_I
    rw [show M = ((M 0 0 + M 1 1) / 2) • kitaevDoubleReducedTensor (0, 0) +
        (Complex.I * (M 0 0 - M 1 1) / 2) • kitaevDoubleReducedTensor (1, 1) +
        (Complex.I * (M 0 1 + M 1 0) / 2) • kitaevDoubleReducedTensor (0, 1) +
        ((M 0 1 - M 1 0) / 2) • kitaevDoubleReducedTensor (1, 0) by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [kitaevDoubleReducedTensor, SpinCover.pauli_two, SpinCover.pauli_zero,
            QuantumCircuit.quarterTwo]
      · linear_combination (M 0 0 - M 1 1) / 2 * hI
      · linear_combination (M 0 1 + M 1 0) / 2 * hI
      · linear_combination (M 0 1 + M 1 0) / 2 * hI
      · linear_combination -(M 0 0 - M 1 1) / 2 * hI]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0, 0), rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, 1), rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0, 1), rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, 0), rfl⟩))

/-- The permutation `(a, b) ↦ (a + b, a)` of two bits. -/
def kitaevDoublePerm : Equiv.Perm (Fin 2 × Fin 2) where
  toFun p := (p.1 + p.2, p.1); invFun p := (p.2, p.1 + p.2)
  left_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> rfl
  right_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> rfl

/-- The unitary matrix that diagonalizes the virtual parity of the Kitaev chain. -/
noncomputable def kitaevDiagUnitary : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![1, 1; -Complex.I, Complex.I]

/-- Source: arXiv:1610.07849, lines 377–391. Parity-preserving unitary `W = P_CNOT (U₂ ⊗ 1)`
block-diagonalizing `kitaevTensor ⊗_g kitaevTensor` into `σz^{p.2} ⊗ R^p`. -/
noncomputable def kitaevDoubleGauge : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of (fun r c => if r = kitaevDoublePerm c then (1 : ℂ) else 0) *
    (kitaevDiagUnitary ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))

private lemma kitaevDiagUnitary_props :
    kitaevDiagUnitaryᴴ * kitaevDiagUnitary = 1 ∧
    kitaevDiagUnitaryᴴ * QuantumCircuit.quarterTwo * kitaevDiagUnitary =
        (-Complex.I) • (SpinCover.pauli 2) :=
        by
  have hinv : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * 2 = 1 := by
    rw [Complex.ofReal_sqrt_inv_mul_self 2 (by norm_num)]; norm_num
  have hH : kitaevDiagUnitaryᴴ = (Real.sqrt 2 : ℂ)⁻¹ • !![1, Complex.I; 1, -Complex.I] := by
    rw [Matrix.eta_fin_two kitaevDiagUnitaryᴴ]; simp [kitaevDiagUnitary, Complex.conj_ofReal]
  rw [hH, kitaevDiagUnitary]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  constructor
  · rw [show !![1, Complex.I; 1, -Complex.I] * !![1, 1; -Complex.I, Complex.I] = (2 : ℂ) • 1 by
      simp [Matrix.one_fin_two, one_add_one_eq_two], smul_smul, hinv, one_smul]
  · rw [show !![1, Complex.I; 1, -Complex.I] * QuantumCircuit.quarterTwo * !![1, 1; -Complex.I,
      Complex.I] =
      (2 : ℂ) • ((-Complex.I) • (SpinCover.pauli 2)) by simp [QuantumCircuit.quarterTwo,
          SpinCover.pauli_two,
          two_mul],
      smul_smul, hinv, one_smul]

private lemma kitaevDoubleGauge_conj_submatrix (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    kitaevDoubleGaugeᴴ * M * kitaevDoubleGauge =
      (kitaevDiagUnitaryᴴ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        M.submatrix kitaevDoublePerm kitaevDoublePerm *
        (kitaevDiagUnitary ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  let P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun r c => if r = kitaevDoublePerm c then 1 else 0
  have hPconj : Pᴴ * M * P = M.submatrix kitaevDoublePerm kitaevDoublePerm := by
    rw [Matrix.mul_assoc]; ext r c
    have hcol : ∀ x, (M * P) x c = M x (kitaevDoublePerm c) := fun x => by
      simp [P, Matrix.mul_apply]
    simp [P, Matrix.mul_apply, Matrix.conjTranspose_apply, hcol]
  change (P * (kitaevDiagUnitary ⊗ₖ 1))ᴴ * M * (P * (kitaevDiagUnitary ⊗ₖ 1)) = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← hPconj]; simp only [Matrix.mul_assoc]

/-- The matrices `1`, `σx`, `Y`, `σz` over the integers, indexed by two bits. -/
private def kitaevBlockInt : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℤ
  | 0, 0 => 1 | 0, 1 => !![0, 1; 1, 0] | 1, 0 => !![0, 1; -1, 0] | 1, 1 => !![1, 0; 0, -1]

private lemma kitaevBlockInt_map (i j : Fin 2) :
    (kitaevBlockInt i j).map (Int.cast : ℤ → ℂ) =
      if i = 0 then (if j = 0 then 1 else (SpinCover.pauli 0)) else (if j =
          0 then QuantumCircuit.quarterTwo else (SpinCover.pauli 2)) := by
  rw [Matrix.eta_fin_two (Matrix.map _ _)]
  fin_cases i <;> fin_cases j <;>
    simp [kitaevBlockInt, QuantumCircuit.quarterTwo, SpinCover.pauli_two, SpinCover.pauli_zero,
        Matrix.one_fin_two]

private lemma kitaevTensor_eq_map (i : Fin 2) :
    kitaevTensor i = (kitaevBlockInt i 0).map (Int.cast : ℤ → ℂ) := by
  rw [kitaevBlockInt_map]
  fin_cases i <;> simp [QuantumCircuit.quarterTwo, kitaevTensor, Matrix.one_fin_two]

private lemma gradedTensorProd_submatrix_kitaevDoublePerm (p : Fin 2 × Fin 2) :
    (gradedTensorProd kitaevParity kitaevParity kitaevTensor kitaevTensor p).submatrix
        kitaevDoublePerm kitaevDoublePerm =
      (kitaevBlockInt p.2 0).map (Int.cast : ℤ → ℂ) ⊗ₖ
        (kitaevBlockInt p.1 p.2).map (Int.cast : ℤ → ℂ) := by
  have h : ∀ i j u v u' v' : Fin 2, (if kitaevParity u * kitaevParity i = 0 then 1 else -1) *
      kitaevBlockInt i 0 (u + v) (u' + v') * kitaevBlockInt j 0 u u' =
        kitaevBlockInt j 0 u u' * kitaevBlockInt i j v v' := by decide +kernel
  ext ⟨u, v⟩ ⟨u', v'⟩
  simp only [gradedTensorProd, Matrix.submatrix_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    koszulSign, paritySign, kitaevTensor_eq_map, Matrix.map_apply]
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (h p.1 p.2 u v u' v')

/-- Source: arXiv:1610.07849, Section II.D, lines 377–396. `kitaevDoubleGauge` is unitary,
preserves virtual parity (`Wᴴ 𝒫_prod W = 1 ⊗ σz`), sends `-(Y ⊗_k (σz Y))` to `σz ⊗ (i σz)`,
and block-diagonalizes `kitaevTensor ⊗_g kitaevTensor` into `σz^{p.2} ⊗ R^p`. -/
theorem kitaevDouble_gauge_blockDiagonal :
    kitaevDoubleGaugeᴴ * kitaevDoubleGauge = 1 ∧
    kitaevDoubleGaugeᴴ * parityMatrix (prodParity kitaevParity kitaevParity) *
        kitaevDoubleGauge = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (SpinCover.pauli 2) ∧
    kitaevDoubleGaugeᴴ * (-(QuantumCircuit.quarterTwo ⊗ₖ ((SpinCover.pauli 2) *
        QuantumCircuit.quarterTwo))) *
        kitaevDoubleGauge = (SpinCover.pauli 2) ⊗ₖ (Complex.I • (SpinCover.pauli 2)) ∧
    ∀ p : Fin 2 × Fin 2,
      kitaevDoubleGaugeᴴ *
          gradedTensorProd kitaevParity kitaevParity kitaevTensor kitaevTensor p *
          kitaevDoubleGauge =
        (if p.2 = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else (SpinCover.pauli 2)) ⊗ₖ
          kitaevDoubleReducedTensor p := by
  have hkron : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      (kitaevDiagUnitaryᴴ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (A ⊗ₖ B) *
        (kitaevDiagUnitary ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        (kitaevDiagUnitaryᴴ * A * kitaevDiagUnitary) ⊗ₖ B := fun A B => by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := kitaevDoubleGauge_conj_submatrix 1; rw [Matrix.mul_one] at h1
    rw [h1, show (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).submatrix
        kitaevDoublePerm kitaevDoublePerm = 1 by ext r c; simp [Matrix.one_apply],
      Matrix.mul_one, ← Matrix.mul_kronecker_mul, kitaevDiagUnitary_props.1,
      Matrix.mul_one, Matrix.one_kronecker_one]
  · have h : ∀ x, prodParity kitaevParity kitaevParity (kitaevDoublePerm x) =
        kitaevParity x.2 := by decide
    rw [kitaevDoubleGauge_conj_submatrix, show (parityMatrix (prodParity kitaevParity
        kitaevParity)).submatrix kitaevDoublePerm kitaevDoublePerm = 1 ⊗ₖ (SpinCover.pauli 2) by
      rw [← parityMatrix_kitaevParity, parityMatrix, parityMatrix,
        Matrix.submatrix_diagonal_equiv, ← Matrix.diagonal_one,
        Matrix.diagonal_kronecker_diagonal]
      simp only [Function.comp_def, h, one_mul],
      hkron, Matrix.mul_one, kitaevDiagUnitary_props.1]
  · have h := gradedTensorProd_submatrix_kitaevDoublePerm (1, 1)
    simp only [gradedTensorProd_eq_kronecker, kitaevBlockInt_map, parityPow, kitaevTensor_one,
      parityMatrix_kitaevParity, show kitaevParity 1 = 1 from rfl, one_ne_zero, ↓reduceIte] at h
    rw [Matrix.mul_neg, Matrix.neg_mul, kitaevDoubleGauge_conj_submatrix, h, hkron,
      kitaevDiagUnitary_props.2, Matrix.smul_kronecker, Matrix.kronecker_smul, neg_smul, neg_neg]
  · rintro ⟨i, j⟩
    rw [kitaevDoubleGauge_conj_submatrix, gradedTensorProd_submatrix_kitaevDoublePerm, hkron,
      kitaevBlockInt_map, kitaevBlockInt_map]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero,
        kitaevDoubleReducedTensor, Matrix.mul_one, kitaevDiagUnitary_props.1,
        kitaevDiagUnitary_props.2, Matrix.smul_kronecker, Matrix.kronecker_smul]

private lemma evalWord_kitaevDouble_diag (w : List (Fin 2 × Fin 2)) :
    Kraus.evalWord (fun p : Fin 2 × Fin 2 =>
        (if p.2 = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else (SpinCover.pauli 2)) ⊗ₖ
          kitaevDoubleReducedTensor p) w =
      parityPow kitaevParity (wordParity kitaevParity (w.map Prod.snd)) ⊗ₖ
        Kraus.evalWord kitaevDoubleReducedTensor w := by
  induction w with
  | nil => simp [parityPow]
  | cons p w ih =>
    rw [Kraus.evalWord_cons, Kraus.evalWord_cons, ih, ← Matrix.mul_kronecker_mul,
      List.map_cons, wordParity_cons, parityPow_add]
    congr 1; rcases p with ⟨i, j⟩; fin_cases j <;> simp [kitaevParity, parityPow]

private lemma kitaevTwist_mul_evalWord_doubleReduced (w : List (Fin 2 × Fin 2)) :
    QuantumCircuit.quarterTwo * Kraus.evalWord kitaevDoubleReducedTensor w =
      paritySign (wordParity kitaevParity (w.map Prod.snd)) •
        (Kraus.evalWord kitaevDoubleReducedTensor w * QuantumCircuit.quarterTwo) := by
  have hstep : ∀ p : Fin 2 × Fin 2, QuantumCircuit.quarterTwo * kitaevDoubleReducedTensor p =
      paritySign (kitaevParity p.2) • (kitaevDoubleReducedTensor p * QuantumCircuit.quarterTwo) :=
          by
    rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
      simp [kitaevDoubleReducedTensor, kitaevParity, QuantumCircuit.quarterTwo, SpinCover.pauli_two,
          SpinCover.pauli_zero]
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [Kraus.evalWord_cons, ← Matrix.mul_assoc, hstep p, Matrix.smul_mul, Matrix.mul_assoc, ih,
      Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, List.map_cons, wordParity_cons,
      paritySign_add]

/-- Source: arXiv:1610.07849, Section II.D, lines 357–397. Stacking two odd-type Kitaev
chains via `⊗_g` yields, up to `2i`, the even-parity periodic contraction of the even-type
graded-injective tensor `kitaevDoubleReducedTensor = {1, -iσz, -iσx, Y}`. -/
theorem kitaevDouble_twistedCoeff_eq_reduced_gradedCoeff (w : List (Fin 2 × Fin 2)) :
    interleaveKoszulSign kitaevParity kitaevParity w *
        kitaevTwistedCoeff (w.map Prod.fst) * kitaevTwistedCoeff (w.map Prod.snd) =
      (2 * Complex.I) * gradedCoeff kitaevParity kitaevDoubleReducedTensor w := by
  obtain ⟨hU, -, hClose, hBlocks⟩ := kitaevDouble_gauge_blockDiagonal
  have hUr : kitaevDoubleGauge * kitaevDoubleGaugeᴴ = 1 := mul_eq_one_comm.mp hU
  have hfac := gradedTensorProd_twistedGradedCoeff
    kitaevTensor_isGradedMPSTensor kitaevTensor_isGradedMPSTensor
    kitaevTwist_isOddGradedMatrix kitaevTwist_isOddGradedMatrix w
  rw [parityMatrix_kitaevParity] at hfac
  have hInt : ∀ p, gradedTensorProd kitaevParity kitaevParity kitaevTensor kitaevTensor p *
      kitaevDoubleGauge = kitaevDoubleGauge *
        ((if p.2 = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else (SpinCover.pauli 2)) ⊗ₖ
          kitaevDoubleReducedTensor p) := fun p => by
    rw [← hBlocks p, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUr, Matrix.one_mul]
  have heval : kitaevDoubleGaugeᴴ * Kraus.evalWord
      (gradedTensorProd kitaevParity kitaevParity kitaevTensor kitaevTensor) w *
      kitaevDoubleGauge =
      parityPow kitaevParity (wordParity kitaevParity (w.map Prod.snd)) ⊗ₖ
        Kraus.evalWord kitaevDoubleReducedTensor w := by
    rw [Matrix.mul_assoc, Kraus.evalWord_intertwine _ _ _ hInt w, ← Matrix.mul_assoc, hU,
      Matrix.one_mul, evalWord_kitaevDouble_diag]
  have htr : ∀ X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, Matrix.trace (X * Y) =
      Matrix.trace ((kitaevDoubleGaugeᴴ * X * kitaevDoubleGauge) *
        (kitaevDoubleGaugeᴴ * Y * kitaevDoubleGauge)) := fun X Y => by
    calc Matrix.trace (X * Y) = Matrix.trace ((X * (kitaevDoubleGauge * kitaevDoubleGaugeᴴ) * Y *
          kitaevDoubleGauge) * kitaevDoubleGaugeᴴ) := by
          simp only [Matrix.mul_assoc, hUr, Matrix.mul_one]
      _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  change interleaveKoszulSign kitaevParity kitaevParity w *
      twistedGradedCoeff QuantumCircuit.quarterTwo kitaevTensor (w.map Prod.fst) *
      twistedGradedCoeff QuantumCircuit.quarterTwo kitaevTensor (w.map Prod.snd) = _
  rw [← hfac]; unfold twistedGradedCoeff gradedCoeff
  rw [parityMatrix_kitaevParity, htr, hClose, heval, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rcases ZMod.eq_zero_or_one (wordParity kitaevParity (w.map Prod.snd)) with hw | hw
  · have hcomm : Kraus.evalWord kitaevDoubleReducedTensor w ∈ matrixCommutant
      QuantumCircuit.quarterTwo := by
      have h := kitaevTwist_mul_evalWord_doubleReduced w
      rw [hw, paritySign_zero, one_smul] at h; exact h.symm
    have hZ0 := trace_parityMatrix_mul_eq_zero_of_mem_matrixCommutant
      kitaevTwist_isOddGradedMatrix (neg_ne_zero.mpr one_ne_zero)
      (by simpa using QuantumCircuit.quarterTwo_mul_self) hcomm
    rw [parityMatrix_kitaevParity] at hZ0
    rw [hw, parityPow]; simp only [↓reduceIte, Matrix.mul_one, hZ0, mul_zero]
  · simp [hw, parityPow, (PauliDissipation.pauli_sq 2)]; ring

end MPSTensor
