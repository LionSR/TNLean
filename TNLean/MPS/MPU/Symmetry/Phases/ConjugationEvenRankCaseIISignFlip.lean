/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Symmetry.Phases.ConjugationEvenRankCaseISignFlip
public import QICLean.Analysis.Isometry.ConjugationCovariantGauge
public import QICLean.Algebra.Kronecker.PiKronecker
import QICLean.Analysis.Topology.OrthogonalGroupJoined
import TNLean.MPS.MPU.CanonicalForm.ReducedCanonicalRepresentative
import TNLean.MPS.MPU.Symmetry.Phases.SameMPOSetReduction
import TNLean.MPS.Operator.PhysicalSector.SitewisePhysicalMatrix

/-!
# Case II even-rank sign-flip path under complex conjugation

Constructs the symplectic-orthogonal intertwiner `sympR`, the single-block swap reflection
`caseIISwapU`/`caseIISwapV`, the bond-2 real unitary MPO `caseIIW0Tensor`, and the bond-16
`σ_y`-basis real commutator path (`exists_caseIICommutatorPath`) that flips both signs
`(det u, det v) ↦ (-det u, -det v)` in Case II (symplectic two-site standard forms) whenever `ℓ`
and `r` are even (`caseIISignFlip_strictlyEquivalent`).
See `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace MPOTensor

section CaseIISignFlip

variable {α : Type*} [Fintype α] [DecidableEq α] {ℓ r : ℕ}

/-- The phase `-i` on the diagonal and `1` off the diagonal. -/
def rPhase (x y : Fin 2) : ℂ := if x = y then -Complex.I else 1

private def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The unitary matrix whose columns are the normalized eigenvectors of `σ_y`. -/
noncomputable def sigmaYUnitary : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![1, 1; Complex.I, -Complex.I]

private theorem inv_sqrt_two_props : starRingEnd ℂ ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ ∧
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  refine ⟨by rw [map_inv₀, Complex.conj_ofReal], ?_⟩
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]

private theorem fin_two_congr {a b c d a' b' c' d' : ℂ} (ha : a = a') (hb : b = b')
    (hc : c = c') (hd : d = d') : !![a, b; c, d] = !![a', b'; c', d'] := by
  rw [ha, hb, hc, hd]

private theorem sigmaYUnitary_conj (a b c d : ℂ) :
    sigmaYUnitaryᴴ * !![a, b; c, d] * sigmaYUnitary =
      !![(a + Complex.I * b - Complex.I * c + d) / 2, (a - Complex.I * b - Complex.I * c - d) / 2;
        (a + Complex.I * b + Complex.I * c - d) / 2,
        (a - Complex.I * b + Complex.I * c + d) / 2] := by
  have hH : (!![1, 1; Complex.I, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
      !![1, -Complex.I; 1, Complex.I] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [sigmaYUnitary, Matrix.conjTranspose_smul, hH, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← starRingEnd_apply, inv_sqrt_two_props.1, inv_sqrt_two_props.2,
    Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp only [Matrix.smul_of, Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
  refine fin_two_congr ?_ ?_ ?_ ?_
  · linear_combination (-d / 2) * Complex.I_mul_I
  · linear_combination (d / 2) * Complex.I_mul_I
  · linear_combination (d / 2) * Complex.I_mul_I
  · linear_combination (-d / 2) * Complex.I_mul_I

private theorem swapMatrix_comm_kronecker_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.swapMatrix n * (A ⊗ₖ A) = (A ⊗ₖ A) * Matrix.swapMatrix n := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Matrix.swapMatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single b (fun x hx ↦ by simp [Ne.symm hx]),
    Fintype.sum_eq_single a (fun y hy ↦ by simp [Ne.symm hy]),
    Fintype.sum_eq_single d (fun x hx ↦ by simp [hx]),
    Fintype.sum_eq_single c (fun y hy ↦ by simp [hy])]
  simp [mul_comm]

private theorem sigmaYUnitary_props :
    sigmaYUnitaryᴴ * sigmaYUnitary = 1 ∧
    sigmaYUnitary * sigmaYUnitaryᴴ = 1 ∧
    sigmaYUnitaryᴴ * sigmaYUnitary.map (starRingEnd ℂ) = pauliX ∧
    sigmaYUnitaryᴴ * pauliZ * sigmaYUnitary = pauliX ∧
    (sigmaYUnitary ⊗ₖ sigmaYUnitary)ᴴ * Matrix.symplecticOrthogonalR *
      (sigmaYUnitary ⊗ₖ sigmaYUnitary) = Matrix.diagonal (fun p : Fin 2 × Fin 2 ↦ rPhase p.1 p.2) ∧
    Matrix.swapMatrix 2 * (sigmaYUnitary ⊗ₖ sigmaYUnitary) =
      (sigmaYUnitary ⊗ₖ sigmaYUnitary) * Matrix.swapMatrix 2 ∧
    Matrix.swapMatrix 2 * Matrix.symplecticOrthogonalR =
      Matrix.symplecticOrthogonalR * Matrix.swapMatrix 2 ∧
    Matrix.swapMatrix 2 * (Matrix.symplecticY ⊗ₖ Matrix.symplecticY) =
      (Matrix.symplecticY ⊗ₖ Matrix.symplecticY) * Matrix.swapMatrix 2 := by
  have hUU : sigmaYUnitaryᴴ * sigmaYUnitary = 1 := by
    rw [← Matrix.mul_one sigmaYUnitaryᴴ, Matrix.one_fin_two, sigmaYUnitary_conj]
    exact fin_two_congr (by ring) (by ring) (by ring) (by ring)
  have hUY : sigmaYUnitaryᴴ * Matrix.symplecticY * sigmaYUnitary =
      Matrix.diagonal ![Complex.I, -Complex.I] := by
    rw [Matrix.symplecticY, sigmaYUnitary_conj, Matrix.diagonal_fin_two]
    exact fin_two_congr (by simp) (by simp) (by simp) (by simp)
  have hUZ : sigmaYUnitaryᴴ * pauliZ * sigmaYUnitary = pauliX := by
    rw [pauliZ, sigmaYUnitary_conj, pauliX]
    exact fin_two_congr (by ring) (by ring) (by ring) (by ring)
  have hstar : sigmaYUnitary.map (starRingEnd ℂ) = pauliZ * sigmaYUnitary := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sigmaYUnitary, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, inv_sqrt_two_props.1]
  have hswY := swapMatrix_comm_kronecker_self Matrix.symplecticY
  refine ⟨hUU, mul_eq_one_comm.mp hUU, by rw [hstar, ← Matrix.mul_assoc, hUZ], hUZ, ?_,
    swapMatrix_comm_kronecker_self sigmaYUnitary, ?_, hswY⟩
  · rw [Matrix.symplecticOrthogonalR, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_one, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      hUU, Matrix.one_kronecker_one, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, hUY]
    rw [Matrix.diagonal_kronecker_diagonal, ← Matrix.diagonal_one, ← Matrix.diagonal_smul,
      Matrix.diagonal_add, ← Matrix.diagonal_smul]
    congr 1; funext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      simp [rPhase] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · rw [Matrix.symplecticOrthogonalR, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hswY]

/-- A two-bit matrix acting on the pair of parities of the regrouped labels, with the identity on
the halves. -/
def regroupLift (hℓ : Even ℓ) (hr : Even r)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ :=
  Matrix.reindex (Matrix.evenPairRegroupEquiv hℓ hr).symm (Matrix.evenPairRegroupEquiv hℓ hr).symm
    ((1 : Matrix (Fin (ℓ / 2) × Fin (r / 2)) _ ℂ) ⊗ₖ M)

private theorem regroupLift_mul (hℓ : Even ℓ) (hr : Even r)
    (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    regroupLift hℓ hr A * regroupLift hℓ hr B = regroupLift hℓ hr (A * B) := by
  simp only [regroupLift, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem regroupLift_conjTranspose (hℓ : Even ℓ) (hr : Even r)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (regroupLift hℓ hr A)ᴴ = regroupLift hℓ hr Aᴴ := by
  simp only [regroupLift, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

private theorem regroupLift_map_star (hℓ : Even ℓ) (hr : Even r)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (regroupLift hℓ hr A).map (starRingEnd ℂ) = regroupLift hℓ hr (A.map (starRingEnd ℂ)) := by
  ext i j
  simp only [regroupLift, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, map_mul, Matrix.one_apply, apply_ite (starRingEnd ℂ), map_one,
    map_zero]

private theorem regroupLift_one (hℓ : Even ℓ) (hr : Even r) :
    regroupLift hℓ hr 1 = 1 := by
  simp only [regroupLift, Matrix.one_kronecker_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv]

private theorem sourceSkewForm_kronecker_eq_regroupLift (hℓ : Even ℓ) (hr : Even r) :
    Matrix.sourceSkewForm hℓ ⊗ₖ Matrix.sourceSkewForm hr =
      regroupLift hℓ hr (Matrix.symplecticY ⊗ₖ Matrix.symplecticY) := by
  have h := congrArg (Matrix.reindex (Matrix.evenPairRegroupEquiv hℓ hr).symm
      (Matrix.evenPairRegroupEquiv hℓ hr).symm) (Matrix.reindex_sourceSkewForm_kronecker hℓ hr)
  simpa [regroupLift, Matrix.reindex_apply] using h

/-- Symplectic-orthogonal intertwiner on `Fin ℓ × Fin r` obtained by lifting
`Matrix.symplecticOrthogonalR` across `(ℓ / 2) × (r / 2)` blocks of `Fin 2 × Fin 2`. -/
noncomputable def sympR (hℓ : Even ℓ) (hr : Even r) :
    Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ := regroupLift hℓ hr Matrix.symplecticOrthogonalR

/-- `sympR hℓ hr` is unitary, intertwines entrywise conjugation with left and right multiplication
by `Matrix.sourceSkewForm hℓ ⊗ₖ Matrix.sourceSkewForm hr`, and has determinant `±1`. -/
theorem sympR_props (hℓ : Even ℓ) (hr : Even r) :
    (sympR hℓ hr).IsUnitaryBetween ∧
    (sympR hℓ hr).map (starRingEnd ℂ) =
      (Matrix.sourceSkewForm hℓ ⊗ₖ Matrix.sourceSkewForm hr) * sympR hℓ hr ∧
    (sympR hℓ hr).map (starRingEnd ℂ) =
      sympR hℓ hr * (Matrix.sourceSkewForm hℓ ⊗ₖ Matrix.sourceSkewForm hr) ∧
    ((sympR hℓ hr).det = 1 ∨ (sympR hℓ hr).det = -1) := by
  have hR_symm := Matrix.symplecticOrthogonalR_transpose_and_conjTranspose.1
  have hRstar : Matrix.symplecticOrthogonalR.map (starRingEnd ℂ) =
      Matrix.symplecticOrthogonalRᴴ := by
    ext i j; simp only [Matrix.map_apply, Matrix.conjTranspose_apply, ← RCLike.star_def]
    exact congrArg star (congrFun (congrFun hR_symm j) i)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Matrix.IsIsometry, sympR, regroupLift_conjTranspose, regroupLift_mul,
      Matrix.symplecticOrthogonalR_identities.1, regroupLift_one]
  · rw [Matrix.IsCoisometry, sympR, regroupLift_conjTranspose, regroupLift_mul,
      Matrix.symplecticOrthogonalR_aux.1, regroupLift_one]
  · rw [sympR, regroupLift_map_star, sourceSkewForm_kronecker_eq_regroupLift hℓ hr,
      regroupLift_mul, hRstar, ← Matrix.symplecticOrthogonalR_aux.2.2, hR_symm]
  · rw [sympR, regroupLift_map_star, sourceSkewForm_kronecker_eq_regroupLift hℓ hr,
      regroupLift_mul, hRstar, ← Matrix.symplecticOrthogonalR_aux.2.1, hR_symm]
  · have hdet4 : Matrix.symplecticOrthogonalR.det = -1 := by
      have hU2 : ((sigmaYUnitary ⊗ₖ sigmaYUnitary)ᴴ *
          (sigmaYUnitary ⊗ₖ sigmaYUnitary)).det = 1 := by
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, sigmaYUnitary_props.1,
          Matrix.one_kronecker_one, Matrix.det_one]
      have h := congrArg Matrix.det sigmaYUnitary_props.2.2.2.2.1
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU2, one_mul,
        Matrix.det_diagonal] at h
      exact h.trans (by simp [Fintype.prod_prod_type, rPhase])
    rw [sympR, regroupLift, Matrix.det_reindex_self, Matrix.det_kronecker, Matrix.det_one,
      one_pow, one_mul, hdet4]
    rcases Nat.even_or_odd (Fintype.card (Fin (ℓ / 2) × Fin (r / 2))) with he | ho
    · exact Or.inl (Even.neg_one_pow he)
    · exact Or.inr (Odd.neg_one_pow ho)

/-- The local unitary with `σ_y`-diagonalizing factors on both parities. -/
noncomputable def Usite (hℓ : Even ℓ) (hr : Even r) :
    Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ :=
  regroupLift hℓ hr (sigmaYUnitary ⊗ₖ sigmaYUnitary)

private def caseIIM₁ (hℓ : Even ℓ) (hr : Even r) :
    Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ := regroupLift hℓ hr (pauliZ ⊗ₖ pauliZ)

private def flipPair (hℓ : Even ℓ) (hr : Even r) : Equiv.Perm (Fin ℓ × Fin r) :=
  ((Matrix.evenPairRegroupEquiv hℓ hr).trans ((Equiv.refl _).prodCongr
    ((Equiv.swap (0 : Fin 2) 1).prodCongr (Equiv.swap (0 : Fin 2) 1)))).trans
    (Matrix.evenPairRegroupEquiv hℓ hr).symm

/-- The first index of the half of a positive even dimension. -/
def finZero {n : ℕ} [NeZero n] (hn : Even n) : Fin (n / 2) :=
  ⟨0, by obtain ⟨k, rfl⟩ := hn; have := NeZero.pos (k + k); omega⟩

/-- The exchange of the parities `(0, 1)` and `(1, 0)` at the first pair of half labels. -/
def swapBit0 [NeZero ℓ] [NeZero r] (hℓ : Even ℓ) (hr : Even r) :
    Equiv.Perm (Fin ℓ × Fin r) :=
  Equiv.swap ((Matrix.evenPairRegroupEquiv hℓ hr).symm ((finZero hℓ, finZero hr), (0, 1)))
    ((Matrix.evenPairRegroupEquiv hℓ hr).symm ((finZero hℓ, finZero hr), (1, 0)))

/-- Permutation reflection on `Fin ℓ × Fin r` swapping `(0, 1)` and `(1, 0)` in block `(0, 0)`
under `Matrix.evenPairRegroupEquiv hℓ hr`. -/
def caseIISwapU [NeZero ℓ] [NeZero r] (hℓ : Even ℓ) (hr : Even r) :
    Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ := Equiv.Perm.permMatrix ℂ (swapBit0 hℓ hr)

/-- Companion permutation reflection on `Fin r × Fin ℓ` (`caseIISwapU hr hℓ`). -/
def caseIISwapV [NeZero ℓ] [NeZero r] (hℓ : Even ℓ) (hr : Even r) :
    Matrix (Fin r × Fin ℓ) (Fin r × Fin ℓ) ℂ := caseIISwapU hr hℓ

private theorem regroupLift_pauliX (hℓ : Even ℓ) (hr : Even r) :
    regroupLift hℓ hr (pauliX ⊗ₖ pauliX) = Equiv.Perm.permMatrix ℂ (flipPair hℓ hr) := by
  let e := Matrix.evenPairRegroupEquiv hℓ hr
  ext p q
  obtain ⟨⟨p1, p21, p22⟩, hp⟩ : ∃ x, e p = x := ⟨e p, rfl⟩
  obtain ⟨⟨q1, q21, q22⟩, hq⟩ : ∃ x, e q = x := ⟨e q, rfl⟩
  have hp' : p = e.symm (p1, p21, p22) := by rw [← hp, Equiv.symm_apply_apply]
  have hq' : q = e.symm (q1, q21, q22) := by rw [← hq, Equiv.symm_apply_apply]
  rw [hp', hq']; simp only [regroupLift, flipPair, e, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    Equiv.symm_apply_eq]
  have hX : ∀ a b : Fin 2, pauliX a b = if Equiv.swap (0 : Fin 2) 1 a = b then 1 else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [pauliX]
  simp only [hX, ← ite_and, ite_mul, one_mul, zero_mul, Prod.mk.injEq]

private theorem Usite_and_M₁_props (hℓ : Even ℓ) (hr : Even r) :
    (Usite hℓ hr).IsUnitaryBetween ∧
    (Usite hℓ hr)ᴴ * (Usite hℓ hr).map (starRingEnd ℂ) = Equiv.Perm.permMatrix ℂ (flipPair hℓ hr) ∧
    (Usite hℓ hr)ᴴ * caseIIM₁ hℓ hr * Usite hℓ hr = Equiv.Perm.permMatrix ℂ (flipPair hℓ hr) ∧
    (Usite hℓ hr)ᴴ * sympR hℓ hr * Usite hℓ hr =
      Matrix.diagonal (fun p ↦ rPhase (Matrix.evenPairRegroupEquiv hℓ hr p).2.1
        (Matrix.evenPairRegroupEquiv hℓ hr p).2.2) ∧
    (caseIIM₁ hℓ hr).IsUnitaryBetween ∧ (caseIIM₁ hℓ hr).map (starRingEnd ℂ) = caseIIM₁ hℓ hr ∧
    (caseIIM₁ hℓ hr).det = 1 ∧ (caseIIM₁ hℓ hr)ᴴ = caseIIM₁ hℓ hr := by
  obtain ⟨hUU, hUU', hUs, hUZ, hUR, -, -, -⟩ := sigmaYUnitary_props
  have hZZ : (pauliZ ⊗ₖ pauliZ) * (pauliZ ⊗ₖ pauliZ) = 1 := by
    rw [← Matrix.mul_kronecker_mul]; have : pauliZ * pauliZ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
    rw [this, Matrix.one_kronecker_one]
  have hZH : (pauliZ ⊗ₖ pauliZ)ᴴ = pauliZ ⊗ₖ pauliZ := by
    rw [Matrix.conjTranspose_kronecker]; have : pauliZᴴ = pauliZ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
    rw [this]
  have hZr : (pauliZ ⊗ₖ pauliZ).map (starRingEnd ℂ) = pauliZ ⊗ₖ pauliZ := by
    rw [Matrix.map_star_kronecker]; have : pauliZ.map (starRingEnd ℂ) = pauliZ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
    rw [this]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Matrix.IsIsometry, Usite, regroupLift_conjTranspose, regroupLift_mul,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUU, Matrix.one_kronecker_one,
      regroupLift_one]
  · rw [Matrix.IsCoisometry, Usite, regroupLift_conjTranspose, regroupLift_mul,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUU', Matrix.one_kronecker_one,
      regroupLift_one]
  · rw [Usite, regroupLift_conjTranspose, regroupLift_map_star, regroupLift_mul,
      Matrix.conjTranspose_kronecker, Matrix.map_star_kronecker, ← Matrix.mul_kronecker_mul, hUs,
      regroupLift_pauliX]
  · rw [Usite, caseIIM₁, regroupLift_conjTranspose, regroupLift_mul, regroupLift_mul,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hUZ,
      regroupLift_pauliX]
  · rw [Usite, sympR, regroupLift_conjTranspose, regroupLift_mul, regroupLift_mul, hUR]
    ext p q; simp only [regroupLift, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · have : Matrix.evenPairRegroupEquiv hℓ hr p ≠ Matrix.evenPairRegroupEquiv hℓ hr q :=
        fun h ↦ hpq ((Matrix.evenPairRegroupEquiv hℓ hr).injective h)
      rw [ite_eq_right hpq]; by_cases h1 : (Matrix.evenPairRegroupEquiv hℓ hr p).1 =
          (Matrix.evenPairRegroupEquiv hℓ hr q).1
      · have h2 : (Matrix.evenPairRegroupEquiv hℓ hr p).2 ≠
            (Matrix.evenPairRegroupEquiv hℓ hr q).2 := fun h ↦ this (Prod.ext h1 h)
        simp [h1, h2]
      · simp [h1]
  · rw [Matrix.IsIsometry, caseIIM₁, regroupLift_conjTranspose, hZH, regroupLift_mul, hZZ,
      regroupLift_one]
  · rw [Matrix.IsCoisometry, caseIIM₁, regroupLift_conjTranspose, hZH, regroupLift_mul, hZZ,
      regroupLift_one]
  · rw [caseIIM₁, regroupLift_map_star, hZr]
  · rw [caseIIM₁, regroupLift, Matrix.det_reindex_self, Matrix.det_kronecker, Matrix.det_one,
      one_pow, one_mul, Matrix.det_kronecker,
      show pauliZ.det = -1 by simp [pauliZ, Matrix.det_fin_two]]
    simp
  · rw [caseIIM₁, regroupLift_conjTranspose, hZH]

private theorem swapBit0_eval [NeZero ℓ] [NeZero r] (hℓ : Even ℓ) (hr : Even r)
    (p : Fin ℓ × Fin r) :
    Matrix.evenPairRegroupEquiv hℓ hr (swapBit0 hℓ hr p) =
      ((Matrix.evenPairRegroupEquiv hℓ hr p).1,
        if (Matrix.evenPairRegroupEquiv hℓ hr p).1 = (finZero hℓ, finZero hr) then
          ((Matrix.evenPairRegroupEquiv hℓ hr p).2.2, (Matrix.evenPairRegroupEquiv hℓ hr p).2.1)
        else (Matrix.evenPairRegroupEquiv hℓ hr p).2) := by
  obtain ⟨⟨q, ⟨a, b⟩⟩, hp⟩ : ∃ x, Matrix.evenPairRegroupEquiv hℓ hr p = x := ⟨_, rfl⟩
  have hp' : p = (Matrix.evenPairRegroupEquiv hℓ hr).symm (q, (a, b)) := by
    rw [← hp, Equiv.symm_apply_apply]
  rw [hp', swapBit0]; simp only [Equiv.apply_symm_apply]
  by_cases hq : q = (finZero hℓ, finZero hr)
  · subst hq; fin_cases a <;> fin_cases b <;>
      simp [Equiv.swap_apply_def, (Matrix.evenPairRegroupEquiv hℓ hr).symm.injective.eq_iff]
  · have h1 : (Matrix.evenPairRegroupEquiv hℓ hr).symm (q, (a, b)) ≠
        (Matrix.evenPairRegroupEquiv hℓ hr).symm ((finZero hℓ, finZero hr), (0, 1)) :=
      fun h ↦ hq (congrArg Prod.fst ((Matrix.evenPairRegroupEquiv hℓ hr).symm.injective h))
    have h2 : (Matrix.evenPairRegroupEquiv hℓ hr).symm (q, (a, b)) ≠
        (Matrix.evenPairRegroupEquiv hℓ hr).symm ((finZero hℓ, finZero hr), (1, 0)) :=
      fun h ↦ hq (congrArg Prod.fst ((Matrix.evenPairRegroupEquiv hℓ hr).symm.injective h))
    simp [hq, Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem caseIISwapU_comm_regroupLift [NeZero ℓ] [NeZero r] (hℓ : Even ℓ) (hr : Even r)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hM : Matrix.swapMatrix 2 * M = M * Matrix.swapMatrix 2) :
    caseIISwapU hℓ hr * regroupLift hℓ hr M = regroupLift hℓ hr M * caseIISwapU hℓ hr := by
  let e := Matrix.evenPairRegroupEquiv hℓ hr
  let B (p : Fin (ℓ / 2) × Fin (r / 2)) (s t : Fin 2 × Fin 2) : ℂ :=
    if p = (finZero hℓ, finZero hr) then Matrix.swapMatrix 2 s t else (1 : Matrix _ _ ℂ) s t
  apply (Matrix.reindex e e).injective
  have hD : Matrix.reindex e e (caseIISwapU hℓ hr) = Matrix.of fun i j ↦
      if i.1 = j.1 then B i.1 i.2 j.2 else 0 := by
    ext ⟨p, ⟨a, b⟩⟩ ⟨q, ⟨c, d⟩⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, caseIISwapU,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq]
    have hev := swapBit0_eval hℓ hr (e.symm (p, (a, b)))
    simp only [e, Equiv.apply_symm_apply] at hev
    have hiff : swapBit0 hℓ hr (e.symm (p, (a, b))) = e.symm (q, (c, d)) ↔
        (p, if p = (finZero hℓ, finZero hr) then (b, a) else (a, b)) = (q, (c, d)) := by
      rw [← e.injective.eq_iff, hev, Equiv.apply_symm_apply]
    rw [if_congr hiff rfl rfl]
    by_cases hpq : p = q
    · subst hpq; by_cases hp : p = (finZero hℓ, finZero hr)
      · simp [B, hp, Matrix.swapMatrix_apply, and_comm]
      · simp [B, hp, Matrix.one_apply]
    · simp [hpq]
  have hL : Matrix.reindex e e (regroupLift hℓ hr M) =
      (1 : Matrix (Fin (ℓ / 2) × Fin (r / 2)) _ ℂ) ⊗ₖ M := by
    ext i j; simp [regroupLift, e]
  rw [Matrix.reindex_apply, Matrix.reindex_apply, ← Matrix.submatrix_mul_equiv _ _ e.symm e.symm,
    ← Matrix.submatrix_mul_equiv _ _ e.symm e.symm]
  change Matrix.reindex e e (caseIISwapU hℓ hr) * Matrix.reindex e e (regroupLift hℓ hr M) =
    Matrix.reindex e e (regroupLift hℓ hr M) * Matrix.reindex e e (caseIISwapU hℓ hr)
  rw [hD, hL]; ext ⟨p, s⟩ ⟨q, t⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_eq_single p (fun x hx ↦ by simp [Ne.symm hx]),
    Fintype.sum_eq_single q (fun x hx ↦ by simp [hx])]
  by_cases hpq : p = q
  · subst hpq; simp only [↓reduceIte, one_mul]
    by_cases h0 : p = (finZero hℓ, finZero hr)
    · simpa only [B, h0, ↓reduceIte, Matrix.mul_apply] using congrFun (congrFun hM s) t
    · simpa only [B, h0, ↓reduceIte, Matrix.mul_apply] using
        congrFun (congrFun (Matrix.one_mul M |>.trans (Matrix.mul_one M).symm) s) t
  · simp [hpq]

/-- `caseIISwapU hℓ hr` is a real self-adjoint involutive unitary of determinant `-1` commuting
with both `sympR hℓ hr` and `Matrix.sourceSkewForm hℓ ⊗ₖ Matrix.sourceSkewForm hr`. -/
theorem caseIISwapU_props [NeZero ℓ] [NeZero r] (hℓ : Even ℓ) (hr : Even r) :
    (caseIISwapU hℓ hr).IsUnitaryBetween ∧
    (caseIISwapU hℓ hr).map (starRingEnd ℂ) = caseIISwapU hℓ hr ∧
    (caseIISwapU hℓ hr).det = -1 ∧
    caseIISwapU hℓ hr * caseIISwapU hℓ hr = 1 ∧
    (caseIISwapU hℓ hr)ᴴ = caseIISwapU hℓ hr ∧
    caseIISwapU hℓ hr * sympR hℓ hr = sympR hℓ hr * caseIISwapU hℓ hr ∧
    caseIISwapU hℓ hr * (Matrix.sourceSkewForm hℓ ⊗ₖ Matrix.sourceSkewForm hr) =
      (Matrix.sourceSkewForm hℓ ⊗ₖ Matrix.sourceSkewForm hr) * caseIISwapU hℓ hr := by
  have hinv (p : Fin ℓ × Fin r) : swapBit0 hℓ hr (swapBit0 hℓ hr p) = p :=
    Equiv.swap_apply_self _ _ _
  have hH : (caseIISwapU hℓ hr)ᴴ = caseIISwapU hℓ hr := by
    ext p q; simp only [caseIISwapU, Matrix.conjTranspose_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
      apply_ite star, star_one, star_zero]
    exact if_congr ⟨fun h ↦ by rw [← h, hinv], fun h ↦ by rw [← h, hinv]⟩ rfl rfl
  have hmul : caseIISwapU hℓ hr * caseIISwapU hℓ hr = 1 := by
    ext p q; rw [Matrix.mul_apply, Fintype.sum_eq_single (swapBit0 hℓ hr p)
      (fun x hx ↦ by simp [caseIISwapU, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Ne.symm hx])]
    simp [caseIISwapU, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hinv, Matrix.one_apply]
  refine ⟨⟨by rw [Matrix.IsIsometry, hH, hmul], by rw [Matrix.IsCoisometry, hH, hmul]⟩, ?_, ?_,
    hmul, hH, caseIISwapU_comm_regroupLift hℓ hr _ sigmaYUnitary_props.2.2.2.2.2.2.1, ?_⟩
  · ext p q; simp only [caseIISwapU, Matrix.map_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    split_ifs <;> simp
  · rw [caseIISwapU, Matrix.det_permutation, swapBit0, Equiv.Perm.sign_swap]
    · simp
    · intro h
      have h01 : (0 : Fin 2) = 1 :=
        congrArg (fun x ↦ x.2.1) ((Matrix.evenPairRegroupEquiv hℓ hr).symm.injective h)
      exact absurd h01 (by decide)
  · rw [sourceSkewForm_kronecker_eq_regroupLift hℓ hr]
    exact caseIISwapU_comm_regroupLift hℓ hr _ sigmaYUnitary_props.2.2.2.2.2.2.2

/-- Bond-2 real unitary MPO tensor realizing the product of the shifted `sympR hr hℓ` layer and
the unshifted `sympR hℓ hr` layer in the `σ_y`-eigenbasis. -/
noncomputable def caseIIW0Tensor (hℓ : Even ℓ) (hr : Even r) :
    MPTensor ((Fin ℓ × Fin r) × (Fin ℓ × Fin r)) (Fin 2) :=
  ketLeftMul (braRightMul (diagBondTensor (fun p ↦ (Matrix.evenPairRegroupEquiv hℓ hr p).2.1)
    fun p ap ↦ rPhase (Matrix.evenPairRegroupEquiv hℓ hr p).2.1
      (Matrix.evenPairRegroupEquiv hℓ hr p).2.2 *
      rPhase (Matrix.evenPairRegroupEquiv hℓ hr p).2.2 ap) (Usite hℓ hr)ᴴ) (Usite hℓ hr)

private theorem caseIIW0Tensor_diagForm [NeZero ℓ] [NeZero r] (hℓ : Even ℓ) (hr : Even r)
    (N : ℕ) [NeZero N] :
    mpo (caseIIW0Tensor hℓ hr) N = (Matrix.piKronecker fun _ : Fin N ↦ Usite hℓ hr) *
      (Matrix.diagonal fun σ : Fin N → Fin ℓ × Fin r ↦
        ∏ x : Fin N, rPhase (Matrix.evenPairRegroupEquiv hℓ hr (σ x)).2.1
          (Matrix.evenPairRegroupEquiv hℓ hr (σ x)).2.2 *
          rPhase (Matrix.evenPairRegroupEquiv hℓ hr (σ x)).2.2
            (Matrix.evenPairRegroupEquiv hℓ hr (σ (x + 1))).2.1) *
      (Matrix.piKronecker fun _ : Fin N ↦ Usite hℓ hr)ᴴ ∧
    mpo (caseIIW0Tensor hℓ hr) N ∈ Matrix.unitaryGroup _ ℂ ∧
    (mpo (caseIIW0Tensor hℓ hr) N).map (starRingEnd ℂ) = mpo (caseIIW0Tensor hℓ hr) N := by
  let e := Matrix.evenPairRegroupEquiv hℓ hr
  obtain ⟨hUu, hUflip, -, -, -, -, -, -⟩ := Usite_and_M₁_props hℓ hr
  let sgn (a : Fin 2) : ℂ := if a = 0 then 1 else -1
  have hrp : ∀ a b : Fin 2, rPhase a b * star (rPhase a b) = 1 ∧
      star (rPhase (Equiv.swap 0 1 a) (Equiv.swap 0 1 b)) = -(sgn a * sgn b) * rPhase a b := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [rPhase, sgn]
  exact mpo_diagConj_real_unitary (N := N) (Usite hℓ hr) (flipPair hℓ hr)
    (fun p ↦ (e p).2.1) (fun p ap ↦ rPhase (e p).2.1 (e p).2.2 * rPhase (e p).2.2 ap) hUu hUflip
    (fun p ap ↦ by
      rw [star_mul']
      calc _ = (rPhase (e p).2.1 (e p).2.2 * star (rPhase (e p).2.1 (e p).2.2)) *
          (rPhase (e p).2.2 ap * star (rPhase (e p).2.2 ap)) := by ring
        _ = 1 := by rw [(hrp _ _).1, (hrp _ _).1, mul_one])
    (fun σ ↦ by
      have hfl (p : Fin ℓ × Fin r) : (e (flipPair hℓ hr p)).2 =
          (Equiv.swap 0 1 (e p).2.1, Equiv.swap 0 1 (e p).2.2) := by
        simp [e, flipPair, Prod.map]
      have hsgn2 (a : Fin 2) : sgn a * sgn a = 1 := by fin_cases a <;> simp [sgn]
      have hfac (x : Fin N) :
          star (rPhase (e (flipPair hℓ hr (σ x))).2.1 (e (flipPair hℓ hr (σ x))).2.2 *
            rPhase (e (flipPair hℓ hr (σ x))).2.2 (e (flipPair hℓ hr (σ (x + 1)))).2.1) =
          (sgn (e (σ x)).2.1 * sgn (e (σ (x + 1))).2.1) *
          (rPhase (e (σ x)).2.1 (e (σ x)).2.2 * rPhase (e (σ x)).2.2 (e (σ (x + 1))).2.1) := by
        rw [hfl, hfl, star_mul, (hrp _ _).2, (hrp _ _).2]
        linear_combination (sgn (e (σ x)).2.1 * sgn (e (σ (x + 1))).2.1 *
          rPhase (e (σ x)).2.1 (e (σ x)).2.2 * rPhase (e (σ x)).2.2 (e (σ (x + 1))).2.1) *
          hsgn2 (e (σ x)).2.2
      simp_rw [hfac, Finset.prod_mul_distrib]
      have htel :
          (∏ x : Fin N, sgn (e (σ x)).2.1) * (∏ x : Fin N, sgn (e (σ (x + 1))).2.1) = 1 := by
        rw [Fintype.prod_equiv (Equiv.addRight (1 : Fin N)) (fun x ↦ sgn (e (σ (x + 1))).2.1)
          (fun x ↦ sgn (e (σ x)).2.1) (fun _ ↦ rfl), ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun x _ ↦ hsgn2 _
      rw [htel, one_mul])

/-- At every positive chain length `N`, `caseIIW0Tensor hℓ hr` generates a real unitary MPO equal to
the shifted `sympR hr hℓ` tensor power times the unshifted `sympR hℓ hr` tensor power. -/
theorem caseIIW0Tensor_props [NeZero ℓ] [NeZero r] (hℓ : Even ℓ) (hr : Even r)
    (N : ℕ) [NeZero N] :
    mpo (caseIIW0Tensor hℓ hr) N ∈ Matrix.unitaryGroup _ ℂ ∧
    (mpo (caseIIW0Tensor hℓ hr) N).map (starRingEnd ℂ) = mpo (caseIIW0Tensor hℓ hr) N ∧
    Matrix.reindex shiftPair.symm shiftPair.symm
        (Matrix.piKronecker fun _ : Fin N ↦ sympR hr hℓ) *
      (Matrix.piKronecker fun _ : Fin N ↦ sympR hℓ hr) = mpo (caseIIW0Tensor hℓ hr) N := by
  let e := Matrix.evenPairRegroupEquiv hℓ hr
  obtain ⟨hUu, -, -, hUR, -, -, -, -⟩ := Usite_and_M₁_props hℓ hr
  obtain ⟨hUu', -, -, hUR', -, -, -, -⟩ := Usite_and_M₁_props hr hℓ
  have h123 := caseIIW0Tensor_diagForm hℓ hr N
  refine ⟨h123.2.1, h123.2.2, ?_⟩
  have hUs_apply {n₁ n₂ : ℕ} (hn₁ : Even n₁) (hn₂ : Even n₂) (a a' : Fin n₁) (b b' : Fin n₂) :
      Usite hn₁ hn₂ (a, b) (a', b') =
        (Matrix.reindex (Matrix.evenPairEquiv hn₁) (Matrix.evenPairEquiv hn₁)
          ((1 : Matrix (Fin (n₁ / 2)) _ ℂ) ⊗ₖ sigmaYUnitary)) a a' *
        (Matrix.reindex (Matrix.evenPairEquiv hn₂) (Matrix.evenPairEquiv hn₂)
          ((1 : Matrix (Fin (n₂ / 2)) _ ℂ) ⊗ₖ sigmaYUnitary)) b b' := by
    simp only [Usite, regroupLift, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.evenPairRegroupEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.prodProdProdComm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : ((Matrix.evenPairEquiv hn₁).symm a).1 =
        ((Matrix.evenPairEquiv hn₁).symm a').1 <;>
      by_cases h2 : ((Matrix.evenPairEquiv hn₂).symm b).1 =
        ((Matrix.evenPairEquiv hn₂).symm b').1 <;>
      simp [h1, h2]
  let PU := Matrix.piKronecker fun _ : Fin N ↦ Usite hℓ hr
  have hpiShift : Matrix.reindex shiftPair.symm shiftPair.symm
      (Matrix.piKronecker fun _ : Fin N ↦ Usite hr hℓ) = PU := by
    ext σ τ
    simp only [PU, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.piKronecker_apply, shiftPair, Equiv.coe_fn_mk, hUs_apply, Finset.prod_mul_distrib]
    have hsh : (∏ x : Fin N, ((1 : Matrix (Fin (ℓ / 2)) _ ℂ) ⊗ₖ sigmaYUnitary)
          ((Matrix.evenPairEquiv hℓ).symm (σ (x + 1)).1)
          ((Matrix.evenPairEquiv hℓ).symm (τ (x + 1)).1)) =
        ∏ x : Fin N, ((1 : Matrix (Fin (ℓ / 2)) _ ℂ) ⊗ₖ sigmaYUnitary)
          ((Matrix.evenPairEquiv hℓ).symm (σ x).1)
          ((Matrix.evenPairEquiv hℓ).symm (τ x).1) :=
      Fintype.prod_equiv (Equiv.addRight (1 : Fin N)) _ _ fun _ ↦ rfl
    rw [hsh, mul_comm]
  have hsymp {n₁ n₂ : ℕ} (hn₁ : Even n₁) (hn₂ : Even n₂) (hUu_ : (Usite hn₁ hn₂).IsUnitaryBetween)
      (hUR_ : (Usite hn₁ hn₂)ᴴ * sympR hn₁ hn₂ * Usite hn₁ hn₂ =
        Matrix.diagonal fun p ↦ rPhase (Matrix.evenPairRegroupEquiv hn₁ hn₂ p).2.1
          (Matrix.evenPairRegroupEquiv hn₁ hn₂ p).2.2) :
      sympR hn₁ hn₂ = Usite hn₁ hn₂ *
        (Matrix.diagonal fun p ↦ rPhase (Matrix.evenPairRegroupEquiv hn₁ hn₂ p).2.1
          (Matrix.evenPairRegroupEquiv hn₁ hn₂ p).2.2) * (Usite hn₁ hn₂)ᴴ := by
    rw [← hUR_]; calc sympR hn₁ hn₂ = (Usite hn₁ hn₂ * (Usite hn₁ hn₂)ᴴ) * sympR hn₁ hn₂ *
        (Usite hn₁ hn₂ * (Usite hn₁ hn₂)ᴴ) := by rw [hUu_.2, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hsymp hr hℓ hUu' hUR', hsymp hℓ hr hUu hUR, ← Matrix.piKronecker_mul,
    ← Matrix.piKronecker_mul, ← Matrix.piKronecker_mul, ← Matrix.piKronecker_mul,
    Matrix.reindex_apply, Equiv.symm_symm, ← Matrix.submatrix_mul_equiv _ _ shiftPair shiftPair,
    ← Matrix.submatrix_mul_equiv _ _ shiftPair shiftPair]
  change (Matrix.reindex shiftPair.symm shiftPair.symm
      (Matrix.piKronecker fun _ : Fin N ↦ Usite hr hℓ) *
    Matrix.reindex shiftPair.symm shiftPair.symm (Matrix.piKronecker fun _ : Fin N ↦
      Matrix.diagonal fun q ↦ rPhase (Matrix.evenPairRegroupEquiv hr hℓ q).2.1
        (Matrix.evenPairRegroupEquiv hr hℓ q).2.2) *
    Matrix.reindex shiftPair.symm shiftPair.symm
      (Matrix.piKronecker fun _ : Fin N ↦ (Usite hr hℓ)ᴴ)) *
    (PU * (Matrix.piKronecker fun _ : Fin N ↦ Matrix.diagonal fun p ↦
        rPhase (e p).2.1 (e p).2.2) * (Matrix.piKronecker fun _ : Fin N ↦ (Usite hℓ hr)ᴴ)) = _
  have hpiShiftH : Matrix.reindex shiftPair.symm shiftPair.symm
      (Matrix.piKronecker fun _ : Fin N ↦ (Usite hr hℓ)ᴴ) = PUᴴ := by
    rw [← Matrix.conjTranspose_piKronecker, ← hpiShift]; rfl
  have hPUcancel : PUᴴ * PU = 1 := by
    rw [Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul,
      show (Usite hℓ hr)ᴴ * Usite hℓ hr = 1 from hUu.1, Matrix.piKronecker_one]
  rw [hpiShift, hpiShiftH, h123.1, ← Matrix.conjTranspose_piKronecker, Matrix.piKronecker_diagonal,
    Matrix.piKronecker_diagonal]
  have hDshift : Matrix.reindex shiftPair.symm shiftPair.symm
      (Matrix.diagonal fun τ : Fin N → Fin r × Fin ℓ ↦
        ∏ x : Fin N, rPhase (Matrix.evenPairRegroupEquiv hr hℓ (τ x)).2.1
          (Matrix.evenPairRegroupEquiv hr hℓ (τ x)).2.2) =
      Matrix.diagonal fun σ : Fin N → Fin ℓ × Fin r ↦
        ∏ x : Fin N, rPhase (e (σ x)).2.2 (e (σ (x + 1))).2.1 := by
    ext σ τ
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply, Equiv.symm_symm,
      (shiftPair (ℓ := ℓ) (r := r) (N := N)).injective.eq_iff]; rfl
  rw [hDshift]
  calc _ = PU * ((Matrix.diagonal fun σ ↦ ∏ x : Fin N, rPhase (e (σ x)).2.2 (e (σ (x + 1))).2.1) *
        (PUᴴ * PU) *
        (Matrix.diagonal fun σ ↦ ∏ x : Fin N, rPhase (e (σ x)).2.1 (e (σ x)).2.2)) * PUᴴ := by
          dsimp only [PU]; simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hPUcancel, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      congr 2; congr 1; funext σ; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _

/-- The exponent `k` of the weight `i ^ k` in `caseIIWeight`. -/
private def caseIIExponent (c : Bool) (sa sb ap satp : Fin 2) : ℕ :=
  let sat := if c then sb else sa
  let sbt := if c then sa else sb
  let tSym := xor (xor (decide (sb = 1 ∧ ap = 1)) (decide (sbt = 1 ∧ satp = 1)))
    (xor (decide (sa = 1 ∧ sat = 0)) (decide (ap = 1 ∧ satp = 0)))
  if tSym then (if sa = 0 then 1 else 3) else 0

private def caseIIWeight (c : Bool) (sa sb ap satp : Fin 2) : ℂ :=
  Complex.I ^ caseIIExponent c sa sb ap satp

private theorem star_I_pow (k : ℕ) : star (Complex.I ^ k) = Complex.I ^ (3 * k) := by
  rw [star_pow, pow_mul, Complex.I_pow_three]; simp

private theorem I_pow_congr {j k : ℕ} (h : j % 4 = k % 4) : Complex.I ^ j = Complex.I ^ k := by
  rw [Complex.I_pow_eq_pow_mod, h, ← Complex.I_pow_eq_pow_mod]

private theorem caseIIWeight_props (c : Bool) (sa sb ap satp : Fin 2) :
    let sw := Equiv.swap (0 : Fin 2) 1
    let sat := if c then sb else sa
    let sbt := if c then sa else sb
    let phi (a s : Fin 2) : ℂ := if a = s then 1 else Complex.I
    caseIIWeight c sa sb ap satp * star (caseIIWeight c sa sb ap satp) = 1 ∧
    star (caseIIWeight c (sw sa) (sw sb) (sw ap) (sw satp)) = caseIIWeight c sa sb ap satp ∧
    caseIIWeight c sa sb ap satp * star (caseIIWeight c (sw sa) (sw sb) (sw ap) (sw satp)) =
      rPhase sb ap * star (rPhase sbt satp) * (star (phi sa sat) * phi ap satp) := by
  have hr (a b : Fin 2) : rPhase a b = Complex.I ^ (if a = b then 3 else 0) := by
    unfold rPhase; split_ifs <;> simp
  have hphi (a s : Fin 2) :
      (if a = s then 1 else Complex.I) = Complex.I ^ (if a = s then 0 else 1) := by
    split_ifs <;> simp
  dsimp only [caseIIWeight]
  simp only [hr, hphi, star_I_pow, ← pow_add]
  refine ⟨(I_pow_congr (k := 0) (by omega)).trans (pow_zero _), I_pow_congr ?_, I_pow_congr ?_⟩
  · revert c sa sb ap satp; decide
  · revert c sa sb ap satp; decide

private theorem continuous_braRightMul_matrix {T β : Type*} [TopologicalSpace T] [Fintype β] {D : ℕ}
    (A : MPTensor (β × β) (Fin D)) {M : T → Matrix β β ℂ} (hM : Continuous M) :
    Continuous fun t ↦ braRightMul A (M t) :=
  continuous_pi fun p ↦ continuous_finsetSum _ fun k _ ↦
    (hM.matrix_elem k p.2).smul continuous_const

private theorem continuous_ketLeftMul_matrix {T β : Type*} [TopologicalSpace T] [Fintype β] {D : ℕ}
    (A : MPTensor (β × β) (Fin D)) {M : T → Matrix β β ℂ} (hM : Continuous M) :
    Continuous fun t ↦ ketLeftMul A (M t) :=
  continuous_pi fun p ↦ continuous_finsetSum _ fun k _ ↦
    (hM.matrix_elem p.1 k).smul continuous_const

/-- **Case II bond-16 real commutator path.** For even `ℓ, r > 0`, there is a continuous path of
real unitary MPO tensors of bond dimension `16` joining `1` to the commutator
`W₀ D^{\otimes N} W₀^\dagger D^{\otimes N}` where `W₀ = caseIIW0Tensor hℓ hr` and
`D = caseIISwapU hℓ hr`. -/
theorem exists_caseIICommutatorPath [NeZero ℓ] [NeZero r] (hℓ : Even ℓ) (hr : Even r) :
    ∃ (C : unitInterval → MPTensor ((Fin ℓ × Fin r) × (Fin ℓ × Fin r)) (Fin (4 * 4))),
      Continuous C ∧
      (∀ t N, 0 < N → mpo (C t) N ∈ Matrix.unitaryGroup _ ℂ ∧
        (mpo (C t) N).map (starRingEnd ℂ) = mpo (C t) N) ∧
      (∀ N, 0 < N → mpo (C 0) N = 1) ∧
      (∀ (N : ℕ) [NeZero N], mpo (C 1) N =
        mpo (caseIIW0Tensor hℓ hr) N * (Matrix.piKronecker fun _ : Fin N ↦ caseIISwapU hℓ hr) *
          (mpo (caseIIW0Tensor hℓ hr) N)ᴴ *
          (Matrix.piKronecker fun _ : Fin N ↦ caseIISwapU hℓ hr)) := by
  obtain ⟨hUu, hUflip, hUM₁, -, hM₁u, hM₁r, hM₁det, hM₁H⟩ := Usite_and_M₁_props hℓ hr
  obtain ⟨-, -, -, -, hDH, -, -⟩ := caseIISwapU_props hℓ hr
  let e := Matrix.evenPairRegroupEquiv hℓ hr
  let cOf (p : Fin ℓ × Fin r) : Bool := decide ((e p).1 = (finZero hℓ, finZero hr))
  let idx (p : Fin ℓ × Fin r) : Fin 4 :=
    finProdFinEquiv (m := 2) (n := 2) ((e p).2.1, (e (swapBit0 hℓ hr p)).2.1)
  let w (p : Fin ℓ × Fin r) (k : Fin 4) : ℂ :=
    caseIIWeight (cOf p) (e p).2.1 (e p).2.2 ((finProdFinEquiv (m := 2) (n := 2)).symm k).1
      ((finProdFinEquiv (m := 2) (n := 2)).symm k).2
  let Acomp : MPTensor ((Fin ℓ × Fin r) × (Fin ℓ × Fin r)) (Fin 4) :=
    ketLeftMul (braRightMul (diagBondTensor idx w) (Usite hℓ hr)ᴴ) (Usite hℓ hr)
  let Abar : MPTensor ((Fin ℓ × Fin r) × (Fin ℓ × Fin r)) (Fin 4) :=
    ketLeftMul (braRightMul (diagBondTensor idx fun p k ↦ star (w p k)) (Usite hℓ hr)ᴴ)
      (Usite hℓ hr)
  have hfl_e (p : Fin ℓ × Fin r) : e (flipPair hℓ hr p) =
      ((e p).1, (Equiv.swap 0 1 (e p).2.1, Equiv.swap 0 1 (e p).2.2)) := by
    simp [e, flipPair, Prod.map]
  have hfl_sw (p : Fin ℓ × Fin r) :
      (e (swapBit0 hℓ hr (flipPair hℓ hr p))).2.1 = Equiv.swap 0 1 (e (swapBit0 hℓ hr p)).2.1 := by
    rw [swapBit0_eval, swapBit0_eval, hfl_e]; dsimp only; split_ifs <;> rfl
  have hw_fl (p q : Fin ℓ × Fin r) :
      w (flipPair hℓ hr p) (idx (flipPair hℓ hr q)) =
        caseIIWeight (cOf p) (Equiv.swap 0 1 (e p).2.1) (Equiv.swap 0 1 (e p).2.2)
          (Equiv.swap 0 1 (e q).2.1) (Equiv.swap 0 1 (e (swapBit0 hℓ hr q)).2.1) := by
    simp only [w, cOf, idx, hfl_e, hfl_sw, Equiv.symm_apply_apply]
  have hA (N : ℕ) [NeZero N] := mpo_diagConj_real_unitary (N := N) (Usite hℓ hr) (flipPair hℓ hr)
    idx w hUu hUflip (fun p k ↦ (caseIIWeight_props _ _ _ _ _).1)
    (fun σ ↦ Finset.prod_congr rfl fun x _ ↦ by
      rw [hw_fl]; simp only [w, idx, Equiv.symm_apply_apply]
      exact (caseIIWeight_props _ _ _ _ _).2.1)
  have hAb (N : ℕ) [NeZero N] := mpo_diagConj_real_unitary (N := N) (Usite hℓ hr) (flipPair hℓ hr)
    idx (fun p k ↦ star (w p k)) hUu hUflip
    (fun p k ↦ by rw [star_star, mul_comm]; exact (caseIIWeight_props _ _ _ _ _).1)
    (fun σ ↦ Finset.prod_congr rfl fun x _ ↦ by
      rw [hw_fl, star_star]; simp only [w, idx, Equiv.symm_apply_apply]
      simpa using congrArg star (caseIIWeight_props (cOf (σ x)) (e (σ x)).2.1 (e (σ x)).2.2
        (e (σ (x + 1))).2.1 (e (swapBit0 hℓ hr (σ (x + 1)))).2.1).2.1)
  obtain ⟨γM, hγM⟩ := Matrix.IsUnitaryBetween.joinedIn_real_of_det_eq (Equiv.refl _)
    Matrix.isUnitaryBetween_one hM₁u
    (Matrix.map_one _ (map_zero _) (map_one _)) hM₁r (by simpa using hM₁det.symm)
  let C : unitInterval → MPTensor ((Fin ℓ × Fin r) × (Fin ℓ × Fin r)) (Fin (4 * 4)) := fun t ↦
    mulTensor (braRightMul Acomp (γM t)) (braRightMul Abar (γM t)ᴴ)
  have hMH : Continuous (fun t ↦ (γM t)ᴴ) := continuous_pi fun i ↦ continuous_pi fun j ↦
    Complex.continuous_conj.comp ((continuous_apply i).comp
      ((continuous_apply j).comp γM.continuous))
  refine ⟨C, continuous_mulTensor (continuous_braRightMul_matrix Acomp γM.continuous)
      (continuous_braRightMul_matrix Abar hMH),
    fun t N hN ↦ by
      have : NeZero N := ⟨hN.ne'⟩
      exact commutator_mpo_real_unitary Acomp Abar (γM t) N (hA N).2 (hAb N).2 (hγM t).1 (hγM t).2,
    fun N hN ↦ ?_, fun N _ ↦ ?_⟩
  · have : NeZero N := ⟨hN.ne'⟩
    let PU := Matrix.piKronecker fun _ : Fin N ↦ Usite hℓ hr
    have hPU : PUᴴ * PU = 1 := by
      rw [Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul,
        show (Usite hℓ hr)ᴴ * Usite hℓ hr = 1 from hUu.1, Matrix.piKronecker_one]
    have hPU' : PU * PUᴴ = 1 := by
      rw [Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul,
        show Usite hℓ hr * (Usite hℓ hr)ᴴ = 1 from hUu.2, Matrix.piKronecker_one]
    rw [show C 0 = mulTensor (braRightMul Acomp 1) (braRightMul Abar 1) by simp [C, γM.source],
      mpo_mulTensor, mpo_braRightMul_piKronecker, mpo_braRightMul_piKronecker,
      Matrix.piKronecker_one, Matrix.mul_one, Matrix.mul_one, (hA N).1, (hAb N).1]
    calc _ = PU * ((Matrix.diagonal fun σ ↦ ∏ x : Fin N, w (σ x) (idx (σ (x + 1)))) * (PUᴴ * PU) *
            (Matrix.diagonal fun σ ↦ ∏ x : Fin N, star (w (σ x) (idx (σ (x + 1)))))) * PUᴴ := by
              simp only [PU, Matrix.mul_assoc]
      _ = 1 := by
        rw [hPU, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
          show (Matrix.diagonal fun σ : Fin N → Fin ℓ × Fin r ↦
              (∏ x : Fin N, w (σ x) (idx (σ (x + 1)))) *
                ∏ x : Fin N, star (w (σ x) (idx (σ (x + 1))))) = 1 by
            rw [← Matrix.diagonal_one]; congr; funext σ; rw [← Finset.prod_mul_distrib]
            exact Finset.prod_eq_one fun _ _ ↦ (caseIIWeight_props _ _ _ _ _).1,
          Matrix.mul_one, hPU']
  · let PU := Matrix.piKronecker fun _ : Fin N ↦ Usite hℓ hr
    let PD := Matrix.piKronecker fun _ : Fin N ↦ caseIISwapU hℓ hr
    let PM₁ := Matrix.piKronecker fun _ : Fin N ↦ caseIIM₁ hℓ hr
    let Pfl := Matrix.piKronecker fun _ : Fin N ↦ Equiv.Perm.permMatrix ℂ (flipPair hℓ hr)
    have hPUsD : PUᴴ * PD * PU = PD := by
      simp only [PU, PD, Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
      congr 1; funext _
      rw [Matrix.mul_assoc, show caseIISwapU hℓ hr * Usite hℓ hr = Usite hℓ hr * caseIISwapU hℓ hr
          from caseIISwapU_comm_regroupLift hℓ hr _ sigmaYUnitary_props.2.2.2.2.2.1,
        ← Matrix.mul_assoc, hUu.1, Matrix.one_mul]
    have hPM₁ : PUᴴ * PM₁ * PU = Pfl := by
      simp only [PU, PM₁, Pfl, Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul, hUM₁]
    have hPflH : Pflᴴ = Pfl := by
      simp only [Pfl, Matrix.conjTranspose_piKronecker]; congr 1; funext _
      rw [← hUM₁, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hM₁H, Matrix.mul_assoc]
    have hPDH : PDᴴ = PD := by simp only [PD, Matrix.conjTranspose_piKronecker, hDH]
    have hPU' : PU * PUᴴ = 1 := by
      rw [Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul,
        show Usite hℓ hr * (Usite hℓ hr)ᴴ = 1 from hUu.2, Matrix.piKronecker_one]
    have hM₁_comm_U : PUᴴ * PM₁ = Pfl * PUᴴ := by
      rw [← hPM₁, Matrix.mul_assoc, Matrix.mul_assoc, hPU', Matrix.mul_one]
    have hD_comm_U : PUᴴ * PD = PD * PUᴴ := by
      calc PUᴴ * PD = PUᴴ * PD * (PU * PUᴴ) := by rw [hPU', Matrix.mul_one]
        _ = (PUᴴ * PD * PU) * PUᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hPUsD]
    rw [show C 1 = mulTensor (braRightMul Acomp (caseIIM₁ hℓ hr))
        (braRightMul Abar (caseIIM₁ hℓ hr)ᴴ) by simp [C, γM.target],
      mpo_mulTensor, mpo_braRightMul_piKronecker, mpo_braRightMul_piKronecker, hM₁H, (hA N).1,
      (hAb N).1, (caseIIW0Tensor_diagForm hℓ hr N).1, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    let dA : (Fin N → Fin ℓ × Fin r) → ℂ := fun σ ↦ ∏ x : Fin N, w (σ x) (idx (σ (x + 1)))
    let dAb : (Fin N → Fin ℓ × Fin r) → ℂ := fun σ ↦ ∏ x : Fin N, star (w (σ x) (idx (σ (x + 1))))
    let dW : (Fin N → Fin ℓ × Fin r) → ℂ := fun σ ↦
      ∏ x : Fin N, rPhase (e (σ x)).2.1 (e (σ x)).2.2 * rPhase (e (σ x)).2.2 (e (σ (x + 1))).2.1
    change (PU * Matrix.diagonal dA * PUᴴ * PM₁) * (PU * Matrix.diagonal dAb * PUᴴ * PM₁) =
      PU * Matrix.diagonal dW * PUᴴ * PD * (PU * (Matrix.diagonal (star dW) * PUᴴ)) * PD
    have hLHS : (PU * Matrix.diagonal dA * PUᴴ * PM₁) * (PU * Matrix.diagonal dAb * PUᴴ * PM₁) =
        PU * (Matrix.diagonal dA * (Pfl * Matrix.diagonal dAb * Pflᴴ)) * PUᴴ := by
      rw [hPflH]
      calc _ = PU * Matrix.diagonal dA * (PUᴴ * PM₁ * PU) * Matrix.diagonal dAb * (PUᴴ * PM₁) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hPM₁, hM₁_comm_U]; simp only [Matrix.mul_assoc]
    have hRHS : PU * Matrix.diagonal dW * PUᴴ * PD * (PU * (Matrix.diagonal (star dW) * PUᴴ)) * PD =
        PU * (Matrix.diagonal dW * (PD * Matrix.diagonal (star dW) * PDᴴ)) * PUᴴ := by
      rw [hPDH]
      calc _ = PU * Matrix.diagonal dW * (PUᴴ * PD * PU) * Matrix.diagonal (star dW) *
            (PUᴴ * PD) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hPUsD, hD_comm_U]; simp only [Matrix.mul_assoc]
    rw [hLHS, hRHS]
    dsimp only [Pfl, PD, caseIISwapU]
    rw [piKronecker_perm_conj_diag (flipPair hℓ hr), piKronecker_perm_conj_diag (swapBit0 hℓ hr),
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 2; congr 1; funext σ
    let phi (a s : Fin 2) : ℂ := if a = s then 1 else Complex.I
    have hrp_u (a b : Fin 2) : rPhase a b * star (rPhase a b) = 1 := by
      fin_cases a <;> fin_cases b <;> simp [rPhase]
    have hphi_u (a s : Fin 2) : star (phi a s) * phi a s = 1 := by
      fin_cases a <;> fin_cases s <;> simp [phi]
    have hrp_symm (a b : Fin 2) : rPhase b a = rPhase a b := by
      fin_cases a <;> fin_cases b <;> rfl
    dsimp only [dA, dAb, dW, Function.comp_apply, Pi.star_apply]
    rw [star_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    have hLfac (x : Fin N) :
        w (σ x) (idx (σ (x + 1))) *
            star (w (flipPair hℓ hr (σ x)) (idx (flipPair hℓ hr (σ (x + 1))))) =
          (rPhase (e (σ x)).2.2 (e (σ (x + 1))).2.1 *
            star (rPhase (e (swapBit0 hℓ hr (σ x))).2.2 (e (swapBit0 hℓ hr (σ (x + 1)))).2.1)) *
          (star (phi (e (σ x)).2.1 (e (swapBit0 hℓ hr (σ x))).2.1) *
            phi (e (σ (x + 1))).2.1 (e (swapBit0 hℓ hr (σ (x + 1)))).2.1) := by
      rw [hw_fl]
      have hsat : (if cOf (σ x) then (e (σ x)).2.2 else (e (σ x)).2.1) =
          (e (swapBit0 hℓ hr (σ x))).2.1 := by
        dsimp only [e, cOf]; rw [swapBit0_eval]; simp only [decide_eq_true_eq]
        split_ifs <;> rfl
      have hsbt : (if cOf (σ x) then (e (σ x)).2.1 else (e (σ x)).2.2) =
          (e (swapBit0 hℓ hr (σ x))).2.2 := by
        dsimp only [e, cOf]; rw [swapBit0_eval]; simp only [decide_eq_true_eq]
        split_ifs <;> rfl
      have h3 := (caseIIWeight_props (cOf (σ x)) (e (σ x)).2.1 (e (σ x)).2.2
        (e (σ (x + 1))).2.1 (e (swapBit0 hℓ hr (σ (x + 1)))).2.1).2.2
      simp only [w, idx, Equiv.symm_apply_apply]; rw [h3, hsat, hsbt]
    have hRfac (x : Fin N) :
        rPhase (e (σ x)).2.1 (e (σ x)).2.2 * rPhase (e (σ x)).2.2 (e (σ (x + 1))).2.1 *
          star (rPhase (e (swapBit0 hℓ hr (σ x))).2.1 (e (swapBit0 hℓ hr (σ x))).2.2 *
            rPhase (e (swapBit0 hℓ hr (σ x))).2.2 (e (swapBit0 hℓ hr (σ (x + 1)))).2.1) =
        rPhase (e (σ x)).2.2 (e (σ (x + 1))).2.1 *
          star (rPhase (e (swapBit0 hℓ hr (σ x))).2.2 (e (swapBit0 hℓ hr (σ (x + 1)))).2.1) := by
      have hsym : rPhase (e (swapBit0 hℓ hr (σ x))).2.1 (e (swapBit0 hℓ hr (σ x))).2.2 =
          rPhase (e (σ x)).2.1 (e (σ x)).2.2 := by
        dsimp only [e]; rw [swapBit0_eval]; split_ifs
        · exact hrp_symm _ _
        · rfl
      rw [hsym, star_mul']
      linear_combination (rPhase (e (σ x)).2.2 (e (σ (x + 1))).2.1 *
        star (rPhase (e (swapBit0 hℓ hr (σ x))).2.2 (e (swapBit0 hℓ hr (σ (x + 1)))).2.1)) *
        hrp_u (e (σ x)).2.1 (e (σ x)).2.2
    simp_rw [hLfac, hRfac, Finset.prod_mul_distrib]
    have htel : (∏ x : Fin N, star (phi (e (σ x)).2.1 (e (swapBit0 hℓ hr (σ x))).2.1)) *
        (∏ x : Fin N, phi (e (σ (x + 1))).2.1 (e (swapBit0 hℓ hr (σ (x + 1)))).2.1) = 1 := by
      rw [Fintype.prod_equiv (Equiv.addRight (1 : Fin N))
        (fun x ↦ phi (e (σ (x + 1))).2.1 (e (swapBit0 hℓ hr (σ (x + 1)))).2.1)
        (fun x ↦ phi (e (σ x)).2.1 (e (swapBit0 hℓ hr (σ x))).2.1) (fun _ ↦ rfl),
        ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun x _ ↦ hphi_u _ _
    rw [htel, mul_one]

/-- **Case II simultaneous sign flip preserves strict conjugation equivalence.** When `ℓ, r` are
even and `u, v` are in symplectic normal form, replacing `(u, v)` by
`(caseIISwapU hℓ hr * u, v * caseIISwapV hℓ hr)` stays in the same unrestricted strict conjugation
equivalence class. -/
theorem caseIISignFlip_strictlyEquivalent [Nonempty α] [NeZero ℓ] [NeZero r]
    (hℓ : Even ℓ) (hr : Even r) {D₁ D₂ : ℕ}
    {W₁ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₁)}
    {W₂ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₂)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (hcf₁ : MPTensor.IsMPUCanonicalForm W₁) (hcf₂ : MPTensor.IsMPUCanonicalForm W₂)
    (S₁ : TwoSiteStandardFormData W₁ u v)
    (S₂ : TwoSiteStandardFormData W₂ (caseIISwapU hℓ hr * u) (v * caseIISwapV hℓ hr))
    (hu_s : u.map (starRingEnd ℂ) = (Matrix.sourceSkewForm hℓ ⊗ₖ Matrix.sourceSkewForm hr) * u)
    (hv_s : v.map (starRingEnd ℂ) = v * (Matrix.sourceSkewForm hr ⊗ₖ Matrix.sourceSkewForm hℓ)) :
    StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → α)) W₁ W₂ (Equiv.refl _) := by
  let e : Fin ℓ × Fin r ≃ α × α := Fintype.equivOfCardEq <| by
    simpa [Fintype.card_prod, Fintype.card_fin] using S₁.left_mul_right
  have hpiStar (M : Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ) (hMr : M.map (starRingEnd ℂ) = M)
      (N : ℕ) : (Matrix.piKronecker fun _ : Fin N ↦ M).map (starRingEnd ℂ) =
        Matrix.piKronecker fun _ : Fin N ↦ M := by
    ext σ τ; simp only [Matrix.map_apply, Matrix.piKronecker_apply, map_prod]
    exact Finset.prod_congr rfl fun x _ ↦ congrFun (congrFun hMr _) _
  obtain ⟨uR, huRr, huR_eq, huRu⟩ := Matrix.exists_real_of_map_star_eq_sourceSkewForm_mul hℓ hr hu_s
  obtain ⟨vR, hvRr, hvR_eq, hvRu⟩ := Matrix.exists_real_of_map_star_eq_mul_sourceSkewForm hℓ hr hv_s
  let uT : Matrix (Fin ℓ × Fin r) (α × α) ℂ :=
    Matrix.reindex (Matrix.evenPairRegroupEquiv hℓ hr).symm (Equiv.refl _) uR
  let vT : Matrix (α × α) (Fin r × Fin ℓ) ℂ :=
    Matrix.reindex (Equiv.refl _) (Matrix.evenPairRegroupEquiv hr hℓ).symm vR
  have huTu : uT.IsUnitaryBetween := (huRu S₁.u_unitary).reindex _ _ _
  have hvTu : vT.IsUnitaryBetween := (hvRu S₁.v_unitary).reindex _ _ _
  have huTr : uT.map (starRingEnd ℂ) = uT := by ext i j; exact congrFun (congrFun huRr _) j
  have hvTr : vT.map (starRingEnd ℂ) = vT := by ext i j; exact congrFun (congrFun hvRr i) _
  have hu_fac : u = sympR hℓ hr * uT := by
    have h := congrArg (Matrix.reindex (Matrix.evenPairRegroupEquiv hℓ hr).symm (Equiv.refl _))
      huR_eq
    simpa [uT, sympR, regroupLift, Matrix.reindex_apply, Matrix.submatrix_mul_equiv] using h
  have hv_fac : v = vT * sympR hr hℓ := by
    have h := congrArg (Matrix.reindex (Equiv.refl _) (Matrix.evenPairRegroupEquiv hr hℓ).symm)
      hvR_eq
    simpa [vT, sympR, regroupLift, Matrix.reindex_apply, Matrix.submatrix_mul_equiv] using h
  have hW0_layer (N : ℕ) [NeZero N] (A : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
      (B : Matrix (Fin ℓ × Fin r) (α × α) ℂ) :
      twoSiteShiftedLayer (N := N) (A * sympR hr hℓ) *
        twoSiteUnshiftedLayer (N := N) (sympR hℓ hr * B) =
      twoSiteShiftedLayer (N := N) A * mpo (caseIIW0Tensor hℓ hr) N *
        twoSiteUnshiftedLayer (N := N) B := by
    rw [twoSiteShiftedLayer_mul_gen A _ (sympR hr hℓ) ?_,
      twoSiteUnshiftedLayer_mul_gen B _ (sympR hℓ hr) ?_]
    · rw [← (caseIIW0Tensor_props hℓ hr N).2.2]; simp only [Matrix.mul_assoc]
    · exact fun _ _ ↦ rfl
    · exact fun _ _ ↦ rfl
  obtain ⟨X, hXc, hXm, hX0, hX1⟩ := exists_caseISignFlipPath (ℓ := ℓ) (r := r) hr
  obtain ⟨C, hCc, hCm, hC0, hC1⟩ := exists_caseIICommutatorPath hℓ hr
  obtain ⟨hDU, hDUr, hDUd, hDV, hDVr, hDVd⟩ := caseISignFlipDiag_props (ℓ := ℓ) (r := r)
  obtain ⟨hSUu, hSUr, hSUd, hSUsq, -, hRU, -⟩ := caseIISwapU_props hℓ hr
  obtain ⟨hSVu, hSVr, hSVd, -, -, hRV, -⟩ := caseIISwapU_props hr hℓ
  -- Leg 1a: `W₁ ~ Ra` via Case I commutator path `X` on the left of `caseIIW0Tensor`.
  let L1a (t : unitInterval) := twoSiteSandwich e uT vT (mulTensor (X t) (caseIIW0Tensor hℓ hr))
  have hL1a_m (t : unitInterval) (N : ℕ) (hN : 0 < N) :
      mpo (mulTensor (X t) (caseIIW0Tensor hℓ hr)) N ∈ Matrix.unitaryGroup _ ℂ ∧
      (mpo (mulTensor (X t) (caseIIW0Tensor hℓ hr)) N).map (starRingEnd ℂ) =
        mpo (mulTensor (X t) (caseIIW0Tensor hℓ hr)) N := by
    have : NeZero N := ⟨hN.ne'⟩; rw [mpo_mulTensor]
    exact ⟨Submonoid.mul_mem _ (hXm t N hN).1 (caseIIW0Tensor_props hℓ hr N).1,
      by rw [Matrix.map_mul, (hXm t N hN).2, (caseIIW0Tensor_props hℓ hr N).2.1]⟩
  have hL1a_ok t := isMPU_and_isInv_twoSiteSandwich e huTu hvTu huTr hvTr (hL1a_m t)
  obtain ⟨Da, -, Ra, hRaCF, -, hRa_mpo⟩ := (hL1a_ok 1).1.exists_reduced_cfii_representative
  have hLeg1a : StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → α))
      W₁ Ra (Equiv.refl _) :=
    strictlyEquivalentUnderSymmetry_of_mpo_path (fun _ hN ↦ hN) hcf₁ hRaCF.isMPUCanonicalForm L1a
      (continuous_twoSiteSandwich e uT continuous_const (continuous_mulTensor hXc continuous_const))
      (fun t ↦ (hL1a_ok t).1) (fun t ↦ (hL1a_ok t).2)
      (fun N hN ↦ by
        have : NeZero N := ⟨hN.ne'⟩
        apply (Matrix.reindex (twoSitePairConfigEquiv α N).symm
          (twoSitePairConfigEquiv α N).symm).injective
        rw [mpo_twoSiteSandwich e uT vT hvTu, mpo_mulTensor, hX0 N hN, Matrix.one_mul,
          S₁.mpo_eq_shifted_mul_unshifted, hu_fac, hv_fac, hW0_layer])
      (fun N hN ↦ (hRa_mpo N hN).symm)
  -- Leg 1b: `Ra ~ Rb` by deforming `(caseISignFlipDiagU, caseISignFlipDiagV)` to
  -- `(caseIISwapU, caseIISwapV)` in `O⁻`.
  obtain ⟨γU, hγU⟩ := Matrix.IsUnitaryBetween.joinedIn_real_of_det_eq (Equiv.refl _)
    ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr hDU) hSUu hDUr hSUr
    (by simp [hDUd, hSUd])
  obtain ⟨γV, hγV⟩ := Matrix.IsUnitaryBetween.joinedIn_real_of_det_eq (Equiv.refl _)
    ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr hDV) hSVu hDVr hSVr
    (by simp [hDVd, hSVd])
  let L1b (t : unitInterval) :=
    twoSiteSandwich e uT (vT * γV t) (ketLeftMul (caseIIW0Tensor hℓ hr) (γU t))
  have hL1b_m (t : unitInterval) (N : ℕ) (hN : 0 < N) :
      mpo (ketLeftMul (caseIIW0Tensor hℓ hr) (γU t)) N ∈ Matrix.unitaryGroup _ ℂ ∧
      (mpo (ketLeftMul (caseIIW0Tensor hℓ hr) (γU t)) N).map (starRingEnd ℂ) =
        mpo (ketLeftMul (caseIIW0Tensor hℓ hr) (γU t)) N := by
    have : NeZero N := ⟨hN.ne'⟩; rw [mpo_ketLeftMul]
    exact ⟨Submonoid.mul_mem _ ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mp
        (Matrix.IsUnitaryBetween.piKronecker fun _ : Fin N ↦ (hγU t).1))
        (caseIIW0Tensor_props hℓ hr N).1,
      by rw [Matrix.map_mul, hpiStar _ (hγU t).2 N, (caseIIW0Tensor_props hℓ hr N).2.1]⟩
  have hL1b_ok (t : unitInterval) := isMPU_and_isInv_twoSiteSandwich e huTu
    (hvTu.mul _ _ (hγV t).1) huTr (by rw [Matrix.map_mul, hvTr, (hγV t).2]) (hL1b_m t)
  obtain ⟨Db, -, Rb, hRbCF, -, hRb_mpo⟩ := (hL1b_ok 1).1.exists_reduced_cfii_representative
  have hLeg1b : StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → α))
      Ra Rb (Equiv.refl _) :=
    strictlyEquivalentUnderSymmetry_of_mpo_path (fun _ hN ↦ hN) hRaCF.isMPUCanonicalForm
      hRbCF.isMPUCanonicalForm L1b
      (continuous_twoSiteSandwich e uT (continuous_const.matrix_mul γV.continuous)
        (continuous_ketLeftMul_matrix _ γU.continuous))
      (fun t ↦ (hL1b_ok t).1) (fun t ↦ (hL1b_ok t).2)
      (fun N hN ↦ by
        have : NeZero N := ⟨hN.ne'⟩; rw [hRa_mpo N hN]
        apply (Matrix.reindex (twoSitePairConfigEquiv α N).symm
          (twoSitePairConfigEquiv α N).symm).injective
        rw [mpo_twoSiteSandwich e uT _ (hvTu.mul _ _ (hγV 0).1), mpo_twoSiteSandwich e uT vT hvTu,
          mpo_ketLeftMul, mpo_mulTensor, hX1 N, γU.source, γV.source]
        rw [twoSiteShiftedLayer_mul_gen vT _ caseISignFlipDiagV ?_]
        · simp only [Matrix.mul_assoc]
        · exact fun _ _ ↦ rfl)
      (fun N hN ↦ (hRb_mpo N hN).symm)
  -- Leg 2: `Rb ~ W₂` via Case II commutator path `C`.
  let L2 (t : unitInterval) := twoSiteSandwich e uT (vT * caseIISwapV hℓ hr)
    (mulTensor (C t) (ketLeftMul (caseIIW0Tensor hℓ hr) (caseIISwapU hℓ hr)))
  have hL2_m (t : unitInterval) (N : ℕ) (hN : 0 < N) :
      mpo (mulTensor (C t) (ketLeftMul (caseIIW0Tensor hℓ hr) (caseIISwapU hℓ hr))) N ∈
        Matrix.unitaryGroup _ ℂ ∧
      (mpo (mulTensor (C t) (ketLeftMul (caseIIW0Tensor hℓ hr) (caseIISwapU hℓ hr))) N).map
        (starRingEnd ℂ) =
      mpo (mulTensor (C t) (ketLeftMul (caseIIW0Tensor hℓ hr) (caseIISwapU hℓ hr))) N := by
    have : NeZero N := ⟨hN.ne'⟩; rw [mpo_mulTensor, mpo_ketLeftMul]
    exact ⟨Submonoid.mul_mem _ (hCm t N hN).1 (Submonoid.mul_mem _
        ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mp
          (Matrix.IsUnitaryBetween.piKronecker fun _ : Fin N ↦ hSUu))
        (caseIIW0Tensor_props hℓ hr N).1),
      by rw [Matrix.map_mul, Matrix.map_mul, (hCm t N hN).2, hpiStar _ hSUr N,
          (caseIIW0Tensor_props hℓ hr N).2.1]⟩
  have hL2_ok (t : unitInterval) := isMPU_and_isInv_twoSiteSandwich e huTu (hvTu.mul _ _ hSVu)
    huTr (by rw [Matrix.map_mul, hvTr, hSVr]) (hL2_m t)
  have hLeg2 : StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → α))
      Rb W₂ (Equiv.refl _) :=
    strictlyEquivalentUnderSymmetry_of_mpo_path (fun _ hN ↦ hN) hRbCF.isMPUCanonicalForm hcf₂ L2
      (continuous_twoSiteSandwich e uT continuous_const (continuous_mulTensor hCc continuous_const))
      (fun t ↦ (hL2_ok t).1) (fun t ↦ (hL2_ok t).2)
      (fun N hN ↦ by
        have : NeZero N := ⟨hN.ne'⟩; rw [hRb_mpo N hN]
        apply (Matrix.reindex (twoSitePairConfigEquiv α N).symm
          (twoSitePairConfigEquiv α N).symm).injective
        dsimp only [L2, caseIISwapV]
        rw [mpo_twoSiteSandwich e uT _ (hvTu.mul _ _ hSVu),
          mpo_twoSiteSandwich e uT _ (hvTu.mul _ _ (hγV 1).1), mpo_mulTensor, hC0 N hN,
          Matrix.one_mul, γU.target, γV.target])
      (fun N hN ↦ by
        have : NeZero N := ⟨hN.ne'⟩
        apply (Matrix.reindex (twoSitePairConfigEquiv α N).symm
          (twoSitePairConfigEquiv α N).symm).injective
        dsimp only [L2, caseIISwapV]
        rw [mpo_twoSiteSandwich e uT _ (hvTu.mul _ _ hSVu), mpo_mulTensor, mpo_ketLeftMul, hC1 N,
          S₂.mpo_eq_shifted_mul_unshifted, hu_fac, hv_fac]
        let PW := mpo (caseIIW0Tensor hℓ hr) N
        let PD := Matrix.piKronecker fun _ : Fin N ↦ caseIISwapU hℓ hr
        have hP2 : PD * PD = 1 := by
          simp only [PD, Matrix.piKronecker_mul, hSUsq, Matrix.piKronecker_one]
        have hW0H : PWᴴ * PW = 1 := Matrix.mem_unitaryGroup_iff'.mp (caseIIW0Tensor_props hℓ hr N).1
        have hcancel : PW * PD * PWᴴ * PD * (PD * PW) = PW * PD := by
          calc _ = PW * PD * PWᴴ * (PD * PD) * PW := by simp only [Matrix.mul_assoc]
            _ = PW * PD * (PWᴴ * PW) := by rw [hP2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by rw [hW0H, Matrix.mul_one]
        rw [show mpo (caseIIW0Tensor hℓ hr) N *
              (Matrix.piKronecker fun _ : Fin N ↦ caseIISwapU hℓ hr) *
              (mpo (caseIIW0Tensor hℓ hr) N)ᴴ *
              (Matrix.piKronecker fun _ : Fin N ↦ caseIISwapU hℓ hr) *
              ((Matrix.piKronecker fun _ : Fin N ↦ caseIISwapU hℓ hr) *
                mpo (caseIIW0Tensor hℓ hr) N) = PW * PD from hcancel,
          show vT * sympR hr hℓ * caseIISwapV hℓ hr = (vT * caseIISwapU hr hℓ) * sympR hr hℓ by
            rw [caseIISwapV, Matrix.mul_assoc, ← hRV, Matrix.mul_assoc],
          show caseIISwapU hℓ hr * (sympR hℓ hr * uT) = sympR hℓ hr * (caseIISwapU hℓ hr * uT) by
            rw [← Matrix.mul_assoc, hRU, Matrix.mul_assoc],
          hW0_layer]
        symm; rw [twoSiteUnshiftedLayer_mul_gen uT _ (caseIISwapU hℓ hr) ?_]
        · simp only [PW, PD, Matrix.mul_assoc]
        · exact fun _ _ ↦ rfl)
  exact (hLeg1a.trans_refl (fun _ hN ↦ hN) hLeg1b).trans_refl (fun _ hN ↦ hN) hLeg2

end CaseIISignFlip

end MPOTensor
