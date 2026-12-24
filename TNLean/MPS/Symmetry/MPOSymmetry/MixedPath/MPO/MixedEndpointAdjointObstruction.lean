/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.ArbitraryPhysicalMixedMPO
public import TNLean.MPS.Operator.Product.PhysicalAdjoint
import TNLean.MPS.Operator.Boundary.NormalAdjointBoundary
import QICLean.Algebra.Matrix.MatrixSingleSpan
import TNLean.MPS.CanonicalForm.SimpleMPO.PhysicalBasisAction
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.ArbitraryPhysicalMixedHermitianGauge
import QICLean.Analysis.FunctionalCalculus.MatrixPolarUniqueness

/-!
# Unitary endpoints need not give an adjoint-closed mixed boundary range

The endpoint involution is diagonal and unitary. Its virtual implementation
is a non-Hermitian involution. The two-site mixed boundary range remembers
that virtual implementation through the cross sectors.

This refutes inheritance from endpoint adjoint closure for both the
square-alphabet mixed construction (`mixedMPO`) and the arbitrary-alphabet
common operator (`arbitraryPhysicalMixedMPO`), because the endpoint coefficient
matrix is positive definite (Gram factor `R` with `det R = 1`), so the polar
isometry is the identity and the enlarged operator restricts on the
nine-dimensional active physical subspace to `mixedMPO`; see
`docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex`.

Source context: arXiv:2203.12563v3, Section 5, lines 1600–1631. This example
concerns the proposed adjoint-closure implication, not the existence of a
symmetric path after a different choice of virtual coordinates.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor.MPOSymmetry.MixedEndpointAdjointObstruction

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

/-- A non-Hermitian virtual involution, similar to `diag(1,-1)`. -/
def virtualInvolution : Matrix (Fin 2) (Fin 2) ℂ := !![3, -4; 2, -3]

/-- The unitary physical involution on the four endpoint letters. -/
def physicalInvolution : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![1, -1, -1, 1]

/-- The positive coefficient matrix of the first endpoint tensor. -/
def endpointCoefficients : Matrix (Fin 4) (Fin 4) ℂ :=
  !![2, -2, 1, -1; -2, 4, -1, 2; 1, -1, 1, -1; -1, 2, -1, 2]

/-- The injective endpoint with a nonunitary virtual implementation. -/
def endpoint : MPSTensor 4 2 :=
  fun i j k => endpointCoefficients i (finProdFinEquiv (j, k))

/-- The one-dimensional second endpoint tensor. -/
def scalarEndpoint : MPSTensor 1 1 := fun _ => 1

/-- The bond-one MPO for the physical endpoint involution. -/
def endpointMPO : MPOTensor 4 1 := fun (i, j) _ _ => physicalInvolution i j

/-- The scalar second endpoint MPO. -/
def scalarMPO : MPOTensor 1 1 := fun (_, _) _ _ => 1

/-- The mixed MPO with one-dimensional action multiplicity and the virtual
involution used as both analysis and synthesis at the first endpoint. -/
noncomputable def mixedMPO : MPOTensor 9 2 :=
  mixedEndpointMPO (D₀ := 2) (D₁ := 1) endpointMPO scalarMPO
    (fun _ : Fin 1 => virtualInvolution) (fun _ => 1)
    (fun _ => virtualInvolution) (fun _ => 1)

/-- Both applications of the virtual involution cancel exactly. -/
theorem virtualInvolution_mul_self : virtualInvolution * virtualInvolution = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [virtualInvolution, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The four endpoint letters as explicit matrices. -/
private theorem endpoint_eq (i : Fin 4) :
    endpoint i = ![!![2, -2; 1, -1], !![-2, 4; -1, 2], !![1, -1; 1, -1], !![-1, 2; -1, 2]] i := by
  fin_cases i <;> (ext j k; fin_cases j <;> fin_cases k <;> rfl)

/-- Conjugation by the virtual involution multiplies each endpoint letter by its physical sign. -/
private theorem virtualInvolution_mul_endpoint_mul (i : Fin 4) :
    virtualInvolution * endpoint i * virtualInvolution =
      (![1, -1, -1, 1] : Fin 4 → ℂ) i • endpoint i := by
  rw [endpoint_eq, virtualInvolution]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.mul_fin_two,
      Matrix.smul_of, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty] <;>
    norm_num

/-- The endpoint coefficients as an integer matrix. -/
private def intCoefficients : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -2, 1, -1; -2, 4, -1, 2; 1, -1, 1, -1; -1, 2, -1, 2]

private theorem intCoefficients_map :
    intCoefficients.map (Int.castRingHom ℂ) = endpointCoefficients := by
  simp [← Matrix.ext_iff, Fin.forall_fin_succ, intCoefficients, endpointCoefficients]

/-- The displayed endpoint letters span the full two-by-two matrix algebra. -/
theorem endpoint_isInjective : Kraus.IsInjective endpoint := by
  let R : Matrix (Fin 4) (Fin 4) ℤ :=
    !![2, 1, -2, -1; 1, 1, -1, -1; -2, -1, 4, 2; -1, -1, 2, 2]
  have hR : R.map (Int.castRingHom ℂ) * endpointCoefficients = 1 := by
    rw [← intCoefficients_map, ← Matrix.map_mul, show R * intCoefficients = 1 by decide,
      Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨e, he⟩ : ∃ e : Fin 2 × Fin 2 ≃ Fin 4,
      physicalMatrix endpoint = endpointCoefficients.submatrix id e := ⟨finProdFinEquiv, rfl⟩
  apply isInjective_of_leftInverse_physicalMatrix endpoint
    ((R.map (Int.castRingHom ℂ)).submatrix e id)
  rw [he, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hR, Matrix.submatrix_one_equiv]

/-- The unitary physical endpoint symmetry has an exact action decomposition
with the non-Hermitian virtual involution. -/
theorem endpoint_action :
    IsBiorthogonalDecomposition (MPOTensor.actTensor endpointMPO endpoint)
      (fun _ : Fin 1 => endpoint) (fun _ => virtualInvolution)
      (fun _ => virtualInvolution) where
  retract := fun _ => virtualInvolution_mul_self
  orthogonal := fun a b h => (h (Subsingleton.elim a b)).elim
  letter := by
    intro i
    ext j k
    obtain ⟨⟨α, a⟩, rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨⟨β, b⟩, rfl⟩ := finProdFinEquiv.surjective k
    obtain rfl := Fin.eq_zero α
    obtain rfl := Fin.eq_zero β
    rw [MPOTensor.actTensor_apply_finProdFinEquiv, Fin.sum_univ_one]
    have hidx (c : Fin 2) : finProdFinEquiv ((0 : Fin 1), c) = c := by
      fin_cases c <;> rfl
    simp only [endpointMPO, physicalInvolution, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Eq.trans ?_ (congrFun (congrFun (virtualInvolution_mul_endpoint_mul i).symm
      (finProdFinEquiv ((0 : Fin 1), a))) (finProdFinEquiv ((0 : Fin 1), b)))
    rw [hidx, hidx]
    rfl

/-- The scalar endpoint is injective. -/
theorem scalarEndpoint_isInjective : Kraus.IsInjective scalarEndpoint := by
  apply Submodule.eq_top_of_forall_single_mem
  intro i j
  have h : Matrix.single i j (1 : ℂ) = scalarEndpoint 0 := by
    ext a b
    fin_cases i; fin_cases j; fin_cases a; fin_cases b
    norm_num [scalarEndpoint, Matrix.single_apply]
  rw [h]
  exact Submodule.subset_span ⟨0, rfl⟩

/-- The scalar endpoint has the identity action decomposition. -/
theorem scalarEndpoint_action :
    IsBiorthogonalDecomposition (MPOTensor.actTensor scalarMPO scalarEndpoint)
      (fun _ : Fin 1 => scalarEndpoint) (fun _ => 1) (fun _ => 1) where
  retract := fun _ => Matrix.one_mul _
  orthogonal := fun a b h => (h (Subsingleton.elim a b)).elim
  letter := by
    intro i
    ext j k
    fin_cases i; fin_cases j; fin_cases k
    norm_num [MPOTensor.actTensor, scalarMPO, scalarEndpoint, Matrix.mul_apply,
        Fin.sum_univ_succ, finProdFinEquiv]

/-- Explicit integer Gram factor `R = [[1, 0], [1, 1]] ⊗ [[1, -1], [0, 1]]` with
`Rᴴ R = endpointCoefficients` and `det R = 1`. Source:
`docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex`, eq. `eq:mea_polar`. -/
def endpointGramFactor : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, -1, 0, 0; 0, 1, 0, 0; 1, -1, 1, -1; 0, 1, 0, 1]

/-- The Gram identity `Rᴴ R = endpointCoefficients`. -/
theorem endpointGramFactor_conjTranspose_mul_self :
    endpointGramFactorᴴ * endpointGramFactor = endpointCoefficients := by
  let R : Matrix (Fin 4) (Fin 4) ℤ := !![1, -1, 0, 0; 0, 1, 0, 0; 1, -1, 1, -1; 0, 1, 0, 1]
  have hR : R.map (Int.castRingHom ℂ) = endpointGramFactor := by
    simp [← Matrix.ext_iff, Fin.forall_fin_succ, R, endpointGramFactor]
  have hT : endpointGramFactorᴴ = Rᵀ.map (Int.castRingHom ℂ) := by
    rw [← hR]
    ext i j
    exact map_intCast (starRingEnd ℂ) (R j i)
  rw [hT, ← hR, ← Matrix.map_mul, ← intCoefficients_map, show Rᵀ * R = intCoefficients by decide]

/-- The Gram factor `R` is unimodular: `det R = 1`. -/
theorem det_endpointGramFactor : endpointGramFactor.det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [endpointGramFactor, Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]

/-- The endpoint coefficient matrix is positive semidefinite, with an explicit
integer Gram factor. Its invertibility is witnessed in `endpoint_isInjective`. -/
theorem endpointCoefficients_posSemidef : endpointCoefficients.PosSemidef := by
  rw [← endpointGramFactor_conjTranspose_mul_self]
  exact Matrix.posSemidef_conjTranspose_mul_self endpointGramFactor

/-- The first endpoint physical operator is unitary. -/
theorem physicalInvolution_unitary : physicalInvolutionᴴ * physicalInvolution = 1 := by
  rw [physicalInvolution, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1; ext i
  fin_cases i <;> simp

/-- The first endpoint tensor is fixed by the physical adjoint. -/
theorem physicalAdjointTensor_endpointMPO :
    MPOTensor.physicalAdjointTensor endpointMPO = endpointMPO := by
  ext ⟨i, j⟩ α β
  fin_cases i <;> fin_cases j <;>
    norm_num [MPOTensor.physicalAdjointTensor, endpointMPO, physicalInvolution,
      Matrix.diagonal_apply]

/-- The scalar endpoint tensor is fixed by the physical adjoint. -/
theorem physicalAdjointTensor_scalarMPO :
    MPOTensor.physicalAdjointTensor scalarMPO = scalarMPO := by
  ext ⟨i, j⟩ α β
  simp [MPOTensor.physicalAdjointTensor, scalarMPO]

/-- The first endpoint has an adjoint-closed boundary range at every length. -/
theorem endpoint_adjoint_closed (X : Matrix (Fin 1) (Fin 1) ℂ) (N : ℕ) :
    ∃ Y, (MPOTensor.mpoWithBoundary endpointMPO X N)ᴴ =
      MPOTensor.mpoWithBoundary endpointMPO Y N := by
  refine ⟨X.map (starRingEnd ℂ), ?_⟩
  rw [MPOTensor.conjTranspose_mpoWithBoundary, physicalAdjointTensor_endpointMPO]

/-- The second endpoint has an adjoint-closed boundary range at every length. -/
theorem scalar_adjoint_closed (X : Matrix (Fin 1) (Fin 1) ℂ) (N : ℕ) :
    ∃ Y, (MPOTensor.mpoWithBoundary scalarMPO X N)ᴴ =
      MPOTensor.mpoWithBoundary scalarMPO Y N := by
  refine ⟨X.map (starRingEnd ℂ), ?_⟩
  rw [MPOTensor.conjTranspose_mpoWithBoundary, physicalAdjointTensor_scalarMPO]

/-- The letters of the mixed MPO used below. -/
theorem mixedMPO_letters :
    mixedMPO (0, 0) = Matrix.single 0 0 1 ∧ mixedMPO (2, 2) = Matrix.single 0 1 3 ∧
    mixedMPO (2, 5) = Matrix.single 0 1 2 ∧ mixedMPO (5, 2) = Matrix.single 0 1 (-4) ∧
    mixedMPO (6, 6) = Matrix.single 1 0 3 ∧ mixedMPO (8, 8) = Matrix.single 1 1 1 := by
  have hl (x : ℂ) : ∑ _μ : Fin 1, x * 1 = x := (Fin.sum_univ_one _).trans (mul_one x)
  have hr (x : ℂ) : ∑ _μ : Fin 1, 1 * x = x := (Fin.sum_univ_one _).trans (one_mul x)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    try first
      | exact (rfl : (0 : ℂ) = 0)
      | exact (rfl : (1 : ℂ) = 1)
  exacts [hl 3, hl 2, hl (-4), hr 3]

/-- The mixed MPO itself is one-site injective as a tensor on the pair alphabet; failure of
adjoint closure is not caused by redundant MPO bonds. -/
theorem mixedMPO_isInjective : Kraus.IsInjective mixedMPO := by
  apply Submodule.eq_top_of_forall_single_mem
  intro i j
  let r : Fin 9 := if i = 0 then (if j = 0 then 0 else 2)
    else (if j = 0 then 6 else 8)
  let c : ℂ := if i = j then 1 else 1 / 3
  have h : Matrix.single i j (1 : ℂ) =
      c • mixedMPO (r, r) := by
    obtain ⟨h0, h2, _, _, h6, h8⟩ := mixedMPO_letters
    fin_cases i <;> fin_cases j <;>
      simp [r, c, h0, h2, h6, h8, Matrix.smul_single]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(r, r), rfl⟩)

private theorem mixed_boundary_entries (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    MPOTensor.mpoWithBoundary mixedMPO Y 2 ![0, 2] ![0, 2] = 3 * Y 1 0 ∧
    MPOTensor.mpoWithBoundary mixedMPO Y 2 ![0, 2] ![0, 5] = 2 * Y 1 0 ∧
    MPOTensor.mpoWithBoundary mixedMPO Y 2 ![0, 5] ![0, 2] = -4 * Y 1 0 := by
  obtain ⟨h0, h2, h25, h52, _, _⟩ := mixedMPO_letters
  have h (a b c e : Fin 9) : MPOTensor.mpoWithBoundary mixedMPO Y 2 ![a, b] ![c, e] =
      (Y * (mixedMPO (a, c) * mixedMPO (b, e))).trace := by
    simp [MPOTensor.mpoWithBoundary, List.ofFn_succ, MPOTensor.evalWord]
  simp [h, h0, h2, h25, h52, Matrix.trace_mul_single, mul_comm]

/-- Despite adjoint-closed, unitary endpoint symmetries, the mixed two-site
boundary range is not adjoint-closed. Its corner entries force incompatible
values for the same coefficient of any proposed adjoint boundary. -/
theorem not_mixed_adjoint_closed :
    ¬ (∀ X : Matrix (Fin 2) (Fin 2) ℂ, ∃ Y,
      (MPOTensor.mpoWithBoundary mixedMPO X 2)ᴴ =
        MPOTensor.mpoWithBoundary mixedMPO Y 2) := by
  intro h
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
  obtain ⟨Y, hY⟩ := h X
  have hd := congrArg (fun M => M ![0, 2] ![0, 2]) hY
  have ho := congrArg (fun M => M ![0, 2] ![0, 5]) hY
  simp only [Matrix.conjTranspose_apply, (mixed_boundary_entries X).1,
    (mixed_boundary_entries Y).1] at hd
  simp only [Matrix.conjTranspose_apply, (mixed_boundary_entries X).2.2,
    (mixed_boundary_entries Y).2.1] at ho
  norm_num [X] at hd ho
  have hd' := congrArg Complex.re hd
  have ho' := congrArg Complex.re ho
  simp at hd' ho'
  linarith

/-! ### Transport to the arbitrary-alphabet common operator -/

/-- The polar isometry of a square-physical injective tensor whose reindexed coefficient
matrix is positive semidefinite is the identity matrix. -/
private theorem polarIsoMatrix_eq_one_of_posSemidef {D : ℕ}
    {A : MPSTensor (D * D) D} (hA : Kraus.IsInjective A)
    (hpos : ((physicalMatrix A).submatrix id (virtualPairEquiv D)).PosSemidef) :
    polarIsoMatrix A = 1 := by
  let W : Matrix (Fin (D * D)) (Fin D × Fin D) ℂ :=
    (1 : Matrix (Fin (D * D)) (Fin (D * D)) ℂ).submatrix id finProdFinEquiv
  let Q : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
    (physicalMatrix A).submatrix finProdFinEquiv id
  have hM : physicalMatrix A = W * Q := by
    ext i p
    obtain ⟨q, rfl⟩ := finProdFinEquiv.surjective i
    simp [W, Q, Matrix.mul_apply, Matrix.one_apply]
  have hQ : Q.PosSemidef := by
    convert hpos.submatrix finProdFinEquiv using 1
    ext p q
    simp [Q, virtualPairEquiv]
  have hW : Wᴴ * W = 1 := by
    ext p q
    simp [W, Matrix.mul_apply, Matrix.one_apply]
  have hQinj : Function.Injective Q.mulVec := by
    intro x y hxy
    apply injective_physicalMatrix_mulVec_of_isInjective hA
    rw [hM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
  have hran : LinearMap.range (1 : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ).mulVecLin =
      LinearMap.range Q.mulVecLin := by
    have hsurj : Function.Surjective Q.mulVecLin :=
      LinearMap.injective_iff_surjective.mp hQinj
    rw [LinearMap.range_eq_top.mpr hsurj, LinearMap.range_eq_top.mpr]
    intro v
    exact ⟨v, by simp⟩
  have hIso : Matrix.polarIso (physicalMatrix A) = W :=
    Matrix.polarIso_eq_of_eq_mul hM hQ hW Matrix.isHermitian_one (Matrix.one_mul 1) hran
  rw [polarIsoMatrix, hIso]
  ext i j
  obtain ⟨q, rfl⟩ := finProdFinEquiv.surjective j
  simp [W, virtualPairEquiv, Matrix.one_apply]

/-- Because `endpointCoefficients` is positive definite, the polar isometry of `endpoint`
is the identity matrix.

Source: `docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex`, section "Polar compression does
not remove this example". -/
theorem polarIsoMatrix_endpoint : polarIsoMatrix endpoint = 1 := by
  refine polarIsoMatrix_eq_one_of_posSemidef endpoint_isInjective ?_
  convert endpointCoefficients_posSemidef using 1
  ext i j
  simp [physicalMatrix, endpoint, virtualPairEquiv]

/-- The polar isometry of the one-dimensional `scalarEndpoint` is the identity matrix. -/
theorem polarIsoMatrix_scalarEndpoint : polarIsoMatrix scalarEndpoint = 1 := by
  refine polarIsoMatrix_eq_one_of_posSemidef scalarEndpoint_isInjective ?_
  convert (Matrix.PosSemidef.one : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef) using 1
  ext i j
  fin_cases i; fin_cases j
  have h0 : (finProdFinEquiv.symm (0 : Fin (1 * 1))).1 =
      (finProdFinEquiv.symm (0 : Fin (1 * 1))).2 := Subsingleton.elim _ _
  simp [physicalMatrix, scalarEndpoint, virtualPairEquiv, Matrix.one_apply, h0]

/-- Polar support compression leaves `endpointMPO` unchanged. -/
theorem polarSupportMPO_endpoint :
    polarSupportMPO endpoint endpointMPO = endpointMPO := by
  rw [polarSupportMPO, polarIsoMatrix_endpoint, Matrix.conjTranspose_one]
  ext ⟨i, j⟩ α β
  rw [MPOTensor.PhysicalSectorFactorization.changePhysicalBasis_apply_eq_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    Matrix.one_apply]
  simp

/-- Polar support compression leaves `scalarMPO` unchanged. -/
theorem polarSupportMPO_scalarEndpoint :
    polarSupportMPO scalarEndpoint scalarMPO = scalarMPO := by
  rw [polarSupportMPO, polarIsoMatrix_scalarEndpoint, Matrix.conjTranspose_one]
  ext ⟨i, j⟩ α β
  rw [MPOTensor.PhysicalSectorFactorization.changePhysicalBasis_apply_eq_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    Matrix.one_apply]
  fin_cases i; fin_cases j
  simp

/-- The arbitrary-alphabet common MPO built from the obstruction endpoint data. -/
noncomputable def arbitraryMixedMPO : MPOTensor ((((2 + 1) * (2 + 1)) + 4) + 1) (1 + 1) :=
  arbitraryPhysicalMixedMPO endpoint scalarEndpoint endpointMPO scalarMPO
    (fun _ : Fin 1 => virtualInvolution) (fun _ => 1)
    (fun _ => virtualInvolution) (fun _ => 1)

/-- The arbitrary-alphabet common MPO for the obstruction data is exactly `mixedMPO`
included isometrically into the fourteen-dimensional common physical space.

Source: `docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex`, section "Polar compression does
not remove this example". -/
theorem arbitraryMixedMPO_eq_changePhysicalBasis :
    arbitraryMixedMPO =
      MPOTensor.PhysicalSectorFactorization.changePhysicalBasis
        (commonFixedPointInclusion 9 4 1) mixedMPO := by
  rw [arbitraryMixedMPO, arbitraryPhysicalMixedMPO, polarSupportMPO_endpoint,
    polarSupportMPO_scalarEndpoint]
  rfl

/-- Inclusion of the nine-dimensional active physical space into the fourteen-dimensional
common physical space of `arbitraryMixedMPO`. -/
def activePhysicalIncl (i : Fin 9) : Fin ((((2 + 1) * (2 + 1)) + 4) + 1) :=
  Fin.castAdd 1 (Fin.castAdd 4 i)

private theorem commonFixedPointInclusion_activePhysicalIncl (i j : Fin 9) :
    commonFixedPointInclusion 9 4 1 (activePhysicalIncl i) j = if i = j then 1 else 0 := by
  simp only [commonFixedPointInclusion, physicalSumInclusion, activePhysicalIncl,
    Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_eq_single (Fin.castAdd 4 i)]
  · rw [finSumFinEquiv_symm_apply_castAdd (m := 9 + 4) (n := 1),
      finSumFinEquiv_symm_apply_castAdd (m := 9) (n := 4)]
    simp [Matrix.one_apply]
  · intro k _ hk
    rw [finSumFinEquiv_symm_apply_castAdd (m := 9 + 4) (n := 1)]
    simp [Ne.symm hk]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- On the nine-dimensional active physical subspace, `arbitraryMixedMPO` reproduces
`mixedMPO` letter by letter. -/
theorem arbitraryMixedMPO_apply_activePhysicalIncl (i j : Fin 9) :
    arbitraryMixedMPO (activePhysicalIncl i, activePhysicalIncl j) = mixedMPO (i, j) := by
  rw [arbitraryMixedMPO_eq_changePhysicalBasis]
  ext α β
  rw [MPOTensor.PhysicalSectorFactorization.changePhysicalBasis_apply_eq_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    commonFixedPointInclusion_activePhysicalIncl]
  simp

/-- Compressing the arbitrary-alphabet boundary operator back to the nine-dimensional active
physical subspace recovers `mpoWithBoundary mixedMPO` at every length `N`. -/
theorem mpoWithBoundary_arbitraryMixedMPO_activePhysicalIncl
    (Y : Matrix (Fin 2) (Fin 2) ℂ) (N : ℕ) (σ τ : Fin N → Fin 9) :
    MPOTensor.mpoWithBoundary arbitraryMixedMPO Y N
        (fun k => activePhysicalIncl (σ k)) (fun k => activePhysicalIncl (τ k)) =
      MPOTensor.mpoWithBoundary mixedMPO Y N σ τ := by
  simp only [MPOTensor.mpoWithBoundary, MPOTensor.evalWord_ofFn,
    arbitraryMixedMPO_apply_activePhysicalIncl]

/-- **Polar compression does not remove the mixed adjoint obstruction.** For the unitary,
adjoint-closed endpoint symmetries of this module, the two-site boundary range of the
arbitrary-alphabet common operator `arbitraryPhysicalMixedMPO` is not adjoint-closed.

Source: `docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex`, section "Polar compression does
not remove this example". -/
theorem not_arbitraryMixedMPO_adjoint_closed :
    ¬ (∀ X : Matrix (Fin 2) (Fin 2) ℂ, ∃ Y,
      (MPOTensor.mpoWithBoundary arbitraryMixedMPO X 2)ᴴ =
        MPOTensor.mpoWithBoundary arbitraryMixedMPO Y 2) := by
  intro h
  apply not_mixed_adjoint_closed
  intro X
  obtain ⟨Y, hY⟩ := h X
  refine ⟨Y, ?_⟩
  ext σ τ
  have hval := congrArg (fun M => M (fun k => activePhysicalIncl (σ k))
    (fun k => activePhysicalIncl (τ k))) hY
  simpa only [Matrix.conjTranspose_apply,
    mpoWithBoundary_arbitraryMixedMPO_activePhysicalIncl] using hval

end MPSTensor.MPOSymmetry.MixedEndpointAdjointObstruction
