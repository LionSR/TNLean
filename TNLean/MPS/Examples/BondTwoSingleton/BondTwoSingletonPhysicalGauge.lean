/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.BondTwoSingleton.BondTwoSingletonBaseModel
import TNLean.MPS.CanonicalForm.SimpleMPO.InvariantProjection

/-!
# Physical similarities of the bond-two singleton base model

This module applies an invertible physical similarity to the explicit positive
MPO in `BondTwoSingletonBaseModel`.  Positivity of the resulting one- and
two-site operators forces the similarity's Gram matrix to be a positive scalar
multiple of the identity.  The concrete nonunitary gauge from
`BondTwoSingletonGramBoundary` therefore does not preserve the MPDO property.

The calculation is motivated by arXiv:1606.00608, Appendix C.4, lines
2048--2057, together with the metric argument of Proposition 4.13, lines
1898--1921.  It is a model-specific necessary-condition calculation, not a
theorem stated in the source.
-/

open scoped BigOperators ComplexOrder Matrix Kronecker

noncomputable section

open MPOTensor

namespace MPOTensor.BondTwoSingletonBaseModel

open BondTwoSingletonGramBoundary

/-- The base MPO after ket-left multiplication by `X` and bra-right
multiplication by `X⁻¹`.

This is the physical-similarity deformation used in the model-specific
calculation motivated by arXiv:1606.00608, Appendix C.4, lines 2048--2057. -/
def gaugeDeformedBaseMPO (X : GL I ℂ) : MPOTensor 2 4 :=
  braRightMul (ketLeftMul baseMPO (X : Matrix I I ℂ))
    ((X⁻¹ : GL I ℂ) : Matrix I I ℂ)

/-- The vertical tensor of the physically deformed MPO is the corresponding
letterwise similarity of the retained singleton tensor.

This is the explicit model attachment needed for the calculation motivated by
arXiv:1606.00608, Appendix C.4, lines 2048--2057; it is not a source theorem. -/
theorem verticalTensor_gaugeDeformedBaseMPO (X : GL I ℂ) :
    verticalTensor (gaugeDeformedBaseMPO X) = fun v ↦
      (X : Matrix I I ℂ) * singletonTensor v *
        ((X⁻¹ : GL I ℂ) : Matrix I I ℂ) := by
  funext v
  dsimp only [gaugeDeformedBaseMPO]
  rw [verticalTensor_braRightMul, verticalTensor_ketLeftMul,
    verticalTensor_baseMPO]

/-- Every letter of the deformed MPO is diagonal, with the entry `X i k * X⁻¹ l j` at the
doubled virtual symbol `(k, l)`. -/
private lemma gaugeDeformedBaseMPO_eq_diagonal (X : GL I ℂ) (i j : I) :
    gaugeDeformedBaseMPO X (i, j) = Matrix.diagonal fun a : Fin 4 ↦
      (X : Matrix I I ℂ) i (finProdFinEquiv.symm a : I × I).1 *
        ((X⁻¹ : GL I ℂ) : Matrix I I ℂ) (finProdFinEquiv.symm a : I × I).2 j := by
  ext a b
  obtain ⟨⟨k, l⟩, rfl⟩ := (finProdFinEquiv : I × I ≃ Fin 4).surjective a
  obtain ⟨⟨m, n⟩, rfl⟩ := (finProdFinEquiv : I × I ≃ Fin 4).surjective b
  simp only [gaugeDeformedBaseMPO, braRightMul, ketLeftMul, baseMPO, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.single_apply, Matrix.diagonal_apply, Equiv.symm_apply_apply,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, smul_eq_mul]
  by_cases h : k = m ∧ l = n
  · obtain ⟨rfl, rfl⟩ := h
    simp [ite_and, mul_comm]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [Finset.sum_eq_zero, mul_zero]
    intro d _
    rw [ite_eq_right, mul_zero]
    rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    exact h ⟨rfl, rfl⟩

/-- After the canonical one-site reindexing, the deformed MPO is the similarity
of the terminal matrix `terminalJ`.

This is a model-specific one-site calculation motivated by
arXiv:1606.00608, Proposition 4.13, lines 1898--1921, not a theorem stated in
the source. -/
theorem oneSite_gaugeDeformedBaseMPO_eq_terminalJ (X : GL I ℂ) :
    Matrix.reindex (Equiv.funUnique (Fin 1) I) (Equiv.funUnique (Fin 1) I)
        (mpo (gaugeDeformedBaseMPO X) 1) =
      (X : Matrix I I ℂ) * terminalJ *
        ((X⁻¹ : GL I ℂ) : Matrix I I ℂ) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.funUnique_symm_apply]
  change mpo (gaugeDeformedBaseMPO X) 1 (fun _ ↦ i) (fun _ ↦ j) = _
  rw [mpo_apply, mpoMatrixEntry, List.ofFn_succ, List.ofFn_succ]
  simp only [evalWord_cons, List.ofFn_zero, evalWord_nil, mul_one,
    gaugeDeformedBaseMPO_eq_diagonal, Matrix.trace_diagonal]
  rw [finProdFinEquiv.symm.sum_comp fun x : I × I ↦
    (X : Matrix I I ℂ) i x.1 * ((X⁻¹ : GL I ℂ) : Matrix I I ℂ) x.2 j]
  simp [terminalJ, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- After the canonical two-site reindexing, the deformed MPO is the similarity
of the companion Bell projector, with `X ⊗ₖ X` on the left.

This is a model-specific two-site calculation motivated by
arXiv:1606.00608, Proposition 4.13, lines 1898--1921, not a theorem stated in
the source. -/
theorem twoSite_gaugeDeformedBaseMPO_eq_bellProjector (X : GL I ℂ) :
    Matrix.reindex (finTwoArrowEquiv I) (finTwoArrowEquiv I)
        (mpo (gaugeDeformedBaseMPO X) 2) =
      ((X : Matrix I I ℂ) ⊗ₖ (X : Matrix I I ℂ)) * bellProjector *
        (((X⁻¹ : GL I ℂ) : Matrix I I ℂ) ⊗ₖ
          ((X⁻¹ : GL I ℂ) : Matrix I I ℂ)) := by
  ext ⟨p₀, p₁⟩ ⟨q₀, q₁⟩
  change Matrix.trace (gaugeDeformedBaseMPO X (p₀, q₀) *
    (gaugeDeformedBaseMPO X (p₁, q₁) * 1)) = _
  simp only [mul_one, gaugeDeformedBaseMPO_eq_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]
  rw [finProdFinEquiv.symm.sum_comp fun x : I × I ↦
    (X : Matrix I I ℂ) p₀ x.1 * ((X⁻¹ : GL I ℂ) : Matrix I I ℂ) x.2 q₀ *
      ((X : Matrix I I ℂ) p₁ x.1 * ((X⁻¹ : GL I ℂ) : Matrix I I ℂ) x.2 q₁)]
  simp [bellProjector, bellVector, Matrix.vecMulVec, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  ring

/-- If the physically deformed base model is an MPDO, then the physical
similarity has positive scalar Gram matrix.

This model-specific necessary condition combines one- and two-site Hermiticity
with the metric calculation motivated by arXiv:1606.00608, Appendix C.4, lines
2048--2057, and Proposition 4.13, lines 1898--1921.  It is not a theorem stated
in the source. -/
theorem gaugeGram_eq_pos_smul_one_of_gaugeDeformedBaseMPO_isMPDO
    (X : GL I ℂ) (hM : IsMPDO (gaugeDeformedBaseMPO X)) :
    ∃ ω : ℝ, 0 < ω ∧
      (X : Matrix I I ℂ)ᴴ * (X : Matrix I I ℂ) = (ω : ℂ) • 1 := by
  apply gaugeGram_eq_pos_smul_one_of_terminal_companionBell_isHermitian X
  · have h := (hM 1 (by norm_num)).isHermitian.reindex
      (Equiv.funUnique (Fin 1) I)
    rwa [oneSite_gaugeDeformedBaseMPO_eq_terminalJ] at h
  · have h := (hM 2 (by norm_num)).isHermitian.reindex (finTwoArrowEquiv I)
    rwa [twoSite_gaugeDeformedBaseMPO_eq_bellProjector] at h

/-- The concrete nonunitary gauge has no scalar Gram matrix, strengthening
`gauge_gram_ne_one` to every real scalar.

This explicit obstruction supports the model-specific calculation motivated
by arXiv:1606.00608, Appendix C.4, lines 2048--2057; it is not a source
theorem. -/
lemma gauge_gram_ne_smul_one (ω : ℝ) :
    (gauge : Matrix I I ℂ)ᴴ * (gauge : Matrix I I ℂ) ≠ (ω : ℂ) • 1 := by
  intro h
  have h01 := congrArg (fun M : Matrix I I ℂ ↦ M 0 1) h
  norm_num [gaugeMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Matrix.smul_apply, map_ofNat] at h01

/-- The concrete physical deformation by `gauge` is not an MPDO.

This is the model-specific obstruction motivated by arXiv:1606.00608,
Appendix C.4, lines 2048--2057, and Proposition 4.13, lines 1898--1921.  It is
not a theorem stated in the source. -/
theorem gaugeDeformedBaseMPO_gauge_not_isMPDO :
    ¬ IsMPDO (gaugeDeformedBaseMPO gauge) := by
  intro hM
  obtain ⟨ω, _hω, hGram⟩ :=
    gaugeGram_eq_pos_smul_one_of_gaugeDeformedBaseMPO_isMPDO gauge hM
  exact gauge_gram_ne_smul_one ω hGram


/-! ### Tensor-algebra and horizontal canonical-form boundary -/

/-- The normalized retained singleton after the concrete nonunitary virtual similarity. -/
def gaugedNormalizedSingletonTensor : MPOTensor 4 2 :=
  fun v ↦ (gauge : Matrix I I ℂ) * normalizedSingletonTensor v *
    ((gauge⁻¹ : GL I ℂ) : Matrix I I ℂ)

private def gaugedNormalizedSingletonFamily :
    (alpha : Fin 1) → MPOTensor 4 2 :=
  fun _ ↦ gaugedNormalizedSingletonTensor

private lemma normalizedSingletonTensor_gaugeEquiv_gauged :
    MPTensor.GaugeEquiv normalizedSingletonTensor
      gaugedNormalizedSingletonTensor :=
  ⟨gauge, fun _ ↦ rfl⟩

/-- The gauged normalized singleton remains a CPSV normal tensor.

This is the virtual-similarity invariance used in CPSV16, Appendix C.4,
lines 2048--2057. -/
theorem gaugedNormalizedSingletonTensor_isNormalTensor :
    MPTensor.IsNormalTensor gaugedNormalizedSingletonTensor :=
  MPTensor.IsNormalTensor.of_gaugeEquiv normalizedSingletonTensor_isNormalTensor
    normalizedSingletonTensor_gaugeEquiv_gauged.symm

private lemma mpo_gaugedNormalizedSingletonTensor
    (L : ℕ) :
    mpo gaugedNormalizedSingletonTensor L =
      mpo normalizedSingletonTensor L := by
  ext sigma tau
  rw [← MPOTensor.mpv_pair, ← MPOTensor.mpv_pair]
  exact (MPTensor.GaugeEquiv.sameMPV
    normalizedSingletonTensor_gaugeEquiv_gauged L
      (fun n ↦ (sigma n, tau n))).symm

private lemma gaugedNormalizedSingleton_verticalAssembledTensor :
    verticalAssembledTensor (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 1)
      (fun _ _ ↦ (singletonScale : ℂ)⁻¹) gaugedNormalizedSingletonFamily =
        (fun v ↦ Matrix.reindex singletonRetainedCoordinateEquiv.symm
          singletonRetainedCoordinateEquiv.symm (gaugedSingletonTensor v)) := by
  let e : (Σ _k : Fin 1, Fin 2) ≃ Fin 2 := finSigmaFinEquiv
  have hs : (singletonScale : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt singletonScale_pos
  have hscaled (v : Fin 4 × Fin 4) :
      (singletonScale : ℂ)⁻¹ • gaugedNormalizedSingletonTensor v =
        gaugedSingletonTensor v := by
    unfold gaugedNormalizedSingletonTensor gaugedSingletonTensor
    rw [normalizedSingletonTensor, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, inv_mul_cancel₀ hs, one_smul]
  funext v
  ext i j
  simp only [verticalAssembledTensor, verticalCopyWeights, verticalCopyBlocks,
    verticalCopyDim, MPTensor.toTensorFromBlocks,
    gaugedNormalizedSingletonFamily]
  change (Matrix.reindex e e
      (Matrix.blockDiagonal' (fun _k : Fin 1 ↦
        (singletonScale : ℂ)⁻¹ • gaugedNormalizedSingletonTensor v))) i j =
    (Matrix.reindex singletonRetainedCoordinateEquiv.symm
      singletonRetainedCoordinateEquiv.symm (gaugedSingletonTensor v)) i j
  simp only [Matrix.reindex_apply, hscaled]
  fin_cases i <;> fin_cases j <;> rfl

private theorem gaugeDeformedBaseMPO_isBasisOfNormalTensors :
    MPSTensor.IsBasisOfNormalTensors
      (verticalTensor (gaugeDeformedBaseMPO gauge))
      (fun _alpha : Fin 1 ↦ ⟨2, gaugedNormalizedSingletonTensor⟩) := by
  refine {
    blocks_normal := fun _ ↦ gaugedNormalizedSingletonTensor_isNormalTensor
    spans_mpv := ?_
    eventually_li := ?_
  }
  · intro N hN
    obtain ⟨c, hc⟩ := normalizedSingleton_isBasisOfNormalTensors.spans_mpv N hN
    refine ⟨c, fun sigma ↦ ?_⟩
    calc
      MPTensor.mpv (verticalTensor (gaugeDeformedBaseMPO gauge)) sigma =
          MPTensor.mpv singletonTensor sigma := by
        rw [verticalTensor_gaugeDeformedBaseMPO]
        exact (MPTensor.GaugeEquiv.sameMPV
          singletonTensor_gaugeEquiv_gaugedSingletonTensor N sigma).symm
      _ = ∑ alpha, c alpha * MPTensor.mpv normalizedSingletonTensor sigma := hc sigma
      _ = ∑ alpha, c alpha * MPTensor.mpv gaugedNormalizedSingletonTensor sigma := by
        apply Finset.sum_congr rfl
        intro alpha _halpha
        congr 1
        exact MPTensor.GaugeEquiv.sameMPV
          normalizedSingletonTensor_gaugeEquiv_gauged N sigma
  · obtain ⟨N₀, hLI⟩ := normalizedSingleton_isBasisOfNormalTensors.eventually_li
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hstates :
        (fun _alpha : Fin 1 ↦
          MPSTensor.mpvState gaugedNormalizedSingletonTensor N) =
        (fun _alpha : Fin 1 ↦
          MPSTensor.mpvState normalizedSingletonTensor N) := by
      funext alpha
      fin_cases alpha
      apply PiLp.ext
      intro sigma
      simpa only [MPSTensor.mpvState_apply] using
        (MPTensor.GaugeEquiv.sameMPV
          normalizedSingletonTensor_gaugeEquiv_gauged N sigma).symm
    rw [hstates]
    exact hLI N hN

private theorem gaugeDeformedBaseMPO_vertical_forward (v : Fin 4 × Fin 4) :
    singletonVerticalCoisometry * verticalTensor (gaugeDeformedBaseMPO gauge) v *
        singletonVerticalCoisometryᴴ =
      verticalAssembledTensor (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 1)
        (fun _ _ ↦ (singletonScale : ℂ)⁻¹)
        gaugedNormalizedSingletonFamily v := by
  rw [verticalTensor_gaugeDeformedBaseMPO,
    gaugedNormalizedSingleton_verticalAssembledTensor]
  exact singletonVerticalCoisometry_conj (gaugedSingletonTensor v)

private theorem gaugeDeformedBaseMPO_vertical_reconstruction (v : Fin 4 × Fin 4) :
    verticalTensor (gaugeDeformedBaseMPO gauge) v =
      singletonVerticalCoisometryᴴ *
        verticalAssembledTensor (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 1)
          (fun _ _ ↦ (singletonScale : ℂ)⁻¹)
          gaugedNormalizedSingletonFamily v *
        singletonVerticalCoisometry := by
  rw [verticalTensor_gaugeDeformedBaseMPO,
    gaugedNormalizedSingleton_verticalAssembledTensor]
  exact (singletonVerticalCoisometry_reconstruction
    (gaugedSingletonTensor v)).symm

private noncomputable def gaugedNormalizedSingletonAlgebraClause :
    BNTAlgebraClause normalizedSingletonCoeffs
      (verticalBNTOperatorFamily gaugedNormalizedSingletonFamily)
      (verticalBNTTraceScalarFamily
        (fun _ : Fin 1 ↦ fun _ : Fin 1 ↦ (singletonScale : ℂ)⁻¹)) := by
  refine {
    positiveChi := PositiveBNTLabelChiTracePowerForm.ofChi
      normalizedSingletonChi ?_
    sameLengthProduct := ?_
    idempotent := ?_
  }
  · intro alpha beta gamma q
    simpa [normalizedSingletonChi] using
      (Complex.zero_lt_real.mpr singletonScale_pos)
  · intro L hL alpha beta
    fin_cases alpha
    fin_cases beta
    simp only [verticalBNTOperatorFamily_operator,
      gaugedNormalizedSingletonFamily, normalizedSingletonCoeffs_coeff,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [mpo_gaugedNormalizedSingletonTensor]
    simpa using normalized_singleton_geometric_algebra L hL
  · intro gamma
    fin_cases gamma
    have hs : (singletonScale : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt singletonScale_pos
    simp only [verticalBNTTraceScalarFamily_traceScalar,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      normalizedSingletonCoeffs_coeff]
    field_simp

/-- The concrete nonunitary deformation carries a genuine one-label
`BNTAlgebraTensorClause`, including positive chi, the same-length product law,
the idempotent scalar law, and exact forward and reconstruction identities.

This declaration formalizes the tensor attachment used in CPSV16, Appendix
C.4, lines 2048--2057, for the concrete boundary model.  The algebra clause is
the premise of CPSV16, Theorem 4.14(ii); this model is not a counterexample to
the theorem because MPDO positivity fails at length two. -/
noncomputable def gaugeDeformedBaseMPOBNTAlgebraTensorClause :
    BNTAlgebraTensorClause (gaugeDeformedBaseMPO gauge) where
  labelCount := 1
  bondDim := fun _ ↦ 2
  multiplicity := fun _ ↦ 1
  weight := fun _ _ ↦ (singletonScale : ℂ)⁻¹
  tensor := gaugedNormalizedSingletonFamily
  verticalCoisometry := singletonVerticalCoisometry
  multiplicity_pos := by simp
  weight_pos := by
    intro alpha q
    have hs : (0 : ℂ) < (singletonScale : ℂ) :=
      Complex.zero_lt_real.mpr singletonScale_pos
    simpa using inv_pos.mpr hs
  coisometry := singletonVerticalCoisometry_coisometry
  isBasisOfNormalTensors := gaugeDeformedBaseMPO_isBasisOfNormalTensors
  forward := gaugeDeformedBaseMPO_vertical_forward
  reconstruction := gaugeDeformedBaseMPO_vertical_reconstruction
  coeffs := normalizedSingletonCoeffs
  algebraClause := gaugedNormalizedSingletonAlgebraClause

/-- The eigenvalue `G i k * G⁻¹ l j` of the deformed letter `p = (i, j)` at the doubled
virtual symbol `a = (k, l)`, where `G` is the concrete gauge. -/
private def gaugeDeformedSymbolCoefficient (p a : Fin 4) : ℂ :=
  gaugeMatrix (finProdFinEquiv.symm p : I × I).1 (finProdFinEquiv.symm a : I × I).1 *
    !![3 / 4, -1 / 4; -1 / 4, 3 / 4] (finProdFinEquiv.symm a : I × I).2
      (finProdFinEquiv.symm p : I × I).2

private theorem gaugeDeformedBaseMPO_apply
    (p : I × I) (x y : Fin 4) :
    gaugeDeformedBaseMPO gauge p x y =
      if x = y then gaugeDeformedSymbolCoefficient (finProdFinEquiv p) x else 0 := by
  obtain ⟨i, j⟩ := p
  rw [gaugeDeformedBaseMPO_eq_diagonal, Matrix.diagonal_apply, gauge_inv_val, gauge_val,
    gaugeDeformedSymbolCoefficient, Equiv.symm_apply_apply]

/-- The normalized bond-one horizontal block attached to a doubled virtual
symbol of the concrete deformation. -/
def gaugeDeformedSymbolTensor (a : Fin 4) : MPSTensor 4 1 :=
  fun p ↦ ((4 / 5 : ℂ) * gaugeDeformedSymbolCoefficient p a) •
    (1 : Matrix (Fin 1) (Fin 1) ℂ)

private theorem gaugeDeformedSymbolTensor_transferMap (a : Fin 4) :
    Kraus.mapLM (gaugeDeformedSymbolTensor a) = LinearMap.id := by
  have hsum : ∑ p : Fin 4, star ((4 / 5 : ℂ) * gaugeDeformedSymbolCoefficient p a) *
      ((4 / 5 : ℂ) * gaugeDeformedSymbolCoefficient p a) = 1 := by
    obtain ⟨⟨k, l⟩, rfl⟩ := (finProdFinEquiv : I × I ≃ Fin 4).surjective a
    rw [← (finProdFinEquiv : I × I ≃ Fin 4).sum_comp, Fintype.sum_prod_type]
    simp only [gaugeDeformedSymbolCoefficient, Equiv.symm_apply_apply, Fin.sum_univ_two]
    fin_cases k <;> fin_cases l <;> simp [gaugeMatrix] <;> norm_num
  apply LinearMap.ext
  intro X
  simp only [Kraus.transferMap_apply, gaugeDeformedSymbolTensor, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul,
    ← Finset.sum_smul, hsum, one_smul, LinearMap.id_apply]

/-- Every displayed horizontal block of the concrete deformation is a CPSV
normal tensor. -/
theorem gaugeDeformedSymbolTensor_isNormalTensor (a : Fin 4) :
    MPTensor.IsNormalTensor (gaugeDeformedSymbolTensor a) :=
  MPSTensor.isNormalTensor_of_bondDim_one_of_transferMap_eq_id
    (gaugeDeformedSymbolTensor a) (gaugeDeformedSymbolTensor_transferMap a)

private def gaugeDeformedSymbolBlocks : (a : Fin 4) → MPSTensor 4 1 :=
  gaugeDeformedSymbolTensor

private theorem gaugeDeformedBaseMPO_eq_symbolBlocks :
    gaugeDeformedBaseMPO gauge = Kraus.reindexPhysical (finProdFinEquiv : I × I → Fin 4)
      (MPTensor.toTensorFromBlocks (dim := fun _ : Fin 4 ↦ 1) (fun _ ↦ (5 / 4 : ℂ))
        gaugeDeformedSymbolBlocks) := by
  let e : (Σ _k : Fin 4, Fin 1) ≃ Fin 4 := finSigmaFinEquiv
  have hflat (k : Fin 4) : e ⟨k, 0⟩ = k := by
    fin_cases k <;> rfl
  have hflat_symm (k : Fin 4) : e.symm k = ⟨k, 0⟩ := by
    apply e.injective
    rw [e.apply_symm_apply, hflat]
  funext p
  ext x y
  simp only [Kraus.reindexPhysical, MPTensor.toTensorFromBlocks, gaugeDeformedSymbolBlocks,
    gaugeDeformedSymbolTensor]
  change gaugeDeformedBaseMPO gauge p x y =
    Matrix.blockDiagonal' (fun k : Fin 4 ↦
      (5 / 4 : ℂ) • (((4 / 5 : ℂ) *
        gaugeDeformedSymbolCoefficient (finProdFinEquiv p) k) •
          (1 : Matrix (Fin 1) (Fin 1) ℂ))) (e.symm x) (e.symm y)
  rw [hflat_symm x, hflat_symm y]
  by_cases hxy : x = y
  · subst y
    simp [gaugeDeformedBaseMPO_apply, Matrix.smul_apply]
    ring
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hxy]
    simp [gaugeDeformedBaseMPO_apply, hxy]

/-- The concrete nonunitary deformation, a tensor on the pair alphabet, is in the literal
horizontal CPSV canonical form of `II_CF1`.

Source: CPSV16, Section II.A, lines 214--245, and the use of horizontal
canonical form in Theorem 4.14(ii). -/
theorem gaugeDeformedBaseMPO_isCanonicalForm :
    MPTensor.IsCanonicalForm (gaugeDeformedBaseMPO gauge) := by
  rw [gaugeDeformedBaseMPO_eq_symbolBlocks]
  exact MPTensor.IsCanonicalForm.reindexPhysical (MPTensor.CanonicalFormData.ofBlocks
    (fun _ : Fin 4 ↦ by simp) (fun _ : Fin 4 ↦ (5 / 4 : ℂ)) (fun _ ↦ by norm_num)
    gaugeDeformedSymbolBlocks
    (fun a ↦ gaugeDeformedSymbolTensor_isNormalTensor a)).isCanonicalForm _

end MPOTensor.BondTwoSingletonBaseModel
