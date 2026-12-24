/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.CyclicActiveSector.CyclicActiveSectorRestriction
public import TNLean.MPS.Operator.DensityOperator.AreaLaw
public import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorProductRealization
public import TNLean.MPS.Operator.Simple.CommutingForm
import QICLean.Algebra.Hermitian.PositiveSemidefiniteNormalization
import TNLean.MPS.CanonicalForm.SimpleMPO.PhysicalIsometricEmbedding
import TNLean.MPS.CanonicalForm.SimpleMPO.PhysicalSupportSALTransport
import TNLean.MPS.MPDO.CommutingForm.PositiveSectorFactorization
import TNLean.MPS.MPDO.Entropy.SALArbitraryCut
import TNLean.MPS.MPDO.Entropy.SourceZCLMarginal
import TNLean.MPS.Operator.PhysicalSector.InverseMapActiveSectorRecurrence

/-!
# Area law of an injective tensor with a commuting form

Let `F` be a physical-sector factorization of an injective tensor `K` with positive semidefinite
neighboring operators, and let `K` have zero correlation length. Its virtual transfer matrix is a
multiple of its cube, and the cube has rank one because the squared trace matrix on the
cyclic-active sectors has. So the marginal with one traced site is a positive multiple of
\[
  b^{\mathsf T} K^{i_1 j_1}\cdots K^{i_n j_n} a ,
\]
and in sector coordinates this entry is a product over the edges of the open chain, times one factor
at each end. An edge sees only the right coordinate of its first site and the left coordinate of its
second, so at a middle site the product splits into a left and a right factor for each sector. Each
factor is an entrywise product of positive semidefinite matrices, hence positive semidefinite by the
Schur product theorem. This is a Hayashi quantum-Markov decomposition at every one-site cut, which
gives saturation of the area law.

A commuting form of an injective tensor supplies such a factorization of the tensor itself
(`MPOTensor.CommutingForm.exists_posSemidef_physicalSectorFactorization`).

## Main results

* `MPOTensor.PhysicalSectorFactorization.isSAL_of_isSourceZCL`,
  `MPOTensor.CommutingForm.isSAL_of_isSourceZCL`: saturation of the area law.
* `MPOTensor.isSAL_iff_nonempty_commutingForm`: the equivalence with the commuting form.

**Local fix (cyclic-active restriction):** the printed proof factorizes the one-step trace matrix
over all sectors (source line 1613); here the square of its restriction to the cyclic-active sectors
is factorized. See `docs/paper-gaps/cpsv16_commuting_form_to_sal.tex`.

## Reference

* arXiv:1606.00608, Appendix C.2, Proposition 4to2, lines 1597--1619.
-/

@[expose] public section

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

open scoped Matrix BigOperators ComplexOrder Kronecker

section PositiveBlockProduct

/-- A tripartite matrix of trace one which is a direct sum of products of positive matrices on
`A ⊗ B_jᴸ` and `B_jᴿ ⊗ C` has a Hayashi decomposition: divide each factor by its trace.

Source: Hayden--Jozsa--Petz--Winter, Commun. Math. Phys. 246 (2004), Theorem 6. -/
private theorem nonempty_hayashiMarkovDecomposition_of_blocks
    {dA dB dC m : ℕ} {dL dR : Fin m → ℕ}
    (ρ : Matrix (Fin dA × Fin dB × Fin dC) (Fin dA × Fin dB × Fin dC) ℂ) (hρ : ρ.trace = 1)
    (hdL : ∀ j, 0 < dL j) (hdR : ∀ j, 0 < dR j)
    (e : Fin dB ≃ Σ j : Fin m, Fin (dL j) × Fin (dR j))
    (L : ∀ j, Matrix (Fin dA × Fin (dL j)) (Fin dA × Fin (dL j)) ℂ)
    (R : ∀ j, Matrix (Fin (dR j) × Fin dC) (Fin (dR j) × Fin dC) ℂ)
    (hL : ∀ j, (L j).PosSemidef) (hR : ∀ j, (R j).PosSemidef)
    (heq : ∀ a a' c c' j l l' r r', ρ (a, e.symm ⟨j, (l, r)⟩, c) (a', e.symm ⟨j, (l', r')⟩, c') =
      L j (a, l) (a', l') * R j (r, c) (r', c'))
    (hne : ∀ a a' c c' j j' x x', j ≠ j' →
      ρ (a, e.symm ⟨j, x⟩, c) (a', e.symm ⟨j', x'⟩, c') = 0) :
    Nonempty (HayashiMarkovDecomposition ρ) := by
  classical
  obtain ⟨a₀, -, c₀⟩ := (Matrix.nonempty_of_trace_eq_one ρ hρ).some
  let ρL j := Matrix.normalizePosSemidef (a₀, ⟨0, hdL j⟩) (L j)
  let ρR j := Matrix.normalizePosSemidef (⟨0, hdR j⟩, c₀) (R j)
  let p j := (L j).trace.re * (R j).trace.re
  have hstate : Matrix.reindex (HayashiMarkov.abcEquiv e) (HayashiMarkov.abcEquiv e) ρ =
      HayashiMarkov.blockState dL dR p ρL ρR := by
    ext ⟨a, ⟨j, l, r⟩, c⟩ ⟨a', ⟨j', l', r'⟩, c'⟩
    have hk (j) := Matrix.kronecker_eq_trace_re_mul_normalized
      (a₀, ⟨0, hdL j⟩) (⟨0, hdR j⟩, c₀) (hL j) (hR j)
    change ρ (a, e.symm ⟨j, (l, r)⟩, c) (a', e.symm ⟨j', (l', r')⟩, c') =
      Matrix.blockDiagonal' (fun j ↦ (p j : ℂ) • (ρL j ⊗ₖ ρR j))
        ⟨j, ((a, l), (r, c))⟩ ⟨j', ((a', l'), (r', c'))⟩
    by_cases hj : j = j'
    · subst hj
      rw [heq, Matrix.blockDiagonal'_apply_eq, ← hk]
      rfl
    · rw [hne _ _ _ _ _ _ _ _ hj, Matrix.blockDiagonal'_apply_ne _ _ _ hj]
  have hdL' (j) : (ρL j).PosSemidef ∧ (ρL j).trace = 1 :=
    ⟨Matrix.normalizePosSemidef_posSemidef _ (hL j), Matrix.normalizePosSemidef_trace _ (hL j)⟩
  have hdR' (j) : (ρR j).PosSemidef ∧ (ρR j).trace = 1 :=
    ⟨Matrix.normalizePosSemidef_posSemidef _ (hR j), Matrix.normalizePosSemidef_trace _ (hR j)⟩
  refine ⟨⟨m, dL, dR, e, 1, p, fun j ↦ mul_nonneg (Complex.nonneg_iff.mp (hL j).trace_nonneg).1
    (Complex.nonneg_iff.mp (hR j).trace_nonneg).1, ?_, ρL, ρR, hdL', hdR', ?_⟩⟩
  · have htr := congrArg Matrix.trace hstate
    rw [Matrix.trace_reindex, hρ, HayashiMarkov.blockState, Matrix.trace_reindex,
      Matrix.trace_blockDiagonal'] at htr
    have hsum : (∑ j, (p j : ℂ)) = 1 := by
      rw [htr]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.trace_smul]
      change _ = _ • (ρL j ⊗ₖ ρR j).trace
      rw [Matrix.trace_kronecker, (hdL' j).2, (hdR' j).2, mul_one, smul_eq_mul, mul_one]
    exact_mod_cast hsum
  · simpa [HayashiMarkov.liftB] using hstate

/-- The entrywise product of positive semidefinite matrices is positive semidefinite. -/
private theorem posSemidef_prod_apply {ι n : Type*} [Finite n] (s : Finset ι)
    (M : ι → Matrix n n ℂ) (hM : ∀ i, (M i).PosSemidef) :
    (Matrix.of fun x y ↦ ∏ i ∈ s, M i x y).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  induction s using Finset.induction_on with
  | empty =>
      convert Matrix.posSemidef_vecMulVec_self_star (fun _ : n ↦ (1 : ℂ)) using 1
      ext
      simp [Matrix.vecMulVec_apply]
  | insert i s hi ih =>
      convert (hM i).hadamard ih using 1
      ext
      simp [Finset.prod_insert hi]

/-- A product of rank-one matrices is rank one. -/
private theorem prod_ofFn_vecMulVec {D n : ℕ} (L R : Fin (n + 1) → Fin D → ℂ) :
    (List.ofFn fun i ↦ Matrix.vecMulVec (L i) (R i)).prod =
      (∏ i : Fin n, R i.castSucc ⬝ᵥ L i.succ) • Matrix.vecMulVec (L 0) (R (Fin.last n)) := by
  induction n with
  | zero => simp [Fin.prod_univ_zero]
  | succ n ih =>
      rw [List.ofFn_succ, List.prod_cons, ih (fun i ↦ L i.succ) (fun i ↦ R i.succ),
        Fin.prod_univ_succ, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec,
        Matrix.vecMulVec_smul, smul_smul, mul_comm]
      rfl

end PositiveBlockProduct

namespace MPOTensor.PhysicalSectorFactorization

variable {d D : ℕ} {K : MPOTensor d D}

/-- The sector-coordinate periodic normalization is strictly positive at
every positive length under source zero correlation length.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1614--1617. -/
theorem trace_mpo_sectorCoordinateTensor_pos_of_isSourceZCL
    (F : PhysicalSectorFactorization K)
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef)
    (hZCL : IsSourceZCL K) {N : ℕ} (hN : 0 < N) :
    0 < Matrix.trace (mpo F.sectorCoordinateTensor N) := by
  have : NeZero D := ⟨hZCL.bondDim_ne_zero⟩
  let : NeZero N := ⟨ne_of_gt hN⟩
  have hpsd := F.mpo_sectorCoordinateTensor_posSemidef hpos (N := N)
  have htrace : Matrix.trace (mpo F.sectorCoordinateTensor N) ≠ 0 := by
    rw [F.sectorCoordinateTensor_eq_changePhysicalBasis,
      trace_mpo_changePhysicalBasis_of_isometry F.physicalCoordinateMatrix
        F.physicalCoordinateMatrix_isometry]
    exact trace_mpo_ne_zero_of_isSourceZCL K hZCL hN
  exact hpsd.trace_pos_of_ne_zero fun hzero ↦ htrace (by simp [hzero])

section Cut

attribute [local instance] Classical.propDecidable

variable (F : PhysicalSectorFactorization K)

/-- The sector and left coordinate of a site. -/
private noncomputable def leftIndex (s : Fin (Fintype.card F.SectorSiteIndex)) :
    Σ k : Fin F.sectorCount, Fin (F.leftDim k) :=
  ⟨(F.sectorFinEquiv s).1, (F.sectorFinEquiv s).2.1⟩

/-- The sector and right coordinate of a site. -/
private noncomputable def rightIndex (s : Fin (Fintype.card F.SectorSiteIndex)) :
    Σ k : Fin F.sectorCount, Fin (F.rightDim k) :=
  ⟨(F.sectorFinEquiv s).1, (F.sectorFinEquiv s).2.2⟩

/-- The direct sum of the neighboring operators. -/
private noncomputable def edgeSum :
    Matrix ((Σ k : Fin F.sectorCount, Fin (F.rightDim k)) × Σ h : Fin F.sectorCount,
        Fin (F.leftDim h))
      ((Σ k : Fin F.sectorCount, Fin (F.rightDim k)) × Σ h : Fin F.sectorCount,
        Fin (F.leftDim h)) ℂ :=
  (Matrix.blockDiagonal' fun kh : Fin F.sectorCount × Fin F.sectorCount ↦
    F.neighboringOperator kh.1 kh.2).submatrix
    (fun p ↦ ⟨(p.1.1, p.2.1), (p.1.2, p.2.2)⟩) fun p ↦ ⟨(p.1.1, p.2.1), (p.1.2, p.2.2)⟩

/-- The direct sum of the operators at the left end of the open chain. -/
private noncomputable def leftBoundarySum (b : F.CyclicActiveSector → ℝ) :
    Matrix (Σ k : Fin F.sectorCount, Fin (F.leftDim k))
      (Σ k : Fin F.sectorCount, Fin (F.leftDim k)) ℂ :=
  Matrix.blockDiagonal' fun k ↦
    ∑ h, (b h : ℂ) • Matrix.partialTraceLeft (F.neighboringOperator h k)

/-- The direct sum of the operators at the right end of the open chain. -/
private noncomputable def rightBoundarySum (a : F.CyclicActiveSector → ℝ) :
    Matrix (Σ k : Fin F.sectorCount, Fin (F.rightDim k))
      (Σ k : Fin F.sectorCount, Fin (F.rightDim k)) ℂ :=
  Matrix.blockDiagonal' fun k ↦
    ∑ q, (a q : ℂ) • Matrix.partialTraceRight (F.neighboringOperator k q)

/-- The left virtual vector of a letter. -/
private noncomputable def leftVec (s t : Fin (Fintype.card F.SectorSiteIndex)) : Fin D → ℂ :=
  fun β ↦ Matrix.blockDiagonal' (fun k ↦ F.leftTensor k β) (F.leftIndex s) (F.leftIndex t)

/-- The right virtual vector of a letter. -/
private noncomputable def rightVec (s t : Fin (Fintype.card F.SectorSiteIndex)) : Fin D → ℂ :=
  fun α ↦ Matrix.blockDiagonal' (fun k ↦ F.rightTensor k α) (F.rightIndex s) (F.rightIndex t)

private theorem sectorCoordinateTensor_eq_vecMulVec
    (s t : Fin (Fintype.card F.SectorSiteIndex)) :
    F.sectorCoordinateTensor (s, t) = Matrix.vecMulVec (F.leftVec s t) (F.rightVec s t) := by
  ext β α
  rw [sectorCoordinateTensor_apply, Matrix.vecMulVec_apply, leftVec, rightVec, leftIndex,
    leftIndex, rightIndex, rightIndex]
  generalize F.sectorFinEquiv s = s
  generalize F.sectorFinEquiv t = t
  obtain ⟨k, x⟩ := s
  obtain ⟨h, y⟩ := t
  by_cases hkh : k = h
  · subst hkh
    rw [transformedPhysicalSlice_apply_same, Matrix.blockDiagonal'_apply_eq,
      Matrix.blockDiagonal'_apply_eq]
  · rw [F.transformedPhysicalSlice_apply_ne _ _ hkh, Matrix.blockDiagonal'_apply_ne _ _ _ hkh,
      zero_mul]

private theorem rightVec_dotProduct_leftVec (s t s' t' : Fin (Fintype.card F.SectorSiteIndex)) :
    F.rightVec s t ⬝ᵥ F.leftVec s' t' =
      F.edgeSum (F.rightIndex s, F.leftIndex s') (F.rightIndex t, F.leftIndex t') := by
  rw [edgeSum, Matrix.submatrix_apply]
  unfold rightVec leftVec
  generalize F.rightIndex s = s
  generalize F.rightIndex t = t
  generalize F.leftIndex s' = s'
  generalize F.leftIndex t' = t'
  obtain ⟨k, x⟩ := s
  obtain ⟨h, y⟩ := t
  obtain ⟨k', x'⟩ := s'
  obtain ⟨h', y'⟩ := t'
  by_cases hk : k = h
  · subst hk
    by_cases hk' : k' = h'
    · subst hk'
      rw [Matrix.blockDiagonal'_apply_eq (k := (k, k'))]
      simp only [dotProduct, Matrix.blockDiagonal'_apply_eq, neighboringOperator_apply]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ fun h ↦ hk' (congrArg Prod.snd h)]
      exact Finset.sum_eq_zero fun β _ ↦ by
        
        change _ * Matrix.blockDiagonal' (fun k ↦ F.leftTensor k β) ⟨k', x'⟩ ⟨h', y'⟩ = 0
        rw [Matrix.blockDiagonal'_apply_ne (fun k ↦ F.leftTensor k β) x' y' hk', mul_zero]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ fun h ↦ hk (congrArg Prod.fst h)]
    exact Finset.sum_eq_zero fun β _ ↦ by
      
      change Matrix.blockDiagonal' (fun k ↦ F.rightTensor k β) ⟨k, x⟩ ⟨h, y⟩ * _ = 0
      rw [Matrix.blockDiagonal'_apply_ne (fun k ↦ F.rightTensor k β) x y hk, zero_mul]

/-- The left end of the open chain, contracted with the traced right tensors of the next site. -/
private theorem dotProduct_leftVec (b : F.CyclicActiveSector → ℝ)
    (s t : Fin (Fintype.card F.SectorSiteIndex)) :
    (fun α ↦ ∑ h : F.CyclicActiveSector, (b h : ℂ) * (F.rightTensor h α).trace) ⬝ᵥ F.leftVec s t =
      F.leftBoundarySum b (F.leftIndex s) (F.leftIndex t) := by
  unfold leftVec leftBoundarySum
  generalize F.leftIndex s = s
  generalize F.leftIndex t = t
  obtain ⟨k, x⟩ := s
  obtain ⟨h, y⟩ := t
  by_cases hk : k = h
  · subst hk
    simp only [dotProduct, Matrix.blockDiagonal'_apply_eq, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.partialTraceLeft_apply, neighboringOperator_apply, smul_eq_mul, Matrix.trace,
      Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk]
    exact Finset.sum_eq_zero fun β _ ↦ by 
      change _ * Matrix.blockDiagonal' (fun k ↦ F.leftTensor k β) ⟨k, x⟩ ⟨h, y⟩ = 0
      rw [Matrix.blockDiagonal'_apply_ne (fun k ↦ F.leftTensor k β) x y hk, mul_zero]

private theorem rightVec_dotProduct (a : F.CyclicActiveSector → ℝ)
    (s t : Fin (Fintype.card F.SectorSiteIndex)) :
    (F.rightVec s t ⬝ᵥ fun β ↦ ∑ q : F.CyclicActiveSector, (F.leftTensor q β).trace * (a q : ℂ)) =
      F.rightBoundarySum a (F.rightIndex s) (F.rightIndex t) := by
  unfold rightVec rightBoundarySum
  generalize F.rightIndex s = s
  generalize F.rightIndex t = t
  obtain ⟨k, x⟩ := s
  obtain ⟨h, y⟩ := t
  by_cases hk : k = h
  · subst hk
    simp only [dotProduct, Matrix.blockDiagonal'_apply_eq, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.partialTraceRight_apply, neighboringOperator_apply, smul_eq_mul, Matrix.trace,
      Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk]
    exact Finset.sum_eq_zero fun β _ ↦ by 
      change Matrix.blockDiagonal' (fun k ↦ F.rightTensor k β) ⟨k, x⟩ ⟨h, y⟩ * _ = 0
      rw [Matrix.blockDiagonal'_apply_ne (fun k ↦ F.rightTensor k β) x y hk, zero_mul]

/-- For an injective tensor the physical trace is a product through the cyclic-active sectors. -/
private theorem physTraceTransfer_sectorCoordinateTensor (hK : Kraus.IsInjective K) :
    physTraceTransfer F.sectorCoordinateTensor =
      (Matrix.of fun β (q : F.CyclicActiveSector) ↦ (F.leftTensor q β).trace) *
        Matrix.of fun (h : F.CyclicActiveSector) α ↦ (F.rightTensor h α).trace := by
  ext β α
  have h1 : physTraceTransfer F.sectorCoordinateTensor β α =
      ∑ k, (F.leftTensor k β).trace * (F.rightTensor k α).trace := by
    simp only [physTraceTransfer, Matrix.sum_apply, sectorCoordinateTensor_apply]
    rw [F.sectorFinEquiv.sum_comp fun s ↦ F.transformedPhysicalSlice β α s s, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [transformedPhysicalSlice_apply_same, Matrix.trace, Matrix.diag_apply,
      Finset.sum_mul_sum, Fintype.sum_prod_type]
  rw [h1, Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun k hk ↦ ?_)
    fun _ ↦ rfl
  have hk' : ¬ F.IsCyclicActiveSector k := fun h ↦
    hk ⟨⟨k, (F.cyclicActiveWeight_ne_zero_iff k).2 h⟩, rfl⟩
  simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul_sum]
  exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ congrFun (congrFun
    (F.sectorVirtualMatrix_eq_zero_of_not_isCyclicActiveSector hK k hk' (x, y) (x, y)) β) α

/-- A rank-one factorization of the normalized square of the cyclic-active trace matrix makes the
cube of the virtual transfer matrix rank one. -/
private theorem physTraceTransfer_pow_three (hK : Kraus.IsInjective K)
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    {a b : F.CyclicActiveSector → ℝ}
    (hab : (lam⁻¹ • F.cyclicActiveSectorTraceMatrix) ^ 2 = Matrix.vecMulVec a b) :
    physTraceTransfer F.sectorCoordinateTensor ^ 3 = (lam : ℂ) ^ 2 • Matrix.vecMulVec
      (fun β ↦ ∑ q : F.CyclicActiveSector, (F.leftTensor q β).trace * (a q : ℂ))
      (fun α ↦ ∑ h : F.CyclicActiveSector, (b h : ℂ) * (F.rightTensor h α).trace) := by
  set B := Matrix.of fun β (q : F.CyclicActiveSector) ↦ (F.leftTensor q β).trace with hB
  set C := Matrix.of fun (h : F.CyclicActiveSector) α ↦ (F.rightTensor h α).trace with hC
  have hCB : C * B = F.cyclicActiveSectorTraceMatrix.map Complex.ofRealHom := by
    ext q h
    have h1 : (F.neighboringOperator q h).trace = (F.cyclicActiveSectorTraceMatrix q h : ℂ) :=
      Complex.eq_re_of_ofReal_le (r := 0) (by simpa using (hpos q h).trace_nonneg)
    rw [Matrix.map_apply, Complex.ofRealHom_eq_coe, ← h1, Matrix.mul_apply, Matrix.trace]
    simp only [hB, hC, Matrix.of_apply, Matrix.trace, Matrix.diag_apply, Finset.sum_mul_sum,
      Fintype.sum_prod_type, neighboringOperator_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hsq : F.cyclicActiveSectorTraceMatrix ^ 2 = lam ^ 2 • Matrix.vecMulVec a b := by
    rw [← hab, smul_pow, smul_smul, ← mul_pow, mul_inv_cancel₀ hlam.ne', one_pow, one_smul]
  have hcube : (B * C) ^ 3 = B * (C * B) ^ 2 * C := by
    simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
  rw [F.physTraceTransfer_sectorCoordinateTensor hK, hcube, hCB, ← Matrix.map_pow, hsq]
  ext β α
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul, hB, hC, Matrix.of_apply]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

variable {F}

private theorem leftIndex_symm
    (s : Σ k : Fin F.sectorCount, Fin (F.leftDim k) × Fin (F.rightDim k)) :
    F.leftIndex (F.sectorFinEquiv.symm s) = ⟨s.1, s.2.1⟩ :=
  congrArg (fun s : Σ k : Fin F.sectorCount, Fin (F.leftDim k) × Fin (F.rightDim k) ↦
    (⟨s.1, s.2.1⟩ : Σ k : Fin F.sectorCount, Fin (F.leftDim k)))
    (F.sectorFinEquiv.apply_symm_apply s)

private theorem rightIndex_symm
    (s : Σ k : Fin F.sectorCount, Fin (F.leftDim k) × Fin (F.rightDim k)) :
    F.rightIndex (F.sectorFinEquiv.symm s) = ⟨s.1, s.2.2⟩ :=
  congrArg (fun s : Σ k : Fin F.sectorCount, Fin (F.leftDim k) × Fin (F.rightDim k) ↦
    (⟨s.1, s.2.2⟩ : Σ k : Fin F.sectorCount, Fin (F.rightDim k)))
    (F.sectorFinEquiv.apply_symm_apply s)

private theorem edgeSum_eq_zero
    {p q : (Σ k : Fin F.sectorCount, Fin (F.rightDim k)) × Σ h : Fin F.sectorCount,
      Fin (F.leftDim h)} (h : p.1.1 = q.1.1 → p.2.1 ≠ q.2.1) : F.edgeSum p q = 0 := by
  rw [edgeSum, Matrix.submatrix_apply]
  exact Matrix.blockDiagonal'_apply_ne _ _ _ fun h' ↦
    h (congrArg Prod.fst h') (congrArg Prod.snd h')

private theorem rightBoundarySum_eq_zero (a : F.CyclicActiveSector → ℝ)
    {p q : Σ k : Fin F.sectorCount, Fin (F.rightDim k)} (h : p.1 ≠ q.1) :
    F.rightBoundarySum a p q = 0 :=
  Matrix.blockDiagonal'_apply_ne _ _ _ h

private theorem edgeSum_posSemidef (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef) :
    F.edgeSum.PosSemidef :=
  (Matrix.PosSemidef.blockDiagonal' _ fun _ ↦ hpos _ _).submatrix _

private theorem leftBoundarySum_posSemidef
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef)
    {b : F.CyclicActiveSector → ℝ} (hb : ∀ h, 0 < b h) :
    (F.leftBoundarySum b).PosSemidef :=
  Matrix.PosSemidef.blockDiagonal' _ fun k ↦ Matrix.posSemidef_sum _ fun h _ ↦
    (hpos h k).partialTraceLeft.smul (by exact_mod_cast (hb h).le)

private theorem rightBoundarySum_posSemidef
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef)
    {a : F.CyclicActiveSector → ℝ} (ha : ∀ q, 0 < a q) :
    (F.rightBoundarySum a).PosSemidef :=
  Matrix.PosSemidef.blockDiagonal' _ fun k ↦ Matrix.posSemidef_sum _ fun q _ ↦
    (hpos k q).partialTraceRight.smul (by exact_mod_cast (ha q).le)

variable (F)

/-- The entries of a marginal of a tensor with zero correlation length are products over the edges
of the open chain and its two ends. -/
private theorem exists_reducedBlockState_apply (hK : Kraus.IsInjective K)
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef) (hZCL : IsSourceZCL K) (n : ℕ) :
    ∃ (a b : F.CyclicActiveSector → ℝ) (c : ℂ), (∀ q, 0 < a q) ∧ (∀ h, 0 < b h) ∧ 0 ≤ c ∧
      ∀ x y : Fin (n + 1) → Fin (Fintype.card F.SectorSiteIndex),
        F.sectorCoordinateTensor.reducedBlockState (n + 2) (n + 1) (by omega) x y =
          c * (F.leftBoundarySum b (F.leftIndex (x 0)) (F.leftIndex (y 0)) *
            (∏ i : Fin n, F.edgeSum (F.rightIndex (x i.castSucc), F.leftIndex (x i.succ))
              (F.rightIndex (y i.castSucc), F.leftIndex (y i.succ))) *
            F.rightBoundarySum a (F.rightIndex (x (Fin.last n)))
              (F.rightIndex (y (Fin.last n)))) := by
  obtain ⟨lam, hlam, a, b, ha, hb, hab, -⟩ :=
    F.exists_normalized_cyclicActiveSectorTraceMatrix_pos_factorization_of_isSourceZCL hK hpos hZCL
  have htr := F.trace_mpo_sectorCoordinateTensor_pos_of_isSourceZCL hpos hZCL
    (show 0 < n + 2 by omega)
  have hcube := F.physTraceTransfer_pow_three hK hpos hlam hab
  obtain ⟨-, μ, hμ, hsq⟩ := hZCL
  have hμ' : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  -- the transfer matrix is a multiple of its cube
  have hT : physTraceTransfer F.sectorCoordinateTensor =
      ((μ : ℂ) ^ 2)⁻¹ • physTraceTransfer F.sectorCoordinateTensor ^ 3 := by
    have h3 : physTraceTransfer K ^ 3 = (μ : ℂ) ^ 2 • physTraceTransfer K := by
      rw [pow_succ, pow_two, hsq, Matrix.smul_mul, hsq, smul_smul, ← pow_two]
    rw [F.sectorCoordinateTensor_eq_changePhysicalBasis, physTraceTransfer_changePhysicalBasis _
      F.physicalCoordinateMatrix_isometry, h3, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 hμ'), one_smul]
  refine ⟨a, b, (Matrix.trace (mpo F.sectorCoordinateTensor (n + 2)))⁻¹ *
    (((μ : ℂ) ^ 2)⁻¹ * (lam : ℂ) ^ 2), ha, hb, mul_nonneg (inv_nonneg.mpr htr.le) ?_,
    fun x y ↦ ?_⟩
  · exact_mod_cast (by positivity : 0 ≤ (μ ^ 2)⁻¹ * lam ^ 2)
  rw [reducedBlockState_apply_eq_trace_evalWord_mul_physTraceTransfer_pow,
    show n + 2 - (n + 1) = 1 by omega, pow_one, hT, hcube, evalWord_ofFn]
  simp only [sectorCoordinateTensor_eq_vecMulVec]
  rw [prod_ofFn_vecMulVec, smul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_smul, Matrix.trace_smul, Matrix.vecMulVec_smul,
    Matrix.trace_smul, Matrix.trace_vecMulVec, rightVec_dotProduct,
    dotProduct_comm (F.leftVec _ _), dotProduct_leftVec]
  simp only [rightVec_dotProduct_leftVec, smul_eq_mul]
  ring

/-- The factor of the open chain to the left of a site, including the left coordinate of that
site. -/
private noncomputable def leftChainFactor (A : ℕ) (b : F.CyclicActiveSector → ℝ) :
    Matrix ((Fin (A + 1) → Σ k : Fin F.sectorCount, Fin (F.leftDim k)) ×
        (Fin A → Σ k : Fin F.sectorCount, Fin (F.rightDim k)))
      ((Fin (A + 1) → Σ k : Fin F.sectorCount, Fin (F.leftDim k)) ×
        (Fin A → Σ k : Fin F.sectorCount, Fin (F.rightDim k))) ℂ :=
  (F.leftBoundarySum b).submatrix (fun u ↦ u.1 0) (fun u ↦ u.1 0) ⊙
    Matrix.of fun u v ↦ ∏ i : Fin A,
      F.edgeSum.submatrix (fun u ↦ (u.2 i, u.1 i.succ)) (fun u ↦ (u.2 i, u.1 i.succ)) u v

/-- The factor of the open chain to the right of a site, including the right coordinate of that
site. -/
private noncomputable def rightChainFactor (C : ℕ) (a : F.CyclicActiveSector → ℝ) :
    Matrix ((Fin (C + 1) → Σ k : Fin F.sectorCount, Fin (F.rightDim k)) ×
        (Fin C → Σ k : Fin F.sectorCount, Fin (F.leftDim k)))
      ((Fin (C + 1) → Σ k : Fin F.sectorCount, Fin (F.rightDim k)) ×
        (Fin C → Σ k : Fin F.sectorCount, Fin (F.leftDim k))) ℂ :=
  (Matrix.of fun u v ↦ ∏ i : Fin C,
      F.edgeSum.submatrix (fun u ↦ (u.1 i.castSucc, u.2 i)) (fun u ↦ (u.1 i.castSucc, u.2 i)) u v) ⊙
    (F.rightBoundarySum a).submatrix (fun u ↦ u.1 (Fin.last C)) (fun u ↦ u.1 (Fin.last C))

variable {F}

private theorem rightChainFactor_eq_zero {C : ℕ} (a : F.CyclicActiveSector → ℝ)
    {u v : (Fin (C + 1) → Σ k : Fin F.sectorCount, Fin (F.rightDim k)) ×
      (Fin C → Σ k : Fin F.sectorCount, Fin (F.leftDim k))}
    (h : (u.1 0).1 ≠ (v.1 0).1) : F.rightChainFactor C a u v = 0 := by
  cases C with
  | zero => exact mul_eq_zero_of_right _ (rightBoundarySum_eq_zero a h)
  | succ C =>
      refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (C + 1))) ?_) _
      exact edgeSum_eq_zero fun h' ↦ (h h').elim

end Cut

/-- An injective tensor with zero correlation length and a physical-sector factorization with
positive neighboring operators has a quantum-Markov decomposition at every one-site cut of its
marginals.

The entries of the marginal are products over the edges of the open chain, so those of a block at
the middle site are a product of a left and a right factor. Both are positive by the Schur product
theorem.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1606--1617. -/
theorem exists_hayashiMarkovDecomposition_cyclicActiveCut_of_isSourceZCL
    (F : PhysicalSectorFactorization K)
    (hK : Kraus.IsInjective K)
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef)
    (hZCL : IsSourceZCL K) (A C : ℕ) :
    let ρ_ABC :=
      (F.sectorCoordinateTensor.reducedBlockState
        (A + C + 2) (A + 1 + C) (by omega)).submatrix
          (tripartiteSplitEquiv
            (Fintype.card F.SectorSiteIndex) A 1 C).symm
          (tripartiteSplitEquiv
            (Fintype.card F.SectorSiteIndex) A 1 C).symm
    Nonempty (HayashiMarkovDecomposition ρ_ABC) := by
  classical
  intro ρ_ABC
  have : NeZero D := ⟨hZCL.bondDim_ne_zero⟩
  obtain ⟨a, b, c, ha, hb, hc, hstate⟩ := F.exists_reducedBlockState_apply hK hpos hZCL (A + C)
  have htraceShort := (F.trace_mpo_sectorCoordinateTensor_pos_of_isSourceZCL hpos hZCL
    (show 0 < A + C + 2 by omega)).ne'
  let σ := tripartiteSplitEquiv (Fintype.card F.SectorSiteIndex) A 1 C
  let e : Fin (Fintype.card F.SectorSiteIndex ^ 1) ≃
      Σ j : Fin F.sectorCount, Fin (F.leftDim j) × Fin (F.rightDim j) :=
    (finFunctionFinEquiv.symm.trans (Equiv.funUnique (Fin 1) _)).trans F.sectorFinEquiv
  let uL (p : Fin (Fintype.card F.SectorSiteIndex ^ A))
      (s : Σ k : Fin F.sectorCount, Fin (F.leftDim k)) :
      (Fin (A + 1) → Σ k : Fin F.sectorCount, Fin (F.leftDim k)) ×
        (Fin A → Σ k : Fin F.sectorCount, Fin (F.rightDim k)) :=
    (Fin.snoc (α := fun _ ↦ Σ k : Fin F.sectorCount, Fin (F.leftDim k))
      (fun i ↦ F.leftIndex (finFunctionFinEquiv.symm p i)) s,
      fun i ↦ F.rightIndex (finFunctionFinEquiv.symm p i))
  let uR (s : Σ k : Fin F.sectorCount, Fin (F.rightDim k))
      (q : Fin (Fintype.card F.SectorSiteIndex ^ C)) :
      (Fin (C + 1) → Σ k : Fin F.sectorCount, Fin (F.rightDim k)) ×
        (Fin C → Σ k : Fin F.sectorCount, Fin (F.leftDim k)) :=
    (Fin.cons (α := fun _ ↦ Σ k : Fin F.sectorCount, Fin (F.rightDim k)) s
      (fun i ↦ F.rightIndex (finFunctionFinEquiv.symm q i)),
      fun i ↦ F.leftIndex (finFunctionFinEquiv.symm q i))
  have hentry (p p' q q' s s') : ρ_ABC (p, e.symm s, q) (p', e.symm s', q') =
      c * F.leftChainFactor A b (uL p ⟨s.1, s.2.1⟩) (uL p' ⟨s'.1, s'.2.1⟩) *
        F.rightChainFactor C a (uR ⟨s.1, s.2.2⟩ q) (uR ⟨s'.1, s'.2.2⟩ q') := by
    let x (p q) (s : Σ j : Fin F.sectorCount, Fin (F.leftDim j) × Fin (F.rightDim j)) :
        Fin (A + C + 1) → Fin (Fintype.card F.SectorSiteIndex) :=
      σ.symm (p, e.symm s, q) ∘ Fin.cast (by omega)
    have hxA (p q s) (i : Fin A) : x p q s ⟨i, by omega⟩ = finFunctionFinEquiv.symm p i := by
      have : Fin.cast (show A + C + 1 = A + 1 + C by omega) ⟨i, by omega⟩ =
        Fin.castAdd C (Fin.castAdd 1 i) := rfl
      simp only [x, Function.comp_apply, this]
      simp [σ, tripartiteSplitEquiv, MPOTensor.blockSplitEquiv,
        finSumFinEquiv_symm_apply_castAdd, Equiv.sumArrowEquivProdArrow_symm_apply_inl]
    have hxB (p q s) : x p q s ⟨A, by omega⟩ = F.sectorFinEquiv.symm s := by
      have : Fin.cast (show A + C + 1 = A + 1 + C by omega) ⟨A, by omega⟩ =
        Fin.castAdd C (Fin.natAdd A 0) := rfl
      simp only [x, Function.comp_apply, this]
      simp [σ, e, tripartiteSplitEquiv, MPOTensor.blockSplitEquiv,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr]
    have hxC (p q s) (i : Fin C) :
        x p q s ⟨A + (i + 1), by omega⟩ = finFunctionFinEquiv.symm q i := by
      have : Fin.cast (show A + C + 1 = A + 1 + C by omega) ⟨A + (i + 1), by omega⟩ =
          Fin.natAdd (A + 1) i := by
        ext
        simp
        omega
      simp only [x, Function.comp_apply, this]
      simp [σ, tripartiteSplitEquiv, MPOTensor.blockSplitEquiv,
        finSumFinEquiv_symm_apply_natAdd, Equiv.sumArrowEquivProdArrow_symm_apply_inr]
    have hleft (p q s) (i : Fin (A + 1)) :
        F.leftIndex (x p q s ⟨i, by omega⟩) = (uL p ⟨s.1, s.2.1⟩).1 i := by
      cases i using Fin.lastCases with
      | last => exact (congrArg F.leftIndex (hxB p q s)).trans (by simp [uL, leftIndex_symm])
      | cast i => simpa [uL] using congrArg F.leftIndex (hxA p q s i)
    have hright (p q s) (i : Fin (C + 1)) :
        F.rightIndex (x p q s ⟨A + i, by omega⟩) = (uR ⟨s.1, s.2.2⟩ q).1 i := by
      cases i using Fin.cases with
      | zero => exact (congrArg F.rightIndex (hxB p q s)).trans (by simp [uR, rightIndex_symm])
      | succ i => simpa [uR] using congrArg F.rightIndex (hxC p q s i)
    have hcast := reducedBlockState_cast F.sectorCoordinateTensor
      (N := A + C + 2) (k := A + C + 1) (k' := A + 1 + C)
      (h := show A + 1 + C = A + C + 1 by omega) (hk := by omega) (x p q s) (x p' q' s')
    refine (hcast.symm.trans (hstate _ _)).trans ?_
    rw [Fin.prod_univ_add]
    have h0 (p q s) : F.leftIndex (x p q s 0) = (uL p ⟨s.1, s.2.1⟩).1 0 := hleft p q s 0
    have hlast (p q s) : F.rightIndex (x p q s (Fin.last (A + C))) =
        (uR ⟨s.1, s.2.2⟩ q).1 (Fin.last C) := hright p q s (Fin.last C)
    have h1 (p q s) (i : Fin A) : F.rightIndex (x p q s (Fin.castAdd C i).castSucc) =
        (uL p ⟨s.1, s.2.1⟩).2 i := congrArg F.rightIndex (hxA p q s i)
    have h2 (p q s) (i : Fin A) : F.leftIndex (x p q s (Fin.castAdd C i).succ) =
        (uL p ⟨s.1, s.2.1⟩).1 i.succ := hleft p q s i.succ
    have h3 (p q s) (i : Fin C) : F.rightIndex (x p q s (Fin.natAdd A i).castSucc) =
        (uR ⟨s.1, s.2.2⟩ q).1 i.castSucc := hright p q s i.castSucc
    have h4 (p q s) (i : Fin C) : F.leftIndex (x p q s (Fin.natAdd A i).succ) =
        (uR ⟨s.1, s.2.2⟩ q).2 i := congrArg F.leftIndex (hxC p q s i)
    simp only [h0, hlast, h1, h2, h3, h4, leftChainFactor, rightChainFactor,
      Matrix.hadamard_apply, Matrix.submatrix_apply, Matrix.of_apply]
    ring
  refine nonempty_hayashiMarkovDecomposition_of_blocks ρ_ABC ?_ F.leftDim_pos F.rightDim_pos e
    (fun j ↦ (c • F.leftChainFactor A b).submatrix (fun u ↦ uL u.1 ⟨j, u.2⟩)
      fun u ↦ uL u.1 ⟨j, u.2⟩)
    (fun j ↦ (F.rightChainFactor C a).submatrix (fun u ↦ uR ⟨j, u.1⟩ u.2)
      fun u ↦ uR ⟨j, u.1⟩ u.2) (fun j ↦ ?_) (fun j ↦ ?_) ?_ ?_
  · exact (Matrix.trace_reindex σ _).trans
      (MPOTensor.reducedBlockState_trace F.sectorCoordinateTensor
        (A + C + 2) (A + 1 + C) (by omega) htraceShort)
  · exact ((((leftBoundarySum_posSemidef hpos hb).submatrix _).hadamard
      (posSemidef_prod_apply _ _ fun i ↦ (edgeSum_posSemidef hpos).submatrix _)).smul
        hc).submatrix _
  · exact ((posSemidef_prod_apply _ _ fun i ↦ (edgeSum_posSemidef hpos).submatrix _).hadamard
      ((rightBoundarySum_posSemidef hpos ha).submatrix _)).submatrix _
  · intro p p' q q' j l l' r r'
    exact hentry _ _ _ _ _ _
  · intro p p' q q' j j' x x' hj
    rw [hentry, rightChainFactor_eq_zero a (by simpa [uR] using hj), mul_zero]

/-- A positive physical-sector factorization with source zero correlation
length saturates the area law.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1597--1619.

**Scope restriction (physical-sector factorization):** The theorem assumes the
physical-sector factorization and positivity of its neighboring operators.
It is therefore a conditional explicit-factorization result, rather than the
source proposition by itself. The source-faithful implication from a
translation-invariant commuting bond is
`CommutingForm.isSAL_of_isSourceZCL`; see
`docs/paper-gaps/cpsv16_commuting_form_to_sal.tex`. -/
theorem isSAL_of_isSourceZCL (F : PhysicalSectorFactorization K)
    (hK : Kraus.IsInjective K)
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef)
    (hZCL : IsSourceZCL K) : IsSAL K := by
  have : NeZero D := ⟨hZCL.bondDim_ne_zero⟩
  have hMpdo : IsMPDO F.sectorCoordinateTensor := by
    intro N hN
    let : NeZero N := ⟨ne_of_gt hN⟩
    exact F.mpo_sectorCoordinateTensor_posSemidef hpos
  have htrace : ∀ N, 0 < N → Matrix.trace
      (mpo F.sectorCoordinateTensor N) ≠ 0 := by
    intro N hN
    exact ne_of_gt
      (F.trace_mpo_sectorCoordinateTensor_pos_of_isSourceZCL hpos hZCL hN)
  have hCoordinateSAL : IsSAL F.sectorCoordinateTensor := by
    apply isSAL_of_quantumMarkovDecomposition_tripartite_m
      F.sectorCoordinateTensor hMpdo htrace
    intro N m hm1 hmN
    dsimp only
    have hlength : (m - 1) + (N - m - 1) + 2 = N := by omega
    convert
      F.exists_hayashiMarkovDecomposition_cyclicActiveCut_of_isSourceZCL
        hK hpos hZCL (m - 1) (N - m - 1) using 1
    congr 1
    ext x y
    simp only [Matrix.submatrix_apply, hlength]
  apply isSAL_of_changePhysicalBasis_isSAL_of_isometry
    F.physicalCoordinateMatrix F.physicalCoordinateMatrix_isometry K
  rw [← F.sectorCoordinateTensor_eq_changePhysicalBasis]
  exact hCoordinateSAL

end MPOTensor.PhysicalSectorFactorization

namespace MPOTensor.CommutingForm

variable {d D : ℕ} {K : MPOTensor d D}

/-- An injective tensor with a fixed translation-invariant positive commuting-bond presentation and
source zero correlation length saturates the area law.

The operators of `K` are positive by the commuting form itself, so no separate positivity hypothesis
is needed.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1597--1619.

**Local fix (cyclic-active two-step coefficient):** The argument at source
lines 1613--1616 uses an invalid one-step inference that the neighboring trace
matrix has rank one. This proof instead uses the positive rank-one
factorization of the cyclic-active two-step coefficient. See
`docs/paper-gaps/cpsv16_commuting_form_to_sal.tex`. -/
theorem isSAL_of_isSourceZCL
    (hK : Kraus.IsInjective K) (data : CommutingForm K) (hZCL : IsSourceZCL K) :
    IsSAL K :=
  let ⟨F, hF⟩ := data.exists_posSemidef_physicalSectorFactorization hK
  F.isSAL_of_isSourceZCL hK hF hZCL

end MPOTensor.CommutingForm

namespace MPOTensor

variable {d D : ℕ}

/-- For an injective tensor with source zero correlation length, saturation of
the area law is equivalent to the commuting form: one positive two-site bond
with commuting translates whose product is proportional to the operator at every
chain length.

Source: arXiv:1606.00608, Appendix C.2, line 1567 (the announced equivalence),
Proposition C.8 (`3to4`), lines 1569--1594, and Proposition `4to2`, lines
1597--1619. The local fixes of the two directions are recorded in
`docs/paper-gaps/cpsv16_commuting_form_to_sal.tex`. -/
theorem isSAL_iff_nonempty_commutingForm (K : MPOTensor d D)
    (hK : Kraus.IsInjective K) (hZCL : IsSourceZCL K) :
    IsSAL K ↔ Nonempty (CommutingForm K) :=
  ⟨nonempty_commutingForm_of_isSAL K hK, fun ⟨data⟩ ↦
    data.isSAL_of_isSourceZCL hK hZCL⟩

end MPOTensor

