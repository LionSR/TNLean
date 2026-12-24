/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.FinSumPermutation
public import QICLean.Channel.KrausMap.SupportCompletion
public import QICLean.Kraus.Transfer
public import TNLean.MPS.Operator.DensityOperator.PureAreaLaw
public import TNLean.MPS.Operator.DensityOperator.RFPViaTS
public import TNLean.MPS.Transfer.RenormalizationFixedPoint.Defs
public import TNLean.MPS.Transfer.ObservableTransfer

/-!
# Renormalization fixed points saturate the area law

For a pure-state renormalization fixed point the transfer map is idempotent, so
its powers collapse, 𝔼^L = 𝔼 for L ≥ 1. The operator-Schmidt Gram matrices
of a block are therefore block-size independent, hence the block entropy is
constant: the area law is saturated.

The result below strengthens arXiv:1606.00608, Proposition ZCLandSALpure,
lines 606--608: the cited proposition assumes canonical form, while the proof
uses only idempotence of the transfer map.

This file also identifies Definition 4.1 of arXiv:1606.00608 on the doubled
tensor of a pure MPS with the pure-state transfer-idempotence condition
(`MPSTensor.doubledTensor_isRFPViaTS_iff_isTransferIdempotent`, lines 675--687).
-/

@[expose] public section

open scoped Matrix BigOperators
open Matrix

namespace MPSTensor

variable {d D : ℕ}

/-- The operator-Schmidt **left factor** of an L-spin block: the
(d^L) × D² matrix whose row u records the bond-indexed entries of the word
product A^u. It is the left factor in the wavefunction-matrix factorization
used by `schmidtMat_eq_mul`. -/
noncomputable def schmidtLeft (A : MPSTensor d D) (L : ℕ) :
    Matrix (Fin L → Fin d) (Fin D × Fin D) ℂ :=
  Matrix.of (fun u p => (Kraus.evalWord A (List.ofFn u)) p.1 p.2)

/-- **Left Gram = transfer-map power on a matrix unit.** The D² × D² Gram matrix
of the operator-Schmidt left factor collects the same length-L word sum as the
L-fold transfer map evaluated on the matrix unit e_{b₂,a₂}. -/
theorem schmidtLeft_gram_apply (A : MPSTensor d D) (L : ℕ) (a b : Fin D × Fin D) :
    ((schmidtLeft A L)ᴴ * schmidtLeft A L) a b
      = ((Kraus.mapLM A ^ L) (Matrix.single b.2 a.2 1)) b.1 a.1 := by
  rw [Matrix.mul_apply, Kraus.mapLM_pow_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, schmidtLeft, Matrix.of_apply,
    Matrix.single_apply, RCLike.star_def, mul_ite, mul_one, mul_zero, ite_and, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- **The left Gram is block-size independent for a renormalization fixed point.**
Idempotence of the transfer map collapses its positive powers, so the
operator-Schmidt left Gram of an L-block agrees with the single-site one for
every L ≥ 1. This is the algebraic core of area-law saturation. -/
theorem schmidtLeft_gram_eq_of_isTransferIdempotent
    (A : MPSTensor d D) (hRFP : IsTransferIdempotent A)
    {L : ℕ} (hL : 1 ≤ L) :
    (schmidtLeft A L)ᴴ * schmidtLeft A L = (schmidtLeft A 1)ᴴ * schmidtLeft A 1 := by
  have hIdem : IsIdempotentElem (Kraus.mapLM A) := hRFP
  ext a b
  rw [schmidtLeft_gram_apply, schmidtLeft_gram_apply,
    hIdem.pow_eq (by omega : L ≠ 0), pow_one]

/-- The operator-Schmidt **right factor** of an M-spin complement block: the
D² × (d^M) matrix recording the bond-indexed entries of A^w with the two
bonds swapped, as in the wavefunction factorization `schmidtMat_eq_mul`. -/
noncomputable def schmidtRight (A : MPSTensor d D) (M : ℕ) :
    Matrix (Fin D × Fin D) (Fin M → Fin d) ℂ :=
  Matrix.of (fun p w => (Kraus.evalWord A (List.ofFn w)) p.2 p.1)

/-- **Right Gram = transfer-map power on a matrix unit** (complement analogue of
`schmidtLeft_gram_apply`). -/
theorem schmidtRight_gram_apply (A : MPSTensor d D) (M : ℕ) (p q : Fin D × Fin D) :
    (schmidtRight A M * (schmidtRight A M)ᴴ) p q
      = ((Kraus.mapLM A ^ M) (Matrix.single p.1 q.1 1)) p.2 q.2 := by
  rw [Matrix.mul_apply, Kraus.mapLM_pow_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, schmidtRight, Matrix.of_apply,
    Matrix.single_apply, RCLike.star_def, mul_ite, mul_one, mul_zero, ite_and, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The right Gram is block-size independent for a renormalization fixed point.**
This is the complement analogue of the left-Gram collapse theorem. -/
theorem schmidtRight_gram_eq_of_isTransferIdempotent
    (A : MPSTensor d D) (hRFP : IsTransferIdempotent A)
    {M : ℕ} (hM : 1 ≤ M) :
    schmidtRight A M * (schmidtRight A M)ᴴ = schmidtRight A 1 * (schmidtRight A 1)ᴴ := by
  have hIdem : IsIdempotentElem (Kraus.mapLM A) := hRFP
  ext p q
  rw [schmidtRight_gram_apply, schmidtRight_gram_apply,
    hIdem.pow_eq (by omega : M ≠ 0), pow_one]

/-- The wavefunction matrix factors through the D × D bond pair: this is the
operator-Schmidt factorization of `schmidtMat_eq_mul`,
phrased with the named left and right factors. -/
theorem schmidtMat_eq_schmidtLeft_mul_schmidtRight (A : MPSTensor d D) (N L : ℕ) (hL : L ≤ N) :
    schmidtMat A N L hL = schmidtLeft A L * schmidtRight A (N - L) :=
  schmidtMat_eq_mul A N L hL

/-- **The block entropy is the entropy of the bond environment.** The pure block
entropy S_L equals the negMulLog ∘ Re charpoly-root sum of the D²×D²
*environment matrix* c · (R Rᴴ)(Lᴴ L), where R is the right Schmidt factor for
N - L sites, L is the left Schmidt factor for L sites, and c = (tr σ^{(N)})⁻¹.
Cyclicity of the spectrum (`charpoly_roots_negMulLog_re_mul_comm`) moves the
d^L-dimensional reduced state onto this bond-indexed core. -/
theorem pureBlockEntropy_eq_env_charpoly (A : MPSTensor d D) (N L : ℕ) (hL : L ≤ N) :
    pureBlockEntropy A N L hL
      = (((Matrix.trace (pureState A N))⁻¹ •
            ((schmidtRight A (N - L) * (schmidtRight A (N - L))ᴴ)
              * ((schmidtLeft A L)ᴴ * schmidtLeft A L))).charpoly.roots.map
          (fun z : ℂ => Real.negMulLog z.re)).sum := by
  have hρ : reducedPureBlockState A N L hL
      = ((Matrix.trace (pureState A N))⁻¹ • schmidtLeft A L)
        * (schmidtRight A (N - L) * (schmidtRight A (N - L))ᴴ * (schmidtLeft A L)ᴴ) := by
    rw [reducedPureBlockState_eq_gram, schmidtMat_eq_schmidtLeft_mul_schmidtRight A N L hL,
      Matrix.conjTranspose_mul, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_assoc]
  have hcyc : (schmidtRight A (N - L) * (schmidtRight A (N - L))ᴴ * (schmidtLeft A L)ᴴ)
        * ((Matrix.trace (pureState A N))⁻¹ • schmidtLeft A L)
      = (Matrix.trace (pureState A N))⁻¹ •
          ((schmidtRight A (N - L) * (schmidtRight A (N - L))ᴴ)
            * ((schmidtLeft A L)ᴴ * schmidtLeft A L)) := by
    rw [Matrix.mul_smul]
    congr 1
    simp only [Matrix.mul_assoc]
  rw [pureBlockEntropy, vonNeumannEntropy_eq_charpoly_roots, hρ,
    charpoly_roots_negMulLog_re_mul_comm, hcyc]

/-- **A renormalization fixed point saturates the area law.** For a pure-state
renormalization fixed point the operator-Schmidt Gram matrices collapse to their
single-site values, so the D²×D² bond-environment matrix governing the block
spectrum is block-size independent. The block entropy is therefore constant in
the block size: the area law is saturated.

Source: arXiv:1606.00608, Proposition ZCLandSALpure, lines 606--608. The
cited proposition assumes canonical form; this statement proves the same
implication from transfer-map idempotence alone, so the source proposition
follows as a special case. -/
theorem isSAL_of_isTransferIdempotent
    (A : MPSTensor d D) (hRFP : IsTransferIdempotent A) : IsSAL A := by
  intro N L hL1 hLlt
  rw [pureBlockEntropy_eq_env_charpoly, pureBlockEntropy_eq_env_charpoly,
    schmidtRight_gram_eq_of_isTransferIdempotent A hRFP (show 1 ≤ N - L by omega),
    schmidtLeft_gram_eq_of_isTransferIdempotent A hRFP hL1,
    schmidtRight_gram_eq_of_isTransferIdempotent A hRFP (show 1 ≤ N - (L + 1) by omega),
    schmidtLeft_gram_eq_of_isTransferIdempotent A hRFP (show 1 ≤ L + 1 by omega)]

/-- **A renormalization fixed point has a constant block-entropy chain.**
A renormalization fixed point saturates the area law, and for an
area-law-saturating tensor the block entropy is independent of the block size.
Hence every pair of block entropies with 1 ≤ L, L' ≤ ⌊N/2⌋ coincides, giving the
constant chain S₁ = S₂ = ⋯ = S_{⌊N/2⌋}. This is the explicit constant-entropy
form of the area-law saturation (arXiv:1606.00608, Definition 3.13, line 600). -/
theorem pureBlockEntropy_eq_of_isTransferIdempotent
    (A : MPSTensor d D) (hRFP : IsTransferIdempotent A)
    {N L L' : ℕ} (hL1 : 1 ≤ L) (hLN : L ≤ N / 2) (hL'1 : 1 ≤ L') (hL'N : L' ≤ N / 2) :
    pureBlockEntropy A N L (hLN.trans (Nat.div_le_self N 2)) =
      pureBlockEntropy A N L' (hL'N.trans (Nat.div_le_self N 2)) :=
  pureBlockEntropy_eq_of_isSAL A (isSAL_of_isTransferIdempotent A hRFP) hL1 hLN hL'1 hL'N

end MPSTensor

section

open scoped Matrix BigOperators ComplexOrder Kronecker
open Matrix MPOTensor

namespace MPSTensor

variable {d D : ℕ}

private theorem physTraceTransfer_doubledTensor (A : MPSTensor d D) :
    Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
        (physTraceTransfer (doubledTensor A)) =
      Matrix.reindex (Equiv.prodComm (Fin D) (Fin D))
        (Equiv.prodComm (Fin D) (Fin D)) (transferMatrix (Kraus.mapLM A)) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [physTraceTransfer, doubledTensor, transferMatrix_apply, Kraus.transferMap_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, RCLike.star_def, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [hbk.symm]
    · simp
  · intro b _ hbl
    have hsum : (∑ c, if k = c ∧ l = b then A x i c else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      simp [hbl.symm]
    rw [hsum, zero_mul]
  · simp

private theorem doubledTensor_mul_eq_of_blocking_isometry
    (A : MPSTensor d D) (V : Matrix (Fin d × Fin d) (Fin d) ℂ)
    (hprod : ∀ i₁ i₂ : Fin d,
      A i₁ * A i₂ = ∑ j : Fin d, V (i₁, i₂) j • A j)
    (i₁ i₂ j₁ j₂ : Fin d) :
    doubledTensor A (i₁, j₁) * doubledTensor A (i₂, j₂) =
      ∑ a : Fin d, ∑ b : Fin d,
        (V (i₁, i₂) a * star (V (j₁, j₂) b)) • doubledTensor A (a, b) := by
  rw [doubledTensor, doubledTensor,
    Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm,
    ← Matrix.mul_kronecker_mul]
  rw [hprod i₁ i₂]
  have hstar :
      (A j₁).map (starRingEnd ℂ) * (A j₂).map (starRingEnd ℂ) =
        (∑ b : Fin d, V (j₁, j₂) b • A b).map (starRingEnd ℂ) := by
    calc
      (A j₁).map (starRingEnd ℂ) * (A j₂).map (starRingEnd ℂ) =
          (A j₁ * A j₂).map (starRingEnd ℂ) :=
        ((starRingEnd ℂ).mapMatrix.map_mul _ _).symm
      _ = _ := congrArg (Matrix.map · (starRingEnd ℂ)) (hprod j₁ j₂)
  rw [hstar]
  have hmapEntry (r c : Fin D) :
      (starRingEnd ℂ) (∑ b : Fin d, V (j₁, j₂) b • A b r c) =
        ∑ b : Fin d, star (V (j₁, j₂) b) * star (A b r c) := by
    simp [map_sum, map_mul, RCLike.star_def]
  ext r c
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, doubledTensor]
  rw [hmapEntry, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp [mul_comm, mul_left_comm, mul_assoc]

private theorem singleKrausMap_physClose1_doubledTensor
    (A : MPSTensor d D) (V : Matrix (Fin d × Fin d) (Fin d) ℂ)
    (hprod : ∀ i₁ i₂ : Fin d,
      A i₁ * A i₂ = ∑ j : Fin d, V (i₁, i₂) j • A j)
    (X : Matrix (Fin (D * D)) (Fin (D * D)) ℂ) :
    singleKrausMap V (physClose1 (doubledTensor A) X) =
      physClose2 (doubledTensor A) X := by
  ext p q
  rw [singleKrausMap_apply, physClose2_apply,
    doubledTensor_mul_eq_of_blocking_isometry A V hprod]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul,
    Matrix.trace_smul, physClose1_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr₂ fun a _ b _ ↦ ?_
  ring

private theorem doubledTensor_isRFPViaTS_of_kraus_isometry
    (A : MPSTensor d D)
    (h : ∃ V : Matrix (Fin d × Fin d) (Fin d) ℂ,
      V.conjTranspose * V = 1 ∧
      ∀ i₁ i₂ : Fin d, A i₁ * A i₂ = ∑ j : Fin d, V (i₁, i₂) j • A j) :
    IsRFPViaTS (doubledTensor A) := by
  obtain ⟨V, hV, hprod⟩ := h
  by_cases hd : d = 0
  · subst d
    let S : Matrix (Fin 0 × Fin 0) (Fin 0 × Fin 0) ℂ →ₗ[ℂ]
        Matrix (Fin 0) (Fin 0) ℂ := 0
    let T : Matrix (Fin 0) (Fin 0) ℂ →ₗ[ℂ]
        Matrix (Fin 0 × Fin 0) (Fin 0 × Fin 0) ℂ := 0
    have hS : IsChannel S :=
      ⟨⟨0, fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _⟩, fun _ ↦ by simp [Matrix.trace]⟩
    have hT : IsChannel T :=
      ⟨⟨0, fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _⟩, fun _ ↦ by simp [Matrix.trace]⟩
    exact ⟨S, T, hS, hT, fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ Subsingleton.elim _ _⟩
  · let : NeZero d := ⟨hd⟩
    let P : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := V * Vᴴ
    let S := Matrix.supportCompletion (singleKrausMap Vᴴ) P
      (Matrix.faithfulDensity (Fin d))
    let T := singleKrausMap V
    have hPherm : P.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self V
    have hPidem : P * P = P := by
      change (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ
      calc
        (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by
          simp only [Matrix.mul_assoc]
        _ = V * Vᴴ := by rw [hV, Matrix.mul_one]
    have hEtrace : ∀ X, Matrix.trace (singleKrausMap Vᴴ X) =
        Matrix.trace (P * X) := by
      intro X
      simp only [singleKrausMap_apply, Matrix.conjTranspose_conjTranspose, P]
      exact Matrix.trace_mul_cycle Vᴴ X V
    have hS : IsChannel S :=
      Matrix.supportCompletion_isChannel
        (singleKrausMap Vᴴ) P (Matrix.faithfulDensity (Fin d))
        (singleKrausMap_isCPMap Vᴴ) hPherm hPidem hEtrace
        (Matrix.faithfulDensity_posDef (Fin d)).posSemidef
        (Matrix.faithfulDensity_trace (Fin d))
    have hT : IsChannel T := singleKrausMap_isChannel V hV
    refine ⟨S, T, hS, hT, ?_, ?_⟩
    · intro X
      rw [← singleKrausMap_physClose1_doubledTensor A V hprod X]
      let Y := physClose1 (doubledTensor A) X
      have hsupported : P * T Y * P = T Y := by
        change (V * Vᴴ) * (V * Y * Vᴴ) * (V * Vᴴ) = V * Y * Vᴴ
        calc
          (V * Vᴴ) * (V * Y * Vᴴ) * (V * Vᴴ) =
              V * (Vᴴ * V) * Y * (Vᴴ * V) * Vᴴ := by
            simp only [Matrix.mul_assoc]
          _ = V * Y * Vᴴ := by rw [hV]; simp
      change Matrix.supportCompletion (singleKrausMap Vᴴ) P
          (Matrix.faithfulDensity (Fin d)) (T Y) = Y
      rw [Matrix.supportCompletion_apply_of_supported
        (singleKrausMap Vᴴ) P (Matrix.faithfulDensity (Fin d)) _
        hPherm hPidem hsupported]
      dsimp only [T]
      simp only [singleKrausMap_apply, Matrix.conjTranspose_conjTranspose]
      calc
        Vᴴ * (V * Y * Vᴴ) * V = (Vᴴ * V) * Y * (Vᴴ * V) := by
          simp only [Matrix.mul_assoc]
        _ = Y := by rw [hV]; simp
    · exact singleKrausMap_physClose1_doubledTensor A V hprod

private theorem isTransferIdempotent_of_doubledTensor_isRFPViaTS
    (A : MPSTensor d D) (h : IsRFPViaTS (doubledTensor A)) :
    IsTransferIdempotent A := by
  have hphys := physTraceTransfer_sq_of_isRFPViaTS (doubledTensor A) h
  have hreindex := congrArg
    (Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv.symm) hphys
  rw [map_mul] at hreindex
  change
    Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
          (physTraceTransfer (doubledTensor A)) *
        Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
          (physTraceTransfer (doubledTensor A)) =
      Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
        (physTraceTransfer (doubledTensor A)) at hreindex
  rw [physTraceTransfer_doubledTensor] at hreindex
  have htransfer : transferMatrix (Kraus.mapLM A) * transferMatrix (Kraus.mapLM A) =
      transferMatrix (Kraus.mapLM A) := by
    apply (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodComm (Fin D) (Fin D))).injective
    rw [map_mul]
    exact hreindex
  apply transferMatrix_injective
  rw [Module.End.mul_eq_comp, transferMatrix_comp]
  exact htransfer

/-- On a doubled pure-state tensor, the physical-channel renormalization
fixed-point condition of Definition 4.1 is equivalent to idempotence of the
pure MPS transfer map.

Let \(V : \mathbb C^d \to \mathbb C^{d^2}\) be the physical blocking
isometry. The refinement channel has the source orientation
\(\mathcal T(X) = V X V^\dagger\). When \(d > 0\), the coarse-graining
channel is \(Y \mapsto V^\dagger Y V\) on the active projection
\(P = V V^\dagger\); outside this projection, the complementary trace is
mapped to a fixed density matrix. On tensor-generated closures this channel
agrees with the source formula
\(\mathcal S(Y) = \operatorname{tr}_2(U^\dagger Y U)\), where the isometry is
extended to a unitary and a pure ancilla is adjoined. When \(d = 0\), both
matrix spaces are trivial and the unique zero maps give the two channels.

For the converse, trace preservation of \(\mathcal T\) makes the
physical-trace transfer of the tensor `doubledTensor` associated with \(A\)
idempotent. After simultaneous reindexing, this matrix is the transfer matrix
of the map `transferMap` associated with \(A\). This
argument does not concern `MPSTensor.IsTransferIdempotent` or `MPOTensor.IsSourceZCL`.

Source: arXiv:1606.00608, pure-state specialization at line 668, labels
*Def-equiv-pure* and *T-and-S-mixed-equiv-pure*, lines 675--687, and the
trace-preservation argument in Appendix C, lines 1333--1340. -/
theorem doubledTensor_isRFPViaTS_iff_isTransferIdempotent (A : MPSTensor d D) :
    IsRFPViaTS (doubledTensor A) ↔ IsTransferIdempotent A := by
  constructor
  · exact isTransferIdempotent_of_doubledTensor_isRFPViaTS A
  · intro h
    apply doubledTensor_isRFPViaTS_of_kraus_isometry A
    exact (isTransferIdempotent_iff_kraus_isometry A).mp h

end MPSTensor

end
