/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.IdentityPlusZString.BinaryConfigurationSign
public import TNLean.MPS.Operator.DensityOperator.RFPViaTS
public import TNLean.MPS.CanonicalForm.Definitions
public import TNLean.MPS.Operator.DensityOperator.AreaLaw
public import QICLean.Algebra.SpinCover.Basic
import QICLean.Analysis.Real.ComplexSqrt
import TNLean.MPS.Examples.IdentityPlusZString.MaximallyMixedMarginals
import TNLean.MPS.CanonicalForm.PhysicalReindex
import QICLean.Kraus.Transfer
import QICLean.Algebra.Combinatorics.FinSum
import TNLean.MPS.CanonicalForm.BondOne

/-!
# A tensor-changing renormalization flow outside the fixed-scale condition

Kato's example at parameter $p=1/2$, after conjugating each physical site by
the Hadamard matrix, has only two nonzero physical letters:
\[
  K^{00}=\operatorname{diag}(1/2,1/4),\qquad
  K^{11}=\operatorname{diag}(1/2,-1/4).
\]
It generates the positive, trace-one family
\[
  \rho_N=2^{-N}I+4^{-N}Z^{\otimes N}.
\]
Its physical-trace transfer is the projection $\operatorname{diag}(1,0)$.

The exact renormalization in Kato's construction changes the tensor along the
flow.  The last theorem below concerns instead the fixed tensor and the two
intertwining channels in Definition 4.1 of arXiv:1606.00608.  For the virtual
boundary $X=\operatorname{diag}(2,8)$, the two-site physical closure is positive
semidefinite, whereas the one-site closure is $\operatorname{diag}(3,-1)$.
A completely positive coarse-graining map cannot send the former to the latter.

## Main results

* `mpo_tensor_eq_diagonal`: the exact closed MPO at every positive length.
* `tensor_isMPDO`: positivity of the complete positive-length family.
* `trace_mpo_tensor`: unit trace at every positive length.
* `physTraceTransfer_tensor`: the physical-trace transfer is
  $\operatorname{diag}(1,0)$ and is idempotent.
* `tensor_not_isRFPViaTS`: no fixed-scale channels satisfy the two
  intertwining identities of Definition 4.1.
* `tensor_isCanonicalForm`: the tensor, on the pair alphabet,
  is in literal CPSV canonical form (arXiv:1606.00608, eq. `II_CF1`).
* `tensor_isSAL`: the tensor saturates the area law (Definition 4.6).
* `exists_isCanonicalForm_isMPDO_idempotent_isSAL_not_isRFPViaTS`:
  the tensor simultaneously exhibits CPSV canonical form, MPDO positivity,
  idempotent physical-trace transfer, saturation of the area law, and absence of
  fixed-scale renormalization.

## References

* K. Kato, *Exact renormalization group flow for matrix product density
  operators*, arXiv:2410.22696, lines 709--838, especially lines 712--721.
* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608, Definition 4.1,
  lines 645--659.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

namespace MPOTensor.KatoDeformedRFPObstruction

/-- Kato's $p=1/2$ tensor after a physical Hadamard conjugation.

Thus $K^{00}=\operatorname{diag}(1/2,1/4)$,
$K^{11}=\operatorname{diag}(1/2,-1/4)$, and the two off-diagonal physical
letters vanish.  The physical conjugation turns the source tensor
$\operatorname{diag}(I/2,X/4)$ into $\operatorname{diag}(I/2,Z/4)$.

Source: arXiv:2410.22696, lines 712--721. -/
noncomputable def tensor : MPOTensor 2 2 :=
  fun (i, j) => if i = j then
    Matrix.diagonal ![(1 / 2 : ℂ), (1 / 4 : ℂ) * siteSign i]
  else 0

@[simp] lemma tensor_zero_zero :
    tensor (0, 0) = !![(1 / 2 : ℂ), 0; 0, (1 / 4 : ℂ)] := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [tensor, siteSign, SpinCover.pauli_two]

@[simp] lemma tensor_one_one :
    tensor (1, 1) = !![(1 / 2 : ℂ), 0; 0, -(1 / 4 : ℂ)] := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [tensor, siteSign, SpinCover.pauli_two]

@[simp] lemma tensor_zero_one : tensor (0, 1) = 0 := by
  simp [tensor]

@[simp] lemma tensor_one_zero : tensor (1, 0) = 0 := by
  simp [tensor]

/-! ### Closed operators at arbitrary length -/

private lemma prod_tensor_diagonal :
    ∀ {N : ℕ} (σ : Fin N → Fin 2),
      (List.ofFn fun k => tensor (σ k, σ k)).prod =
        Matrix.diagonal ![(1 / 2 : ℂ) ^ N,
          (1 / 4 : ℂ) ^ N * configurationSign σ] := by
  intro N
  induction N with
  | zero =>
      intro σ
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [configurationSign]
  | succ N ih =>
      intro σ
      rw [List.ofFn_succ, List.prod_cons, tensor, ite_eq_left rfl,
        ih (fun i => σ i.succ), Matrix.diagonal_mul_diagonal]
      congr 1
      ext a
      fin_cases a <;> simp [configurationSign, Fin.prod_univ_succ, pow_succ] <;> ring

/-- The exact closed MPO at every length is diagonal.  Its entry at a physical
configuration $\sigma$ is
$2^{-N}+4^{-N}\prod_k z_{\sigma_k}$, where $z_0=1$ and $z_1=-1$.

Equivalently, the operator is $2^{-N}I+4^{-N}Z^{\otimes N}$. This is the
$p=1/2$ specialization of Kato's family after physical Hadamard conjugation.

Source: arXiv:2410.22696, lines 712--721 and 822--832. -/
theorem mpo_tensor_eq_diagonal (N : ℕ) :
    mpo tensor N = Matrix.diagonal fun σ =>
      (1 / 2 : ℂ) ^ N + (1 / 4 : ℂ) ^ N * configurationSign σ := by
  ext σ τ
  by_cases hστ : σ = τ
  · subst τ
    rw [Matrix.diagonal_apply_eq, mpo_apply, mpoMatrixEntry, evalWord_ofFn,
      prod_tensor_diagonal, Matrix.trace_diagonal]
    simp [Fin.sum_univ_two]
  · rw [Matrix.diagonal_apply_ne _ hστ, mpo_apply, mpoMatrixEntry,
      evalWord_ofFn_eq_zero_of_ne tensor (by simp [tensor]) hστ, Matrix.trace_zero]

/-- Kato's $p=1/2$ tensor generates a positive semidefinite operator at every
positive chain length.

Source: arXiv:2410.22696, lines 712--721 and 822--832. -/
theorem tensor_isMPDO : IsMPDO tensor := by
  intro N _hN
  rw [mpo_tensor_eq_diagonal]
  apply Matrix.PosSemidef.diagonal
  intro σ
  rcases configurationSign_eq_one_or_neg_one σ with hsign | hsign
  · change (0 : ℂ) ≤
      (1 / 2 : ℂ) ^ N + (1 / 4 : ℂ) ^ N * configurationSign σ
    rw [hsign]
    positivity
  · change (0 : ℂ) ≤
      (1 / 2 : ℂ) ^ N + (1 / 4 : ℂ) ^ N * configurationSign σ
    rw [hsign]
    have hhalf :
        (1 / 2 : ℂ) ^ N = Complex.ofReal ((1 / 2 : ℝ) ^ N) := by
      rw [show (1 / 2 : ℂ) = Complex.ofReal (1 / 2 : ℝ) by norm_num]
      exact (Complex.ofReal_pow (1 / 2 : ℝ) N).symm
    have hquarter :
        (1 / 4 : ℂ) ^ N = Complex.ofReal ((1 / 4 : ℝ) ^ N) := by
      rw [show (1 / 4 : ℂ) = Complex.ofReal (1 / 4 : ℝ) by norm_num]
      exact (Complex.ofReal_pow (1 / 4 : ℝ) N).symm
    rw [mul_neg_one, Complex.nonneg_iff]
    constructor
    · have hpow : (1 / 4 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) N
      have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ N - (1 / 4 : ℝ) ^ N :=
        sub_nonneg.mpr hpow
      simpa only [hhalf, hquarter, Complex.add_re, Complex.neg_re,
        Complex.ofReal_re, sub_eq_add_neg] using hnonneg
    · simp only [hhalf, hquarter, Complex.add_im, Complex.neg_im,
        Complex.ofReal_im, neg_zero, add_zero]

/-! ### Physical trace and normalization -/

/-- The physical-trace transfer of the $p=1/2$ tensor is the rank-one
projection $\operatorname{diag}(1,0)$.

Source: the tensor is arXiv:2410.22696, lines 712--721; the physical-trace
transfer is the contraction in arXiv:1606.00608, Definition 4.2,
lines 735--741. -/
theorem physTraceTransfer_tensor :
    physTraceTransfer tensor = !![(1 : ℂ), 0; 0, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [physTraceTransfer, Fin.sum_univ_two]

/-- The physical-trace transfer satisfies literal idempotence.

This is the zero-correlation-length identity used by arXiv:1606.00608,
Definition 4.2, lines 735--741. -/
theorem physTraceTransfer_tensor_idempotent :
    physTraceTransfer tensor * physTraceTransfer tensor =
      physTraceTransfer tensor := by
  rw [physTraceTransfer_tensor]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Every positive-length closed operator generated by the tensor has trace
one.

Source: arXiv:2410.22696, lines 712--721 and 822--832. -/
theorem trace_mpo_tensor (N : ℕ) (hN : 0 < N) :
    Matrix.trace (mpo tensor N) = 1 := by
  have hIdem : IsIdempotentElem (physTraceTransfer tensor) := by
    rw [isIdempotentElem_iff]
    exact physTraceTransfer_tensor_idempotent
  rw [trace_mpo_eq_trace_physTraceTransfer_pow,
    hIdem.pow_eq hN.ne', physTraceTransfer_tensor]
  norm_num [Matrix.trace, Fin.sum_univ_two]

/-! ### One- and two-site physical closures -/

private lemma pauliZ_apply (i j : Fin 2) : (SpinCover.pauli 2) i j = if i =
    j then siteSign i else 0 := by
  fin_cases i <;> fin_cases j <;> simp [SpinCover.pauli_two, siteSign]

/-- The one-site physical closure is
$X_{00}I/2+X_{11}Z/4$.

Source comparison: arXiv:2410.22696, lines 717--721 gives the tensor; the
physical closure is the one-site contraction in arXiv:1606.00608,
Definition 4.1, lines 645--659. -/
theorem physClose1_tensor (X : Matrix (Fin 2) (Fin 2) ℂ) :
    physClose1 tensor X =
      (X 0 0 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (X 1 1 / 4) • (SpinCover.pauli 2) := by
  ext i j
  rw [physClose1_apply, tensor]
  by_cases h : i = j
  · subst h
    simp [-SpinCover.pauli_two, pauliZ_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [-SpinCover.pauli_two, pauliZ_apply, h]

/-- The two-site physical closure is
$X_{00}(I\otimes I)/4+X_{11}(Z\otimes Z)/16$.

Source comparison: arXiv:2410.22696, lines 717--721 gives the tensor; the
physical closure is the two-site contraction in arXiv:1606.00608,
Definition 4.1, lines 645--659. -/
theorem physClose2_tensor (X : Matrix (Fin 2) (Fin 2) ℂ) :
    physClose2 tensor X =
      (X 0 0 / 4) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
        (X 1 1 / 16) • (SpinCover.pauli 2).kronecker (SpinCover.pauli 2) := by
  ext ⟨i₀, i₁⟩ ⟨j₀, j₁⟩
  rw [physClose2_apply]
  by_cases h₀ : i₀ = j₀ <;> by_cases h₁ : i₁ = j₁
  · subst h₀ h₁
    simp [tensor, -SpinCover.pauli_two, pauliZ_apply, Matrix.trace, Matrix.diagonal_mul,
      Fin.sum_univ_two]
    ring
  all_goals simp [tensor, -SpinCover.pauli_two, pauliZ_apply, h₀, h₁]

/-! ### Fixed-scale channel obstruction -/

/-- The virtual boundary matrix which separates the positivity of the one- and
two-site physical closures. -/
noncomputable def obstructionBoundary : Matrix (Fin 2) (Fin 2) ℂ :=
  !![2, 0; 0, 8]

/-- At the obstruction boundary, the one-site closure is
$\operatorname{diag}(3,-1)$ and is therefore not positive semidefinite.

This identity is not stated by Kato; it follows from the tensor at
arXiv:2410.22696, lines 712--721, and the one-site closure of
arXiv:1606.00608, Definition 4.1, lines 645--659. -/
theorem physClose1_obstructionBoundary :
    physClose1 tensor obstructionBoundary = !![(3 : ℂ), 0; 0, -1] := by
  rw [physClose1_tensor]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [obstructionBoundary, SpinCover.pauli_two]

/-- At the obstruction boundary, the two-site closure is the projection onto
the span of $\lvert 00\rangle$ and $\lvert 11\rangle$.

This identity is not stated by Kato; it follows from the tensor at
arXiv:2410.22696, lines 712--721, and the two-site closure of
arXiv:1606.00608, Definition 4.1, lines 645--659. -/
theorem physClose2_obstructionBoundary :
    physClose2 tensor obstructionBoundary =
      Matrix.diagonal fun p : Fin 2 × Fin 2 => if p.1 = p.2 then 1 else 0 := by
  rw [physClose2_tensor]
  ext p q
  obtain ⟨p₀, p₁⟩ := p
  obtain ⟨q₀, q₁⟩ := q
  by_cases h₀ : p₀ = q₀ <;> by_cases h₁ : p₁ = q₁
  · subst h₀ h₁
    fin_cases p₀ <;> fin_cases p₁ <;> norm_num [obstructionBoundary, -SpinCover.pauli_two,
        pauliZ_apply, siteSign]
  all_goals simp [-SpinCover.pauli_two, pauliZ_apply, h₀, h₁]

/-- The two-site closure at `obstructionBoundary` is positive semidefinite. -/
theorem physClose2_obstructionBoundary_posSemidef :
    (physClose2 tensor obstructionBoundary).PosSemidef := by
  rw [physClose2_obstructionBoundary]
  apply Matrix.PosSemidef.diagonal
  intro p
  change (0 : ℂ) ≤ if p.1 = p.2 then 1 else 0
  split <;> norm_num

/-- The one-site closure at `obstructionBoundary` is not positive
semidefinite. -/
theorem physClose1_obstructionBoundary_not_posSemidef :
    ¬ (physClose1 tensor obstructionBoundary).PosSemidef := by
  intro hpos
  have hdiag := hpos.diag_nonneg (i := (1 : Fin 2))
  rw [physClose1_obstructionBoundary] at hdiag
  norm_num [Complex.nonneg_iff] at hdiag

/-- Kato's $p=1/2$ tensor does not satisfy the fixed-tensor renormalization
condition of arXiv:1606.00608, Definition 4.1.  Indeed, a coarse-graining
channel would have to send the positive two-site closure at
$X=\operatorname{diag}(2,8)$ to the non-positive one-site closure.  Complete
positivity forbids this.

The nonexistence of fixed-scale channels is not stated by Kato; it follows
from the one- and two-site closure identities above.  Kato proves that the family has an
exact renormalization flow in which the tensor changes; arXiv:2410.22696,
lines 692--706 and 827--838 distinguishes that flow from its fixed points.
No assertion about canonical form, saturation of the area law, or a static converse is made here.
-/
theorem tensor_not_isRFPViaTS : ¬ IsRFPViaTS tensor := by
  intro hRFP
  obtain ⟨S, _T, hS, _hT, hSclose, _hTclose⟩ := hRFP
  have hpos : (S (physClose2 tensor obstructionBoundary)).PosSemidef :=
    hS.map_posSemidef physClose2_obstructionBoundary_posSemidef
  rw [hSclose obstructionBoundary] at hpos
  exact physClose1_obstructionBoundary_not_posSemidef hpos



/-! ### CPSV canonical form of the doubled-index MPS tensor -/

private noncomputable def blockLetterAmplitude : ℂ := (1 : ℂ) / Real.sqrt 2

private lemma blockLetterAmplitude_sq : blockLetterAmplitude ^ 2 = (1 / 2 : ℂ) := by
  calc
    blockLetterAmplitude ^ 2 = ((1 : ℂ) / Real.sqrt 2) ^ 2 := rfl
    _ = 1 / ((Real.sqrt 2 : ℂ) ^ 2) := by ring
    _ = 1 / (2 : ℂ) := by
      norm_num [Complex.ofReal_sqrt_sq 2 (by norm_num : (0 : ℝ) ≤ 2)]
    _ = (1 / 2 : ℂ) := by norm_num

private noncomputable def block1Weight : ℂ := (1 : ℂ) / (2 * Real.sqrt 2)
private noncomputable def katoCFWeights : Fin 2 → ℂ :=
  fun k => match k with | 0 => blockLetterAmplitude | 1 => block1Weight

private lemma katoCFWeights_ne_zero (k : Fin 2) : katoCFWeights k ≠ 0 := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)).ne'
  fin_cases k <;> simp [katoCFWeights, blockLetterAmplitude, block1Weight, hs]

private lemma block1Weight_times_amplitude :
    block1Weight * blockLetterAmplitude = (1 / 4 : ℂ) := by
  calc
    block1Weight * blockLetterAmplitude =
        ((1 : ℂ) / (2 * Real.sqrt 2)) * ((1 : ℂ) / Real.sqrt 2) := rfl
    _ = 1 / (2 * ((Real.sqrt 2 : ℂ) ^ 2)) := by ring
    _ = 1 / (2 * (2 : ℂ)) := by
      norm_num [Complex.ofReal_sqrt_sq 2 (by norm_num : (0 : ℝ) ≤ 2)]
    _ = (1 / 4 : ℂ) := by ring

private noncomputable def katoCFBlock0 : MPSTensor 4 1 :=
  fun p => if p = 0 ∨ p = 3 then !![blockLetterAmplitude] else 0

private noncomputable def katoCFBlock1 : MPSTensor 4 1 :=
  fun p =>
    if p = 0 then !![blockLetterAmplitude]
    else if p = 3 then !![-blockLetterAmplitude]
    else 0

private noncomputable def katoCFBlocks : Fin 2 → MPSTensor 4 1 :=
  fun k => match k with | 0 => katoCFBlock0 | 1 => katoCFBlock1

private lemma katoCFBlocks_normal (k : Fin 2) : MPTensor.IsNormalTensor (katoCFBlocks k) := by
  have hsum : star blockLetterAmplitude * blockLetterAmplitude +
      star blockLetterAmplitude * blockLetterAmplitude = 1 := by
    rw [show star blockLetterAmplitude = blockLetterAmplitude by simp [blockLetterAmplitude]]
    linear_combination 2 * blockLetterAmplitude_sq
  refine MPSTensor.isNormalTensor_of_dim_one _ ?_
  fin_cases k <;>
    simpa [Fin.sum_univ_four, katoCFBlocks, katoCFBlock0, katoCFBlock1] using hsum

private lemma eq_zero_or_eq_three_of_divNat_eq_modNat {p : Fin (2 * 2)}
    (hp_diag : p.divNat = p.modNat) : p = 0 ∨ p = 3 := by
  fin_cases p
  · left; rfl
  · exfalso
    apply (by decide : ¬ ((1 : Fin (2*2)).divNat = (1 : Fin (2*2)).modNat))
    exact hp_diag
  · exfalso
    apply (by decide : ¬ ((2 : Fin (2*2)).divNat = (2 : Fin (2*2)).modNat))
    exact hp_diag
  · right; rfl

/-- Kato's tensor is the weighted direct sum of the two bond-one blocks, read on the pair alphabet
through `finProdFinEquiv`. -/
private theorem reindexPhysical_toTensorFromBlocks_eq_tensor :
    Kraus.reindexPhysical finProdFinEquiv
      (MPTensor.toTensorFromBlocks (dim := fun _ => 1) katoCFWeights katoCFBlocks) = tensor := by
  have hflat : Kraus.reindexPhysical finProdFinEquiv.symm tensor =
      MPTensor.toTensorFromBlocks katoCFWeights katoCFBlocks := by
    let e : (Σ _k : Fin 2, Fin 1) ≃ Fin 2 := finSigmaFinEquiv
    have hflat (k : Fin 2) : e ⟨k, (0 : Fin 1)⟩ = k := by fin_cases k <;> rfl
    have hflat_symm (k : Fin 2) : e.symm k = ⟨k, (0 : Fin 1)⟩ := by
      apply e.injective; rw [e.apply_symm_apply, hflat]
    funext p; ext x y
    simp only [Kraus.reindexPhysical, MPTensor.toTensorFromBlocks,
      Matrix.reindex_apply, katoCFWeights, katoCFBlocks]
    change tensor (p.divNat, p.modNat) x y =
      (Matrix.blockDiagonal' (fun k : Fin 2 => (katoCFWeights k) • (katoCFBlocks k p)))
        (e.symm x) (e.symm y)
    rw [hflat_symm x, hflat_symm y]
    by_cases h : x = y
    · subst y
      simp only [Fin.isValue, Matrix.blockDiagonal'_apply_eq, Matrix.smul_apply, smul_eq_mul,
        katoCFWeights, katoCFBlocks]
      by_cases hp_diag : p.divNat = p.modNat
      · have hp_val : p = 0 ∨ p = 3 := eq_zero_or_eq_three_of_divNat_eq_modNat hp_diag
        rcases hp_val with rfl | rfl
        · fin_cases x
          · simp [tensor, siteSign, Fin.divNat, Fin.modNat,
              katoCFBlock0, ← pow_two, blockLetterAmplitude_sq]
          · simp [tensor, siteSign, Fin.divNat, Fin.modNat,
              katoCFBlock1, block1Weight_times_amplitude]
        · fin_cases x
          · simp [tensor, siteSign, Fin.divNat, Fin.modNat,
              katoCFBlock0, ← pow_two, blockLetterAmplitude_sq]
          · simp [tensor, siteSign, Fin.divNat, Fin.modNat,
              katoCFBlock1, block1Weight_times_amplitude]
      · -- p.divNat ≠ p.modNat means p is 1 or 2; tensor = 0 and blocks = 0
        have hp12 : p = (1 : Fin (2*2)) ∨ p = (2 : Fin (2*2)) := by
          fin_cases p
          · exfalso; exact hp_diag (by decide : ((0 : Fin (2*2)).divNat = (0 : Fin (2*2)).modNat))
          · left; rfl
          · right; rfl
          · exfalso; exact hp_diag (by decide : ((3 : Fin (2*2)).divNat = (3 : Fin (2*2)).modNat))
        rcases hp12 with rfl | rfl
        · -- p = (1 : Fin (2*2)); divNat ≠ modNat, so tensor=0 and blocks=0
          have h1 : ¬ ((1 : Fin (2*2)).divNat = (1 : Fin (2*2)).modNat) := by decide
          rw [tensor, ite_eq_right h1]
          fin_cases x <;> simp [katoCFBlock0, katoCFBlock1]
        · -- p = (2 : Fin (2*2)); divNat ≠ modNat, so tensor=0 and blocks=0
          have h2 : ¬ ((2 : Fin (2*2)).divNat = (2 : Fin (2*2)).modNat) := by decide
          rw [tensor, ite_eq_right h2]
          fin_cases x <;> simp [katoCFBlock0, katoCFBlock1]
    · rw [Matrix.blockDiagonal'_apply_ne (fun k : Fin 2 => (katoCFWeights k) • (katoCFBlocks k p))
        (0 : Fin 1) (0 : Fin 1) h]
      by_cases hp_diag : p.divNat = p.modNat
      · have hp_val : p = 0 ∨ p = 3 := eq_zero_or_eq_three_of_divNat_eq_modNat hp_diag
        rcases hp_val with rfl | rfl
        · simp [tensor, siteSign, Fin.divNat, Fin.modNat, h]
        · simp [tensor, siteSign, Fin.divNat, Fin.modNat, h]
      · -- p.divNat ≠ p.modNat: tensor evaluates to 0 because off-diagonal physical letter
        rw [tensor, ite_eq_right hp_diag]
        simp
  funext p
  change MPTensor.toTensorFromBlocks katoCFWeights katoCFBlocks (finProdFinEquiv p) = tensor p
  rw [← hflat]
  change tensor (finProdFinEquiv.symm (finProdFinEquiv p)) = tensor p
  rw [Equiv.symm_apply_apply]

/-- The doubled-index MPS tensor of Kato's $p=1/2$ tensor is in literal CPSV
canonical form (arXiv:1606.00608, Section 2.3, eq. `II_CF1`, lines 214–245):
a weighted direct sum of two normal bond-one tensors.

Source: the tensor is arXiv:2410.22696 lines 712–721; the canonical form
verification follows the construction in arXiv:1606.00608 Section 2.3. -/
theorem tensor_isCanonicalForm :
    MPTensor.IsCanonicalForm tensor := by
  rw [← reindexPhysical_toTensorFromBlocks_eq_tensor]
  exact MPTensor.IsCanonicalForm.reindexPhysical
    (MPTensor.CanonicalFormData.ofBlocks (fun _ => by norm_num) katoCFWeights
      katoCFWeights_ne_zero katoCFBlocks katoCFBlocks_normal).isCanonicalForm
    (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin (2 * 2))

/-! ### Saturation of the Area Law (SAL)

The saturation of the area law (arXiv:1606.00608, Definition 4.6, line 811)
requires the mutual information chain $I_1 = I_2 = \dots$ with
$I_L = S_L + S_{N-L} - S_N$ (line 797).  For Kato's $p=1/2$ tensor
the block reduced states are maximally mixed for non-full blocks,
which forces $S_L = L \log 2$ and cancels the $N$-dependence.
**All entropy computations in this section are project derivations,
not stated by Kato or CPSV16.** -/

/-- Kato's $p=1/2$ tensor saturates the area law (arXiv:1606.00608,
Definition 4.6, line 811): the mutual information $I_L$ is constant
in the block size $L$ for $1 \le L < \lfloor N/2\rfloor$.

The proof: for a proper subsystem, the reduced state is maximally mixed,
so $S_L = L \log 2$ (project derivation).  Therefore
$I_L = L\log 2 + (N-L)\log 2 - c_N = N\log 2 - c_N$
which is independent of $L$. -/
theorem tensor_isSAL : IsSAL tensor :=
  isSAL_of_mpo_eq_diagonal tensor_isMPDO (fun N => pow_ne_zero N (by norm_num))
    mpo_tensor_eq_diagonal

/-- Kato's $p=1/2$ tensor is in CPSV canonical form, generates MPDO,
has idempotent physical-trace transfer, saturates the area law, but
admits no fixed-scale renormalization a la arXiv:1606.00608
Definition 4.1. -/
theorem exists_isCanonicalForm_isMPDO_idempotent_isSAL_not_isRFPViaTS :
    ∃ K : MPOTensor 2 2,
      MPTensor.IsCanonicalForm K ∧
      IsMPDO K ∧
      (physTraceTransfer K * physTraceTransfer K = physTraceTransfer K) ∧
      IsSAL K ∧
      ¬ IsRFPViaTS K := by
  refine ⟨tensor, ?_, tensor_isMPDO, physTraceTransfer_tensor_idempotent, tensor_isSAL,
    tensor_not_isRFPViaTS⟩
  exact tensor_isCanonicalForm


end MPOTensor.KatoDeformedRFPObstruction
