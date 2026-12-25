/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Overlap
public import TNLean.MPS.Tensor.Physical.BlockedPolar
public import TNLean.MPS.Transfer.Correlation.Correlations
public import TNLean.MPS.Transfer.RenormalizationFixedPoint.FixedPointPairState
public import QICLean.Channel.TransferMatrix.Basic
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import QICLean.Analysis.Norm.IdempotentTracePerturbation
import TNLean.MPS.CanonicalForm.FixedPointApproximation.PositivePartRate
import TNLean.MPS.Transfer.Spectrum.MPVOverlapTrace
import QICLean.Analysis.Norm.UnitNormalizationDistance
import TNLean.MPS.CanonicalForm.FixedPointApproximation.ApproximatingState

/-!
# The overlap of the positive part with the fixed point, to second order

Let `A` be a normal tensor in the gauge `∑ᵢ (Aⁱ)† Aⁱ = 1`, `E_A(σ) = σ`, `σ > 0`, `Tr σ = 1`
(arXiv:2307.01696, eq. (5)), and let `λ₂` bound the moduli of the eigenvalues of `E_A` other
than `1`, with correlation length `ξ = -1/log|λ₂|`. Let `P_q` be the positive part of the
`q`-site blocked tensor and `P_∞` the fixed-point tensor. This file proves that the overlap
`⟨φ_M(P_∞)|φ_M(P_q)⟩` is `1` up to second order in `‖P_q - P_∞‖`, which gives the rate
`e^{-2γ q/ξ}` of `TNLean.MPS.CanonicalForm.FixedPointApproximation.ApproximationError`.

The overlap is `Tr τ_q^M` for the mixed transfer matrix `τ_q` of `P_q` against `P_∞`. Since `τ_∞`
is the rank-one idempotent `X ↦ Tr(X) σ`, `τ_∞ τ_q τ_∞ = α τ_∞` with `α` real and
`0 ≤ 1 - α = O(‖P_q - P_∞‖²)`. Hence `Tr τ_q^M` is `1` up to `O(M ‖P_q - P_∞‖²)` for `M ≥ 2`
(`IsIdempotentElem.exists_norm_trace_pow_sub_one_le_sq`). This is a project result:
arXiv:2103.13367, Supplemental Material, eq. (34), and arXiv:2307.01696, eq. (S9), bound the
overlap to first order, and arXiv:2606.24475, App. B4, eq. (S52), bounds the trace linearly in the
residual.

## Main declarations

* `MPSTensor.isIdempotentElem_transferMatrix_fixedPointTensor`,
  `MPSTensor.mpvOverlap_fixedPointTensor_self` — `τ_∞` is idempotent and `φ_M(P_∞)` is a unit
  vector.
* `MPSTensor.norm_sqrtWeightLM_eq_one`, `MPSTensor.norm_sqrtWeightLM_fixedPointTensor` — the
  vectors `(Xⁱ √σ)ᵢ` of norm one.
* `MPSTensor.exists_norm_map_polarPosTensor_sub_le` — linear images of `P_q` converge to those of
  `P_∞` at rate `e^{-γ q/ξ}`.
* `MPSTensor.mixedMapLM_polarPosTensor_fixedPointTensor_trace_nonneg`,
  `MPSTensor.mixedMapLM_polarPosTensor_fixedPointTensor_trace_geometry` — the compression
  coefficient `α` of a positive polar factor is nonnegative, and `1 - α` is half a squared distance.
* `MPSTensor.exists_one_sub_norm_mpvOverlap_polarPosTensor_le_sq` — the overlap to second order,
  for `M ≥ 2`.
* `MPSTensor.exists_norm_mpvState_sq_sub_norm_mpvOverlap_sq_le` — the case `M = 1`.

## References

* arXiv:2103.13367, Supplemental Material, "Proof of Theorem MPS_classification" (the mixed
  transfer matrices after eq. `eq:a_tensor`, and eq. (34)).
* arXiv:2307.01696, eq. (5) and Supplemental Material, eq. (S9).
* arXiv:2606.24475, App. B4, eq. (S52).
-/

@[expose] public section

open MPTensor

open scoped Matrix Kronecker ComplexOrder MatrixOrder BigOperators NNReal ENNReal InnerProductSpace

namespace MPSTensor

variable {d D : ℕ}

/-! ### Mixed transfer matrices against the fixed point -/

/-- Reading a `D₂² × D²` matrix `G` as the tensor with physical dimension `D₂²` and bond
dimension `D` whose `k`-th matrix is the `k`-th row of `G`, as a linear map. -/
noncomputable def ofPhysicalMatrixLM {D₂ : ℕ} :
    Matrix (Fin D₂ × Fin D₂) (Fin D × Fin D) ℂ →ₗ[ℂ] MPSTensor (D₂ * D₂) D where
  toFun G := ofPhysicalMatrix (G.submatrix (virtualPairEquiv D₂) id)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The mixed map against a fixed right family, as a linear map in the left family. -/
noncomputable def mixedMapLMLeft {n D₁ : ℕ} (B : MPSTensor n D) :
    MPSTensor n D₁ →ₗ[ℂ] Module.End ℂ (Matrix (Fin D₁) (Fin D) ℂ) where
  toFun A := Kraus.mixedMapLM A B
  map_add' A A' := LinearMap.ext fun X => by simp [Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c A := Kraus.mixedMapLM_smul_left c A B

/-- The mixed transfer matrix of `P_∞` against itself is idempotent: `E_{P_∞}` is the rank-one
projection `X ↦ Tr(X) σ` (arXiv:2103.13367: `τ_BB² = τ_BB`). -/
theorem isIdempotentElem_transferMatrix_fixedPointTensor {σ : Matrix (Fin D) (Fin D) ℂ}
    (hσ : σ.PosSemidef) (htr : σ.trace = 1) :
    IsIdempotentElem (transferMatrix (Kraus.mixedMapLM (fixedPointTensor σ)
      (fixedPointTensor σ))) := by
  rw [IsIdempotentElem, ← sq, ← transferMatrix_pow, Kraus.mixedMapLM_self, sq,
    Module.End.mul_eq_comp]
  exact congrArg transferMatrix (isTransferIdempotent_fixedPointTensor hσ htr)

/-- The fixed-point state is normalized: `⟨φ_M(P_∞)|φ_M(P_∞)⟩ = 1` for `M ≥ 1`
(arXiv:2103.13367: `⟨ψ_M|ψ_M⟩ = Tr τ_BB^M = 1`). -/
theorem mpvOverlap_fixedPointTensor_self {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosSemidef)
    (htr : σ.trace = 1) (M : ℕ) [NeZero M] :
    mpvOverlap (fixedPointTensor σ) (fixedPointTensor σ) M = 1 := by
  simp only [mpvOverlap, mpv_fixedPointTensor]
  rw [← pairProductState_fixedPointPair_norm_sq (N := M) hσ htr]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => finProdFinEquiv.symm) _ _ fun τ => ?_
  rw [mul_comm]
  rfl

/-- The squared norm of the periodic state is the self-overlap: `‖φ_N(A)‖² = ⟨φ_N|φ_N⟩`. -/
theorem ofReal_norm_mpvState_sq {α : Type*} [Fintype α] (A : MPTensor α (Fin D)) (N : ℕ) :
    ((‖mpvState A N‖ ^ 2 : ℝ) : ℂ) = mpvOverlap A A N := by
  rw [EuclideanSpace.norm_sq_eq, mpvOverlap]
  push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mpvState_apply, ← Complex.mul_conj']
  rfl

/-! ### Second-order ingredients -/

open scoped Matrix.Norms.L2Operator in
/-- **Linear images of the positive parts.** In the setting of
`exists_norm_polarPos_block_sub_le`, with `0 < γ < 1`, every linear map `L` on tensors
with physical dimension `D²` satisfies `‖L(P_q) - L(P_∞)‖ ≤ K e^{-γ q/ξ}` for all `q`, where
`P_q` is the positive part of the `q`-site blocked tensor and `P_∞` the fixed-point tensor. -/
theorem exists_norm_map_polarPosTensor_sub_le (A : MPSTensor d D) (hN : Kraus.IsNormal A)
    (hA : IsLeftCanonical A) {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosDef)
    (htr : σ.trace = 1) (hfix : Kraus.mapLM A σ = σ) {lam₂ : ℂ}
    (hlam : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖lam₂‖)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : MPSTensor (D * D) D →ₗ[ℂ] F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℕ,
      ‖L (polarPosTensor (Kraus.block A q)) - L (fixedPointTensor σ)‖ ≤
        K * Real.exp (-γ / correlationLength lam₂) ^ q := by
  obtain ⟨K₁, hK₁, hpos⟩ :=
    exists_norm_polarPos_block_sub_le A hN hA hσ htr hfix hlam hγ0 hγ
  set Φ := LinearMap.toContinuousLinearMap (L ∘ₗ ofPhysicalMatrixLM)
  refine ⟨‖Φ‖ * K₁, by positivity, fun q => ?_⟩
  have h : L (polarPosTensor (Kraus.block A q)) - L (fixedPointTensor σ) =
      Φ (Matrix.polarPos (physicalMatrix (Kraus.block A q)) -
        (CFC.sqrt σ)ᵀ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) := by
    rw [map_sub, ← ofPhysicalMatrix_sqrt_transpose_kronecker_one σ]
    rfl
  rw [h, mul_assoc]
  exact (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hpos q) (norm_nonneg _))

/-- The mixed transfer matrix `τ_∞` of `P_∞` against itself is the rank-one map `X ↦ Tr(X) σ`,
so it compresses every mixed transfer matrix to a multiple of itself:
`τ_∞ τ_{XY} τ_∞ = Tr(E_{XY}(σ)) τ_∞`, where `E_{XY}(ρ) = ∑ᵢ Xⁱ ρ (Yⁱ)†`. -/
theorem transferMatrix_fixedPointTensor_mul_mul {n : ℕ} {σ : Matrix (Fin D) (Fin D) ℂ}
    (hσ : σ.PosSemidef) (X Y : MPSTensor n D) :
    transferMatrix (Kraus.mixedMapLM (fixedPointTensor σ) (fixedPointTensor σ)) *
        transferMatrix (Kraus.mixedMapLM X Y) *
        transferMatrix (Kraus.mixedMapLM (fixedPointTensor σ) (fixedPointTensor σ)) =
      (Kraus.mixedMapLM X Y σ).trace •
        transferMatrix (Kraus.mixedMapLM (fixedPointTensor σ) (fixedPointTensor σ)) := by
  have hE : ∀ ρ, Kraus.mixedMapLM (fixedPointTensor σ) (fixedPointTensor σ) ρ = ρ.trace • σ :=
    fun ρ => by rw [Kraus.mixedMapLM_self]; exact transferMap_fixedPointTensor_apply hσ ρ
  rw [← transferMatrix_comp, ← transferMatrix_comp]
  have hsmul : ∀ (c : ℂ) (T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ),
      c • transferMatrix T = transferMatrix (c • T) := fun c T =>
    (map_smul (transferMatrixLM (D := D)) c T).symm
  rw [hsmul]
  congr 1
  refine LinearMap.ext fun ρ => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, hE, map_smul,
    smul_smul, mul_comm]

/-- The vectors `(Xⁱ √σ)ᵢ` of a tensor `X`, as a linear map into a Hilbert space. Their inner
products are the numbers `Tr(E_{XY}(σ))` of `transferMatrix_fixedPointTensor_mul_mul`
(`inner_sqrtWeightLM`). -/
noncomputable def sqrtWeightLM {n : ℕ} (σ : Matrix (Fin D) (Fin D) ℂ) :
    MPSTensor n D →ₗ[ℂ] EuclideanSpace ℂ (Fin n × Fin D × Fin D) where
  toFun X := WithLp.toLp 2 fun p => (X p.1 * CFC.sqrt σ) p.2.1 p.2.2
  map_add' X Y := by ext p; simp [Matrix.add_mul]
  map_smul' c X := by ext p; simp

/-- `⟨(Yⁱ √σ)ᵢ | (Xⁱ √σ)ᵢ⟩ = Tr(∑ᵢ Xⁱ σ (Yⁱ)†)` for `σ ≥ 0`. -/
theorem inner_sqrtWeightLM {n : ℕ} {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosSemidef)
    (X Y : MPSTensor n D) :
    ⟪sqrtWeightLM σ Y, sqrtWeightLM σ X⟫_ℂ = (Kraus.mixedMapLM X Y σ).trace := by
  set S := CFC.sqrt σ
  have hS : Sᴴ = S := Matrix.conjTranspose_cfc_sqrt σ
  have hSS : S * S = σ := CFC.sqrt_mul_sqrt_self σ hσ.nonneg
  have h : ∀ i, X i * σ * (Y i)ᴴ = X i * S * (Y i * S)ᴴ := fun i => by
    rw [Matrix.conjTranspose_mul, hS, ← hSS]; simp only [Matrix.mul_assoc]
  rw [Kraus.mixedMapLM_apply, Matrix.trace_sum]
  simp_rw [h]
  simp only [PiLp.inner_apply, sqrtWeightLM, LinearMap.coe_mk, AddHom.coe_mk,
    RCLike.inner_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [starRingEnd_apply, mul_comm]

/-- `‖(Xⁱ √σ)ᵢ‖² = Tr E_X(σ)`, so `‖(Xⁱ √σ)ᵢ‖ = 1` when `Tr E_X(σ) = 1`. -/
theorem norm_sqrtWeightLM_eq_one {n : ℕ} {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosSemidef)
    {X : MPSTensor n D} (hX : (Kraus.mapLM X σ).trace = 1) :
    ‖sqrtWeightLM σ X‖ = 1 := by
  have h := inner_sqrtWeightLM hσ X X
  rw [Kraus.mixedMapLM_self] at h
  change _ = (Kraus.mapLM X σ).trace at h
  rw [hX, inner_self_eq_norm_sq_to_K] at h
  have h' : ((‖sqrtWeightLM σ X‖ ^ 2 : ℝ) : ℂ) = 1 := by push_cast; exact h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h')

/-- `‖(P_∞ⁱ √σ)ᵢ‖ = 1` for the fixed-point tensor `P_∞` of a state `σ`. -/
theorem norm_sqrtWeightLM_fixedPointTensor {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosSemidef)
    (htr : σ.trace = 1) : ‖sqrtWeightLM σ (fixedPointTensor σ)‖ = 1 :=
  norm_sqrtWeightLM_eq_one hσ (by
    rw [transferMap_fixedPointTensor_apply hσ σ, Matrix.trace_smul, htr, one_smul])

/-- The one-site periodic state `X ↦ φ_1(X)`, with coefficients `Tr Xⁱ`, as a linear map. -/
noncomputable def mpvStateOneLM {n : ℕ} : MPSTensor n D →ₗ[ℂ] MPVSpace (Fin n) 1 where
  toFun X := mpvState X 1
  map_add' X Y := by
    ext s; simp [mpvState_apply, coeff_eq, List.ofFn_succ, Matrix.trace_add]
  map_smul' c X := by
    ext s; simp [mpvState_apply, coeff_eq, List.ofFn_succ, Matrix.trace_smul]

/-- For a vector `W` with `‖W‖² = c > 0`, `‖u‖² - |⟨W|u⟩|²/c ≤ ‖u - W‖²`: the squared distance
of `u` from the line through `W` is at most its squared distance from `W`. -/
theorem norm_sq_sub_norm_inner_sq_div_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {W u : F} {c : ℝ} (hc : 0 < c) (hW : ‖W‖ ^ 2 = c) :
    ‖u‖ ^ 2 - ‖⟪W, u⟫_ℂ‖ ^ 2 / c ≤ ‖u - W‖ ^ 2 := by
  rw [@norm_sub_sq ℂ, hW]
  set z := ⟪W, u⟫_ℂ
  have hre : RCLike.re ⟪u, W⟫_ℂ = z.re := by
    rw [← inner_conj_symm, RCLike.conj_re]; rfl
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hre, hz]
  have key : 0 ≤ ((c - z.re) ^ 2 + z.im ^ 2) / c := by positivity
  have e : ((c - z.re) ^ 2 + z.im ^ 2) / c = c - 2 * z.re + (z.re ^ 2 + z.im ^ 2) / c := by
    field_simp
    ring
  linarith

/-- For a unit vector `w`, `‖u‖² - |⟨w|u⟩|² ≤ ‖u - w‖²`. The squared distance of `u` from the
line through `w` is at most its squared distance from `w`. -/
theorem norm_sq_sub_norm_inner_sq_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {w u : F} (hw : ‖w‖ = 1) :
    ‖u‖ ^ 2 - ‖⟪w, u⟫_ℂ‖ ^ 2 ≤ ‖u - w‖ ^ 2 := by
  simpa using norm_sq_sub_norm_inner_sq_div_le (u := u) one_pos (by rw [hw, one_pow])

/-! ### Positivity of the compression coefficient

The compression coefficient `α = Tr(E_{P,P_∞}(σ))` of the positive part `P` of a tensor `B`
against the fixed-point tensor is the trace of the product of `P` with `(√σ)ᵀ ⊗ σ`, so it is real
and nonnegative. If `Tr σ = Tr(E_B(σ)) = 1`, then `α ≤ 1` and `1 - α` is half the squared distance
of the unit vectors `(Pⁱ√σ)ᵢ` and `(P_∞ⁱ√σ)ᵢ`. Neither injectivity nor normality is needed. -/

variable {α : Type*} [Fintype α]

/-- The compression coefficient of a tensor `X` read from a `D² × D²` matrix `H`, against the
fixed-point tensor of `σ`, is a trace: `Tr(∑ᵢ Xⁱ σ (P_∞ⁱ)†) = Tr(H ((√σ)ᵀ ⊗ σ))`. -/
theorem trace_mixedMapLM_ofPhysicalMatrixLM_fixedPointTensor
    (H : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) (σ : Matrix (Fin D) (Fin D) ℂ) :
    (Kraus.mixedMapLM (ofPhysicalMatrixLM H) (fixedPointTensor σ) σ).trace =
      (H * ((CFC.sqrt σ)ᵀ ⊗ₖ σ)).trace := by
  rw [Kraus.mixedMapLM_apply, Matrix.trace_sum]
  rw [← (virtualPairEquiv D).symm.sum_comp]
  have hS : (CFC.sqrt σ)ᴴ = CFC.sqrt σ := Matrix.conjTranspose_cfc_sqrt σ
  simp only [ofPhysicalMatrixLM, LinearMap.coe_mk, AddHom.coe_mk, fixedPointTensor,
    virtualPairEquiv, Equiv.symm_symm, Equiv.symm_apply_apply, Matrix.conjTranspose_mul, hS,
    Matrix.conjTranspose_single, star_one]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ofPhysicalMatrix, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, id, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Matrix.single_apply, Fintype.sum_prod_type, ite_and, ite_mul, one_mul, zero_mul,
    Finset.sum_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const_zero, mul_ite, mul_zero]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- For a Hermitian `H` and a Hermitian `σ`, the compression coefficient of
`trace_mixedMapLM_ofPhysicalMatrixLM_fixedPointTensor` is real: `Tr(H W)` with `W = (√σ)ᵀ ⊗ σ`
Hermitian. -/
theorem im_trace_mixedMapLM_ofPhysicalMatrixLM_fixedPointTensor
    {H : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ} (hH : H.IsHermitian)
    {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.IsHermitian) :
    (Kraus.mixedMapLM (ofPhysicalMatrixLM H) (fixedPointTensor σ) σ).trace.im = 0 := by
  rw [trace_mixedMapLM_ofPhysicalMatrixLM_fixedPointTensor]
  have hW : ((CFC.sqrt σ)ᵀ ⊗ₖ σ)ᴴ = (CFC.sqrt σ)ᵀ ⊗ₖ σ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
      Matrix.conjTranspose_cfc_sqrt, hσ.eq]
  have h : star (H * ((CFC.sqrt σ)ᵀ ⊗ₖ σ)).trace = (H * ((CFC.sqrt σ)ᵀ ⊗ₖ σ)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hW, hH.eq, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.1 h

/-- The compression coefficient of a positive polar factor against the fixed-point tensor
is nonnegative: it is `Tr(P ((√σ)ᵀ ⊗ σ))`, a trace product of positive matrices.

Project refinement of the polar-factor overlap comparison in arXiv:2307.01696,
eqs. `eq:B_TM` and `eq:app_error`. -/
theorem mixedMapLM_polarPosTensor_fixedPointTensor_trace_nonneg (B : MPTensor α (Fin D))
    {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosSemidef) :
    0 ≤ (Kraus.mixedMapLM (polarPosTensor B) (fixedPointTensor σ) σ).trace := by
  change 0 ≤ (Kraus.mixedMapLM (ofPhysicalMatrixLM (Matrix.polarPos (physicalMatrix B)))
    (fixedPointTensor σ) σ).trace
  rw [trace_mixedMapLM_ofPhysicalMatrixLM_fixedPointTensor]
  exact (Matrix.posSemidef_polarPos _).trace_mul_nonneg
    ((Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg σ)).transpose.kronecker hσ)

/-- If the weighted positive and fixed-point tensors are normalized, their real compression
coefficient is at most one, and its deficit is exactly half their squared distance.

Project second-order identity for the polar factors in arXiv:2307.01696,
eqs. `eq:B_TM` and `eq:app_error`. -/
theorem mixedMapLM_polarPosTensor_fixedPointTensor_trace_geometry (B : MPTensor α (Fin D))
    {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosSemidef) (htr : σ.trace = 1)
    (hB : (Kraus.mapLM B σ).trace = 1) :
    (Kraus.mixedMapLM (polarPosTensor B) (fixedPointTensor σ) σ).trace.re ≤ 1 ∧
      1 - (Kraus.mixedMapLM (polarPosTensor B) (fixedPointTensor σ) σ).trace.re =
        ‖sqrtWeightLM σ (polarPosTensor B) - sqrtWeightLM σ (fixedPointTensor σ)‖ ^ 2 / 2 := by
  have hi := norm_sqrtWeightLM_fixedPointTensor hσ htr
  have hq : ‖sqrtWeightLM σ (polarPosTensor B)‖ = 1 :=
    norm_sqrtWeightLM_eq_one hσ (by rw [transferMap_polarPosTensor]; exact hB)
  have hdist := one_sub_re_inner_eq_norm_sub_sq_div_two (𝕜 := ℂ) hi hq
  rw [inner_sqrtWeightLM hσ, norm_sub_rev] at hdist
  have hre : RCLike.re (Kraus.mixedMapLM (polarPosTensor B)
      (fixedPointTensor σ) σ).trace =
      (Kraus.mixedMapLM (polarPosTensor B) (fixedPointTensor σ) σ).trace.re := rfl
  rw [hre] at hdist
  constructor
  · linarith [sq_nonneg ‖sqrtWeightLM σ (polarPosTensor B) -
      sqrtWeightLM σ (fixedPointTensor σ)‖]
  · exact hdist

/-! ### The overlap to second order -/

open scoped Matrix.Norms.L2Operator in
/-- **Overlap of the positive part with the fixed point, to second order.** In the setting of
`exists_norm_polarPos_block_sub_le`, with `0 < γ < 1` and `x = e^{-γ/ξ}`, there is
`C > 0` such that for all `q` and all `M ≥ 2` with `C y < 1`, `y = M x^{2q} = M e^{-2γ q/ξ}`,
`1 - |⟨φ_M(P_∞)|φ_M(P_q)⟩| ≤ C y e^{C y}`.

Project result. It improves the first-order estimate of arXiv:2103.13367, Supplemental Material,
eq. (34) (cited as eq. (S29) there by arXiv:2307.01696), quoted as arXiv:2307.01696, eq. (S9)
(`exists_abs_one_sub_norm_mpvOverlap_polarPosTensor_le`), and the estimate of arXiv:2606.24475,
App. B4, eq. (S52), which is linear in the residual. The overlap
is `Tr τ_q^M` for the mixed transfer matrix `τ_q` of `P_q` against `P_∞`. Since `τ_∞` is the
rank-one idempotent `X ↦ Tr(X) σ`, `τ_∞ τ_q τ_∞ = α τ_∞` with `α = ⟨ι(P_∞)|ι(P_q)⟩` for the
vectors `ι(X) = (Xⁱ √σ)ᵢ` of norm one. This number is real, and
`0 ≤ 1 - α = ‖ι(P_q) - ι(P_∞)‖²/2`
(`mixedMapLM_polarPosTensor_fixedPointTensor_trace_geometry`), so the trace of `τ_q^M` is `1` up
to second order (`IsIdempotentElem.exists_norm_trace_pow_sub_one_le_sq`). -/
theorem exists_one_sub_norm_mpvOverlap_polarPosTensor_le_sq (A : MPSTensor d D)
    (hN : Kraus.IsNormal A) (hA : IsLeftCanonical A) {σ : Matrix (Fin D) (Fin D) ℂ}
    (hσ : σ.PosDef) (htr : σ.trace = 1) (hfix : Kraus.mapLM A σ = σ) {lam₂ : ℂ}
    (hlam : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖lam₂‖)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ q M : ℕ, 2 ≤ M →
      C * (M * (Real.exp (-γ / correlationLength lam₂) ^ 2) ^ q) < 1 →
      1 - ‖mpvOverlap (polarPosTensor (Kraus.block A q)) (fixedPointTensor σ) M‖ ≤
        C * (M * (Real.exp (-γ / correlationLength lam₂) ^ 2) ^ q) *
          Real.exp (C * (M * (Real.exp (-γ / correlationLength lam₂) ^ 2) ^ q)) := by
  have := Matrix.neZero_of_trace_eq_one htr
  obtain ⟨Kt, hKt, hT⟩ := exists_norm_map_polarPosTensor_sub_le A hN hA hσ htr hfix hlam hγ0 hγ
    (transferMatrixLM ∘ₗ mixedMapLMLeft (fixedPointTensor σ))
  obtain ⟨Kι, hKι, hι⟩ := exists_norm_map_polarPosTensor_sub_le A hN hA hσ htr hfix hlam hγ0 hγ
    (sqrtWeightLM (n := D * D) σ)
  set x := Real.exp (-γ / correlationLength lam₂)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  set trL := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin D × Fin D) ℂ ℂ)
  obtain ⟨C, hC, hG⟩ := IsIdempotentElem.exists_norm_trace_pow_sub_one_le_sq
    (isIdempotentElem_transferMatrix_fixedPointTensor hσ.posSemidef htr)
    (tr := Matrix.traceLinearMap (Fin D × Fin D) ℂ ℂ) (fun a b => Matrix.trace_mul_comm a b)
    (norm_nonneg trL) trL.le_opNorm (by
      have h := trace_transferMatrix_mixedMapLM_pow_eq_mpvOverlap (fixedPointTensor σ)
        (fixedPointTensor σ) 1
      rwa [pow_one, mpvOverlap_fixedPointTensor_self hσ.posSemidef htr] at h)
  -- Both distances are at most `K x^q` with `K = K_τ + K_ι + 1`.
  set K := Kt + Kι + 1
  refine ⟨C * K ^ 2, by positivity, fun q M hM2 hsmall => ?_⟩
  have hy : C * K ^ 2 * (M * (x ^ 2) ^ q) = C * (M * (K * x ^ q) ^ 2) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm q 2]; ring
  rw [hy] at hsmall ⊢
  set α := (Kraus.mixedMapLM (polarPosTensor (Kraus.block A q)) (fixedPointTensor σ) σ).trace
  have hα : (α.re : ℂ) = α := Complex.ext rfl (Complex.nonneg_iff.1
    (mixedMapLM_polarPosTensor_fixedPointTensor_trace_nonneg (Kraus.block A q) hσ.posSemidef)).2
  obtain ⟨hα1, hα2⟩ := mixedMapLM_polarPosTensor_fixedPointTensor_trace_geometry
    (Kraus.block A q) hσ.posSemidef htr (by
      rw [Kraus.transferMap_block, pow_apply_eq_iterate, Function.iterate_fixed hfix, htr])
  have h := hG (transferMatrix (Kraus.mixedMapLM (polarPosTensor (Kraus.block A q))
      (fixedPointTensor σ))) α.re (K * x ^ q) M hM2
    (by rw [hα]; exact transferMatrix_fixedPointTensor_mul_mul hσ.posSemidef _ _)
    ((hT q).trans (by gcongr; simp only [K]; linarith)) hα1
    (by
      have h2 := pow_le_pow_left₀ (norm_nonneg _)
        ((hι q).trans (show _ ≤ K * x ^ q by gcongr; simp only [K]; linarith)) 2
      rw [hα2]
      linarith only [h2, sq_nonneg (K * x ^ q)]) hsmall
  rw [Matrix.traceLinearMap_apply, trace_transferMatrix_mixedMapLM_pow_eq_mpvOverlap] at h
  refine le_trans ?_ h
  rw [norm_sub_rev]
  simpa using norm_sub_norm_le (1 : ℂ) _

/-- **One block, to second order.** In the setting of `exists_norm_polarPos_block_sub_le`,
with `0 < γ < 1` and `x = e^{-γ/ξ}`, there is `K ≥ 0` with
`‖φ_1(P_q)‖² - |⟨φ_1(P_∞)|φ_1(P_q)⟩|² ≤ K x^{2q}` for all `q`. The left side is at most
`‖φ_1(P_q) - φ_1(P_∞)‖²` since `φ_1(P_∞)` is a unit vector, and `φ_1` is linear. -/
theorem exists_norm_mpvState_sq_sub_norm_mpvOverlap_sq_le (A : MPSTensor d D)
    (hN : Kraus.IsNormal A) (hA : IsLeftCanonical A) {σ : Matrix (Fin D) (Fin D) ℂ}
    (hσ : σ.PosDef) (htr : σ.trace = 1) (hfix : Kraus.mapLM A σ = σ) {lam₂ : ℂ}
    (hlam : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖lam₂‖)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℕ,
      ‖mpvState (polarPosTensor (Kraus.block A q)) 1‖ ^ 2 -
          ‖mpvOverlap (polarPosTensor (Kraus.block A q)) (fixedPointTensor σ) 1‖ ^ 2 ≤
        K * (Real.exp (-γ / correlationLength lam₂) ^ 2) ^ q := by
  have := Matrix.neZero_of_trace_eq_one htr
  obtain ⟨Kμ, hKμ, hμ⟩ := exists_norm_map_polarPosTensor_sub_le A hN hA hσ htr hfix hlam hγ0 hγ
    (mpvStateOneLM (n := D * D) (D := D))
  refine ⟨Kμ ^ 2, by positivity, fun q => ?_⟩
  have hw : ‖mpvState (fixedPointTensor σ) 1‖ = 1 := by
    have h1 := ofReal_norm_mpvState_sq (fixedPointTensor σ) 1
    rw [mpvOverlap_fixedPointTensor_self hσ.posSemidef htr] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      (Complex.ofReal_injective (by rw [h1]; simp))
  have haw : mpvOverlap (polarPosTensor (Kraus.block A q)) (fixedPointTensor σ) 1 =
      ⟪mpvState (fixedPointTensor σ) 1, mpvState (polarPosTensor (Kraus.block A q)) 1⟫_ℂ := by
    rw [mpvOverlap_eq_star_mpvInner, mpvInner]; exact inner_conj_symm _ _
  have hdist : ‖mpvState (polarPosTensor (Kraus.block A q)) 1 -
      mpvState (fixedPointTensor σ) 1‖ ≤ Kμ * Real.exp (-γ / correlationLength lam₂) ^ q :=
    hμ q
  rw [haw]
  refine (norm_sq_sub_norm_inner_sq_le hw).trans ?_
  calc ‖mpvState (polarPosTensor (Kraus.block A q)) 1 - mpvState (fixedPointTensor σ) 1‖ ^ 2
      ≤ (Kμ * Real.exp (-γ / correlationLength lam₂) ^ q) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdist 2
    _ = Kμ ^ 2 * (Real.exp (-γ / correlationLength lam₂) ^ 2) ^ q := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm q 2]

end MPSTensor
