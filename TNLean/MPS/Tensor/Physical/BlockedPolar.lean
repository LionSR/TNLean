/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Physical.Blocking
public import TNLean.MPS.Tensor.Physical.BlockingTransfer
public import TNLean.MPS.Tensor.Physical.PhysicalMatrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import QICLean.Analysis.FunctionalCalculus.MatrixPolar

/-!
# Polar decomposition of a blocked matrix product state tensor

A tensor `B : MPTensor α (Fin D)` is read as the linear map `ℂ^{D²} → ℂ^n` whose matrix is
`(B^i)_{αβ}`, with rows indexed by the physical index `i` and columns by the pair `(α, β)` of
virtual indices. The polar decomposition `B = V P` of that map (`Matrix.polarIso`,
`Matrix.polarPos`) splits `B` into

* a tensor `P` with physical dimension `D²` and bond dimension `D`, whose physical legs carry
  the rows of the positive semidefinite factor, and
* a partial isometry `V : ℂ^{D²} → ℂ^α` acting on the physical leg,

so that `B^i = ∑ₖ V_{ik} P^k`, that is, `B = MPSTensor.rotatePhysical V P`. This file records
the consequences used in the log-depth preparation of matrix product states: the transfer
operators of `B` and `P` coincide, and for `M` blocks of `q` sites of a tensor `A` the periodic
`qM`-site state of `A` equals `V^{⊗M}` applied to the periodic `M`-site state of `P`.

## Main declarations

* `MPSTensor.physicalMatrix` — the tensor as a matrix `ℂ^{D²} → ℂ^α`.
* `MPSTensor.transferMap_rotatePhysical_eq` — `E_{W·A} = E_A` whenever `Wᴴ W` fixes `A`, for
  a rectangular `W` acting on the physical leg through `MPSTensor.rotatePhysical`.
* `MPSTensor.polarPosTensor`, `MPSTensor.polarIsoMatrix` — the two polar factors of a tensor.
* `MPSTensor.rotatePhysical_polarIsoMatrix_polarPosTensor` — `B = V P`.
* `MPSTensor.polarIsoMatrix_rotatePhysical`, `MPSTensor.polarPosTensor_rotatePhysical`,
  `MPSTensor.polarSupportMatrix_rotatePhysical` — if `Wᴴ W` fixes `X`, then `W · X` has the
  polar factors `W V`, `P`, and `Π` of `X`; the `_comp_equiv` forms relabel the physical index.
* `MPSTensor.transferMap_polarPosTensor` — `E_B = E_P` (arXiv:2307.01696, eq. `eq:B_TM`,
  first equality).
* `MPSTensor.mpv_blockConfigEquiv_eq_sum_polar` — `|φ_N⟩ = (⊗ᵢ Vᵢ) |φ_pos⟩` for `N = qM`.

## References

* arXiv:2307.01696 (Malz, Styliaris, Wei, Cirac), eq. `eq:B` (the blocked tensor), paragraph
  "Approximation through the fixed-point state" (the polar decomposition `B = V P` and
  eq. `eq:B_TM`), eq. `eq:key_approximation` (the first equality `B = V P` in tensor form),
  and Supplemental Material, "Proof of Lemma 1 and extension to non-normal tensors"
  (`B = V P` with `V†V = Π`, and `|φ_N⟩ = (⊗ᵢ Vᵢ) ∑ⱼ βⱼ |v_{pos,j}⟩`).
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor

variable {α β : Type*} [Fintype α] [Fintype β] {D : ℕ}

/-! ### A tensor as a map from the virtual pair space to the physical space -/

omit [Fintype α] in
/-- An injective tensor (its matrices span the full matrix algebra) has an injective physical
matrix.

arXiv:2307.01696, footnote to "Approximation through the fixed-point state": the footnote
assumes `B` injective in the sense of Pérez-García et al.  This lemma records the standard
consequence that `B` is then injective as a map `ℂ^{D²} → ℂ^{d^q}`, which the polar
decomposition with `V†V = 1` needs; the footnote itself does not state this step. -/
theorem injective_physicalMatrix_mulVec_of_isInjective {A : MPTensor α (Fin D)}
    (hA : Kraus.IsInjective A) : Function.Injective (physicalMatrix A).mulVec := by
  suffices key : ∀ x, (physicalMatrix A).mulVec x = 0 → x = 0 by
    intro x y hxy
    exact sub_eq_zero.mp (key (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))
  intro x hx
  let f : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun Y => ∑ p : Fin D × Fin D, Y p.1 p.2 * x p
      map_add' := fun Y Z => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c Y => by simp [mul_assoc, Finset.mul_sum] }
  have hf : f = 0 := by
    refine LinearMap.ext_on_range hA fun i => ?_
    have := congrFun hx i
    simpa [f, Matrix.mulVec, dotProduct, physicalMatrix] using this
  funext p
  have := LinearMap.congr_fun hf (Matrix.single p.1 p.2 1)
  simpa [f, Matrix.single_apply, ← Prod.ext_iff, Finset.sum_ite_eq] using this

/-! ### Matrices acting on the physical leg -/

/-- The transfer operator of `W · A` in terms of the Gram matrix `Wᴴ W`. -/
theorem transferMap_rotatePhysical_apply (W : Matrix β α ℂ) (A : MPTensor α (Fin D))
    (X : Matrix (Fin D) (Fin D) ℂ) :
    Kraus.mapLM (rotatePhysical W A) X =
      ∑ l, (rotatePhysical (Wᴴ * W) A l) * X * (A l)ᴴ := by
  simp only [Kraus.transferMap_apply, rotatePhysical, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.conjTranspose_apply, smul_smul, mul_comm]

/-- If `Wᴴ W` fixes the tensor `A` on its physical leg, then `W · A` and `A` have the same
transfer operator.  This extends `MPSTensor.transferMap_kraus_isometry` (the case `Wᴴ W = 1`)
to partial isometries, as needed for non-injective tensors.

arXiv:2307.01696, eq. `eq:B_TM` (first equality) and Supplemental Material, "Proof of Lemma 1
and extension to non-normal tensors": `V†V = Π` and `Π P = P` give `E_{VP} = E_P`. -/
theorem transferMap_rotatePhysical_eq (W : Matrix β α ℂ) (A : MPTensor α (Fin D))
    (hW : rotatePhysical (Wᴴ * W) A = A) :
    Kraus.mapLM (rotatePhysical W A) = Kraus.mapLM A := by
  ext1 X
  rw [transferMap_rotatePhysical_apply, hW, Kraus.transferMap_apply]

/-! ### The polar factors of a tensor -/

/-- The identification of the `D²` virtual pair indices with `Fin (D * D)`, used as the
physical alphabet of the positive part. -/
def virtualPairEquiv (D : ℕ) : Fin (D * D) ≃ Fin D × Fin D :=
  finProdFinEquiv.symm

/-- The positive factor `P = (Bᴴ B)^{1/2}` of the polar decomposition of a tensor, as a
`D² × D²` matrix.

arXiv:2307.01696, paragraph "Approximation through the fixed-point state" and Supplemental
Material, "Proof of Lemma 1 and extension to non-normal tensors": `P : ℂ^{D²} → ℂ^{D²}`. -/
noncomputable def polarPosMatrix (B : MPTensor α (Fin D)) : Matrix (Fin (D * D)) (Fin (D * D)) ℂ :=
  (Matrix.polarPos (physicalMatrix B)).submatrix (virtualPairEquiv D) (virtualPairEquiv D)

/-- The positive factor read as a tensor with physical dimension `D²` and bond dimension `D`:
its `k`-th matrix is the `k`-th row of `P`.

arXiv:2307.01696, eq. `eq:key_approximation` and eq. `eq:phi_pos`: the tensor `P` generating
`|φ_pos⟩`. -/
noncomputable def polarPosTensor (B : MPTensor α (Fin D)) : MPSTensor (D * D) D :=
  ofPhysicalMatrix ((Matrix.polarPos (physicalMatrix B)).submatrix (virtualPairEquiv D) id)

/-- The partial isometry `V : ℂ^{D²} → ℂ^α` of the polar decomposition of a tensor.

arXiv:2307.01696, paragraph "Approximation through the fixed-point state" and Supplemental
Material, "Proof of Lemma 1 and extension to non-normal tensors". -/
noncomputable def polarIsoMatrix (B : MPTensor α (Fin D)) : Matrix α (Fin (D * D)) ℂ :=
  (Matrix.polarIso (physicalMatrix B)).submatrix id (virtualPairEquiv D)

/-- The projector `Π` onto the range of the positive factor of a tensor.

arXiv:2307.01696, Supplemental Material, "Proof of Lemma 1 and extension to non-normal
tensors". -/
noncomputable def polarSupportMatrix (B : MPTensor α (Fin D)) :
    Matrix (Fin (D * D)) (Fin (D * D)) ℂ :=
  (Matrix.polarSupport (physicalMatrix B)).submatrix (virtualPairEquiv D) (virtualPairEquiv D)

/-- The physical matrix of the positive-part tensor consists of the rows of `P`. -/
lemma physicalMatrix_polarPosTensor (B : MPTensor α (Fin D)) :
    physicalMatrix (polarPosTensor B) =
      (Matrix.polarPos (physicalMatrix B)).submatrix (virtualPairEquiv D) id := rfl

/-- The positive factor is positive semidefinite.

arXiv:2307.01696, Supplemental Material, "Proof of Lemma 1 and extension to non-normal
tensors": `P` is positive semidefinite. -/
theorem posSemidef_polarPosMatrix (B : MPTensor α (Fin D)) : (polarPosMatrix B).PosSemidef :=
  (Matrix.posSemidef_polarPos _).submatrix _

/-- **Polar decomposition of a tensor**: `B^i = ∑ₖ V_{ik} P^k`, that is, `B = V P`.

arXiv:2307.01696, paragraph "Approximation through the fixed-point state" and
eq. `eq:key_approximation` (first equality); Supplemental Material, "Proof of Lemma 1 and
extension to non-normal tensors". -/
theorem rotatePhysical_polarIsoMatrix_polarPosTensor (B : MPTensor α (Fin D)) :
    rotatePhysical (polarIsoMatrix B) (polarPosTensor B) = B := by
  apply physicalMatrix_injective
  rw [physicalMatrix_rotatePhysical, physicalMatrix_polarPosTensor, polarIsoMatrix,
    Matrix.submatrix_mul_equiv, Matrix.polarIso_mul_polarPos]
  rfl

/-- **Polar decomposition of a tensor**, partial-isometry relation: `Vᴴ V = Π`.

arXiv:2307.01696, Supplemental Material, "Proof of Lemma 1 and extension to non-normal
tensors": `V†V = Π`. -/
theorem conjTranspose_polarIsoMatrix_mul_polarIsoMatrix (B : MPTensor α (Fin D)) :
    (polarIsoMatrix B)ᴴ * polarIsoMatrix B = polarSupportMatrix B := by
  rw [polarIsoMatrix, Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ id _
    Function.bijective_id, Matrix.conjTranspose_polarIso_mul_polarIso, polarSupportMatrix]

/-- The support projector is Hermitian. -/
theorem isHermitian_polarSupportMatrix (B : MPTensor α (Fin D)) :
    (polarSupportMatrix B).IsHermitian :=
  (Matrix.isHermitian_polarSupport _).submatrix _

/-- The support projector is idempotent. -/
theorem polarSupportMatrix_mul_self (B : MPTensor α (Fin D)) :
    polarSupportMatrix B * polarSupportMatrix B = polarSupportMatrix B := by
  rw [polarSupportMatrix, Matrix.submatrix_mul_equiv, Matrix.polarSupport_mul_polarSupport]

/-- The support projector fixes the positive-part tensor on its physical leg: `Π P = P`. -/
theorem rotatePhysical_polarSupportMatrix (B : MPTensor α (Fin D)) :
    rotatePhysical (polarSupportMatrix B) (polarPosTensor B) = polarPosTensor B := by
  apply physicalMatrix_injective
  rw [physicalMatrix_rotatePhysical, physicalMatrix_polarPosTensor, polarSupportMatrix,
    Matrix.submatrix_mul_equiv, Matrix.polarSupport_mul_polarPos]

/-! ### The polar factors of a rotated tensor -/

/-- If `Wᴴ W` fixes `X` on its physical leg, then `W · X` and `X` have the same Gram matrix. -/
private lemma gram_physicalMatrix_rotatePhysical {W : Matrix β α ℂ}
    {X : MPTensor α (Fin D)} (h : rotatePhysical (Wᴴ * W) X = X) :
    (W * physicalMatrix X)ᴴ * (W * physicalMatrix X) = (physicalMatrix X)ᴴ * physicalMatrix X :=
  Matrix.gram_mul_eq_of_conjTranspose_mul_self_mul_eq (by
    rw [← physicalMatrix_rotatePhysical, h])

/-- **Polar factors of a rotated tensor**: if `Wᴴ W` fixes `X` on its physical leg, the partial
isometry of `W · X` is `W V`, for `V` the partial isometry of `X`. This holds when `W` is an
isometry, and when `W` is a partial isometry whose initial projector fixes the range of `X`.

Supplied step for arXiv:2307.01696, eq. (16) and the sentence before it: a layer of the tree,
acting inside its initial space, composes with the isometry ("to the same effect"). -/
theorem polarIsoMatrix_rotatePhysical {W : Matrix β α ℂ} {X : MPTensor α (Fin D)}
    (h : rotatePhysical (Wᴴ * W) X = X) :
    polarIsoMatrix (rotatePhysical W X) = W * polarIsoMatrix X := by
  rw [polarIsoMatrix, physicalMatrix_rotatePhysical,
    Matrix.polarIso_mul_of_gram_eq (gram_physicalMatrix_rotatePhysical h)]
  rfl

/-- **Polar factors of a rotated tensor**: if `Wᴴ W` fixes `X` on its physical leg, then `W · X`
has the positive-part tensor of `X`. -/
theorem polarPosTensor_rotatePhysical {W : Matrix β α ℂ} {X : MPTensor α (Fin D)}
    (h : rotatePhysical (Wᴴ * W) X = X) :
    polarPosTensor (rotatePhysical W X) = polarPosTensor X := by
  rw [polarPosTensor, physicalMatrix_rotatePhysical,
    Matrix.polarPos_mul_of_gram_eq (gram_physicalMatrix_rotatePhysical h), polarPosTensor]

/-- **Polar factors of a rotated tensor**: if `Wᴴ W` fixes `X` on its physical leg, then `W · X`
has the support projector of `X`. -/
theorem polarSupportMatrix_rotatePhysical {W : Matrix β α ℂ} {X : MPTensor α (Fin D)}
    (h : rotatePhysical (Wᴴ * W) X = X) :
    polarSupportMatrix (rotatePhysical W X) = polarSupportMatrix X := by
  rw [polarSupportMatrix, physicalMatrix_rotatePhysical,
    Matrix.polarSupport_mul_of_gram_eq (gram_physicalMatrix_rotatePhysical h), polarSupportMatrix]

omit [Fintype β] in
/-- Relabelling the physical index by a bijection is the rotation by a permutation matrix. -/
private lemma rotatePhysical_one_submatrix [DecidableEq α] (X : MPTensor α (Fin D)) (e : β ≃ α) :
    rotatePhysical ((1 : Matrix α α ℂ).submatrix e id) X = fun i => X (e i) := by
  funext i
  simp [rotatePhysical, Matrix.one_apply]

/-- The permutation matrix of a bijection is an isometry, so it fixes every tensor. -/
private lemma rotatePhysical_conjTranspose_one_submatrix_mul [DecidableEq α]
    (X : MPTensor α (Fin D))
    (e : β ≃ α) :
    rotatePhysical (((1 : Matrix α α ℂ).submatrix e id)ᴴ *
      (1 : Matrix α α ℂ).submatrix e id) X = X := by
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one, Matrix.submatrix_mul_equiv,
    Matrix.mul_one, Matrix.submatrix_id_id, rotatePhysical_one]

/-- Relabelling the physical index of a tensor by a bijection relabels the rows of its partial
isometry. -/
theorem polarIsoMatrix_comp_equiv (X : MPTensor α (Fin D)) (e : β ≃ α) :
    polarIsoMatrix (fun i => X (e i)) = (polarIsoMatrix X).submatrix e id := by
  change (Matrix.polarIso ((physicalMatrix X).submatrix e id)).submatrix id _ = _
  rw [Matrix.polarIso_submatrix_equiv]
  rfl

/-- Relabelling the physical index of a tensor by a bijection does not change its positive-part
tensor. -/
theorem polarPosTensor_comp_equiv (X : MPTensor α (Fin D)) (e : β ≃ α) :
    polarPosTensor (fun i => X (e i)) = polarPosTensor X := by
  classical
  rw [← rotatePhysical_one_submatrix,
    polarPosTensor_rotatePhysical (rotatePhysical_conjTranspose_one_submatrix_mul X e)]

/-- Relabelling the physical index of a tensor by a bijection does not change its support
projector. -/
theorem polarSupportMatrix_comp_equiv (X : MPTensor α (Fin D)) (e : β ≃ α) :
    polarSupportMatrix (fun i => X (e i)) = polarSupportMatrix X := by
  classical
  rw [← rotatePhysical_one_submatrix,
    polarSupportMatrix_rotatePhysical (rotatePhysical_conjTranspose_one_submatrix_mul X e)]

/-- **Transfer identity** `E_B = E_P`.

arXiv:2307.01696, eq. `eq:B_TM`, first equality (stated there for injective `B`; it holds for
every tensor since `V†V = Π` and `Π P = P`, as in the Supplemental Material, "Proof of
Lemma 1 and extension to non-normal tensors"). -/
theorem transferMap_polarPosTensor (B : MPTensor α (Fin D)) :
    Kraus.mapLM (polarPosTensor B) = Kraus.mapLM B := by
  conv_rhs => rw [← rotatePhysical_polarIsoMatrix_polarPosTensor B]
  rw [transferMap_rotatePhysical_eq]
  rw [conjTranspose_polarIsoMatrix_mul_polarIsoMatrix, rotatePhysical_polarSupportMatrix]

/-- For an injective tensor, `V` is an isometry, `Vᴴ V = 1`.

arXiv:2307.01696, paragraph "Approximation through the fixed-point state": for injective `B`,
`V†V = 1_{D²}`. -/
theorem isIsometry_polarIsoMatrix_of_isInjective {B : MPTensor α (Fin D)}
    (hB : Kraus.IsInjective B) : (polarIsoMatrix B).IsIsometry := by
  rw [Matrix.IsIsometry, conjTranspose_polarIsoMatrix_mul_polarIsoMatrix, polarSupportMatrix,
    Matrix.polarSupport_eq_one_of_injective _ (injective_physicalMatrix_mulVec_of_isInjective hB),
    Matrix.submatrix_one_equiv]

/-- For an injective tensor, the positive factor is positive definite.

arXiv:2307.01696, paragraph "Approximation through the fixed-point state": for injective `B`,
`P > 0`. -/
theorem posDef_polarPosMatrix_of_isInjective {B : MPTensor α (Fin D)}
    (hB : Kraus.IsInjective B) : (polarPosMatrix B).PosDef :=
  (Matrix.posDef_polarPos_of_injective _
    (injective_physicalMatrix_mulVec_of_isInjective hB)).submatrix (virtualPairEquiv D).injective

/-! ### Blocked tensors -/

/-- **Transfer identity for the blocked tensor**: `E_P = E_B = E_A^q`.

arXiv:2307.01696, text after eq. `eq:B` (`E_B = E_A^q`) and eq. `eq:B_TM` (first equality). -/
theorem transferMap_polarPosTensor_block (A : MPTensor α (Fin D)) (q : ℕ) :
    Kraus.mapLM (polarPosTensor (Kraus.block A q)) = Kraus.mapLM A ^ q := by
  rw [transferMap_polarPosTensor, Kraus.transferMap_block]

/-- **Polar form of the blocked periodic state**: for `N = qM` sites, the periodic state of
`A` equals `V^{⊗M}` applied to the periodic `M`-site state of the positive-part tensor `P` of
the `q`-site blocked tensor.

arXiv:2307.01696, eq. `eq:B`, eq. `eq:key_approximation` (first equality), and eq. `eq:phi_pos`
(the state `|φ_pos⟩` of the positive parts): before normalization, `|φ_N⟩` is
`(⊗_{i=1}^{N/q} Vᵢ) |φ_pos⟩`. This is the identity
`|φ_N⟩ = (1/c_N) (⊗_{i=1}^{N/q} Vᵢ) ∑ⱼ βⱼ |v_{pos,j}⟩` of the Supplemental Material, "Proof of
Lemma 1 and extension to non-normal tensors", with the positive-part tensor kept whole rather
than split into its normal blocks. -/
theorem mpv_blockConfigEquiv_eq_sum_polar (A : MPTensor α (Fin D)) (q M : ℕ)
    (σ : Fin M → Fin q → α) :
    mpv A (Kraus.blockConfigEquiv α M q σ) =
      ∑ τ : Fin M → Fin (D * D),
        (∏ j, polarIsoMatrix (Kraus.block A q) (σ j) (τ j)) *
          mpv (polarPosTensor (Kraus.block A q)) τ := by
  rw [← mpv_rotatePhysical, rotatePhysical_polarIsoMatrix_polarPosTensor]
  simp only [mpv, coeff, Kraus.ofFn_blockConfigEquiv, Kraus.evalWord_block]

end MPSTensor
