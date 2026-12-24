/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GHZ
public import TNLean.MPS.Transfer.RenormalizationFixedPoint.Defs
public import TNLean.MPS.Tensor.Gauge.OnSiteSymmetry
public import QICLean.Representation.ZMod2Representation

/-!
# GHZ state as a Matrix Product State

This module defines the GHZ (Greenberger-Horne-Zeilinger) state as a concrete
MPS tensor with physical dimension `d = 2` and bond dimension `D = 2`, and
proves its key properties.

## Main definitions

* `ghzTensor` : the GHZ MPS tensor with `A⁰ = |0⟩⟨0|` and `A¹ = |1⟩⟨1|`
* `ghzSectorTensor` : either one-dimensional injective sector of the GHZ tensor
* `z2PhysicalAction` : the Z₂ on-site representation via Pauli X

## Main results

* `ghz_isTransferIdempotent` : the GHZ tensor is a renormalization fixed point
* `ghz_not_isInjective` : the GHZ tensor is not injective
* `ghzSectorTensor_isInjective` : each one-dimensional GHZ sector is injective
* `mpv_ghzSectorTensor` : the periodic vector of a GHZ sector is the constant configuration
* `ghz_isOnSiteSymmetric_Z2` : the GHZ tensor is on-site symmetric under Z₂
* `ghz_virtual_Z2_symmetric` : the virtual Z₂ symmetry, with σz commuting with every
  GHZ matrix
* `ghz_orderParam_fixed` : the order parameter σz is a fixed point of the transfer map,
  the signature of long-range ferromagnetic order

## References

* RMP review (arXiv:2011.12127) Example III.1
* Perez-Garcia et al. (arXiv:quant-ph/0608197) Section 4.1
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators
open Matrix Finset MPSTensor

namespace MPSTensor

/-! ### Shared auxiliary lemmas for MPS examples -/

/-- The Pauli X (swap / bit-flip) matrix `σx = !![0, 1; 1, 0]`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i.val + j.val = 1 then 1 else 0

/-- The Pauli \(X\) matrix, written out. -/
theorem pauliX_literal : pauliX = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX]

lemma pauliX_sq : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliX, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Definition -/

/-! ### Transfer map and RFP -/

/-- The transfer map of the GHZ tensor extracts the diagonal:
$\mathcal{E}_A(X)_{ij} = \delta_{ij} X_{ij}$. -/
private lemma ghz_transferMap_entry (X : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (Kraus.mapLM ghzTensor X) i j = if i = j then X i j else 0 := by
  simp only [Kraus.transferMap_apply, Fin.sum_univ_two, ghzTensor_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Pi.single_apply,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

/-- The transfer map of the GHZ tensor is idempotent: `E² = E`. -/
theorem ghz_transferMap_idempotent :
    Kraus.mapLM ghzTensor ∘ₗ Kraus.mapLM ghzTensor =
      Kraus.mapLM ghzTensor := by
  ext X i j : 3
  simp only [LinearMap.comp_apply]
  rw [ghz_transferMap_entry, ghz_transferMap_entry]
  split <;> simp [*]

/-- The GHZ tensor is a renormalization fixed point. -/
theorem ghz_isTransferIdempotent : IsTransferIdempotent ghzTensor := ghz_transferMap_idempotent

/-! ### Non-injectivity -/

/-- The GHZ tensor is **not** injective: span({A⁰, A¹}) is the 2-dimensional space
of diagonal matrices, not the full 4-dimensional matrix algebra. -/
theorem ghz_not_isInjective : ¬ Kraus.IsInjective ghzTensor :=
  -- Every element of the span has zero off-diagonal entries.
  Kraus.not_isInjective_of_linearMap (Matrix.entryLinearMap ℂ ℂ 0 1)
    (fun k => by simp [ghzTensor])
    (Matrix.of fun _ _ : Fin 2 => (1 : ℂ)) (by simp)

/-! ### Z₂ on-site symmetry -/

/-- The Z₂ on-site representation via Pauli X: the identity element acts as the
identity matrix, the generator acts as $\sigma_x$. -/
noncomputable def z2PhysicalAction :
    Multiplicative (ZMod 2) →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else pauliX
  map_one' := by simp [toAdd_one]
  map_mul' a b := by
    rcases Multiplicative.zmod2_cases a with rfl | rfl <;>
      rcases Multiplicative.zmod2_cases b with rfl | rfl <;>
      simp [toAdd_ofAdd, ZMod.zmod2_one_add_one, pauliX_sq]

/-- The virtual gauge `σx`. -/
noncomputable def clusterGaugeX : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero pauliX (by
    simp only [Matrix.det_fin_two, pauliX, Matrix.of_apply]; norm_num)

@[simp] lemma swapGL_val :
    (clusterGaugeX : Matrix (Fin 2) (Fin 2) ℂ) = pauliX :=
  Matrix.GeneralLinearGroup.val_mkOfDetNeZero _ _

lemma swapGL_inv_val :
    ((clusterGaugeX⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = pauliX := by
  rw [Matrix.GeneralLinearGroup.coe_inv, swapGL_val]
  exact Matrix.inv_eq_right_inv pauliX_sq

/-- The Z₂ twist at the generator swaps A⁰ ↔ A¹. -/
private lemma ghz_twisted_generator_eq (i : Fin 2) :
    twistedTensor ghzTensor z2PhysicalAction (Multiplicative.ofAdd 1) i =
      ghzTensor (Fin.rev i) := by
  simp only [twistedTensor, z2PhysicalAction, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd, Fin.sum_univ_two]
  fin_cases i <;>
    ext a b <;> simp [pauliX, Matrix.of_apply, ghzTensor, Matrix.diagonal_apply,
      Pi.single_apply, Fin.rev]

/-- The swapped GHZ tensor is gauge equivalent to the original via σx. -/
private lemma ghz_gaugeEquiv_twisted :
    GaugeEquiv ghzTensor
      (twistedTensor ghzTensor z2PhysicalAction (Multiplicative.ofAdd 1)) := by
  refine ⟨clusterGaugeX, fun i => ?_⟩
  rw [ghz_twisted_generator_eq]
  rw [swapGL_inv_val, swapGL_val]
  ext a b
  simp only [ghzTensor, Matrix.diagonal_apply, Pi.single_apply, Fin.rev]
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [pauliX, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- The GHZ tensor is on-site symmetric under Z₂ = {1, σx}. -/
theorem ghz_isOnSiteSymmetric_Z2 :
    IsOnSiteSymmetric ghzTensor z2PhysicalAction := by
  intro g
  rcases Multiplicative.zmod2_cases g with rfl | rfl
  · rw [twistedTensor_one]; exact fun _ _ => rfl
  · exact ghz_gaugeEquiv_twisted.sameMPV

/-! ### Virtual Z₂ symmetry and the symmetry-breaking order parameter

The GHZ tensor is the standard example of a symmetry-broken phase.  The on-site
physical symmetry $\sigma_x$ swaps its two one-dimensional injective blocks
$A^0 \leftrightarrow A^1$ (see `ghz_twisted_generator_eq`).  Dually, since both
matrices are diagonal they commute with the diagonal operator $\sigma_z$ on the
bond (virtual) space, a virtual Z₂ symmetry that acts on each block by a phase.
This virtual symmetry, together with $\sigma_z$ being a fixed point of the
transfer map, are the transfer-matrix fingerprints of long-range order. -/

/-- The Pauli Z matrix `σz = diag(1, -1)` on the bond space. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, -1]

lemma pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Each GHZ matrix commutes with `σz`: both `A⁰` and `A¹` are diagonal. -/
private lemma ghz_pauliZ_commutes (i : Fin 2) :
    pauliZ * ghzTensor i = ghzTensor i * pauliZ := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [pauliZ, ghzTensor, Matrix.mul_apply, Matrix.diagonal, Pi.single_apply]

/-- The virtual Z₂ representation on the bond space: the identity acts as `1` and
the generator as `σz = diag(1, -1)`. -/
noncomputable def ghzVirtualZ2Action :
    Multiplicative (ZMod 2) →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else pauliZ
  map_one' := by simp [toAdd_one]
  map_mul' a b := by
    rcases Multiplicative.zmod2_cases a with rfl | rfl <;>
      rcases Multiplicative.zmod2_cases b with rfl | rfl <;>
      simp [toAdd_ofAdd, ZMod.zmod2_one_add_one, pauliZ_sq]

/-- The virtual Z₂ symmetry of the GHZ tensor: `σz` commutes with every GHZ
matrix.  A non-scalar matrix commuting with all `Aⁱ` is the hallmark of a
non-injective (Z₂-injective) tensor: the on-site `σx` swaps the two injective
blocks, while `σz` acts on each block by a phase. -/
theorem ghz_virtual_Z2_symmetric (i : Fin 2) :
    Commute (ghzVirtualZ2Action (Multiplicative.ofAdd 1)) (ghzTensor i) := by
  have hgen : ghzVirtualZ2Action (Multiplicative.ofAdd 1) = pauliZ := by
    simp [ghzVirtualZ2Action]
  rw [Commute, SemiconjBy, hgen]
  exact ghz_pauliZ_commutes i

/-- The order parameter `σz` is a fixed point of the GHZ transfer map (eigenvalue
one).  A primitive (injective) tensor has a one-dimensional transfer-map
fixed-point space, spanned by a positive matrix that equals the identity only in
a normalized gauge; the GHZ transfer map fixes the additional non-scalar operator
`σz`, the extra non-decaying mode responsible for its long-range ferromagnetic
order. -/
theorem ghz_orderParam_fixed :
    Kraus.mapLM ghzTensor (!![(1 : ℂ), 0; 0, -1]) = !![(1 : ℂ), 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ghzTensor, Fin.sum_univ_two, Matrix.diagonal,
      Pi.single_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

end MPSTensor
