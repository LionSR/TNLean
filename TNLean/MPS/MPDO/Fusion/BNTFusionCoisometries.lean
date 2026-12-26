/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Fusion.BNTFusionIsometries
public import TNLean.MPS.MPDO.Fusion.FusionIsometryChannels

/-!
# Fusion coisometries onto the active product sectors

The product of two vertically read normal sectors may have a common zero
corner. The fusion map of arXiv:1606.00608, Theorem 4.14(iii), is therefore a
coisometry from the product bond space onto the direct sum of its nonzero
canonical sectors. The forward conjugation identity describes the retained
part, while the reverse identity states that the omitted corner is zero.

The structure below records these three properties separately:
\[
  UU^\dagger=1,\qquad
  U P^{ij}U^\dagger=D^{ij},\qquad
  P^{ij}=U^\dagger D^{ij}U.
\]
It permits an empty retained sum when the product tensor is zero.

## Main definitions

* `MPOTensor.BNTFusionCoisometryFamily`: positive weighted fusion of labelled
  tensors onto their active product sectors.

## Main results

* `BNTFusionCoisometryFamily.fusionCoisometry_mul_mulTensor`: the left zipper
  identity.
* `BNTFusionCoisometryFamily.mulTensor_mul_fusionCoisometry_conjTranspose`:
  the right zipper identity.
* `BNTFusionCoisometryFamily.toFusionIsometries`: the adjoints of the rows of
  the coisometries are fusion isometries weighted by the entries of `χ`.
* `BNTFusionCoisometryFamily.mpo_mul_mpo_eq_sum`: the positive-length
  closed-word product law.
* `BNTFusionCoisometryFamily.toBNTFusionIsometryFamily_of_fullSupport`: passage
  to the stronger column-isometry structure under an explicit full-support
  identity.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Theorem 4.14(iii), lines 986--993, and Appendix C.4, lines 2020--2029
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder Kronecker

namespace MPOTensor

/-- A positive weighted fusion decomposition onto the active product sectors.

For each pair of labels, the map is a coisometry from the product bond space
onto the retained direct sum. Both the forward conjugation and reverse
reconstruction identities are included, so a common zero corner may be
discarded but no nonzero part may be lost.

Source: arXiv:1606.00608, Theorem 4.14(iii), lines 986--993, and Appendix C.4,
lines 2020--2029 of `Papers/1606.00608/MPDO-22-12-17-2.tex`.

**Local fix (Figure-11 fusion coisometry):** The source uses the retained-row
orientation of Proposition 4.13. Thus its fusion map satisfies
$UU^\dagger=1$, while $U^\dagger U$ is the active-support projection.
Documented in `docs/paper-gaps/cpsv16_figure11_fusion_coisometry.tex`. -/
structure BNTFusionCoisometryFamily (Λ : Type*) [Fintype Λ] [DecidableEq Λ]
    (p : ℕ) where
  /-- Bond dimension of the tensor carrying each label. -/
  bondDim : Λ → ℕ
  /-- The labelled tensors, with common physical dimension `p`. -/
  tensor : ∀ γ : Λ, MPOTensor p (bondDim γ)
  /-- The positive diagonal multiplicity matrices. -/
  chi : DiagonalChiFamily Λ
  /-- Every retained diagonal entry is positive. Empty multiplicity spaces are
  permitted. -/
  posEntries : chi.PosEntries
  /-- The map from a product bond space onto its retained direct sum. -/
  fusionCoisometry : ∀ α β : Λ,
    Matrix ((γ : Λ) × (Fin (chi.dim α β γ) × Fin (bondDim γ)))
      (Fin (bondDim α * bondDim β)) ℂ
  /-- Each fusion map is a coisometry onto the retained direct sum. -/
  coisometry : ∀ α β : Λ,
    fusionCoisometry α β * (fusionCoisometry α β)ᴴ = 1
  /-- The retained direct sum reconstructs every product letter; equivalently,
  the omitted common corner is zero. -/
  reconstruction : ∀ (α β : Λ) (i j : Fin p),
    (mulTensor (tensor α) (tensor β)) (i, j) =
      (fusionCoisometry α β)ᴴ *
        (Matrix.blockDiagonal' fun γ => chi.matrix α β γ ⊗ₖ tensor γ (i, j)) *
        fusionCoisometry α β

namespace BNTFusionCoisometryFamily

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {p : ℕ}
variable (Fam : BNTFusionCoisometryFamily Λ p)

/-- The fusion coisometry carries every product letter to its retained
weighted direct sum. -/
theorem fusionCoisometry_mul_mulTensor (α β : Λ) (i j : Fin p) :
    Fam.fusionCoisometry α β * mulTensor (Fam.tensor α) (Fam.tensor β) (i, j) =
      (Matrix.blockDiagonal' fun γ =>
        Fam.chi.matrix α β γ ⊗ₖ Fam.tensor γ (i, j)) *
        Fam.fusionCoisometry α β := by
  rw [Fam.reconstruction]
  simp only [← Matrix.mul_assoc, Fam.coisometry, Matrix.one_mul]

/-- Every product letter carries the adjoint fusion coisometry to its retained
weighted direct sum. -/
theorem mulTensor_mul_fusionCoisometry_conjTranspose
    (α β : Λ) (i j : Fin p) :
    mulTensor (Fam.tensor α) (Fam.tensor β) (i, j) *
        (Fam.fusionCoisometry α β)ᴴ =
      (Fam.fusionCoisometry α β)ᴴ *
        Matrix.blockDiagonal' fun γ =>
          Fam.chi.matrix α β γ ⊗ₖ Fam.tensor γ (i, j) := by
  rw [Fam.reconstruction]
  simp only [Matrix.mul_assoc, Fam.coisometry, Matrix.mul_one]

/-- Conjugation onto the retained space gives the positive weighted direct
sum, letter by letter. -/
theorem fusion (α β : Λ) (i j : Fin p) :
    Fam.fusionCoisometry α β * mulTensor (Fam.tensor α) (Fam.tensor β) (i, j) *
        (Fam.fusionCoisometry α β)ᴴ =
      Matrix.blockDiagonal' fun γ => Fam.chi.matrix α β γ ⊗ₖ Fam.tensor γ (i, j) := by
  rw [Fam.fusionCoisometry_mul_mulTensor, Matrix.mul_assoc, Fam.coisometry, Matrix.mul_one]

private theorem coe_re_entry {α β γ : Λ} (x : Fin (Fam.chi.dim α β γ)) :
    ((Fam.chi.entry α β γ x).re : ℂ) = Fam.chi.entry α β γ x :=
  Complex.ext rfl (Complex.pos_iff.1 (Fam.posEntries α β γ x)).2

/-- The adjoints of the rows of a fusion coisometry, one for each retained copy `x` of a label
`γ`, are isometries with pairwise orthogonal ranges, and with the diagonal entries of `χ_{α,β,γ}`
as weights they decompose the products of the labelled tensors.

Source: arXiv:1606.00608, Theorem 4.14(iii), lines 986--993. -/
noncomputable def toFusionIsometries :
    FusionIsometries Fam.tensor fun α β γ ↦ Fin (Fam.chi.dim α β γ) where
  weight {α β γ} x := (Fam.chi.entry α β γ x).re
  weight_pos x := (Complex.pos_iff.1 (Fam.posEntries _ _ _ x)).1
  iso {α β γ} x := (Fam.fusionCoisometry α β)ᴴ.submatrix finProdFinEquiv fun q ↦ ⟨γ, x, q⟩
  iso_conjTranspose_mul_self {α β γ} x := by
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose,
      Matrix.submatrix_mul_equiv, Fam.coisometry]
    exact Matrix.submatrix_one _ fun _ _ h ↦ by simpa using h
  iso_conjTranspose_mul_of_ne {α β} p q hpq := by
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose,
      Matrix.submatrix_mul_equiv, Fam.coisometry]
    ext a b
    refine Matrix.one_apply_ne fun h ↦ hpq ?_
    obtain ⟨γ, x⟩ := p
    obtain ⟨δ, y⟩ := q
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    exact congrArg _ (Prod.ext_iff.1 (eq_of_heq h)).1
  sum_kronecker α β h k := by
    have hrec := congrArg (Matrix.submatrix · finProdFinEquiv finProdFinEquiv)
      (Fam.reconstruction α β h k)
    simp only [mulTensor_apply, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
      Matrix.submatrix_id_id] at hrec
    rw [hrec]
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_sigma, Fintype.sum_prod_type, Fam.coe_re_entry]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Fintype.sum_eq_single γ fun δ hδ ↦ by simp [Matrix.blockDiagonal'_apply_ne _ _ _ hδ],
      Fintype.sum_eq_single x fun y hy ↦ by
        simp [Matrix.blockDiagonal'_apply_eq, DiagonalChiFamily.matrix, hy]]
    simp only [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply, DiagonalChiFamily.matrix,
      Matrix.diagonal_apply_eq, Finset.sum_mul, Finset.mul_sum, smul_eq_mul, star_star]
    exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- For every positive chain length, the product of two labelled closed-chain
operators is the sum over retained labels with coefficients
$\operatorname{tr}(\chi_{\alpha,\beta,\gamma}^L)$.

Source: CPSV16, Appendix C.4, lines 2020--2029. -/
theorem mpo_mul_mpo_eq_sum (L : ℕ) (hL : 0 < L) (α β : Λ) :
    mpo (Fam.tensor α) L * mpo (Fam.tensor β) L =
      ∑ γ : Λ, Fam.chi.tracePowerCoeff α β γ L • mpo (Fam.tensor γ) L := by
  rw [Fam.toFusionIsometries.mpo_mul_mpo hL]
  refine Finset.sum_congr rfl fun γ _ ↦ congrArg (· • _) (Finset.sum_congr rfl fun x _ ↦ ?_)
  exact congrArg (· ^ L) (Fam.coe_re_entry x)

/-- The concrete closed-chain operator family carried by a fusion
coisometry family.

Source: arXiv:1606.00608, lines 962--966. -/
noncomputable def toOperatorFamily :
    BNTLabelOperatorFamily Λ
      (fun L ↦ Matrix (Fin L → Fin p) (Fin L → Fin p) ℂ) :=
  ⟨fun L γ ↦ mpo (Fam.tensor γ) L⟩

@[simp] lemma toOperatorFamily_operator (L : ℕ) (γ : Λ) :
    Fam.toOperatorFamily.operator L γ = mpo (Fam.tensor γ) L := rfl

/-- A fusion coisometry family satisfies the same-length product law with
the coefficients determined by its positive diagonal chi matrices.

Source: CPSV16, Theorem 4.14(ii)--(iii), lines 976--993, and Appendix C.4,
lines 2020--2029. -/
theorem toOperatorFamily_hasSameLengthProductForm :
    Fam.toOperatorFamily.HasSameLengthProductForm
      (BNTLabelCoefficientFamily.ofChi Fam.chi) := by
  intro L hL α β
  simpa [toOperatorFamily_operator, BNTLabelCoefficientFamily.ofChi_coeff]
    using Fam.mpo_mul_mpo_eq_sum L hL α β

/-- The source-faithful active-support fusion clause, together with its
idempotent trace-scalar law, implies the BNT algebra clause.

Source: CPSV16, Theorem 4.14(ii)--(iii), lines 972--993, and Appendix C.4,
lines 1929--1947 and 2020--2046. -/
noncomputable def toBNTAlgebraClause
    (m : BNTLabelTraceScalarFamily Λ)
    (hIdempotent :
      m.HasIdempotentCoefficientForm (BNTLabelCoefficientFamily.ofChi Fam.chi)) :
    BNTAlgebraClause (BNTLabelCoefficientFamily.ofChi Fam.chi)
      Fam.toOperatorFamily m where
  positiveChi := PositiveBNTLabelChiTracePowerForm.ofChi Fam.chi Fam.posEntries
  sameLengthProduct := Fam.toOperatorFamily_hasSameLengthProductForm
  idempotent := hIdempotent

/-- Under the additional assertion that every active-support projection is the
identity, an active fusion coisometry gives the stronger full-support fusion
family. -/
noncomputable def toBNTFusionIsometryFamily_of_fullSupport
    (hfull : ∀ α β : Λ,
      (Fam.fusionCoisometry α β)ᴴ * Fam.fusionCoisometry α β = 1) :
    BNTFusionIsometryFamily Λ (Fin p) where
  bondDim := Fam.bondDim
  tensor := Fam.tensor
  chi := Fam.chi
  posEntries := Fam.posEntries
  fusionIsometry := Fam.fusionCoisometry
  isometry := hfull
  fusion := Fam.fusion

end BNTFusionCoisometryFamily

end MPOTensor
