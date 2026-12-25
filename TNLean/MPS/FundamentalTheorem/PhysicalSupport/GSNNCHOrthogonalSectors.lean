/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.SimpleMPO.CommonWeightAbsorption
public import TNLean.MPS.Operator.Simple.CommutingForm
import TNLean.MPS.CanonicalForm.SimpleMPO.BNTProjectorSelection
import TNLean.MPS.Operator.PhysicalSector.GSNNCHSectorSum
import QICLean.Algebra.Word.OrderedProduct

/-!
# Orthogonal sector construction of the GSNNCH form

The GSNNCH form of Definition 4.8 is obtained by combining positive commuting
bond products supported on pairwise orthogonal one-site subspaces.  The natural
multiplicity of each sector remains outside its bond product.

## Main declarations

* `MPOTensor.OrthogonalCommutingSectorFamily`: orthogonally supported commuting
  bond products realizing a finite family of MPO tensors up to positive
  length-dependent scalars.
* `MPOTensor.OrthogonalCommutingSectorFamily.mpo_posSemidef_of_two_le`:
  every sector operator of length at least two is positive semidefinite.
* `MPOTensor.OrthogonalCommutingSectorFamily.isMPDO_of_mpo_one_pos`:
  one-site positivity completes the sector MPDO property.
* `MPOTensor.OrthogonalCommutingSectorFamily.toGSNNCHData`: the corresponding
  finite-chain GSNNCH sector decomposition.
* `MPOTensor.hasGSNNCHForm_of_orthogonalCommutingSectorFamily`: the outer-sector
  sum has the source GSNNCH form at every chain length at least two.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Definition 4.8 and Appendix C.2, equation `ApprhoNComm` (lines 1641--1665)
  and Proposition `prop3to4` (lines 1786--1796)

**Scope restriction (supplied orthogonal sectors):** CPSV16 Appendix C.2,
Proposition `prop3to4`, lines 1786--1796, starts from five blockwise identities;
the definitions and sufficient-condition theorems in this module assume a
supplied family of orthogonal projections, supported positive commuting bonds,
and positive proportional sector-product identities rather than deriving them
from those five identities. See
`docs/paper-gaps/cpsv16_gsnnch_sector_decomposition.tex`.
-/

@[expose] public section

open scoped ComplexOrder

namespace MPOTensor

variable {d g : ℕ} {dim : Fin g → ℕ}

/-- A finite family of positive commuting bond products supported on pairwise
orthogonal one-site subspaces, realizing each sector operator up to a positive
scalar at every chain length at least two.

This unifies the proportional sector form in arXiv:1606.00608, equation
`ApprhoNComm`, lines 1641--1665, with its scalar-one specialization used in the
outer-sector direct sum of Definition 4.8, lines 829--850. -/
structure OrthogonalCommutingSectorFamily
    (K : (s : Fin g) → MPOTensor d (dim s)) where
  /-- The one-site projection of each outer sector.
  Source: arXiv:1606.00608, lines 838--842 and 1641--1665. -/
  projection : Fin g → Matrix (Fin d) (Fin d) ℂ
  /-- Every outer-sector projection is orthogonal.
  Source: arXiv:1606.00608, lines 838--842. -/
  projection_isOrthogonal : ∀ s, IsOrthogonalProjection (projection s)
  /-- Distinct outer sectors have orthogonal one-site spaces.
  Source: arXiv:1606.00608, lines 838--842. -/
  projection_orthogonal : ∀ {s t}, s ≠ t → projection s * projection t = 0
  /-- The commuting bond of each sector.
  Source: arXiv:1606.00608, lines 843--850 and 1641--1665. -/
  bondData : Fin g → CommutingBond d
  /-- Each bond acts on the tensor square of its one-site sector.
  Source: arXiv:1606.00608, lines 838--850. -/
  bond_supported : ∀ s,
    twoSiteSectorProjection (projection s) * (bondData s).bond *
      twoSiteSectorProjection (projection s) = (bondData s).bond
  /-- Every sector MPO is a positive scalar multiple of the periodic product of
  its translated bond.
  Source: arXiv:1606.00608, equation `ApprhoNComm`, lines 1641--1665. -/
  realizes_mpo : ∀ s N (hN : 2 ≤ N),
    ∃ c : ℝ, 0 < c ∧ mpo (K s) N = (c : ℂ) • (bondData s).product hN

namespace OrthogonalCommutingSectorFamily

variable {K : (s : Fin g) → MPOTensor d (dim s)}

/-- A chosen positive proportionality constant realizing sector `s` at length `N`.
Source: arXiv:1606.00608, equation `ApprhoNComm`, lines 1641--1665. -/
noncomputable def scale (F : OrthogonalCommutingSectorFamily K)
    (s : Fin g) (N : ℕ) (hN : 2 ≤ N) : ℝ :=
  (F.realizes_mpo s N hN).choose

/-- The chosen sector proportionality constant is positive. -/
theorem scale_pos (F : OrthogonalCommutingSectorFamily K)
    (s : Fin g) (N : ℕ) (hN : 2 ≤ N) :
    0 < F.scale s N hN :=
  ((F.realizes_mpo s N hN).choose_spec).left

/-- Sector `s` at length `N` is `F.scale s N hN` times its commuting bond product. -/
theorem mpo_eq_scale_smul_product (F : OrthogonalCommutingSectorFamily K)
    (s : Fin g) (N : ℕ) (hN : 2 ≤ N) :
    mpo (K s) N = (F.scale s N hN : ℂ) • (F.bondData s).product hN :=
  ((F.realizes_mpo s N hN).choose_spec).right

/-- Every chain of length at least two in an orthogonal commuting sector family
is positive semidefinite. The positive commuting bond gives a positive product,
and the realization rescales it by a positive real number.

Source: arXiv:1606.00608, equation `ApprhoNComm`, lines 1641--1665. -/
theorem mpo_posSemidef_of_two_le
    (F : OrthogonalCommutingSectorFamily K)
    (s : Fin g) (N : ℕ) (hN : 2 ≤ N) :
    (mpo (K s) N).PosSemidef := by
  let B := F.bondData s
  have hproduct : (B.product hN).PosSemidef := by
    have h := (GSNNCHData.ofBond hN B.bond B.bond_pos
      (B.bond_comm hN _ _)).unnormalizedState_posSemidef
    rw [GSNNCHData.ofBond_unnormalizedState] at h
    exact h
  obtain ⟨c, hc, hreal⟩ := F.realizes_mpo s N hN
  rw [hreal]
  exact hproduct.smul (by exact_mod_cast hc.le)

/-- One-site positivity completes the positive commuting-product realization
to MPDO positivity at every nonempty chain length.

The commuting bond controls exactly the source-defined lengths $N \ge 2$; the
one-site case is therefore retained as the sharp additional boundary.

Source: arXiv:1606.00608, equation `ApprhoNComm`, lines 1641--1665. -/
theorem isMPDO_of_mpo_one_pos
    (F : OrthogonalCommutingSectorFamily K)
    (hOne : ∀ s, (mpo (K s) 1).PosSemidef) :
    ∀ s, IsMPDO (K s) := by
  intro s N hN
  by_cases hN1 : N = 1
  · subst N
    exact hOne s
  · exact F.mpo_posSemidef_of_two_le s N (by omega)

/-- The finite-chain GSNNCH decomposition determined by orthogonally supported
commuting sector bonds and their natural multiplicities, absorbing each sector's
positive length-dependent scalar into its bond.

Source: arXiv:1606.00608, Definition 4.8, lines 829--850. -/
noncomputable def toGSNNCHData (F : OrthogonalCommutingSectorFamily K)
    (multiplicity : Fin g → ℕ) (N : ℕ) (hN : 2 ≤ N) : GSNNCHData d N where
  hN := hN
  sectorCount := g
  multiplicity := multiplicity
  sectorProjection := F.projection
  sectorProjection_isOrthogonal := F.projection_isOrthogonal
  sectorProjection_orthogonal := fun hst ↦ F.projection_orthogonal hst
  bond := fun s ↦ (((F.scale s N hN) ^ (N : ℝ)⁻¹ : ℝ) : ℂ) • (F.bondData s).bond
  bond_pos := fun s ↦ (F.bondData s).bond_pos.smul
    (by exact_mod_cast Real.rpow_nonneg (F.scale_pos s N hN).le (N : ℝ)⁻¹)
  bond_supported := fun s ↦ by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [F.bond_supported s]
  neighboring_comm := fun s ↦ by
    simp only [ManyBody.placeAlong_smul, Matrix.mul_smul, Matrix.smul_mul]
    rw [(F.bondData s).bond_comm hN ⟨0, by omega⟩ ⟨1, by omega⟩]

/-- The sector product in the induced GSNNCH decomposition equals the sector MPO.

Source: arXiv:1606.00608, equation `rhoNCommv2`, lines 843--850. -/
@[simp] theorem toGSNNCHData_sectorProduct
    (F : OrthogonalCommutingSectorFamily K) (multiplicity : Fin g → ℕ)
    (N : ℕ) (hN : 2 ≤ N) (s : Fin g) :
    (F.toGSNNCHData multiplicity N hN).sectorProduct s = mpo (K s) N := by
  simp only [GSNNCHData.sectorProduct, GSNNCHData.bondAt, toGSNNCHData, ManyBody.placeAlong_smul]
  rw [List.prod_ofFn_smul]
  have hroot : (F.scale s N hN ^ (N : ℝ)⁻¹) ^ N = F.scale s N hN :=
    Real.rpow_inv_natCast_pow (F.scale_pos s N hN).le (by omega)
  rw [show (∏ _i : Fin N, (((F.scale s N hN) ^ (N : ℝ)⁻¹ : ℝ) : ℂ)) =
      ((((F.scale s N hN) ^ (N : ℝ)⁻¹) ^ N : ℝ) : ℂ) by simp, hroot]
  exact (F.mpo_eq_scale_smul_product s N hN).symm

/-- The unnormalized state of the induced GSNNCH decomposition is the
multiplicity-weighted sum of the sector MPOs.

Source: arXiv:1606.00608, Definition 4.8, lines 829--850. -/
theorem toGSNNCHData_unnormalizedState
    (F : OrthogonalCommutingSectorFamily K) (multiplicity : Fin g → ℕ)
    (N : ℕ) (hN : 2 ≤ N) :
    (F.toGSNNCHData multiplicity N hN).unnormalizedState =
      ∑ s : Fin g, (multiplicity s : ℂ) • mpo (K s) N := by
  rw [GSNNCHData.unnormalizedState]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [F.toGSNNCHData_sectorProduct multiplicity N hN s]
    rfl

end OrthogonalCommutingSectorFamily

/-- A multiplicity-weighted sum of orthogonally supported commuting sector
products has the GSNNCH form of arXiv:1606.00608, Definition 4.8, at every
chain length at least two.

Source: arXiv:1606.00608, Definition 4.8, lines 829--850. -/
theorem hasGSNNCHForm_of_orthogonalCommutingSectorFamily
    {D : ℕ} (M : MPOTensor d D) (K : (s : Fin g) → MPOTensor d (dim s))
    (multiplicity : Fin g → ℕ) (F : OrthogonalCommutingSectorFamily K)
    (hM : ∀ N : ℕ, 2 ≤ N →
      mpo M N = ∑ s : Fin g, (multiplicity s : ℂ) • mpo (K s) N) :
    HasGSNNCHForm M := by
  intro N hN
  refine ⟨F.toGSNNCHData multiplicity N hN, 1, by norm_num, ?_⟩
  rw [show ((1 : ℝ) : ℂ) = 1 by norm_num, one_smul]
  rw [F.toGSNNCHData_unnormalizedState, hM N hN]

/-- Once the absorbed BNT representatives have orthogonally supported
commuting bond products, the original tensor has the GSNNCH form with the BNT
copy numbers as its natural multiplicities.

Source: arXiv:1606.00608, Definition 4.8, lines 829--850. -/
theorem hasGSNNCHForm_of_commonWeightAbsorbedBasis
    {D : ℕ} (M : MPOTensor d D)
    (S : MPSTensor.SectorDecomposition (Fin d × Fin d))
    (hM : MPTensor.SameMPV₂Pos M S.toTensor)
    (hWeight : ∀ (s : Fin S.basisCount) (q q' : Fin (S.copies s)),
      S.weight s q = S.weight s q')
    (F : OrthogonalCommutingSectorFamily
      (fun s ↦ S.commonWeightAbsorbedBasis hWeight s)) :
    HasGSNNCHForm M := by
  apply hasGSNNCHForm_of_orthogonalCommutingSectorFamily M _ S.copies F
  intro N hN
  exact mpo_eq_sum_copies_smul_commonWeightAbsorbedBasis
    M S hM hWeight (by omega)

end MPOTensor
