/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.FunctionalCalculus.MatrixPolar
public import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.BlockedRegionLeftInverse
public import TNLean.PEPS.ParentHamiltonian.Region.RegionReducedDensity

/-!
# The bulk-boundary correspondence of a region

Contract the tensors of a region `R` of a PEPS, and those of its complement, to two matrices
`a σ μ` and `b τ μ`, where `μ` runs over the configurations of the bonds that are cut. The state is
`∑ μ, a σ μ * b τ μ`. The polar decompositions `a = U |a|`, `b = V |b|` give the reduced density
`ρ = U σ_∂ Uᴴ` with the boundary density `σ_∂ = |a| conj(|b|²) |a|` on the cut bonds. All
expectation values of observables of `R` are expectation values of the compressed observables
`Uᴴ X U` in `σ_∂`, and `ρ` and `σ_∂` have the same nonzero spectrum.

This holds for every finite graph, tensor and region. The matrix `U` is a partial isometry: `Uᴴ U`
is the projection onto the support of `aᴴ a`, and it is the identity exactly where the source calls
`U` an isometry, for a region with injective `a`. In general the compressed operators commute with
this projection, which is the superselection rule at the boundary. The adjoint of the `U_R` of the
source is `U` here; the source uses both conventions.

**Local fix (partial isometry):** the source prints an isometry for every region, which would need
the physical dimension of `R` to be at least the dimension of the boundary; see
`docs/paper-gaps/cpgsv21_boundary_partial_isometry.tex`.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, Section III.A, lines 700, 761–799, 819 and 855]
-/

@[expose] public section

open Matrix Polynomial
open scoped ComplexOrder

namespace TNLean.PEPS

section Cut

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]

/-- The boundary density `|a| conj(|b|²) |a|` of the bipartite vector with the coefficients
`∑ μ, a σ μ * b τ μ`. Source: CPGSV21, line 799. -/
noncomputable def cutBoundaryDensity (a : Matrix m k ℂ) (b : Matrix n k ℂ) : Matrix k k ℂ :=
  polarPos a * (polarPos b * polarPos b).map star * polarPos a

variable (a : Matrix m k ℂ) (b : Matrix n k ℂ)

private lemma map_star_sq : (polarPos b * polarPos b).map star = bᵀ * (bᵀ)ᴴ := by
  rw [polarPos_mul_polarPos]
  ext i j
  simp [Matrix.mul_apply, mul_comm]

private lemma polarIso_mul_polarSupport : polarIso a * polarSupport a = polarIso a := by
  have h : polarIso a * (polarSupport a - 1) = 0 :=
    (conjTranspose_mul_self_mul_eq_zero _ _).mp <| by
      rw [conjTranspose_polarIso_mul_polarIso, Matrix.mul_sub, polarSupport_mul_polarSupport,
        Matrix.mul_one, sub_self]
  rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h

private lemma polarPos_mul_polarSupport : polarPos a * polarSupport a = polarPos a := by
  have h := congrArg conjTranspose (polarSupport_mul_polarPos a)
  rwa [conjTranspose_mul, (posSemidef_polarPos a).isHermitian.eq,
    (isHermitian_polarSupport a).eq] at h

private lemma support_mul_cutBoundaryDensity :
    polarSupport a * cutBoundaryDensity a b = cutBoundaryDensity a b := by
  rw [cutBoundaryDensity, ← Matrix.mul_assoc, ← Matrix.mul_assoc, polarSupport_mul_polarPos]

private lemma cutBoundaryDensity_mul_support :
    cutBoundaryDensity a b * polarSupport a = cutBoundaryDensity a b := by
  rw [cutBoundaryDensity, Matrix.mul_assoc, polarPos_mul_polarSupport]

theorem cutBoundaryDensity_posSemidef : (cutBoundaryDensity a b).PosSemidef := by
  have h := (posSemidef_self_mul_conjTranspose bᵀ).mul_mul_conjTranspose_same (polarPos a)
  rwa [(posSemidef_polarPos a).isHermitian.eq, ← map_star_sq] at h

/-- The reduced density of the first factor is `U σ_∂ Uᴴ`. -/
theorem mul_conjTranspose_eq_cutBoundaryDensity :
    (a * bᵀ) * (a * bᵀ)ᴴ = polarIso a * cutBoundaryDensity a b * (polarIso a)ᴴ := by
  have h := congrArg conjTranspose (polarIso_mul_polarPos a)
  rw [conjTranspose_mul, (posSemidef_polarPos a).isHermitian.eq] at h
  rw [cutBoundaryDensity, map_star_sq, conjTranspose_mul, ← h]
  nth_rw 1 [← polarIso_mul_polarPos a]
  simp only [Matrix.mul_assoc]

/-- The boundary density is the compression `Uᴴ ρ U` of the reduced density. -/
theorem cutBoundaryDensity_eq :
    cutBoundaryDensity a b = (polarIso a)ᴴ * ((a * bᵀ) * (a * bᵀ)ᴴ) * polarIso a := by
  rw [mul_conjTranspose_eq_cutBoundaryDensity]
  simp only [Matrix.mul_assoc, conjTranspose_polarIso_mul_polarIso, cutBoundaryDensity_mul_support]
  rw [← Matrix.mul_assoc, conjTranspose_polarIso_mul_polarIso, support_mul_cutBoundaryDensity]

/-- Expectation values of the first factor are those of the compressed observables. -/
theorem trace_mul_eq_trace_cutBoundaryDensity (x : Matrix m m ℂ) :
    (x * ((a * bᵀ) * (a * bᵀ)ᴴ)).trace =
      (((polarIso a)ᴴ * x * polarIso a) * cutBoundaryDensity a b).trace := by
  rw [mul_conjTranspose_eq_cutBoundaryDensity, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The reduced density and the boundary density have the same nonzero spectrum. -/
theorem charpoly_mul_conjTranspose_eq_cutBoundaryDensity [DecidableEq m] :
    X ^ Fintype.card k * ((a * bᵀ) * (a * bᵀ)ᴴ).charpoly =
      X ^ Fintype.card m * (cutBoundaryDensity a b).charpoly := by
  have h := Matrix.charpoly_mul_comm' (polarIso a * cutBoundaryDensity a b) (polarIso a)ᴴ
  rwa [← mul_conjTranspose_eq_cutBoundaryDensity, ← Matrix.mul_assoc,
    conjTranspose_polarIso_mul_polarIso, support_mul_cutBoundaryDensity] at h

/-- The compressed operators commute with the projection `Uᴴ U`. -/
theorem commute_polarSupport_compression (x : Matrix m m ℂ) :
    Commute (polarSupport a) ((polarIso a)ᴴ * x * polarIso a) := by
  have h := congrArg conjTranspose (polarIso_mul_polarSupport a)
  rw [conjTranspose_mul, (isHermitian_polarSupport a).eq] at h
  rw [commute_iff_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc _ (polarIso a),
    polarIso_mul_polarSupport]

private lemma transpose_mul_conjTranspose [DecidableEq n] {v : Matrix n n ℂ} (hv : vᴴ * v = 1) :
    vᵀ * (vᵀ)ᴴ = 1 := by
  rw [← transpose_one, ← hv, transpose_mul]
  rfl

omit [DecidableEq k] in
private lemma mul_coefficient_eq [DecidableEq n] {u : Matrix m m ℂ} {v : Matrix n n ℂ}
    (hv : vᴴ * v = 1) (h : u * (a * bᵀ) * vᵀ = a * bᵀ) :
    u * (a * bᵀ) = (a * bᵀ) * (vᵀ)ᴴ := by
  rw [← h, Matrix.mul_assoc _ vᵀ, transpose_mul_conjTranspose hv, Matrix.mul_one, h]

omit [DecidableEq k] in
private lemma conj_reduced_eq [DecidableEq n] {u : Matrix m m ℂ} {v : Matrix n n ℂ}
    (hv : vᴴ * v = 1) (h : u * (a * bᵀ) * vᵀ = a * bᵀ) :
    u * ((a * bᵀ) * (a * bᵀ)ᴴ) * uᴴ = (a * bᵀ) * (a * bᵀ)ᴴ := by
  calc u * ((a * bᵀ) * (a * bᵀ)ᴴ) * uᴴ = (u * (a * bᵀ)) * (u * (a * bᵀ))ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (a * bᵀ) * ((vᵀ)ᴴ * vᵀ) * (a * bᵀ)ᴴ := by
        rw [mul_coefficient_eq a b hv h, conjTranspose_mul, conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_eq_one_comm.mp (transpose_mul_conjTranspose hv), Matrix.mul_one]

/-- **A symmetry of the vector is a symmetry of the boundary density.** If local unitaries `u` and
`v` leave the vector invariant, then `Uᴴ u U` commutes with the boundary density. -/
theorem commute_cutBoundaryDensity [DecidableEq m] [DecidableEq n]
    {u : Matrix m m ℂ} {v : Matrix n n ℂ} (hu : uᴴ * u = 1) (hv : vᴴ * v = 1)
    (h : u * (a * bᵀ) * vᵀ = a * bᵀ) :
    Commute ((polarIso a)ᴴ * u * polarIso a) (cutBoundaryDensity a b) := by
  have hρ : u * ((a * bᵀ) * (a * bᵀ)ᴴ) = (a * bᵀ) * (a * bᵀ)ᴴ * u := by
    conv_rhs => rw [← conj_reduced_eq a b hv h, Matrix.mul_assoc _ uᴴ, hu, Matrix.mul_one]
  have h1 : polarIso a * cutBoundaryDensity a b = (a * bᵀ) * (a * bᵀ)ᴴ * polarIso a := by
    rw [mul_conjTranspose_eq_cutBoundaryDensity, Matrix.mul_assoc,
      conjTranspose_polarIso_mul_polarIso, Matrix.mul_assoc, cutBoundaryDensity_mul_support]
  have h2 : cutBoundaryDensity a b * (polarIso a)ᴴ =
      (polarIso a)ᴴ * ((a * bᵀ) * (a * bᵀ)ᴴ) := by
    rw [mul_conjTranspose_eq_cutBoundaryDensity, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      conjTranspose_polarIso_mul_polarIso, support_mul_cutBoundaryDensity]
  calc (polarIso a)ᴴ * u * polarIso a * cutBoundaryDensity a b
      = (polarIso a)ᴴ * (u * ((a * bᵀ) * (a * bᵀ)ᴴ)) * polarIso a := by
        rw [Matrix.mul_assoc _ (polarIso a), h1]; simp only [Matrix.mul_assoc]
    _ = cutBoundaryDensity a b * (polarIso a)ᴴ * u * polarIso a := by
        rw [hρ, h2]; simp only [Matrix.mul_assoc]
    _ = cutBoundaryDensity a b * ((polarIso a)ᴴ * u * polarIso a) := by
        simp only [Matrix.mul_assoc]

/-- **A symmetry of the vector on injective factors.** Let `a` and `b` be
injective, and let the local unitaries `u` and `v` leave the vector invariant. Then `w = Uᴴ u U` is
a unitary on the boundary with `u U = U w` and `w σ_∂ wᴴ = σ_∂`. -/
theorem symmetry_cutBoundaryDensity [DecidableEq m] [DecidableEq n]
    (ha : Function.Injective a.mulVec) (hb : Function.Injective b.mulVec)
    {u : Matrix m m ℂ} {v : Matrix n n ℂ} (hu : uᴴ * u = 1) (hv : vᴴ * v = 1)
    (h : u * (a * bᵀ) * vᵀ = a * bᵀ) :
    let w := (polarIso a)ᴴ * u * polarIso a
    u * polarIso a = polarIso a * w ∧ wᴴ * w = 1 ∧
      w * cutBoundaryDensity a b * wᴴ = cutBoundaryDensity a b := by
  intro w
  let U := polarIso a
  have hU : U = a * polarPosInv a := rfl
  have hwU : w = Uᴴ * u * U := rfl
  change u * U = U * w ∧ _
  have hUU : Uᴴ * U = 1 := isIsometry_polarIso_of_injective a ha
  have hUa : U * polarPos a = a := polarIso_mul_polarPos a
  have hPa : U * Uᴴ * a = a := by
    conv_lhs => rw [← hUa]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul, hUa]
  -- the columns of `a` are combinations of the columns of the coefficient matrix
  obtain ⟨c, hc⟩ : ∃ c : Matrix n k ℂ, (a * bᵀ) * c = a := by
    have hunit := (PosDef.conjTranspose_mul_self b hb).isUnit
    refine ⟨((bᴴ * b)⁻¹ * bᴴ)ᵀ, ?_⟩
    rw [Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), transpose_one,
      Matrix.mul_one]
  have hum := mul_coefficient_eq a b hv h
  have hua : U * Uᴴ * (u * a) = u * a := by
    have h1 : u * a = a * (bᵀ * (vᵀ)ᴴ * c) := by
      conv_lhs => rw [← hc]
      rw [← Matrix.mul_assoc, hum]
      simp only [Matrix.mul_assoc]
    rw [h1, ← Matrix.mul_assoc, hPa]
  have huU : u * U = U * w := by
    have h1 : U * Uᴴ * (u * U) = u * U := by
      calc U * Uᴴ * (u * U) = U * Uᴴ * (u * a) * polarPosInv a := by
            rw [Matrix.mul_assoc _ (u * a), Matrix.mul_assoc u, ← hU]
        _ = u * U := by rw [hua, Matrix.mul_assoc]; rfl
    rw [← h1]
    simp only [hwU, Matrix.mul_assoc]
  have hw : wᴴ * w = 1 := by
    calc wᴴ * w = wᴴ * (Uᴴ * U) * w := by rw [hUU, Matrix.mul_one]
      _ = (U * w)ᴴ * (U * w) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by
        rw [← huU, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc uᴴ, hu, Matrix.one_mul,
          hUU]
  refine ⟨huU, hw, ?_⟩
  calc w * cutBoundaryDensity a b * wᴴ
      = Uᴴ * (u * (U * cutBoundaryDensity a b * Uᴴ) * uᴴ) * U := by
        simp only [hwU, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = cutBoundaryDensity a b := by
        rw [show U * cutBoundaryDensity a b * Uᴴ = _ from
          (mul_conjTranspose_eq_cutBoundaryDensity a b).symm,
          conj_reduced_eq a b hv h]
        exact (cutBoundaryDensity_eq a b).symm

end Cut

section Region

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ} (A : Tensor Γ d) (R : Finset V)

/-- The tensors outside `R` contracted to one matrix, whose columns are labelled by the bonds that
leave `R`. Source: CPGSV21, line 785. -/
noncomputable def complementCoefficientMatrix :
    Matrix (RegionPhysicalConfig (d := d) (Finset.univ \ R)) (RegionBoundaryConfig A R) ℂ :=
  Matrix.of fun τ μ ↦
    openRegionWeight A (Finset.univ \ R) (regionComplementBoundaryConfig A R μ) τ

/-- The state on the bonds that leave a region, `|a| conj(|b|²) |a|` with the contracted tensors `a`
of the region and `b` of its complement. Source: CPGSV21, line 799. -/
noncomputable def regionBoundaryDensity :
    Matrix (RegionBoundaryConfig A R) (RegionBoundaryConfig A R) ℂ :=
  cutBoundaryDensity (openRegionCoefficientMatrix A R) (complementCoefficientMatrix A R)

/-- The partial isometry from the bonds that leave a region to the spins of the region, the adjoint
of the map `U_R` from the bulk to the boundary. Source: CPGSV21, lines 761–799. -/
noncomputable def regionBoundaryIsometry :
    Matrix (RegionPhysicalConfig (d := d) R) (RegionBoundaryConfig A R) ℂ :=
  polarIso (openRegionCoefficientMatrix A R)

private lemma stateMatrix_eq :
    (fun σ τ ↦ stateCoeff A (assembleRegionσ R σ τ) :
      Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) (Finset.univ \ R))
        ℂ) =
      openRegionCoefficientMatrix A R * (complementCoefficientMatrix A R)ᵀ := by
  ext σ τ
  rw [stateCoeff_eq_openRegionComplement_unconditional]
  rfl

private lemma regionReducedDensity_eq_cut :
    regionReducedDensity A R =
      (openRegionCoefficientMatrix A R * (complementCoefficientMatrix A R)ᵀ) *
        (openRegionCoefficientMatrix A R * (complementCoefficientMatrix A R)ᵀ)ᴴ := by
  rw [regionReducedDensity_eq_mul_conjTranspose, ← stateMatrix_eq]

theorem regionBoundaryDensity_posSemidef : (regionBoundaryDensity A R).PosSemidef :=
  cutBoundaryDensity_posSemidef _ _

/-- The map between boundary and bulk is a partial isometry, whose support is the orthogonal
complement of the boundary vectors that contract to zero. -/
theorem conjTranspose_regionBoundaryIsometry_mul_self :
    (regionBoundaryIsometry A R)ᴴ * regionBoundaryIsometry A R =
      polarSupport (openRegionCoefficientMatrix A R) :=
  conjTranspose_polarIso_mul_polarIso _

/-- For an injective region the map from the boundary to the bulk is an isometry. -/
theorem isIsometry_regionBoundaryIsometry (hR : Function.Injective (openRegionMap A R)) :
    (regionBoundaryIsometry A R).IsIsometry :=
  isIsometry_polarIso_of_injective _ fun x y h ↦ hR <| by
    simpa only [openRegionMap_apply_eq_mulVec] using h

/-- **The bulk-boundary correspondence**: the reduced density of a region is the boundary density,
transported by the partial isometry. Source: CPGSV21, lines 761–776. -/
theorem regionReducedDensity_eq_boundary :
    regionReducedDensity A R =
      regionBoundaryIsometry A R * regionBoundaryDensity A R * (regionBoundaryIsometry A R)ᴴ := by
  rw [regionReducedDensity_eq_cut, mul_conjTranspose_eq_cutBoundaryDensity]
  rfl

/-- The boundary density is the compression of the reduced density. Source: CPGSV21, line 770. -/
theorem regionBoundaryDensity_eq :
    regionBoundaryDensity A R =
      (regionBoundaryIsometry A R)ᴴ * regionReducedDensity A R * regionBoundaryIsometry A R := by
  rw [regionReducedDensity_eq_cut]
  exact cutBoundaryDensity_eq _ _

/-- Expectation values in the bulk are expectation values at the boundary.
Source: CPGSV21, line 774. -/
theorem trace_mul_regionReducedDensity
    (x : Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) R) ℂ) :
    (x * regionReducedDensity A R).trace =
      (((regionBoundaryIsometry A R)ᴴ * x * regionBoundaryIsometry A R) *
        regionBoundaryDensity A R).trace := by
  rw [regionReducedDensity_eq_cut]
  exact trace_mul_eq_trace_cutBoundaryDensity _ _ x

/-- The entanglement spectrum of the region is the spectrum of the boundary density, up to zeros.
Source: CPGSV21, line 782. -/
theorem charpoly_regionReducedDensity :
    X ^ Fintype.card (RegionBoundaryConfig A R) * (regionReducedDensity A R).charpoly =
      X ^ Fintype.card (RegionPhysicalConfig (d := d) R) *
        (regionBoundaryDensity A R).charpoly := by
  rw [regionReducedDensity_eq_cut]
  exact charpoly_mul_conjTranspose_eq_cutBoundaryDensity _ _

/-- **The superselection rule at the boundary.** Every operator of the bulk, mapped to the boundary,
commutes with the projection onto the support of the partial isometry. For a tensor with a virtual
symmetry this projection is a nontrivial operator on the whole boundary.
Source: CPGSV21, line 855. -/
theorem commute_polarSupport_regionBoundary
    (x : Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) R) ℂ) :
    Commute (polarSupport (openRegionCoefficientMatrix A R))
      ((regionBoundaryIsometry A R)ᴴ * x * regionBoundaryIsometry A R) :=
  commute_polarSupport_compression _ x

private lemma mul_stateMatrix_mul
    {u : Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) R) ℂ}
    {v : Matrix (RegionPhysicalConfig (d := d) (Finset.univ \ R))
      (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ}
    (h : ∀ σ τ, ∑ σ', ∑ τ', u σ σ' * v τ τ' * stateCoeff A (assembleRegionσ R σ' τ') =
      stateCoeff A (assembleRegionσ R σ τ)) :
    u * (openRegionCoefficientMatrix A R * (complementCoefficientMatrix A R)ᵀ) * vᵀ =
      openRegionCoefficientMatrix A R * (complementCoefficientMatrix A R)ᵀ := by
  rw [← stateMatrix_eq]
  ext σ τ
  refine .trans ?_ (h σ τ)
  rw [Finset.sum_comm, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun τ' _ ↦ ?_
  change (∑ σ', u σ σ' * stateCoeff A (assembleRegionσ R σ' τ')) * v τ τ' = _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Symmetries of the state are symmetries of the boundary density.** Let unitaries `u` and `v` on
a region and its complement leave the state invariant. Then `Uᴴ u U` commutes with the boundary
density, for every tensor and region. Source: CPGSV21, lines 819 and 855. -/
theorem commute_regionBoundaryDensity
    {u : Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) R) ℂ}
    {v : Matrix (RegionPhysicalConfig (d := d) (Finset.univ \ R))
      (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ}
    (hu : uᴴ * u = 1) (hv : vᴴ * v = 1)
    (h : ∀ σ τ, ∑ σ', ∑ τ', u σ σ' * v τ τ' * stateCoeff A (assembleRegionσ R σ' τ') =
      stateCoeff A (assembleRegionσ R σ τ)) :
    Commute ((regionBoundaryIsometry A R)ᴴ * u * regionBoundaryIsometry A R)
      (regionBoundaryDensity A R) :=
  commute_cutBoundaryDensity _ _ hu hv (mul_stateMatrix_mul A R h)

/-- **Unitary symmetries of the boundary.** Let a region and its
complement be injective and let unitaries `u` and `v` on them leave the state invariant. Then
`w = Uᴴ u U` is a unitary on the boundary with `u U = U w`, and it leaves the boundary density
invariant. Source: CPGSV21, lines 819 and 855. -/
theorem symmetry_regionBoundaryDensity (hR : Function.Injective (openRegionMap A R))
    (hRc : Function.Injective (openRegionMap A (Finset.univ \ R)))
    {u : Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) R) ℂ}
    {v : Matrix (RegionPhysicalConfig (d := d) (Finset.univ \ R))
      (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ}
    (hu : uᴴ * u = 1) (hv : vᴴ * v = 1)
    (h : ∀ σ τ, ∑ σ', ∑ τ', u σ σ' * v τ τ' * stateCoeff A (assembleRegionσ R σ' τ') =
      stateCoeff A (assembleRegionσ R σ τ)) :
    let U := regionBoundaryIsometry A R
    let w := Uᴴ * u * U
    u * U = U * w ∧ wᴴ * w = 1 ∧
      w * regionBoundaryDensity A R * wᴴ = regionBoundaryDensity A R := by
  refine symmetry_cutBoundaryDensity _ (complementCoefficientMatrix A R)
    (fun x y hxy ↦ hR (by simpa only [openRegionMap_apply_eq_mulVec] using hxy)) ?_ hu hv
    (mul_stateMatrix_mul A R h)
  · intro x y hxy
    let e := regionComplementBoundaryConfigEquiv A R
    have h1 (x : RegionBoundaryConfig A R → ℂ) : complementCoefficientMatrix A R *ᵥ x =
        openRegionMap A (Finset.univ \ R) (x ∘ e.symm) := by
      funext τ
      rw [openRegionMap_apply, ← e.sum_comp]
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Equiv.symm_apply_apply]
      exact Finset.sum_congr rfl fun μ _ ↦ mul_comm _ _
    simp only [h1] at hxy
    exact e.symm.surjective.injective_comp_right (hRc hxy)

end Region

end TNLean.PEPS
