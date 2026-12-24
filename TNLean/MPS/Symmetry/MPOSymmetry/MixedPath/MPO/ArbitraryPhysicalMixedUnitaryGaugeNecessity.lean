/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.BoundaryClosedness
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.ArbitraryPhysicalMixedInteraction
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.ArbitraryPhysicalMixedAdjoint
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.ArbitraryPhysicalMixedMPO
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.Symmetry.MPOSymmetry.ParentHamiltonian.BoundaryParentHamiltonian
import TNLean.Tactic.MatrixReciprocalSmul
import QICLean.Algebra.Hermitian.ProjectionMatrixRange
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.ArbitraryPhysicalMixedUnitaryGauge
import TNLean.MPS.Operator.PhysicalSector.SitewisePhysicalMatrix

/-!
# Sharp necessity of unitary action gauges on the arbitrary-alphabet mixed path

`ArbitraryPhysicalMixedUnitaryGauge` proves that when a group acts on injective
endpoint tensors by unitary on-site representations (bond dimension `1`, action
multiplicity `1`) whose action gauges `Y_{p,g}` are nonzero scalar multiples of
unitary matrices, the union of the mixed boundary ranges is adjoint-closed and
the enlarged mixed parent interaction commutes with every common operator on
`[0, 1]`.

This file settles the sharpness of that unitary-gauge hypothesis:

1. **Sharp necessity (`exists_smul_bondOneActionGauge_mem_unitaryGroup_of_commute`):**
   for injective positive-bond-dimension endpoints and any pair of unitary
   on-site endpoint operators `(T₀, T₁)` with exact `m = 1` action
   decompositions, commutation of `arbitraryPhysicalMixedInteraction A₀ A₁ γ`
   at even a single interior parameter `γ ∈ (0, 1)` with just the periodic
   two-site common operator `mpo (arbitraryPhysicalMixedMPO ...) 2` forces BOTH
   action gauges `Y₀` and `Y₁` to be nonzero scalar multiples of unitary
   matrices.
2. **Complete iff characterization:**
   (`commute_arbitraryPhysicalMixedInteraction_iff_unitary_action_gauges`) for
   unitary on-site group representations on injective endpoints, parent
   commutation at any interior point `γ ∈ (0, 1)` is equivalent to all action
   gauges being nonzero scalar multiples of unitaries.
3. **Obstruction to union adjoint-closure:**
   (`not_union_adjoint_closed_of_not_unitary_action_gauge`) for any family of
   `m = 1` actions, if even one label with unitary endpoint matrices has a
   non-unitary-up-to-scalar action gauge at either endpoint, then the union of
   the two-site boundary ranges of the common operators cannot be closed under
   conjugate transposition.

A canonical-form counterexample with a non-unitary representation, whose gauges are not unitary up
to scalars, is in `CanonicalNonunitaryGaugeCounterexample`.

Source context: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5,
`REsubmission.tex`, lines 1240–1246, 1600–1631, and 1687–1692;
see `docs/paper-gaps/glm23_mixed_path_parent_commutation.tex`.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
open ManyBody
open MPOTensor.PhysicalSectorFactorization

namespace MPSTensor.MPOSymmetry

open MPOTensor

section SectorComparisons

variable {d D d₀ d₁ D₀ D₁ : ℕ}

/-- If an invertible matrix `Y` with left inverse `U` satisfies
`Y * X * U = Uᴴ * X * Yᴴ` for every matrix `X`, then `Y` is a nonzero scalar
multiple of a unitary matrix. -/
private theorem exists_smul_mem_unitaryGroup_of_forall_conj_eq [NeZero D]
    {Y U : Matrix (Fin D) (Fin D) ℂ} (hUY : U * Y = 1)
    (hconj : ∀ X : Matrix (Fin D) (Fin D) ℂ, Y * X * U = Uᴴ * X * Yᴴ) :
    ∃ c : ℂ, c ≠ 0 ∧ c • Y ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  have hcomm : ∀ X : Matrix (Fin D) (Fin D) ℂ, Commute (Yᴴ * Y) X := by
    intro X
    calc Yᴴ * Y * X = Yᴴ * (Y * X * U) * Y := by simp only [Matrix.mul_assoc, hUY, Matrix.mul_one]
      _ = Yᴴ * (Uᴴ * X * Yᴴ) * Y := by rw [hconj X]
      _ = (U * Y)ᴴ * X * (Yᴴ * Y) := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = X * (Yᴴ * Y) := by rw [hUY, Matrix.conjTranspose_one, Matrix.one_mul]
  obtain ⟨κ, hκ⟩ := Matrix.mem_range_scalar_of_commute_single (M := Yᴴ * Y)
    fun a b _ => (hcomm _).symm
  have hYY : Yᴴ * Y = κ • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    rw [← hκ, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  let i₀ : Fin D := ⟨0, NeZero.pos D⟩
  let r : ℝ := ∑ k : Fin D, ‖Y k i₀‖ ^ 2
  have hκ_eq : κ = (r : ℂ) := by
    have hdiag := (congrFun (congrFun hYY i₀) i₀).symm
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag
    rw [hdiag]
    simp only [r, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Complex.conj_mul' (Y k i₀)
  have hr_nonneg : 0 ≤ r := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hr_ne : r ≠ 0 := by
    intro hr0
    have hYU : Y * U = 1 := mul_eq_one_comm.mp hUY
    have hYY0 : Yᴴ * Y = 0 := by rw [hYY, hκ_eq, hr0, Complex.ofReal_zero, zero_smul]
    have h10 : (1 : Matrix (Fin D) (Fin D) ℂ) = 0 := by
      calc (1 : Matrix (Fin D) (Fin D) ℂ) = (Y * U)ᴴ * (Y * U) := by
            rw [hYU, Matrix.conjTranspose_one, Matrix.one_mul]
        _ = Uᴴ * (Yᴴ * Y) * U := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hYY0, Matrix.mul_zero, Matrix.zero_mul]
    exact one_ne_zero (congrFun (congrFun h10 i₀) i₀)
  have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne)
  let c : ℂ := ((Real.sqrt r)⁻¹ : ℝ)
  refine ⟨c, Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hr_pos).ne'), ?_⟩
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hYY, smul_smul, hκ_eq]
  have hstar : star c * c * (r : ℂ) = 1 := by
    simp only [c, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hr_pos.le,
      inv_mul_cancel₀ hr_pos.ne', Complex.ofReal_one]
  rw [hstar, one_smul]

/-- Compressing a unitary bond-one operator to the polar support of an
injective tensor preserves unitarity of its on-site matrix. -/
private theorem polarSupportMPO_physicalSlice_mem_unitaryGroup
    {A : MPSTensor d D} (hA : Kraus.IsInjective A) {T : MPOTensor d 1}
    (hu : physicalSlice T 0 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {V : Fin 1 → Matrix (Fin D) (Fin (1 * D)) ℂ} {W : Fin 1 → Matrix (Fin (1 * D)) (Fin D) ℂ}
    (h : IsBiorthogonalDecomposition (MPOTensor.actTensor T A) (fun _ : Fin 1 => A) V W) :
    physicalSlice (polarSupportMPO A T) 0 0 ∈ Matrix.unitaryGroup (Fin (D * D)) ℂ := by
  have hslice : physicalSlice (polarSupportMPO A T) 0 0 =
      (polarIsoMatrix A)ᴴ * physicalSlice T 0 0 * polarIsoMatrix A := by
    ext i j
    simp [polarSupportMPO, changePhysicalBasis, physicalSlice]
  have hF : (polarIsoMatrix A)ᴴ * polarIsoMatrix A = 1 :=
    isIsometry_polarIsoMatrix_of_isInjective hA
  have hpres := polarIsoMatrix_mul_physicalSlice_of_isBiorthogonalDecomposition hA h 0 0
  have huu : (physicalSlice T 0 0)ᴴ * physicalSlice T 0 0 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hu
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hslice]
  calc ((polarIsoMatrix A)ᴴ * physicalSlice T 0 0 * polarIsoMatrix A)ᴴ *
        ((polarIsoMatrix A)ᴴ * physicalSlice T 0 0 * polarIsoMatrix A)
      = (polarIsoMatrix A)ᴴ * (physicalSlice T 0 0)ᴴ *
          (polarIsoMatrix A * (polarIsoMatrix A)ᴴ * physicalSlice T 0 0 * polarIsoMatrix A) := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (polarIsoMatrix A)ᴴ * ((physicalSlice T 0 0)ᴴ * physicalSlice T 0 0) *
          polarIsoMatrix A := by rw [hpres]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [huu, Matrix.mul_one, hF]

/-- Inverting the unitary on-site gauge relation `∑ j, u i j • B j = Y * B i * U`
gives `∑ i, star (u i k) • B i = U * B k * Y`. -/
private theorem sum_star_smul_eq_analysis_mul_gauge {n : ℕ}
    {B : MPSTensor n D} {u : Matrix (Fin n) (Fin n) ℂ}
    (hu : u ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {Y U : Matrix (Fin D) (Fin D) ℂ} (hUY : U * Y = 1)
    (hrel : ∀ i, ∑ j, u i j • B j = Y * B i * U) (k : Fin n) :
    ∑ i, star (u i k) • B i = U * B k * Y := by
  have huu : uᴴ * u = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hu
  have hstep : Y * (∑ i, star (u i k) • B i) * U = B k := by
    calc Y * (∑ i, star (u i k) • B i) * U
        = ∑ i, star (u i k) • (Y * B i * U) := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = ∑ i, star (u i k) • ∑ j, u i j • B j := by simp_rw [hrel]
      _ = ∑ j, (uᴴ * u) k j • B j := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_smul]
          rfl
      _ = B k := by rw [huu]; simp [Matrix.one_apply]
  calc ∑ i, star (u i k) • B i
      = U * (Y * (∑ i, star (u i k) • B i) * U) * Y := by
        simp only [← Matrix.mul_assoc, hUY, Matrix.one_mul]
        rw [Matrix.mul_assoc, hUY, Matrix.mul_one]
    _ = U * B k * Y := by rw [hstep]

/-- Compressing commutation of the enlarged mixed interaction and enlarged
common MPO by the isometric two-site physical inclusion yields commutation on
the active support space. -/
private theorem commute_mixedEndpointParentInteraction_of_commute_arbitrary
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    {T₀ : MPOTensor d₀ 1} {T₁ : MPOTensor d₁ 1}
    {V₀ : Fin 1 → Matrix (Fin D₀) (Fin (1 * D₀)) ℂ}
    {V₁ : Fin 1 → Matrix (Fin D₁) (Fin (1 * D₁)) ℂ}
    {W₀ : Fin 1 → Matrix (Fin (1 * D₀)) (Fin D₀) ℂ}
    {W₁ : Fin 1 → Matrix (Fin (1 * D₁)) (Fin D₁) ℂ}
    (γ : ℝ)
    (hcomm : Commute (arbitraryPhysicalMixedInteraction A₀ A₁ γ)
      (mpo (arbitraryPhysicalMixedMPO A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁) 2)) :
    Commute (mixedEndpointParentInteraction (polarPosTensor A₀) (polarPosTensor A₁) γ)
      (mpoWithBoundary (mixedEndpointMPO (polarSupportMPO A₀ T₀) (polarSupportMPO A₁ T₁)
        V₀ V₁ W₀ W₁) 1 2) := by
  let J := commonFixedPointInclusion ((D₀ + D₁) * (D₀ + D₁)) d₀ d₁
  let J₂ := Matrix.piKronecker fun _ : Fin 2 => J
  have hJ : Jᴴ * J = 1 := commonFixedPointInclusion_isometry _ d₀ d₁
  have hJ₂ : J₂ᴴ * J₂ = 1 := by
    ext σ τ
    simp only [J₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.piKronecker_apply,
      Matrix.one_apply]
    have hprod : ∑ ρ : Fin 2 → Fin ((((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁),
        star (∏ i : Fin 2, J (ρ i) (σ i)) * (∏ i : Fin 2, J (ρ i) (τ i)) =
        ∏ i : Fin 2, ∑ a, star (J a (σ i)) * J a (τ i) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [star_prod, ← Finset.prod_mul_distrib]
    rw [hprod]
    have hfac : ∀ i : Fin 2, (∑ a, star (J a (σ i)) * J a (τ i)) =
        if σ i = τ i then 1 else 0 := fun i => by
      have := congrFun (congrFun hJ (σ i)) (τ i)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    simp_rw [hfac]
    by_cases hστ : σ = τ
    · subst hστ; simp
    · simp only [hστ, ↓reduceIte]
      have ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := Function.ne_iff.mp hστ
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  let H := mixedEndpointParentInteraction (polarPosTensor A₀) (polarPosTensor A₁) γ
  let M := mixedEndpointMPO (polarSupportMPO A₀ T₀) (polarSupportMPO A₁ T₁) V₀ V₁ W₀ W₁
  let O₂ := mpoWithBoundary M 1 2
  have hH_ext : arbitraryPhysicalMixedInteraction A₀ A₁ γ = 1 - J₂ * (1 - H) * J₂ᴴ := rfl
  have hO_ext : mpo (arbitraryPhysicalMixedMPO A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁) 2 = J₂ * O₂ * J₂ᴴ := by
    rw [← mpoWithBoundary_one]
    change mpoWithBoundary (changePhysicalBasis J M) 1 2 = _
    rw [mpoWithBoundary_eq_physCloseN, ← singleKrausMap_piKronecker_physCloseN,
      ← mpoWithBoundary_eq_physCloseN]
    rfl
  have hL : J₂ᴴ * (arbitraryPhysicalMixedInteraction A₀ A₁ γ *
      mpo (arbitraryPhysicalMixedMPO A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁) 2) * J₂ = H * O₂ := by
    rw [hH_ext, hO_ext, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul]
    rw [show J₂ᴴ * (J₂ * O₂ * J₂ᴴ) * J₂ = O₂ by
          calc J₂ᴴ * (J₂ * O₂ * J₂ᴴ) * J₂ = (J₂ᴴ * J₂) * O₂ * (J₂ᴴ * J₂) := by
                simp only [Matrix.mul_assoc]
            _ = O₂ := by rw [hJ₂, Matrix.one_mul, Matrix.mul_one],
        show J₂ᴴ * (J₂ * (1 - H) * J₂ᴴ * (J₂ * O₂ * J₂ᴴ)) * J₂ = (1 - H) * O₂ by
          calc J₂ᴴ * (J₂ * (1 - H) * J₂ᴴ * (J₂ * O₂ * J₂ᴴ)) * J₂
              = (J₂ᴴ * J₂) * (1 - H) * (J₂ᴴ * J₂) * O₂ * (J₂ᴴ * J₂) := by
                simp only [Matrix.mul_assoc]
            _ = (1 - H) * O₂ := by rw [hJ₂, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]]
    rw [sub_mul, one_mul, sub_sub_cancel]
  have hR : J₂ᴴ * (mpo (arbitraryPhysicalMixedMPO A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁) 2 *
      arbitraryPhysicalMixedInteraction A₀ A₁ γ) * J₂ = O₂ * H := by
    rw [hH_ext, hO_ext]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul]
    rw [show J₂ᴴ * (J₂ * O₂ * J₂ᴴ) * J₂ = O₂ by
          calc J₂ᴴ * (J₂ * O₂ * J₂ᴴ) * J₂ = (J₂ᴴ * J₂) * O₂ * (J₂ᴴ * J₂) := by
                simp only [Matrix.mul_assoc]
            _ = O₂ := by rw [hJ₂, Matrix.one_mul, Matrix.mul_one],
        show J₂ᴴ * (J₂ * O₂ * J₂ᴴ * (J₂ * (1 - H) * J₂ᴴ)) * J₂ = O₂ * (1 - H) by
          calc J₂ᴴ * (J₂ * O₂ * J₂ᴴ * (J₂ * (1 - H) * J₂ᴴ)) * J₂
              = (J₂ᴴ * J₂) * O₂ * (J₂ᴴ * J₂) * (1 - H) * (J₂ᴴ * J₂) := by
                simp only [Matrix.mul_assoc]
            _ = O₂ * (1 - H) := by rw [hJ₂, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]]
    rw [mul_sub, mul_one, sub_sub_cancel]
  exact hL.symm.trans ((congrArg (fun X => J₂ᴴ * X * J₂) hcomm.eq).trans hR)

/-- Block form of `bondInterpolationMatrix`. -/
private theorem bondInterpolationMatrix_eq_fromBlocks (D₀ D₁ : ℕ) (γ : ℝ) :
    bondInterpolationMatrix D₀ D₁ γ =
      (Matrix.fromBlocks (((1 - γ : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ)) 0 0
        ((γ : ℂ) • (1 : Matrix (Fin D₁) (Fin D₁) ℂ))).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j
  · simp [bondInterpolationMatrix, bondInterpolationWeight, Matrix.diagonal_apply, Matrix.one_apply]
  · have hne : finSumFinEquiv (Sum.inl i : Fin D₀ ⊕ Fin D₁) ≠ finSumFinEquiv (Sum.inr j) :=
      fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
    rw [bondInterpolationMatrix, Matrix.diagonal_apply_ne _ hne]
    simp
  · have hne : finSumFinEquiv (Sum.inr i : Fin D₀ ⊕ Fin D₁) ≠ finSumFinEquiv (Sum.inl j) :=
      fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
    rw [bondInterpolationMatrix, Matrix.diagonal_apply_ne _ hne]
    simp
  · simp [bondInterpolationMatrix, bondInterpolationWeight, Matrix.diagonal_apply, Matrix.one_apply]

/-- Evaluation of `insertedTwoSiteMap` on a `(00, 00)` two-site configuration. -/
private theorem insertedTwoSiteMap_sector00
    (B₀ : MPSTensor (D₀ * D₀) D₀) (B₁ : MPSTensor (D₁ * D₁) D₁) (γ : ℝ)
    (v : EuclideanSpace ℂ (Fin (D₀ + D₁) × Fin (D₀ + D₁)))
    (a₁ b₁ a₂ b₂ : Fin D₀) :
    insertedTwoSiteMap (mixedEndpointBase B₀ B₁) (bondInterpolationMatrix D₀ D₁ γ) v
      ![mixedEndpointPhysicalEquiv D₀ D₁ (.inl a₁, .inl b₁),
        mixedEndpointPhysicalEquiv D₀ D₁ (.inl a₂, .inl b₂)] =
      ((1 - γ : ℝ) : ℂ) * Matrix.trace
        (B₀ (finProdFinEquiv (a₁, b₁)) * B₀ (finProdFinEquiv (a₂, b₂)) *
          Matrix.of (fun r s : Fin D₀ =>
            v (finSumFinEquiv (.inl r), finSumFinEquiv (.inl s)))) := by
  simp only [insertedTwoSiteMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mixedEndpointBase_physicalEquiv]
  rw [bondInterpolationMatrix_eq_fromBlocks]
  have hZ : Matrix.of (fun a b => v (a, b)) =
      ((Matrix.of (fun a b => v (a, b))).submatrix finSumFinEquiv finSumFinEquiv).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by ext i j; simp
  rw [hZ, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.trace_submatrix_equiv]
  simp only [mixedEndpointLetter, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.zero_apply,
    smul_eq_mul, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.of_apply, mul_assoc]

/-- Evaluation of `insertedTwoSiteMap` on a `(11, 11)` two-site configuration. -/
private theorem insertedTwoSiteMap_sector11
    (B₀ : MPSTensor (D₀ * D₀) D₀) (B₁ : MPSTensor (D₁ * D₁) D₁) (γ : ℝ)
    (v : EuclideanSpace ℂ (Fin (D₀ + D₁) × Fin (D₀ + D₁)))
    (a₁ b₁ a₂ b₂ : Fin D₁) :
    insertedTwoSiteMap (mixedEndpointBase B₀ B₁) (bondInterpolationMatrix D₀ D₁ γ) v
      ![mixedEndpointPhysicalEquiv D₀ D₁ (.inr a₁, .inr b₁),
        mixedEndpointPhysicalEquiv D₀ D₁ (.inr a₂, .inr b₂)] =
      (γ : ℂ) * Matrix.trace
        (B₁ (finProdFinEquiv (a₁, b₁)) * B₁ (finProdFinEquiv (a₂, b₂)) *
          Matrix.of (fun r s : Fin D₁ =>
            v (finSumFinEquiv (.inr r), finSumFinEquiv (.inr s)))) := by
  simp only [insertedTwoSiteMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mixedEndpointBase_physicalEquiv]
  rw [bondInterpolationMatrix_eq_fromBlocks]
  have hZ : Matrix.of (fun a b => v (a, b)) =
      ((Matrix.of (fun a b => v (a, b))).submatrix finSumFinEquiv finSumFinEquiv).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by ext i j; simp
  rw [hZ, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.trace_submatrix_equiv]
  simp only [mixedEndpointLetter, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.zero_apply,
    smul_eq_mul, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.of_apply, mul_assoc]

/-- Trace of `Matrix.single p q 1 * Z` equals `Z q p`. -/
private theorem trace_single_mul {α : Type*} [Fintype α] [DecidableEq α]
    (p q : α) (Z : Matrix α α ℂ) :
    Matrix.trace (Matrix.single p q (1 : ℂ) * Z) = Z q p := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro i _ hi
    exact Finset.sum_eq_zero fun k _ => by simp [hi.symm]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Evaluation of `insertedTwoSiteMap` on a `(01, 10)` two-site configuration. -/
private theorem insertedTwoSiteMap_sector01_10
    (B₀ : MPSTensor (D₀ * D₀) D₀) (B₁ : MPSTensor (D₁ * D₁) D₁) (γ : ℝ)
    (v : EuclideanSpace ℂ (Fin (D₀ + D₁) × Fin (D₀ + D₁)))
    (a₁ a₂ : Fin D₀) (b₁ b₂ : Fin D₁) :
    insertedTwoSiteMap (mixedEndpointBase B₀ B₁) (bondInterpolationMatrix D₀ D₁ γ) v
      ![mixedEndpointPhysicalEquiv D₀ D₁ (.inl a₁, .inr b₁),
        mixedEndpointPhysicalEquiv D₀ D₁ (.inr b₂, .inl a₂)] =
      if b₁ = b₂ then (γ : ℂ) * v (finSumFinEquiv (.inl a₂), finSumFinEquiv (.inl a₁)) else 0 := by
  simp only [insertedTwoSiteMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mixedEndpointBase_physicalEquiv]
  rw [bondInterpolationMatrix_eq_fromBlocks]
  have hZ : Matrix.of (fun a b => v (a, b)) =
      ((Matrix.of (fun a b => v (a, b))).submatrix finSumFinEquiv finSumFinEquiv).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by ext i j; simp
  rw [hZ, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.trace_submatrix_equiv]
  have hmid : mixedEndpointLetter B₀ B₁ (.inl a₁) (.inr b₁) *
      Matrix.fromBlocks (((1 - γ : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ)) 0 0
        ((γ : ℂ) • (1 : Matrix (Fin D₁) (Fin D₁) ℂ)) *
      mixedEndpointLetter B₀ B₁ (.inr b₂) (.inl a₂) =
      if b₁ = b₂ then
        (γ : ℂ) • Matrix.single (Sum.inl a₁ : Fin D₀ ⊕ Fin D₁) (Sum.inl a₂) (1 : ℂ)
      else 0 := by
    have h1 : mixedEndpointLetter B₀ B₁ (.inl a₁) (.inr b₁) *
        Matrix.fromBlocks (((1 - γ : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ)) 0 0
          ((γ : ℂ) • (1 : Matrix (Fin D₁) (Fin D₁) ℂ)) =
        (γ : ℂ) • Matrix.single (Sum.inl a₁ : Fin D₀ ⊕ Fin D₁) (Sum.inr b₁) (1 : ℂ) := by
      ext r s; rcases r with r | r <;> rcases s with s | s <;>
        simp [mixedEndpointLetter, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.single_apply,
          Matrix.one_apply]
      by_cases hr : a₁ = r <;> simp [hr]
    rw [h1, Matrix.smul_mul]; ext p q; simp only [mixedEndpointLetter]
    by_cases hb : b₁ = b₂
    · subst hb
      rcases p with p | p <;> rcases q with q | q <;>
        simp [Matrix.single_apply]
    · simp only [hb, ↓reduceIte, Matrix.smul_apply, Matrix.mul_apply, Matrix.single_apply,
        Fintype.sum_sum_type, Matrix.zero_apply, smul_eq_mul, Sum.inr_ne_inl,
        and_false, false_and, mul_zero, Finset.sum_const_zero, zero_add, Sum.inr.injEq]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
      by_cases hk : b₁ = k
      · subst hk; simp [Ne.symm hb]
      · simp [hk]
  rw [hmid]
  split_ifs with hb
  · rw [Matrix.smul_mul, Matrix.trace_smul, trace_single_mul]; rfl
  · simp

/-- Evaluation of `insertedTwoSiteMap` on a `(10, 01)` two-site configuration. -/
private theorem insertedTwoSiteMap_sector10_01
    (B₀ : MPSTensor (D₀ * D₀) D₀) (B₁ : MPSTensor (D₁ * D₁) D₁) (γ : ℝ)
    (v : EuclideanSpace ℂ (Fin (D₀ + D₁) × Fin (D₀ + D₁)))
    (a₁ a₂ : Fin D₀) (b₁ b₂ : Fin D₁) :
    insertedTwoSiteMap (mixedEndpointBase B₀ B₁) (bondInterpolationMatrix D₀ D₁ γ) v
      ![mixedEndpointPhysicalEquiv D₀ D₁ (.inr b₁, .inl a₁),
        mixedEndpointPhysicalEquiv D₀ D₁ (.inl a₂, .inr b₂)] =
      if a₁ = a₂ then
        ((1 - γ : ℝ) : ℂ) * v (finSumFinEquiv (.inr b₂), finSumFinEquiv (.inr b₁))
      else 0 := by
  simp only [insertedTwoSiteMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mixedEndpointBase_physicalEquiv]
  rw [bondInterpolationMatrix_eq_fromBlocks]
  have hZ : Matrix.of (fun a b => v (a, b)) =
      ((Matrix.of (fun a b => v (a, b))).submatrix finSumFinEquiv finSumFinEquiv).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by ext i j; simp
  rw [hZ, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.trace_submatrix_equiv]
  have hmid : mixedEndpointLetter B₀ B₁ (.inr b₁) (.inl a₁) *
      Matrix.fromBlocks (((1 - γ : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ)) 0 0
        ((γ : ℂ) • (1 : Matrix (Fin D₁) (Fin D₁) ℂ)) *
      mixedEndpointLetter B₀ B₁ (.inl a₂) (.inr b₂) =
      if a₁ = a₂ then
        ((1 - γ : ℝ) : ℂ) • Matrix.single (Sum.inr b₁ : Fin D₀ ⊕ Fin D₁) (Sum.inr b₂) (1 : ℂ)
      else 0 := by
    have h1 : mixedEndpointLetter B₀ B₁ (.inr b₁) (.inl a₁) *
        Matrix.fromBlocks (((1 - γ : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ)) 0 0
          ((γ : ℂ) • (1 : Matrix (Fin D₁) (Fin D₁) ℂ)) =
        ((1 - γ : ℝ) : ℂ) • Matrix.single (Sum.inr b₁ : Fin D₀ ⊕ Fin D₁) (Sum.inl a₁) (1 : ℂ) := by
      ext r s; rcases r with r | r <;> rcases s with s | s <;>
        simp [mixedEndpointLetter, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.single_apply,
          Matrix.one_apply]
      by_cases hr : b₁ = r <;> simp [hr]
    rw [h1, Matrix.smul_mul]; ext p q; simp only [mixedEndpointLetter]
    by_cases ha : a₁ = a₂
    · subst ha
      rcases p with p | p <;> rcases q with q | q <;>
        simp [Matrix.single_apply]
    · simp only [ha, ↓reduceIte, Matrix.smul_apply, Matrix.mul_apply, Matrix.single_apply,
        Fintype.sum_sum_type, Matrix.zero_apply, smul_eq_mul, Sum.inl_ne_inr,
        and_false, false_and, mul_zero, Finset.sum_const_zero, add_zero, Sum.inl.injEq]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
      by_cases hk : a₁ = k
      · subst hk; simp [Ne.symm ha]
      · simp [hk]
  rw [hmid]
  split_ifs with ha
  · rw [Matrix.smul_mul, Matrix.trace_smul, trace_single_mul]; rfl
  · simp

/-- Entry evaluation of the two-site periodic mixed MPO for `χ₀ = χ₁ = 1, m = 1`
in direct-sum physical coordinates. -/
private theorem mpoWithBoundary_mixedEndpointMPO_one_two_apply
    (T₀ : MPOTensor (D₀ * D₀) 1) (T₁ : MPOTensor (D₁ * D₁) 1)
    (V₀ : Fin 1 → Matrix (Fin D₀) (Fin (1 * D₀)) ℂ)
    (V₁ : Fin 1 → Matrix (Fin D₁) (Fin (1 * D₁)) ℂ)
    (W₀ : Fin 1 → Matrix (Fin (1 * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin 1 → Matrix (Fin (1 * D₁)) (Fin D₁) ℂ)
    (r₁ s₁ r₂ s₂ k₁ l₁ k₂ l₂ : Fin D₀ ⊕ Fin D₁) :
    mpoWithBoundary (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁) 1 2
      ![mixedEndpointPhysicalEquiv D₀ D₁ (r₁, s₁), mixedEndpointPhysicalEquiv D₀ D₁ (r₂, s₂)]
      ![mixedEndpointPhysicalEquiv D₀ D₁ (k₁, l₁), mixedEndpointPhysicalEquiv D₀ D₁ (k₂, l₂)] =
      Matrix.trace (mixedEndpointMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ r₁ s₁ k₁ l₁ *
        mixedEndpointMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ r₂ s₂ k₂ l₂) := by
  change Matrix.trace (1 * (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁
      (mixedEndpointPhysicalEquiv D₀ D₁ (r₁, s₁), mixedEndpointPhysicalEquiv D₀ D₁ (k₁, l₁)) *
      (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁
      (mixedEndpointPhysicalEquiv D₀ D₁ (r₂, s₂), mixedEndpointPhysicalEquiv D₀ D₁ (k₂, l₂)) *
      1))) = _
  rw [Matrix.one_mul, Matrix.mul_one, mixedEndpointMPO_physicalEquiv,
    mixedEndpointMPO_physicalEquiv, Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv]

/-- Reindexing a sum over two-site mixed configurations into four direct-sum coordinates. -/
private theorem sum_cfg_two_eq (D₀ D₁ : ℕ)
    (f : Cfg ((D₀ + D₁) * (D₀ + D₁)) 2 → ℂ) :
    ∑ τ : Cfg ((D₀ + D₁) * (D₀ + D₁)) 2, f τ =
      ∑ r₁ : Fin D₀ ⊕ Fin D₁, ∑ s₁ : Fin D₀ ⊕ Fin D₁,
        ∑ r₂ : Fin D₀ ⊕ Fin D₁, ∑ s₂ : Fin D₀ ⊕ Fin D₁,
          f ![mixedEndpointPhysicalEquiv D₀ D₁ (r₁, s₁),
              mixedEndpointPhysicalEquiv D₀ D₁ (r₂, s₂)] := by
  let eCfg : ((Fin D₀ ⊕ Fin D₁) × (Fin D₀ ⊕ Fin D₁)) ×
      ((Fin D₀ ⊕ Fin D₁) × (Fin D₀ ⊕ Fin D₁)) ≃ Cfg ((D₀ + D₁) * (D₀ + D₁)) 2 :=
    (Equiv.prodCongr (mixedEndpointPhysicalEquiv D₀ D₁) (mixedEndpointPhysicalEquiv D₀ D₁)).trans
      (finTwoArrowEquiv _).symm
  rw [← eCfg.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

/-- Reindexing a double physical sum of adjoint bond-one slice weights times a
two-site trace into the trace of the product of linearly combined letters. -/
private theorem sum_star_trace_eq_trace_mul_sum
    (B : MPSTensor (D * D) D) (P : MPOTensor (D * D) 1) (c : ℂ)
    (X : Matrix (Fin D) (Fin D) ℂ) (a₁ b₁ a₂ b₂ : Fin D) :
    ∑ r₁ : Fin D, ∑ s₁ : Fin D, ∑ r₂ : Fin D, ∑ s₂ : Fin D,
      (star (P (finProdFinEquiv (r₂, s₂), finProdFinEquiv (a₂, b₂)) 0 0) *
        star (P (finProdFinEquiv (r₁, s₁), finProdFinEquiv (a₁, b₁)) 0 0)) *
        (c * Matrix.trace (B (finProdFinEquiv (r₁, s₁)) * B (finProdFinEquiv (r₂, s₂)) * X)) =
      c * Matrix.trace
        ((∑ p₁ : Fin (D * D), star (physicalSlice P 0 0 p₁ (finProdFinEquiv (a₁, b₁))) • B p₁) *
          (∑ p₂ : Fin (D * D), star (physicalSlice P 0 0 p₂ (finProdFinEquiv (a₂, b₂))) • B p₂) *
          X) := by
  rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun s₁ _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun s₂ _ => ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, physicalSlice]
  ring

/-- Left-endpoint gauge conjugation identity extracted from two-site invariance of the
interior ground space under `O₂ᴴ`. -/
private theorem left_conj_eq_of_inv [NeZero D₀] [NeZero D₁]
    (B₀ : MPSTensor (D₀ * D₀) D₀) (B₁ : MPSTensor (D₁ * D₁) D₁)
    (hB₀ : Kraus.IsInjective B₀)
    (P₀ : MPOTensor (D₀ * D₀) 1) (P₁ : MPOTensor (D₁ * D₁) 1)
    (V₀ : Fin 1 → Matrix (Fin D₀) (Fin (1 * D₀)) ℂ)
    (V₁ : Fin 1 → Matrix (Fin D₁) (Fin (1 * D₁)) ℂ)
    (W₀ : Fin 1 → Matrix (Fin (1 * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin 1 → Matrix (Fin (1 * D₁)) (Fin D₁) ℂ)
    (hYU₀ : bondOneActionGauge (W₀ 0) * bondOneActionAnalysis (V₀ 0) = 1)
    (hYU₁ : bondOneActionGauge (W₁ 0) * bondOneActionAnalysis (V₁ 0) = 1)
    (hstar₀ : ∀ q, ∑ p, star (physicalSlice P₀ 0 0 p q) • B₀ p =
      bondOneActionAnalysis (V₀ 0) * B₀ q * bondOneActionGauge (W₀ 0))
    {γ : ℝ} (hγ0 : (γ : ℂ) ≠ 0) (h1γ0 : ((1 - γ : ℝ) : ℂ) ≠ 0)
    (hInv : ∀ v ∈ (insertedTwoSiteMap (mixedEndpointBase B₀ B₁)
        (bondInterpolationMatrix D₀ D₁ γ)).range,
      Matrix.toEuclideanLin (mpoWithBoundary (mixedEndpointMPO P₀ P₁ V₀ V₁ W₀ W₁) 1 2)ᴴ v ∈
        (insertedTwoSiteMap (mixedEndpointBase B₀ B₁) (bondInterpolationMatrix D₀ D₁ γ)).range)
    (X : Matrix (Fin D₀) (Fin D₀) ℂ) :
    bondOneActionGauge (W₀ 0) * X * bondOneActionAnalysis (V₀ 0) =
      (bondOneActionAnalysis (V₀ 0))ᴴ * X * (bondOneActionGauge (W₀ 0))ᴴ := by
  let M := mixedEndpointMPO P₀ P₁ V₀ V₁ W₀ W₁
  let O₂ := mpoWithBoundary M 1 2
  let Y₀ := bondOneActionGauge (W₀ 0)
  let U₀ := bondOneActionAnalysis (V₀ 0)
  let Xblk : EuclideanSpace ℂ (Fin (D₀ + D₁) × Fin (D₀ + D₁)) :=
    WithLp.toLp 2 fun p =>
      match finSumFinEquiv.symm p.1, finSumFinEquiv.symm p.2 with
      | .inl a, .inl b => X a b
      | _, _ => 0
  let v := insertedTwoSiteMap (mixedEndpointBase B₀ B₁) (bondInterpolationMatrix D₀ D₁ γ) Xblk
  obtain ⟨z, hz⟩ := hInv v ⟨Xblk, rfl⟩
  let Z₀₀ : Matrix (Fin D₀) (Fin D₀) ℂ :=
    Matrix.of fun r s => z (finSumFinEquiv (.inl r), finSumFinEquiv (.inl s))
  have hXblk₀₀ : Matrix.of (fun r s : Fin D₀ =>
      Xblk (finSumFinEquiv (.inl r), finSumFinEquiv (.inl s))) = X := by ext r s; simp [Xblk]
  have hZ00_eq1 : Z₀₀ = Y₀ * X * U₀ := by
    apply sub_eq_zero.mp
    refine eq_zero_of_inserted_pair_trace_eq_zero B₀ hB₀ 1 _ one_ne_zero fun q₁ q₂ => ?_
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := finProdFinEquiv.surjective q₁
    obtain ⟨⟨a₂, b₂⟩, rfl⟩ := finProdFinEquiv.surjective q₂
    let σ : Cfg ((D₀ + D₁) * (D₀ + D₁)) 2 :=
      ![mixedEndpointPhysicalEquiv D₀ D₁ (.inl a₁, .inl b₁),
        mixedEndpointPhysicalEquiv D₀ D₁ (.inl a₂, .inl b₂)]
    have hσ : (insertedTwoSiteMap (mixedEndpointBase B₀ B₁)
        (bondInterpolationMatrix D₀ D₁ γ) z) σ = Matrix.toEuclideanLin O₂ᴴ v σ :=
      congrArg (fun w : EuclideanSpace ℂ (Cfg ((D₀ + D₁) * (D₀ + D₁)) 2) => w σ) hz
    rw [insertedTwoSiteMap_sector00 B₀ B₁ γ z a₁ b₁ a₂ b₂] at hσ
    have hLHS : Matrix.toEuclideanLin O₂ᴴ v σ =
        ((1 - γ : ℝ) : ℂ) * Matrix.trace
          (B₀ (finProdFinEquiv (a₁, b₁)) * B₀ (finProdFinEquiv (a₂, b₂)) * (Y₀ * X * U₀)) := by
      change ∑ τ, star (O₂ τ σ) * v τ = _
      rw [sum_cfg_two_eq]
      simp only [Fintype.sum_sum_type, O₂, M, σ, mpoWithBoundary_mixedEndpointMPO_one_two_apply,
        mixedEndpointMPOLetter_inr_fst_inl, mixedEndpointMPOLetter_inr_snd_inl,
        mixedEndpointMPOLetter_inl_inl, Matrix.fromBlocks_multiply, Matrix.trace_fromBlocks,
        Matrix.trace_zero, zero_mul, mul_zero, add_zero, star_zero, Finset.sum_const_zero]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_one]
      simp_rw [star_mul, v, insertedTwoSiteMap_sector00, hXblk₀₀]
      rw [sum_star_trace_eq_trace_mul_sum B₀ P₀ ((1 - γ : ℝ) : ℂ) X a₁ b₁ a₂ b₂, hstar₀, hstar₀]
      congr 1
      calc Matrix.trace (U₀ * B₀ (finProdFinEquiv (a₁, b₁)) * Y₀ *
              (U₀ * B₀ (finProdFinEquiv (a₂, b₂)) * Y₀) * X)
          = Matrix.trace (U₀ * (B₀ (finProdFinEquiv (a₁, b₁)) * (Y₀ * U₀) *
              B₀ (finProdFinEquiv (a₂, b₂)) * Y₀ * X)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (B₀ (finProdFinEquiv (a₁, b₁)) * B₀ (finProdFinEquiv (a₂, b₂)) *
              (Y₀ * X * U₀)) := by
            rw [hYU₀, Matrix.mul_one, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [hLHS] at hσ
    have heq := mul_left_cancel₀ h1γ0 hσ
    rwa [Matrix.mul_one, Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero]
  have hZ00_eq2 : Z₀₀ = U₀ᴴ * X * Y₀ᴴ := by
    let j₀ : Fin D₁ := ⟨0, NeZero.pos D₁⟩
    ext l₂ k₁
    let σ : Cfg ((D₀ + D₁) * (D₀ + D₁)) 2 :=
      ![mixedEndpointPhysicalEquiv D₀ D₁ (.inl k₁, .inr j₀),
        mixedEndpointPhysicalEquiv D₀ D₁ (.inr j₀, .inl l₂)]
    have hσ : (insertedTwoSiteMap (mixedEndpointBase B₀ B₁)
        (bondInterpolationMatrix D₀ D₁ γ) z) σ = Matrix.toEuclideanLin O₂ᴴ v σ :=
      congrArg (fun w : EuclideanSpace ℂ (Cfg ((D₀ + D₁) * (D₀ + D₁)) 2) => w σ) hz
    have hσ_lhs : (insertedTwoSiteMap (mixedEndpointBase B₀ B₁)
        (bondInterpolationMatrix D₀ D₁ γ) z) σ = (γ : ℂ) * Z₀₀ l₂ k₁ := by
      simpa only [σ, Z₀₀, Matrix.of_apply, ↓reduceIte] using
        insertedTwoSiteMap_sector01_10 B₀ B₁ γ z k₁ l₂ j₀ j₀
    rw [hσ_lhs] at hσ
    have hLHS : Matrix.toEuclideanLin O₂ᴴ v σ = (γ : ℂ) * (U₀ᴴ * X * Y₀ᴴ) l₂ k₁ := by
      change ∑ τ, star (O₂ τ σ) * v τ = _
      rw [sum_cfg_two_eq]
      simp only [Fintype.sum_sum_type, O₂, M, σ, mpoWithBoundary_mixedEndpointMPO_one_two_apply,
        mixedEndpointMPOLetter_inl_fst_inr, mixedEndpointMPOLetter_inr_fst_inl,
        mixedEndpointMPOLetter_inl_snd_inr, mixedEndpointMPOLetter_inr_snd_inl,
        mixedEndpointMPOLetter_inl_inr, mixedEndpointMPOLetter_inr_inl, Matrix.fromBlocks_multiply,
        Matrix.trace_fromBlocks, Matrix.trace_zero, zero_mul, mul_zero, add_zero, zero_add,
        star_zero, Finset.sum_const_zero]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
        Fin.sum_univ_one]
      simp_rw [v, insertedTwoSiteMap_sector01_10, mul_ite, mul_zero]
      have hcol : ∀ (r₁ : Fin D₀) (s₁ : Fin D₁) (s₂ : Fin D₀),
          (∑ r₂ : Fin D₁, if s₁ = r₂ then
            star (W₀ 0 (finProdFinEquiv (0, k₁)) r₁ * V₁ 0 s₁ (finProdFinEquiv (0, j₀)) *
              (W₁ 0 (finProdFinEquiv (0, j₀)) r₂ * V₀ 0 s₂ (finProdFinEquiv (0, l₂)))) *
              ((γ : ℂ) * Xblk (finSumFinEquiv (.inl s₂), finSumFinEquiv (.inl r₁))) else 0) =
            (γ : ℂ) * (star (V₁ 0 s₁ (finProdFinEquiv (0, j₀))) *
              star (W₁ 0 (finProdFinEquiv (0, j₀)) s₁)) *
              (U₀ᴴ l₂ s₂ * X s₂ r₁ * Y₀ᴴ r₁ k₁) := by
        intro r₁ s₁ s₂
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte, Xblk, Equiv.symm_apply_apply, star_mul,
          U₀, Y₀, bondOneActionAnalysis, bondOneActionGauge, Matrix.conjTranspose_apply]
        ring
      have hswap : (∑ r₁ : Fin D₀, ∑ s₁ : Fin D₁, ∑ r₂ : Fin D₁, ∑ s₂ : Fin D₀,
          if s₁ = r₂ then
            star (W₀ 0 (finProdFinEquiv (0, k₁)) r₁ * V₁ 0 s₁ (finProdFinEquiv (0, j₀)) *
              (W₁ 0 (finProdFinEquiv (0, j₀)) r₂ * V₀ 0 s₂ (finProdFinEquiv (0, l₂)))) *
              ((γ : ℂ) * Xblk (finSumFinEquiv (.inl s₂), finSumFinEquiv (.inl r₁))) else 0) =
          ∑ r₁ : Fin D₀, ∑ s₁ : Fin D₁, ∑ s₂ : Fin D₀,
            (γ : ℂ) * (star (V₁ 0 s₁ (finProdFinEquiv (0, j₀))) *
              star (W₁ 0 (finProdFinEquiv (0, j₀)) s₁)) *
              (U₀ᴴ l₂ s₂ * X s₂ r₁ * Y₀ᴴ r₁ k₁) := by
        refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun s₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s₂ _ => hcol r₁ s₁ s₂
      rw [hswap]
      have hY₁U₁ : ∑ s₁ : Fin D₁,
          star (V₁ 0 s₁ (finProdFinEquiv (0, j₀))) *
            star (W₁ 0 (finProdFinEquiv (0, j₀)) s₁) = 1 := by
        have hdiag := congrFun (congrFun hYU₁ j₀) j₀
        simp only [bondOneActionGauge, bondOneActionAnalysis, Matrix.mul_apply,
          Matrix.one_apply_eq] at hdiag
        simpa [star_sum, star_mul] using congrArg star hdiag
      calc ∑ r₁ : Fin D₀, ∑ s₁ : Fin D₁, ∑ s₂ : Fin D₀,
              (γ : ℂ) * (star (V₁ 0 s₁ (finProdFinEquiv (0, j₀))) *
                star (W₁ 0 (finProdFinEquiv (0, j₀)) s₁)) *
                (U₀ᴴ l₂ s₂ * X s₂ r₁ * Y₀ᴴ r₁ k₁)
          = (γ : ℂ) * (∑ s₁ : Fin D₁,
              star (V₁ 0 s₁ (finProdFinEquiv (0, j₀))) *
                star (W₁ 0 (finProdFinEquiv (0, j₀)) s₁)) *
              (∑ r₁ : Fin D₀, ∑ s₂ : Fin D₀, U₀ᴴ l₂ s₂ * X s₂ r₁ * Y₀ᴴ r₁ k₁) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s₂ _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = (γ : ℂ) * (U₀ᴴ * X * Y₀ᴴ) l₂ k₁ := by
            rw [hY₁U₁, mul_one]
            congr 1
            simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [hLHS] at hσ
    exact mul_left_cancel₀ hγ0 hσ
  exact hZ00_eq1.symm.trans hZ00_eq2

/-- Right-endpoint gauge conjugation identity extracted from two-site invariance of the
interior ground space under `O₂ᴴ`. -/
private theorem right_conj_eq_of_inv [NeZero D₀] [NeZero D₁]
    (B₀ : MPSTensor (D₀ * D₀) D₀) (B₁ : MPSTensor (D₁ * D₁) D₁)
    (hB₁ : Kraus.IsInjective B₁)
    (P₀ : MPOTensor (D₀ * D₀) 1) (P₁ : MPOTensor (D₁ * D₁) 1)
    (V₀ : Fin 1 → Matrix (Fin D₀) (Fin (1 * D₀)) ℂ)
    (V₁ : Fin 1 → Matrix (Fin D₁) (Fin (1 * D₁)) ℂ)
    (W₀ : Fin 1 → Matrix (Fin (1 * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin 1 → Matrix (Fin (1 * D₁)) (Fin D₁) ℂ)
    (hYU₀ : bondOneActionGauge (W₀ 0) * bondOneActionAnalysis (V₀ 0) = 1)
    (hYU₁ : bondOneActionGauge (W₁ 0) * bondOneActionAnalysis (V₁ 0) = 1)
    (hstar₁ : ∀ q, ∑ p, star (physicalSlice P₁ 0 0 p q) • B₁ p =
      bondOneActionAnalysis (V₁ 0) * B₁ q * bondOneActionGauge (W₁ 0))
    {γ : ℝ} (hγ0 : (γ : ℂ) ≠ 0) (h1γ0 : ((1 - γ : ℝ) : ℂ) ≠ 0)
    (hInv : ∀ v ∈ (insertedTwoSiteMap (mixedEndpointBase B₀ B₁)
        (bondInterpolationMatrix D₀ D₁ γ)).range,
      Matrix.toEuclideanLin (mpoWithBoundary (mixedEndpointMPO P₀ P₁ V₀ V₁ W₀ W₁) 1 2)ᴴ v ∈
        (insertedTwoSiteMap (mixedEndpointBase B₀ B₁) (bondInterpolationMatrix D₀ D₁ γ)).range)
    (X : Matrix (Fin D₁) (Fin D₁) ℂ) :
    bondOneActionGauge (W₁ 0) * X * bondOneActionAnalysis (V₁ 0) =
      (bondOneActionAnalysis (V₁ 0))ᴴ * X * (bondOneActionGauge (W₁ 0))ᴴ := by
  let M := mixedEndpointMPO P₀ P₁ V₀ V₁ W₀ W₁
  let O₂ := mpoWithBoundary M 1 2
  let Y₁ := bondOneActionGauge (W₁ 0)
  let U₁ := bondOneActionAnalysis (V₁ 0)
  let Xblk : EuclideanSpace ℂ (Fin (D₀ + D₁) × Fin (D₀ + D₁)) :=
    WithLp.toLp 2 fun p =>
      match finSumFinEquiv.symm p.1, finSumFinEquiv.symm p.2 with
      | .inr a, .inr b => X a b
      | _, _ => 0
  let v := insertedTwoSiteMap (mixedEndpointBase B₀ B₁) (bondInterpolationMatrix D₀ D₁ γ) Xblk
  obtain ⟨z, hz⟩ := hInv v ⟨Xblk, rfl⟩
  let Z₁₁ : Matrix (Fin D₁) (Fin D₁) ℂ :=
    Matrix.of fun r s => z (finSumFinEquiv (.inr r), finSumFinEquiv (.inr s))
  have hXblk₁₁ : Matrix.of (fun r s : Fin D₁ =>
      Xblk (finSumFinEquiv (.inr r), finSumFinEquiv (.inr s))) = X := by ext r s; simp [Xblk]
  have hZ11_eq1 : Z₁₁ = Y₁ * X * U₁ := by
    apply sub_eq_zero.mp
    refine eq_zero_of_inserted_pair_trace_eq_zero B₁ hB₁ 1 _ one_ne_zero fun q₁ q₂ => ?_
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := finProdFinEquiv.surjective q₁
    obtain ⟨⟨a₂, b₂⟩, rfl⟩ := finProdFinEquiv.surjective q₂
    let σ : Cfg ((D₀ + D₁) * (D₀ + D₁)) 2 :=
      ![mixedEndpointPhysicalEquiv D₀ D₁ (.inr a₁, .inr b₁),
        mixedEndpointPhysicalEquiv D₀ D₁ (.inr a₂, .inr b₂)]
    have hσ : (insertedTwoSiteMap (mixedEndpointBase B₀ B₁)
        (bondInterpolationMatrix D₀ D₁ γ) z) σ = Matrix.toEuclideanLin O₂ᴴ v σ :=
      congrArg (fun w : EuclideanSpace ℂ (Cfg ((D₀ + D₁) * (D₀ + D₁)) 2) => w σ) hz
    rw [insertedTwoSiteMap_sector11 B₀ B₁ γ z a₁ b₁ a₂ b₂] at hσ
    have hLHS : Matrix.toEuclideanLin O₂ᴴ v σ =
        (γ : ℂ) * Matrix.trace
          (B₁ (finProdFinEquiv (a₁, b₁)) * B₁ (finProdFinEquiv (a₂, b₂)) * (Y₁ * X * U₁)) := by
      change ∑ τ, star (O₂ τ σ) * v τ = _
      rw [sum_cfg_two_eq]
      simp only [Fintype.sum_sum_type, O₂, M, σ, mpoWithBoundary_mixedEndpointMPO_one_two_apply,
        mixedEndpointMPOLetter_inl_fst_inr, mixedEndpointMPOLetter_inl_snd_inr,
        mixedEndpointMPOLetter_inr_inr, Matrix.fromBlocks_multiply, Matrix.trace_fromBlocks,
        Matrix.trace_zero, zero_mul, mul_zero, add_zero, zero_add, star_zero, Finset.sum_const_zero]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_one]
      simp_rw [star_mul, v, insertedTwoSiteMap_sector11, hXblk₁₁]
      rw [sum_star_trace_eq_trace_mul_sum B₁ P₁ (γ : ℂ) X a₁ b₁ a₂ b₂, hstar₁, hstar₁]
      congr 1
      calc Matrix.trace (U₁ * B₁ (finProdFinEquiv (a₁, b₁)) * Y₁ *
              (U₁ * B₁ (finProdFinEquiv (a₂, b₂)) * Y₁) * X)
          = Matrix.trace (U₁ * (B₁ (finProdFinEquiv (a₁, b₁)) * (Y₁ * U₁) *
              B₁ (finProdFinEquiv (a₂, b₂)) * Y₁ * X)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (B₁ (finProdFinEquiv (a₁, b₁)) * B₁ (finProdFinEquiv (a₂, b₂)) *
              (Y₁ * X * U₁)) := by
            rw [hYU₁, Matrix.mul_one, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [hLHS] at hσ
    have heq := mul_left_cancel₀ hγ0 hσ
    rwa [Matrix.mul_one, Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero]
  have hZ11_eq2 : Z₁₁ = U₁ᴴ * X * Y₁ᴴ := by
    let i₀ : Fin D₀ := ⟨0, NeZero.pos D₀⟩
    ext l₂ k₁
    let σ : Cfg ((D₀ + D₁) * (D₀ + D₁)) 2 :=
      ![mixedEndpointPhysicalEquiv D₀ D₁ (.inr k₁, .inl i₀),
        mixedEndpointPhysicalEquiv D₀ D₁ (.inl i₀, .inr l₂)]
    have hσ : (insertedTwoSiteMap (mixedEndpointBase B₀ B₁)
        (bondInterpolationMatrix D₀ D₁ γ) z) σ = Matrix.toEuclideanLin O₂ᴴ v σ :=
      congrArg (fun w : EuclideanSpace ℂ (Cfg ((D₀ + D₁) * (D₀ + D₁)) 2) => w σ) hz
    have hσ_lhs : (insertedTwoSiteMap (mixedEndpointBase B₀ B₁)
        (bondInterpolationMatrix D₀ D₁ γ) z) σ = ((1 - γ : ℝ) : ℂ) * Z₁₁ l₂ k₁ := by
      simpa only [σ, Z₁₁, Matrix.of_apply, ↓reduceIte] using
        insertedTwoSiteMap_sector10_01 B₀ B₁ γ z i₀ i₀ k₁ l₂
    rw [hσ_lhs] at hσ
    have hLHS : Matrix.toEuclideanLin O₂ᴴ v σ = ((1 - γ : ℝ) : ℂ) * (U₁ᴴ * X * Y₁ᴴ) l₂ k₁ := by
      change ∑ τ, star (O₂ τ σ) * v τ = _
      rw [sum_cfg_two_eq]
      simp only [Fintype.sum_sum_type, O₂, M, σ, mpoWithBoundary_mixedEndpointMPO_one_two_apply,
        mixedEndpointMPOLetter_inl_fst_inr, mixedEndpointMPOLetter_inr_fst_inl,
        mixedEndpointMPOLetter_inl_snd_inr, mixedEndpointMPOLetter_inr_snd_inl,
        mixedEndpointMPOLetter_inl_inr, mixedEndpointMPOLetter_inr_inl, Matrix.fromBlocks_multiply,
        Matrix.trace_fromBlocks, Matrix.trace_zero, zero_mul, mul_zero, add_zero, zero_add,
        star_zero, Finset.sum_const_zero]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
        Fin.sum_univ_one]
      simp_rw [v, insertedTwoSiteMap_sector10_01, mul_ite, mul_zero]
      have hcol : ∀ (r₁ : Fin D₁) (s₁ : Fin D₀) (s₂ : Fin D₁),
          (∑ r₂ : Fin D₀, if s₁ = r₂ then
            star (W₁ 0 (finProdFinEquiv (0, k₁)) r₁ * V₀ 0 s₁ (finProdFinEquiv (0, i₀)) *
              (W₀ 0 (finProdFinEquiv (0, i₀)) r₂ * V₁ 0 s₂ (finProdFinEquiv (0, l₂)))) *
              (((1 - γ : ℝ) : ℂ) *
                Xblk (finSumFinEquiv (.inr s₂), finSumFinEquiv (.inr r₁))) else 0) =
            ((1 - γ : ℝ) : ℂ) * (star (V₀ 0 s₁ (finProdFinEquiv (0, i₀))) *
              star (W₀ 0 (finProdFinEquiv (0, i₀)) s₁)) *
              (U₁ᴴ l₂ s₂ * X s₂ r₁ * Y₁ᴴ r₁ k₁) := by
        intro r₁ s₁ s₂
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte, Xblk, Equiv.symm_apply_apply, star_mul,
          U₁, Y₁, bondOneActionAnalysis, bondOneActionGauge, Matrix.conjTranspose_apply]
        ring
      have hswap : (∑ r₁ : Fin D₁, ∑ s₁ : Fin D₀, ∑ r₂ : Fin D₀, ∑ s₂ : Fin D₁,
          if s₁ = r₂ then
            star (W₁ 0 (finProdFinEquiv (0, k₁)) r₁ * V₀ 0 s₁ (finProdFinEquiv (0, i₀)) *
              (W₀ 0 (finProdFinEquiv (0, i₀)) r₂ * V₁ 0 s₂ (finProdFinEquiv (0, l₂)))) *
              (((1 - γ : ℝ) : ℂ) *
                Xblk (finSumFinEquiv (.inr s₂), finSumFinEquiv (.inr r₁))) else 0) =
          ∑ r₁ : Fin D₁, ∑ s₁ : Fin D₀, ∑ s₂ : Fin D₁,
            ((1 - γ : ℝ) : ℂ) * (star (V₀ 0 s₁ (finProdFinEquiv (0, i₀))) *
              star (W₀ 0 (finProdFinEquiv (0, i₀)) s₁)) *
              (U₁ᴴ l₂ s₂ * X s₂ r₁ * Y₁ᴴ r₁ k₁) := by
        refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun s₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s₂ _ => hcol r₁ s₁ s₂
      rw [hswap]
      have hY₀U₀ : ∑ s₁ : Fin D₀,
          star (V₀ 0 s₁ (finProdFinEquiv (0, i₀))) *
            star (W₀ 0 (finProdFinEquiv (0, i₀)) s₁) = 1 := by
        have hdiag := congrFun (congrFun hYU₀ i₀) i₀
        simp only [bondOneActionGauge, bondOneActionAnalysis, Matrix.mul_apply,
          Matrix.one_apply_eq] at hdiag
        simpa [star_sum, star_mul] using congrArg star hdiag
      calc ∑ r₁ : Fin D₁, ∑ s₁ : Fin D₀, ∑ s₂ : Fin D₁,
              ((1 - γ : ℝ) : ℂ) * (star (V₀ 0 s₁ (finProdFinEquiv (0, i₀))) *
                star (W₀ 0 (finProdFinEquiv (0, i₀)) s₁)) *
                (U₁ᴴ l₂ s₂ * X s₂ r₁ * Y₁ᴴ r₁ k₁)
          = ((1 - γ : ℝ) : ℂ) * (∑ s₁ : Fin D₀,
              star (V₀ 0 s₁ (finProdFinEquiv (0, i₀))) *
                star (W₀ 0 (finProdFinEquiv (0, i₀)) s₁)) *
              (∑ r₁ : Fin D₁, ∑ s₂ : Fin D₁, U₁ᴴ l₂ s₂ * X s₂ r₁ * Y₁ᴴ r₁ k₁) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s₂ _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = ((1 - γ : ℝ) : ℂ) * (U₁ᴴ * X * Y₁ᴴ) l₂ k₁ := by
            rw [hY₀U₀, mul_one]
            congr 1
            simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [hLHS] at hσ
    exact mul_left_cancel₀ h1γ0 hσ
  exact hZ11_eq1.symm.trans hZ11_eq2

end SectorComparisons

section SharpNecessity

variable {d₀ d₁ D₀ D₁ : ℕ}

/-- **Sharp necessity of unitary-up-to-scalar action gauges.**
Let `A₀, A₁` be one-site injective MPS tensors with positive bond dimensions,
and let `T₀, T₁` be bond-one endpoint MPOs with unitary on-site matrices acting
on `A₀, A₁` with action multiplicity `1`. If the enlarged mixed parent
interaction commutes with the periodic two-site common operator
`mpo (arbitraryPhysicalMixedMPO ...) 2` at even a single interior parameter
`γ ∈ (0, 1)`, then BOTH action gauges `Y₀ = bondOneActionGauge (W₀ 0)` and
`Y₁ = bondOneActionGauge (W₁ 0)` must be nonzero scalar multiples of unitary
matrices.

Source context: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5,
lines 1600–1631 and 1687–1692;
`docs/paper-gaps/glm23_mixed_path_parent_commutation.tex`. -/
theorem exists_smul_bondOneActionGauge_mem_unitaryGroup_of_commute
    [NeZero D₀] [NeZero D₁]
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    {T₀ : MPOTensor d₀ 1} {T₁ : MPOTensor d₁ 1}
    (hu₀ : physicalSlice T₀ 0 0 ∈ Matrix.unitaryGroup (Fin d₀) ℂ)
    (hu₁ : physicalSlice T₁ 0 0 ∈ Matrix.unitaryGroup (Fin d₁) ℂ)
    {V₀ : Fin 1 → Matrix (Fin D₀) (Fin (1 * D₀)) ℂ}
    {V₁ : Fin 1 → Matrix (Fin D₁) (Fin (1 * D₁)) ℂ}
    {W₀ : Fin 1 → Matrix (Fin (1 * D₀)) (Fin D₀) ℂ}
    {W₁ : Fin 1 → Matrix (Fin (1 * D₁)) (Fin D₁) ℂ}
    (h₀ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₀ A₀)
      (fun _ : Fin 1 => A₀) V₀ W₀)
    (h₁ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₁ A₁)
      (fun _ : Fin 1 => A₁) V₁ W₁)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hcomm : Commute (arbitraryPhysicalMixedInteraction A₀ A₁ γ)
      (mpo (arbitraryPhysicalMixedMPO A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁) 2)) :
    (∃ c₀ : ℂ, c₀ ≠ 0 ∧ c₀ • bondOneActionGauge (W₀ 0) ∈ Matrix.unitaryGroup (Fin D₀) ℂ) ∧
    (∃ c₁ : ℂ, c₁ ≠ 0 ∧ c₁ • bondOneActionGauge (W₁ 0) ∈ Matrix.unitaryGroup (Fin D₁) ℂ) := by
  let B₀ := polarPosTensor A₀
  let B₁ := polarPosTensor A₁
  let P₀ := polarSupportMPO A₀ T₀
  let P₁ := polarSupportMPO A₁ T₁
  let M := mixedEndpointMPO P₀ P₁ V₀ V₁ W₀ W₁
  let O₂ := mpoWithBoundary M 1 2
  let H := mixedEndpointParentInteraction B₀ B₁ γ
  let S := (insertedTwoSiteMap (mixedEndpointBase B₀ B₁) (bondInterpolationMatrix D₀ D₁ γ)).range
  have hUY₀ : bondOneActionAnalysis (V₀ 0) * bondOneActionGauge (W₀ 0) = 1 :=
    bondOneActionAnalysis_mul_bondOneActionGauge (h₀.retract 0)
  have hYU₀ : bondOneActionGauge (W₀ 0) * bondOneActionAnalysis (V₀ 0) = 1 :=
    mul_eq_one_comm.mp hUY₀
  have hUY₁ : bondOneActionAnalysis (V₁ 0) * bondOneActionGauge (W₁ 0) = 1 :=
    bondOneActionAnalysis_mul_bondOneActionGauge (h₁.retract 0)
  have hYU₁ : bondOneActionGauge (W₁ 0) * bondOneActionAnalysis (V₁ 0) = 1 :=
    mul_eq_one_comm.mp hUY₁
  have hcomm_supp : Commute H O₂ :=
    commute_mixedEndpointParentInteraction_of_commute_arbitrary A₀ A₁ γ hcomm
  have hH_herm : Hᴴ = H := (posSemidef_mixedEndpointParentInteraction B₀ B₁ γ).isHermitian.eq
  have hcomm_adj : Commute H O₂ᴴ := by
    have h := congrArg Matrix.conjTranspose hcomm_supp.eq
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH_herm] at h
    exact h.symm
  have hInv : ∀ v ∈ S, Matrix.toEuclideanLin O₂ᴴ v ∈ S := by
    intro v hv
    have hv0 : Matrix.toEuclideanLin H v = 0 := by
      rw [toEuclideanLin_mixedEndpointParentInteraction]
      change v - S.starProjection v = 0
      rw [Submodule.starProjection_eq_self_iff.mpr hv, sub_self]
    have hOv0 : Matrix.toEuclideanLin H (Matrix.toEuclideanLin O₂ᴴ v) = 0 := by
      rw [← LinearMap.comp_apply, ← Matrix.toEuclideanLin_mul, hcomm_adj.eq,
        Matrix.toEuclideanLin_mul, LinearMap.comp_apply, hv0, map_zero]
    rw [toEuclideanLin_mixedEndpointParentInteraction] at hOv0
    have hproj : Matrix.toEuclideanLin O₂ᴴ v = S.starProjection (Matrix.toEuclideanLin O₂ᴴ v) :=
      sub_eq_zero.mp hOv0
    rw [hproj]
    exact Submodule.starProjection_apply_mem S _
  have hstar₀ := sum_star_smul_eq_analysis_mul_gauge
    (polarSupportMPO_physicalSlice_mem_unitaryGroup hInj₀ hu₀ h₀) hUY₀
    (sum_smul_eq_bondOneActionGauge_mul_mul (isBiorthogonalDecomposition_polarSupportMPO h₀))
  have hstar₁ := sum_star_smul_eq_analysis_mul_gauge
    (polarSupportMPO_physicalSlice_mem_unitaryGroup hInj₁ hu₁ h₁) hUY₁
    (sum_smul_eq_bondOneActionGauge_mul_mul (isBiorthogonalDecomposition_polarSupportMPO h₁))
  have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hγ.1)
  have h1γ0 : ((1 - γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt hγ.2))
  exact ⟨exists_smul_mem_unitaryGroup_of_forall_conj_eq hUY₀
      (left_conj_eq_of_inv B₀ B₁ (isInjective_polarPosTensor hInj₀) P₀ P₁ V₀ V₁ W₀ W₁
        hYU₀ hYU₁ hstar₀ hγ0 h1γ0 hInv),
    exists_smul_mem_unitaryGroup_of_forall_conj_eq hUY₁
      (right_conj_eq_of_inv B₀ B₁ (isInjective_polarPosTensor hInj₁) P₀ P₁ V₀ V₁ W₀ W₁
        hYU₀ hYU₁ hstar₁ hγ0 h1γ0 hInv)⟩

/-- **Complete iff characterization for unitary on-site group representations.**
On injective positive-bond-dimension endpoints with unitary on-site group
representations `u₀, u₁`, commutation of the enlarged mixed parent interaction
at any interior point `γ ∈ (0, 1)` with all periodic two-site common operators
is equivalent to every action gauge being a nonzero scalar multiple of a
unitary matrix. -/
theorem commute_arbitraryPhysicalMixedInteraction_iff_unitary_action_gauges
    {G : Type*} [Group G] [NeZero D₀] [NeZero D₁]
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (T₀ : G → MPOTensor d₀ 1) (T₁ : G → MPOTensor d₁ 1)
    (V₀ : G → Fin 1 → Matrix (Fin D₀) (Fin (1 * D₀)) ℂ)
    (V₁ : G → Fin 1 → Matrix (Fin D₁) (Fin (1 * D₁)) ℂ)
    (W₀ : G → Fin 1 → Matrix (Fin (1 * D₀)) (Fin D₀) ℂ)
    (W₁ : G → Fin 1 → Matrix (Fin (1 * D₁)) (Fin D₁) ℂ)
    (u₀ : G →* Matrix.unitaryGroup (Fin d₀) ℂ) (u₁ : G →* Matrix.unitaryGroup (Fin d₁) ℂ)
    (hT₀ : ∀ g, physicalSlice (T₀ g) 0 0 = u₀ g) (hT₁ : ∀ g, physicalSlice (T₁ g) 0 0 = u₁ g)
    (h₀ : ∀ g, IsBiorthogonalDecomposition (MPOTensor.actTensor (T₀ g) A₀)
      (fun _ : Fin 1 => A₀) (V₀ g) (W₀ g))
    (h₁ : ∀ g, IsBiorthogonalDecomposition (MPOTensor.actTensor (T₁ g) A₁)
      (fun _ : Fin 1 => A₁) (V₁ g) (W₁ g))
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ g, Commute (arbitraryPhysicalMixedInteraction A₀ A₁ γ)
        (mpo (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ g) (T₁ g) (V₀ g) (V₁ g) (W₀ g) (W₁ g)) 2)) ↔
    (∀ g,
      (∃ c₀ : ℂ, c₀ ≠ 0 ∧ c₀ • bondOneActionGauge (W₀ g 0) ∈ Matrix.unitaryGroup (Fin D₀) ℂ) ∧
      (∃ c₁ : ℂ, c₁ ≠ 0 ∧ c₁ • bondOneActionGauge (W₁ g 0) ∈ Matrix.unitaryGroup (Fin D₁) ℂ)) := by
  constructor
  · intro hcomm g
    exact exists_smul_bondOneActionGauge_mem_unitaryGroup_of_commute A₀ A₁ hInj₀ hInj₁
      (by rw [hT₀]; exact (u₀ g).property) (by rw [hT₁]; exact (u₁ g).property) (h₀ g) (h₁ g) hγ
      (hcomm g)
  · intro hY g
    rw [← mpoWithBoundary_one]
    exact arbitraryPhysicalMixedInteraction_commute_mpoWithBoundary_of_unitary
      A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ hInj₀ hInj₁ u₀ u₁ hT₀ hT₁ h₀ h₁
      (fun h => (hY h).1) (fun h => (hY h).2) (Set.Ioo_subset_Icc_self hγ) g 1

/-- **General obstruction to union adjoint-closure without unitary gauges.**
For ANY family of `m = 1` bond-one actions on injective positive-bond-dimension
endpoints, if some label `a` with unitary endpoint on-site matrices has a
non-unitary-up-to-scalar action gauge at either endpoint, then the union of the
two-site boundary ranges of the family's common operators cannot be closed
under conjugate transposition. -/
theorem not_union_adjoint_closed_of_not_unitary_action_gauge
    {ι : Type*} [NeZero D₀] [NeZero D₁]
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (T₀ : ι → MPOTensor d₀ 1) (T₁ : ι → MPOTensor d₁ 1)
    (V₀ : ι → Fin 1 → Matrix (Fin D₀) (Fin (1 * D₀)) ℂ)
    (V₁ : ι → Fin 1 → Matrix (Fin D₁) (Fin (1 * D₁)) ℂ)
    (W₀ : ι → Fin 1 → Matrix (Fin (1 * D₀)) (Fin D₀) ℂ)
    (W₁ : ι → Fin 1 → Matrix (Fin (1 * D₁)) (Fin D₁) ℂ)
    (h₀ : ∀ i, IsBiorthogonalDecomposition (MPOTensor.actTensor (T₀ i) A₀)
      (fun _ : Fin 1 => A₀) (V₀ i) (W₀ i))
    (h₁ : ∀ i, IsBiorthogonalDecomposition (MPOTensor.actTensor (T₁ i) A₁)
      (fun _ : Fin 1 => A₁) (V₁ i) (W₁ i))
    (a : ι)
    (hu₀ : physicalSlice (T₀ a) 0 0 ∈ Matrix.unitaryGroup (Fin d₀) ℂ)
    (hu₁ : physicalSlice (T₁ a) 0 0 ∈ Matrix.unitaryGroup (Fin d₁) ℂ)
    (hnot : ¬ ((∃ c₀ : ℂ, c₀ ≠ 0 ∧
        c₀ • bondOneActionGauge (W₀ a 0) ∈ Matrix.unitaryGroup (Fin D₀) ℂ) ∧
      (∃ c₁ : ℂ, c₁ ≠ 0 ∧
        c₁ • bondOneActionGauge (W₁ a 0) ∈ Matrix.unitaryGroup (Fin D₁) ℂ))) :
    ¬ (∀ i (X : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ),
        ∃ j, ∃ Y : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ,
          (mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ i) (T₁ i)
            (V₀ i) (V₁ i) (W₀ i) (W₁ i)) X 2)ᴴ =
          mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ j) (T₁ j)
            (V₀ j) (V₁ j) (W₀ j) (W₁ j)) Y 2) := by
  intro hstar
  have hγ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hcomm : Commute (arbitraryPhysicalMixedInteraction A₀ A₁ (1 / 2))
      (mpo (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a) (W₀ a) (W₁ a)) 2) := by
    rw [arbitraryPhysicalMixedInteraction_eq_parent_of_mem_Ioo A₀ A₁ hγ, ← mpoWithBoundary_one]
    exact parentInteraction_matrix_commute_mpoWithBoundary_of_forall_isBoundaryCompatible
      (T := fun i => arbitraryPhysicalMixedMPO A₀ A₁ (T₀ i) (T₁ i) (V₀ i) (V₁ i) (W₀ i) (W₁ i))
      (fun i => isBoundaryCompatible_arbitraryPhysicalMixedInterpolation A₀ A₁ (T₀ i) (T₁ i)
        (V₀ i) (V₁ i) (W₀ i) (W₁ i) (h₀ i) (h₁ i) (1 / 2))
      (by norm_num) hstar a 1
  exact hnot (exists_smul_bondOneActionGauge_mem_unitaryGroup_of_commute A₀ A₁ hInj₀ hInj₁
    hu₀ hu₁ (h₀ a) (h₁ a) hγ hcomm)

end SharpNecessity

end MPSTensor.MPOSymmetry
