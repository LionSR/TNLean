/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousLeftInverse
public import TNLean.MPS.CanonicalForm.RenormalizationFixedPoint.ResidualIsometry
public import TNLean.MPS.ParentHamiltonian.Commuting.AppendixBStructuralData
public import TNLean.MPS.ParentHamiltonian.Commuting.KroneckerTransport
public import QICLean.Analysis.Projection.CoordinateRangeProjector
import TNLean.MPS.RFP.ResidualWordSpan

/-!
# Commuting parent interactions from the residual isometry

Let `B j` be tensors with the structural form `B j = X j * Λ j * U j * (X j)⁻¹` of
arXiv:1606.00608, equation `eq:III_isometry`, whose residual tensors `U j` together form one
isometry `V` from the pairs `(j, a, b)` of virtual indices to the physical space. Think of the
pair `(j, a, b)` as an arrow from `(j, a)` to `(j, b)`. The sum of the two-site ground spaces of
the `B j` is spanned by the orthonormal vectors
`∑ b, w (j, b) • V (j, a, b) ⊗ V (j, b, c)`, where `w (j, b)` is the normalized weight of the
bond `b`. Its projector is the image under `V ⊗ V` of the virtual projector whose matrix element
between the pairs of arrows `(x, y)` and `(x', y')` is `w (t x) * w (t x')` if `x, y` and
`x', y'` are composable, `x, x'` have the same source, and `y, y'` have the same target; it
vanishes otherwise. Both products of the two placements of this projector on three sites have
the matrix element `w (t x) * w (t x') * w (t y) * w (t y')` under the same conditions.
Hence the placements commute, and so do those of the parent interaction.

## Main results

* `commute_appendixBPairMatrices_virtualBondProjector`: the virtual projectors commute.
* `coordinateRangeProjector_iSup_groundSpace_two`: the projector onto the sum of the two-site
  ground spaces.
* `hasOverlappingTwoSiteCommutation_of_groundSpace_eq_iSup`: a tensor whose two-site ground space
  is this sum has commuting overlapping parent interactions.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, equations (3.16)--(3.18),
  lines 543--578, and Appendix B, lines 1305--1307
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators Kronecker

namespace MPSTensor

variable {α : Type*} {r : ℕ} {dim : Fin r → ℕ}

/-- The source `(j, a)` of the virtual pair `(j, a, b)`. -/
def pairSource (x : BlockEntryIndex dim) : Σ j, Fin (dim j) := ⟨x.1, x.2.1⟩

/-- The target `(j, b)` of the virtual pair `(j, a, b)`. -/
def pairTarget (x : BlockEntryIndex dim) : Σ j, Fin (dim j) := ⟨x.1, x.2.2⟩

private lemma pair_ext {x y : BlockEntryIndex dim} (hs : pairSource x = pairSource y)
    (ht : pairTarget x = pairTarget y) : x = y := by
  obtain ⟨j, a, b⟩ := x
  obtain ⟨k, c, d⟩ := y
  cases hs
  cases ht
  rfl

private lemma exists_pair (g h : Σ j, Fin (dim j)) (hgh : g.1 = h.1) :
    ∃ x : BlockEntryIndex dim, pairSource x = g ∧ pairTarget x = h := by
  obtain ⟨j, a⟩ := g
  obtain ⟨k, b⟩ := h
  cases hgh
  exact ⟨⟨j, a, b⟩, rfl, rfl⟩

private lemma sector_eq_of_source_eq {x y : BlockEntryIndex dim}
    (h : pairSource x = pairSource y) : x.1 = y.1 := congrArg (fun g : Σ j, Fin (dim j) ↦ g.1) h

private lemma sector_eq_of_target_eq {x y : BlockEntryIndex dim}
    (h : pairTarget x = pairTarget y) : x.1 = y.1 := congrArg (fun g : Σ j, Fin (dim j) ↦ g.1) h

private lemma sector_eq_of_composable {x y : BlockEntryIndex dim}
    (h : pairTarget x = pairSource y) : x.1 = y.1 := congrArg (fun g : Σ j, Fin (dim j) ↦ g.1) h

/-- The virtual projector on two sites: it replaces the bond between two composable pairs by the
bond vector with coefficients `w`, and keeps the outer indices.

Source: arXiv:1606.00608, equations (3.17)--(3.18), lines 564--578. -/
noncomputable def virtualBondProjector (w : (Σ j, Fin (dim j)) → ℝ) :
    Matrix (BlockEntryIndex dim × BlockEntryIndex dim)
      (BlockEntryIndex dim × BlockEntryIndex dim) ℂ := fun p q ↦
  if pairSource p.1 = pairSource q.1 ∧ pairTarget p.2 = pairTarget q.2 ∧
      pairTarget p.1 = pairSource p.2 ∧ pairTarget q.1 = pairSource q.2 then
    (w (pairTarget p.1) * w (pairTarget q.1) : ℂ) else 0

/-- The two placements of the virtual projector on three sites commute.

Source: arXiv:1606.00608, Appendix B, lines 1305--1307. -/
theorem commute_appendixBPairMatrices_virtualBondProjector (w : (Σ j, Fin (dim j)) → ℝ) :
    Commute (appendixBLeftPairMatrix (virtualBondProjector w))
      (appendixBRightPairMatrix (virtualBondProjector w)) := by
  classical
  ext ⟨x, y, z⟩ ⟨x', y', z'⟩
  have hL : (appendixBLeftPairMatrix (virtualBondProjector w) *
      appendixBRightPairMatrix (virtualBondProjector w)) (x, y, z) (x', y', z') =
      ∑ m, virtualBondProjector w (x, y) (x', m) * virtualBondProjector w (m, z) (y', z') := by
    simp [Matrix.mul_apply, appendixBLeftPairMatrixAux, appendixBRightPairMatrixAux,
      Matrix.reindex_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have hR : (appendixBRightPairMatrix (virtualBondProjector w) *
      appendixBLeftPairMatrix (virtualBondProjector w)) (x, y, z) (x', y', z') =
      ∑ m, virtualBondProjector w (y, z) (m, z') * virtualBondProjector w (x, m) (x', y') := by
    simp [Matrix.mul_apply, appendixBLeftPairMatrixAux, appendixBRightPairMatrixAux,
      Matrix.reindex_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rw [hL, hR]
  by_cases h : pairSource x = pairSource x' ∧ pairTarget z = pairTarget z' ∧
      pairTarget x = pairSource y ∧ pairTarget y = pairSource z ∧
      pairTarget x' = pairSource y' ∧ pairTarget y' = pairSource z'
  · obtain ⟨hx, hz, hxy, hyz, hxy', hyz'⟩ := h
    obtain ⟨m, hm, hm'⟩ := exists_pair (pairTarget x') (pairTarget y)
      ((sector_eq_of_source_eq hx).symm.trans (sector_eq_of_composable hxy))
    obtain ⟨n, hn, hn'⟩ := exists_pair (pairTarget x) (pairTarget y')
      ((sector_eq_of_source_eq hx).trans (sector_eq_of_composable hxy'))
    rw [Finset.sum_eq_single m, Finset.sum_eq_single n]
    · simp only [virtualBondProjector, hx, hz, hxy, hyz, hxy', hyz', hm, hm', hn, hn', and_self,
        ite_true]
      ring
    · intro k _ hk
      by_contra hne
      refine hk (pair_ext ?_ ?_)
      · by_contra hs
        exact hne (by simp [virtualBondProjector, Ne.symm (hn ▸ hs)])
      · by_contra ht
        exact hne (by simp [virtualBondProjector, hn' ▸ ht])
    · simp
    · intro k _ hk
      by_contra hne
      refine hk (pair_ext ?_ ?_)
      · by_contra hs
        exact hne (by simp [virtualBondProjector, Ne.symm (hm ▸ hs)])
      · by_contra ht
        exact hne (by simp [virtualBondProjector, Ne.symm (hm' ▸ ht)])
    · simp
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro m _
      by_contra hne
      simp only [virtualBondProjector, mul_ite, ite_mul, mul_zero, zero_mul,
        ite_eq_right_iff, not_forall] at hne
      obtain ⟨h₁, h₂, -⟩ := hne
      exact h (by grind)
    · intro m _
      by_contra hne
      simp only [virtualBondProjector, mul_ite, ite_mul, mul_zero, zero_mul,
        ite_eq_right_iff, not_forall] at hne
      obtain ⟨h₁, h₂, -⟩ := hne
      exact h (by grind)

/-- The matrix with columns `∑ b, w (j, b) • (j, a, b) ⊗ (j, b, c)`, indexed by the outer pairs
`(j, a, c)`. -/
noncomputable def virtualBondInsertion (w : (Σ j, Fin (dim j)) → ℝ) :
    Matrix (BlockEntryIndex dim × BlockEntryIndex dim) (BlockEntryIndex dim) ℂ := fun p z ↦
  ∑ b : Fin (dim z.1), if p = (⟨z.1, z.2.1, b⟩, ⟨z.1, b, z.2.2⟩) then (w ⟨z.1, b⟩ : ℂ) else 0

private lemma virtualBondInsertion_apply (w : (Σ j, Fin (dim j)) → ℝ)
    (p : BlockEntryIndex dim × BlockEntryIndex dim) (z : BlockEntryIndex dim) :
    virtualBondInsertion w p z =
      if pairSource p.1 = pairSource z ∧ pairTarget p.2 = pairTarget z ∧
        pairTarget p.1 = pairSource p.2 then (w (pairTarget p.1) : ℂ) else 0 := by
  classical
  obtain ⟨j, a, c⟩ := z
  unfold virtualBondInsertion
  split_ifs with h
  · obtain ⟨⟨k, a', b⟩, ⟨l, b', c'⟩⟩ := p
    obtain ⟨h₁, h₂, h₃⟩ := h
    cases h₁
    cases h₂
    cases h₃
    simp [pairTarget]
  · refine Finset.sum_eq_zero fun b _ ↦ ite_eq_right ?_
    rintro rfl
    exact h ⟨rfl, rfl, rfl⟩

private lemma sum_virtualBondInsertion_mul (w : (Σ j, Fin (dim j)) → ℝ) (z : BlockEntryIndex dim)
    (f : BlockEntryIndex dim × BlockEntryIndex dim → ℂ) :
    ∑ p, virtualBondInsertion w p z * f p =
      ∑ b : Fin (dim z.1), (w ⟨z.1, b⟩ : ℂ) * f (⟨z.1, z.2.1, b⟩, ⟨z.1, b, z.2.2⟩) := by
  classical
  simp only [virtualBondInsertion, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ by simp

private lemma virtualBondInsertion_mul_conjTranspose (w : (Σ j, Fin (dim j)) → ℝ) :
    virtualBondInsertion w * (virtualBondInsertion w)ᴴ = virtualBondProjector w := by
  classical
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, virtualBondInsertion_apply]
  unfold virtualBondProjector
  split_ifs with h
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    obtain ⟨z, hz, hz'⟩ := exists_pair (pairSource p.1) (pairTarget p.2)
      (sector_eq_of_composable h₃)
    rw [Finset.sum_eq_single z]
    · simp [hz, hz', h₁, h₂, h₃, h₄]
    · intro k _ hk
      by_contra hne
      refine hk (pair_ext ?_ ?_)
      · by_contra hs
        exact hne (by simp [Ne.symm (hz ▸ hs)])
      · by_contra ht
        exact hne (by simp [Ne.symm (hz' ▸ ht)])
    · simp
  · refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_contra hne
    simp only [mul_eq_zero, star_eq_zero, ite_eq_right_iff, not_or, not_forall] at hne
    obtain ⟨⟨h₁, -⟩, ⟨h₂, -⟩⟩ := hne
    exact h (by grind)

private lemma virtualBondInsertion_isometry {w : (Σ j, Fin (dim j)) → ℝ}
    (hw : ∀ j, Fin (dim j) → ∑ b, w ⟨j, b⟩ ^ 2 = 1) :
    (virtualBondInsertion w)ᴴ * virtualBondInsertion w = 1 := by
  classical
  ext z z'
  have hsum : ((virtualBondInsertion w)ᴴ * virtualBondInsertion w) z z' =
      ∑ b : Fin (dim z.1),
        (w ⟨z.1, b⟩ : ℂ) * virtualBondInsertion w (⟨z.1, z.2.1, b⟩, ⟨z.1, b, z.2.2⟩) z' := by
    rw [← sum_virtualBondInsertion_mul w z fun p ↦ virtualBondInsertion w p z', Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.conjTranspose_apply]
    congr 1
    simp [virtualBondInsertion, apply_ite]
  rw [hsum]
  simp only [virtualBondInsertion_apply]
  by_cases h : z = z'
  · subst h
    simp only [pairSource, pairTarget, and_self, ite_true, Matrix.one_apply_eq]
    exact_mod_cast (Finset.sum_congr rfl fun b _ ↦ (pow_two _).symm).trans (hw z.1 z.2.1)
  · rw [Matrix.one_apply_ne h]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [ite_eq_right, mul_zero]
    rintro ⟨h₁, h₂, -⟩
    exact h (pair_ext h₁ h₂)

variable {B : (j : Fin r) → MPTensor α (Fin (dim j))}

/-- The physical matrix of a family of residual tensors, with one column for each virtual pair.

Source: arXiv:1606.00608, equation `eq:III_isometry`, lines 549--554. -/
noncomputable def residualFamilyPhysicalIsometryMatrix
    (U : (j : Fin r) → MPTensor α (Fin (dim j))) : Matrix α (BlockEntryIndex dim) ℂ :=
  fun i x ↦ U x.1 i x.2.1 x.2.2

/-- The physical matrix of a residual isometry family is an isometry.

Source: arXiv:1606.00608, equation `eq:III_isometry`, lines 549--554. -/
theorem IsResidualIsometryFamily.residualFamilyPhysicalIsometryMatrix_isometry {d : ℕ}
    {U : (j : Fin r) → MPSTensor d (dim j)} (hU : IsResidualIsometryFamily U) :
    (residualFamilyPhysicalIsometryMatrix U)ᴴ * residualFamilyPhysicalIsometryMatrix U = 1 := by
  ext x y
  simpa [residualFamilyPhysicalIsometryMatrix, Matrix.mul_apply, Matrix.one_apply] using
    hU.sum_star_mul_eq x y

/-- The normalized bond weight `Λ j b / (∑ c, Λ j c ^ 2) ^ (1/2)`. -/
noncomputable def normalizedBondWeight [Fintype α] (h : (j : Fin r) → AppendixBStructuralData (B j))
    (g : Σ j, Fin (dim j)) : ℝ :=
  (h g.1).Λ g.2 / Real.sqrt (∑ c, (h g.1).Λ c ^ 2)

variable [Fintype α]

private lemma sum_sq_pos (h : (j : Fin r) → AppendixBStructuralData (B j)) (j : Fin r)
    (b : Fin (dim j)) : 0 < ∑ c, (h j).Λ c ^ 2 :=
  Finset.sum_pos (fun c _ ↦ pow_pos ((h j).hΛ_pos c) 2) ⟨b, Finset.mem_univ b⟩

private lemma sum_normalizedBondWeight_sq (h : (j : Fin r) → AppendixBStructuralData (B j))
    (j : Fin r) (b : Fin (dim j)) : ∑ b, normalizedBondWeight h ⟨j, b⟩ ^ 2 = 1 := by
  have hpos := sum_sq_pos h j b
  simp only [normalizedBondWeight, div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- The orthonormal two-site vectors `∑ b, w (j, b) • V (j, a, b) ⊗ V (j, b, c)`, as the columns
of a matrix. -/
private noncomputable def twoSiteBondColumns
    (h : (j : Fin r) → AppendixBStructuralData (B j)) :
    Matrix (Fin 2 → α) (BlockEntryIndex dim) ℂ :=
  ((residualFamilyPhysicalIsometryMatrix (fun j ↦ (h j).U) ⊗ₖ
    residualFamilyPhysicalIsometryMatrix (fun j ↦ (h j).U)) *
      virtualBondInsertion (normalizedBondWeight h)).submatrix (finTwoArrowEquiv α) id

private lemma twoSiteBondColumns_apply (h : (j : Fin r) → AppendixBStructuralData (B j))
    (σ : Fin 2 → α) (z : BlockEntryIndex dim) :
    twoSiteBondColumns h σ z = ((Real.sqrt (∑ c, (h z.1).Λ c ^ 2))⁻¹ : ℂ) *
      ((h z.1).U (σ 0) * Matrix.diagonal (fun k ↦ ((h z.1).Λ k : ℂ)) * (h z.1).U (σ 1))
        z.2.1 z.2.2 := by
  classical
  rw [twoSiteBondColumns, Matrix.submatrix_apply, Matrix.mul_apply,
    show finTwoArrowEquiv α σ = (σ 0, σ 1) from rfl]
  simp_rw [mul_comm _ (virtualBondInsertion _ _ _)]
  rw [id_eq, sum_virtualBondInsertion_mul, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Matrix.kroneckerMap_apply, residualFamilyPhysicalIsometryMatrix, normalizedBondWeight,
    Matrix.mul_diagonal, Complex.ofReal_div]
  ring

/-- A two-site ground space in the structural form: the boundary matrix is absorbed by the
invertible factors `X` and `Λ`. -/
private lemma mem_groundSpace_two_iff {D : ℕ} {A : MPTensor α (Fin D)}
    (h : AppendixBStructuralData A) (ψ : NSiteSpace α 2) :
    ψ ∈ groundSpace A 2 ↔ ∃ M : Matrix (Fin D) (Fin D) ℂ, ∀ σ,
      ψ σ = ((h.U (σ 0) * Matrix.diagonal (fun k ↦ (h.Λ k : ℂ)) * h.U (σ 1)) * M).trace := by
  set L : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal fun k ↦ (h.Λ k : ℂ) with hL
  have hX : IsUnit h.X.det := isUnit_iff_ne_zero.mpr h.hX_det
  have hLdet : IsUnit L.det := by
    rw [hL, Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun k _ ↦ Complex.ofReal_ne_zero.mpr (h.hΛ_pos k).ne'
  have key (Y : Matrix (Fin D) (Fin D) ℂ) (σ : Fin 2 → α) :
      groundSpaceMap A 2 Y σ = ((h.U (σ 0) * L * h.U (σ 1)) * (h.X⁻¹ * Y * h.X * L)).trace := by
    have : Kraus.evalWord A (List.ofFn σ) =
        h.X * L * (h.U (σ 0) * L * h.U (σ 1) * h.X⁻¹) := by
      simp only [List.ofFn_succ, List.ofFn_zero, Kraus.evalWord, h.hA_eq, ← hL, mul_one]
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hX]
      rfl
    rw [groundSpaceMap_apply, this, Matrix.mul_assoc (h.X * L), Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  constructor
  · rintro ⟨Y, rfl⟩
    exact ⟨_, key Y⟩
  · rintro ⟨M, hM⟩
    refine ⟨h.X * (M * L⁻¹) * h.X⁻¹, funext fun σ ↦ ?_⟩
    rw [key, hM]
    congr 2
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hX,
      Matrix.nonsing_inv_mul _ hX, Matrix.mul_one, Matrix.nonsing_inv_mul _ hLdet]

private lemma range_twoSiteBondColumns (h : (j : Fin r) → AppendixBStructuralData (B j)) :
    (twoSiteBondColumns h).mulVecLin.range = ⨆ j, groundSpace (B j) 2 := by
  classical
  rw [Matrix.range_mulVecLin]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨j, a, c⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem j ((mem_groundSpace_two_iff (h j) _).2
      ⟨((Real.sqrt (∑ c, (h j).Λ c ^ 2))⁻¹ : ℂ) • Matrix.single c a 1, fun σ ↦ ?_⟩)
    simp [twoSiteBondColumns_apply, Matrix.trace_mul_single, mul_comm]
  · refine iSup_le fun j ψ hψ ↦ ?_
    obtain ⟨M, hM⟩ := (mem_groundSpace_two_iff (h j) ψ).1 hψ
    have hψ' : ψ = ∑ a, ∑ c, ((Real.sqrt (∑ c, (h j).Λ c ^ 2) : ℂ) * M c a) •
        (twoSiteBondColumns h).col ⟨j, a, c⟩ := by
      funext σ
      rw [hM σ, Matrix.trace]
      simp only [Matrix.diag_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hn : (Real.sqrt (∑ c, (h j).Λ c ^ 2) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (sum_sq_pos h j a)).ne'
      rw [Matrix.col_apply, twoSiteBondColumns_apply]
      field_simp
    rw [hψ']
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun c _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The projector onto the sum of the two-site ground spaces is the image of the virtual
projector under two copies of the residual isometry.

Source: arXiv:1606.00608, equations (3.16)--(3.18), lines 549--578. -/
theorem coordinateRangeProjector_iSup_groundSpace_two
    (h : (j : Fin r) → AppendixBStructuralData (B j))
    (hV : (residualFamilyPhysicalIsometryMatrix fun j ↦ (h j).U)ᴴ *
      residualFamilyPhysicalIsometryMatrix (fun j ↦ (h j).U) = 1) :
    Matrix.reindex (finTwoArrowEquiv α) (finTwoArrowEquiv α)
        (Matrix.coordinateRangeProjector (⨆ j, groundSpace (B j) 2)) =
      (residualFamilyPhysicalIsometryMatrix (fun j ↦ (h j).U) ⊗ₖ
          residualFamilyPhysicalIsometryMatrix fun j ↦ (h j).U) *
        virtualBondProjector (normalizedBondWeight h) *
        ((residualFamilyPhysicalIsometryMatrix fun j ↦ (h j).U)ᴴ ⊗ₖ
          (residualFamilyPhysicalIsometryMatrix fun j ↦ (h j).U)ᴴ) := by
  classical
  set V := residualFamilyPhysicalIsometryMatrix fun j ↦ (h j).U
  set T := twoSiteBondColumns h with hT
  have hiso : Tᴴ * T = 1 := by
    have : Tᴴ * T = (virtualBondInsertion (normalizedBondWeight h))ᴴ *
        ((Vᴴ * V) ⊗ₖ (Vᴴ * V)) * virtualBondInsertion (normalizedBondWeight h) := by
      rw [hT, twoSiteBondColumns, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_id_id, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
        Matrix.mul_kronecker_mul]
      simp only [Matrix.mul_assoc, V]
    rw [this, hV, Matrix.one_kronecker_one, Matrix.mul_one,
      virtualBondInsertion_isometry (sum_normalizedBondWeight_sq h)]
  have hproj : IsStarProjection (T * Tᴴ) := by
    refine ⟨?_, by simp [IsSelfAdjoint, Matrix.star_eq_conjTranspose]⟩
    rw [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, hiso, Matrix.one_mul]
  have hrange : (T * Tᴴ).mulVecLin.range = ⨆ j, groundSpace (B j) 2 := by
    rw [← range_twoSiteBondColumns h, ← hT]
    apply le_antisymm
    · rw [Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · rintro _ ⟨v, rfl⟩
      refine ⟨T *ᵥ v, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      rw [Matrix.mul_assoc, hiso, Matrix.mul_one]
  have hreindex : Matrix.reindex (finTwoArrowEquiv α) (finTwoArrowEquiv α) (T * Tᴴ) =
      ((V ⊗ₖ V) * virtualBondInsertion (normalizedBondWeight h)) *
        ((V ⊗ₖ V) * virtualBondInsertion (normalizedBondWeight h))ᴴ := by
    ext p q
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [hT, twoSiteBondColumns, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Equiv.apply_symm_apply, id_eq, V]
  rw [← Matrix.eq_coordinateRangeProjector_of_range hproj _ hrange, hreindex,
    ← virtualBondInsertion_mul_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker]
  simp only [Matrix.mul_assoc]

/-- A tensor whose two-site ground space is the sum of the two-site ground spaces of a family with
a common residual isometry has commuting overlapping two-site parent interactions.

Source: arXiv:1606.00608, equations (3.16)--(3.18), lines 543--578, and Appendix B, lines
1305--1307. -/
theorem hasOverlappingTwoSiteCommutation_of_groundSpace_eq_iSup {D : ℕ}
    {A : MPTensor α (Fin D)} (h : (j : Fin r) → AppendixBStructuralData (B j))
    (hV : (residualFamilyPhysicalIsometryMatrix fun j ↦ (h j).U)ᴴ *
      residualFamilyPhysicalIsometryMatrix (fun j ↦ (h j).U) = 1)
    (hA : groundSpace A 2 = ⨆ j, groundSpace (B j) 2) :
    HasOverlappingTwoSiteCommutation (parentInteraction A 2) (parentInteraction A 2) := by
  classical
  set P := Matrix.coordinateRangeProjector (groundSpace A 2) with hP
  have hcomp : 1 - P.mulVecLin = parentInteraction A 2 := by
    rw [hP, Matrix.coordinateRangeProjector_mulVecLin_eq_one_sub_orthogonal, sub_sub_cancel]
    rfl
  have hidem : P.mulVecLin * P.mulVecLin = P.mulVecLin :=
    Matrix.coordinateRangeProjector_mulVecLin_mul_self _
  have hpair : Commute
      (appendixBLeftPairMatrix (Matrix.reindex (finTwoArrowEquiv α) (finTwoArrowEquiv α) P))
      (appendixBRightPairMatrix (Matrix.reindex (finTwoArrowEquiv α) (finTwoArrowEquiv α) P)) := by
    rw [hP, hA, coordinateRangeProjector_iSup_groundSpace_two h hV]
    exact appendixB_transportedPairMatrices_comm _ _ hV
      (commute_appendixBPairMatrices_virtualBondProjector _)
  have hlift : leftPairLift P.mulVecLin * rightPairLift P.mulVecLin =
      rightPairLift P.mulVecLin * leftPairLift P.mulVecLin :=
    commute_pairLifts_of_commute_pairMatrices _ (by simpa using hpair)
  have hsupport : HasOverlappingTwoSiteCommutation P.mulVecLin P.mulVecLin :=
    ⟨hidem, hidem, hlift⟩
  simpa only [hcomp] using hsupport.complement

/-- The parent interaction of one tensor in structural form has commuting overlapping placements.

Source: arXiv:1606.00608, equations (3.16)--(3.18), lines 543--578, and Appendix B, lines
1305--1307. -/
theorem AppendixBStructuralData.hasOverlappingTwoSiteCommutation {D : ℕ}
    {A : MPTensor α (Fin D)} (h : AppendixBStructuralData A) :
    HasOverlappingTwoSiteCommutation (parentInteraction A 2) (parentInteraction A 2) := by
  classical
  refine hasOverlappingTwoSiteCommutation_of_groundSpace_eq_iSup (r := 1) (dim := fun _ ↦ D)
    (B := fun _ ↦ A) (fun _ ↦ h) ?_ (by simp)
  ext ⟨j, p⟩ ⟨k, q⟩
  obtain rfl := Subsingleton.elim j k
  simpa [residualFamilyPhysicalIsometryMatrix, Matrix.mul_apply, Matrix.one_apply, Prod.ext_iff]
    using h.hU_pair p q

end MPSTensor
