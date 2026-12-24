/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.ProjectorDefect.Residual.ResidualWindowRightGroundSpace
import TNLean.MPS.ParentHamiltonian.ProjectorDefect.Residual.ResidualWindowLeftSectorSum
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicBlockedGroundSpace

/-!
# Original ground-space identification for the aligned left residual window

Physical blocking and concatenation identify the left window of the blocked
original tensor with the original prefix boundary map. If the blocked ground
space is the joint span of sector ground spaces, applying this identity
independently at each tail configuration identifies the joint sector window
with the original left-window ground space.

An isometric resolution of the virtual identity and letterwise intertwining
derive the required sector presentation. No primitivity, normalization,
injectivity, or restriction on the lengths is imposed. The isometry condition
ensures that each sector's full square-boundary space is retained faithfully.
These are exact finite-dimensional identities, not projection-defect estimates.

Source: DCCSP17, arXiv:1708.00029, Lemma lem:blocking-arbitrary,
lines 434--451; Nachtergaele, arXiv:cond-mat/9410110, Section 3,
equations (3.10)--(3.15), and Lemma commutation (ii), lines 2458--2465.
-/

@[expose] public section

open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius ComplexOrder
namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] {D L : ℕ}
omit [DecidableEq α] in
/-- The blocked original left window equals the reindexed original prefix boundary map.
This includes zero blocking and zero interval lengths. Source: DCCSP17,
arXiv:1708.00029, Lemma lem:blocking-arbitrary, lines 434--451. -/
theorem residualWindowLeftMapES_blockTensor_eq_reindex_leftBoundaryMapES
    (A : MPTensor α (Fin D)) (K M r : ℕ) :
    residualWindowLeftMapES (Kraus.block A L) K M r =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (residualWindowConfigEquiv L K M r).symm).toContinuousLinearMap.comp
          (leftBoundaryMapES A ((K + M) * L) r) := by
  ext x ⟨u, v, τ⟩
  change Matrix.trace ((Kraus.evalWord (Kraus.block A L) (List.ofFn u) *
    Kraus.evalWord (Kraus.block A L) (List.ofFn v)) * boundaryFamilyEquiv (Fin r → α) x τ) =
      leftBoundaryMap A ((K + M) * L) r (boundaryFamilyEquiv (Fin r → α) x)
        (Fin.append (Kraus.blockConfigEquiv α (K + M) L (Fin.append u v)) τ)
  rw [leftBoundaryMap_append, groundSpaceMap_apply, ← Kraus.evalWord_append,
    ← List.ofFn_fin_append, Kraus.evalWord_block, ← Kraus.ofFn_blockConfigEquiv]

omit [DecidableEq α] in
/-- An exact blocked-sector ground-space presentation identifies the joint aligned left window
with the original prefix boundary range in the common physical coordinates.
No primitivity or normalization is required. Source context: Nachtergaele,
arXiv:cond-mat/9410110, equations (3.10)--(3.15) and Lemma commutation (ii). -/
theorem iSup_range_residualWindowLeftMapES_eq_of_map_groundSpace_eq_iSup
    {ι : Type*} {dim : ι → ℕ}
    (A : MPTensor α (Fin D)) (B : ∀ j, MPTensor (Fin L → α) (Fin (dim j)))
    (K M r : ℕ)
    (hGS : ((groundSpace (Kraus.block A L) (K + M)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)
        =
      ⨆ j, ((groundSpace (B j) (K + M)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) :
    (⨆ j, (residualWindowLeftMapES (B j) K M r).range) =
      ((leftBoundaryMapES A ((K + M) * L) r).range).map
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
          (residualWindowConfigEquiv L K M r).symm).toLinearEquiv.toLinearMap := by
  classical
  rw [← LinearMap.range_comp (leftBoundaryMapES A ((K + M) * L) r).toLinearMap
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (residualWindowConfigEquiv L K M r).symm).toLinearEquiv.toLinearMap]
  change (⨆ j, (residualWindowLeftMapES (B j) K M r).range) =
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (residualWindowConfigEquiv L K M r).symm).toContinuousLinearMap.comp
        (leftBoundaryMapES A ((K + M) * L) r)).range
  rw [← residualWindowLeftMapES_blockTensor_eq_reindex_leftBoundaryMapES A K M r]
  have hR {n : ℕ} (T : EuclideanSpace ℂ ((Fin n × Fin n) × (Fin r → α)) →L[ℂ]
      EuclideanSpace ℂ ((Fin K → Fin L → α) × ((Fin M → Fin L → α) × (Fin r → α)))) :
      (T.comp (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Equiv.prodComm (Fin r → α) (Fin n × Fin n))).toContinuousLinearMap).range = T.range :=
    LinearMap.range_comp_of_range_eq_top T.toLinearMap
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Equiv.prodComm (Fin r → α) (Fin n × Fin n))).toLinearEquiv.range
  simp_rw [residualWindowLeftMapES_eq_fiberwise, ← ContinuousLinearMap.comp_assoc, hR]
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, ← Submodule.map_iSup]
  congr 1
  rw [ContinuousLinearMap.iSup_range_rightFiberwiseMap_eq]
  ext x
  simp only [ContinuousLinearMap.mem_range_rightFiberwiseMap_iff, Submodule.range_starProjection,
    range_groundSpaceMapES, hGS]

omit [DecidableEq α] in
/-- An isometric virtual resolution and blocked letter intertwining derive the original
left-window range as the joint range of the aligned sector windows. All lengths may be zero.
Source: DCCSP17, arXiv:1708.00029, Lemma lem:blocking-arbitrary, lines 434--451;
Nachtergaele, arXiv:cond-mat/9410110, equations (3.10)--(3.15). -/
theorem iSup_range_residualWindowLeftMapES_eq_reindex_leftBoundaryMapES
    {ι : Type*} [Fintype ι] {dim : ι → ℕ}
    (A : MPTensor α (Fin D)) (B : ∀ j, MPTensor (Fin L → α) (Fin (dim j)))
    (V : ∀ j, Matrix (Fin D) (Fin (dim j)) ℂ)
    (hV : ∀ j, (V j)ᴴ * V j = 1) (hSum : ∑ j, V j * (V j)ᴴ = 1)
    (hInt : ∀ j i, Kraus.block A L i * V j = V j * B j i) (K M r : ℕ) :
    (⨆ j, (residualWindowLeftMapES (B j) K M r).range) =
      ((leftBoundaryMapES A ((K + M) * L) r).range).map
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
          (residualWindowConfigEquiv L K M r).symm).toLinearEquiv.toLinearMap := by
  classical
  exact iSup_range_residualWindowLeftMapES_eq_of_map_groundSpace_eq_iSup A B K M r
    (map_groundSpace_eq_iSup_of_isometric_sector_resolution
      (Kraus.block A L) B V hV hSum hInt (K + M))

omit [DecidableEq α] in
/-- The joint left-window range in the physical cover of length \(KL+ML+r\).
The configuration isometry agrees exactly with that used by the right and full windows.
All virtual hypotheses are the isometric sector resolution, and all lengths may be zero.
Source: Nachtergaele, arXiv:cond-mat/9410110, equation (3.15) and Lemma commutation (ii);
DCCSP17, arXiv:1708.00029, Lemma lem:blocking-arbitrary, lines 434--451. -/
theorem iSup_range_residualWindowLeftMapES_eq_reindex_cover_leftBoundaryMapES
    {ι : Type*} [Fintype ι] {dim : ι → ℕ}
    (A : MPTensor α (Fin D)) (B : ∀ j, MPTensor (Fin L → α) (Fin (dim j)))
    (V : ∀ j, Matrix (Fin D) (Fin (dim j)) ℂ)
    (hV : ∀ j, (V j)ᴴ * V j = 1) (hSum : ∑ j, V j * (V j)ᴴ = 1)
    (hInt : ∀ j i, Kraus.block A L i * V j = V j * B j i) (K M r : ℕ) :
    (⨆ j, (residualWindowLeftMapES (B j) K M r).range) =
      ((leftBoundaryMapES A (K * L + M * L) r).range).map
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
          (residualCoverConfigEquiv L K M r).symm).toLinearEquiv.toLinearMap := by
  classical
  have hCast {n n' : ℕ} (h : n = n')
      (e : (Fin K → Fin L → α) × ((Fin M → Fin L → α) × (Fin r → α)) ≃
        (Fin (n + r) → α)) :
      (leftBoundaryMapES A n r).range.map
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm).toLinearEquiv.toLinearMap =
      (leftBoundaryMapES A n' r).range.map
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
          (e.trans (Equiv.arrowCongr (finCongr (congrArg (fun n => n + r) h))
            (Equiv.refl α))).symm).toLinearEquiv.toLinearMap := by
    subst n'
    simp only [finCongr_refl, Equiv.arrowCongr_refl, Equiv.trans_refl]
  exact (iSup_range_residualWindowLeftMapES_eq_reindex_leftBoundaryMapES
    A B V hV hSum hInt K M r).trans
      (hCast (by rw [Nat.add_mul]) (residualWindowConfigEquiv L K M r))

end MPSTensor
