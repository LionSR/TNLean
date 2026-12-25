/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Kronecker.MaximallyEntangled
public import TNLean.MPS.MPU.Symmetry.Phases.PointwiseStandardFormPath
import TNLean.MPS.MPU.StandardForm.SourceFactorChoiceGates
import TNLean.MPS.MPU.StandardForm.StandardFormCanonicalRepresentative
import TNLean.MPS.MPU.Symmetry.Phases.ConjugationCaseInvariance
import TNLean.MPS.MPU.Symmetry.Phases.ConjugationGatePathDeterminant
import TNLean.MPS.MPU.Symmetry.Phases.ConjugationStrictEquivalence
import TNLean.MPS.MPU.Symmetry.Phases.SymmetryPathCriterion
import TNLean.MPS.Operator.PhysicalSector.SitewisePhysicalMatrix

/-!
# Conjugation phases on the pointwise-standard-form locus

At even ranks the printed "only if" direction of Theorem `prop:conjsym-strict-equiv` of
arXiv:1703.09188 fails for unrestricted paths (`ConjugationEvenRankUnrestricted`). It holds for
paths of tensors that have a two-site standard form at every point. On this locus the module
proves:

* the classification by the normal-form case, `det u` and `det v`;
* the eight phases of `ex:all-phases-under-conjugation`;
* for `prop:eqiv-U1-U2-conjugate`: `(swapMatrix d, 1)` and `(1, swapMatrix d)` are equivalent if
  and only if `d % 4 ≠ 2`, and for `d = 4k + 2` every path between them leaves the locus.

**Scope restriction (pointwise-standard-form locus):** all statements concern
`StrictlyEquivalentUnderSymmetryPointwiseStandardForm`. See
`docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators
open Matrix

namespace MPOTensor

private theorem map_star_one_mat {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℂ).map (starRingEnd ℂ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)

private theorem twoSiteShiftedLayer_one {d N : ℕ} [NeZero N] :
    twoSiteShiftedLayer (N := N) (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = 1 := by
  ext x y; simp only [twoSiteShiftedLayer, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ,
    true_implies, Prod.mk.injEq]
  congr 1; exact propext ⟨fun h ↦ funext fun k ↦ Prod.ext (by simpa using (h (k - 1)).2) (h k).1,
    fun h ↦ h ▸ fun _ ↦ ⟨rfl, rfl⟩⟩

private theorem isInv_realStandardForm {d ℓ r : ℕ} [NeZero d] [NeZero ℓ] [NeZero r]
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ} {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween)
    (hur : u.map (starRingEnd ℂ) = u) (hvr : v.map (starRingEnd ℂ) = v) :
    IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d))
      (standardFormTensorOfGates u v) := by
  simpa only [reindexPhysical_refl] using
    isInvariantUnderSymmetry_conjugation_standardFormTensorOfGates (Equiv.refl _) hu hv 1 1
      (by simpa using hur) (by simpa using hvr)

/-! ### The classification -/

/-- **Complete even-rank conjugation classification for
`StrictlyEquivalentUnderSymmetryPointwiseStandardForm`.**
Pointwise-standard-form companion to Theorem `prop:conjsym-strict-equiv` (arXiv:1703.09188,
lines 1480--1546). See `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`. -/
theorem strictlyEquivalentUnderSymmetryPointwiseStandardForm_conjugation_iff_of_even
    {α : Type*} [Fintype α] [DecidableEq α] {D₁ D₂ ℓ r : ℕ}
    {W₁ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₁)}
    {W₂ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₂)}
    {u₁ u₂ : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v₁ v₂ : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (hℓ : Even ℓ) (hr : Even r)
    (hcf₁ : MPTensor.IsMPUCanonicalForm W₁) (hcf₂ : MPTensor.IsMPUCanonicalForm W₂)
    (S₁ : TwoSiteStandardFormData W₁ u₁ v₁) (S₂ : TwoSiteStandardFormData W₂ u₂ v₂)
    (hnf₁ : IsOrthogonalNormalForm u₁ v₁ ∨ IsSymplecticNormalForm hℓ hr u₁ v₁)
    (hnf₂ : IsOrthogonalNormalForm u₂ v₂ ∨ IsSymplecticNormalForm hℓ hr u₂ v₂)
    (e : Fin ℓ × Fin r ≃ α × α) :
    StrictlyEquivalentUnderSymmetryPointwiseStandardForm
        (conjugationSymmetry (Fin 2 → α)) W₁ W₂ ↔
      (((IsOrthogonalNormalForm u₁ v₁ ∧ IsOrthogonalNormalForm u₂ v₂) ∨
        (IsSymplecticNormalForm hℓ hr u₁ v₁ ∧ IsSymplecticNormalForm hℓ hr u₂ v₂)) ∧
        (u₁.submatrix id e).det = (u₂.submatrix id e).det ∧
        (v₁.submatrix id (e.symm.trans (Equiv.prodComm (Fin ℓ) (Fin r)))).det =
          (v₂.submatrix id (e.symm.trans (Equiv.prodComm (Fin ℓ) (Fin r)))).det) := by
  rw [strictlyEquivalentUnderSymmetry_pointwiseStandardForm_iff_exists_gate_path
    (fun _ hN ↦ hN) hcf₁ hcf₂ S₁ S₂]
  refine (exists_unblocked_conjugation_gate_path_iff_same_case_and_det_eq_of_even
    hℓ hr S₁ S₂ hnf₁ hnf₂ e).trans ?_
  exact ⟨fun ⟨hc, h1, h2⟩ ↦ ⟨hc.imp (fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
      (fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩), h1, h2⟩,
    fun ⟨hc, h1, h2⟩ ↦ ⟨hc.imp (fun h ↦ ⟨h.1.1, h.1.2, h.2⟩) (fun h ↦ ⟨h.1.1, h.1.2, h.2⟩),
      h1, h2⟩⟩

/-! ### The eight phases of `ex:all-phases-under-conjugation` -/

private def diagSignMat {d : ℕ} [NeZero d] (s : Bool) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  if s then 1 else Matrix.diagonal fun b ↦ if b = 0 then -1 else 1
private theorem diagSignMat_props {d : ℕ} [NeZero d] (s : Bool) :
    diagSignMat (d := d) s ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ ∧
    (diagSignMat (d := d) s).map (starRingEnd ℂ) = diagSignMat s ∧
    (diagSignMat (d := d) s).det = if s then 1 else -1 := by
  cases s
  · refine ⟨by rw [diagSignMat, ite_eq_right (by decide), Matrix.mem_unitaryGroup_iff,
        Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        ← Matrix.diagonal_one]; congr; funext b; by_cases h : b = 0 <;> simp [h],
      by ext i j; simp only [diagSignMat, Bool.false_eq_true, ↓reduceIte, Matrix.map_apply,
        Matrix.diagonal_apply]; split_ifs <;> simp,
      by simp only [diagSignMat, Bool.false_eq_true, ↓reduceIte, Matrix.det_diagonal]
         rw [Finset.prod_ite_eq' Finset.univ (0 : Fin d × Fin d)]; simp⟩
  · exact ⟨by simp [diagSignMat], by simp [diagSignMat], by simp [diagSignMat]⟩
private noncomputable def sympRegroupR {ℓ r : ℕ} (hℓ : Even ℓ) (hr : Even r) :
    Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ :=
  Matrix.reindex (Matrix.evenPairRegroupEquiv hℓ hr).symm (Matrix.evenPairRegroupEquiv hℓ hr).symm
    ((1 : Matrix (Fin (ℓ / 2) × Fin (r / 2)) _ ℂ) ⊗ₖ Matrix.symplecticOrthogonalR)
private theorem sympRegroupR_props {ℓ r : ℕ} (hℓ : Even ℓ) (hr : Even r) :
    (sympRegroupR hℓ hr).IsUnitaryBetween ∧
    (sympRegroupR hℓ hr).map (starRingEnd ℂ) =
      (Matrix.sourceSkewForm hℓ ⊗ₖ Matrix.sourceSkewForm hr) * sympRegroupR hℓ hr ∧
    (sympRegroupR hℓ hr).map (starRingEnd ℂ) =
      sympRegroupR hℓ hr * (Matrix.sourceSkewForm hℓ ⊗ₖ Matrix.sourceSkewForm hr) ∧
    ((sympRegroupR hℓ hr).det = 1 ∨ (sympRegroupR hℓ hr).det = -1) := by
  let e := (Matrix.evenPairRegroupEquiv hℓ hr).symm
  have hYYT : (Matrix.symplecticY ⊗ₖ Matrix.symplecticY)ᵀ =
      Matrix.symplecticY ⊗ₖ Matrix.symplecticY := by
    rw [← Matrix.kroneckerMap_transpose, show Matrix.symplecticYᵀ = -Matrix.symplecticY by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.symplecticY]]
    ext ⟨_, _⟩ ⟨_, _⟩; simp
  obtain ⟨-, hR1, hR2⟩ := Matrix.symplecticOrthogonalR_aux
  have hconjT : Matrix.symplecticOrthogonalRᴴᵀ =
      Matrix.symplecticOrthogonalR.map (starRingEnd ℂ) := rfl
  have hside (M₁ M₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (hM : Matrix.symplecticOrthogonalR.map (starRingEnd ℂ) = M₁ * M₂) :
      (sympRegroupR hℓ hr).map (starRingEnd ℂ) =
        Matrix.reindex e e ((1 : Matrix (Fin (ℓ / 2) × Fin (r / 2)) _ ℂ) ⊗ₖ M₁) *
        Matrix.reindex e e ((1 : Matrix (Fin (ℓ / 2) × Fin (r / 2)) _ ℂ) ⊗ₖ M₂) := by
    rw [sympRegroupR]; change Matrix.reindex e e
      (((1 : Matrix _ _ ℂ) ⊗ₖ Matrix.symplecticOrthogonalR).map (starRingEnd ℂ)) = _
    rw [Matrix.map_star_kronecker, map_star_one_mat, hM, ← Matrix.reindex_mul,
      ← Matrix.mul_kronecker_mul, one_mul]
  have hYY : Matrix.reindex e e ((1 : Matrix (Fin (ℓ / 2) × Fin (r / 2)) _ ℂ) ⊗ₖ
        (Matrix.symplecticY ⊗ₖ Matrix.symplecticY)) =
      Matrix.sourceSkewForm hℓ ⊗ₖ Matrix.sourceSkewForm hr := by
    rw [← Matrix.reindex_sourceSkewForm_kronecker hℓ hr]; simp [e]
  have hu : (sympRegroupR hℓ hr).IsUnitaryBetween :=
    (Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr <| Matrix.reindex_mem_unitaryGroup _ _
      (Matrix.kronecker_mem_unitary (one_mem _) <| Matrix.mem_unitaryGroup_iff'.mpr <| by
        rw [Matrix.star_eq_conjTranspose]; exact Matrix.symplecticOrthogonalR_identities.1)
  have hL : (sympRegroupR hℓ hr).map (starRingEnd ℂ) =
      (Matrix.sourceSkewForm hℓ ⊗ₖ Matrix.sourceSkewForm hr) * sympRegroupR hℓ hr := by
    rw [hside _ _ (by simpa [Matrix.transpose_mul, hYYT, hconjT] using
      (congrArg Matrix.transpose hR1).symm), hYY]; rfl
  refine ⟨hu, hL, by rw [hside _ _ (by simpa [Matrix.transpose_mul, hYYT, hconjT] using
      (congrArg Matrix.transpose hR2).symm), hYY]; rfl, sq_eq_one_iff.mp ?_⟩
  have hdet_real : star (sympRegroupR hℓ hr).det = (sympRegroupR hℓ hr).det := by
    have hd := congrArg Matrix.det hL
    rw [show ((sympRegroupR hℓ hr).map (starRingEnd ℂ)).det = star (sympRegroupR hℓ hr).det from
      (RingHom.map_det (starRingEnd ℂ) _).symm, Matrix.det_mul, Matrix.det_kronecker,
      det_sourceSkewForm, det_sourceSkewForm] at hd; simpa using hd
  have h1 := congrArg Matrix.det (show (sympRegroupR hℓ hr)ᴴ * sympRegroupR hℓ hr = 1 from hu.1)
  rw [Matrix.det_mul, Matrix.det_conjTranspose, hdet_real, Matrix.det_one, ← sq] at h1; exact h1

/-- **Eight-phase classification for even ranks on the pointwise-standard-form locus.**
Pointwise-standard-form companion to Example `ex:all-phases-under-conjugation`
(arXiv:1703.09188, lines 1845--1876): for even positive ranks `ℓ, r`, 4 Case I and 4 Case II
representatives yield eight canonical-form conjugation-invariant tensors pairwise inequivalent
under `StrictlyEquivalentUnderSymmetryPointwiseStandardForm`, and every canonical-form
conjugation-invariant tensor admitting a standard form of ranks `(ℓ, r)` lies in a unique
class. -/
theorem conjugation_evenRank_eight_phases_pointwiseStandardForm
    {d ℓ r : ℕ} [NeZero d] [NeZero ℓ] [NeZero r]
    (hℓ : Even ℓ) (hr : Even r) (e : Fin ℓ × Fin r ≃ Fin d × Fin d) :
    ∃ (K : Bool → Bool → Bool → ℕ)
      (W : ∀ c s₁ s₂ : Bool,
        MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin (K c s₁ s₂))),
      (∀ c s₁ s₂, MPTensor.IsMPUCanonicalForm (W c s₁ s₂)) ∧
      (∀ c s₁ s₂,
        IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d)) (W c s₁ s₂)) ∧
      (∀ c₁ s₁ t₁ c₂ s₂ t₂,
        StrictlyEquivalentUnderSymmetryPointwiseStandardForm
            (conjugationSymmetry (Fin 2 → Fin d)) (W c₁ s₁ t₁) (W c₂ s₂ t₂) ↔
          c₁ = c₂ ∧ s₁ = s₂ ∧ t₁ = t₂) ∧
      (∀ {D : ℕ} (X : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D))
        {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
        {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ},
        TwoSiteStandardFormData X u v → MPTensor.IsMPUCanonicalForm X →
        IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d)) X →
        ∃! p : Bool × Bool × Bool, StrictlyEquivalentUnderSymmetryPointwiseStandardForm
          (conjugationSymmetry (Fin 2 → Fin d)) (W p.1 p.2.1 p.2.2) X) := by
  let f : Fin d × Fin d ≃ Fin r × Fin ℓ := e.symm.trans (Equiv.prodComm (Fin ℓ) (Fin r))
  let gU (c s : Bool) : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ :=
    if c then sympRegroupR hℓ hr * (diagSignMat (d := d) s).submatrix e id
    else (diagSignMat (d := d) s).submatrix e id
  let gV (c s : Bool) : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ :=
    if c then (diagSignMat (d := d) s).submatrix id f.symm * sympRegroupR hr hℓ
    else (diagSignMat (d := d) s).submatrix id f.symm
  obtain ⟨hR1u, hR1L, -, hR1d⟩ := sympRegroupR_props hℓ hr
  obtain ⟨hR2u, -, hR2R, hR2d⟩ := sympRegroupR_props hr hℓ
  have hgUu c s : (gU c s).IsUnitaryBetween := by
    have h0 := ((isUnitaryBetween_iff_mem_unitaryGroup _).mpr
      (diagSignMat_props (d := d) s).1).reindex _ e.symm (Equiv.refl _)
    cases c <;> [simpa [gU] using h0; simpa [gU] using hR1u.mul _ _ h0]
  have hgVu c s : (gV c s).IsUnitaryBetween := by
    have h0 := ((isUnitaryBetween_iff_mem_unitaryGroup _).mpr
      (diagSignMat_props (d := d) s).1).reindex _ (Equiv.refl _) f
    cases c <;> [simpa [gV] using h0; simpa [gV] using h0.mul _ _ hR2u]
  have hnf c s₁ s₂ : (c = false → IsOrthogonalNormalForm (gU c s₁) (gV c s₂)) ∧
      (c = true → IsSymplecticNormalForm hℓ hr (gU c s₁) (gV c s₂)) := by
    have hu0 : ((diagSignMat (d := d) s₁).submatrix e id).map (starRingEnd ℂ) = _ :=
      congrArg (fun M ↦ M.submatrix e id) (diagSignMat_props s₁).2.1
    have hv0 : ((diagSignMat (d := d) s₂).submatrix id f.symm).map (starRingEnd ℂ) = _ :=
      congrArg (fun M ↦ M.submatrix id f.symm) (diagSignMat_props s₂).2.1
    cases c
    · exact ⟨fun _ ↦ ⟨hu0, hv0⟩, Bool.noConfusion⟩
    · exact ⟨Bool.noConfusion, fun _ ↦
        ⟨by simp only [gU, ↓reduceIte, Matrix.map_mul, hR1L, hu0, Matrix.mul_assoc],
         by simp only [gV, ↓reduceIte, Matrix.map_mul, hR2R, hv0, Matrix.mul_assoc]⟩⟩
  have hdetU c s : ((gU c s).submatrix id e).det =
      (if c then (sympRegroupR hℓ hr).det else 1) * (if s then 1 else -1) := by
    cases c
    · simp [gU, Matrix.det_submatrix_equiv_self, (diagSignMat_props s).2.2]
    · change (sympRegroupR hℓ hr * (diagSignMat (d := d) s).submatrix e e).det = _
      simp [Matrix.det_mul, Matrix.det_submatrix_equiv_self, (diagSignMat_props s).2.2]
  have hdetV c s : ((gV c s).submatrix id f).det =
      (if c then (sympRegroupR hr hℓ).det else 1) * (if s then 1 else -1) := by
    cases c
    · simp [gV, Matrix.submatrix_submatrix, (diagSignMat_props s).2.2]
    · simp [gV, show ((diagSignMat (d := d) s).submatrix id f.symm * sympRegroupR hr hℓ).submatrix
        id f = diagSignMat (d := d) s * (sympRegroupR hr hℓ).submatrix f f by
          ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
          rw [← Equiv.sum_comp f]; simp,
        Matrix.det_mul, Matrix.det_submatrix_equiv_self, (diagSignMat_props s).2.2, mul_comm]
  have hskH : (Matrix.sourceSkewForm hr)ᴴ ⊗ₖ (Matrix.sourceSkewForm hℓ)ᴴ =
      Matrix.sourceSkewForm hr ⊗ₖ Matrix.sourceSkewForm hℓ := by
    have hst {n : ℕ} (hn : Even n) : (Matrix.sourceSkewForm hn)ᴴ = -Matrix.sourceSkewForm hn := by
      rw [Matrix.conjTranspose, Matrix.transpose_sourceSkewForm]
      ext i j; simpa using congrFun (congrFun (Matrix.map_star_sourceSkewForm hn) i) j
    rw [hst hr, hst hℓ]; ext i j; simp
  have hex c s₁ s₂ : ∃ (K : ℕ) (W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin K)),
      MPTensor.IsMPUCanonicalForm W ∧ Nonempty (TwoSiteStandardFormData W (gU c s₁) (gV c s₂)) ∧
      IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d)) W := by
    obtain ⟨K, W, hcf, ⟨S⟩, hmpo⟩ := exists_isMPUCanonicalForm_twoSiteStandardFormData
      (gU c s₁) (gV c s₂) (hgUu c s₁) (hgVu c s₂)
    refine ⟨K, W, hcf, ⟨S⟩, (isMPU_and_isInvariant_of_mpo_eq (fun _ h ↦ h) hmpo
      (isMPU_standardFormTensorOfGates _ _ (hgUu c s₁) (hgVu c s₂)) ?_).2⟩
    cases c
    · exact isInv_realStandardForm (hgUu false s₁) (hgVu false s₂)
        ((hnf false s₁ s₂).1 rfl).1 ((hnf false s₁ s₂).1 rfl).2
    · obtain ⟨hu, hv⟩ := (hnf true s₁ s₂).2 rfl
      simpa only [reindexPhysical_refl] using
        isInvariantUnderSymmetry_conjugation_standardFormTensorOfGates (Equiv.refl _)
          (hgUu true s₁) (hgVu true s₂) ⟨_, Matrix.sourceSkewForm_mem_unitaryGroup hℓ⟩
          ⟨_, Matrix.sourceSkewForm_mem_unitaryGroup hr⟩ hu
          (by simpa only [Matrix.star_eq_conjTranspose, hskH] using hv)
  choose K W hcf hS hinv using hex
  have hnotBoth {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ} {v} (hu : u.IsUnitaryBetween) :
      ¬ (IsOrthogonalNormalForm u v ∧ IsSymplecticNormalForm hℓ hr u v) := by
    rintro ⟨⟨ho, -⟩, ⟨hs, -⟩⟩
    have hK := (gateConjugationMatrix_eq hu.2 (x := 1) (y := 1)
      (by simpa [Matrix.one_kronecker_one] using ho)).symm.trans (gateConjugationMatrix_eq hu.2 hs)
    have h0 : Matrix.sourceSkewForm hℓ 0 0 = 0 := by
      have hT : Matrix.sourceSkewForm hℓ 0 0 = -Matrix.sourceSkewForm hℓ 0 0 :=
        congrFun (congrFun (Matrix.transpose_sourceSkewForm hℓ) 0) 0
      linear_combination hT / 2
    simpa [Matrix.kroneckerMap_apply, h0] using congrFun (congrFun hK (0, 0)) (0, 0)
  have hnfOr c s₁ s₂ := show IsOrthogonalNormalForm (gU c s₁) (gV c s₂) ∨
      IsSymplecticNormalForm hℓ hr (gU c s₁) (gV c s₂) by
    cases c <;> [exact Or.inl ((hnf false s₁ s₂).1 rfl); exact Or.inr ((hnf true s₁ s₂).2 rfl)]
  have huniq {c₁ s₁ t₁ c₂ s₂ t₂ : Bool}
      (hc : (IsOrthogonalNormalForm (gU c₁ s₁) (gV c₁ t₁) ∧
            IsOrthogonalNormalForm (gU c₂ s₂) (gV c₂ t₂)) ∨
          (IsSymplecticNormalForm hℓ hr (gU c₁ s₁) (gV c₁ t₁) ∧
            IsSymplecticNormalForm hℓ hr (gU c₂ s₂) (gV c₂ t₂)))
      (hdu : ((gU c₁ s₁).submatrix id e).det = ((gU c₂ s₂).submatrix id e).det)
      (hdv : ((gV c₁ t₁).submatrix id f).det = ((gV c₂ t₂).submatrix id f).det) :
      c₁ = c₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
    have hcc : c₁ = c₂ := by
      cases c₁ <;> cases c₂
      · rfl
      · rcases hc with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact absurd ⟨h2, (hnf true _ _).2 rfl⟩ (hnotBoth (hgUu true _))
        · exact absurd ⟨(hnf false _ _).1 rfl, h1⟩ (hnotBoth (hgUu false _))
      · rcases hc with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact absurd ⟨h1, (hnf true _ _).2 rfl⟩ (hnotBoth (hgUu true _))
        · exact absurd ⟨(hnf false _ _).1 rfl, h2⟩ (hnotBoth (hgUu false _))
      · rfl
    subst hcc; rw [hdetU, hdetU] at hdu; rw [hdetV, hdetV] at hdv
    have hne (z : ℂ) (hz : z = 1 ∨ z = -1) : (if c₁ then z else 1) ≠ 0 := by
      cases c₁ <;> rcases hz with rfl | rfl <;> norm_num
    have hs := mul_left_cancel₀ (hne _ hR1d) hdu; have ht := mul_left_cancel₀ (hne _ hR2d) hdv
    exact ⟨rfl, by cases s₁ <;> cases s₂ <;> first | rfl | norm_num at hs,
      by cases t₁ <;> cases t₂ <;> first | rfl | norm_num at ht⟩
  refine ⟨K, W, hcf, hinv, fun c₁ s₁ t₁ c₂ s₂ t₂ ↦ ?_, fun {_} X {_ _} SX hcfX hinvX ↦ ?_⟩
  · obtain ⟨S₁⟩ := hS c₁ s₁ t₁; obtain ⟨S₂⟩ := hS c₂ s₂ t₂
    rw [strictlyEquivalentUnderSymmetryPointwiseStandardForm_conjugation_iff_of_even hℓ hr
      (hcf c₁ s₁ t₁) (hcf c₂ s₂ t₂) S₁ S₂ (hnfOr c₁ s₁ t₁) (hnfOr c₂ s₂ t₂) e]
    exact ⟨fun ⟨hc, hdu, hdv⟩ ↦ huniq hc hdu hdv, fun ⟨h1, h2, h3⟩ ↦ by
      subst h1 h2 h3; refine ⟨?_, rfl, rfl⟩
      cases c₁ <;> [exact Or.inl ⟨(hnf false s₁ t₁).1 rfl, (hnf false s₁ t₁).1 rfl⟩;
        exact Or.inr ⟨(hnf true s₁ t₁).2 rfl, (hnf true s₁ t₁).2 rfl⟩]⟩
  · have hfin {u' v'} (SX' : TwoSiteStandardFormData X u' v') (c : Bool)
        (hnfX : (c = false → IsOrthogonalNormalForm u' v') ∧
          (c = true → IsSymplecticNormalForm hℓ hr u' v')) :
        ∃! p : Bool × Bool × Bool, StrictlyEquivalentUnderSymmetryPointwiseStandardForm
          (conjugationSymmetry (Fin 2 → Fin d)) (W p.1 p.2.1 p.2.2) X := by
      have hpm : ((u'.submatrix id e).det = 1 ∨ (u'.submatrix id e).det = -1) ∧
          ((v'.submatrix id f).det = 1 ∨ (v'.submatrix id f).det = -1) := by
        cases c
        · simpa [kronFactorDet] using kronFactorDet_mul_det_eq_one_or_neg_one hℓ hr
            SX'.u_unitary SX'.v_unitary (one_mem _) (one_mem _)
            (Or.inl ⟨Matrix.transpose_one, Matrix.transpose_one⟩)
            (by simpa [Matrix.one_kronecker_one] using (hnfX.1 rfl).1)
            (by simpa [Matrix.one_kronecker_one] using (hnfX.1 rfl).2) e f
        · simpa [kronFactorDet, det_sourceSkewForm] using kronFactorDet_mul_det_eq_one_or_neg_one
            hℓ hr SX'.u_unitary SX'.v_unitary (Matrix.sourceSkewForm_mem_unitaryGroup hℓ)
            (Matrix.sourceSkewForm_mem_unitaryGroup hr)
            (Or.inr ⟨Matrix.transpose_sourceSkewForm hℓ, Matrix.transpose_sourceSkewForm hr⟩)
            (hnfX.2 rfl).1 (by rw [hskH]; exact (hnfX.2 rfl).2) e f
      have hexSign (z w : ℂ) (hz : z = 1 ∨ z = -1) (hw : w = 1 ∨ w = -1) :
          ∃ s : Bool, (if c then w else 1) * (if s then 1 else -1) = z := by
        cases c <;> rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;>
          solve | (refine ⟨true, ?_⟩; norm_num) | (refine ⟨false, ?_⟩; norm_num)
      obtain ⟨s₁, hs₁⟩ := hexSign _ _ hpm.1 hR1d; obtain ⟨s₂, hs₂⟩ := hexSign _ _ hpm.2 hR2d
      obtain ⟨Sw⟩ := hS c s₁ s₂
      have hnfX' := show IsOrthogonalNormalForm u' v' ∨ IsSymplecticNormalForm hℓ hr u' v' by
        cases c <;> [exact Or.inl (hnfX.1 rfl); exact Or.inr (hnfX.2 rfl)]
      have hdu' : ((gU c s₁).submatrix id e).det = (u'.submatrix id e).det := by rw [hdetU, hs₁]
      have hdv' : ((gV c s₂).submatrix id f).det = (v'.submatrix id f).det := by rw [hdetV, hs₂]
      refine ⟨(c, s₁, s₂), ?_, fun ⟨c', s₁', s₂'⟩ hq ↦ ?_⟩
      · dsimp only
        rw [strictlyEquivalentUnderSymmetryPointwiseStandardForm_conjugation_iff_of_even hℓ hr
          (hcf c s₁ s₂) hcfX Sw SX' (hnfOr c s₁ s₂) hnfX' e]
        exact ⟨by cases c <;> [exact Or.inl ⟨(hnf false s₁ s₂).1 rfl, hnfX.1 rfl⟩;
          exact Or.inr ⟨(hnf true s₁ s₂).2 rfl, hnfX.2 rfl⟩], hdu', hdv'⟩
      · obtain ⟨Sq⟩ := hS c' s₁' s₂'; dsimp only at hq
        rw [strictlyEquivalentUnderSymmetryPointwiseStandardForm_conjugation_iff_of_even hℓ hr
          (hcf c' s₁' s₂') hcfX Sq SX' (hnfOr c' s₁' s₂') hnfX' e] at hq
        obtain ⟨rfl, rfl, rfl⟩ := huniq (by
          cases c <;> rcases hq.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            first | exact Or.inl ⟨h1, (hnf false s₁ s₂).1 rfl⟩
                  | exact Or.inr ⟨h1, (hnf true s₁ s₂).2 rfl⟩
                  | exact absurd ⟨h2, hnfX.2 rfl⟩ (hnotBoth SX'.u_unitary)
                  | exact absurd ⟨hnfX.1 rfl, h2⟩ (hnotBoth SX'.u_unitary))
          (hq.2.1.trans hdu'.symm) (hq.2.2.trans hdv'.symm); rfl
    rcases SX.isConjugationCase_of_conjugation fun N hN ↦ (hinvX hN).symm with
        ⟨x, y, hx, hy, hxT, hyT, hcu, hcv⟩ | ⟨x, y, hx, hy, hxT, hyT, hcu, hcv⟩
    · obtain ⟨A, B, hA, hB, hAu, hBv⟩ :=
        Matrix.exists_orthogonal_gauge_of_symmetric hx hy hxT hyT hcu hcv
      exact hfin (SX.ofGateGauges ⟨A, hA⟩ ⟨B, hB⟩) false
        ⟨fun _ ↦ ⟨hAu, by simpa [Matrix.star_eq_conjTranspose] using hBv⟩, Bool.noConfusion⟩
    · obtain ⟨_, _, A, B, hA, hB, hAu, hBv⟩ :=
        Matrix.exists_symplectic_gauge_of_skew hx hy hxT hyT hcu hcv
      exact hfin (SX.ofGateGauges ⟨A, hA⟩ ⟨B, hB⟩) true
        ⟨Bool.noConfusion, fun _ ↦ ⟨hAu, by simpa [Matrix.star_eq_conjTranspose] using hBv⟩⟩

/-! ### The two swap standard forms of `prop:eqiv-U1-U2-conjugate` -/

-- Local copy: `Matrix.det_swapMatrix` is in `MPS/Examples/Shift/` (not importable from `MPS/MPU`).
private theorem det_swapMatrix_of_mod_four {d : ℕ} :
    (d % 4 = 0 → (Matrix.swapMatrix d).det = 1) ∧ (d % 4 = 2 → (Matrix.swapMatrix d).det = -1) := by
  have hdet : (Matrix.swapMatrix d).det = (-1 : ℂ) ^ (d * (d - 1) / 2) := by
    rw [show Matrix.swapMatrix d = (1 : Matrix (Fin d × Fin d) _ ℂ).submatrix
        (Equiv.prodComm (Fin d) (Fin d)) id by
          ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.swapMatrix_apply, Matrix.one_apply, and_comm],
      Matrix.det_permute, Matrix.det_one, mul_one,
      Equiv.Perm.sign_of_pow_two_eq_one (by ext ⟨_, _⟩ <;> rfl),
      show Fintype.card (Function.fixedPoints (Equiv.prodComm (Fin d) (Fin d))) = d from
        (Fintype.card_congr ⟨fun p ↦ p.val.1, fun a ↦ ⟨(a, a), rfl⟩,
          fun ⟨⟨_, _⟩, hab⟩ ↦ Subtype.ext (Prod.ext rfl (congrArg Prod.fst hab).symm),
          fun _ ↦ rfl⟩).trans (Fintype.card_fin d), Fintype.card_prod, Fintype.card_fin,
      show d * d - d = d * (d - 1) by rw [Nat.mul_sub_left_distrib, mul_one]]; simp
  rw [hdet]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, d = 4 * k := ⟨d / 4, by omega⟩
    exact Even.neg_one_pow ⟨k * (4 * k - 1), by
      rw [show 4 * k * (4 * k - 1) = 2 * (k * (4 * k - 1) + k * (4 * k - 1)) by ring,
        Nat.mul_div_cancel_left _ two_pos]⟩
  · obtain ⟨k, rfl⟩ : ∃ k, d = 4 * k + 2 := ⟨d / 4, by omega⟩
    exact Odd.neg_one_pow ⟨4 * k * k + 3 * k, by
      rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega, show (4 * k + 2) * (4 * k + 1) =
        2 * (2 * (4 * k * k + 3 * k) + 1) by ring, Nat.mul_div_cancel_left _ two_pos]⟩

/-- **Exact pointwise-standard-form classification for `(S, 1)` vs. `(1, S)`.** Two canonical-form
tensors with real two-site forms `(swapMatrix d, 1)` and `(1, swapMatrix d)` are strictly
equivalent under conjugation on the pointwise-standard-form locus iff `d % 4 ≠ 2`.
Source context: arXiv:1703.09188, Proposition `prop:eqiv-U1-U2-conjugate` (lines 2158--2200) on
the pointwise-standard-form locus (`docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`). -/
theorem swapStandardForm_strictlyEquivalentUnderSymmetryPointwiseStandardForm_iff
    {d D₁ D₂ : ℕ} [NeZero d]
    {W₁ : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D₁)}
    {W₂ : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D₂)}
    (hcf₁ : MPTensor.IsMPUCanonicalForm W₁) (hcf₂ : MPTensor.IsMPUCanonicalForm W₂)
    (S₁ : TwoSiteStandardFormData W₁ (Matrix.swapMatrix d) 1)
    (S₂ : TwoSiteStandardFormData W₂ 1 (Matrix.swapMatrix d)) :
    StrictlyEquivalentUnderSymmetryPointwiseStandardForm
        (conjugationSymmetry (Fin 2 → Fin d)) W₁ W₂ ↔ d % 4 ≠ 2 := by
  rcases Nat.even_or_odd d with heven | hodd
  · rw [strictlyEquivalentUnderSymmetryPointwiseStandardForm_conjugation_iff_of_even heven heven
      hcf₁ hcf₂ S₁ S₂ (Or.inl ⟨(map_star_swapMatrix _), map_star_one_mat⟩)
      (Or.inl ⟨map_star_one_mat, (map_star_swapMatrix _)⟩) (Equiv.refl _)]
    have hcases : d % 4 = 0 ∨ d % 4 = 2 := by obtain ⟨k, rfl⟩ := heven; omega
    refine ⟨fun ⟨_, hdu, _⟩ h2 ↦ ?_, fun hne ↦ ?_⟩
    · change (Matrix.swapMatrix d).det = (1 : Matrix (Fin d × Fin d) _ ℂ).det at hdu
      rw [det_swapMatrix_of_mod_four.2 h2, Matrix.det_one] at hdu; norm_num at hdu
    · have hdet := det_swapMatrix_of_mod_four.1 (hcases.resolve_right hne)
      refine ⟨Or.inl ⟨⟨(map_star_swapMatrix _), map_star_one_mat⟩,
        ⟨map_star_one_mat, (map_star_swapMatrix _)⟩⟩, by
          change (Matrix.swapMatrix d).det = (1 : Matrix (Fin d × Fin d) _ ℂ).det
          rw [hdet, Matrix.det_one], ?_⟩
      rw [show ((1 : Matrix (Fin d × Fin d) _ ℂ).submatrix id ((Equiv.refl _).symm.trans
            (Equiv.prodComm (Fin d) (Fin d)))) = Matrix.swapMatrix d by
          ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.one_apply, Matrix.swapMatrix_apply],
        show ((Matrix.swapMatrix d).submatrix id ((Equiv.refl _).symm.trans
            (Equiv.prodComm (Fin d) (Fin d)))) = 1 by
          ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.one_apply, Matrix.swapMatrix_apply], hdet, Matrix.det_one]
  · refine ⟨fun _ ↦ by obtain ⟨k, rfl⟩ := hodd; omega, fun _ ↦ ?_⟩
    rw [strictlyEquivalentUnderSymmetry_pointwiseStandardForm_iff_exists_gate_path
      (fun _ hN ↦ hN) hcf₁ hcf₂ S₁ S₂]
    have hconj {D : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
        {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (S : TwoSiteStandardFormData W u v)
        (hur : u.map (starRingEnd ℂ) = u) (hvr : v.map (starRingEnd ℂ) = v) (N : ℕ) (hN : 0 < N) :
        mpo W N = (mpo W N).map (starRingEnd ℂ) := by
      rw [S.mpo_eq_of_same_gates (standardFormTensorOfGatesData u v S.u_unitary S.v_unitary) N hN]
      exact (isInv_realStandardForm S.u_unitary S.v_unitary hur hvr (N := N) hN).symm
    obtain ⟨u, v, hu, hv, hu', hv', hur, hvr, hT₁, hT₂⟩ :=
      exists_real_gate_path_of_det_mul_eq (hconj S₁ (map_star_swapMatrix _) map_star_one_mat)
        (hconj S₂ map_star_one_mat (map_star_swapMatrix _)) S₁ S₂ (Or.inl hodd) (by simp)
    exact ⟨u, v, hu, hv, hu', hv', hT₁, hT₂, fun p ↦
      isInv_realStandardForm (hu' p) (hv' p) (hur p) (hvr p)⟩

/-- **Swap-pulled-back pointwise-standard-form obstruction between `U₁` and `U₂` at `d = 4k + 2`.**
Every continuous conjugation-invariant path `γ` joining `U₁` and `U₂` satisfies
`¬ HasTwoSiteStandardForm (ketLeftMul (γ p) S)` at some strictly interior point `p ∈ (0, 1)`.
Source context: arXiv:1703.09188, Proposition `prop:eqiv-U1-U2-conjugate` (lines 2158--2200) and
Lemma `lemma:sym-trafo-swap` (`docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`). -/
theorem not_exists_conjugation_swapPointwiseStandardForm_path_u1_u2
    {d E : ℕ} [NeZero d] (hd : d % 4 = 2)
    {γ : unitInterval → MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin E)} (hγ : Continuous γ)
    (hinv : ∀ p, IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d)) (γ p))
    (hγ₀ : ∀ N, 0 < N → mpo (γ 0) N = 1)
    (hγ₁ : ∀ N, 0 < N → mpo (ketLeftMul (γ 1) (Matrix.reindex (finTwoArrowEquiv (Fin d)).symm
        (finTwoArrowEquiv (Fin d)).symm (Matrix.swapMatrix d))) N =
      mpo (standardFormTensorOfGates 1 (Matrix.swapMatrix d)) N) :
    ∃ p : unitInterval, (0 : ℝ) < p ∧ (p : ℝ) < 1 ∧
      ¬ HasTwoSiteStandardForm (ketLeftMul (γ p) (Matrix.reindex (finTwoArrowEquiv (Fin d)).symm
        (finTwoArrowEquiv (Fin d)).symm (Matrix.swapMatrix d))) := by
  let S : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ := Matrix.reindex
    (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm (Matrix.swapMatrix d)
  have hSr : S.map (starRingEnd ℂ) = S := by
    ext i j; exact congrFun (congrFun (map_star_swapMatrix _) (finTwoArrowEquiv (Fin d) i)) _
  exact not_exists_conjugation_pointwiseStandardForm_path_of_ne_det ⟨d / 2, by omega⟩
    ⟨d / 2, by omega⟩ (standardFormTensorOfGatesData (Matrix.swapMatrix d) 1
      (Matrix.swapMatrix_isUnitaryBetween d) Matrix.isUnitaryBetween_one)
    (standardFormTensorOfGatesData 1 (Matrix.swapMatrix d) Matrix.isUnitaryBetween_one
      (Matrix.swapMatrix_isUnitaryBetween d))
    (Or.inl ⟨(map_star_swapMatrix _), map_star_one_mat⟩)
    (Or.inl ⟨map_star_one_mat, (map_star_swapMatrix _)⟩) (Equiv.refl _) (Or.inl <| by
      change (Matrix.swapMatrix d).det ≠ (1 : Matrix (Fin d × Fin d) _ ℂ).det
      rw [det_swapMatrix_of_mod_four.2 hd, Matrix.det_one]; norm_num)
    (by unfold ketLeftMul; fun_prop)
    (fun p {N} hN ↦ by
      change (mpo (ketLeftMul (γ p) S) N).map (starRingEnd ℂ) = mpo (ketLeftMul (γ p) S) N
      rw [mpo_ketLeftMul, Matrix.map_mul,
        show (mpo (γ p) N).map (starRingEnd ℂ) = mpo (γ p) N from hinv p hN]
      congr 1; ext σ τ; simp only [Matrix.map_apply, Matrix.piKronecker_apply, map_prod]
      exact Finset.prod_congr rfl fun x _ ↦ congrFun (congrFun hSr (σ x)) (τ x))
    (fun N hN ↦ by
      have : NeZero N := ⟨hN.ne'⟩; rw [mpo_ketLeftMul, hγ₀ N hN, Matrix.mul_one]
      have hsf := mpo_standardFormTensorOfGates (Matrix.swapMatrix d) 1
        (Matrix.swapMatrix_isUnitaryBetween d) Matrix.isUnitaryBetween_one N
      rw [twoSiteShiftedLayer_one, Matrix.one_mul] at hsf
      apply (Matrix.reindex (twoSitePairConfigEquiv (Fin d) N).symm _).injective
      rw [hsf]; ext i j
      simp [Matrix.reindex_apply, Matrix.piKronecker_apply, twoSiteUnshiftedLayer,
        twoSitePairConfigEquiv]) hγ₁

end MPOTensor
