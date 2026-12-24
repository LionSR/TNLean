/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Symmetry.Phases.ConjugationEvenRankEquivalence
public import TNLean.MPS.MPU.StandardForm.StandardFormFromGates
import TNLean.MPS.MPU.Symmetry.Phases.ConjugationEvenRankUnrestricted
import TNLean.MPS.MPU.Symmetry.Phases.ConjugationStrictEquivalence
import TNLean.MPS.MPU.StandardForm.StandardFormCanonicalRepresentative
import TNLean.MPS.MPU.Symmetry.Phases.ConjugationDeterminantInvariant
import QICLean.Analysis.Isometry.ConjugationDeterminant
import TNLean.MPS.MPU.StandardForm.StandardFormInterpolation
import TNLean.MPS.MPU.Symmetry.Phases.ConjugationCaseInvariance

/-!
# Invariants of the example gates for the phases under conjugation

Example `ex:all-phases-under-conjugation` of arXiv:1703.09188 (lines 1847--1876) lists gates
realizing every phase under conjugation. With an identification
`e : ℂ^ℓ ⊗ ℂ^r ≅ ℂ^d ⊗ ℂ^d`, let `u_± = v_± ∈ {1, diag(-1, 1, …, 1)}`, and for even `ℓ, r` let
`u'_± = (1_{rℓ/4} ⊗ R) u_±`, `v'_± = v_± (1_{rℓ/4} ⊗ R)` with the matrix `R` of Corollary
`cor:sympl-to-orthogonal`. This file proves the source's verification (lines 1871--1876) for
the tensors in standard form built from these gates:

* each generates a matrix product unitary invariant under conjugation;
* `(u_±, v_±)` are in Case I and `(u'_±, v'_±)` in Case II of Proposition `corconj`;
* `det u_± = det v_± = ±1`, `det (u_+ v_±) = ±1`, and
  `det u'_± = det v'_± = ±(-1)^{rℓ/4}`, using `det R = -1`.

Theorem `conjphs` and the corrected Theorem `prop:conjsym-strict-equiv` then give the classes: two
when one rank is odd, four when both are even.

**Local fix (side of `R` on `v'`):** the source prints `v'_± = (1 ⊗ R) v_±`; here `R` acts on the
input of `v'`, as in Corollary `cor:sympl-to-orthogonal`. Documented in
`docs/paper-gaps/mpu_conjugation_example_r_side.tex`.

## Main results

* `MPOTensor.ConjugationExamples.conjugation_caseI_gates`: the Case I representatives.
* `MPOTensor.ConjugationExamples.conjugation_caseII_gates`: the Case II representatives.
* `MPOTensor.ConjugationExamples.exists_isMPUCanonicalForm_signGates`,
  `MPOTensor.ConjugationExamples.conjugation_oddRank_two_phases`: the two phases under conjugation
  when one rank is odd.
* `MPOTensor.ConjugationExamples.conjugation_evenRank_four_phases`: the four phases when both ranks
  are even.
-/

@[expose] public section

section ConjugationPhaseRepresentatives

open scoped Matrix Kronecker
open Matrix

namespace MPOTensor

namespace ConjugationExamples

variable {d ℓ r : ℕ}

/-- The diagonal sign flip `diag(-1, 1, …, 1)` of the first coordinate. -/
def signFlip [NeZero d] : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  diagonal fun b ↦ if b = 0 then -1 else 1

/-- The diagonal gate `1` or `diag(-1, 1, …, 1)`, chosen by a sign. -/
def signGate [NeZero d] (s : Bool) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  if s then 1 else signFlip

/-- The sign gates are unitary. -/
theorem signGate_mem_unitaryGroup [NeZero d] (s : Bool) :
    signGate (d := d) s ∈ unitaryGroup (Fin d × Fin d) ℂ := by
  cases s
  · rw [signGate, ite_eq_right (by decide), mem_unitaryGroup_iff, signFlip, star_eq_conjTranspose,
      diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext b
    by_cases h : b = 0 <;> simp [h]
  · simp [signGate]

/-- The sign gates are real. -/
theorem map_star_signGate [NeZero d] (s : Bool) :
    (signGate (d := d) s).map (starRingEnd ℂ) = signGate s := by
  ext i j
  cases s <;> simp only [signGate, signFlip, ite_true, Bool.false_eq_true, ite_false, map_apply,
    diagonal_apply, Matrix.one_apply] <;> split_ifs <;> simp

/-- The determinant of a sign gate is its sign. -/
theorem det_signGate [NeZero d] (s : Bool) :
    (signGate (d := d) s).det = if s then 1 else -1 := by
  cases s
  · simp only [signGate, signFlip, Bool.false_eq_true, ite_false, det_diagonal]
    rw [Finset.prod_ite_eq' Finset.univ (0 : Fin d × Fin d)]
    simp
  · simp [signGate]

/-- The identification `ℂ^d ⊗ ℂ^d ≅ ℂ^r ⊗ ℂ^ℓ` of the input of the shifted gate. -/
def inputEquiv (e : Fin ℓ × Fin r ≃ Fin d × Fin d) : Fin d × Fin d ≃ Fin r × Fin ℓ :=
  e.symm.trans (Equiv.prodComm (Fin ℓ) (Fin r))

/-- The unshifted gate `D : ℂ^d ⊗ ℂ^d → ℂ^ℓ ⊗ ℂ^r` read through `e`. -/
def gateU (e : Fin ℓ × Fin r ≃ Fin d × Fin d) (D : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ :=
  D.submatrix e id

/-- The shifted gate `D : ℂ^r ⊗ ℂ^ℓ → ℂ^d ⊗ ℂ^d` read through `e`. -/
def gateV (e : Fin ℓ × Fin r ≃ Fin d × Fin d) (D : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ :=
  D.submatrix id (inputEquiv e).symm

/-- A unitary matrix read through `e` is a unitary unshifted gate. -/
theorem gateU_isUnitaryBetween (e : Fin ℓ × Fin r ≃ Fin d × Fin d)
    {D : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hD : D ∈ unitaryGroup (Fin d × Fin d) ℂ) :
    (gateU e D).IsUnitaryBetween :=
  ((isUnitaryBetween_iff_mem_unitaryGroup D).mpr hD).reindex D e.symm (Equiv.refl _)

/-- A unitary matrix read through `e` is a unitary shifted gate. -/
theorem gateV_isUnitaryBetween (e : Fin ℓ × Fin r ≃ Fin d × Fin d)
    {D : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hD : D ∈ unitaryGroup (Fin d × Fin d) ℂ) :
    (gateV e D).IsUnitaryBetween :=
  ((isUnitaryBetween_iff_mem_unitaryGroup D).mpr hD).reindex D (Equiv.refl _) (inputEquiv e)

/-- A real matrix gives a real unshifted gate. -/
theorem map_star_gateU (e : Fin ℓ × Fin r ≃ Fin d × Fin d)
    {D : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hD : D.map (starRingEnd ℂ) = D) :
    (gateU e D).map (starRingEnd ℂ) = gateU e D := by
  change (D.map (starRingEnd ℂ)).submatrix e id = _
  rw [hD]
  rfl

/-- A real matrix gives a real shifted gate. -/
theorem map_star_gateV (e : Fin ℓ × Fin r ≃ Fin d × Fin d)
    {D : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hD : D.map (starRingEnd ℂ) = D) :
    (gateV e D).map (starRingEnd ℂ) = gateV e D := by
  change (D.map (starRingEnd ℂ)).submatrix id (inputEquiv e).symm = _
  rw [hD]
  rfl

/-- The determinant of the unshifted gate, read through `e`, is that of the matrix. -/
theorem det_gateU (e : Fin ℓ × Fin r ≃ Fin d × Fin d)
    (D : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ((gateU e D).submatrix id e).det = D.det :=
  det_submatrix_equiv_self e D

/-- The determinant of the shifted gate, read through `e`, is that of the matrix. -/
theorem det_gateV (e : Fin ℓ × Fin r ≃ Fin d × Fin d)
    (D : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ((gateV e D).submatrix id (inputEquiv e)).det = D.det := by
  rw [gateV, submatrix_submatrix, Function.id_comp, Equiv.symm_comp_self, submatrix_id_id]

/-- The determinant of `u v`, read through the exchange of the two factors as in Theorem
`conjphs` (arXiv:1703.09188, lines 1406--1416), is the product of the two determinants. -/
theorem det_gateU_mul_gateV (e : Fin ℓ × Fin r ≃ Fin d × Fin d)
    (D₁ D₂ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ((gateU e D₁ * gateV e D₂).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det =
      D₁.det * D₂.det := by
  have h : gateU e D₁ * gateV e D₂ = (D₁ * D₂).submatrix e (inputEquiv e).symm := by
    rw [gateU, gateV, ← submatrix_mul_equiv D₁ D₂ e (Equiv.refl _) (inputEquiv e).symm]
    rfl
  have hf : ((inputEquiv e).symm ∘ Equiv.prodComm (Fin ℓ) (Fin r) : Fin ℓ × Fin r → _) = e := by
    funext a
    simp [inputEquiv]
  rw [h, submatrix_submatrix, hf, Function.comp_id, det_submatrix_equiv_self, det_mul]

/-! ### The symplectic examples -/

private theorem det_symplecticOrthogonalR : symplecticOrthogonalR.det = -1 := by
  set c : ℂ := (1 - Complex.I) / 2
  have h : reindex finProdFinEquiv finProdFinEquiv symplecticOrthogonalR =
      !![c, 0, 0, c * Complex.I; 0, c, -(c * Complex.I), 0; 0, -(c * Complex.I), c, 0;
        c * Complex.I, 0, 0, c] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [symplecticOrthogonalR, symplecticY, c, reindex_apply, kroneckerMap_apply,
        finProdFinEquiv, Fin.divNat, Fin.modNat]
  rw [← det_reindex_self finProdFinEquiv, h, det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove]
  simp only [c]
  ring_nf
  norm_num [Complex.I_sq, show Complex.I ^ 4 = 1 by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; simp]
  ring

private theorem map_star_symplecticOrthogonalR :
    symplecticOrthogonalR.map (starRingEnd ℂ) =
        (symplecticY ⊗ₖ symplecticY) * symplecticOrthogonalR ∧
      symplecticOrthogonalR.map (starRingEnd ℂ) =
        symplecticOrthogonalR * (symplecticY ⊗ₖ symplecticY) := by
  have hsymm : symplecticOrthogonalRᵀ = symplecticOrthogonalR := by
    have hY : symplecticYᵀ = (-1 : ℂ) • symplecticY := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [symplecticY]
    simp only [symplecticOrthogonalR, transpose_smul, transpose_add, transpose_one,
      ← kroneckerMap_transpose, hY, smul_kronecker, kronecker_smul, smul_smul]
    norm_num
  have hstar : symplecticOrthogonalR.map (starRingEnd ℂ) = symplecticOrthogonalRᴴ := by
    conv_lhs => rw [← hsymm]
    rfl
  obtain ⟨-, h₁, h₂⟩ := symplecticOrthogonalR_aux
  rw [hsymm] at h₁ h₂
  exact ⟨hstar.trans h₂.symm, hstar.trans h₁.symm⟩

private theorem symplecticOrthogonalR_mem_unitaryGroup :
    symplecticOrthogonalR ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  exact symplecticOrthogonalR_aux.1

/-- The matrix `1_{ℓr/4} ⊗ R` on `ℂ^ℓ ⊗ ℂ^r`, with the two factors `Y` of
`Σ_ℓ ⊗ Σ_r` acting on the factor of `R`. Source: arXiv:1703.09188,
`cor:sympl-to-orthogonal`, lines 1168--1181. -/
noncomputable def regroupedR (hℓ : Even ℓ) (hr : Even r) :
    Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ :=
  reindex (evenPairRegroupEquiv hℓ hr).symm (evenPairRegroupEquiv hℓ hr).symm
    ((1 : Matrix (Fin (ℓ / 2) × Fin (r / 2)) (Fin (ℓ / 2) × Fin (r / 2)) ℂ) ⊗ₖ
      symplecticOrthogonalR)

/-- The matrix `1 ⊗ R` is unitary. -/
theorem regroupedR_mem_unitaryGroup (hℓ : Even ℓ) (hr : Even r) :
    regroupedR hℓ hr ∈ unitaryGroup (Fin ℓ × Fin r) ℂ :=
  reindex_mem_unitaryGroup _ _
    (kronecker_mem_unitary (one_mem _) symplecticOrthogonalR_mem_unitaryGroup)

private theorem reindex_symm_one_kronecker_YY (hℓ : Even ℓ) (hr : Even r) :
    reindex (evenPairRegroupEquiv hℓ hr).symm (evenPairRegroupEquiv hℓ hr).symm
        ((1 : Matrix (Fin (ℓ / 2) × Fin (r / 2)) (Fin (ℓ / 2) × Fin (r / 2)) ℂ) ⊗ₖ
          (symplecticY ⊗ₖ symplecticY)) =
      sourceSkewForm hℓ ⊗ₖ sourceSkewForm hr := by
  rw [← reindex_sourceSkewForm_kronecker hℓ hr]
  simp

/-- Complex conjugation of `1 ⊗ R` multiplies it by `Σ_ℓ ⊗ Σ_r` on either side. -/
theorem map_star_regroupedR (hℓ : Even ℓ) (hr : Even r) :
    (regroupedR hℓ hr).map (starRingEnd ℂ) =
        (sourceSkewForm hℓ ⊗ₖ sourceSkewForm hr) * regroupedR hℓ hr ∧
      (regroupedR hℓ hr).map (starRingEnd ℂ) =
        regroupedR hℓ hr * (sourceSkewForm hℓ ⊗ₖ sourceSkewForm hr) := by
  have hmap : (regroupedR hℓ hr).map (starRingEnd ℂ) =
      reindex (evenPairRegroupEquiv hℓ hr).symm (evenPairRegroupEquiv hℓ hr).symm
        ((1 : Matrix (Fin (ℓ / 2) × Fin (r / 2)) (Fin (ℓ / 2) × Fin (r / 2)) ℂ) ⊗ₖ
          symplecticOrthogonalR.map (starRingEnd ℂ)) := by
    rw [regroupedR]
    change reindex _ _ (((1 : Matrix (Fin (ℓ / 2) × Fin (r / 2)) _ ℂ) ⊗ₖ
      symplecticOrthogonalR).map (starRingEnd ℂ)) = _
    rw [Matrix.map_star_kronecker, Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)]
  obtain ⟨h₁, h₂⟩ := map_star_symplecticOrthogonalR
  refine ⟨?_, ?_⟩
  · rw [hmap, h₁, ← reindex_symm_one_kronecker_YY hℓ hr, regroupedR, ← one_mul (1 : Matrix _ _ ℂ),
      mul_kronecker_mul, one_mul]
    simp only [reindex_apply, submatrix_mul_equiv]
  · rw [hmap, h₂, ← reindex_symm_one_kronecker_YY hℓ hr, regroupedR, ← one_mul (1 : Matrix _ _ ℂ),
      mul_kronecker_mul, one_mul]
    simp only [reindex_apply, submatrix_mul_equiv]

/-- `det (1_{rℓ/4} ⊗ R) = (-1)^{rℓ/4}`, from `det R = -1`; arXiv:1703.09188, lines 1874--1876. -/
theorem det_regroupedR (hℓ : Even ℓ) (hr : Even r) :
    (regroupedR hℓ hr).det = (-1) ^ ((ℓ / 2) * (r / 2)) := by
  rw [regroupedR, det_reindex_self, det_kronecker, det_one, one_pow, one_mul,
    det_symplecticOrthogonalR, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-! ### The example gates -/

/-- The sign `1` or `-1` of a Boolean choice. -/
def boolSign (s : Bool) : ℂ := if s then 1 else -1

section Gates

variable [NeZero d] [NeZero ℓ] [NeZero r] (e : Fin ℓ × Fin r ≃ Fin d × Fin d)

/-- **Case I representatives.** For the gates `u = D₁`, `v = D₂` with
`D_i ∈ {1, diag(-1, 1, …, 1)}` read through `e`, the matrix product unitary of
the tensor in standard form is invariant under conjugation, the gates are in
Case I, and their determinants are the chosen signs.

Source: arXiv:1703.09188, Example `ex:all-phases-under-conjugation`, item 1,
lines 1851--1862, with the verification at lines 1871--1876. -/
theorem conjugation_caseI_gates (s₁ s₂ : Bool) :
    IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d))
        (reindexPhysical (Equiv.refl _)
          (standardFormTensorOfGates (gateU e (signGate s₁)) (gateV e (signGate s₂)))) ∧
      IsConjugationCaseI (gateU e (signGate s₁)) (gateV e (signGate s₂)) ∧
      ((gateU e (signGate s₁)).submatrix id e).det = boolSign s₁ ∧
      ((gateV e (signGate s₂)).submatrix id (inputEquiv e)).det = boolSign s₂ ∧
      ((gateU e (signGate s₁) * gateV e (signGate s₂)).submatrix id
        (Equiv.prodComm (Fin ℓ) (Fin r))).det = boolSign s₁ * boolSign s₂ := by
  have hu := map_star_gateU e (map_star_signGate (d := d) s₁)
  have hv := map_star_gateV e (map_star_signGate (d := d) s₂)
  refine ⟨?_, ⟨1, 1, one_mem _, one_mem _, transpose_one, transpose_one, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine isInvariantUnderSymmetry_conjugation_standardFormTensorOfGates (Equiv.refl _)
      (gateU_isUnitaryBetween e (signGate_mem_unitaryGroup s₁))
      (gateV_isUnitaryBetween e (signGate_mem_unitaryGroup s₂)) 1 1 ?_ ?_
    · simp [hu]
    · simp [hv]
  · simp [hu]
  · simp [hv]
  · rw [det_gateU, det_signGate, boolSign]
  · rw [det_gateV, det_signGate, boolSign]
  · rw [det_gateU_mul_gateV, det_signGate, det_signGate, boolSign, boolSign]

/-- **Case II representatives.** For even ranks and the gates
`u' = (1_{rℓ/4} ⊗ R) D₁`, `v' = D₂ (1_{rℓ/4} ⊗ R)` with
`D_i ∈ {1, diag(-1, 1, …, 1)}` read through `e`, the matrix product unitary of
the tensor in standard form is invariant under conjugation, the gates are in
Case II, and `det u' = (-1)^{rℓ/4} det D₁`, `det v' = (-1)^{rℓ/4} det D₂`.
The side of `R` on `v'` follows Corollary `cor:sympl-to-orthogonal` (module docstring).

Source: arXiv:1703.09188, Example `ex:all-phases-under-conjugation`, item 2,
lines 1863--1869, with the verification at lines 1871--1876. -/
theorem conjugation_caseII_gates (hℓ : Even ℓ) (hr : Even r) (s₁ s₂ : Bool) :
    IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d))
        (reindexPhysical (Equiv.refl _)
          (standardFormTensorOfGates (regroupedR hℓ hr * gateU e (signGate s₁))
            (gateV e (signGate s₂) * regroupedR hr hℓ))) ∧
      IsConjugationCaseII (regroupedR hℓ hr * gateU e (signGate s₁))
        (gateV e (signGate s₂) * regroupedR hr hℓ) ∧
      ((regroupedR hℓ hr * gateU e (signGate s₁)).submatrix id e).det =
        (-1) ^ ((ℓ / 2) * (r / 2)) * boolSign s₁ ∧
      ((gateV e (signGate s₂) * regroupedR hr hℓ).submatrix id (inputEquiv e)).det =
        (-1) ^ ((r / 2) * (ℓ / 2)) * boolSign s₂ := by
  have hu := map_star_gateU e (map_star_signGate (d := d) s₁)
  have hv := map_star_gateV e (map_star_signGate (d := d) s₂)
  have hcu : (regroupedR hℓ hr * gateU e (signGate s₁)).map (starRingEnd ℂ) =
      (sourceSkewForm hℓ ⊗ₖ sourceSkewForm hr) * (regroupedR hℓ hr * gateU e (signGate s₁)) := by
    rw [Matrix.map_mul, (map_star_regroupedR hℓ hr).1, hu, Matrix.mul_assoc]
  have hcv : (gateV e (signGate s₂) * regroupedR hr hℓ).map (starRingEnd ℂ) =
      (gateV e (signGate s₂) * regroupedR hr hℓ) *
        ((sourceSkewForm hr)ᴴ ⊗ₖ (sourceSkewForm hℓ)ᴴ) := by
    rw [Matrix.map_mul, (map_star_regroupedR hr hℓ).2, hv, Matrix.mul_assoc,
      conjTranspose_sourceSkewForm_kronecker hℓ hr]
  refine ⟨?_, ⟨sourceSkewForm hℓ, sourceSkewForm hr, sourceSkewForm_mem_unitaryGroup hℓ,
    sourceSkewForm_mem_unitaryGroup hr, transpose_sourceSkewForm hℓ, transpose_sourceSkewForm hr,
    hcu, hcv⟩, ?_, ?_⟩
  · exact isInvariantUnderSymmetry_conjugation_standardFormTensorOfGates (Equiv.refl _)
      (((isUnitaryBetween_iff_mem_unitaryGroup _).mpr (regroupedR_mem_unitaryGroup hℓ hr)).mul _ _
        (gateU_isUnitaryBetween e (signGate_mem_unitaryGroup s₁)))
      ((gateV_isUnitaryBetween e (signGate_mem_unitaryGroup s₂)).mul _ _
        ((isUnitaryBetween_iff_mem_unitaryGroup _).mpr (regroupedR_mem_unitaryGroup hr hℓ)))
      ⟨_, sourceSkewForm_mem_unitaryGroup hℓ⟩ ⟨_, sourceSkewForm_mem_unitaryGroup hr⟩ hcu hcv
  · have h : (regroupedR hℓ hr * gateU e (signGate s₁)).submatrix id e =
        regroupedR hℓ hr * (gateU e (signGate s₁)).submatrix id e := rfl
    rw [h, det_mul, det_gateU, det_signGate, det_regroupedR, boolSign]
  · have h : (gateV e (signGate s₂) * regroupedR hr hℓ).submatrix id (inputEquiv e) =
        (gateV e (signGate s₂)).submatrix id (inputEquiv e) *
          (regroupedR hr hℓ).submatrix (inputEquiv e) (inputEquiv e) :=
      (submatrix_mul_equiv _ _ _ _ _).symm
    rw [h, det_mul, det_gateV, det_submatrix_equiv_self, det_signGate, det_regroupedR, boolSign,
      mul_comm]

end Gates

end ConjugationExamples

end MPOTensor

end ConjugationPhaseRepresentatives

section ConjugationPhases

/-!
## The phases under conjugation

Example `ex:all-phases-under-conjugation` of arXiv:1703.09188 (lines 1845--1876) states that, when
one of the ranks `ℓ, r` is odd, the gates `(u₊, v₊)` and `(u₊, v₋)`, with `u₊ = v₊ = 1` and
`v₋ = diag(-1, 1, …, 1)` read through an identification `ℂ^ℓ ⊗ ℂ^r ≅ ℂ^d ⊗ ℂ^d`, realize the two
classes of Theorem `conjphs`.

Tensors in canonical form carrying these gates come from
`exists_isMPUCanonicalForm_twoSiteStandardFormData`. Their MPUs are invariant under conjugation
(`conjugation_caseI_gates`), and `det(u₊ v_±) = ±1`. By Theorem `conjphs`
(`strictlyEquivalentUnderSymmetry_conjugation_iff_det_mul_eq`) the two tensors are not strictly
equivalent under conjugation. Every other tensor on pairs in canonical form, with a standard form of
the same ranks and an MPU invariant under conjugation, has `det(u v) = ±1`, read off the MPU on one
standard-form site (`TwoSiteStandardFormData.det_mpo_one_eq`), so it is strictly equivalent to one
of the two.

### Main results

* `MPOTensor.ConjugationExamples.exists_isMPUCanonicalForm_signGates`: a tensor in canonical form
  with the example gates, invariant under conjugation.
* `MPOTensor.ConjugationExamples.conjugation_oddRank_two_phases`: the odd-rank half of the example.
-/

open scoped Matrix
open Matrix

namespace MPOTensor

namespace ConjugationExamples

variable {d ℓ r : ℕ}

/-- **A tensor in canonical form with the example gates.** For every pair of signs, there is a
tensor on pairs in canonical form with standard-form gates `u_{s₁}, v_{s₂}` read through `e`, whose
MPU is invariant under conjugation at every positive length.

Source: arXiv:1703.09188, Example `ex:all-phases-under-conjugation`, lines 1845--1876. -/
theorem exists_isMPUCanonicalForm_signGates [NeZero d] [NeZero ℓ] [NeZero r]
    (e : Fin ℓ × Fin r ≃ Fin d × Fin d) (s₁ s₂ : Bool) :
    ∃ (K : ℕ) (W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin K)),
      MPTensor.IsMPUCanonicalForm W ∧
        Nonempty (TwoSiteStandardFormData W (gateU e (signGate s₁)) (gateV e (signGate s₂))) ∧
          ∀ N : ℕ, 0 < N → mpo W N = (mpo W N).map (starRingEnd ℂ) := by
  obtain ⟨K, W, hcf, hS, hmpo⟩ := exists_isMPUCanonicalForm_twoSiteStandardFormData
    (gateU e (signGate s₁)) (gateV e (signGate s₂))
    (gateU_isUnitaryBetween e (signGate_mem_unitaryGroup s₁))
    (gateV_isUnitaryBetween e (signGate_mem_unitaryGroup s₂))
  have hinv := (conjugation_caseI_gates (e := e) s₁ s₂).1
  refine ⟨K, W, hcf, hS, fun N hN ↦ ?_⟩
  have h := hinv (N := N) hN
  change (mpo (reindexPhysical (Equiv.refl _) _) N).map (starRingEnd ℂ) =
    mpo (reindexPhysical (Equiv.refl _) _) N at h
  rw [mpo_reindexPhysical] at h
  simp only [Matrix.reindex_apply, Equiv.symm_symm] at h
  rw [hmpo N hN]
  convert h.symm using 2 <;> ext <;> rfl

/-- The determinant `det(u v)` of a standard form of a tensor whose MPU on one standard-form site
is fixed by complex conjugation is `1` or `-1`. -/
private theorem det_mul_eq_one_or_neg_one {D : ℕ}
    {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ} {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (hc : mpo W 1 = (mpo W 1).map (starRingEnd ℂ)) :
    ((u * v).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det = 1 ∨
      ((u * v).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det = -1 := by
  have hW : IsMPU W := TwoSiteStandardFormData.isMPU W u v S
  have hdet := S.det_mpo_one_eq
  set ε : ℂ := (Equiv.Perm.sign (Equiv.prodComm (Fin d) (Fin d)) : ℂ)
  have hε : ε = 1 ∨ ε = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.prodComm (Fin d) (Fin d))) with h | h <;>
      simp [ε, h]
  rcases hW.det_mpo_one_eq_one_or_neg_one_of_map_star_eq hc.symm with h | h <;>
    rcases hε with hε | hε <;> rw [hdet, hε] at h
  · left; simpa only [one_mul] using h
  · right; linear_combination -h
  · right; simpa only [one_mul] using h
  · left; linear_combination -h

/-- **Example `ex:all-phases-under-conjugation`, one rank odd.** Suppose one of `ℓ, r` is odd, and
fix an identification `e : ℂ^ℓ ⊗ ℂ^r ≅ ℂ^d ⊗ ℂ^d`. There are tensors `W₊, W₋` on pairs in canonical
form, invariant under conjugation, with standard-form gates `(u₊, v₊)` and `(u₊, v₋)`, which are
not strictly equivalent under conjugation. Every tensor on pairs in canonical form, invariant under
conjugation, with a standard form of the same ranks, is strictly equivalent under conjugation to
`Wp` or to `Wm`. So the two gate pairs realize the two classes of Theorem `conjphs`.

Source: arXiv:1703.09188, Example `ex:all-phases-under-conjugation`, lines 1845--1876, with
Theorem `conjphs`, lines 1406--1446. -/
theorem conjugation_oddRank_two_phases [NeZero d] [NeZero ℓ] [NeZero r]
    (e : Fin ℓ × Fin r ≃ Fin d × Fin d) (hodd : Odd ℓ ∨ Odd r) :
    ∃ (Kp Km : ℕ) (Wp : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin Kp))
      (Wm : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin Km)),
      MPTensor.IsMPUCanonicalForm Wp ∧ MPTensor.IsMPUCanonicalForm Wm ∧
      Nonempty (TwoSiteStandardFormData Wp (gateU e (signGate true))
        (gateV e (signGate true))) ∧
      Nonempty (TwoSiteStandardFormData Wm (gateU e (signGate true))
        (gateV e (signGate false))) ∧
      (∀ N : ℕ, 0 < N → mpo Wp N = (mpo Wp N).map (starRingEnd ℂ)) ∧
      (∀ N : ℕ, 0 < N → mpo Wm N = (mpo Wm N).map (starRingEnd ℂ)) ∧
      ¬ StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d)) Wp Wm
          (Equiv.refl _) ∧
      ∀ {D : ℕ} (W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D))
        {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
        {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}, TwoSiteStandardFormData W u v →
        MPTensor.IsMPUCanonicalForm W →
        (∀ N : ℕ, 0 < N → mpo W N = (mpo W N).map (starRingEnd ℂ)) →
        StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d)) Wp W (Equiv.refl _) ∨
          StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d)) Wm W
            (Equiv.refl _) := by
  obtain ⟨Kp, Wp, hcfp, ⟨Sp⟩, hcp⟩ := exists_isMPUCanonicalForm_signGates e true true
  obtain ⟨Km, Wm, hcfm, ⟨Sm⟩, hcm⟩ := exists_isMPUCanonicalForm_signGates e true false
  have hdetp := (conjugation_caseI_gates (e := e) true true).2.2.2.2
  have hdetm := (conjugation_caseI_gates (e := e) true false).2.2.2.2
  simp only [boolSign, ite_true, Bool.false_eq_true, ite_false, mul_one, one_mul] at hdetp hdetm
  refine ⟨Kp, Km, Wp, Wm, hcfp, hcfm, ⟨Sp⟩, ⟨Sm⟩, hcp, hcm, ?_, ?_⟩
  · rw [strictlyEquivalentUnderSymmetry_conjugation_iff_det_mul_eq hcfp hcfm hcp hcm Sp Sm hodd,
      hdetp, hdetm]
    norm_num
  · intro D W u v S hcf hc
    rw [strictlyEquivalentUnderSymmetry_conjugation_iff_det_mul_eq hcfp hcf hcp hc Sp S hodd,
      strictlyEquivalentUnderSymmetry_conjugation_iff_det_mul_eq hcfm hcf hcm hc Sm S hodd,
      hdetp, hdetm]
    rcases det_mul_eq_one_or_neg_one S (hc 1 Nat.one_pos) with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/-! ### The four phases when both ranks are even -/

section EvenRanks

variable [NeZero d] [NeZero ℓ] [NeZero r]
  (hℓ : Even ℓ) (hr : Even r) (e : Fin ℓ × Fin r ≃ Fin d × Fin d)

/-- The unshifted example gate at even ranks: `u_s` in Case I and `u'_s = (1 ⊗ R) u_s` in Case II,
the case being chosen by `c`. Source: arXiv:1703.09188, lines 1851--1865. -/
noncomputable def exampleU (c s : Bool) : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ :=
  if c then regroupedR hℓ hr * gateU e (signGate s) else gateU e (signGate s)

/-- The shifted example gate at even ranks: `v_s` in Case I and `v'_s = v_s (1 ⊗ R)` in Case II.
Source: arXiv:1703.09188, lines 1851--1865. -/
noncomputable def exampleV (c s : Bool) : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ :=
  if c then gateV e (signGate s) * regroupedR hr hℓ else gateV e (signGate s)

/-- The example gates are unitary, generate an MPU invariant under conjugation, lie in the chosen
case, and satisfy `det(u v) = s₁ s₂`: the two factors `det R = -1` cancel between `u'` and `v'`. -/
theorem exampleGates_props (c s₁ s₂ : Bool) :
    (exampleU hℓ hr e c s₁).IsUnitaryBetween ∧ (exampleV hℓ hr e c s₂).IsUnitaryBetween ∧
      IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d))
        (standardFormTensorOfGates (exampleU hℓ hr e c s₁) (exampleV hℓ hr e c s₂)) ∧
      (c = false → IsConjugationCaseI (exampleU hℓ hr e c s₁) (exampleV hℓ hr e c s₂)) ∧
      (c = true → IsConjugationCaseII (exampleU hℓ hr e c s₁) (exampleV hℓ hr e c s₂)) ∧
      ((exampleU hℓ hr e c s₁ * exampleV hℓ hr e c s₂).submatrix id
        (Equiv.prodComm (Fin ℓ) (Fin r))).det = boolSign s₁ * boolSign s₂ := by
  cases c
  · obtain ⟨hinv, hcase, -, -, hdet⟩ := conjugation_caseI_gates (e := e) s₁ s₂
    exact ⟨gateU_isUnitaryBetween e (signGate_mem_unitaryGroup s₁),
      gateV_isUnitaryBetween e (signGate_mem_unitaryGroup s₂),
      hinv, fun _ ↦ hcase, Bool.noConfusion, hdet⟩
  · obtain ⟨hinv, hcase, hdu, hdv⟩ := conjugation_caseII_gates (e := e) hℓ hr s₁ s₂
    refine ⟨((isUnitaryBetween_iff_mem_unitaryGroup _).mpr
        (regroupedR_mem_unitaryGroup hℓ hr)).mul _ _
          (gateU_isUnitaryBetween e (signGate_mem_unitaryGroup s₁)),
      (gateV_isUnitaryBetween e (signGate_mem_unitaryGroup s₂)).mul _ _
        ((isUnitaryBetween_iff_mem_unitaryGroup _).mpr (regroupedR_mem_unitaryGroup hr hℓ)),
      hinv, Bool.noConfusion, fun _ ↦ hcase, ?_⟩
    have h := Matrix.det_mul_swap_eq (exampleU hℓ hr e true s₁) (exampleV hℓ hr e true s₂) e
    refine h.trans ?_
    change ((regroupedR hℓ hr * gateU e (signGate s₁)).submatrix id e).det *
      ((gateV e (signGate s₂) * regroupedR hr hℓ).submatrix id (inputEquiv e)).det = _
    rw [hdu, hdv, Nat.mul_comm (r / 2)]
    linear_combination (boolSign s₁ * boolSign s₂) *
      (pow_mul_pow_eq_one ((ℓ / 2) * (r / 2)) (by norm_num : (-1 : ℂ) * -1 = 1))

/-- **Example `ex:all-phases-under-conjugation`, both ranks even.** Let `ℓ, r` be even and fix an
identification `ℂ^ℓ ⊗ ℂ^r ≅ ℂ^d ⊗ ℂ^d`. Each of the eight gate pairs `(u_{s₁}, v_{s₂})`,
`(u'_{s₁}, v'_{s₂})` belongs to a tensor on pairs in canonical form. Two such tensors are strictly
equivalent under conjugation if and only if their gates lie in the same case and have the same
product of signs `s₁ s₂`. Every tensor on pairs in canonical form, invariant under conjugation, with
a standard form of the same ranks is strictly equivalent to one of them. So the eight pairs
represent all classes, and there are four classes.

**Local fix (four classes):** the source counts eight classes, because it separates
`(u_{s₁}, v_{s₂})` from `(u_{-s₁}, v_{-s₂})` by the separate determinants of `u` and `v`. These are
not invariants of a path of MPUs; see `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`.

Source: arXiv:1703.09188, Example `ex:all-phases-under-conjugation`, lines 1845--1876. -/
theorem conjugation_evenRank_four_phases :
    (∀ c s₁ s₂, ∃ (K : ℕ) (W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin K)),
      MPTensor.IsMPUCanonicalForm W ∧
        Nonempty (TwoSiteStandardFormData W (exampleU hℓ hr e c s₁) (exampleV hℓ hr e c s₂))) ∧
    (∀ {c s₁ s₂ c' t₁ t₂} {K K' : ℕ}
      {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin K)}
      {W' : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin K')},
      MPTensor.IsMPUCanonicalForm W → MPTensor.IsMPUCanonicalForm W' →
      TwoSiteStandardFormData W (exampleU hℓ hr e c s₁) (exampleV hℓ hr e c s₂) →
      TwoSiteStandardFormData W' (exampleU hℓ hr e c' t₁) (exampleV hℓ hr e c' t₂) →
      (StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d)) W W' (Equiv.refl _) ↔
        c = c' ∧ boolSign s₁ * boolSign s₂ = boolSign t₁ * boolSign t₂)) ∧
    ∀ {D : ℕ} (X : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D))
      {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
      {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}, TwoSiteStandardFormData X u v →
      MPTensor.IsMPUCanonicalForm X →
      (∀ N : ℕ, 0 < N → mpo X N = (mpo X N).map (starRingEnd ℂ)) →
      ∃ c s, ∀ {K : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin K)},
        MPTensor.IsMPUCanonicalForm W →
        TwoSiteStandardFormData W (exampleU hℓ hr e c true) (exampleV hℓ hr e c s) →
        StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d)) W X
          (Equiv.refl _) := by
  have hreal : ∀ {c s₁ s₂} {K : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin K)},
      TwoSiteStandardFormData W (exampleU hℓ hr e c s₁) (exampleV hℓ hr e c s₂) →
      ∀ N : ℕ, 0 < N → mpo W N = (mpo W N).map (starRingEnd ℂ) := by
    intro c s₁ s₂ K W S N hN
    obtain ⟨hu, hv, hinv, -⟩ := exampleGates_props hℓ hr e c s₁ s₂
    rw [S.mpo_eq_of_same_gates (standardFormTensorOfGatesData _ _ hu hv) N hN]
    exact (hinv hN).symm
  refine ⟨fun c s₁ s₂ ↦ ?_, ?_, ?_⟩
  · obtain ⟨hu, hv, -⟩ := exampleGates_props hℓ hr e c s₁ s₂
    obtain ⟨K, W, hcf, hS, -⟩ := exists_isMPUCanonicalForm_twoSiteStandardFormData _ _ hu hv
    exact ⟨K, W, hcf, hS⟩
  · intro c s₁ s₂ c' t₁ t₂ K K' W W' hcf hcf' S S'
    obtain ⟨-, -, -, hI, hII, hdet⟩ := exampleGates_props hℓ hr e c s₁ s₂
    obtain ⟨-, -, -, hI', hII', hdet'⟩ := exampleGates_props hℓ hr e c' t₁ t₂
    have hne := not_isConjugationCaseI_and_isConjugationCaseII (v := exampleV hℓ hr e c s₂)
      S.u_unitary.2
    have hne' := not_isConjugationCaseI_and_isConjugationCaseII (v := exampleV hℓ hr e c' t₂)
      S'.u_unitary.2
    rw [strictlyEquivalentUnderSymmetry_conjugation_iff_same_case_and_det_mul_eq_of_even hℓ hr
      hcf hcf' (hreal S) (hreal S') S S', hdet, hdet']
    refine and_congr_left fun _ ↦ ?_
    cases c <;> cases c' <;> simp_all
  · intro D X u v S hcf hc
    obtain ⟨s, hs⟩ : ∃ s : Bool, boolSign true * boolSign s =
        ((u * v).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det := by
      rcases det_mul_eq_one_or_neg_one S (hc 1 Nat.one_pos) with h | h
      · exact ⟨true, by rw [h]; simp [boolSign]⟩
      · exact ⟨false, by rw [h]; simp [boolSign]⟩
    obtain ⟨c, hcase⟩ : ∃ c : Bool, (c = false ∧ IsConjugationCaseI u v) ∨
        (c = true ∧ IsConjugationCaseII u v) := by
      rcases S.isConjugationCase_of_conjugation hc with h | h
      · exact ⟨false, Or.inl ⟨rfl, h⟩⟩
      · exact ⟨true, Or.inr ⟨rfl, h⟩⟩
    refine ⟨c, s, fun {K W} hcfW SW ↦ ?_⟩
    obtain ⟨-, -, -, hI, hII, hdet⟩ := exampleGates_props hℓ hr e c true s
    exact (strictlyEquivalentUnderSymmetry_conjugation_iff_same_case_and_det_mul_eq_of_even hℓ hr
      hcfW hcf (hreal SW) hc SW S).mpr
        ⟨hcase.imp (fun h ↦ ⟨hI h.1, h.2⟩) fun h ↦ ⟨hII h.1, h.2⟩, hdet.trans hs⟩

end EvenRanks

end ConjugationExamples

end MPOTensor

end ConjugationPhases
