/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointAdjointObstruction
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.ArbitraryPhysicalMixedHermitianGauge
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.ArbitraryPhysicalMixedUnitaryGauge
import QICLean.Algebra.Matrix.MatrixSingleSpan
import TNLean.MPS.CanonicalForm.SimpleMPO.PhysicalBasisAction
import TNLean.Tactic.MatrixReciprocalSmul
import QICLean.Kraus.Transfer

/-!
# Canonical form with a non-unitary `ℤ₂` representation and non-unitary gauge

For an injective MPS tensor in canonical form (`E(1) = 1` with a positive
definite fixed point of the adjoint transfer map), Pérez-García–Wolf–Sanz–
Verstraete–Cirac (arXiv:0802.0447, Lemma 1 and Theorem 2) prove that the action
gauge of any **unitary** on-site symmetry is a nonzero scalar multiple of a
unitary matrix (formalized in `exists_smul_bondOneActionGauge_mem_unitaryGroup`).

This module proves that unitarity of the physical representation is load-bearing
even in doubly-unital canonical form (`E(1) = 1`, `E*(1) = 1`, `Λ = 1 > 0`):
on the `D = 2, d = 4` matrix-unit tensor `A_{(a,b)} = (1 / √2) E_{ab}`, the
non-unitary involutive `ℤ₂` representation `u_{(a,b),(c,d)} = Y_{ca} Y_{bd}`
associated to `Y = !![3, -4; 2, -3]` (`Y² = 1`) has an exact `m = 1` action
decomposition whose unique-up-to-scalar action gauge `Y` is not a nonzero
scalar multiple of a unitary matrix.

Source context: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5,
lines 1240–1246; Pérez-García–Wolf–Sanz–Verstraete–Cirac, arXiv:0802.0447,
Lemma 1 and Theorem 2; see
`docs/paper-gaps/glm23_mixed_path_parent_commutation.tex`.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor.MPOSymmetry

open MPOTensor

/-- The doubly-unital canonical-form injective `D = 2, d = 4` MPS tensor
`A_{(a,b)} = (1 / √2) E_{ab}`. -/
noncomputable def canonicalMatrixUnitTensor : MPSTensor 4 2 :=
  fun i => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    Matrix.single ((finProdFinEquiv (m := 2) (n := 2)).symm i).1
      ((finProdFinEquiv (m := 2) (n := 2)).symm i).2 (1 : ℂ)

/-- The non-unitary involutive `ℤ₂` physical operator implementing conjugation
by `virtualInvolution = !![3, -4; 2, -3]` on `canonicalMatrixUnitTensor`. -/
def nonunitaryZ2PhysicalMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    MixedEndpointAdjointObstruction.virtualInvolution
      ((finProdFinEquiv (m := 2) (n := 2)).symm j).1
      ((finProdFinEquiv (m := 2) (n := 2)).symm i).1 *
    MixedEndpointAdjointObstruction.virtualInvolution
      ((finProdFinEquiv (m := 2) (n := 2)).symm i).2
      ((finProdFinEquiv (m := 2) (n := 2)).symm j).2

/-- The bond-one MPO of `nonunitaryZ2PhysicalMatrix`. -/
def nonunitaryZ2MPO : MPOTensor 4 1 :=
  fun (i, j) _ _ => nonunitaryZ2PhysicalMatrix i j

/-- **Canonical form does not force unitary action gauges for non-unitary
representations.**
There exists a one-site injective MPS tensor `A` in doubly-unital canonical
form (`E(1) = 1`, `E*(1) = 1`, with positive-definite fixed point `Λ = 1`) and
an involutive (non-unitary) on-site `ℤ₂` representation `u² = 1` with exact
`m = 1` action decomposition on `A` such that no action gauge for `u` on `A` is
a nonzero scalar multiple of a unitary matrix.

Source context: Pérez-García–Wolf–Sanz–Verstraete–Cirac, arXiv:0802.0447,
Lemma 1 and Theorem 2; see
`docs/paper-gaps/glm23_mixed_path_parent_commutation.tex`. -/
theorem exists_canonical_nonunitary_z2_action_not_unitary_gauge :
    ∃ (A : MPSTensor 4 2) (T : MPOTensor 4 1)
      (V : Fin 1 → Matrix (Fin 2) (Fin (1 * 2)) ℂ)
      (W : Fin 1 → Matrix (Fin (1 * 2)) (Fin 2) ℂ),
      Kraus.IsInjective A ∧
      Kraus.mapLM A 1 = 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ).PosDef ∧
      Kraus.mapLM (fun i => (A i)ᴴ) 1 = 1 ∧
      physicalSlice T 0 0 * physicalSlice T 0 0 = 1 ∧
      physicalSlice T 0 0 ∉ Matrix.unitaryGroup (Fin 4) ℂ ∧
      IsBiorthogonalDecomposition (MPOTensor.actTensor T A) (fun _ : Fin 1 => A) V W ∧
      ∀ (V' : Fin 1 → Matrix (Fin 2) (Fin (1 * 2)) ℂ)
        (W' : Fin 1 → Matrix (Fin (1 * 2)) (Fin 2) ℂ),
        IsBiorthogonalDecomposition (MPOTensor.actTensor T A) (fun _ : Fin 1 => A) V' W' →
        ¬ (∃ c : ℂ, c ≠ 0 ∧
            c • bondOneActionGauge (W' 0) ∈ Matrix.unitaryGroup (Fin 2) ℂ) := by
  let Y := MixedEndpointAdjointObstruction.virtualInvolution
  have hYY : Y * Y = 1 := MixedEndpointAdjointObstruction.virtualInvolution_mul_self
  have hinv_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp
  have hInj : Kraus.IsInjective canonicalMatrixUnitTensor := by
    apply Submodule.eq_top_of_forall_single_mem
    intro a b
    have hmem : canonicalMatrixUnitTensor (finProdFinEquiv (a, b)) ∈
        Submodule.span ℂ (Set.range canonicalMatrixUnitTensor) :=
      Submodule.subset_span ⟨finProdFinEquiv (a, b), rfl⟩
    have hsmul := Submodule.smul_mem _ ((Real.sqrt 2 : ℝ) : ℂ) hmem
    convert hsmul using 1
    simp only [canonicalMatrixUnitTensor, Equiv.symm_apply_apply, smul_smul]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
      Complex.ofReal_one, one_smul]
  have hNorm : Kraus.mapLM canonicalMatrixUnitTensor 1 = 1 := by
    ext r s
    rw [Kraus.transferMap_apply]
    simp only [Matrix.sum_apply, Matrix.mul_one, canonicalMatrixUnitTensor]
    rw [← (finProdFinEquiv (m := 2) (n := 2)).sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_two, Matrix.one_apply,
      Complex.ofReal_inv, map_inv₀]
    fin_cases r <;> fin_cases s <;>
      simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add, ↓reduceIte, Fin.zero_eta,
        Fin.mk_one, Fin.reduceEq, and_false, false_and, and_self, map_one]
    · rw [hinv_sq]; norm_num
    · norm_num
    · norm_num
    · rw [hinv_sq]; norm_num
  have hAdjNorm : Kraus.mapLM (fun i => (canonicalMatrixUnitTensor i)ᴴ) 1 = 1 := by
    ext r s
    rw [Kraus.transferMap_apply]
    simp only [Matrix.sum_apply, Matrix.mul_one,
      Matrix.conjTranspose_conjTranspose, canonicalMatrixUnitTensor]
    rw [← (finProdFinEquiv (m := 2) (n := 2)).sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_two, Matrix.one_apply,
      Complex.ofReal_inv, map_inv₀]
    fin_cases r <;> fin_cases s <;>
      simp only [mul_one, mul_zero, add_zero, zero_add, ↓reduceIte, Fin.zero_eta,
        Fin.mk_one, Fin.reduceEq, and_false, false_and, and_self, map_one]
    · rw [hinv_sq]; norm_num
    · norm_num
    · norm_num
    · rw [hinv_sq]; norm_num
  have hu2 : physicalSlice nonunitaryZ2MPO 0 0 * physicalSlice nonunitaryZ2MPO 0 0 = 1 := by
    ext i k
    obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective i
    obtain ⟨⟨e, f⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective k
    simp only [Matrix.mul_apply, physicalSlice, nonunitaryZ2MPO, nonunitaryZ2PhysicalMatrix,
      Matrix.one_apply]
    rw [← (finProdFinEquiv (m := 2) (n := 2)).sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    have hfac : ∑ c : Fin 2, ∑ d : Fin 2, (Y c a * Y b d) * (Y e c * Y d f) =
        (∑ c : Fin 2, Y e c * Y c a) * (∑ d : Fin 2, Y b d * Y d f) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    change ∑ c : Fin 2, ∑ d : Fin 2, (Y c a * Y b d) * (Y e c * Y d f) = _
    rw [hfac]
    have h1 := congrFun (congrFun hYY e) a
    have h2 := congrFun (congrFun hYY b) f
    simp only [Matrix.mul_apply, Matrix.one_apply] at h1 h2
    rw [h1, h2]
    by_cases h : finProdFinEquiv (a, b) = finProdFinEquiv (e, f)
    · have hab := finProdFinEquiv.injective h
      rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
      simp
    · rw [ite_eq_right_iff.mpr (fun heq => (h heq).elim)]
      by_cases hae : e = a
      · subst hae
        have hbf : b ≠ f := fun hbf => h (by rw [hbf])
        simp [hbf]
      · simp [hae]
  let V : Fin 1 → Matrix (Fin 2) (Fin (1 * 2)) ℂ := fun _ => Y
  let W : Fin 1 → Matrix (Fin (1 * 2)) (Fin 2) ℂ := fun _ => Y
  have hAct : IsBiorthogonalDecomposition
      (MPOTensor.actTensor nonunitaryZ2MPO canonicalMatrixUnitTensor)
      (fun _ : Fin 1 => canonicalMatrixUnitTensor) V W :=
    { retract := fun _ => hYY
      orthogonal := fun a b h => (h (Subsingleton.elim a b)).elim
      letter := by
        intro i
        obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective i
        ext p q
        obtain ⟨⟨α, r⟩, rfl⟩ := finProdFinEquiv.surjective p
        obtain ⟨⟨β, s⟩, rfl⟩ := finProdFinEquiv.surjective q
        rw [Subsingleton.elim α 0, Subsingleton.elim β 0]
        have hidx : ∀ t : Fin 2, finProdFinEquiv ((0 : Fin 1), t) = t := fun t => by
          fin_cases t <;> decide
        rw [MPOTensor.actTensor_apply_finProdFinEquiv]
        simp only [Matrix.sum_apply, Fin.sum_univ_one]
        rw [← (finProdFinEquiv (m := 2) (n := 2)).sum_comp, Fintype.sum_prod_type]
        simp only [hidx, nonunitaryZ2MPO, nonunitaryZ2PhysicalMatrix, canonicalMatrixUnitTensor,
          Equiv.symm_apply_apply, V, W, Matrix.mul_smul, Matrix.smul_apply,
          smul_eq_mul, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_zero, mul_one]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single s]
          · simp only [true_and, ite_true]
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single a]
              · simp only [true_and, ite_true]; ring
              · intro k _ hk; simp [hk.symm]
              · intro hmem; exact (hmem (Finset.mem_univ _)).elim
            · intro l _ hl
              refine mul_eq_zero_of_left
                (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => by simp [hl.symm])) _
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          · intro d _ hd; simp [hd]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · intro c _ hc
          refine Finset.sum_eq_zero fun d _ => ?_
          simp [hc]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim }
  have hnotu : physicalSlice nonunitaryZ2MPO 0 0 ∉ Matrix.unitaryGroup (Fin 4) ℂ := by
    intro hu
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hu) 0) 0
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, physicalSlice, nonunitaryZ2MPO, nonunitaryZ2PhysicalMatrix] at h1
    rw [← (finProdFinEquiv (m := 2) (n := 2)).sum_comp, Fintype.sum_prod_type] at h1
    have h0 : (finProdFinEquiv (m := 2) (n := 2)).symm 0 = (0, 0) := by decide
    simp only [Equiv.symm_apply_apply, h0, Fin.sum_univ_two,
      MixedEndpointAdjointObstruction.virtualInvolution, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      star_mul, star_neg, star_ofNat] at h1
    norm_num at h1
  refine ⟨canonicalMatrixUnitTensor, nonunitaryZ2MPO, V, W,
    hInj, hNorm, Matrix.PosDef.one, hAdjNorm, hu2, hnotu, hAct, ?_⟩
  intro V' W' hAct' ⟨c, hc, hcY'⟩
  obtain ⟨κ, hκ⟩ := exists_bondOneActionGauge_mul_eq_smul_one hInj hu2 hAct hAct'
  have hgaugeW : bondOneActionGauge (W 0) = Y := by
    ext r s; fin_cases r <;> fin_cases s <;> rfl
  rw [hgaugeW] at hκ
  have hY'_eq : bondOneActionGauge (W' 0) = κ • Y := by
    calc bondOneActionGauge (W' 0) = Y * (Y * bondOneActionGauge (W' 0)) := by
          rw [← Matrix.mul_assoc, hYY, Matrix.one_mul]
      _ = κ • Y := by rw [hκ, Matrix.mul_smul, Matrix.mul_one]
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    have hretract := bondOneActionAnalysis_mul_bondOneActionGauge (hAct'.retract 0)
    rw [hY'_eq, zero_smul, Matrix.mul_zero] at hretract
    exact one_ne_zero (congrFun (congrFun hretract 0) 0).symm
  have hunit := Matrix.mem_unitaryGroup_iff'.mp hcY'
  rw [hY'_eq, smul_smul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hunit
  have hoff := congrFun (congrFun hunit 0) 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    at hoff
  have hYHY : (Yᴴ * Y) 0 1 = (-18 : ℂ) := by
    simp only [Y, MixedEndpointAdjointObstruction.virtualInvolution, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, star_ofNat]
    norm_num
  rw [hYHY] at hoff
  have hck : c * κ ≠ 0 := mul_ne_zero hc hκ0
  have hprod : star (c * κ) * (c * κ) * (-18 : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hck) hck) (by norm_num)
  exact hprod (by simpa [mul_assoc] using hoff)

end MPSTensor.MPOSymmetry
