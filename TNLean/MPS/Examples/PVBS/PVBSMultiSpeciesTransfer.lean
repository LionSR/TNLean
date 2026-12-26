/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausAction
public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesMPS

import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TNLean.MPS.Examples.PVBS.PVBSHamiltonian

/-!
# The transfer operator of the multi-species PVBS model

The transfer operator `Y ↦ ∑ a, M_a Y M_a†` of the matrices of the multi-species PVBS model sends
the matrix unit at `(S, T)` to a multiple of itself plus matrix units at `(S ∪ {i}, T ∪ {i})`. Hence
its characteristic polynomial is the product of the factors `X - ∏_{j ∈ S} q_j ∏_{j ∈ T} q̄_j` over
all pairs of sets of species. When no `‖q_i‖` equals `1`, the eigenvalue of largest modulus is the
product of `‖q_i‖ ^ 2` over the species with `1 < ‖q_i‖`, and it is a simple root.

## References

* S. Bachmann and B. Nachtergaele, *Product vacua with boundary states and the classification of
  gapped phases*, arXiv:1212.3718, Section 3.2, the lemma on `Spec(Ê)`. The source writes the
  adjoint map `Y ↦ ∑ a, M_a† Y M_a`; its spectrum is the complex conjugate of the one here, which is
  the same set.
-/

@[expose] public section

open Matrix ManyBody Polynomial
open scoped Matrix ComplexOrder MPSTensor.PVBS

namespace MPSTensor

variable {n : ℕ} {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}

/-- A matrix whose off-diagonal entries lead only to rows of smaller degree has the characteristic
polynomial of its diagonal. -/
private theorem charpoly_eq_prod_of_degree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (b : ι → ℕ) (h : ∀ i j, i ≠ j → M i j ≠ 0 → b j < b i) :
    M.charpoly = ∏ i, (X - C (M i i)) := by
  have hb : M.BlockTriangular (OrderDual.toDual ∘ b) := fun i j hij ↦ by_contra fun h0 ↦
    lt_asymm (h i j (fun e ↦ (e ▸ hij).ne rfl) h0) (OrderDual.toDual_lt_toDual.mp hij)
  have hd (a) : M.toSquareBlock (OrderDual.toDual ∘ b) a = diagonal fun i ↦ M i.val i.val := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [diagonal_apply_ne _ hij]
      refine by_contra fun h0 ↦ (h i j (fun e ↦ hij (Subtype.ext e)) h0).ne ?_
      exact OrderDual.toDual_inj.mp (j.property.trans i.property.symm)
  rw [hb.charpoly_eq]
  simp only [hd, charpoly_diagonal]
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ)
    (fun i _ ↦ Finset.mem_image_of_mem (OrderDual.toDual ∘ b) (Finset.mem_univ i))]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Finset.prod_subtype (p := fun i ↦ (OrderDual.toDual ∘ b) i = a) _ (by simp)
    fun i ↦ (X - C (M i i))]

/-- The entries of the image of a matrix under the transfer operator. -/
theorem mapLM_pvbsMultiMatrix_apply (Y : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ)
    (S T : Finset (Fin n)) :
    Kraus.mapLM (pvbsMultiMatrix q η) Y S T =
      (∏ j ∈ S, q j) * star (∏ j ∈ T, q j) * Y S T +
        ∑ i, pvbsStepWeight q η i S * star (pvbsStepWeight q η i T) *
          Y (S.erase i) (T.erase i) := by
  have key (f : Finset (Fin n) → Finset (Fin n)) (w : Finset (Fin n) → ℂ) :
      (pvbsStepMatrix f w * Y * (pvbsStepMatrix f w)ᴴ) S T = w S * star (w T) * Y (f S) (f T) := by
    simp [Matrix.mul_apply, pvbsStepMatrix, Matrix.conjTranspose_apply, apply_ite]
    ring
  rw [Kraus.mapLM_apply, Kraus.map_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sum_apply]
  simp only [pvbsMultiMatrix, Fin.cases_zero, Fin.cases_succ, key, id]

/-- The characteristic polynomial of the transfer operator: its roots, with multiplicity, are the
numbers `∏_{j ∈ S} q j ∏_{j ∈ T} star (q j)` for all pairs of sets of species. -/
theorem charpoly_mapLM_pvbsMultiMatrix :
    (Kraus.mapLM (pvbsMultiMatrix q η)).charpoly =
      ∏ p : Finset (Fin n) × Finset (Fin n),
        (X - C ((∏ j ∈ p.1, q j) * star (∏ j ∈ p.2, q j))) := by
  classical
  rw [← LinearMap.charpoly_toMatrix _ (Matrix.stdBasis ℂ (Finset (Fin n)) (Finset (Fin n)))]
  have he (p p' : Finset (Fin n) × Finset (Fin n)) :
      LinearMap.toMatrix (Matrix.stdBasis ℂ _ _) (Matrix.stdBasis ℂ _ _)
        (Kraus.mapLM (pvbsMultiMatrix q η)) p p' =
      (∏ j ∈ p.1, q j) * star (∏ j ∈ p.2, q j) * (if p' = p then 1 else 0) +
        ∑ i, pvbsStepWeight q η i p.1 * star (pvbsStepWeight q η i p.2) *
          (if p' = (p.1.erase i, p.2.erase i) then 1 else 0) := by
    rw [LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
    change Kraus.mapLM (pvbsMultiMatrix q η) (single p'.1 p'.2 1) p.1 p.2 = _
    rw [mapLM_pvbsMultiMatrix_apply]
    simp only [Matrix.single_apply, Prod.ext_iff]
  rw [charpoly_eq_prod_of_degree _ (fun p ↦ p.1.card) fun p p' hne h ↦ ?_]
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [he, ite_eq_left rfl, mul_one, Finset.sum_eq_zero, add_zero]
    intro i _
    by_cases hi : i ∈ p.1
    · rw [ite_eq_right, mul_zero]
      exact fun h ↦ (Finset.erase_ssubset hi).ne (congrArg Prod.fst h).symm
    · simp [pvbsStepWeight, hi]
  · rw [he, ite_eq_right hne.symm, mul_zero, zero_add] at h
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : i ∈ p.1 := by
      by_contra h1
      simp [pvbsStepWeight, h1] at hi
    have h2 : p' = (p.1.erase i, p.2.erase i) := by
      by_contra h2
      simp [h2] at hi
    rw [h2]
    exact Finset.card_erase_lt_of_mem h1

/-- **The spectrum of the transfer operator** (arXiv:1212.3718, Section 3.2, the lemma on
`Spec(Ê)`, first statement). Each species contributes one of the factors
`1`, `q j`, `star (q j)`, `‖q j‖ ^ 2`. -/
theorem spectrum_mapLM_pvbsMultiMatrix :
    spectrum ℂ (Kraus.mapLM (pvbsMultiMatrix q η)) =
      Set.range fun p : Finset (Fin n) × Finset (Fin n) ↦
        (∏ j ∈ p.1, q j) * star (∏ j ∈ p.2, q j) := by
  ext μ
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    charpoly_mapLM_pvbsMultiMatrix, IsRoot.def, eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero, Set.mem_range]
  exact exists_congr fun p ↦ eq_comm

/-- The largest modulus of a product of parameters is attained only by the species with
`1 < ‖q j‖`. -/
private theorem norm_prod_lt (hq0 : ∀ i, q i ≠ 0) (hq : ∀ i, ‖q i‖ ≠ 1) (S : Finset (Fin n))
    (hS : S ≠ Finset.univ.filter (1 < ‖q ·‖)) :
    ‖∏ j ∈ S, q j‖ < ‖∏ j with 1 < ‖q j‖, q j‖ := by
  rw [norm_prod, norm_prod, Finset.prod_filter, ← Finset.prod_ite_mem_eq S]
  obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ 1 < ‖q i‖) := by
    by_contra h
    push Not at h
    exact hS (Finset.ext fun i ↦ by simpa using h i)
  refine Finset.prod_lt_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · split_ifs
    · exact norm_pos_iff.mpr (hq0 i)
    · exact one_pos
  · split_ifs with h h' h'
    · exact le_rfl
    · exact not_lt.mp h'
    · exact h'.le
    · exact le_rfl
  · by_cases h : i ∈ S
    · have h' : ¬ 1 < ‖q i‖ := fun h' ↦ hi (iff_of_true h h')
      simpa [h, h'] using lt_of_le_of_ne (not_lt.mp h') (hq i)
    · have h' : 1 < ‖q i‖ := by_contra fun h' ↦ hi (iff_of_false h h')
      simp [h, h']

/-- **The largest eigenvalue of the transfer operator** (arXiv:1212.3718, Section 3.2, the lemma on
`Spec(Ê)`, second statement). If `‖q i‖ ≠ 1` for all `i`, then `∏_{1 < ‖q j‖} ‖q j‖ ^ 2` is a simple
root of the characteristic polynomial, and every other eigenvalue has smaller modulus. -/
theorem rootMultiplicity_charpoly_mapLM_pvbsMultiMatrix (hq0 : ∀ i, q i ≠ 0)
    (hq : ∀ i, ‖q i‖ ≠ 1) :
    (Kraus.mapLM (pvbsMultiMatrix q η)).charpoly.rootMultiplicity
        ((∏ j with 1 < ‖q j‖, ‖q j‖ ^ 2 : ℝ) : ℂ) = 1 ∧
      ∀ μ ∈ spectrum ℂ (Kraus.mapLM (pvbsMultiMatrix q η)),
        μ ≠ ((∏ j with 1 < ‖q j‖, ‖q j‖ ^ 2 : ℝ) : ℂ) → ‖μ‖ < ∏ j with 1 < ‖q j‖, ‖q j‖ ^ 2 := by
  classical
  set R : Finset (Fin n) := Finset.univ.filter (1 < ‖q ·‖) with hR
  set ρ : ℝ := ∏ j ∈ R, ‖q j‖ ^ 2 with hρ
  have hρ' : ρ = ‖∏ j ∈ R, q j‖ * ‖∏ j ∈ R, q j‖ := by
    rw [hρ, Finset.prod_pow, norm_prod, sq]
  have h0 : 0 < ‖∏ j ∈ R, q j‖ := norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hq0 j)
  have hRR : (∏ j ∈ R, q j) * star (∏ j ∈ R, q j) = (ρ : ℂ) := by
    rw [hρ', mul_star_eq_norm_sq, sq, Complex.ofReal_mul]
  have hle (S : Finset (Fin n)) : ‖∏ j ∈ S, q j‖ ≤ ‖∏ j ∈ R, q j‖ := by
    rcases eq_or_ne S R with rfl | h
    · exact le_rfl
    · exact (norm_prod_lt hq0 hq S h).le
  have hlt (p : Finset (Fin n) × Finset (Fin n)) (hp : p ≠ (R, R)) :
      ‖(∏ j ∈ p.1, q j) * star (∏ j ∈ p.2, q j)‖ < ρ := by
    rw [norm_mul, norm_star, hρ']
    by_cases h1 : p.1 = R
    · have h2 : p.2 ≠ R := fun h2 ↦ hp (Prod.ext h1 h2)
      exact mul_lt_mul' (hle _) (norm_prod_lt hq0 hq _ h2) (norm_nonneg _) h0
    · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (norm_prod_lt hq0 hq _ h1) (hle _)
        (norm_nonneg _) h0
  refine ⟨?_, fun μ hμ hne ↦ ?_⟩
  · rw [charpoly_mapLM_pvbsMultiMatrix, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (R, R)), hRR]
    have hP : ∏ p ∈ Finset.univ.erase (R, R),
        (X - C ((∏ j ∈ p.1, q j) * star (∏ j ∈ p.2, q j))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ ↦ X_sub_C_ne_zero _
    rw [rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) hP), rootMultiplicity_X_sub_C_self,
      rootMultiplicity_eq_zero, add_zero]
    rw [IsRoot.def, eval_prod, Finset.prod_eq_zero_iff]
    rintro ⟨p, hp, h⟩
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h
    have := hlt p (Finset.ne_of_mem_erase hp)
    rw [← h, Complex.norm_real, hρ', Real.norm_of_nonneg (by positivity)] at this
    exact lt_irrefl _ this
  · rw [spectrum_mapLM_pvbsMultiMatrix] at hμ
    obtain ⟨p, rfl⟩ := hμ
    exact hlt p fun h ↦ hne (by rw [h]; exact hRR)
end MPSTensor
