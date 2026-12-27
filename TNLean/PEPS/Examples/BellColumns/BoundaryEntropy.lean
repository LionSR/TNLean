/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.BellColumns.Encoding

/-!
# Entropy across the bottom rungs

One site of each bottom rung lies on either side of the cut. In the rung
basis for all complete pairs, the other registers are fixed. The reduced
density matrix is uniform on the binary strings at the cut.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

noncomputable section

namespace BellColumns

variable (I : Type) [Fintype I] {R E : Type*} [DecidableEq R] [DecidableEq E]

/-- The state with one singlet across the cut per column and fixed remaining registers. -/
def boundaryVector (r₀ : R) (e₀ : E) :
    ((R × (I → Fin 3)) × ((I → Fin 3) × E)) → ℂ :=
  fun ((r, a), (b, e)) ↦ if r = r₀ ∧ e = e₀ then ∏ i, U (a i, b i) hole else 0

private theorem hole_overlap (i j : Fin 3) :
    ∑ k, U (i, k) hole * star (U (j, k) hole) =
      if i = j ∧ i ∈ ({0, 1} : Finset (Fin 3)) then (2 : ℂ)⁻¹ else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, U_hole, Complex.invSqrtTwo_mul_self]

variable [DecidableEq I]

private theorem boundary_overlap (a a' : I → Fin 3) :
    ∑ b : I → Fin 3, (∏ i, U (a i, b i) hole) * star (∏ i, U (a' i, b i) hole) =
      if a = a' ∧ a ∈ Fintype.piFinset (fun _ : I ↦ ({0, 1} : Finset (Fin 3))) then
        ((2 : ℂ) ^ Fintype.card I)⁻¹ else 0 := by
  simp_rw [star_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i k ↦ U (a i, k) hole * star (U (a' i, k) hole))]
  simp_rw [hole_overlap]
  rw [Fintype.prod_ite_zero]
  simp [forall_and, ← funext_iff, Fintype.mem_piFinset]

variable [Fintype R] [Fintype E]

/-- The entanglement entropy is one bit for each column crossing the cut. -/
theorem entropy_boundaryVector (r₀ : R) (e₀ : E) :
    let v := boundaryVector I r₀ e₀
    vonNeumannEntropy (partialTraceRight (vecMulVec v (star v)))
      (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian =
      Fintype.card I * Real.log 2 := by
  intro v
  let S := ({r₀} : Finset R) ×ˢ Fintype.piFinset (fun _ : I ↦ ({0, 1} : Finset (Fin 3)))
  let d := fun x ↦ if x ∈ S then ((2 : ℝ) ^ Fintype.card I)⁻¹ else 0
  have h : partialTraceRight (vecMulVec v (star v)) = diagonal (fun i ↦ (d i : ℂ)) := by
    ext ⟨r, a⟩ ⟨r', a'⟩
    rw [partialTraceRight_apply, Fintype.sum_prod_type_right, Fintype.sum_eq_single e₀]
    · by_cases hr : r = r₀
      · subst r
        by_cases hr' : r' = r₀
        · subst r'
          simpa [vecMulVec_apply, v, boundaryVector, diagonal_apply, d, S, ite_and,
            apply_ite Complex.ofReal] using boundary_overlap I a a'
        · simp [vecMulVec_apply, v, boundaryVector, hr', Ne.symm hr']
      · simp [vecMulVec_apply, v, boundaryVector, hr, Ne.symm hr, diagonal_apply, d, S]
    · intro e he
      simp [vecMulVec_apply, v, boundaryVector, he]
  have hd : (diagonal (fun i ↦ (d i : ℂ))).IsHermitian := by
    rw [← h]
    exact (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian
  rw [vonNeumannEntropy_congr h _ hd, vonNeumannEntropy_diagonal]
  have hS : S.card = 2 ^ Fintype.card I := by
    simp [S, Fintype.card_piFinset]
  simp only [d, apply_ite Real.negMulLog, Real.negMulLog_zero, ← sum_filter]
  rw [filter_mem_eq_inter, univ_inter, sum_const, hS, nsmul_eq_mul, Real.negMulLog,
    Real.log_inv, Real.log_pow]
  push_cast
  field_simp

end BellColumns
