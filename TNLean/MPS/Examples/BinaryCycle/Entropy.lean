/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.BinaryCycle.Ambient
public import TNLean.MPS.Operator.Simple.CommutingForm
import QICLean.ManyBody.Sites.Lattice.Ring
import QICLean.ManyBody.Sites.Placement.PlaceAlong
import TNLean.MPS.Examples.BinaryCycle.Spectrum
import TNLean.MPS.CanonicalForm.SimpleMPO.PhysicalSupportSALTransport

/-!
# Finite-ring entropy obstruction for CPSV16 Example 4.11

This module derives the natural-logarithm block entropies of the effective binary model on a
four-site ring from its previously established characteristic-polynomial roots. Their mutual
information difference is the logarithm of an explicit rational number greater than one. Hence the
effective tensor does not satisfy saturation of the area law, and the same conclusion holds after
its isometric inclusion into the two-qubit one-site space.

These are project-derived finite-periodic consequences of the neighboring operators printed in
CPSV16 Example 4.11. They do not assert zero correlation length or a thermodynamic-limit claim.
See `docs/paper-gaps/cpsv16_examples_4_10_4_11_entropy.tex`.

## Main results

* `M_isMPDO`: the effective binary tensor generates positive semidefinite operators.
* `blockEntropy_one` through `blockEntropy_four`: the four exact natural-logarithm entropies.
* `mutualInfo_two_sub_one`: the exact logarithmic mutual-information difference.
* `mutualInfo_two_sub_one_pos`: strict positivity of that difference.
* `M_not_isSAL`: the effective binary tensor does not satisfy saturation of the area law.
* `hasGSNNCHForm_M`: the effective binary tensor has the GSNNCH form at every length.
* `not_hasGSNNCHForm_imp_isSAL`: the GSNNCH form alone does not give saturation of the area law.
* `ambientM_not_isSAL`: neither does its isometric inclusion into the two-qubit site space.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace MPOTensor.CPSVExample411Entropy

open CPSVExample411BinarySupport CPSVExample411Spectrum

private theorem weightMatrix_nonneg (i j : Fin 2) :
    (0 : ℂ) ≤ weightMatrix i j := by
  fin_cases i <;> fin_cases j
  · norm_num [weightMatrix]
  · simp [weightMatrix]
  · simp [weightMatrix]
  · norm_num [weightMatrix]

private theorem cycleWeight_nonneg {N : ℕ} [NeZero N] (σ : Fin N → Fin 2) :
    (0 : ℂ) ≤ cycleWeight σ := by
  exact Finset.prod_nonneg fun n _ ↦ weightMatrix_nonneg (σ n) (σ (n + 1))

/-- The effective binary tensor generates positive semidefinite periodic operators at every
positive length. -/
theorem M_isMPDO : IsMPDO M := by
  intro N hN
  let : NeZero N := ⟨hN.ne'⟩
  rw [mpo_M_eq_diagonal]
  exact Matrix.PosSemidef.diagonal cycleWeight_nonneg

/-- The one-site block entropy on the four-site ring is $\log 2$. -/
theorem blockEntropy_one :
    blockEntropy M 4 1 (by omega) (M_isMPDO 4 (by omega)) = Real.log 2 := by
  rw [blockEntropy_of_charpoly_roots_eq M (by omega) (M_isMPDO 4 (by omega))
    (2 • {(1 / 2 : ℝ)})]
  · simp only [Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul,
      Multiset.sum_singleton, Real.negMulLog]
    rw [Real.log_div (by norm_num) (by norm_num)]
    simp only [Real.log_one]
    ring
  · rw [effective_charpoly_roots_one]
    simp only [Multiset.map_nsmul, Multiset.map_singleton]
    norm_num

/-- The two-site block entropy on the four-site ring is the entropy sum of its two root values. -/
theorem blockEntropy_two :
    blockEntropy M 4 2 (by omega) (M_isMPDO 4 (by omega)) =
      2 * Real.negMulLog (14 / 41) + 2 * Real.negMulLog (13 / 82) := by
  rw [blockEntropy_of_charpoly_roots_eq M (by omega) (M_isMPDO 4 (by omega))
    (2 • {(14 / 41 : ℝ)} + 2 • {(13 / 82 : ℝ)})]
  · simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul,
      Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton]
    norm_num
  · rw [effective_charpoly_roots_two]
    simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.map_singleton]
    norm_num

/-- The three-site block entropy on the four-site ring is the entropy sum of its three root
values. -/
theorem blockEntropy_three :
    blockEntropy M 4 3 (by omega) (M_isMPDO 4 (by omega)) =
      2 * Real.negMulLog (10 / 41) + 4 * Real.negMulLog (4 / 41) +
        2 * Real.negMulLog (5 / 82) := by
  rw [blockEntropy_of_charpoly_roots_eq M (by omega) (M_isMPDO 4 (by omega))
    (2 • {(10 / 41 : ℝ)} + 4 • {(4 / 41 : ℝ)} + 2 • {(5 / 82 : ℝ)})]
  · simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul,
      Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton]
    norm_num
  · rw [effective_charpoly_roots_three]
    simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.map_singleton]
    norm_num

/-- The four-site entropy is the entropy sum of the three root values of the full state. -/
theorem blockEntropy_four :
    blockEntropy M 4 4 (by omega) (M_isMPDO 4 (by omega)) =
      2 * Real.negMulLog (8 / 41) + 12 * Real.negMulLog (2 / 41) +
        2 * Real.negMulLog (1 / 82) := by
  rw [blockEntropy_of_charpoly_roots_eq M (by omega) (M_isMPDO 4 (by omega))
    (2 • {(8 / 41 : ℝ)} + 12 • {(2 / 41 : ℝ)} + 2 • {(1 / 82 : ℝ)})]
  · simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul,
      Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton]
    norm_num
  · rw [effective_charpoly_roots_four]
    simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.map_singleton]
    norm_num

/-- On the four-site ring, the difference $I_2-I_1$ is the natural logarithm of the exact
positive rational ratio arising from the root multisets. -/
theorem mutualInfo_two_sub_one :
    mutualInfoChain M 4 2 (by omega) (M_isMPDO 4 (by omega)) -
        mutualInfoChain M 4 1 (by omega) (M_isMPDO 4 (by omega)) =
      (1 / 82 : ℝ) * Real.log
        (((41 : ℝ) ^ 82 * 5 ^ 50) / (2 ^ 48 * 13 ^ 52 * 7 ^ 112)) := by
  have hlog : Real.log
      (((41 : ℝ) ^ 82 * 5 ^ 50) / (2 ^ 48 * 13 ^ 52 * 7 ^ 112)) =
      82 * Real.log 41 + 50 * Real.log 5 -
        (48 * Real.log 2 + 52 * Real.log 13 + 112 * Real.log 7) := by
    rw [Real.log_div (by norm_num : ((41 : ℝ) ^ 82 * 5 ^ 50) ≠ 0)
      (by norm_num : ((2 : ℝ) ^ 48 * 13 ^ 52 * 7 ^ 112) ≠ 0),
      Real.log_mul (by norm_num : (41 : ℝ) ^ 82 ≠ 0)
        (by norm_num : (5 : ℝ) ^ 50 ≠ 0),
      Real.log_mul (by norm_num : (2 : ℝ) ^ 48 * 13 ^ 52 ≠ 0)
        (by norm_num : (7 : ℝ) ^ 112 ≠ 0),
      Real.log_mul (by norm_num : (2 : ℝ) ^ 48 ≠ 0)
        (by norm_num : (13 : ℝ) ^ 52 ≠ 0)]
    simp only [Real.log_pow]
    ring
  rw [mutualInfoChain_eq, mutualInfoChain_eq, blockEntropy_one, blockEntropy_two,
    blockEntropy_three, blockEntropy_four, hlog]
  simp only [Real.negMulLog]
  rw [Real.log_div (by norm_num : (14 : ℝ) ≠ 0) (by norm_num : (41 : ℝ) ≠ 0),
    Real.log_div (by norm_num : (13 : ℝ) ≠ 0) (by norm_num : (82 : ℝ) ≠ 0),
    Real.log_div (by norm_num : (10 : ℝ) ≠ 0) (by norm_num : (41 : ℝ) ≠ 0),
    Real.log_div (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (41 : ℝ) ≠ 0),
    Real.log_div (by norm_num : (5 : ℝ) ≠ 0) (by norm_num : (82 : ℝ) ≠ 0)]
  have h14 : Real.log (14 : ℝ) = Real.log 2 + Real.log 7 := by
    rw [show (14 : ℝ) = 2 * 7 by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (7 : ℝ) ≠ 0)]
  have h82 : Real.log (82 : ℝ) = Real.log 2 + Real.log 41 := by
    rw [show (82 : ℝ) = 2 * 41 by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (41 : ℝ) ≠ 0)]
  have h10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)]
  have h4 : Real.log (4 : ℝ) = Real.log 2 + Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  rw [h14, h82, h10, h4]
  ring

/-- `41 ^ 82 * 5 ^ 50 > 2 ^ 48 * 13 ^ 52 * 7 ^ 112`, in logarithmic form. -/
theorem log_ratio_pos :
    0 < Real.log (((41 : ℝ) ^ 82 * 5 ^ 50) / (2 ^ 48 * 13 ^ 52 * 7 ^ 112)) := by
  apply Real.log_pos
  norm_num

/-- The exact mutual-information difference on the four-site ring is strictly positive. -/
theorem mutualInfo_two_sub_one_pos :
    0 < mutualInfoChain M 4 2 (by omega) (M_isMPDO 4 (by omega)) -
      mutualInfoChain M 4 1 (by omega) (M_isMPDO 4 (by omega)) := by
  rw [mutualInfo_two_sub_one]
  positivity [log_ratio_pos]

/-- The effective binary finite-ring tensor does not satisfy saturation of the area law. -/
theorem M_not_isSAL : ¬ IsSAL M := by
  intro hSAL
  have hEq := mutualInfoChain_eq_of_isSAL M hSAL (N := 4) (L := 1) (L' := 2)
    (by omega) (by omega) (by omega) (by omega)
  have hPos := mutualInfo_two_sub_one_pos
  rw [hEq] at hPos
  linarith

/-- The two-site bond of the effective binary model, diagonal with the entries of the weight
matrix. -/
def diagonalBond : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  Matrix.diagonal fun σ ↦ weightMatrix (σ 0) (σ 1)

private theorem placeAlong_diagonalBond {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : Fin N) :
    ManyBody.placeAlong (X := fun _ ↦ Fin 2) (ManyBody.ringWindow hN i) diagonalBond =
      Matrix.diagonal fun σ ↦ weightMatrix (σ i) (σ (i + 1)) := by
  have h0 : ManyBody.ringWindow hN i 0 = i := by
    rw [ManyBody.ringWindow_apply, show Fin.castLE hN 0 = 0 from Fin.ext (by simp), add_zero]
  have h1 : ManyBody.ringWindow hN i 1 = i + 1 := by
    rw [ManyBody.ringWindow_apply]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt (show 1 < N by omega)).symm
  rw [diagonalBond, ManyBody.placeAlong_diagonal]
  congr 1
  funext σ
  exact congrArg₂ weightMatrix (congrArg σ h0) (congrArg σ h1)

/-- **The effective binary tensor is a Gibbs state of a commuting nearest-neighbour Hamiltonian.**
Its operators are the products of the translates of one positive diagonal bond.

Source: arXiv:1606.00608, Example 4.11, lines 907--924, and Definition 4.8, lines 838--850. -/
theorem hasGSNNCHForm_M : HasGSNNCHForm M := by
  intro N hN
  have : NeZero N := ⟨by omega⟩
  refine hasGSNNCHFormAt_of_eq_smul_prod hN (B := diagonalBond) (c := 1) ?_ ?_ one_pos ?_
  · exact Matrix.PosSemidef.diagonal fun σ ↦ weightMatrix_nonneg _ _
  · rw [placeAlong_diagonalBond, placeAlong_diagonalBond, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  · simp only [placeAlong_diagonalBond]
    have h (l : List (Fin N)) : (l.map fun i ↦ Matrix.diagonal fun σ : Fin N → Fin 2 ↦
        weightMatrix (σ i) (σ (i + 1))).prod =
        Matrix.diagonal fun σ ↦ (l.map fun i ↦ weightMatrix (σ i) (σ (i + 1))).prod := by
      induction l with
      | nil => simp
      | cons i l ih => simp [ih, Matrix.diagonal_mul_diagonal]
    rw [mpo_M_eq_diagonal, Complex.ofReal_one, one_smul, List.ofFn_eq_map, h]
    refine congrArg Matrix.diagonal (funext fun σ ↦ ?_)
    rw [← List.ofFn_eq_map, List.prod_ofFn, cycleWeight]

/-- **The GSNNCH form without zero correlation length does not give the area law.** This is the
hypothesis that Proposition `prop4to2` leaves to Theorem 4.9(iii).

Source: arXiv:1606.00608, Example 4.11, lines 907--924, against Proposition `prop4to2`,
lines 1801--1808. See `docs/paper-gaps/cpsv16_commuting_form_to_sal.tex`. -/
theorem not_hasGSNNCHForm_imp_isSAL :
    ¬ ∀ {d D : ℕ} (M : MPOTensor d D), IsMPDO M → HasGSNNCHForm M → IsSAL M :=
  fun h ↦ M_not_isSAL (h M M_isMPDO hasGSNNCHForm_M)

/-- The isometrically included two-qubit-site tensor also does not satisfy saturation of the area
law. -/
theorem ambientM_not_isSAL : ¬ IsSAL CPSVExample411Ambient.ambientM := by
  intro hSAL
  apply M_not_isSAL
  exact isSAL_of_changePhysicalBasis_isSAL_of_isometry
    CPSVExample411Ambient.inclusion CPSVExample411Ambient.inclusion_isometry M hSAL

end MPOTensor.CPSVExample411Entropy
