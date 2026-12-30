/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.RankTwoDivisibility
import TNLean.MPS.FundamentalTheorem.Refinement.BalancedPair
import TNLean.MPS.Tensor.Physical.PhysicalRotation
import TNLean.MPS.Tensor.Physical.PhysicalIndexMixing
import QICLean.Channel.KrausMap.KrausRepresentation
import Mathlib.Tactic.FinCases

/-!
# Balancing the action on two Kraus operators

After mixing the two letters unitarily a nonscalar multiplier can
be centered to exchange the letters, up to scalar factors. Ordering
the two letters puts the smaller factor on the return step.
-/

@[expose] public section

open Matrix Channel

namespace MPSTensor.LayerCut

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "End" => Module.End ℂ Mat

private theorem exists_mixed_letters {K : Fin 2 → Mat} (h : HasLeftMultiplier K) :
    ∃ (X Y A : Mat) (p q : ℂ), Kraus.mapLM ![X, Y] = Kraus.mapLM K ∧
      (∀ c : ℂ, A ≠ c • (1 : Mat)) ∧ A * X = p • Y ∧ A * Y = q • X ∧ ‖q‖ ≤ ‖p‖ := by
  obtain ⟨A, B, ha, hb⟩ := (hasLeftMultiplier_iff K).mp h
  obtain ⟨U, m, p, q, hu, he⟩ := exists_balanced_pair B
  let L := rotatePhysical U K
  let C := !![m, p; q, m]
  have hac (i : Fin 2) : A * L i = rotatePhysical C L i := by
    calc
      A * L i = rotatePhysical U (rotatePhysical B K) i := by
        simp only [L, rotatePhysical_apply, Matrix.mul_sum, Matrix.mul_smul, hb]
      _ = rotatePhysical C L i := by
        rw [rotatePhysical_rotatePhysical, he, ← rotatePhysical_rotatePhysical]
  let J := A - m • (1 : Mat)
  have hj (c : ℂ) : J ≠ c • (1 : Mat) := fun hc ↦
    ha (c + m) ((sub_eq_iff_eq_add.mp hc).trans (add_smul _ _ _).symm)
  have h₀ : J * L 0 = p • L 1 := by
    unfold J
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hac]
    simp [C, Fin.sum_univ_two]
  have h₁ : J * L 1 = q • L 0 := by
    unfold J
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hac]
    simp [C, Fin.sum_univ_two]
  have hm : Kraus.mapLM L = Kraus.mapLM K := transferMap_kraus_isometry K U hu
  rcases le_total ‖q‖ ‖p‖ with hle | hle
  · refine ⟨L 0, L 1, J, p, q, ?_, hj, h₀, h₁, hle⟩
    have he' : ![L 0, L 1] = L := by funext i; fin_cases i <;> rfl
    rw [he', hm]
  · refine ⟨L 1, L 0, J, q, p, ?_, hj, h₁, h₀, hle⟩
    rw [← hm]
    ext X : 1
    simp [Fin.sum_univ_two, add_comm]

private theorem leading_ne_zero {X Y A : Mat} {p q : ℂ}
    (hu : IsUnit (Kraus.mapLM ![X, Y] 1)) (ha : ∀ c : ℂ, A ≠ c • (1 : Mat))
    (hx : A * X = p • Y) (hy : A * Y = q • X) (hle : ‖q‖ ≤ ‖p‖) : p ≠ 0 := by
  intro hp
  have hq : q = 0 := by simpa [hp] using hle
  apply ha 0
  rw [zero_smul]
  apply hu.mul_left_inj.mp
  simp only [Kraus.mapLM_apply, Kraus.map_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.mul_one, Matrix.mul_add, ← Matrix.mul_assoc, hx, hy, hp, hq,
    zero_smul, Matrix.zero_mul, zero_add]

private theorem leading_unit {X J : Mat} (h : IsChannel (Kraus.mapLM ![X, J * X])) :
    IsUnit X := by
  have hp := kraus_sum_conjTranspose_mul_of_tp ![X, J * X] _ (fun _ ↦ rfl) h.tp
  have he : (Xᴴ + (J * X)ᴴ * J) * X = 1 := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_mul,
      Matrix.mul_assoc] using hp
  exact isUnit_of_mul_isUnit_right (show IsUnit ((Xᴴ + (J * X)ᴴ * J) * X) by rw [he]; simp)

/-- A nonscalar action on the two letters of a full-output rank-two
channel can be put in the form \(X,JX\) with \(J^2=\mu I\) and
\(|\mu|\leq 1\). The Kraus family is changed only by a unitary. -/
theorem exists_square_scalar_pair {K : Fin 2 → Mat} (hK : IsChannel (Kraus.mapLM K))
    (hu : IsUnit (Kraus.mapLM K 1)) (h : HasLeftMultiplier K) :
    ∃ (X J : Mat) (μ : ℂ), IsUnit X ∧ (∀ c : ℂ, J ≠ c • (1 : Mat)) ∧
      J ^ 2 = μ • (1 : Mat) ∧ ‖μ‖ ≤ 1 ∧ Kraus.mapLM ![X, J * X] = Kraus.mapLM K := by
  obtain ⟨X, Y, A, p, q, he, ha, hx, hy, hle⟩ := exists_mixed_letters h
  have hp := leading_ne_zero (by rwa [he] : IsUnit (Kraus.mapLM ![X, Y] 1)) ha hx hy hle
  let J := p⁻¹ • A
  have hj : J * X = Y := by
    unfold J
    rw [Matrix.smul_mul, hx, inv_smul_smul₀ hp]
  have hmap : Kraus.mapLM ![X, J * X] = Kraus.mapLM K := by rw [hj, he]
  have hX := leading_unit (show IsChannel (Kraus.mapLM ![X, J * X]) by rwa [hmap])
  refine ⟨X, J, q / p, hX, ?_, ?_, ?_, hmap⟩
  · intro c hc
    apply ha (p * c)
    rw [← smul_smul, ← hc, show J = _ from rfl, smul_inv_smul₀ hp]
  · apply hX.mul_left_inj.mp
    rw [pow_two, Matrix.mul_assoc, hj, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      hy, smul_smul, div_eq_inv_mul]
  · rw [norm_div]
    exact (div_le_one₀ (norm_pos_iff.mpr hp)).mpr hle

end MPSTensor.LayerCut
