/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.SplitIsometry
public import QICLean.Channel.KrausMap.KrausMap
import TNLean.MPS.Tensor.Physical.PhysicalIndexMixing
import Mathlib.Tactic.Ring

/-!
# Recovering the two factors from the physical cut

If an invertible matrix can be formed from the letters on either side,
two factorizations of the same two-site tensor differ by a single
invertible matrix on their common bond. Isometric mixing on the
individual physical registers disappears at the level of the channels.

## References

* M. M. Wolf, J. I. Cirac, *Dividing quantum channels*,
  arXiv:math-ph/0611057, Section IV.
-/

@[expose] public section

open Matrix Finset

namespace MPSTensor.LayerCut

variable {ι α β γ : Type*} [Fintype α] [Fintype β] {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

private theorem has_unit_mix [DecidableEq γ] [Fintype γ] (K : γ → Mat)
    (hK : IsUnit (∑ x, K x)) {V : Matrix α γ ℂ} (hV : Vᴴ * V = 1) :
    ∃ u : α → ℂ, IsUnit (∑ i, u i • ∑ x, V i x • K x) := by
  refine ⟨fun i ↦ ∑ y, Vᴴ y i, ?_⟩
  have h (x) : (∑ i, (∑ y, Vᴴ y i) * V i x) = 1 := by
    simp_rw [sum_mul]
    rw [sum_comm]
    change ∑ y, (Vᴴ * V) y x = 1
    simp [hV, Matrix.one_apply]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [sum_comm]
  simp_rw [← Finset.sum_smul, h, one_smul]
  exact hK

private theorem gauge {P L : α → Mat} {Q R : β → Mat}
    (h : ∀ i j, P i * Q j = L i * R j)
    (hL : ∃ u : α → ℂ, IsUnit (∑ i, u i • L i))
    (hR : ∃ v : β → ℂ, IsUnit (∑ j, v j • R j)) :
    ∃ U : Matˣ, (∀ i, P i = L i * (U : Mat)) ∧ ∀ j, Q j = (↑U⁻¹ : Mat) * R j := by
  obtain ⟨u, A, hu⟩ := hL
  obtain ⟨v, B, hv⟩ := hR
  let X := ∑ i, u i • P i
  let Y := ∑ j, v j • Q j
  have hx (j) : X * Q j = (A : Mat) * R j := by
    simp only [X, hu, Matrix.sum_mul, Matrix.smul_mul, h]
  have hy (i) : P i * Y = L i * (B : Mat) := by
    simp only [Y, hv, Matrix.mul_sum, Matrix.mul_smul, h]
  have hxy : X * Y = (A : Mat) * (B : Mat) := by
    simp only [Y, hv, Matrix.mul_sum, Matrix.mul_smul, hx]
  have hxy' : IsUnit (X * Y) := hxy.symm ▸ A.isUnit.mul B.isUnit
  obtain ⟨X', hX⟩ := isUnit_of_mul_isUnit_left hxy'
  let U := A⁻¹ * X'
  have hu' : (U : Mat) = (↑A⁻¹ : Mat) * X := congrArg ((↑A⁻¹ : Mat) * ·) hX
  have hU : (U : Mat) * Y = B := by
    rw [hu', Matrix.mul_assoc, hxy, Units.inv_mul_cancel_left]
  refine ⟨U, fun i ↦ (isUnit_of_mul_isUnit_right hxy').mul_left_inj.mp ?_, fun j ↦ ?_⟩
  · rw [hy, Matrix.mul_assoc, hU]
  · apply (Units.mul_right_inj U).mp
    rw [Units.mul_inv_cancel_left, hu', Matrix.mul_assoc, hx, Units.inv_mul_cancel_left]

variable [Fintype ι] [DecidableEq ι]

/-- **Intermediate gauge from a partition.** The two given Kraus families
may be nonminimal. If their products encode two independent registers, the
two CP factors are recovered up to an invertible intermediate gauge. -/
theorem Splits.exists_gauge {W : Matrix (α × β) (ι → Fin 2) ℂ} {A : Finset ι}
    (hs : Splits W A) (hW : Wᴴ * W = 1)
    {P : α → Mat} {Q : β → Mat} (K : (A → Fin 2) → Mat) (H : (↥Aᶜ → Fin 2) → Mat)
    (hK : IsUnit (∑ x, K x)) (hH : IsUnit (∑ y, H y))
    (h : ∀ a b, P a * Q b = ∑ x, W (a, b) x • (K (registers A x).1 * H (registers A x).2)) :
    ∃ U : Matˣ,
      Kraus.mapLM P = Kraus.mapLM (fun x ↦ K x * (U : Mat)) ∧
      Kraus.mapLM Q = Kraus.mapLM (fun y ↦ (↑U⁻¹ : Mat) * H y) := by
  obtain ⟨V, T, hV, hT, hw⟩ := hs.isometries hW
  let L a := ∑ i, V a i • K i
  let R b := ∑ j, T b j • H j
  have he (a b) : P a * Q b = L a * R b := by
    rw [h]
    unfold L R
    rw [Matrix.sum_mul]
    simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (registers A) _ _ fun x ↦ ?_
    rw [hw, mul_comm]
  obtain ⟨U, hP, hQ⟩ := gauge he (has_unit_mix _ hK hV) (has_unit_mix _ hH hT)
  refine ⟨U, ?_, ?_⟩
  · rw [funext hP]
    simpa only [L, Matrix.sum_mul, Matrix.smul_mul] using
      transferMap_kraus_isometry (fun x ↦ K x * (U : Mat)) V hV
  · rw [funext hQ]
    simpa only [R, Matrix.mul_sum, Matrix.mul_smul] using
      transferMap_kraus_isometry (fun y ↦ (↑U⁻¹ : Mat) * H y) T hT

end MPSTensor.LayerCut
