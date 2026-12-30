/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausRank
import QICLean.Channel.KrausMap.KrausFreedom
import QICLean.Channel.KrausMap.KrausMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The left stabilizer of a Kraus space

The left stabilizer consists of the matrices whose multiplication
preserves the span of the Kraus operators. The condition of containing
a nonscalar element is independent of the choice of Kraus list. It can
be tested by linear equations.
-/

@[expose] public section

open Matrix Finset Channel

namespace MPSTensor.LayerCut

variable {α : Type*} [Fintype α] {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "End" => Module.End ℂ Mat
local notation:max "space " K:max => Submodule.span ℂ (Set.range K)

/-- A nonscalar matrix preserves the span of the Kraus operators by
left multiplication. The span is independent of the Kraus representation. -/
def HasLeftMultiplier (K : α → Mat) : Prop :=
  ∃ A : Mat, (∀ c : ℂ, A ≠ c • (1 : Mat)) ∧ ∀ X ∈ space K, A * X ∈ space K

variable {β : Type*} [Fintype β]

private theorem span_le_of_equivalent_lists (K : α → Mat) (H : β → Mat)
    (he : Kraus.mapLM K = Kraus.mapLM H) (hc : Fintype.card β ≤ Fintype.card α) :
    space K ≤ space H := by
  classical
  obtain ⟨W, _, hw⟩ := kraus_rectangular_freedom' K H
    (fun X ↦ LinearMap.congr_fun he X) hc
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  rw [hw]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

/-- Any two Kraus realizations of a fixed CP map span the same subspace. -/
theorem span_eq_of_mapLM_eq {K : α → Mat} {H : β → Mat}
    (he : Kraus.mapLM K = Kraus.mapLM H) : space K = space H := by
  have hr := congrArg Channel.choiRank he
  rw [choiRank_mapLM_eq_finrank_span, choiRank_mapLM_eq_finrank_span] at hr
  rcases le_total (Fintype.card β) (Fintype.card α) with hc | hc
  · exact Submodule.eq_of_le_of_finrank_le (span_le_of_equivalent_lists K H he hc) hr.ge
  · exact (Submodule.eq_of_le_of_finrank_le (span_le_of_equivalent_lists H K he.symm hc) hr.le).symm

theorem hasLeftMultiplier_congr {K : α → Mat} {H : β → Mat}
    (he : Kraus.mapLM K = Kraus.mapLM H) : HasLeftMultiplier K ↔ HasLeftMultiplier H := by
  unfold HasLeftMultiplier
  rw [span_eq_of_mapLM_eq he]

/-- A direct linear system for membership in the left stabilizer. -/
theorem hasLeftMultiplier_iff (K : α → Mat) :
    HasLeftMultiplier K ↔ ∃ (A : Mat) (B : Matrix α α ℂ),
      (∀ c : ℂ, A ≠ c • (1 : Mat)) ∧ ∀ i, A * K i = ∑ j, B i j • K j := by
  classical
  constructor
  · rintro ⟨A, ha, h⟩
    choose b hb using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).mp
      (h (K i) (Submodule.subset_span (Set.mem_range_self i)))
    exact ⟨A, Matrix.of b, ha, fun i ↦ (hb i).symm⟩
  · rintro ⟨A, B, ha, h⟩
    refine ⟨A, ha, fun X hx ↦ ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
    rw [Matrix.mul_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [Matrix.mul_smul, h]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j)))

omit [Fintype α] in
private theorem span_mul_left (K : α → Mat) (U : Matˣ) :
    space (fun i ↦ (U : Mat) * K i) = (space K).map (LinearMap.mulLeft ℂ (U : Mat)) := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

/-- Changing the basis on the output preserves the Choi rank. -/
theorem choiRank_mul_left (K : α → Mat) (U : Matˣ) :
    choiRank (Kraus.mapLM (fun i ↦ (U : Mat) * K i)) = choiRank (Kraus.mapLM K) := by
  rw [choiRank_mapLM_eq_finrank_span, choiRank_mapLM_eq_finrank_span, span_mul_left]
  let e := LinearEquiv.ofBijective (LinearMap.mulLeft ℂ (U : Mat))
    (show Function.Bijective (fun X : Mat ↦ (U : Mat) * X) from
      ⟨fun _ _ h ↦ U.isUnit.mul_right_inj.mp h,
        fun X ↦ ⟨(↑U⁻¹ : Mat) * X, Units.mul_inv_cancel_left _ _⟩⟩)
  exact e.finrank_map_eq _

omit [Fintype α] in
/-- Changing the basis on the output conjugates a left multiplier. -/
theorem HasLeftMultiplier.mul_left [Finite α] {K : α → Mat} (h : HasLeftMultiplier K) (U : Matˣ) :
    HasLeftMultiplier (fun i ↦ (U : Mat) * K i) := by
  let := Fintype.ofFinite α
  obtain ⟨A, B, ha, hb⟩ := (hasLeftMultiplier_iff K).mp h
  refine (hasLeftMultiplier_iff _).mpr ⟨(U : Mat) * A * (↑U⁻¹ : Mat), B, ?_, fun i ↦ ?_⟩
  · intro c hc
    have he := congrArg (fun X : Mat ↦ (↑U⁻¹ : Mat) * X * (U : Mat)) hc
    apply ha c
    simpa only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
      Units.inv_mul, Matrix.mul_one, Units.inv_mul_cancel_left] using he
  · simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left, hb, Matrix.mul_sum, Matrix.mul_smul]

end MPSTensor.LayerCut
