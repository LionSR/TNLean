/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.MultiplierPair
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Channel.KrausMap.KrausMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Quadratic Kraus pencils

For full output support, a divisible rank-two channel necessarily has
an invertible linear combination of its letters. Taking any such matrix
as base point, the ratio to an independent letter satisfies a quadratic
equation. Conversely, a quadratic ratio is a nonscalar multiplier.
-/

@[expose] public section

open Matrix Channel Module

namespace MPSTensor.LayerCut

variable {α : Type*} [Fintype α] {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "End" => Module.End ℂ Mat
local notation:max "space " K:max => Submodule.span ℂ (Set.range K)

private theorem quadratic_of_basis {S : Submodule ℂ Mat} {X A : Mat}
    (hx : IsUnit X) (he : S = Submodule.span ℂ {X, A * X}) (h : ∀ Y ∈ S, A * Y ∈ S) :
    A ^ 2 ∈ Submodule.span ℂ {(1 : Mat), A} := by
  have hm := h (A * X) (by rw [he]; exact Submodule.subset_span (by simp))
  rw [he, Submodule.mem_span_pair] at hm
  obtain ⟨a, b, hab⟩ := hm
  refine Submodule.mem_span_pair.mpr ⟨a, b, hx.mul_left_inj.mp ?_⟩
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, pow_two,
    Matrix.mul_assoc, hab]

private theorem multiplier_of_quadratic {S : Submodule ℂ Mat} {X A : Mat}
    (he : S = Submodule.span ℂ {X, A * X}) (hq : A ^ 2 ∈ Submodule.span ℂ {(1 : Mat), A}) :
    ∀ Y ∈ S, A * Y ∈ S := by
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hq
  rw [he]
  have hx : A * X ∈ Submodule.span ℂ {X, A * X} := Submodule.subset_span (by simp)
  have hh : A * (A * X) ∈ Submodule.span ℂ {X, A * X} := by
    rw [← Matrix.mul_assoc, ← pow_two, ← hab, Matrix.add_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.one_mul]
    exact Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩
  intro Y hy
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hy
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hh)

private theorem output_zero_iff (K : α → Mat) (A : Mat) :
    A * Kraus.mapLM K 1 = 0 ↔ ∀ X ∈ space K, A * X = 0 := by
  simp only [Kraus.mapLM_apply, Kraus.map_apply, Matrix.mul_one, Matrix.mul_sum]
  constructor
  · intro he
    have hz : ∀ i, A * K i = 0 := by
      apply Matrix.eq_zero_of_sum_mul_conjTranspose_eq_zero (fun i ↦ A * K i)
      simpa only [Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        Matrix.zero_mul] using congrArg (fun X : Mat ↦ X * Aᴴ) he
    intro X hx
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
    simp only [Matrix.mul_sum, Matrix.mul_smul, hz, smul_zero, Finset.sum_const_zero]
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    rw [← Matrix.mul_assoc, h _ (Submodule.subset_span (Set.mem_range_self i)), Matrix.zero_mul]

/-- Full output support is equivalent to a trivial left annihilator. -/
theorem isUnit_output_iff (K : α → Mat) :
    IsUnit (Kraus.mapLM K 1) ↔ ∀ A : Mat, (∀ X ∈ space K, A * X = 0) → A = 0 := by
  constructor
  · intro hu A ha
    apply hu.mul_left_inj.mp
    rw [Matrix.zero_mul]
    exact (output_zero_iff K A).mpr ha
  · intro h
    have hi : Function.Injective (LinearMap.mulRight ℂ (Kraus.mapLM K 1)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun A ha ↦ h A ((output_zero_iff K A).mp ha)
    obtain ⟨A, ha⟩ := LinearMap.injective_iff_surjective.mp hi 1
    apply isUnit_of_mul_isUnit_right (x := A)
    rw [LinearMap.mulRight_apply] at ha
    rw [ha]
    exact isUnit_one

/-- An invertible output on any input implies full output support. -/
theorem isUnit_output_of_apply {E : End} (hE : IsChannel E) {Y : Mat}
    (hu : IsUnit (E Y)) : IsUnit (E 1) := by
  obtain ⟨_, K, rfl, _⟩ := hE.exists_kraus_map_eq_and_normalized
  apply (isUnit_output_iff K).mpr
  intro A ha
  apply hu.mul_left_inj.mp
  rw [Matrix.zero_mul, Kraus.mapLM_apply, Kraus.map_apply, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ha _ (Submodule.subset_span (Set.mem_range_self i)),
    Matrix.zero_mul, Matrix.zero_mul]

/-- Missing output support provides a left annihilator of the Kraus space. -/
theorem hasLeftMultiplier_of_singular_output {K : α → Mat}
    (hr : 0 < choiRank (Kraus.mapLM K)) (h : ¬IsUnit (Kraus.mapLM K 1)) :
    HasLeftMultiplier K := by
  rw [isUnit_output_iff] at h
  push Not at h
  obtain ⟨A, hz, ha'⟩ := h
  refine ⟨A, ?_, fun X hx ↦ by rw [hz X hx]; exact Submodule.zero_mem _⟩
  intro c hc
  rw [choiRank_mapLM_eq_finrank_span] at hr
  obtain ⟨X, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show space K ≠ ⊥ by intro he; rw [he, finrank_bot] at hr; exact lt_irrefl _ hr)
  have he := hz X hx
  rw [hc, Matrix.smul_mul, Matrix.one_mul] at he
  exact ha' (by rw [hc, (smul_eq_zero.mp he).resolve_right hx', zero_smul])

omit [Fintype α] in
/-- **Test in any regular basis.** Given independent letters \(X,Y\)
with \(X\) invertible, take \(A=Y X^{-1}\). A quadratic equation
for \(A\) decides divisibility. -/
theorem hasLeftMultiplier_iff_quadratic {K : α → Mat} {X A : Mat} (hx : IsUnit X)
    (ha : ∀ c : ℂ, A ≠ c • (1 : Mat)) (he : space K = Submodule.span ℂ {X, A * X}) :
    HasLeftMultiplier K ↔ A ^ 2 ∈ Submodule.span ℂ {(1 : Mat), A} := by
  constructor
  · rintro ⟨B, hb, h⟩
    have hm := h X (by rw [he]; exact Submodule.subset_span (by simp))
    rw [he, Submodule.mem_span_pair] at hm
    obtain ⟨a, b, hab⟩ := hm
    have hB : a • (1 : Mat) + b • A = B := by
      apply hx.mul_left_inj.mp
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hab]
    have hn : b ≠ 0 := fun h0 ↦ hb a (by rw [← hB, h0, zero_smul, add_zero])
    apply quadratic_of_basis hx he
    intro Y hy
    have hv := (space K).sub_mem (h Y hy) ((space K).smul_mem a hy)
    rw [← hB, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      add_sub_cancel_left] at hv
    simpa only [inv_smul_smul₀ hn] using (space K).smul_mem b⁻¹ hv
  · exact fun hq ↦ ⟨A, ha, multiplier_of_quadratic he hq⟩

/-- **Structure of divisible rank-two channels.** Either the output
support is proper, or an actual two-letter Kraus representation has an
invertible first letter and a ratio whose square is scalar. -/
theorem rank_two_normal_form {K : α → Mat} (hK : IsChannel (Kraus.mapLM K))
    (hr : choiRank (Kraus.mapLM K) = 2) :
    HasLeftMultiplier K ↔ ¬IsUnit (Kraus.mapLM K 1) ∨
      ∃ (X J : Mat) (μ : ℂ), IsUnit X ∧ (∀ c : ℂ, J ≠ c • (1 : Mat)) ∧
        J ^ 2 = μ • (1 : Mat) ∧ ‖μ‖ ≤ 1 ∧ Kraus.mapLM ![X, J * X] = Kraus.mapLM K := by
  constructor
  · intro h
    by_cases hu : IsUnit (Kraus.mapLM K 1)
    · right
      have hc := hasKrausCard_choiRank_of_cp hK.cp
      rw [hr] at hc
      obtain ⟨P, hp⟩ := hc
      have he : Kraus.mapLM P = Kraus.mapLM K := LinearMap.ext fun X ↦ (hp X).symm
      rw [← he] at hK hu ⊢
      exact exists_square_scalar_pair hK hu ((hasLeftMultiplier_congr he).mpr h)
    · exact Or.inl hu
  · rintro (h | ⟨X, J, μ, hx, hj, hq, _, he⟩)
    · exact hasLeftMultiplier_of_singular_output (by rw [hr]; decide) h
    · have hs : space K = Submodule.span ℂ {X, J * X} := by
        rw [← span_eq_of_mapLM_eq he]
        simp [Matrix.range_cons, Set.pair_comm]
      apply (hasLeftMultiplier_iff_quadratic hx hj hs).mpr
      rw [hq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

end MPSTensor.LayerCut
