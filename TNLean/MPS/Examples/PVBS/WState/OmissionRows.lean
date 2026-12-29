/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.UniformProfile
public import TNLean.MPS.Examples.PVBS.WState.PairRestriction
public import TNLean.MPS.ParentHamiltonian.Interaction.RingOmissionCounts

/-!
# A positive pair function for uniform window rewards

Given two particles at different sites, a translate missing both pays
the local vacuum reward. A translate seeing just one averages the test
function over its possible new positions. Translates seeing both give
zero. This project lemma works for arbitrary positive pair profiles.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

variable {x y : Fin N} {w c : ℝ} {f : Fin N → Fin N → ℝ}

private def pairTest (f : Fin N → Fin N → ℝ) (σ : Fin N → Fin 2) : ℝ :=
  if weight σ = 2 then pairAmplitude f σ else 1

omit [NeZero N] in
private theorem pairTest_pairConfig (hf : ∀ i j, f i j = f j i) (h : x ≠ y) :
    pairTest f (pairConfig x y) = f x y := by
  have he : weight (pairConfig x y) = 2 := by
    change (occupied _).card = 2
    rw [occupied_pairConfig, card_pair h]
  rw [pairTest, ite_eq_left he, pairAmplitude_pairConfig hf, ite_eq_right h]

local notation "R" => layerReward (Fin L) (singleProfile w)

private theorem truncateReward_single : truncateReward R = R := by
  ext σ τ
  simp only [truncateReward, Matrix.of_apply]
  split
  · rfl
  simp [layerReward, singleProfile, show weight σ ≠ 0 by omega, show weight σ ≠ 1 by omega]

omit [NeZero N] in
private theorem placeAlong_single_pair (e : Fin L ↪ Fin N)
    (hf : ∀ i j, f i j = f j i) (hx : x ∈ univ.map e) (hy : y ∉ univ.map e) :
    ((placeAlong (X := fun _ ↦ Fin 2) e R *ᵥ fun σ ↦ (pairTest f σ : ℂ))
      (pairConfig x y)).re = (L : ℝ)⁻¹ * ∑ i, f (e i) y := by
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  have hy' : y ∈ (univ.map e)ᶜ := mem_compl.mpr hy
  rw [← truncateReward_single, placeAlong_pairConfig_one (layerReward_weight _) i hy',
    Complex.re_sum, Finset.mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hj : e j ≠ y := fun he ↦ hy (mem_map.mpr ⟨j, mem_univ _, he⟩)
  simp [pairTest_pairConfig hf hj, siteMatrix, layerReward, weight_singleDown, singleProfile]

/-- Total contribution from windows seeing the particle at `x` and
missing the one at `y`. -/
def pairAverage (hL : L ≤ N) (f : Fin N → Fin N → ℝ) (x y : Fin N) : ℝ :=
  ∑ a ∈ missingStarts hL y \ missingStarts hL x, (L : ℝ)⁻¹ * ∑ i, f (ringWindow hL a i) y

private theorem pairTest_row (hL : L ≤ N) (hf : ∀ i j, f i j = f j i) (h : x ≠ y) :
    (((Interaction.translationInvariant N R).hamiltonian *ᵥ fun σ ↦ (pairTest f σ : ℂ))
      (pairConfig x y)).re =
        jointlyMissed hL x y * (w * f x y) + pairAverage hL f x y + pairAverage hL f y x := by
  have hs (s : Finset (Fin N)) (g : Fin N → ℝ) :
      ∑ a ∈ s, g a = ∑ a, if a ∈ s then g a else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have hv : jointlyMissed hL x y * (w * f x y) =
      ∑ a ∈ missingStarts hL y ∩ missingStarts hL x, w * f x y := by
    rw [sum_const, nsmul_eq_mul, jointlyMissed]
  rw [Interaction.hamiltonian_translationInvariant_of_le _ hL, sum_mulVec, Finset.sum_apply,
    Complex.re_sum, hv, pairAverage, pairAverage, hs (missingStarts hL y ∩ _),
    hs (missingStarts hL y \ _),
    hs (missingStarts hL x \ _), ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [mem_inter, mem_missingStarts, mem_separatingStarts]
  by_cases hx : x ∈ windowSites hL a <;> by_cases hy : y ∈ windowSites hL a <;>
    simp only [hx, hy, not_true_eq_false, not_false_eq_true, and_self, and_false,
      false_and, ↓reduceIte, zero_add, add_zero]
  · obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := mem_map.mp hy
    rw [← truncateReward_single, placeAlong_pairConfig_two _ _ (ne_of_apply_ne _ h),
      Complex.zero_re]
  · exact placeAlong_single_pair _ hf hx hy
  · rw [pairConfig_comm]
    exact placeAlong_single_pair _ hf hy hx
  rw [placeAlong_vacuum (layerReward_weight _)
    (pairConfig_restrict_zero (mem_compl.mpr hx) (mem_compl.mpr hy)), pairTest_pairConfig hf h]
  simp [layerReward, singleProfile, (weight_eq_zero_iff _).mpr rfl]

/-- A positive pair profile gives a matrix bound by a pointwise
inequality on distinct sites. -/
theorem numberSector_single_pair_le (hL : L ≤ N) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ i j, f i j = f j i) (hp : ∀ i j, i ≠ j → 0 < f i j)
    (hu : ∀ i j, i ≠ j → jointlyMissed hL i j * (w * f i j) +
        pairAverage hL f i j + pairAverage hL f j i ≤ c * f i j) :
    numberSector (Interaction.translationInvariant N R).hamiltonian 2 ≤
      c • (1 : Matrix _ _ ℂ) := by
  refine numberSector_layerReward_le_of_test hL (singleProfile_mem hw) (f := pairTest f)
    (fun σ ↦ ?_) (fun σ hσ ↦ ?_)
  · by_cases h : weight σ = 2
    · obtain ⟨i, j, hij, rfl⟩ := exists_pairConfig h
      rw [pairTest_pairConfig hf hij]
      exact hp i j hij
    simp [pairTest, h]
  obtain ⟨i, j, hij, rfl⟩ := exists_pairConfig hσ
  rw [pairTest_row hL hf hij, pairTest_pairConfig hf hij]
  exact hu i j hij

end MPSTensor.WState
