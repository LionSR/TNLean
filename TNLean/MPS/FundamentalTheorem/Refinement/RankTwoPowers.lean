/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.QuadraticPencil
import TNLean.MPS.FundamentalTheorem.Refinement.KrausPencil
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.KrausMap.CompletelyPositiveClosure
import QICLean.Channel.Schwarz.Closure
import QICLean.Channel.PSDConeAutomorphism.InjectivePositiveMapRank

/-!
# Positive powers of Choi rank two

For a rank-two product with full output support both nonunitary
factors must stay on a regular pencil. In particular, a root and its
square have rank two and a nonscalar multiplier.
-/

@[expose] public section

open Matrix Channel Module

namespace MPSTensor.LayerCut

variable {α : Type*} [Fintype α] {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "End" => Module.End ℂ Mat
local notation:max "space " K:max => Submodule.span ℂ (Set.range K)

/-- On a rank-two channel with full output support, the right factor
in any nontrivial cut is itself rank two, with a nonscalar multiplier. -/
theorem right_factor_of_rank_two {F : End} {Q : α → Mat} (hF : IsChannel F)
    (hQ : IsChannel (Kraus.mapLM Q)) (hf : 1 < choiRank F) (hq : 1 < choiRank (Kraus.mapLM Q))
    (hr : choiRank (F * Kraus.mapLM Q) = 2) (hu : IsUnit ((F * Kraus.mapLM Q) 1)) :
    choiRank (Kraus.mapLM Q) = 2 ∧ HasLeftMultiplier Q := by
  have hE : IsChannel (F * Kraus.mapLM Q) := ⟨hF.cp.comp hQ.cp, hF.tp.comp hQ.tp⟩
  obtain ⟨_, K, he, _⟩ := hE.exists_kraus_map_eq_and_normalized
  rw [he] at hr hu hE
  obtain ⟨_, P, rfl, hp⟩ := hF.exists_kraus_map_eq_and_normalized
  have hm := hasLeftMultiplier_of_prod P Q hr hf hq hp he
  obtain ⟨X, J, μ, hx, _, _, _, hx'⟩ := ((rank_two_normal_form hE hr).mp hm).resolve_left
    (not_not.mpr hu)
  obtain ⟨p, _, hs⟩ := exists_left_translate P Q hr hq hp he
  have hX : X ∈ space K := by
    rw [← span_eq_of_mapLM_eq hx']
    exact Submodule.subset_span ⟨0, rfl⟩
  rw [← hs] at hX
  obtain ⟨Y, _, hY⟩ := Submodule.mem_map.mp hX
  rw [LinearMap.mulLeft_apply] at hY
  have hp' := isUnit_of_mul_isUnit_left (hY.symm ▸ hx : IsUnit (p * Y))
  constructor
  · rw [choiRank_mapLM_eq_finrank_span, ← hr, choiRank_mapLM_eq_finrank_span, ← hs]
    exact (Submodule.equivMapOfInjective _ (fun _ _ hh ↦ hp'.mul_right_inj.mp hh)
      (space Q)).finrank_eq
  · obtain ⟨U, rfl⟩ := hp'
    obtain ⟨A, ha, h⟩ := hm
    refine ⟨(↑U⁻¹ : Mat) * A * (U : Mat), ?_, fun B hb ↦ ?_⟩
    · intro c hc
      apply ha c
      have ht := congrArg (fun Z : Mat ↦ (U : Mat) * Z * (↑U⁻¹ : Mat)) hc
      simpa only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
        Units.mul_inv, Matrix.mul_one, Units.mul_inv_cancel_left] using ht
    · have ht := h ((U : Mat) * B) (by rw [← hs]; exact ⟨B, hb, rfl⟩)
      rw [← hs] at ht
      obtain ⟨C, hC, hc⟩ := Submodule.mem_map.mp ht
      rw [LinearMap.mulLeft_apply] at hc
      rwa [Matrix.mul_assoc, Matrix.mul_assoc, ← hc, Units.inv_mul_cancel_left]

private theorem nonunitary_power {F : End} (hF : IsChannel F) {p : ℕ}
    (hr : choiRank (F ^ p) = 2) (k : ℕ) (hk : 0 < k) : 1 < choiRank (F ^ k) := by
  by_contra! hle
  have h₁ : IsChannel (F ^ k) := ⟨hF.cp.pow _, hF.tp.pow _⟩
  obtain ⟨U, hu, he⟩ := (choiRank_le_one_iff h₁).mp hle
  have hi : Function.Injective F := by
    intro X Y hxy
    have heq : (F ^ k) X = (F ^ k) Y := by
      rw [← Nat.sub_add_cancel hk, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, hxy]
    rw [he, he] at heq
    have hh := congrArg (fun Z : Mat ↦ Uᴴ * Z * U) heq
    simpa only [Matrix.mul_assoc, hu, Matrix.mul_one, ← Matrix.mul_assoc Uᴴ U,
      Matrix.one_mul] using hh
  obtain ⟨V, _, hv⟩ := (choiRank_le_one_iff hF).mp
    ((choiRank_le_pow_of_injective hF.cp hi hk).trans hle)
  have hpow (m : ℕ) (X : Mat) : (F ^ m) X = V ^ m * X * (V ^ m)ᴴ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, hv, ih, pow_succ' V, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
  have hh : choiRank (F ^ p) ≤ 1 := choiRank_le_of_hasKrausCard
    ⟨fun _ : Fin 1 ↦ V ^ p, fun X ↦ by simpa using hpow p X⟩
  exact absurd (hr ▸ hh : 2 ≤ 1) (by decide)

/-- A full-output power of rank two forces all the earlier positive
powers to have exactly that rank and a nonscalar multiplier. -/
theorem rank_two_initial_power {F : End} (hF : IsChannel F) {p k : ℕ}
    (hr : choiRank (F ^ p) = 2) (hu : IsUnit ((F ^ p) 1))
    (hk : 0 < k) (hlt : k < p) {K : α → Mat} (he : Kraus.mapLM K = F ^ k) :
    choiRank (Kraus.mapLM K) = 2 ∧ HasLeftMultiplier K := by
  have hc (m : ℕ) : IsChannel (F ^ m) := ⟨hF.cp.pow _, hF.tp.pow _⟩
  have hprod : F ^ (p - k) * Kraus.mapLM K = F ^ p := by
    rw [he, ← pow_add, Nat.sub_add_cancel hlt.le]
  exact right_factor_of_rank_two (hc (p - k)) (by rw [he]; exact hc k)
    (nonunitary_power hF hr _ (Nat.sub_pos_of_lt hlt))
    (by rw [he]; exact nonunitary_power hF hr k hk) (by rwa [hprod]) (by rwa [hprod])

/-- **Root pencil.** A nontrivial root of a rank-two channel with
full output support has a square-scalar pair, and its square still has
rank two. -/
theorem rank_two_root_pair {F : End} (hF : IsChannel F) {p : ℕ} (hp : 1 < p)
    (hr : choiRank (F ^ p) = 2) (hu : IsUnit ((F ^ p) 1)) :
    choiRank (F ^ 2) = 2 ∧ ∃ (X J : Mat) (μ : ℂ), IsUnit X ∧
      (∀ c : ℂ, J ≠ c • (1 : Mat)) ∧ J ^ 2 = μ • (1 : Mat) ∧ ‖μ‖ ≤ 1 ∧
      Kraus.mapLM ![X, J * X] = F := by
  constructor
  · rcases eq_or_lt_of_le (show 2 ≤ p from hp) with rfl | hl
    · exact hr
    obtain ⟨_, K, he, _⟩ := (show IsChannel (F ^ 2) from ⟨hF.cp.pow _, hF.tp.pow _⟩)
      |>.exists_kraus_map_eq_and_normalized
    exact he.symm ▸ (rank_two_initial_power hF hr hu (by decide) hl he.symm).1
  · have hu' : IsUnit (F 1) := by
      rw [← Nat.sub_add_cancel (show 1 ≤ p by omega), pow_succ', mul_apply_eq_comp] at hu
      exact isUnit_output_of_apply hF hu
    obtain ⟨_, K, he, _⟩ := hF.exists_kraus_map_eq_and_normalized
    obtain ⟨hr', hm⟩ := rank_two_initial_power hF hr hu (by decide) hp
      (show Kraus.mapLM K = F ^ 1 by rw [he, pow_one])
    rw [he] at hu' hF ⊢
    exact ((rank_two_normal_form hF hr').mp hm).resolve_left (not_not.mpr hu')

end MPSTensor.LayerCut
