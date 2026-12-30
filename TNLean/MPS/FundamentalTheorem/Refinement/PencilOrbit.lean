/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.PencilNormalizer
public import QICLean.Kraus.IrreducibleAction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.FinCases

/-!
# Irreducibility of a normalized Kraus pencil

For an eigenvector \(v\) of \(X\), the two vectors \(v,Jv\) span an
invariant subspace of the family \(X,JX\) when \(XJ=bJX\) and \(J^2\)
is scalar. Irreducibility therefore forces dimension at most two.
The commutant and kernel tests force the scale to be minus one.
-/

@[expose] public section

open Matrix Module

namespace MPSTensor.LayerCut

variable {ι : Type*} {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

private theorem scaled_unit {K : ι → Mat} (hK : Kraus.IsIrreducibleFamily K)
    {J : Mat} (hj : J ≠ 0) {b : ℂ} (hb : b ≠ 0) (hs : ∀ i, K i * J = b • (J * K i)) :
    IsUnit J := by
  have hinv : Matrix.IsInvariantSubmodule K J.mulVecLin.ker := by
    intro i v hv
    change J *ᵥ v = 0 at hv
    change J *ᵥ K i *ᵥ v = 0
    apply (smul_eq_zero.mp (show b • (J *ᵥ K i *ᵥ v) = 0 by
      rw [Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, ← hs, ← Matrix.mulVec_mulVec, hv,
        Matrix.mulVec_zero])).resolve_left hb
  rcases Kraus.isIrreducibleAction_of_isIrreducibleFamily K hK _ hinv with he | he
  · exact Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp he)
  · apply (hj _).elim
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [Matrix.zero_mulVec]
    exact LinearMap.mem_ker.mp (show Pi.single i 1 ∈ J.mulVecLin.ker by rw [he]; trivial)

/-- In an irreducible family there is no nonscalar common commuting matrix. -/
theorem no_commuting_matrix [NeZero D] {K : ι → Mat} (hK : Kraus.IsIrreducibleFamily K)
    {J : Mat} (hj : ∀ c : ℂ, J ≠ c • (1 : Mat)) (hc : ∀ i, K i * J = J * K i) : False := by
  obtain ⟨c, he⟩ := Module.End.exists_eigenvalue J.mulVecLin
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  have hu := scaled_unit hK (sub_ne_zero.mpr (hj c)) (one_ne_zero : (1 : ℂ) ≠ 0) fun i ↦ by
    rw [one_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hc]
  apply hv.2
  apply Matrix.mulVec_injective_of_isUnit hu
  rw [Matrix.mulVec_zero, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact sub_eq_zero.mpr hv.apply_eq_smul

private theorem dimension_le_two [NeZero D] {X J : Mat} {μ b : ℂ}
    (hK : Kraus.IsIrreducibleFamily ![X, J * X])
    (hj₂ : J ^ 2 = μ • (1 : Mat)) (he : X * J = b • (J * X)) : D ≤ 2 := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue X.mulVecLin
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hv' : X *ᵥ v = c • v := hv.apply_eq_smul
  let W := Submodule.span ℂ {v, J *ᵥ v}
  have h₀ : v ∈ W := Submodule.subset_span (by simp)
  have h₁ : J *ᵥ v ∈ W := Submodule.subset_span (by simp)
  have hX (w) (hw : w ∈ W) : X *ᵥ w ∈ W := by
    obtain ⟨a, d, rfl⟩ := Submodule.mem_span_pair.mp hw
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      he, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_smul]
    exact W.add_mem (W.smul_mem _ (W.smul_mem _ h₀))
      (W.smul_mem _ (W.smul_mem _ (W.smul_mem _ h₁)))
  have hJ (w) (hw : w ∈ W) : J *ᵥ w ∈ W := by
    obtain ⟨a, d, rfl⟩ := Submodule.mem_span_pair.mp hw
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      ← pow_two, hj₂, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact W.add_mem (W.smul_mem _ h₁) (W.smul_mem _ (W.smul_mem _ h₀))
  have hi : Matrix.IsInvariantSubmodule ![X, J * X] W := by
    intro i w hw
    fin_cases i
    · exact hX w hw
    · change (J * X) *ᵥ w ∈ W
      rw [← Matrix.mulVec_mulVec]
      exact hJ _ (hX w hw)
  rcases Kraus.isIrreducibleAction_of_isIrreducibleFamily _ hK W hi with hw | hw
  · exact (hv.2 (by simpa [hw] using h₀)).elim
  · have h := finrank_range_le_card (R := ℂ) ![v, J *ᵥ v]
    change finrank ℂ (Submodule.span ℂ (Set.range ![v, J *ᵥ v])) ≤ Fintype.card (Fin 2) at h
    have hs : Set.range ![v, J *ᵥ v] = {v, J *ᵥ v} := by
      simp [Matrix.range_cons, Set.pair_comm]
    rw [hs, show Submodule.span ℂ {v, J *ᵥ v} = _ from hw, finrank_top, finrank_pi,
      Fintype.card_fin, Fintype.card_fin] at h
    exact h

/-- The only irreducible possibility is an anticommuting pair on a
system of dimension at most two. -/
theorem pencil_orbit [NeZero D] {X J : Mat} {μ : ℂ}
    (hK : Kraus.IsIrreducibleFamily ![X, J * X]) (hx : IsUnit X)
    (hj : ∀ c : ℂ, J ≠ c • (1 : Mat)) (hj₂ : J ^ 2 = μ • (1 : Mat))
    (hr : Channel.choiRank (Kraus.mapLM ![X, J * X] ^ 2) = 2) :
    D ≤ 2 ∧ IsUnit J ∧ X * J = -(J * X) := by
  obtain ⟨b, hb, he⟩ := exists_pencil_scale hx hj hj₂ hr
  have hs (i : Fin 2) : ![X, J * X] i * J = b • (J * ![X, J * X] i) := by
    fin_cases i
    · exact he
    · change J * X * J = b • (J * (J * X))
      rw [Matrix.mul_assoc, he, Matrix.mul_smul]
  have hu := scaled_unit hK (show J ≠ 0 by simpa using hj 0) hb hs
  refine ⟨dimension_le_two hK hj₂ he, hu, ?_⟩
  have hsq : b ^ 2 = 1 := by
    apply smul_left_injective ℂ ((hu.mul hu).mul hx).ne_zero
    calc
      b ^ 2 • (J * J * X) = X * (J * J) := by
        rw [← Matrix.mul_assoc X, he, Matrix.smul_mul, Matrix.mul_assoc J X, he,
          Matrix.mul_smul, smul_smul, Matrix.mul_assoc J J, pow_two]
      _ = (1 : ℂ) • (J * J * X) := by
        rw [one_smul, ← pow_two J, hj₂, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.one_mul]
  rcases sq_eq_one_iff.mp hsq with rfl | rfl
  · exact (no_commuting_matrix hK hj (fun i ↦ by simpa using hs i)).elim
  · simpa using he

end MPSTensor.LayerCut
