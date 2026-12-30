/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.KrausStabilizer
import TNLean.MPS.FundamentalTheorem.Refinement.KrausMetric
import TNLean.MPS.FundamentalTheorem.Refinement.KrausNormalization
import TNLean.MPS.Tensor.Physical.PhysicalRotation
import TNLean.MPS.Tensor.Physical.PhysicalIndexMixing
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Kraus.Wielandt.KrausRectangularComposition
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Extracting rank-two channel factors

A nonscalar left multiplier gives a factorization with a rank-two first
step and a second step of unchanged Choi rank. The second step again
has a nonscalar left multiplier, so the procedure can be iterated without
bound. There is no assumption on the initial rank.

## References

* M. M. Wolf, J. I. Cirac, *Dividing quantum channels*,
  arXiv:math-ph/0611057, Section IV.
* F. vom Ende, *A sufficient criterion for divisibility of quantum channels*,
  arXiv:2407.17103, Section III, for a test with prescribed right factors.
-/

@[expose] public section

open Matrix Finset Channel

namespace MPSTensor.LayerCut

variable {α : Type*} [Fintype α] {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "End" => Module.End ℂ Mat
local notation:max "space " K:max => Submodule.span ℂ (Set.range K)

private theorem span_rotate (K : α → Mat) [DecidableEq α] (R : (Matrix α α ℂ)ˣ) :
    space (rotatePhysical (R : Matrix α α ℂ) K) = space K := by
  have h (H : α → Mat) (B : Matrix α α ℂ) : space (rotatePhysical B H) ≤ space H := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  refine le_antisymm (h _ _) ?_
  simpa only [rotatePhysical_rotatePhysical, Units.inv_mul, rotatePhysical_one] using
    h (rotatePhysical (R : Matrix α α ℂ) K) (↑R⁻¹ : Matrix α α ℂ)

private theorem exists_split {K : α → Mat} (h : HasLeftMultiplier K) :
    ∃ (A : Mat) (L : α → Mat), (∀ c : ℂ, A ≠ c • (1 : Mat)) ∧ space L = space K ∧
      Kraus.mapLM ![1, A] * Kraus.mapLM L = Kraus.mapLM K := by
  classical
  obtain ⟨A, B, ha, hb⟩ := (hasLeftMultiplier_iff K).mp h
  obtain ⟨s, R, hs, hV⟩ := exists_isometric_step B
  let M := (R : Matrix α α ℂ)
  let V := Matrix.fromRows M ((s : ℂ) • (M * B))
  let L := rotatePhysical M K
  let T : Fin 2 → Mat := ![1, (s : ℂ) • A]
  have hl (i : α) : rotatePhysical V K (.inl i) = T 0 * L i := by
    simp [V, T, L]
  have hr (i : α) : rotatePhysical V K (.inr i) = T 1 * L i := by
    have he : rotatePhysical V K (.inr i) = (s : ℂ) • rotatePhysical (M * B) K i := by
      simp [V, Finset.smul_sum, smul_smul]
    rw [he, ← rotatePhysical_rotatePhysical]
    simp only [T, L, rotatePhysical_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul, hb]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
  refine ⟨(s : ℂ) • A, L, fun c hc ↦ ?_, span_rotate K R, ?_⟩
  · apply ha ((s : ℂ)⁻¹ * c)
    rw [← smul_smul, ← hc, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hs.ne')]
  · change Kraus.mapLM T * Kraus.mapLM L = _
    have he : Kraus.mapLM (rotatePhysical V K) = Kraus.mapLM K :=
      transferMap_kraus_isometry K V hV
    refine Eq.trans ?_ he
    rw [Module.End.mul_eq_comp, Kraus.mapLM_comp]
    ext X : 1
    simp only [Kraus.mapLM_apply, Kraus.map_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fintype.sum_sum_type, hl, hr]

private theorem rank_two {A : Mat} (ha : ∀ c : ℂ, A ≠ c • (1 : Mat)) (U : Matˣ) :
    choiRank (Kraus.mapLM (fun i ↦ (![1, A] : Fin 2 → Mat) i * (U : Mat))) = 2 := by
  let : Nontrivial Mat := ⟨A, 0, by simpa using ha 0⟩
  have hi : LinearIndependent ℂ ![(U : Mat), A * (U : Mat)] := by
    refine (LinearIndependent.pair_iff' U.ne_zero).mpr fun c hc ↦ ha c ?_
    apply U.isUnit.mul_left_inj.mp
    rw [Matrix.smul_mul, Matrix.one_mul, hc]
  have he : (fun i ↦ (![1, A] : Fin 2 → Mat) i * (U : Mat)) = ![(U : Mat), A * (U : Mat)] := by
    funext i
    fin_cases i <;> simp
  rw [he, choiRank_mapLM_eq_finrank_span, finrank_span_eq_card hi, Fintype.card_fin]

/-- A rank-two channel can be factored out while retaining both
the Choi rank and a nonscalar multiplier on the remaining channel. -/
theorem HasLeftMultiplier.step {K : α → Mat} (h : HasLeftMultiplier K)
    (hK : IsChannel (Kraus.mapLM K)) :
    ∃ (F : End) (H : α → Mat), IsChannel F ∧ choiRank F = 2 ∧
      IsChannel (Kraus.mapLM H) ∧ HasLeftMultiplier H ∧
      choiRank (Kraus.mapLM H) = choiRank (Kraus.mapLM K) ∧
      F * Kraus.mapLM H = Kraus.mapLM K := by
  obtain ⟨A, L, ha, hl, he⟩ := exists_split h
  obtain ⟨U, hf, hh, hp⟩ := normalize_pair ![1, A] L (fun v hv ↦ by simpa using hv 0) hK he
  have hL : HasLeftMultiplier L := by unfold HasLeftMultiplier; rw [hl]; exact h
  refine ⟨_, _, hf, rank_two ha U, hh, hL.mul_left U⁻¹, ?_, hp⟩
  rw [choiRank_mul_left L U⁻¹, choiRank_mapLM_eq_finrank_span,
    choiRank_mapLM_eq_finrank_span, hl]

/-- **Arbitrarily long factorization.** Any prescribed number of rank-two
steps may precede a final step of the original rank. -/
theorem HasLeftMultiplier.chain {K : α → Mat} (h : HasLeftMultiplier K)
    (hK : IsChannel (Kraus.mapLM K)) (n : ℕ) :
    ∃ l : List End, l.prod = Kraus.mapLM K ∧ (∀ F ∈ l, IsChannel F) ∧
      l.map Channel.choiRank = List.replicate n 2 ++ [Channel.choiRank (Kraus.mapLM K)] := by
  induction n generalizing K with
  | zero => exact ⟨[_], by simp, by simpa using hK, rfl⟩
  | succ n ih =>
    obtain ⟨F, H, hf, hr, hh, hm, hc, he⟩ := h.step hK
    obtain ⟨l, hl, hchan, hrank⟩ := ih hm hh
    refine ⟨F :: l, by rw [List.prod_cons, hl, he], ?_, ?_⟩
    · intro G hG
      rcases List.mem_cons.mp hG with rfl | hG
      · exact hf
      · exact hchan G hG
    · rw [List.map_cons, hr, hrank, hc, List.replicate_succ, List.cons_append]

end MPSTensor.LayerCut
