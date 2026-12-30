/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.MultiplierStep
public import TNLean.MPS.FundamentalTheorem.Refinement.GridLengths
import TNLean.MPS.FundamentalTheorem.Refinement.KrausPencil
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.KrausMap.KrausRepresentation

/-!
# Divisibility of channels of Choi rank two

Two nonunitary channel factors exist exactly when the Kraus span
admits a nonscalar left multiplier. In that case arbitrarily long
chains of rank-two channels exist. This concerns unrestricted
factorizations on a fixed system. No equality between steps is required.

## References

* M. M. Wolf, J. I. Cirac, *Dividing quantum channels*,
  arXiv:math-ph/0611057, Sections IV and V.
* F. vom Ende, *A sufficient criterion for divisibility of quantum channels*,
  arXiv:2407.17103, Section III.
-/

@[expose] public section

open Matrix Channel

namespace MPSTensor.LayerCut

variable {α : Type*} [Fintype α] {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "End" => Module.End ℂ Mat
local notation:max "space " K:max => Submodule.span ℂ (Set.range K)

/-- A channel of Choi rank at most one is conjugation by a unitary.
Conversely, such a conjugation has a single Kraus operator. -/
theorem choiRank_le_one_iff {E : End} (hE : IsChannel E) :
    choiRank E ≤ 1 ↔ ∃ U : Mat, Uᴴ * U = 1 ∧ ∀ X, E X = U * X * Uᴴ := by
  constructor
  · intro h
    obtain ⟨K, hk⟩ := hasKrausCard_mono (hasKrausCard_choiRank_of_cp hE.cp) h
    refine ⟨K 0, ?_, fun X ↦ by simpa using hk X⟩
    simpa using kraus_sum_conjTranspose_mul_of_tp K E hk hE.tp
  · rintro ⟨U, _, h⟩
    exact choiRank_le_of_hasKrausCard ⟨fun _ : Fin 1 ↦ U, fun X ↦ by simpa using h X⟩

/-- **Rank-two dichotomy, linear test.** A channel of Choi rank two
admits two nonunitary channel factors on the same system exactly when
a nonscalar matrix preserves its Kraus span by left multiplication. -/
theorem rank_two_divisible_iff {K : α → Mat} (hK : IsChannel (Kraus.mapLM K))
    (hr : choiRank (Kraus.mapLM K) = 2) :
    (∃ F G : End, IsChannel F ∧ IsChannel G ∧ 1 < choiRank F ∧ 1 < choiRank G ∧
      F * G = Kraus.mapLM K) ↔ HasLeftMultiplier K := by
  constructor
  · rintro ⟨F, G, hf, hg, hf', hg', he⟩
    obtain ⟨_, P, rfl, hp⟩ := hf.exists_kraus_map_eq_and_normalized
    obtain ⟨_, Q, rfl, _⟩ := hg.exists_kraus_map_eq_and_normalized
    exact hasLeftMultiplier_of_prod P Q hr hf' hg' hp he
  · intro h
    obtain ⟨F, H, hf, hf', hh, _, hh', he⟩ := h.step hK
    exact ⟨F, _, hf, hh, by rw [hf']; decide, by rw [hh', hr]; decide, he⟩

/-- **Rank-two dichotomy, length.** As soon as a single nontrivial
cut exists, every positive length occurs with all Choi ranks two. -/
theorem rank_two_chain_of_cut {E F G : End} (hE : IsChannel E) (hr : choiRank E = 2)
    (hF : IsChannel F) (hG : IsChannel G) (hf : 1 < choiRank F) (hg : 1 < choiRank G)
    (he : F * G = E) (n : ℕ) :
    ∃ l : List End, l.prod = E ∧ (∀ H ∈ l, IsChannel H) ∧
      l.map Channel.choiRank = List.replicate (n + 1) 2 := by
  obtain ⟨_, K, rfl, _⟩ := hE.exists_kraus_map_eq_and_normalized
  have h := (rank_two_divisible_iff hE hr).mp ⟨F, G, hF, hG, hf, hg, he⟩
  simpa only [hr, List.replicate_succ', List.replicate_one] using h.chain hE n

/-- The finite factorization length of a product grid excludes
nonscalar left multipliers, even at large Choi rank. -/
theorem HasProductGrid.not_hasLeftMultiplier {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : α → Mat} (h : HasProductGrid ι (Kraus.mapLM K)) (hK : IsChannel (Kraus.mapLM K)) :
    ¬HasLeftMultiplier K := by
  intro hm
  obtain ⟨F, H, hf, hf', hh, _, hh', he⟩ := hm.step hK
  have hg := h
  rw [← he] at hg
  have hr := hg.choiRank_mul hf.cp hh.cp
  rw [hf', hh', h.choiRank, two_mul] at hr
  exact (Nat.ne_of_gt (Nat.lt_add_of_pos_right (by positivity))) hr

end MPSTensor.LayerCut
