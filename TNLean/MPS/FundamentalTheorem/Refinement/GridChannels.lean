/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.GridLengths
import TNLean.MPS.FundamentalTheorem.Refinement.KrausNormalization
import QICLean.Channel.KrausMap.KrausMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Realizing every admissible rank profile by quantum channels

Each ordered partition of a product grid gives a chain of channels.
The one-step normalization uses the positive square root of the
Kraus Gram sum. Its invertibility follows from the invertibility of
the sum of the letters.

## References

* M. M. Wolf, J. I. Cirac, *Dividing quantum channels*,
  arXiv:math-ph/0611057, Section IV.
-/

@[expose] public section

open Matrix Finset Channel

namespace MPSTensor.LayerCut

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "End" => Module.End ℂ Mat

/-- **Every cut has a trace-preserving realization.** The two channel
factors live on the original virtual space. -/
theorem HasProductGrid.channel_factors {E : End} (h : HasProductGrid ι E)
    (hE : IsChannel E) (A : Finset ι) :
    ∃ F G : End, IsChannel F ∧ IsChannel G ∧ F * G = E ∧
      HasProductGrid (↥A) F ∧ HasProductGrid (↥Aᶜ) G := by
  obtain ⟨P, Q, z, hz, he⟩ := h
  let f := fun x (i : A) ↦ z x i.val
  let g := fun x (i : ↥Aᶜ) ↦ z x i.val
  obtain ⟨U, hU⟩ := exists_isTP_mul (gridTensor (P : Mat) 1 f) (by
    intro v hv
    have hu : IsUnit (∑ i, gridTensor (P : Mat) 1 f i) := by
      rw [sum_gridTensor, Matrix.mul_one]
      exact P.isUnit
    apply Matrix.mulVec_injective_iff_isUnit.mpr hu
    rw [Matrix.mulVec_zero, Matrix.sum_mulVec]
    exact sum_eq_zero fun i _ ↦ hv i)
  let F := Kraus.mapLM (gridTensor (P : Mat) (U : Mat) f)
  let G := Kraus.mapLM (gridTensor (↑U⁻¹ : Mat) (Q : Mat) g)
  have hF : IsChannel F := by
    apply Kraus.isChannel_mapLM
    convert hU using 1
    ext i : 1
    simp [gridTensor]
  obtain ⟨_, hg, hfg⟩ := (gridTensor_factors_iff P Q hz F G).mpr ⟨A, U, rfl, rfl⟩
  have hp : F * G = E := hfg.trans he.symm
  exact ⟨F, G, hF, isChannel_right_of_product hE hF hg hp, hp,
    ⟨P, U, f, hz.restrict A, rfl⟩, ⟨U⁻¹, Q, g, hz.restrict Aᶜ, rfl⟩⟩

/-- **Exact rank profiles for arbitrary channel decompositions.** Every
nonempty list of positive integers with product \(2^k\) occurs, in the
prescribed order. This includes arbitrary insertions of rank-one steps. -/
theorem HasProductGrid.rank_profile_iff {E : End} (h : HasProductGrid ι E) (hE : IsChannel E)
    (r : List ℕ) (hr : r ≠ []) :
    (∃ l : List End, l.prod = E ∧ (∀ F ∈ l, IsChannel F) ∧ l.map Channel.choiRank = r) ↔
      r.prod = 2 ^ Fintype.card ι := by
  constructor
  · rintro ⟨l, rfl, hl, rfl⟩
    exact h.choiRank_product l (fun F hf ↦ (hl F hf).cp)
  · intro hp
    induction r generalizing E ι with
    | nil => exact (hr rfl).elim
    | cons a r ih =>
      by_cases hn : r = []
      · subst r
        exact ⟨[E], by simp, by simpa using hE, by simpa [h.choiRank] using hp.symm⟩
      rw [List.prod_cons] at hp
      obtain ⟨n, hle, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show a ∣ 2 ^ Fintype.card ι from ⟨_, hp.symm⟩)
      obtain ⟨A, _, ha⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (by simpa using hle)
      obtain ⟨F, G, hf, hg, he, hF, hG⟩ := h.channel_factors hE A
      have ht : r.prod = 2 ^ Fintype.card (↥Aᶜ) := by
        apply mul_left_cancel₀ (by positivity : (2 : ℕ) ^ n ≠ 0)
        rw [hp, ← pow_add, ← ha, Fintype.card_coe, card_add_card_compl]
      obtain ⟨l, hl, hc, hm⟩ := ih hG hg hn ht
      refine ⟨F :: l, by rw [List.prod_cons, hl, he], ?_, ?_⟩
      · intro H hH
        rcases List.mem_cons.mp hH with rfl | hH
        · exact hf
        · exact hc H hH
      · rw [List.map_cons, hF.choiRank, Fintype.card_coe, ha, hm]

/-- A nonempty grid admits a decomposition into exactly one rank-two
quantum channel per qubit, attaining the length bound. -/
theorem HasProductGrid.rank_two_chain [Nonempty ι] {E : End} (h : HasProductGrid ι E)
    (hE : IsChannel E) :
    ∃ l : List End, l.prod = E ∧ (∀ F ∈ l, IsChannel F) ∧
      l.map Channel.choiRank = List.replicate (Fintype.card ι) 2 := by
  rw [h.rank_profile_iff hE _ (by simp [Fintype.card_pos.ne']), List.prod_replicate]

end MPSTensor.LayerCut
