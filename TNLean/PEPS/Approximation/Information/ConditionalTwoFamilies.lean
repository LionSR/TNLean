/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Entropy.Filter.PlaneMarginalTails
public import QICLean.ManyBody.Entropy.RegionEntropyInequalities
public import QICLean.ManyBody.Entropy.RegionEntropy
public import QICLean.ManyBody.Entropy.Filter.Optimizer
public import TNLean.PEPS.AreaLaw.Collar.Scales.Exponents
public import QICLean.ManyBody.Entropy.Template.TwoFamilies
public import QICLean.ManyBody.Entropy.ConditionalTwoFamilies
public import QICLean.ManyBody.Entropy.MovementEtaRegional
public import QICLean.ManyBody.Entropy.RegionStrongSubadditivity

/-!
# Labelled conditional two-family entropy estimates

The existing ordered two-family partition supplies both induced family orders.
The second exterior is the complement of the region and original conditioner,
as in the source's forbidden-color-one convention. A finite-domain corollary is
stated directly with the four already-defined regional entropies. No new state,
partition, or conditional-information definition is introduced here.

This is the entropy step in the proof of OpenAI's PEPS cell-information lemma,
September 24, 2026, Lemma 3.2, `eq:info-tile-cost`. Its counting form charges each
remainder site `2 log q` and each piece the common tile cost `C₂`; with no pieces
it is the small-cell bound `I(G : C | B) ≤ 2 |G| log q`. It does not prove the
cell's geometric decomposition or its polylogarithmic counting estimate. These
proofs are independently written; no upstream Lean proof text is reused.

Source: *Polynomial PEPS approximation of gapped square-grid ground states*,
proof of Lemma 3.2 (`lem:cell-cmi`), `02-information.tex`, lines 197–222 and
310–311, revision `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

open ManyBody (OrderedTwoFamilyPartition)

open scoped BigOperators

namespace ManyBody.OrderedTwoFamilyPartition

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Finset V}

/-- The conditional two-family bound for the existing globally ordered labelled
partition. The two whole-union estimates use the original and opposite exteriors. -/
theorem conditionalMutualInformation_le_sum
    (P : OrderedTwoFamilyPartition G)
    (β : V → Type*) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
    (ψ : EuclideanSpace ℂ ((v : V) → β v)) (hψ : ‖ψ‖ = 1)
    (B C : Finset V) (hGB : Disjoint G B) (hGC : Disjoint G C) (hBC : Disjoint B C)
    (ε : Fin P.pieceCount → ℝ)
    (h₀ : ∀ i, P.family i = 0 → ManyBody.regionMutualInformation ψ (P.piece i)
      (C ∪ B ∪ P.earlierSameFamily i) ≤ ε i)
    (h₁ : ∀ i, P.family i = 1 → ManyBody.regionMutualInformation ψ (P.piece i)
      ((G ∪ B)ᶜ ∪ P.earlierSameFamily i) ≤ ε i) :
    ManyBody.conditionalMutualInformation β ψ G C B ≤
      2 * ManyBody.regionEntropy ψ P.residual + ∑ i, ε i := by
  classical
  have hcover : G = P.residual ∪ (P.familyIndices 0).biUnion P.piece ∪
      (P.familyIndices 1).biUnion P.piece := by
    rw [Finset.union_assoc, ← Finset.union_biUnion, P.union_familyIndices]
    exact P.cover
  have hfamily (f : Fin 2) :
      ((P.familyIndices f : Finset _) : Set _).PairwiseDisjoint P.piece := by
    intro i _ j _ hij
    exact P.disjoint i j hij
  have hlabels : Disjoint (P.familyIndices 0) (P.familyIndices 1) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact Fin.zero_ne_one ((Finset.mem_filter.mp hi).2.symm.trans
      (Finset.mem_filter.mp hj).2)
  have hcross : ∀ i ∈ P.familyIndices 0, ∀ j ∈ P.familyIndices 1,
      Disjoint (P.piece i) (P.piece j) := by
    intro i hi j hj
    exact P.disjoint i j (fun hij ↦ Finset.disjoint_left.mp hlabels (hij ▸ hi) hj)
  have h := ManyBody.conditionalMutualInformation_le_two_family_sum β ψ hψ
    G B C P.residual P.piece (P.familyIndices 0) P.piece (P.familyIndices 1)
    hcover hGB hGC hBC (fun i _ ↦ P.residual_disjoint i)
    (fun i _ ↦ P.residual_disjoint i) (hfamily 0) (hfamily 1) hcross ε ε (by
      intro i hi
      have hi₀ := (Finset.mem_filter.mp hi).2
      have hpast := P.past_familyIndices i
      rw [hi₀] at hpast
      rw [hpast]
      exact h₀ i hi₀) (by
      intro i hi
      have hi₁ := (Finset.mem_filter.mp hi).2
      have hpast := P.past_familyIndices i
      rw [hi₁] at hpast
      rw [ManyBody.target_union_complement_eq_exterior G B C hGC hBC, hpast]
      exact h₁ i hi₁)
  have hsum := Finset.sum_union hlabels (f := ε)
  rw [P.union_familyIndices] at hsum
  linarith only [h, hsum]

end ManyBody.OrderedTwoFamilyPartition

namespace TNLean.PEPS.AreaLaw

/-- The source conditional-information bound written with the four native
regional entropy terms. Canonical tripartite CMI identification is separate;
this theorem uses only the existing model entropy and its proved QICLean equality. -/
theorem regionEntropy_conditional_le_residual_add_sum
    (Λ : Finset (ℤ × ℤ)) (q : ℕ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩ : ‖Ω‖ = 1)
    (G B C : Finset ↥Λ) (P : ManyBody.OrderedTwoFamilyPartition G)
    (hGB : Disjoint G B) (hGC : Disjoint G C) (hBC : Disjoint B C)
    (ε : Fin P.pieceCount → ℝ)
    (h₀ : ∀ i, P.family i = 0 →
      ManyBody.regionMutualInformation Ω (P.piece i)
        (C ∪ B ∪ P.earlierSameFamily i) ≤ ε i)
    (h₁ : ∀ i, P.family i = 1 →
      ManyBody.regionMutualInformation Ω (P.piece i)
        ((G ∪ B)ᶜ ∪ P.earlierSameFamily i) ≤ ε i) :
    ManyBody.regionEntropy Ω (G ∪ B) + ManyBody.regionEntropy Ω (C ∪ B) -
        ManyBody.regionEntropy Ω B - ManyBody.regionEntropy Ω (G ∪ C ∪ B) ≤
      2 * ManyBody.regionEntropy Ω P.residual + ∑ i, ε i := by
  exact P.conditionalMutualInformation_le_sum _ Ω hΩ B C hGB hGC hBC ε h₀ h₁

/-- **Counting form of the conditional information bound.** If every piece of an
ordered two-family partition of `G` has information at most `C₂` with its
exterior and the earlier pieces of its family, then
`I(G : C | B) ≤ 2 |D| log q + (number of pieces) C₂`, where `D` is the
remainder. Each remainder site costs at most `2 log q`.
Source: Lemma 3.2 (`lem:cell-cmi`), `02-information.tex`, lines 197–222,
`eq:info-tile-cost`. -/
theorem regionEntropy_conditional_le_card_residual_add_pieceCount
    (Λ : Finset (ℤ × ℤ)) (q : ℕ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩ : ‖Ω‖ = 1)
    (G B C : Finset ↥Λ) (P : ManyBody.OrderedTwoFamilyPartition G)
    (hGB : Disjoint G B) (hGC : Disjoint G C) (hBC : Disjoint B C) (C₂ : ℝ)
    (h₀ : ∀ i, P.family i = 0 →
      ManyBody.regionMutualInformation Ω (P.piece i)
        (C ∪ B ∪ P.earlierSameFamily i) ≤ C₂)
    (h₁ : ∀ i, P.family i = 1 →
      ManyBody.regionMutualInformation Ω (P.piece i)
        ((G ∪ B)ᶜ ∪ P.earlierSameFamily i) ≤ C₂) :
    ManyBody.regionEntropy Ω (G ∪ B) + ManyBody.regionEntropy Ω (C ∪ B) -
        ManyBody.regionEntropy Ω B - ManyBody.regionEntropy Ω (G ∪ C ∪ B) ≤
      2 * (P.residual.card : ℝ) * Real.log q + P.pieceCount * C₂ := by
  have h := regionEntropy_conditional_le_residual_add_sum Λ q Ω hΩ G B C P
    hGB hGC hBC (fun _ ↦ C₂) h₀ h₁
  have hD := ManyBody.regionEntropy_le_card_mul_log hΩ P.residual
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

/-- **Small-cell bound.** For a normalized pure state and pairwise-disjoint `G`,
`B`, `C`, `I(G : C | B) ≤ 2 |G| log q`. This is the counting form for the
partition of `G` with no pieces and remainder `G`.
Source: Lemma 3.2 (`lem:cell-cmi`), `02-information.tex`, lines 310–311. -/
theorem regionEntropy_conditional_le_two_mul_card_mul_log
    (Λ : Finset (ℤ × ℤ)) (q : ℕ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩ : ‖Ω‖ = 1)
    (G B C : Finset ↥Λ)
    (hGB : Disjoint G B) (hGC : Disjoint G C) (hBC : Disjoint B C) :
    ManyBody.regionEntropy Ω (G ∪ B) + ManyBody.regionEntropy Ω (C ∪ B) -
        ManyBody.regionEntropy Ω B - ManyBody.regionEntropy Ω (G ∪ C ∪ B) ≤
      2 * (G.card : ℝ) * Real.log q := by
  let P : ManyBody.OrderedTwoFamilyPartition G :=
    { pieceCount := 0
      family := Fin.elim0
      piece := Fin.elim0
      residual := G
      disjoint := fun i ↦ i.elim0
      residual_disjoint := fun i ↦ i.elim0
      cover := by simp }
  simpa [P] using regionEntropy_conditional_le_card_residual_add_pieceCount Λ q Ω hΩ
    G B C P hGB hGC hBC 0 (fun i ↦ i.elim0) (fun i ↦ i.elim0)

end TNLean.PEPS.AreaLaw
