/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.FundamentalTheorem.Normal.NormalBondDimension
import TNLean.PEPS.FundamentalTheorem.Injective.GaugeAction

/-!
# Disconnected normal PEPS with no edge gauge

Three isolated vertices suffice for a counterexample to the scalar-free
conclusion of the normal PEPS theorem in arXiv:1804.04964. All site comparisons
use nonempty regions with nonempty complements.
-/

open ManyBody (Edge)
open scoped BigOperators

namespace TNLean.PEPS

private abbrev isolatedGraph : SimpleGraph (Fin 3) := ⊥

private instance : DecidableRel isolatedGraph.Adj :=
  inferInstanceAs (DecidableRel (⊥ : SimpleGraph (Fin 3)).Adj)

private instance : IsEmpty (Edge isolatedGraph) := ⟨fun e ↦ e.property.2⟩

private instance (v : Fin 3) : IsEmpty (IncidentEdge isolatedGraph v) :=
  ⟨fun e ↦ isEmptyElim e.val⟩

private def isolatedTensor (a : Fin 3 → ℂ) : Tensor isolatedGraph 1 where
  bondDim := fun e ↦ isEmptyElim e
  component := fun v _ _ ↦ a v

private theorem isolatedTensor_isVertexInjective (a : Fin 3 → ℂ) (ha : ∀ v, a v ≠ 0) :
    IsVertexInjective (isolatedTensor a) := by
  intro v
  rw [linearIndependent_unique_iff]
  intro hv
  exact ha v (congr_fun hv 0)

private theorem stateCoeff_isolatedTensor (a : Fin 3 → ℂ) (σ : Fin 3 → Fin 1) :
    stateCoeff (isolatedTensor a) σ = ∏ v, a v := by
  let : Unique (VirtualConfig (isolatedTensor a)) := Pi.uniqueOfIsEmpty _
  rw [stateCoeff, Fintype.sum_unique]
  rfl

private theorem gaugeVertex_isolatedTensor (a : Fin 3 → ℂ)
    (X : (e : Edge isolatedGraph) → GL (Fin ((isolatedTensor a).bondDim e)) ℂ)
    (v : Fin 3) (η : (ie : IncidentEdge isolatedGraph v) → Fin ((isolatedTensor a).bondDim ie.val))
    (σ : Fin 1) : gaugeVertex (isolatedTensor a) X v η σ = a v := by
  let : Unique (LocalVirtualConfig (isolatedTensor a) v) := Pi.uniqueOfIsEmpty _
  rw [gaugeVertex, Fintype.sum_unique, Finset.prod_of_isEmpty, one_mul]
  rfl

/-- Three isolated vertices give normal PEPS satisfying the blocking and
one-site comparison hypotheses of arXiv:1804.04964, theorem labelled `normal`,
lines 1576–1583, for which the local edge-gauge conclusion fails. All one-site
comparison regions and their complements may be taken nonempty. See
`docs/paper-gaps/peps_gaugeConsistency_connectivity_gap.tex`. -/
theorem exists_normalPEPS_sameState_not_gaugeEquiv :
    ∃ (A B : Tensor (⊥ : SimpleGraph (Fin 3)) 1)
      (h : NormalPEPSPairHypotheses A B),
      (∀ e g : Edge (⊥ : SimpleGraph (Fin 3)),
        IsCrossingEdge (G := (⊥ : SimpleGraph (Fin 3))) A (h.edgeBlocking.red e)
          (h.edgeBlocking.blue e) g ↔ g = e) ∧
      (∀ v, (h.oneSiteSeparation.withSite v).Nonempty ∧
        (h.oneSiteSeparation.withoutSite v).Nonempty ∧
        (Finset.univ \ h.oneSiteSeparation.withSite v).Nonempty ∧
        (Finset.univ \ h.oneSiteSeparation.withoutSite v).Nonempty) ∧
      SameState A B ∧ ¬ GaugeEquiv A B := by
  let a : Fin 3 → ℂ := ![2, 3, 1]
  let b : Fin 3 → ℂ := ![6, 1, 1]
  let A := isolatedTensor a
  let B := isolatedTensor b
  have ha (v : Fin 3) : a v ≠ 0 := by fin_cases v <;> norm_num [a]
  have hb (v : Fin 3) : b v ≠ 0 := by fin_cases v <;> norm_num [b]
  have hI (R : Finset (Fin 3)) :
      (regionInjectivityDataPair (regionInjectivityDataOf (G := isolatedGraph) A)
        (regionInjectivityDataOf (G := isolatedGraph) B)).IsInjective R :=
    ⟨regionBlockedTensorInjective_of_isVertexInjective A R
      (isolatedTensor_isVertexInjective a ha)
      (fun e ↦ isEmptyElim e),
    regionBlockedTensorInjective_of_isVertexInjective B R
      (isolatedTensor_isVertexInjective b hb)
      (fun e ↦ isEmptyElim e)⟩
  let h : NormalPEPSPairHypotheses A B :=
    { edgeBlocking := ⟨fun e ↦ isEmptyElim e⟩
      oneSiteSeparation :=
        { withSite := fun v ↦ {v, v + 1}
          withoutSite := fun v ↦ {v + 1}
          withSite_injective := fun v ↦ hI _
          withoutSite_injective := fun v ↦ hI _
          withSite_complement_injective := fun v ↦ hI _
          withoutSite_complement_injective := fun v ↦ hI _
          site_mem_withSite := by simp
          site_notMem_withoutSite := by intro v; fin_cases v <;> decide
          agree_away := by intro v w hw; simp [hw] }
      bondDim_pos_left := fun e ↦ isEmptyElim e
      bondDim_pos_right := fun e ↦ isEmptyElim e }
  refine ⟨A, B, h, fun e ↦ isEmptyElim e, ?_, ?_, ?_⟩
  · intro v
    change ({v, v + 1} : Finset (Fin 3)).Nonempty ∧
      ({v + 1} : Finset (Fin 3)).Nonempty ∧
      (Finset.univ \ {v, v + 1}).Nonempty ∧
      (Finset.univ \ {v + 1}).Nonempty
    fin_cases v <;> decide
  · intro σ
    change stateCoeff (isolatedTensor a) σ = stateCoeff (isolatedTensor b) σ
    rw [stateCoeff_isolatedTensor, stateCoeff_isolatedTensor]
    norm_num [Fin.prod_univ_three, a, b]
  · rintro ⟨hd, X, hX⟩
    let η : (e : IncidentEdge isolatedGraph 0) → Fin (A.bondDim e.val) := fun e ↦ isEmptyElim e
    have hc := hX 0 η 0
    change b 0 = gaugeVertex (isolatedTensor a) X 0 η 0 at hc
    rw [gaugeVertex_isolatedTensor] at hc
    norm_num [a, b] at hc

end TNLean.PEPS
