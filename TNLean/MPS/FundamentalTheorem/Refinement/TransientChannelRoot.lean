/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausRank
public import TNLean.MPS.FundamentalTheorem.Refinement.TransientRigidity
import QICLean.Channel.KrausMap.KrausFreedom
import QICLean.Kraus.BlockingTransfer
import QICLean.Kraus.Transfer
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticWordExpansion

/-!
# Every completely positive root has the prescribed rank for a hyperplane corner

Kraus freedom identifies the span of any Kraus family with the same
operator space. For a power, that space is the corresponding word span.
This permits the use of the trace-pairing argument for *arbitrary* completely
positive roots, without assumptions on their Kraus representations.
-/

@[expose] public section

open Matrix Submodule

namespace MPSTensor

variable {D p : ℕ} {ι η : Type*} [Fintype ι] [Fintype η]

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

private theorem span_eq_of_mapLM_eq_of_card_le (A : ι → Mat) (B : η → Mat)
    (he : Kraus.mapLM A = Kraus.mapLM B) (hc : Fintype.card η ≤ Fintype.card ι) :
    span ℂ (Set.range A) = span ℂ (Set.range B) := by
  classical
  obtain ⟨V, -, hv⟩ := kraus_rectangular_freedom' A B (fun Y ↦ by
    rw [← Kraus.transferMap_apply, ← Kraus.transferMap_apply, he]) hc
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact (mem_span_range_iff_exists_fun ℂ).mpr ⟨V i, (hv i).symm⟩
  · rw [← Channel.choiRank_mapLM_eq_finrank_span, ← Channel.choiRank_mapLM_eq_finrank_span, he]

/-- Kraus families for the same completely positive map span the same matrix space. -/
theorem span_eq_of_mapLM_eq (A : ι → Mat) (B : η → Mat) (he : Kraus.mapLM A = Kraus.mapLM B) :
    span ℂ (Set.range A) = span ℂ (Set.range B) := by
  rcases le_total (Fintype.card η) (Fintype.card ι) with h | h
  · exact span_eq_of_mapLM_eq_of_card_le A B he h
  · exact (span_eq_of_mapLM_eq_of_card_le B A he.symm h).symm

/-- At a transient hyperplane corner, every completely positive
root costs exactly as many Kraus operators as its target. -/
theorem Transient.IsHyperplaneCorner.choiRank_eq_of_pow {A : ι → Mat}
    {P N : Mat}
    (h : Transient.IsHyperplaneCorner (span ℂ (Set.range A)) P N)
    (hp : 0 < p) {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hF : IsCPMap F) (he : F ^ p = Kraus.mapLM A) :
    Channel.choiRank F = Channel.choiRank (Kraus.mapLM A) := by
  obtain ⟨r, B, hB⟩ := hF
  have hb : F = Kraus.mapLM B := LinearMap.ext hB
  rw [hb, Channel.choiRank_mapLM_eq_finrank_span, Channel.choiRank_mapLM_eq_finrank_span]
  apply h.finrank_eq_of_pow hp
  rw [← Kraus.wordSpan_one, ← Kraus.wordSpan_eq_pow_one, ← Kraus.wordSpan_block_one,
    Kraus.wordSpan_one]
  apply span_eq_of_mapLM_eq
  rwa [Kraus.transferMap_block, ← hb]

end MPSTensor
