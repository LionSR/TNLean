/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Scanner.Statuses.TerminalSplits
import TNLean.PEPS.AreaLaw.Scanner.Statuses.SideSeparation

/-!
# Classification of actual terminal supports

At every actual status a designated support either lies in one physical part
or is a terminal split: it meets the middle and exactly one receiving side,
and lies in one part of each other band. In particular, this classification
covers supports that were not initially given a middle-side incidence.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, Lemma 9.1(1), and `06-transport.tex`, lines 336–352,
at `openai/math@adc7f124`.
-/

@[expose] public section

open ManyBody (designatedSupport)

open ManyBody (ambientDilation planeDomainGraph ambientDepth supDist)

namespace TNLean.PEPS.AreaLaw.Scan

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]

omit [Fintype I] [LinearOrder I] in
/-- In a three-part physical partition, a support that cannot meet both receiving
sides either lies in one part or meets the middle and a receiving side. -/
theorem contained_or_middle_side (σ : PhysicalPartition V) (B : Finset V)
    (hsep : ¬ ((B ∩ receiving σ false).Nonempty ∧
      (B ∩ receiving σ true).Nonempty)) :
    (∃ part : Option Bool, ∀ x ∈ B, σ x = part) ∨
      ∃ side : Bool, (B ∩ receiving σ side).Nonempty ∧ (B ∩ middle σ).Nonempty := by
  classical
  by_cases hc : ∃ part : Option Bool, ∀ x ∈ B, σ x = part
  · exact Or.inl hc
  right
  have hn (part : Option Bool) : ∃ x ∈ B, σ x ≠ part := by
    have hnot : ¬ ∀ x ∈ B, σ x = part := fun h ↦ hc ⟨part, h⟩
    push Not at hnot
    exact hnot
  by_cases hm : (B ∩ middle σ).Nonempty
  · obtain ⟨x, hxB, hx⟩ := hn none
    cases hs : σ x with
    | none => exact (hx hs).elim
    | some side =>
      exact ⟨side, ⟨x, Finset.mem_inter.mpr
        ⟨hxB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩⟩, hm⟩
  · have hnotmiddle (x : V) (hxB : x ∈ B) : σ x ≠ none := by
      intro hx
      exact hm ⟨x, Finset.mem_inter.mpr
        ⟨hxB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩⟩
    obtain ⟨x, hxB, hx⟩ := hn (some false)
    obtain ⟨y, hyB, hy⟩ := hn (some true)
    have hxF : σ x = some true := by
      cases hs : σ x with
      | none => exact (hnotmiddle x hxB hs).elim
      | some side => cases side <;> simp_all
    have hyP : σ y = some false := by
      cases hs : σ y with
      | none => exact (hnotmiddle y hyB hs).elim
      | some side => cases side <;> simp_all
    exact (hsep ⟨⟨y, Finset.mem_inter.mpr
      ⟨hyB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyP⟩⟩⟩,
      ⟨x, Finset.mem_inter.mpr
        ⟨hxB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxF⟩⟩⟩⟩).elim

namespace CollarScan

omit [Fintype I] [LinearOrder I] in
/-- Every completed or pre-charge status satisfies the physical terminal-support
classification of the transport estimate, derived from scanner geometry without a
good-history or a support-classification assumption. -/
theorem designatedSupport_classification_planeDomainGraph
    {Λ T : Finset (ℤ × ℤ)} {hT : T.Nonempty}
    {S : CollarScan ↥Λ I} {t L : ℕ} (hS : S.PrefixGeometry hT L) (ht : t ≤ S.n * S.m)
    (hclear : ∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
      ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ))
    {offset : Fin S.K → Fin S.m} {σ : Fin S.K → PhysicalPartition ↥Λ}
    (hσ : ∀ g, S.IsBandStatus g (offset g) t (σ g))
    (g : Fin S.K) (i : I) :
    (∃ part : Option Bool, ∀ x ∈
      designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i), σ g x = part) ∨
      ∃ side, IsTerminalSplit σ
        (designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i)) g side := by
  rcases contained_or_middle_side (σ g) _
    ((hσ g).designatedSupport_not_near_far hS ht hclear i) with hc | ⟨side, hs⟩
  · exact Or.inl hc
  · exact Or.inr ⟨side,
      designatedSplitIncidence_isTerminalSplit_planeDomainGraph hS ht hclear hσ hs⟩

end CollarScan
end TNLean.PEPS.AreaLaw.Scan
