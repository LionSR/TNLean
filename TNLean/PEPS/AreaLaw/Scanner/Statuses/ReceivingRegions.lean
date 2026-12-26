/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Scanner.Statuses.PrefixComparison
public import TNLean.PEPS.AreaLaw.Collar.AugmentedPartition

/-!
# Target and positive-depth receiving regions

For a nonempty finite target \(T\) and a chosen color \(A\), put \(X=A\cap T\).
At every completed fill–charge history, and immediately before its next charge,
\(X\) remains on the near side. Adjoining \(X\) to the positive-depth near
region recovers the full near region; the same holds for the union of the near
and middle regions. The far region is the complement of this latter union in
the physical domain.

## Main statements

- `CollarScan.IsBandStatus.receiving_regions`: the three region identities, after a
  completed history and also after the next deterministic fill and before its charge.

## References

OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, lines 21–24 and 83–98, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

section ReceivingRegions

open ManyBody (ambientDilation_zero ambientDepth ambientDepth_le_iff_mem_ambientDilation)

namespace TNLean.PEPS.AreaLaw.Scan

/-- If the target remains near and contains every nonpositive-depth near or middle
site, adjoining it to the positive-depth regions recovers the full regions.
Source: OpenAI area-law manuscript, `08-scanner.tex`, lines 21–24 and 83–98,
revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
private theorem target_positiveNear_regions
    {V : Type*} [Fintype V] [DecidableEq V]
    (X : Finset V) (depth : V → ℤ) (σ : PhysicalPartition V)
    (hX : X ⊆ receiving σ false)
    (hnonpos : ∀ x, x ∈ receiving σ false ∪ middle σ → depth x ≤ 0 → x ∈ X) :
    receiving σ false = X ∪ positiveNear depth σ ∧
    receiving σ false ∪ middle σ = X ∪ positiveNearMiddle depth σ ∧
    receiving σ true = (X ∪ positiveNearMiddle depth σ)ᶜ := by
  constructor
  · ext x
    simp only [Finset.mem_union, positiveNear, Finset.mem_filter]
    grind
  · have hcases (x : V) : σ x = none ∨ σ x = some false ∨ σ x = some true :=
      (show ∀ s : Option Bool, s = none ∨ s = some false ∨ s = some true from by decide) (σ x)
    grind [positiveNearMiddle, receiving, middle, Finset.mem_compl]

namespace CollarScan

variable {I : Type*}

/-- The chosen-color target remains on the near side of every status.
Source: OpenAI, A two-dimensional area law from a global spectral gap,
08-scanner.tex, lines 21–24 and 83–98, at
openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a. -/
theorem IsBandStatus.target_subset_receiving_near
    {Λ T : Finset (ℤ × ℤ)} (hT : T.Nonempty) {S : CollarScan ↥Λ I}
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val) {t : ℕ}
    {g : Fin S.K} {r : Fin S.m} {σ : PhysicalPartition ↥Λ} (hσ : S.IsBandStatus g r t σ) :
    (S.A.filter fun x ↦ x.val ∈ T) ⊆ receiving σ false := by
  intro x hx
  obtain ⟨hxA, hxT⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ.initial x false ?_⟩
  have hd : S.depth x ≤ 0 := by
    rw [hdepth]
    exact (ambientDepth_le_iff_mem_ambientDilation T hT x.val 0).mpr
      (by simpa only [ambientDilation_zero] using hxT)
  simp [initialPartition, hxA, show S.depth x ≤ S.lower g r from
    hd.trans (by unfold lower; positivity)]

/-- The receiving regions of a status are obtained by adjoining the chosen-color
target to their positive-depth parts. The far region is the complement of the
target together with the positive-depth near and middle regions.
Source: OpenAI area-law manuscript, `08-scanner.tex`, lines 21–24 and 83–98,
revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem IsBandStatus.receiving_regions
    {Λ T : Finset (ℤ × ℤ)} (hT : T.Nonempty) {S : CollarScan ↥Λ I}
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val) {t : ℕ}
    {g : Fin S.K} {r : Fin S.m} {σ : PhysicalPartition ↥Λ} (hσ : S.IsBandStatus g r t σ) :
    let X := S.A.filter fun x ↦ x.val ∈ T
    receiving σ false = X ∪ positiveNear S.depth σ ∧
    receiving σ false ∪ middle σ = X ∪ positiveNearMiddle S.depth σ ∧
    receiving σ true = (X ∪ positiveNearMiddle S.depth σ)ᶜ := by
  intro X
  refine target_positiveNear_regions X S.depth σ (hσ.target_subset_receiving_near hT hdepth)
    fun x hx hd ↦ Finset.mem_filter.mpr ⟨?_, ?_⟩
  · refine (hσ.mem_and_depth_le_upper fun h ↦ ?_).1
    simp [receiving, middle, h] at hx
  · rw [hdepth] at hd
    simpa only [ambientDilation_zero] using
      (ambientDepth_le_iff_mem_ambientDilation T hT x.val 0).mp hd

end CollarScan
end TNLean.PEPS.AreaLaw.Scan

end ReceivingRegions

