/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Scanner.Histories.DesignatedSampling
import TNLean.PEPS.AreaLaw.Scanner.Histories.SplitIntervals
import TNLean.PEPS.AreaLaw.Scanner.Histories.BandMargins

/-!
# Deterministic prefixes for actual scan statuses

The comparison prefixes contain whole depth rows. This makes them nested even
across unrelated histories and bands, without changing the fixed within-row
fill order. The one partially consumed row is included in the error interval.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, Lemma 9.1(2), lines 243–260, at `openai/math@adc7f124`.

## Positive-depth prefixes in the compact collar

Every positive-depth prefix whose threshold is at most the collar depth lies
in the original compact truncation set. Membership follows from the same
depth bound by transitivity.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, lines 43–59 and 244–251,
at `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

It also contains the following results.

* `TNLean.PEPS.AreaLaw.Scan.positiveDepthPrefix_toNat`,
  `TNLean.PEPS.AreaLaw.Scan.positiveDepthPrefix_mem_range_fin_of_le`: a fixed finite family of
  positive-depth prefixes.
-/

@[expose] public section

section PrefixComparison

section

namespace TNLean.PEPS.AreaLaw.Scan

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]

/-- A full depth prefix, including the fixed target. -/
def depthPrefix (A : Finset V) (depth : V → ℤ) (j : ℤ) : Finset V :=
  A.filter fun x ↦ depth x ≤ j

/-- A full positive-depth prefix, excluding the fixed target. -/
def positiveDepthPrefix (A : Finset V) (depth : V → ℤ) (j : ℤ) : Finset V :=
  A.filter fun x ↦ 0 < depth x ∧ depth x ≤ j

omit [Fintype V] [DecidableEq V] in
/-- All comparison prefixes belong to the same nested family. -/
theorem positiveDepthPrefix_mono (A : Finset V) (depth : V → ℤ) :
    Monotone (positiveDepthPrefix A depth) := by
  intro i j hij x hx
  obtain ⟨hxA, hx0, hxi⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hxA, hx0, hxi.trans hij⟩

omit [Fintype V] [DecidableEq V] in
/-- Full prefixes are nested before removing the fixed target too. -/
theorem depthPrefix_mono (A : Finset V) (depth : V → ℤ) :
    Monotone (depthPrefix A depth) := by
  intro i j hij x hx
  obtain ⟨hxA, hxi⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hxA, hxi.trans hij⟩

/-- The physical entropy region U removes the fixed zero-depth target. -/
def positiveNear (depth : V → ℤ) (σ : PhysicalPartition V) : Finset V :=
  (receiving σ false).filter fun x ↦ 0 < depth x

/-- The physical entropy region UY also removes the fixed zero-depth target. -/
def positiveNearMiddle (depth : V → ℤ) (σ : PhysicalPartition V) : Finset V :=
  (receiving σ false ∪ middle σ).filter fun x ↦ 0 < depth x

namespace CollarScan

variable (S : CollarScan V I)

omit [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I] in
/-- The unconditional lead regions of the two sides remain strictly separated
throughout the source horizon. -/
theorem front_leads_separated {g r k : ℕ} (hn : 0 < S.n)
    (hk : k ≤ S.n * S.m) (hr : S.r₀ ≤ S.D) (hDpos : 1 ≤ S.D)
    (hD : 4 * S.D ≤ S.m) :
    S.front g r k false + (S.D + S.r₀ : ℕ) <
      -(S.front g r k true + (S.D + S.r₀ : ℕ)) := by
  have hnshift := fillCount_div_le_window hn hk false
  have hfshift := fillCount_div_le_window hn hk true
  have hn' : ((fillCount k false / S.n : ℕ) : ℤ) ≤ S.m := by exact_mod_cast hnshift
  have hf' : ((fillCount k true / S.n : ℕ) : ℤ) ≤ S.m := by exact_mod_cast hfshift
  have hr' : (S.r₀ : ℤ) ≤ S.D := by exact_mod_cast hr
  have hD' : 4 * (S.D : ℤ) ≤ S.m := by exact_mod_cast hD
  have hp' : (1 : ℤ) ≤ S.D := by exact_mod_cast hDpos
  simp only [front, nominalFront, initialFront, lower, upper, Bool.false_eq_true,
    ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  omega

omit [Fintype I] [LinearOrder I] in
/-- Whole-row prefixes sandwich both physical near regions of a status. The
prefixes are computed from its deterministic nominal fronts. -/
theorem IsBandStatus.prefix_sandwich {S : CollarScan V I} {g : Fin S.K} {r : Fin S.m} {t : ℕ}
    {σ : PhysicalPartition V} (hσ : S.IsBandStatus g r t σ)
    (hn : 0 < S.n) (ht : t ≤ S.n * S.m)
    (hr : S.r₀ ≤ S.D) (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m)
    (hrow : ∀ x, σ x = none → (depthRow S.depth (S.depth x)).length ≤ S.n)
    (hdepth : ∀ i x, x ∈ S.ball i → |S.depth x - S.depth (S.anchor i)| ≤ S.r₀) :
    depthPrefix S.A S.depth (S.front g r t false - 1) ⊆ receiving σ false ∧
    receiving σ false ⊆ depthPrefix S.A S.depth (S.front g r t false + (S.D + S.r₀ : ℕ)) ∧
    depthPrefix S.A S.depth (-S.front g r t true - (S.D + S.r₀ : ℕ) - 1) ⊆
      receiving σ false ∪ middle σ ∧
    receiving σ false ∪ middle σ ⊆ depthPrefix S.A S.depth (-S.front g r t true) := by
  have hsep := S.front_leads_separated (g := g) (r := r) hn ht hr hDpos hD
  have hA (x : V) (hx : σ x ≠ some true) := (hσ.mem_and_depth_le_upper hx).1
  have hmid (x : V) (hx : σ x = none) :
      S.front g r t false ≤ S.depth x ∧ S.front g r t true ≤ -S.depth x := by
    have hf (side : Bool) := hσ.front_le hn side x (hrow x hx) hx
    exact ⟨by simpa [orientedDepth] using hf false, by simpa [orientedDepth] using hf true⟩
  have hnear (x : V) (hx : σ x = some false) := hσ.lead hdepth false x (hA x (by simp [hx])) hx
  have hfar (x : V) (hxA : x ∈ S.A) (hx : σ x = some true) := hσ.lead hdepth true x hxA hx
  simp only [orientedDepth, Bool.false_eq_true, ↓reduceIte] at hnear hfar
  push_cast at hsep ⊢
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hxA, hxd⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    match he : σ x with
    | none => have := (hmid x he).1; omega
    | some false => rfl
    | some true => have := hfar x hxA he; omega
  · have he := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨hA x (by simp [he]), by have := hnear x he; omega⟩
  · obtain ⟨hxA, hxd⟩ := Finset.mem_filter.mp hx
    match he : σ x with
    | none => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    | some false =>
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    | some true => have := hfar x hxA he; omega
  · rcases Finset.mem_union.mp hx with hx | hx <;> have he := (Finset.mem_filter.mp hx).2
    · exact Finset.mem_filter.mpr ⟨hA x (by simp [he]), by have := hnear x he; omega⟩
    · exact Finset.mem_filter.mpr ⟨hA x (by simp [he]), by have := (hmid x he).2; omega⟩

end CollarScan
end TNLean.PEPS.AreaLaw.Scan

end

end PrefixComparison

section PrefixFiniteFamily

/-!
## A fixed finite family of positive-depth prefixes

For a fixed finite region, integer-valued depth function and natural upper
cutoff, every smaller integer cutoff selects a member of the same finite family.
This family is fixed before histories and replica parameters are chosen.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, `scanner:fronts`, lines 83–124, and Lemma 9.1(2), lines 243–250,
at `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
The proofs are written independently from the manuscript; no upstream Lean
proof is copied or adapted.
-/

namespace TNLean.PEPS.AreaLaw.Scan

variable {V : Type*}

/-- Replacing an integer cutoff by its nonnegative part preserves the
positive-depth prefix. No sign condition on the depth function is required. -/
theorem positiveDepthPrefix_toNat (A : Finset V) (depth : V → ℤ) (j : ℤ) :
    positiveDepthPrefix A depth (j.toNat : ℤ) = positiveDepthPrefix A depth j := by
  apply Finset.ext
  intro x
  simp only [positiveDepthPrefix, Finset.mem_filter, Int.ofNat_toNat, le_max_iff]
  grind

/-- Every integer cutoff below a fixed natural upper cutoff selects a member
of the same finite family of positive-depth prefixes. -/
theorem positiveDepthPrefix_mem_range_fin_of_le (A : Finset V) (depth : V → ℤ)
    {L : ℕ} {j : ℤ} (hj : j ≤ (L : ℤ)) :
    positiveDepthPrefix A depth j ∈ Set.range
      (fun i : Fin (L + 1) ↦ positiveDepthPrefix A depth (i.val : ℤ)) := by
  refine ⟨⟨j.toNat, Nat.lt_succ_of_le (Int.toNat_le.mpr hj)⟩, ?_⟩
  exact positiveDepthPrefix_toNat A depth j

end TNLean.PEPS.AreaLaw.Scan

end PrefixFiniteFamily
