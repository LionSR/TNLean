/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Scanner.Statuses.PrefixComparison
import TNLean.PEPS.AreaLaw.Scanner.Histories.BandMargins

/-!
# Designated supports cannot meet both receiving sides

The actual near side lies in the compact truncation set. A designated support
meeting it and the far side is therefore the base-radius graph ball. Clearance
puts that ball wholly inside the chosen color, where the unconditional lead
bounds apply to both sides. The source window margins separate these leads by
more than a ball diameter, excluding such a support for every history.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, Lemma 9.1(1), lines 225–247, at `openai/math@adc7f124`.

## Scanner fronts inside the original collar

The near comparison threshold is the lower band endpoint plus the number of
completed advances. The far threshold is the upper endpoint minus that number.
Throughout the fill horizon, both thresholds lie below the original collar depth.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, `scanner:fronts`, lines 83–124, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

## One finite prefix family for all scanner fronts

The original region, depth function and collar depth determine a finite nested
family before any band, offset or round is chosen. Both deterministic comparison
fronts select members of this same family throughout the fill horizon.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, `scanner:fronts`, lines 83–124, and Lemma 9.1(2), lines 243–250,
at `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
The proof is written independently from the manuscript; no upstream Lean
proof is copied or adapted.
-/

@[expose] public section

open ManyBody (designatedSupport)

section

open ManyBody (planeDomainGraph ambientDepth supDist)

namespace TNLean.PEPS.AreaLaw.Scan

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]

namespace CollarScan

variable (S : CollarScan V I)

omit [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I] in
private theorem front_sum_lt_neg_lead {k : ℕ} (g r : ℕ)
    (hn : 0 < S.n) (hk : k ≤ S.n * S.m) (hr : S.r₀ ≤ S.D)
    (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m) :
    S.front g r k false + S.front g r k true + 2 * S.D + 4 * S.r₀ < 0 := by
  have hn' : ((fillCount k false / S.n : ℕ) : ℤ) ≤ S.m := by
    exact_mod_cast fillCount_div_le_window hn hk false
  have hf' : ((fillCount k true / S.n : ℕ) : ℤ) ≤ S.m := by
    exact_mod_cast fillCount_div_le_window hn hk true
  have hr' : (S.r₀ : ℤ) ≤ S.D := by exact_mod_cast hr
  have hDpos' : (1 : ℤ) ≤ S.D := by exact_mod_cast hDpos
  have hD' : (4 : ℤ) * S.D ≤ S.m := by exact_mod_cast hD
  simp only [front, nominalFront, initialFront, lower, upper, Bool.false_eq_true,
    ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  omega

omit [Fintype I] [LinearOrder I] in
/-- A designated support cannot meet both physical receiving sides of a status
within the source horizon, including histories with an unusually long charge
lead. This also excludes a direct near-to-far split with no middle incidence. -/
theorem IsBandStatus.designatedSupport_not_near_far
    {Λ T : Finset (ℤ × ℤ)} {hT : T.Nonempty}
    {S : CollarScan ↥Λ I} {t L : ℕ} (hS : S.PrefixGeometry hT L) (ht : t ≤ S.n * S.m)
    (hclear : ∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
      ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ))
    {g : Fin S.K} {r : Fin S.m} {σ : PhysicalPartition ↥Λ} (hσ : S.IsBandStatus g r t σ)
    (i : I) :
    ¬ ((designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i) ∩
        receiving σ false).Nonempty ∧
      (designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i) ∩
        receiving σ true).Nonempty) := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  obtain ⟨hxD, hxP⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyD, hyF⟩ := Finset.mem_inter.mp hy
  have hxσ := (Finset.mem_filter.mp hxP).2
  have hyσ := (Finset.mem_filter.mp hyF).2
  have heq := hσ.designatedSupport_eq_ball_of_not_constant hS.bands_le (i := i) (by
    rintro ⟨part, hpart⟩
    have := (hpart x hxD).trans (hpart y hyD).symm
    simp [hxσ, hyσ] at this)
  rw [heq] at hxD hyD
  have hxcompact := Finset.mem_filter.mp
    (hσ.mem_truncationSet hS.bands_le (x := x) (by simp [hxσ]))
  have hball := ball_subset_of_mem_ball_planeDomainGraph hT S hS.graph hS.depth hclear hxD
    hxcompact.1 hxcompact.2
  have hvar := abs_depth_sub_anchor_le_planeDomainGraph_of_mem_ball hT S hS.graph hS.depth
  have hxl := hσ.lead hvar false x hxcompact.1 hxσ
  have hyl := hσ.lead hvar true y (hball hyD) hyσ
  have hxv := abs_le.mp (hvar i x hxD)
  have hyv := abs_le.mp (hvar i y hyD)
  have hsep := S.front_sum_lt_neg_lead g r hS.n_pos ht hS.radius_le hS.one_le_D hS.width_le
  simp only [orientedDepth, Bool.false_eq_true, ↓reduceIte] at hxl hyl
  omega

end CollarScan
end TNLean.PEPS.AreaLaw.Scan

end

section

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

/-- Both positive-depth comparison thresholds stay below the original collar
depth throughout the fill horizon. Source: OpenAI area-law manuscript,
`08-scanner.tex`, `scanner:fronts`, lines 83–124, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem front_comparison_thresholds_le {V I : Type*}
    (S : CollarScan V I) (g : Fin S.K) (r : Fin S.m) {t L : ℕ}
    (hn : 0 < S.n) (ht : t ≤ S.n * S.m) (hL : 8 * S.K * S.m ≤ L) :
    S.front g r t false - 1 ≤ (L : ℤ) ∧
      -S.front g r t true ≤ (L : ℤ) := by
  have hupper := S.upper_le g r hL
  have hshift : ((fillCount t false / S.n : ℕ) : ℤ) ≤ (S.m : ℤ) := by
    exact_mod_cast fillCount_div_le_window hn ht false
  simp only [front, nominalFront, initialFront, lower, upper, Bool.false_eq_true,
    ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hupper ⊢
  have hfar : 0 ≤ ((fillCount t true / S.n : ℕ) : ℤ) := Int.natCast_nonneg _
  omega

end TNLean.PEPS.AreaLaw.Scan.CollarScan

end

section

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

/-- Both actual deterministic comparison fronts select members of the same
finite prefix family, fixed before the band, offset and round are chosen. -/
theorem front_positiveDepthPrefix_mem_fixed_family {V I : Type*}
    (S : CollarScan V I) {L : ℕ} (hn : 0 < S.n) (hL : 8 * S.K * S.m ≤ L) :
    let Q := fun i : Fin (L + 1) ↦ positiveDepthPrefix S.A S.depth (i.val : ℤ)
    ∀ (g : Fin S.K) (r : Fin S.m) (t : ℕ), t ≤ S.n * S.m →
      positiveDepthPrefix S.A S.depth (S.front g r t false - 1) ∈ Set.range Q ∧
      positiveDepthPrefix S.A S.depth (-S.front g r t true) ∈ Set.range Q := by
  dsimp only
  intro g r t ht
  have hfront := S.front_comparison_thresholds_le g r hn ht hL
  exact ⟨positiveDepthPrefix_mem_range_fin_of_le S.A S.depth hfront.1,
    positiveDepthPrefix_mem_range_fin_of_le S.A S.depth hfront.2⟩

end TNLean.PEPS.AreaLaw.Scan.CollarScan

end
