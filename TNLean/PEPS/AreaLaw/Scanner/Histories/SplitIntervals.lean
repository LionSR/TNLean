/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Dyadic.CellCounting
public import TNLean.PEPS.AreaLaw.Scanner.Histories.BandStatus
import TNLean.PEPS.AreaLaw.Scanner.Histories.GoodSampling

/-!
# Unconditional split intervals

Actual old and completed histories confine a splitting ball's anchor to the
interval from `front-r₀` to `front+D+2r₀`. The upper bound uses unconditional
assigned-site lead. The lower bound uses the consumed deterministic rows.
For the induced lattice graph, depth variation and containment in the chosen
color follow from actual ambient depth and cut clearance.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, lines 274–284, at `openai/math@adc7f124`.
-/

@[expose] public section

open ManyBody (ambientDilation planeDomainGraph ambientDepth supDist)

namespace TNLean.PEPS.AreaLaw.Scan

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]

namespace CollarScan

variable (S : CollarScan V I)

omit [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I] in
/-- At a fixed front time, an anchor can reach at most one band on a fixed side,
even when the two histories have different offsets. The separation is uniform
in time because deterministic front advances do not depend on the band. -/
theorem split_interval_band_unique {g g' r r' k a b : ℕ} {z : ℤ}
    (hm : 0 < S.m) (hwidth : a + b ≤ S.m) (hr : r < S.m) (hr' : r' < S.m)
    (side : Bool)
    (h : S.front g r k side - a ≤ z ∧ z ≤ S.front g r k side + b)
    (h' : S.front g' r' k side - a ≤ z ∧ z ≤ S.front g' r' k side + b) : g = g' := by
  by_contra hne
  have hg : (g : ℤ) + 1 ≤ g' ∨ (g' : ℤ) + 1 ≤ g := by omega
  have hm' : (0 : ℤ) < S.m := by exact_mod_cast hm
  have hw' : (a : ℤ) + b ≤ S.m := by exact_mod_cast hwidth
  have hr0 : (0 : ℤ) ≤ r := by positivity
  have hr0' : (0 : ℤ) ≤ r' := by positivity
  have hr1 : (r : ℤ) < S.m := by exact_mod_cast hr
  have hr1' : (r' : ℤ) < S.m := by exact_mod_cast hr'
  cases side <;>
    simp only [front, nominalFront, initialFront, lower, upper, Bool.false_eq_true,
      ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h h'
  all_goals rcases hg with hg | hg <;> nlinarith only [hwidth, hr, h, h', hg, hr']

omit [Fintype I] [LinearOrder I] in
/-- Every split of a status in the induced lattice graph has its anchor in a narrow
interval, without goodness. Ambient row counts and physical cut clearance
discharge the geometric hypotheses. -/
theorem IsBandStatus.split_anchor_bounds {Λ T : Finset (ℤ × ℤ)} (hT : T.Nonempty)
    {S : CollarScan ↥Λ I} (hgraph : S.graph = planeDomainGraph Λ)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val) {t L : ℕ}
    {g : Fin S.K} {r : Fin S.m} {σ : PhysicalPartition ↥Λ} (hσ : S.IsBandStatus g r t σ)
    (hn : 0 < S.n) (hL : 8 * S.K * S.m ≤ L)
    (hrows : ∀ d : ℕ, 1 ≤ d → d ≤ L →
      (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n)
    (hclear : ∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
      ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) {side : Bool} {i : I}
    (hsplit : (S.ball i ∩ receiving σ side).Nonempty ∧ (S.ball i ∩ middle σ).Nonempty) :
    S.front g r t side - S.r₀ ≤ orientedDepth S.depth side (S.anchor i) ∧
      orientedDepth S.depth side (S.anchor i) ≤ S.front g r t side + S.D + 2 * S.r₀ := by
  have hvar := S.abs_depth_sub_anchor_le_planeDomainGraph_of_mem_ball hT hgraph hdepth
  have hv (x : ↥Λ) (hx : x ∈ S.ball i) :
      |orientedDepth S.depth side x - orientedDepth S.depth side (S.anchor i)| ≤ S.r₀ := by
    cases side <;>
      simpa only [orientedDepth, Bool.false_eq_true, ↓reduceIte, neg_sub_neg, abs_sub_comm]
        using hvar i x hx
  have hball := hσ.ball_subset hT hgraph hdepth hclear hL hsplit.2
  obtain ⟨⟨y, hy⟩, ⟨x, hx⟩⟩ := hsplit
  obtain ⟨hxb, hxm⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyb, hyr⟩ := Finset.mem_inter.mp hy
  have hxm := (Finset.mem_filter.mp hxm).2
  have hlow := hσ.front_le hn side x
    (depthRow_length_le_of_ambientRows hT hdepth hrows (hσ.depth_bounds hL hxm)) hxm
  have hupp := hσ.lead hvar side y (hball hyb) (Finset.mem_filter.mp hyr).2
  have hxv := abs_le.mp (hv x hxb)
  have hyv := abs_le.mp (hv y hyb)
  omega

end CollarScan

end TNLean.PEPS.AreaLaw.Scan
