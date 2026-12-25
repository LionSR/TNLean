/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Scanner.Histories.DesignatedDilution
import TNLean.PEPS.AreaLaw.Scanner.Statuses.StatusContainment
import TNLean.PEPS.AreaLaw.Scanner.Histories.BandNesting
import TNLean.PEPS.AreaLaw.Scanner.Histories.ChargeAncestry

/-!
# Physical sizes of actual scan moves and split supports

Every induced-domain graph ball injects into its ambient sup-norm square.
A fill moves at most its one scheduled site, and a charge moves only the
selected ball's old middle part. A truncated designated support has the same
square bound only when it meets the actual middle and a receiving side:
then the variable truncation radius reduces to the base radius.

These bounds need neither goodness nor the row, clearance, or time-horizon
hypotheses. They concern physical sites only, before adding auxiliary factors.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`06-transport.tex`, lines 331–352, and `08-scanner.tex`, lines 125–137 and
225–233, at `openai/math@adc7f124`.

It also contains the following results.

* `TNLean.PEPS.AreaLaw.Scan.CollarScan.designatedSupport_eq_ball_of_state_not_constant`,
  `TNLean.PEPS.AreaLaw.Scan.CollarScan.designatedSupport_eq_ball_of_old_not_constant`: size of every
  non-contained actual designated support.
-/

@[expose] public section

open ManyBody (designatedSupport truncationRadius_eq_of_mem_crossingTerms)

section SubsystemSize

open ManyBody (ambientDilation planeDomainGraph abs_ambientDepth_sub_le_planeDomainGraph
  ambientDepth ambientDepth_le_iff_mem_ambientDilation ambientDepth_nonneg
  ambientDepth_eq_zero_of_mem)

namespace TNLean.PEPS.AreaLaw.Scan

/-- A finite graph-distance bound in an induced lattice domain implies membership
in the ambient square, including for domains with holes or disconnected components. -/
theorem mem_ambientDilation_singleton_of_planeDomainGraph_edist_le
    {Λ : Finset (ℤ × ℤ)} {x a : ↥Λ} {r : ℕ}
    (h : (planeDomainGraph Λ).edist x a ≤ (r : ℕ∞)) :
    x.val ∈ ambientDilation {a.val} r := by
  have hd := abs_ambientDepth_sub_le_planeDomainGraph {a.val} (Finset.singleton_nonempty _) h
  have hz : ambientDepth {a.val} (Finset.singleton_nonempty _) a.val = 0 :=
    ambientDepth_eq_zero_of_mem _ _ (Finset.mem_singleton_self _)
  rw [hz, sub_zero, abs_of_nonneg (ambientDepth_nonneg _ _ _)] at hd
  exact (ambientDepth_le_iff_mem_ambientDilation _ _ _ _).mp hd

/-- A graph ball has at most `(2r+1)²` physical sites. No geometric regularity
of the finite domain is required. -/
theorem card_planeDomainGraph_ball_le (Λ : Finset (ℤ × ℤ)) (a : ↥Λ) (r : ℕ) :
    (Finset.univ.filter fun x ↦ (planeDomainGraph Λ).edist a x ≤ (r : ℕ∞)).card ≤
      (2 * r + 1) ^ 2 := by
  classical
  calc
    _ ≤ (ambientDilation {a.val} r).card :=
      Finset.card_le_card_of_injOn Subtype.val
        (fun x hx ↦ mem_ambientDilation_singleton_of_planeDomainGraph_edist_le
          (by simpa only [SimpleGraph.edist_comm] using (Finset.mem_filter.mp hx).2))
        Subtype.val_injective.injOn
    _ ≤ (2 * r + 1) ^ 2 := by
      simpa using ManyBody.card_ambientDilation_le {a.val} r

variable {V I : Type*} [Fintype V] [DecidableEq V]

/-- A fill moves at most one site, including a blank or already assigned slot. -/
theorem card_fill_moved_le_one (A : Finset V) (depth : V → ℤ) (n : ℕ)
    (lo hi : ℤ) (k : ℕ) (σ : PhysicalPartition V) :
    (middle σ \ middle (fill A depth n lo hi k σ)).card ≤ 1 := by
  classical
  cases he : fillSlot A depth n lo hi (fillSide k) (fillCount k (fillSide k)) with
  | none => simp [fill, he]
  | some x =>
    simp only [fill, he, middle_sdiff_middle_assign]
    exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp)

namespace CollarScan

variable [Fintype I] [LinearOrder I]

omit [Fintype I] [LinearOrder I] in
/-- Every actual charge ball has the induced-lattice square bound. -/
theorem card_ball_le_planeDomainGraph {Λ : Finset (ℤ × ℤ)}
    (S : CollarScan ↥Λ I) (hgraph : S.graph = planeDomainGraph Λ) (i : I) :
    (S.ball i).card ≤ (2 * S.r₀ + 1) ^ 2 := by
  simpa only [ball, hgraph] using card_planeDomainGraph_ball_le Λ (S.anchor i) S.r₀

/-- The actual charge moves no more than its ball's middle intersection. Blank
slots and disabled charges move no sites. Both receiving sides are included. -/
theorem card_chargeStep_moved_le_planeDomainGraph {Λ : Finset (ℤ × ℤ)}
    (S : CollarScan ↥Λ I) (hgraph : S.graph = planeDomainGraph Λ)
    (g r k : ℕ) (c : Bool × Fin S.M) (σ : PhysicalPartition ↥Λ) :
    (middle σ \ middle (S.chargeStep g r k c σ)).card ≤ (2 * S.r₀ + 1) ^ 2 := by
  classical
  cases he : S.selected g r k c with
  | none => simp [chargeStep, he]
  | some i =>
    simp only [chargeStep, he, charge]
    split_ifs
    · rw [middle_sdiff_middle_assign]
      exact (Finset.card_le_card Finset.inter_subset_left).trans
        (S.card_ball_le_planeDomainGraph hgraph i)
    · simp

/-- A designated support splitting a completed status has base-radius size.
This makes no assertion about an arbitrary unsplit designated support. -/
theorem card_designatedSupport_le_of_state_split_planeDomainGraph
    {Λ : Finset (ℤ × ℤ)} (S : CollarScan ↥Λ I)
    (hgraph : S.graph = planeDomainGraph Λ) {k L : ℕ}
    (h : History S.K S.m S.M k) (g : Fin S.K) (side : Bool) (i : I)
    (hL : 8 * S.K * S.m ≤ L) (hs : S.designatedSplitIncidence (S.state h g) L i side) :
    (designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i)).card ≤
      (2 * S.r₀ + 1) ^ 2 := by
  rw [S.designatedSupport_eq_ball_of_state_split h g side i hL hs]
  exact S.card_ball_le_planeDomainGraph hgraph i

/-- A designated support splitting a pre-charge status has base-radius size.
The only scale assumption places the actual middle in the truncation set. -/
theorem card_designatedSupport_le_of_old_split_planeDomainGraph
    {Λ : Finset (ℤ × ℤ)} (S : CollarScan ↥Λ I)
    (hgraph : S.graph = planeDomainGraph Λ) {k L : ℕ}
    (h : History S.K S.m S.M k) (g : Fin S.K) (side : Bool) (i : I)
    (hL : 8 * S.K * S.m ≤ L)
    (hs : S.designatedSplitIncidence (S.oldChargeState h g) L i side) :
    (designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i)).card ≤
      (2 * S.r₀ + 1) ^ 2 := by
  rw [S.designatedSupport_eq_ball_of_split h g side i hL hs]
  exact S.card_ball_le_planeDomainGraph hgraph i

end CollarScan
end TNLean.PEPS.AreaLaw.Scan

end SubsystemSize

section SplitSupportSize

/-!
## Size of every non-contained actual designated support

Initial far-side assignments never change. Hence any site that is not on the
actual far side lies in the truncation set. If a designated support is not
contained in a single physical part, it contains such a site and a distinct
second site. It crosses the first site's singleton, which lies in the
truncation set, so the established crossing-radius theorem gives radius `r₀`.

Consequently the logarithmic dimension condition for a nonempty set of split
leaves does not need support compatibility again. In particular, no row,
clearance, good-history or time-horizon hypothesis is used for this size bound.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`03-quasilocal.tex`, lines 439–440 and 507–510; `06-transport.tex`, lines
336–352; and `08-scanner.tex`, lines 225–233, at `openai/math@adc7f124`.
-/

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
    (S : CollarScan V I)

omit [Fintype I] [LinearOrder I] in
private theorem designatedSupport_eq_ball_of_not_constant {L : ℕ}
    (g : Fin S.K) (r : Fin S.m) (σ : PhysicalPartition V) (i : I)
    (hL : 8 * S.K * S.m ≤ L)
    (hfar : ∀ x, initialPartition S.A S.depth (S.lower g r) (S.upper g r) x = some true →
      σ x = some true)
    (hnc : ¬ ∃ part : Option Bool, ∀ x ∈
      designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i), σ x = part) :
    designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i) = S.ball i := by
  classical
  have hex : ∃ x ∈ designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i),
      σ x ≠ some true := by
    by_contra hh
    push Not at hh
    exact hnc ⟨some true, hh⟩
  obtain ⟨x, hxD, hx⟩ := hex
  have hxT : x ∈ S.truncationSet L :=
    S.mem_truncationSet_of_not_far g r σ hL hfar hx
  have hey : ∃ y ∈ designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i),
      σ y ≠ σ x := by
    by_contra hh
    push Not at hh
    exact hnc ⟨σ x, hh⟩
  obtain ⟨y, hyD, hy⟩ := hey
  have hcross : () ∈ ManyBody.crossingTerms
      (fun _ : Unit ↦ designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i)) {x} := by
    refine ManyBody.mem_crossingTerms.mpr ⟨⟨x, hxD, by simp⟩, y, hyD, ?_⟩
    simpa using (fun he : y = x ↦ hy (congrArg σ he))
  exact (truncationRadius_eq_of_mem_crossingTerms (Finset.singleton_subset_iff.mpr hxT)
    hcross).2.2.trans (Finset.ext fun _ ↦ by simp [ball, ManyBody.mem_graphBall])

/-- At a completed status, any designated support not contained in one physical
part equals the radius-`r₀` ball. No support-classification assumption is needed. -/
theorem designatedSupport_eq_ball_of_state_not_constant {k L : ℕ}
    (h : History S.K S.m S.M k) (g : Fin S.K) (i : I)
    (hL : 8 * S.K * S.m ≤ L)
    (hnc : ¬ ∃ part : Option Bool, ∀ x ∈
      designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i), S.state h g x = part) :
    designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i) = S.ball i :=
  S.designatedSupport_eq_ball_of_not_constant g (h.1 g) (S.state h g) i hL
    (fun x hx ↦ S.bandState_of_initial_assigned g (h.1 g) k (fun t ↦ h.2 t g) x true hx) hnc

/-- The same radius reduction holds at a pre-charge status. -/
theorem designatedSupport_eq_ball_of_old_not_constant {k L : ℕ}
    (h : History S.K S.m S.M k) (g : Fin S.K) (i : I)
    (hL : 8 * S.K * S.m ≤ L)
    (hnc : ¬ ∃ part : Option Bool, ∀ x ∈
      designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i),
        S.oldChargeState h g x = part) :
    designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i) = S.ball i :=
  S.designatedSupport_eq_ball_of_not_constant g (h.1 g) (S.oldChargeState h g) i hL
    (fun _ hx ↦ S.oldChargeState_of_initial_assigned h g hx) hnc

end TNLean.PEPS.AreaLaw.Scan.CollarScan

end SplitSupportSize
