/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Scanner.Histories.DesignatedDilution
import TNLean.PEPS.AreaLaw.Collar.FillCoverage

/-!
# Terminal splitting of actual designated supports

The source terminal split is a physical partition condition: a support meets
the middle and exactly one receiving side in one band, and is contained in a
single part in every other band. This is different from crossing the entropy
cut obtained by removing the fixed inner target from the near side.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, Lemma 9.1(1), and `06-transport.tex`, lines 336–352,
at `openai/math@adc7f124`.
-/

@[expose] public section

open ManyBody (designatedSupport)

open ManyBody (ambientDilation planeDomainGraph ambientDepth supDist)

namespace TNLean.PEPS.AreaLaw.Scan

variable {V I : Type*} [Fintype V] [DecidableEq V]

/-- A support splits exactly one physical band and one of its receiving sides;
in every other band the entire support belongs to one part. -/
def IsTerminalSplit {K : ℕ} (σ : Fin K → PhysicalPartition V)
    (support : Finset V) (g : Fin K) (side : Bool) : Prop :=
  (support ∩ middle (σ g)).Nonempty ∧
    (support ∩ receiving (σ g) side).Nonempty ∧
    Disjoint support (receiving (σ g) (!side)) ∧
    ∀ g' ≠ g, ∃ part : Option Bool, ∀ x ∈ support, σ g' x = part

namespace CollarScan

/-- Within the source horizon, a designated support has at most one actual
splitting band and side. The hypotheses are ambient geometry and source scales. -/
theorem designatedSplitIncidence_unique_planeDomainGraph
    {Λ T : Finset (ℤ × ℤ)} {hT : T.Nonempty}
    {S : CollarScan ↥Λ I} {t L : ℕ} (hS : S.PrefixGeometry hT L) (ht : t ≤ S.n * S.m)
    (hclear : ∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
      ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ))
    {offset : Fin S.K → Fin S.m} {σ : Fin S.K → PhysicalPartition ↥Λ}
    (hσ : ∀ g, S.IsBandStatus g (offset g) t (σ g))
    {g g' : Fin S.K} {side side' : Bool} {i : I}
    (hs : S.designatedSplitIncidence (σ g) L i side)
    (hs' : S.designatedSplitIncidence (σ g') L i side') :
    g = g' ∧ side = side' :=
  S.front_intervals_unique offset hS.n_pos ht hS.radius_le hS.one_le_D hS.width_le
    g g' side side' (S.depth (S.anchor i))
    ((hσ g).incidence_anchor_bounds hS hclear hs)
    ((hσ g').incidence_anchor_bounds hS hclear hs')

/-- Every site of a ball meeting one band's actual middle is in the initial near
side of each later band, or the initial far side of each earlier band. -/
theorem IsBandStatus.ball_other_band_initial_part {S : CollarScan V I} {g : Fin S.K}
    {r : Fin S.m} {t : ℕ} {σ : PhysicalPartition V} (hσ : S.IsBandStatus g r t σ)
    {g' : Fin S.K} (r' : Fin S.m) (hgg : g' ≠ g) {i : I} (hr : S.r₀ ≤ S.m)
    (hball : S.ball i ⊆ S.A)
    (hdepth : ∀ x ∈ S.ball i, |S.depth x - S.depth (S.anchor i)| ≤ S.r₀)
    (hmid : (S.ball i ∩ middle σ).Nonempty) :
    ∀ x ∈ S.ball i,
      initialPartition S.A S.depth (S.lower g' r') (S.upper g' r') x =
        some (decide (g' < g)) := by
  obtain ⟨y, hy⟩ := hmid
  obtain ⟨hyb, hym⟩ := Finset.mem_inter.mp hy
  have hi := hσ.initial_none (Finset.mem_filter.mp hym).2
  have hlow := (initial_middle_depth S.A S.depth _ _ hi false).2
  have hupp := (initial_middle_depth S.A S.depth _ _ hi true).2
  have hyv := abs_le.mp (hdepth y hyb)
  have ho : (r.val : ℤ) < S.m := by exact_mod_cast r.isLt
  have ho' : (r'.val : ℤ) < S.m := by exact_mod_cast r'.isLt
  have ho0 : (0 : ℤ) ≤ r.val := by positivity
  have ho0' : (0 : ℤ) ≤ r'.val := by positivity
  have hrr : (S.r₀ : ℤ) ≤ S.m := by exact_mod_cast hr
  have hm : (0 : ℤ) < S.m := by exact_mod_cast (Nat.zero_lt_of_lt r.isLt)
  simp only [initialFront, orientedDepth, lower, upper, Bool.false_eq_true,
    ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hlow hupp
  intro x hx
  have hxv := abs_le.mp (hdepth x hx)
  have hxA := hball hx
  rcases lt_or_gt_of_ne hgg with hbefore | hafter
  · have horder : (g'.val : ℤ) + 1 ≤ g.val := by exact_mod_cast hbefore
    have hhigh : S.upper g' r' < S.depth x := by
      simp only [upper, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      nlinarith
    have hlo : S.lower g' r' ≤ S.upper g' r' := by
      simp only [lower, upper]; omega
    simp [initialPartition, hxA, show ¬ S.depth x ≤ S.lower g' r' by omega,
      hhigh, hbefore]
  · have horder : (g.val : ℤ) + 1 ≤ g'.val := by exact_mod_cast hafter
    have hsmall : S.depth x ≤ S.lower g' r' := by
      simp only [lower, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      nlinarith
    simp [initialPartition, hxA, hsmall, show ¬ g' < g by omega]

/-- An actual designated split incidence satisfies the full physical terminal
split definition: exactly one receiving side, and a single part in every other band. -/
theorem designatedSplitIncidence_isTerminalSplit_planeDomainGraph
    {Λ T : Finset (ℤ × ℤ)} {hT : T.Nonempty}
    {S : CollarScan ↥Λ I} {t L : ℕ} (hS : S.PrefixGeometry hT L) (ht : t ≤ S.n * S.m)
    (hclear : ∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
      ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ))
    {offset : Fin S.K → Fin S.m} {σ : Fin S.K → PhysicalPartition ↥Λ}
    (hσ : ∀ g, S.IsBandStatus g (offset g) t (σ g))
    {g : Fin S.K} {side : Bool} {i : I}
    (hs : S.designatedSplitIncidence (σ g) L i side) :
    IsTerminalSplit σ
      (designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i)) g side := by
  have hr := hS.radius_le
  have hD := hS.width_le
  have heq := (hσ g).designatedSupport_eq_ball hS.bands_le hs
  have hm : (S.ball i ∩ middle (σ g)).Nonempty := by simpa only [heq] using hs.2
  refine ⟨hs.2, hs.1, ?_, fun g' hgg ↦ ⟨some (decide (g' < g)), fun x hx ↦ ?_⟩⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hxside
    have he := (designatedSplitIncidence_unique_planeDomainGraph hS ht hclear hσ hs
      ⟨⟨x, Finset.mem_inter.mpr ⟨hx, hxside⟩⟩, hs.2⟩).2
    cases side <;> simp at he
  · rw [heq] at hx
    exact (hσ g').initial x _ ((hσ g).ball_other_band_initial_part (offset g') hgg (by omega)
      ((hσ g).ball_subset hT hS.graph hS.depth hclear hS.bands_le hm)
      (S.abs_depth_sub_anchor_le_planeDomainGraph_of_mem_ball hT hS.graph hS.depth i) hm x hx)

end CollarScan
end TNLean.PEPS.AreaLaw.Scan
