/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.Equality
public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.Deletion
import QICLean.Analysis.Order.WeylMonotonicity

/-!
# Reducing a spectral test to one inactive site

If disabling more sites only raises the energy, it suffices to check
the sectors with exactly one inactive site. This removes the number
of sites from the exponent in the count of required sector tests.
Neither a small ground degeneracy nor a common kernel is needed.
These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody

open SiteExtension

variable {V : Type*} [Fintype V] [DecidableEq V] {X Y : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] [∀ v, DecidableEq (X v)]
  [∀ v, DecidableEq (Y v)] {U : (v : V) → Matrix (Y v) (X v) ℂ}
  {ι : Type*} [Fintype ι] {T : ι → Finset V} {Φ : Interaction X T}
  {c : ι → ℝ} {b : V → Bool} {E Δ : ℝ}

namespace SiteExtension

/-- Keep every site active apart from `v`. -/
def exceptSite (v u : V) : Bool := decide (u ≠ v)

theorem activeSites_exceptSite (v : V) : activeSites (exceptSite v) = {v}ᶜ := by
  ext
  simp [activeSites, exceptSite]

omit [Fintype V] in
theorem exceptSite_ne_all (v : V) : exceptSite v ≠ fun _ ↦ true := by
  intro h
  simpa [exceptSite] using congrFun h v

omit [∀ v, DecidableEq (X v)] [∀ v, DecidableEq (Y v)] in
/-- An inactive site contributes precisely its number of new local states. -/
theorem sectorDimension_exceptSite (X Y : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, Fintype (Y v)] (v : V) :
    sectorDimension X Y (exceptSite v) =
      (Fintype.card (Y v) - Fintype.card (X v)) * ∏ u ∈ univ.erase v, Fintype.card (X u) := by
  unfold sectorDimension
  rw [← mul_prod_erase _ _ (mem_univ v)]
  congr 1
  · simp [exceptSite]
  · exact prod_congr rfl fun u hu ↦ by simp [exceptSite, (mem_erase.mp hu).1]

omit [∀ v, DecidableEq (X v)] [∀ v, DecidableEq (Y v)] in
/-- For a condition inherited on disabling further sites, test only
one-site omissions at sites that actually grow. -/
theorem forall_inactive_iff [∀ v, Nonempty (X v)] {P : (V → Bool) → Prop}
    (h : ∀ b v, v ∉ activeSites b → P (exceptSite v) → P b) :
    (∀ b : V → Bool, b ≠ (fun _ ↦ true) → sectorDimension X Y b ≠ 0 → P b) ↔
    ∀ v, Fintype.card (X v) < Fintype.card (Y v) → P (exceptSite v) := by
  constructor
  · intro ha v hv
    refine ha _ (exceptSite_ne_all v) ?_
    rw [sectorDimension_exceptSite]
    exact (mul_pos (Nat.sub_pos_of_lt hv)
      (prod_pos fun _ _ ↦ Fintype.card_pos)).ne'
  · intro ha b hb hs
    obtain ⟨v, hv, he⟩ := exists_inactive_of_ne_all hb hs
    exact h b v hv (ha v he)

end SiteExtension

/-- The scalar cost of omitting one site counts each incident term. -/
theorem incidentWeight_exceptSite (T : ι → Finset V) (v : V) (c : ι → ℝ) :
    incidentWeight T (activeSites (exceptSite v)) c = ∑ i with v ∈ T i, c i := by
  rw [activeSites_exceptSite, incidentWeight, sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  have he : T i ⊆ {v}ᶜ ↔ v ∉ T i := by simp [subset_iff]
  simp only [he, ite_not]

omit [Fintype V] in
/-- Disabling more sites can only increase a nonnegative incident weight. -/
theorem incidentWeight_antitone (T : ι → Finset V) (hc : ∀ i, 0 ≤ c i) :
    Antitone fun D ↦ incidentWeight T D c := by
  intro A B hab
  refine sum_le_sum fun i _ ↦ ?_
  split
  · split <;> simp [hc]
  · rename_i hi
    rw [ite_eq_right fun ha ↦ hi (ha.trans hab)]

namespace Interaction

/-- Upper penalties make energies monotone as active sites are removed. -/
theorem replaceInactive_anti (hc : ∀ i, Φ.term i ≤ (c i : ℂ) • 1)
    {a b : V → Bool} (hab : activeSites a ⊆ activeSites b) :
    (Φ.replaceInactive c b).hamiltonian ≤ (Φ.replaceInactive c a).hamiltonian := by
  refine sum_le_sum fun i _ ↦ ?_
  simp only [replaceInactive]
  by_cases ha : ∀ v ∈ T i, a v = true
  · have hb (v) (hv : v ∈ T i) : b v = true :=
      (mem_filter.mp (hab (mem_filter.mpr ⟨mem_univ _, ha v hv⟩))).2
    rw [ite_eq_left ha, ite_eq_left hb]
  · rw [ite_eq_right ha]
    split
    · exact hc i
    · exact le_rfl

/-- **One test per enlarged site**, for arbitrary degenerate or frustrated
ground spaces. The gap and the full ground space are retained together
exactly when each one-site omission starts above the given gap. -/
theorem isGapped_and_eq_map_extendSites_iff_single [∀ v, Nonempty (X v)]
    (hU : ∀ v, (U v).IsIsometry)
    (hh : ∀ i, (Φ.term i).IsHermitian) (hc : ∀ i, Φ.term i ≤ (c i : ℂ) • 1)
    (hΔ : 0 < Δ) :
    IsGapped (Φ.extendSites U c).hamiltonian E Δ ∧
      groundSpace (Φ.extendSites U c).hamiltonian E =
        Submodule.map (toEuclideanLin (piKronecker U)) (groundSpace Φ.hamiltonian E) ↔
    IsGapped Φ.hamiltonian E Δ ∧
      ∀ v, Fintype.card (X v) < Fintype.card (Y v) →
        ∀ j, E + Δ ≤ (isHermitian_hamiltonian
          (isHermitian_replaceInactive_term hh c (exceptSite v))).eigenvalues j := by
  rw [isGapped_and_eq_map_extendSites_iff hU hh c hΔ]
  refine and_congr_right fun _ ↦ forall_inactive_iff ?_
  intro b v hv h j
  refine (h j).trans (IsHermitian.eigenvalues_mono _ _ (replaceInactive_anti hc ?_) j)
  simp [activeSites_exceptSite, subset_iff, hv]

end Interaction

end ManyBody
