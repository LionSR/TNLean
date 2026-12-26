/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Ferromagnet.AreaLaw
public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Sites.LocalNet
public import QICLean.ManyBody.Sites.RegionState

/-!
# Uniform area law in the physical spin basis

Use all single-spin thresholds, including the harmless constant thresholds.
A cut of the physical configuration space is an order isomorphism. The
corresponding observations separate the configurations and are supported on
their sites. The sole dimension bound is on the individual spins.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder InnerProductSpace Matrix.Norms.L2Operator
open Matrix ProbabilityTheory Real Finset

namespace ManyBody.Ferromagnet

variable {V : Type} [DecidableEq V] (X : V → Type) [∀ v, LinearOrder (X v)]

/-- The order on the two registers of a cut is the product order. -/
def cutOrderIso (A : Finset V) : Config X ≃o RegionConfig X A × ComplConfig X A where
  toEquiv := cutEquiv X A
  map_rel_iff' := by
    intro x y
    constructor
    · intro h i
      by_cases hi : i ∈ A
      · exact h.1 ⟨i, hi⟩
      · exact h.2 ⟨i, hi⟩
    · intro h
      exact ⟨fun i ↦ h i.val, fun i ↦ h i.val⟩

variable [Fintype V] [∀ v, Fintype (X v)]

omit [∀ v, LinearOrder (X v)] [Fintype V] in
private theorem threshold_budget {q : ℕ} (hsize : ∀ i, Fintype.card (X i) ≤ q)
    (P : V → Prop) [Fintype (Subtype P)] (x : V) :
    (univ.filter fun i : Σ v : Subtype P, X v.val ↦ i.1.val = x).card ≤ q := by
  classical
  by_cases hx : P x
  · let f : X x → (Σ v : Subtype P, X v.val) := fun t ↦ ⟨⟨x, hx⟩, t⟩
    have hsub : (univ.filter fun i : Σ v : Subtype P, X v.val ↦ i.1.val = x) ⊆
        univ.image f := by
      rintro ⟨⟨v, hv⟩, t⟩ h
      have he : v = x := (mem_filter.mp h).2
      subst v
      exact mem_image.mpr ⟨t, mem_univ _, rfl⟩
    exact ((card_le_card hsub).trans card_image_le).trans (by simpa using hsize x)
  · have hempty : (univ.filter fun i : Σ v : Subtype P, X v.val ↦ i.1.val = x) = ∅ :=
      filter_eq_empty_iff.mpr fun i _ h ↦ hx (h ▸ i.1.property)
    simp [hempty]

/-- Single-site thresholds belong to the physical singleton algebra. -/
theorem threshold_supported (i : V) (t : X i) :
    bitProjection (fun z : Config X ↦ decide (t ≤ z i)) ∈ supportedOperators X {i} := by
  apply diagonal_mem_supportedOperators
  intro σ τ h
  simp only [h i (mem_singleton_self _)]

/-- **Area law for ordered transverse spins.** Fix the global gap lower
bound, locality and graph growth parameters and the maximum spin dimension.
One constant then bounds the regional entropy in bits per crossing edge,
for every finite system and every cut. -/
theorem uniform_area_law {δ : ℝ} (hδ : 0 < δ) (R vR q kg : ℕ) (b₀ Kg : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (X : V → Type)
      [∀ v, LinearOrder (X v)] [∀ v, Fintype (X v)],
      (∀ i, Fintype.card (X i) ≤ q) →
      ∀ {L : Type} [Fintype L] {D : L → Finset V}
        {G : SimpleGraph V} {Φ : Interaction X D},
      G.Connected → IsUniformlyLocal G Φ R vR b₀ Kg kg →
      (∀ l, (Φ.term l).IsHermitian) → IsTransverseFerromagnet Φ.hamiltonian →
      ∀ {E : ℝ} {ψ : EuclideanSpace ℂ (Config X)}, ‖ψ‖ = 1 →
      IsGapped Φ.hamiltonian E δ → groundSpace Φ.hamiltonian E = Submodule.span ℂ {ψ} →
      ∀ A : Finset V, regionEntropy ψ A / log 2 ≤ K * (edgeBoundary G A).card := by
  obtain ⟨K, hK, H⟩ := uniform_area_law_of_observations hδ R vR q kg b₀ Kg
  refine ⟨K, hK, ?_⟩
  intro V _ _ X _ _ hsize L _ D G Φ hG hΦ hh hf E ψ hψ hg hl A
  let XA := fun i : {v // v ∈ A} ↦ X i.val
  let XB := fun i : {v // v ∉ A} ↦ X i.val
  exact H (𝓕 := supportedOperators X) hG hΦ hh hf hψ hg hl A (cutOrderIso X A)
    (siteThreshold XA) (siteThreshold XB) (fun i ↦ i.1.val) (fun i ↦ i.1.val)
    (fun i ↦ i.1.property) (fun i ↦ i.1.property)
    (threshold_budget X hsize (· ∈ A)) (threshold_budget X hsize (· ∉ A))
    (fun x y h ↦ siteThresholds_separate XA x y fun t _ ↦ h t)
    (fun x y h ↦ siteThresholds_separate XB x y fun t _ ↦ h t)
    (fun i ↦ threshold_supported X i.1.val i.2) (fun i ↦ threshold_supported X i.1.val i.2)

end ManyBody.Ferromagnet
