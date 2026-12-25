/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Regular.RegularTwistedRegionEntropy
import TNLean.PEPS.Injectivity.Entropy.LabelledBondCutDensity
import TNLean.PEPS.Tensor.GraphState.GraphBondContraction
import QICLean.Channel.Schmidt.MaximalOverlap

/-!
# Entropy of twisted cuts of a graph state

The edges of a simple graph, directed to the larger endpoint, are a special family of labelled
bonds, so the common reduced density of twisted networks with parallel bonds applies to them.
Across a cut whose region is connected and whose complement has a common connected untwisted
subgraph, every nonzero superposition of complementary-twist contractions, and in particular the
untwisted cut state, has a flat normalized reduced density of rank `|G|^n` and entropy
`n * log |G|`. The density is written explicitly through the boundary map of the region.

**Scope restriction (finite complementary twists and regular bonds):** the region is connected,
all twists are trivial on edges incident to it, and a common untwisted subgraph is connected in
the complement. See `docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.

Source: Schuch, Cirac, and Pérez-García, arXiv:1001.3807, proof of Theorem 6.9
(`Papers/1001.3807/paper_v3.tex`, lines 2043–2076).

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

open ManyBody (Edge)
open scoped BigOperators Matrix ComplexOrder
open Matrix
open TNLean.Network.DependentBondNetwork (Endpoint IncidentEndpoint endpointVertex)

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ Δ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {S : Type*} [Fintype S]

/-- The bond end of an incident edge at `v`, an edge being directed to its larger vertex. -/
private def incidentEnd {v : V} (f : IncidentEdge Γ v) :
    IncidentEndpoint (fun e : Edge Γ ↦ e.val.1) (fun e ↦ e.val.2) v :=
  ⟨(f.val, decide (v = f.val.val.2)), by
    by_cases h : v = f.val.val.2
    · simp [endpointVertex, ← h]
    · simpa [endpointVertex, h] using f.property.resolve_right (Ne.symm h)⟩

omit [Fintype V] [DecidableRel Γ.Adj] in
private theorem incidentEnd_surjective (v : V) :
    Function.Surjective (incidentEnd (Γ := Γ) (v := v)) := by
  rintro ⟨⟨e, b⟩, h⟩
  cases b
  · refine ⟨⟨e, Or.inl h⟩, Subtype.ext (Prod.ext rfl ?_)⟩
    have h1 : e.val.1 = v := h
    exact decide_eq_false fun h2 ↦ (ne_of_lt e.property.1) (h1.trans h2)
  · exact ⟨⟨e, Or.inr h⟩, Subtype.ext (Prod.ext rfl (decide_eq_true (Eq.symm h)))⟩

/-- A site tensor of the graph as a tensor in the labels of its bond ends. -/
private def endpointSite (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (v : V)
    (η : IncidentEndpoint (fun e : Edge Γ ↦ e.val.1) (fun e ↦ e.val.2) v → G) : Fin d → ℂ :=
  a v fun f ↦ η (incidentEnd f)

/-- The twisted cut of the graph state is the cut of the labelled-bond network. -/
private theorem regularPhysicalCutMatrix_eq_twistedCutMatrix
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (u : Edge Γ → G) (R : Finset V) :
    regularPhysicalCutMatrix (regularTwistedSite a u) R =
      twistedCutMatrix (fun e : Edge Γ ↦ e.val.1) (fun e ↦ e.val.2) (endpointSite a) u R := by
  ext σ τ
  let ends (θ : Edge Γ → G) : Endpoint (Edge Γ) → G := fun p ↦ if p.2 then u p.1 * θ p.1 else θ p.1
  have hends (θ : Edge Γ → G) (v : V) (s : Fin d) :
      endpointSite a v (siteBondLabels _ _ (ends θ) v) s =
        regularTwistedSite a u v (fun f ↦ θ f.val) s :=
    congrArg (a v · s) (funext fun f ↦ by
      simp [ends, siteBondLabels, incidentEnd, regularTwistedLabels])
  rw [regularPhysicalCutMatrix, stateCoeff_groupBondTensor_eq_graphBondNetwork, graphBondNetwork,
    twistedCutMatrix, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun θ _ ↦ ends θ) (fun β _ e ↦ β (e, false))
    (fun θ _ ↦ by simp [IsTwistedBondConfig, ends]) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ by simp [ends]) (fun β hβ ↦ ?_) (fun θ _ ↦ ?_)
  · funext ⟨e, b⟩
    cases b
    · simp [ends]
    · simpa [ends] using ((Finset.mem_filter.mp hβ).2 e).symm
  · rw [← Finset.prod_mul_prod_compl R, ← Finset.prod_coe_sort R, ← Finset.prod_coe_sort Rᶜ]
    congr 1
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [hends]; congr 1; simp [assembleRegionσ, v.property]
    · refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun v ↦ by simp) _ _ fun v ↦ ?_
      have hv := Finset.mem_compl.mp v.property
      rw [hends]; simp only [assembleRegionσ, dite_eq_right hv]; rfl

omit [DecidableRel Γ.Adj] [Fintype V] [Group G] [Fintype G] [DecidableEq G] in
/-- A function on the vertices is constant on a connected set when it agrees along its edges. -/
private theorem eq_of_connected {H : SimpleGraph V} (hH : H ≤ Γ) {S : Finset V}
    (hS : (H.induce (S : Set V)).Connected) {k : V → G}
    (hk : ∀ f : Edge Γ, H.Adj f.val.1 f.val.2 → f.val.1 ∈ S → f.val.2 ∈ S → k f.val.1 = k f.val.2)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) : k x = k y := by
  obtain ⟨p⟩ := hS.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  suffices ∀ {x y : (S : Set V)}, (H.induce (S : Set V)).Walk x y → k x.val = k y.val from this p
  intro x y p
  induction p with
  | nil => rfl
  | @cons x y z hxy _ ih =>
    refine Eq.trans ?_ ih
    have hadj : H.Adj x.val y.val := hxy
    rcases lt_or_gt_of_ne hadj.ne with h | h
    · exact hk ⟨(x.val, y.val), h, hH hadj⟩ hadj x.property y.property
    · exact (hk ⟨(y.val, x.val), h, hH hadj.symm⟩ hadj.symm y.property x.property).symm

omit [DecidableEq G] in
/-- The bonds of a simple graph as an instance of the labelled-bond statement
`exists_twistedCutMatrix_common_density`: across a cut with connected region, all nonzero
superpositions of contractions whose twists vanish at the region and on a connected subgraph of
the complement have one common normalized reduced density.
Source: SCP10, Theorem 6.9, proof, lines 2043–2076. -/
theorem exists_regularTwistedCut_common_density (n : ℕ)
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v)) (regularSiteMap (a v)))
    (R : Finset V) (hR : (Γ.induce (R : Set V)).Connected)
    (hΔ : Δ ≤ Γ) (hRc : (Δ.induce ((Finset.univ \ R : Finset V) : Set V)).Connected)
    (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin (n + 1)) :
    ∃ ρ : Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) R) ℂ,
      ∀ {S : Type*} [Fintype S] (u : S → Edge Γ → G)
        (_ : ∀ s f, ManyBody.IsRegionIncidentEdge R f → u s f = 1)
        (_ : ∀ s (f : Edge Γ), Δ.Adj f.val.1 f.val.2 → f.val.1 ∉ R → f.val.2 ∉ R → u s f = 1)
        (w : S → ℂ),
        let M := ∑ s, w s • regularPhysicalCutMatrix (regularTwistedSite a (u s)) R
        M ≠ 0 → 0 < (M * Mᴴ).trace ∧ (M * Mᴴ).trace⁻¹ • (M * Mᴴ) = ρ := by
  classical
  choose c hc hgram using fun v ↦ (ha v).exists_regularSiteGram
  obtain ⟨o⟩ := hR.nonempty
  obtain ⟨o'⟩ := hRc.nonempty
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨ρ, -, -, -, -, -, hρ⟩ := exists_twistedCutMatrix_common_density
    (tail := fun e : Edge Γ ↦ e.val.1) (head := fun e ↦ e.val.2) (a := endpointSite a)
    (c := fun v ↦ c v / Fintype.card G) (fun v ↦ div_pos (hc v) hq)
    (fun v x η s ↦ (ha v).toIsGInjective.regularSiteMap_translation x _ s)
    (fun v η η' ↦ by
      rw [Finset.sum_congr rfl fun s _ ↦ mul_comm (endpointSite a v η s) _]
      refine (hgram v _ _).trans ?_
      rw [Complex.ofReal_div, Complex.ofReal_natCast]
      congr 1
      refine Fintype.sum_equiv (Equiv.inv G) _ _ fun x ↦
        ite_congr (propext ?_) (fun _ ↦ rfl) fun _ ↦ rfl
      rw [Equiv.inv_apply, eq_inv_smul_iff, eq_comm]
      exact (incidentEnd_surjective v).injective_comp_right.eq_iff (a := x • η) (b := η'))
    R o.property
    (fun k hk v hv ↦ eq_of_connected le_rfl hR (fun f _ h1 h2 ↦ hk f h1 h2) hv o.property)
    {u | (∀ f, ManyBody.IsRegionIncidentEdge R f → u f = 1) ∧
      ∀ f : Edge Γ, Δ.Adj f.val.1 f.val.2 → f.val.1 ∉ R → f.val.2 ∉ R → u f = 1}
    (fun u hu ↦ ⟨1, fun f h1 h2 ↦ by simp [hu.1 f (Or.inl h1)]⟩)
    (fun u hu u' hu' k hk ↦ by
      have hconst {x : V} (hx : x ∉ R) : k x = k o'.val :=
        eq_of_connected hΔ hRc (fun f hf h1 h2 ↦ by
          have h1 : f.val.1 ∉ R := by simpa using h1
          have h2 : f.val.2 ∉ R := by simpa using h2
          simpa [hu.2 f hf h1 h2, hu'.2 f hf h1 h2] using hk f h1 h2)
          (by simpa using hx) o'.property
      refine ⟨fun v ↦ if v ∈ R then k o'.val else k v, fun v hv ↦ ite_eq_right hv, fun f ↦ ?_⟩
      by_cases hf : ManyBody.IsRegionIncidentEdge R f
      · have hK (v : V) : (if v ∈ R then k o'.val else k v) = k o'.val := by
          split_ifs with h
          · rfl
          · exact hconst h
        simp only [hu.1 f hf, hu'.1 f hf, hK, one_mul, mul_one]
      · obtain ⟨h1, h2⟩ := not_or.mp hf
        simpa [h1, h2] using hk f h1 h2)
    ((Equiv.subtypeEquivRight fun f ↦ by
      simp only [IsCrossingBond, ManyBody.IsRegionBoundaryEdge]; tauto).trans e)
  refine ⟨ρ, fun u hu huΔ w ↦ ?_⟩
  simp_rw [regularPhysicalCutMatrix_eq_twistedCutMatrix]
  exact hρ u (fun s ↦ ⟨hu s, huΔ s⟩) w
/-- The normalized reduced density of the untwisted cut state, written through the boundary map
of the region. Source: SCP10, Theorem 6.9, proof, lines 2043–2076. -/
theorem regularPhysicalCutMatrix_normalized_reduced_of_connected (n : ℕ)
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v)) (regularSiteMap (a v)))
    (R : Finset V) (hRc : (Γ.induce ((Finset.univ \ R : Finset V) : Set V)).Connected)
    (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin (n + 1)) {cA : ℝ} (hcA : 0 < cA)
    (hM : (regularOpenRegionMatrix a R e)ᴴ * regularOpenRegionMatrix a R e =
      (cA : ℂ) • regularBoundaryProjector (n + 1)) :
    let M := regularPhysicalCutMatrix a R
    M ≠ 0 ∧ (M * Mᴴ).trace⁻¹ • (M * Mᴴ) =
      physicalRegularBoundaryDensity n
        (normalizedRegularBoundaryMap cA (regularOpenRegionMatrix a R e)) := by
  classical
  intro M
  obtain ⟨cB, hcB, hN⟩ := exists_positive_gram_regularOpenRegionMatrix_of_connected a ha
    (Finset.univ \ R) hRc ((regionBoundaryEdgeComplEquiv (G := Γ) R).symm.trans e)
  rw [← regularOpenComplementMatrix_eq_regularOpenRegionMatrix a R e] at hN
  have hρ := physicalRegularBoundarySchmidtMatrix_mul_conjTranspose n
    (normalizedRegularBoundaryMap cA (regularOpenRegionMatrix a R e)) _
    (normalizedRegularBoundaryMap_conjTranspose_mul n _ hcB hN)
  have htr := trace_physicalRegularBoundaryDensity n _
    (normalizedRegularBoundaryMap_conjTranspose_mul n _ hcA hM)
  rw [physicalRegularBoundarySchmidtMatrix_normalizedRegularBoundaryMap,
    ← regularPhysicalCutMatrix_eq_mul_projector_mul_transpose a
      (fun g v η s ↦ (ha v).toIsGInjective.regularSiteMap_translation g η s) R n e,
    conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hρ
  rw [← hρ, trace_smul, smul_eq_mul] at htr
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [show regularPhysicalCutMatrix a R = 0 from h] at htr
    simp at htr
  · rw [← hρ, eq_inv_of_mul_eq_one_left htr]

/-- A positive multiple of the coefficient vector of `M` has the normalized reduced density. -/
private theorem exists_pos_partialTraceRight_eq {P Q : Type*} [Fintype P] [Fintype Q]
    (M : Matrix P Q ℂ) {ρ : Matrix P P ℂ} (hpos : 0 < (M * Mᴴ).trace)
    (hρ : (M * Mᴴ).trace⁻¹ • (M * Mᴴ) = ρ) :
    ∃ z : ℝ, 0 < z ∧ partialTraceRight (vecMulVec ((z : ℂ) • fun p : P × Q ↦ M p.1 p.2)
      (star ((z : ℂ) • fun p : P × Q ↦ M p.1 p.2))) = ρ := by
  obtain ⟨hre, him⟩ := Complex.lt_def.mp hpos
  have ht : (((M * Mᴴ).trace.re : ℝ) : ℂ) = (M * Mᴴ).trace := Complex.ext rfl him
  refine ⟨(Real.sqrt (M * Mᴴ).trace.re)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hre), ?_⟩
  rw [Matrix.partialTraceRight_vecMulVec_eq]
  change (((Real.sqrt (M * Mᴴ).trace.re)⁻¹ : ℝ) : ℂ) • M *
    ((((Real.sqrt (M * Mᴴ).trace.re)⁻¹ : ℝ) : ℂ) • M)ᴴ = ρ
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← mul_inv, Real.mul_self_sqrt hre.le, Complex.ofReal_inv, ht, hρ]

/-- A finite linear combination of the actual physical contractions with complementary
regular-bond twists. -/
noncomputable def regularTwistedPhysicalCutSuperposition
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (u : S → Edge Γ → G)
    (w : S → ℂ) (R : Finset V) :=
  ∑ s, w s • regularPhysicalCutState (regularTwistedSite a (u s)) R

/-- For a connected region and a complement with a common connected untwisted subgraph,
every nonzero superposition of the actual twisted PEPS contractions has the same normalized
reduced density on the region. Its rank and entropy are \(|G|^n\) and \(n\log|G|\), respectively,
and its nonzero spectrum is flat. The common density comes from the labelled-bond statement,
its value from the untwisted state. Source: SCP10, the restricted finite-cut form of Theorem 6.9,
proof, lines 2043–2076. -/
theorem exists_normalization_regularTwistedPhysicalCutSuperposition (n : ℕ)
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v)) (regularSiteMap (a v)))
    (R : Finset V) (hR : (Γ.induce (R : Set V)).Connected)
    (u : S → Edge Γ → G)
    (hu : ∀ s f, ManyBody.IsRegionIncidentEdge R f → u s f = 1)
    (hΔ : Δ ≤ Γ) (hRc : (Δ.induce ((Finset.univ \ R : Finset V) : Set V)).Connected)
    (huΔ : ∀ s (f : Edge Γ), Δ.Adj f.val.1 f.val.2 →
      f.val.1 ∉ R → f.val.2 ∉ R → u s f = 1)
    (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin (n + 1)) :
    ∃ cA : ℝ, 0 < cA ∧
      (regularOpenRegionMatrix a R e).conjTranspose * regularOpenRegionMatrix a R e =
        (cA : ℂ) • regularBoundaryProjector (n + 1) ∧
      ∀ w : S → ℂ, regularTwistedPhysicalCutSuperposition a u w R ≠ 0 →
        ∃ z : ℝ, 0 < z ∧
          let ψ := (z : ℂ) • regularTwistedPhysicalCutSuperposition a u w R
          let ρ := partialTraceRight (vecMulVec ψ (star ψ))
          ρ = physicalRegularBoundaryDensity n
              (normalizedRegularBoundaryMap cA (regularOpenRegionMatrix a R e)) ∧
            star ψ ⬝ᵥ ψ = 1 ∧ ρ.rank = Fintype.card G ^ n ∧
            ρ * ρ = ((Fintype.card G : ℂ) ^ n)⁻¹ • ρ ∧
            vonNeumannEntropy ρ
              (posSemidef_vecMulVec_self_star ψ).partialTraceRight.isHermitian =
                (n : ℝ) * Real.log (Fintype.card G : ℝ) := by
  classical
  obtain ⟨cA, hcA, hM⟩ := exists_positive_gram_regularOpenRegionMatrix_of_connected a ha R hR e
  refine ⟨cA, hcA, hM, fun w hne ↦ ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_regularTwistedCut_common_density n a ha R hR hΔ hRc e
  obtain ⟨hne₀, h₀⟩ := regularPhysicalCutMatrix_normalized_reduced_of_connected n a ha R
    (hRc.mono fun _ _ h ↦ hΔ h) e hcA hM
  have h₁ := (hρ (S := PUnit) (fun _ _ ↦ 1) (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    (fun _ ↦ 1) (by simpa [regularTwistedSite_one] using hne₀)).2
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul, regularTwistedSite_one] at h₁
  let M := ∑ s, w s • regularPhysicalCutMatrix (regularTwistedSite a (u s)) R
  have hψ : regularTwistedPhysicalCutSuperposition a u w R = fun p ↦ M p.1 p.2 := by
    funext p
    simp [M, regularTwistedPhysicalCutSuperposition, regularPhysicalCutState, Matrix.sum_apply]
  obtain ⟨hpos, hdens⟩ := hρ u hu huΔ w fun h ↦ hne (by
    rw [hψ, show M = 0 from h]; rfl)
  rw [← h₁, h₀] at hdens
  have hA := normalizedRegularBoundaryMap_conjTranspose_mul n _ hcA hM
  obtain ⟨z, hz, hρz⟩ := exists_pos_partialTraceRight_eq M hpos hdens
  rw [← hψ] at hρz
  refine ⟨z, hz, hρz, ?_, ?_, ?_, ?_⟩
  · rw [dotProduct_comm, ← trace_vecMulVec, ← trace_partialTraceRight, hρz,
      trace_physicalRegularBoundaryDensity n _ hA]
  · rw [hρz, rank_physicalRegularBoundaryDensity n _ hA]
  · rw [hρz, physicalRegularBoundaryDensity_mul_self n _ hA]
  · exact (vonNeumannEntropy_congr hρz _ _).trans
      (vonNeumannEntropy_physicalRegularBoundaryDensity n _ hA)

omit [DecidableEq G] in
/-- Local regular isometry gives a normalized actual PEPS vector whose reduced state has
rank \(|G|^n\), flat nonzero spectrum, and entropy \(n\log|G|\), whenever the two sides of
the finite untwisted cut induce connected graphs
and there are \(n+1\) crossing bonds. No region Gram identity is assumed.
Source: SCP10, the connected untwisted case of the calculation in Theorem 6.9,
lines 2043–2076. -/
theorem exists_normalization_regularPhysicalCutState_of_connected
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v)) (regularSiteMap (a v)))
    (R : Finset V) (hR : (Γ.induce (R : Set V)).Connected)
    (hRc : (Γ.induce ((Finset.univ \ R : Finset V) : Set V)).Connected)
    (n : ℕ) (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin (n + 1)) :
    ∃ z : ℝ, 0 < z ∧
      let ψ := (z : ℂ) • regularPhysicalCutState a R
      let ρ := partialTraceRight (vecMulVec ψ (star ψ))
      star ψ ⬝ᵥ ψ = 1 ∧ ρ.rank = Fintype.card G ^ n ∧
        ρ * ρ = ((Fintype.card G : ℂ) ^ n)⁻¹ • ρ ∧
        vonNeumannEntropy ρ
          (posSemidef_vecMulVec_self_star ψ).partialTraceRight.isHermitian =
            (n : ℝ) * Real.log (Fintype.card G : ℝ) := by
  classical
  obtain ⟨cA, hcA, hM, hsup⟩ := exists_normalization_regularTwistedPhysicalCutSuperposition
    (S := Unit) (Δ := Γ) n a ha R hR (fun _ _ => 1) (fun _ _ _ => rfl) le_rfl hRc
    (fun _ _ _ _ _ => rfl) e
  have hEq : regularTwistedPhysicalCutSuperposition (S := Unit) a (fun _ _ => 1)
      (fun _ => 1) R = regularPhysicalCutState a R := by
    simp only [regularTwistedPhysicalCutSuperposition, Fintype.sum_unique, one_smul,
      regularTwistedSite_one]
  have hne : regularPhysicalCutState a R ≠ 0 := fun h ↦
    (regularPhysicalCutMatrix_normalized_reduced_of_connected n a ha R hRc e hcA hM).1
      (Matrix.ext fun σ τ ↦ congrFun h (σ, τ))
  obtain ⟨z, hz, -, hnorm, hrank, hidem, hent⟩ := hsup (fun _ => 1) (by rwa [hEq])
  exact ⟨z, hz, by simpa only [hEq] using hnorm, by simpa only [hEq] using hrank,
    by simpa only [hEq] using hidem, by simpa only [hEq] using hent⟩

end TNLean.PEPS
