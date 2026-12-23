/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Injectivity.Boundary.BoundaryNormalization
import TNLean.PEPS.Injectivity.Boundary.RegularClosureSuperposition
import TNLean.PEPS.Tensor.GraphState.RegularOpenRegion
import TNLean.PEPS.Tensor.GraphState.RegularTwistedRegionGram
import TNLean.PEPS.Injectivity.Regular.RegularTwistedRegionProjectorCoordinates

/-!
# Entropy, isometry, and G-injectivity of finite regular PEPS regions

Connected regular-bond regions inherit a positive Gram factor, boundary-invariant
G-isometry, and G-injectivity from their local tensors. Across a cut whose region is
connected and whose complement has a common connected untwisted subgraph, every nonzero
superposition of complementary-twist contractions (and in particular the untwisted cut
state) has a flat normalized reduced density of rank `|G|^n` and entropy `n * log |G|`.

**Scope restriction (finite complementary twists and regular bonds):** the region is
connected, all twists are trivial on edges incident to it, and a common untwisted
subgraph is connected in the complement; the connected-region G-injectivity result uses
regular group coordinates. The source's arbitrary disk cut, torus disentangling, and
general semi-regular blocking arguments remain separate; see
`docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.

Source: Schuch, Cirac, and Pérez-García, arXiv:1001.3807, Lemmas 5.2 and 6.2 and the
proof of Theorem 6.9 (`Papers/1001.3807/paper_v3.tex`, lines 1318–1358, 1704–1716,
1825–1880, and 2043–2076).

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

open ManyBody (Edge)

section RegularRegionPrimitives

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {G : Type*} [Group G] [Fintype G]

/-- The positive Gram factor of a connected region: local factors, one free internal
label per internal edge, and one common regular translation. -/
noncomputable def regularRegionGramFactor (c : V → ℝ) (R : Finset V) : ℝ :=
  (∏ v : {v // v ∈ R}, c v.val) *
    (Fintype.card G : ℝ) ^ (Fintype.card {f : Edge Γ // f.val.1 ∈ R ∧ f.val.2 ∈ R} + 1) /
      (Fintype.card G : ℝ) ^ R.card

/-- Positive site factors yield a positive factor for the region contraction. -/
theorem regularRegionGramFactor_pos (c : V → ℝ) (R : Finset V)
    (hc : ∀ v ∈ R, 0 < c v) : 0 < regularRegionGramFactor (Γ := Γ) (G := G) c R := by
  have hG : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact div_pos (mul_pos (Finset.prod_pos fun v _ => hc v.val v.property) (pow_pos hG _))
    (pow_pos hG _)

omit [Group G] in
/-- The real Gram factor has exactly the complex scalar appearing in the Gram matrix. -/
theorem ofReal_regularRegionGramFactor (c : V → ℝ) (R : Finset V) :
    (regularRegionGramFactor (Γ := Γ) (G := G) c R : ℂ) =
      regularRegionGramScalar (Γ := Γ) (G := G) (fun v => (c v : ℂ)) R := by
  simp only [regularRegionGramFactor, regularRegionGramScalar, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_natCast]

variable {d : ℕ}

omit [Group G] in
/-- The complementary map uses the same crossing labels as the region map. -/
theorem regularOpenComplementMatrix_eq_regularOpenRegionMatrix
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (R : Finset V)
    {b : ℕ} (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin b) :
    regularOpenComplementMatrix a R e = regularOpenRegionMatrix a (Finset.univ \ R)
      ((regionBoundaryEdgeComplEquiv (G := Γ) R).symm.trans e) := by
  rfl

/-- The genuine finite PEPS vector expressed as a bipartite vector across the chosen cut. -/
noncomputable def regularPhysicalCutState
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (R : Finset V) :
    (RegionPhysicalConfig (d := d) R × RegionPhysicalConfig (d := d) (Finset.univ \ R)) → ℂ :=
  fun p => regularPhysicalCutMatrix a R p.1 p.2

variable [DecidableEq G]

/-- Local regular isometry makes the actual contraction of a connected region isometric
on its invariant boundary subspace, up to a positive factor. This includes regions with
no crossing bonds. Source: SCP10, connected untwisted contraction in Lemma 6.2 and
lines 1935–1957. -/
theorem exists_positive_gram_regularOpenRegionMatrix_of_connected
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v)) (regularSiteMap (a v)))
    (R : Finset V) (hR : (Γ.induce (R : Set V)).Connected) {b : ℕ}
    (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin b) :
    ∃ κ : ℝ, 0 < κ ∧
      (regularOpenRegionMatrix a R e).conjTranspose * regularOpenRegionMatrix a R e =
        (κ : ℂ) • regularBoundaryProjector b := by
  classical
  choose c hc hlocal using fun v => (ha v).exists_regularSiteGram
  have hM := regularOpenRegionMatrix_gram_of_connected a (fun v => (c v : ℂ)) R hR e
    (fun v η θ => hlocal v.val η θ)
  rw [← ofReal_regularRegionGramFactor] at hM
  exact ⟨regularRegionGramFactor (Γ := Γ) (G := G) c R,
    regularRegionGramFactor_pos c R (fun v _ => hc v), hM⟩

end TNLean.PEPS

end RegularRegionPrimitives

section RegularTwistedRegionEntropy

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ Δ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {S : Type*} [Fintype S]

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableRel Γ.Adj] in
/-- Twists trivial on edges incident to a region leave every site in the region unchanged. -/
theorem regularTwistedSite_eq_of_trivial_on_incident
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (u : Edge Γ → G)
    (R : Finset V) (hu : ∀ f : Edge Γ, ManyBody.IsRegionIncidentEdge R f → u f = 1)
    (v : V) (hv : v ∈ R) (η : IncidentEdge Γ v → G) (s : Fin d) :
    regularTwistedSite a u v η s = a v η s := by
  have hlabels : regularTwistedLabels u v η = η := by
    funext f
    have hf : ManyBody.IsRegionIncidentEdge R f.val := by
      rcases f.property with h | h
      · exact Or.inl (h.symm ▸ hv)
      · exact Or.inr (h.symm ▸ hv)
    simp only [regularTwistedLabels, hu f.val hf, one_mul, ite_self]
  exact congrArg (fun x => a v x s) hlabels

omit [DecidableEq G] in
/-- The actual region contraction is unchanged by complementary twists. -/
theorem regularTwistedOpenRegionMatrix_eq_of_trivial_on_incident
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (u : Edge Γ → G)
    (R : Finset V) (hu : ∀ f : Edge Γ, ManyBody.IsRegionIncidentEdge R f → u f = 1)
    {b : ℕ} (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin b) :
    regularTwistedOpenRegionMatrix a u R e = regularOpenRegionMatrix a R e := by
  classical
  ext σ x
  simp only [regularTwistedOpenRegionMatrix, regularOpenRegionMatrix_apply_group]
  apply Finset.sum_congr rfl
  intro η _
  split_ifs
  · apply Finset.prod_congr rfl
    intro v _
    exact regularTwistedSite_eq_of_trivial_on_incident a u R hu v.val v.property _ _
  · rfl

/-- A superposition of actual twisted cut vectors is the coefficient vector of the
fixed region map and the complementary superposition. -/
theorem regularClosureSuperpositionState_eq_twistedCut_sum (n : ℕ)
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (u : S → Edge Γ → G)
    (w : S → ℂ) (R : Finset V)
    (hu : ∀ s f, ManyBody.IsRegionIncidentEdge R f → u s f = 1)
    (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin (n + 1)) {c : ℂ}
    (hM : (regularOpenRegionMatrix a R e).conjTranspose * regularOpenRegionMatrix a R e =
      c • regularBoundaryProjector (n + 1)) :
    regularClosureSuperpositionState (regularOpenRegionMatrix a R e)
        (fun s => regularOpenComplementMatrix (regularTwistedSite a (u s)) R e) w =
      ∑ s, w s • regularPhysicalCutState (regularTwistedSite a (u s)) R := by
  classical
  rw [regularClosureSuperpositionState_eq_sum_of_gram n _ _ _ hM]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  funext p
  change _ = regularPhysicalCutMatrix (regularTwistedSite a (u s)) R p.1 p.2
  have hMu : regularOpenRegionMatrix (regularTwistedSite a (u s)) R e =
      regularOpenRegionMatrix a R e :=
    regularTwistedOpenRegionMatrix_eq_of_trivial_on_incident a (u s) R (hu s) e
  rw [regularPhysicalCutMatrix_eq_mul_transpose _ R e, hMu]

/-- A finite linear combination of the actual physical contractions with complementary
regular-bond twists. -/
noncomputable def regularTwistedPhysicalCutSuperposition
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (u : S → Edge Γ → G)
    (w : S → ℂ) (R : Finset V) :=
  ∑ s, w s • regularPhysicalCutState (regularTwistedSite a (u s)) R

/-- For a connected region and a complement with a common connected untwisted subgraph,
every nonzero superposition of the actual twisted PEPS contractions has the same normalized
reduced density on the region. Its rank and entropy are \(|G|^n\) and \(n\log|G|\), respectively,
and its nonzero spectrum is flat. All region and mixed Gram identities are derived from
local regular isometry. Source: SCP10, the restricted finite-cut form of Theorem 6.9,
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
  choose c hc hlocal using fun v => (ha v).exists_regularSiteGram
  let Rc := Finset.univ \ R
  let ec := (regionBoundaryEdgeComplEquiv (G := Γ) R).symm.trans e
  let N := fun s => regularOpenComplementMatrix (regularTwistedSite a (u s)) R e
  let k := fun s t => regularRegionGramScalar (Γ := Γ) (G := G) (fun v => (c v : ℂ)) Rc *
    ((∑ x : G, if ∀ f : Edge Γ, f.val.1 ∈ Rc → f.val.2 ∈ Rc → u s f * x = x * u t f
      then (1 : ℂ) else 0) / (Fintype.card G : ℂ))
  have hUntwisted : ∀ s (f : Edge Γ), Δ.Adj f.val.1 f.val.2 → u s f = 1 := by
    intro s f hf
    by_cases ht : f.val.1 ∈ R
    · exact hu s f (Or.inl ht)
    by_cases hh : f.val.2 ∈ R
    · exact hu s f (Or.inr hh)
    exact huΔ s f hf ht hh
  have hBoundary : ∀ s (f : Edge Γ), ManyBody.IsRegionBoundaryEdge Rc f → u s f = 1 := by
    intro s f hf
    exact hu s f (ManyBody.isRegionBoundaryEdge_touches R
      ((isRegionBoundaryEdge_compl_iff R f).mp hf))
  have hk : ∀ s t, regularBoundaryProjector (n + 1) * (N s).conjTranspose * N t *
      regularBoundaryProjector (n + 1) = k s t • regularBoundaryProjector (n + 1) := by
    intro s t
    have h := regularTwistedOpenRegionMatrix_projected_crossGram_of_connected
      a (fun v => (c v : ℂ)) Rc (u s) (u t) ec
      (fun v η θ => hlocal v.val η θ) hΔ hRc
      (fun f hf => ⟨hUntwisted s f hf, hUntwisted t f hf⟩)
      (fun f hf => ⟨hBoundary s f hf, hBoundary t f hf⟩)
    simpa only [N, regularOpenComplementMatrix_eq_regularOpenRegionMatrix,
      regularTwistedOpenRegionMatrix, Matrix.mul_assoc, k, ec, Rc] using h
  refine ⟨cA, hcA, hM, ?_⟩
  intro w hne
  have hψ := regularClosureSuperpositionState_eq_twistedCut_sum n a u w R hu e hM
  change regularClosureSuperpositionState (regularOpenRegionMatrix a R e) N w =
    regularTwistedPhysicalCutSuperposition a u w R at hψ
  have hne' : regularClosureSuperpositionState (regularOpenRegionMatrix a R e) N w ≠ 0 := by
    rwa [hψ]
  obtain ⟨z, hz, hresult⟩ := exists_normalization_regularClosureSuperpositionState
    n (regularOpenRegionMatrix a R e) N w k hcA hM hk hne'
  exact ⟨z, hz, by simpa only [hψ] using hresult⟩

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
  have hne : regularPhysicalCutState a R ≠ 0 := by
    obtain ⟨cB, hcB, hN⟩ := exists_positive_gram_regularOpenRegionMatrix_of_connected a ha
      (Finset.univ \ R) hRc ((regionBoundaryEdgeComplEquiv (G := Γ) R).symm.trans e)
    rw [← regularOpenComplementMatrix_eq_regularOpenRegionMatrix a R e] at hN
    let A := normalizedRegularBoundaryMap cA (regularOpenRegionMatrix a R e)
    let B := normalizedRegularBoundaryMap cB (regularOpenComplementMatrix a R e)
    have hA := normalizedRegularBoundaryMap_conjTranspose_mul n _ hcA hM
    have hB := normalizedRegularBoundaryMap_conjTranspose_mul n _ hcB hN
    have hsym : ∀ g v η s, a v (fun f => g * η f) s = a v η s :=
      fun g v η s => (ha v).toIsGInjective.regularSiteMap_translation g η s
    have hnorm : star (physicalRegularBoundaryState n A B) ⬝ᵥ
        physicalRegularBoundaryState n A B = 1 := by
      rw [Matrix.star_dotProduct_eq_trace_conjTranspose_mul, Matrix.trace_mul_comm]
      change (physicalRegularBoundarySchmidtMatrix n A B *
        (physicalRegularBoundarySchmidtMatrix n A B).conjTranspose).trace = 1
      rw [physicalRegularBoundarySchmidtMatrix_mul_conjTranspose n A B hB,
        trace_physicalRegularBoundaryDensity n A hA]
    intro h0
    have hzero : physicalRegularBoundaryState n A B = 0 := by
      funext p
      change physicalRegularBoundarySchmidtMatrix n A B p.1 p.2 = 0
      rw [physicalRegularBoundarySchmidtMatrix_normalizedRegularBoundaryMap,
        ← regularPhysicalCutMatrix_eq_mul_projector_mul_transpose a hsym R n e]
      have hp : regularPhysicalCutMatrix a R p.1 p.2 = 0 := congrFun h0 p
      simp only [Matrix.smul_apply, smul_eq_mul, hp, mul_zero]
    rw [hzero, star_zero, zero_dotProduct] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨z, hz, -, hnorm, hrank, hidem, hent⟩ := hsup (fun _ => 1) (by rwa [hEq])
  exact ⟨z, hz, by simpa only [hEq] using hnorm, by simpa only [hEq] using hrank,
    by simpa only [hEq] using hidem, by simpa only [hEq] using hent⟩

end TNLean.PEPS

end RegularTwistedRegionEntropy

section RegularRegionIsometry

open scoped BigOperators Matrix

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
attribute [local instance] Representation.invertibleFintypeCardComplex

omit [DecidableEq G] in
/-- The actual blocked physical map is invariant under the regular boundary action.
Source: SCP10, virtual symmetry of a block in the blocking discussion, lines 1825–1840. -/
theorem regularOpenRegionMatrix_invariant
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ g v η s, a v (fun f => g * η f) s = a v η s)
    (R : Finset V) {b : ℕ}
    (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin b) (g : G) :
    Matrix.mulVecLin (regularOpenRegionMatrix a R e) ∘ₗ
      regularBoundaryRepresentation b g = Matrix.mulVecLin (regularOpenRegionMatrix a R e) := by
  classical
  ext x σ
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    regularBoundaryRepresentation_apply]
  simp only [LinearMap.single_apply, Pi.single_apply, inv_smul_eq_iff]
  simpa using regularOpenRegionMatrix_translation a ha R e g σ x

omit [DecidableEq G] in
/-- Contracting an actual connected region of regular isometric sites preserves
isometry on the invariant boundary space, with its derived positive factor.
Source: SCP10, Lemma 6.2 and blocking, lines 1709–1716 and 1825–1880. -/
theorem isGIsometric_regularOpenRegionMatrix_of_connected
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v))) (R : Finset V)
    (hR : (Γ.induce (R : Set V)).Connected) {b : ℕ}
    (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin b) :
    IsGIsometric (regularBoundaryRepresentation b)
      (Matrix.mulVecLin (regularOpenRegionMatrix a R e)) := by
  classical
  obtain ⟨c, hc, h⟩ := exists_positive_gram_regularOpenRegionMatrix_of_connected a ha R hR e
  apply isGIsometric_of_coordinateAdjoint_comp
    (fun g => regularOpenRegionMatrix_invariant a
      (fun g v η s => (ha v).toIsGInjective.regularSiteMap_translation g η s) R e g) hc
  apply LinearMap.toMatrix'.injective
  rw [LinearMap.toMatrix'_comp, map_smul, Matrix.toMatrix'_mulVecLin]
  have hadj : LinearMap.toMatrix'
      (coordinateAdjoint (Matrix.mulVecLin (regularOpenRegionMatrix a R e))) =
      (regularOpenRegionMatrix a R e)ᴴ := by
    rw [coordinateAdjoint, Matrix.toMatrix'_mulVecLin]
    exact Matrix.toMatrix'_mulVecLin _
  rw [hadj]
  exact h

end TNLean.PEPS

end RegularRegionIsometry

section RegularRegionInjectivity

open scoped BigOperators Matrix

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
attribute [local instance] Representation.invertibleFintypeCardComplex

private theorem regularLegProjector_numbering {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ℕ} (e : ι ≃ Fin b) (y x : Fin b → G) :
    regularLegProjector ι (fun f => y (e f)) (fun f => x (e f)) =
      regularBoundaryProjector b y x := by
  classical
  rw [← regularLegProjector_fin b, regularLegProjector_apply, regularLegProjector_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  have h : (fun f => y (e f)) = g • (fun f => x (e f)) ↔ y = g • x := by
    change y ∘ e = (g • x) ∘ e ↔ y = g • x
    exact e.surjective.right_cancellable
  simp only [h]

private theorem canonical_boundary_row (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v // v ∈ R})
    {b : ℕ} (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin b)
    (y x : Fin b → G) :
    regularProjectorTwistedRegionMatrix R (fun _ => 1)
        ((regularRegionCoordinatesEquiv R T hT htree o).symm
          (fun f => y (e f), 1, ⟨1, rfl⟩, 1)) (fun f => x (e f)) =
      (Fintype.card G : ℂ) * (Fintype.card G : ℂ)⁻¹ ^ R.card *
        regularBoundaryProjector b y x := by
  rw [regularProjectorOpenRegionMatrix_coordinates]
  simp only [ite_true, mul_one]
  rw [regularLegProjector_numbering]

omit [DecidableEq G] in
/-- An actual connected block of regular G-injective sites is G-injective
on its invariant boundary space. Internal cycles and empty boundaries are allowed.
Source: SCP10, Lemma 5.2 and its following observation, lines 1318–1358;
the regular blocking discussion, lines 1825–1840. -/
theorem isGInjective_regularOpenRegionMatrix_of_connected
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGInjective (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v))) (R : Finset V)
    (hR : (Γ.induce (R : Set V)).Connected) {b : ℕ}
    (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin b) :
    IsGInjective (regularBoundaryRepresentation b)
      (Matrix.mulVecLin (regularOpenRegionMatrix a R e)) := by
  classical
  refine ⟨fun g => regularOpenRegionMatrix_invariant a
    (fun g v η s => (ha v).regularSiteMap_translation g η s) R e g, ?_⟩
  intro x hInv hx
  choose F hF using fun v => (ha v).exists_regularProjectorCoefficients
  have hcan := congrArg (fun M => M *ᵥ x)
    (regionPhysicalProductMatrix_mul_regularTwistedOpenRegionMatrix a F hF R (fun _ => 1) e)
  simp only [regularTwistedOpenRegionMatrix, regularTwistedSite_one] at hcan
  rw [← Matrix.mulVec_mulVec, show regularOpenRegionMatrix a R e *ᵥ x = 0 from hx,
    Matrix.mulVec_zero] at hcan
  obtain ⟨T, hT, htree⟩ := hR.exists_isTree_le
  let o : {v : V // v ∈ R} := Classical.choice hR.nonempty
  ext y
  have hrow := congrFun hcan ((regularRegionCoordinatesEquiv R T hT htree o).symm
    (fun f => y (e f), 1, ⟨1, rfl⟩, 1))
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct,
    canonical_boundary_row R T hT htree o e y, mul_assoc, ← Finset.mul_sum] at hrow
  change 0 = (Fintype.card G : ℂ) * ((Fintype.card G : ℂ)⁻¹ ^ R.card *
    (regularBoundaryProjector b *ᵥ x) y) at hrow
  rw [regularBoundaryProjector_mulVec_of_mem_invariants b x hInv] at hrow
  have hκ : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa [hκ] using hrow.symm

end TNLean.PEPS

end RegularRegionInjectivity
