/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.BoundaryNormalization
public import TNLean.PEPS.Tensor.GraphState.RegularTwistedRegionGram
public import TNLean.PEPS.Injectivity.Regular.RegularSiteGram
import TNLean.PEPS.Injectivity.Regular.RegularTwistedRegionProjectorCoordinates
import QICLean.Channel.Schmidt.MaximalOverlap
import TNLean.PEPS.Injectivity.GInjective.GIsometricConcatenation

/-!
# Gram factor, isometry, and G-injectivity of finite regular PEPS regions

Connected regular-bond regions inherit a positive Gram factor, boundary-invariant
G-isometry, and G-injectivity from their local tensors. Twists that are trivial on the edges
incident to a region leave its boundary map unchanged.

**Scope restriction (regular bonds):** the region is connected and the G-injectivity result uses
regular group coordinates. See `docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.

Source: Schuch, Cirac, and Pérez-García, arXiv:1001.3807, Lemmas 5.2 and 6.2
(`Papers/1001.3807/paper_v3.tex`, lines 1318–1358, 1704–1716, and 1825–1880).

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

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

section TrivialTwists

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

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

end TNLean.PEPS

end TrivialTwists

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
