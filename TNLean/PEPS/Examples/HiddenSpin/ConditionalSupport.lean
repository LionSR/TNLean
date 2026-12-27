/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.HiddenSpin.Tensor
public import TNLean.PEPS.ParentHamiltonian.Injective.InjectiveNearestNeighborParent
import TNLean.PEPS.ParentHamiltonian.Injective.InjectiveRegionSupport
import QICLean.ManyBody.Sites.Placement.RegionPlacement

/-!
# A single edge of a positive diagonal PEPS

For the canonical two-site projector, every kernel vector vanishes on a mismatch.
On matched configurations its ratio to the PEPS amplitude is independent of the letter
on that edge. This follows from injectivity of the complement and proportionality of
two rows in the coefficient matrix of the cut.
-/

@[expose] public section

noncomputable section

open ManyBody Matrix
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

namespace TNLean.PEPS.HiddenSpin

variable {V α : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q d : ℕ} [Fintype α]
  (L : (v : V) → (IncidentEdge G v → Fin q) ≃ Fin d)
  (w : (v : V) → (IncidentEdge G v → Fin q) → α → ℝ)

/-- The squared amplitude of an edge assignment before normalization. -/
def edgeWeight (t : Edge G → Fin q) : ℝ := ∏ v, ∑ a, w v (fun e ↦ t e.val) a

/-- Read the first half of each pair, even on configurations with mismatches. -/
def readEdges (σ : V → Fin d) (e : Edge G) : Fin q :=
  (L e.val.1).symm (σ e.val.1) (edgeLeftIncident e)

/-- Consistency of the two physical records of a given letter. -/
def AgreesAt (σ : V → Fin d) (e : Edge G) : Prop :=
  readEdges L σ e = (L e.val.2).symm (σ e.val.2) (edgeRightIncident e)

omit [Fintype V] [DecidableRel G.Adj] in
@[simp] theorem readEdges_matched (t : Edge G → Fin q) : readEdges L (matched L t) = t := by
  funext e
  simp [readEdges, matched, edgeLeftIncident]

omit [Fintype V] [DecidableRel G.Adj] in
theorem agreesAt_matched (t : Edge G → Fin q) (e : Edge G) : AgreesAt L (matched L t) e := by
  simp [AgreesAt, matched, readEdges, edgeLeftIncident, edgeRightIncident]

omit [Fintype V] [DecidableRel G.Adj] in
theorem matched_readEdges {σ : V → Fin d} (h : ∀ e, AgreesAt L σ e) :
    matched L (readEdges L σ) = σ := by
  funext v
  apply (L v).symm.injective
  rw [matched, Equiv.symm_apply_apply]
  funext e
  rcases e with ⟨e, hl | hr⟩
  · subst v
    rfl
  · subst v
    exact h e

theorem stateCoeff_matched (t : Edge G → Fin q) :
    stateCoeff (tensor L w) (matched L t) =
      ∏ v, (Real.sqrt (∑ a, w v (fun e ↦ t e.val) a) : ℂ) := by
  simp only [stateCoeff_tensor, (matched_injective L).eq_iff, Fintype.sum_ite_eq']

theorem stateCoeff_eq_zero_of_mismatch {σ : V → Fin d} {e : Edge G}
    (h : ¬ AgreesAt L σ e) : stateCoeff (tensor L w) σ = 0 := by
  rw [stateCoeff_tensor]
  refine Finset.sum_eq_zero fun t _ ↦ ite_eq_right ?_
  rintro rfl
  exact h (agreesAt_matched L t e)

variable {w} [Nonempty α] (hw : ∀ v t a, 0 < w v t a)

omit [DecidableRel G.Adj] in
include hw in
theorem edgeWeight_pos (t : Edge G → Fin q) : 0 < edgeWeight w t :=
  Finset.prod_pos fun _ _ ↦ Finset.sum_pos (fun _ _ ↦ hw _ _ _) Finset.univ_nonempty

omit [Nonempty α] in
include hw in
theorem norm_stateCoeff_matched_sq (t : Edge G → Fin q) :
    ‖stateCoeff (tensor L w) (matched L t)‖ ^ 2 = edgeWeight w t := by
  simp only [stateCoeff_matched, norm_prod, ← Finset.prod_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, edgeWeight]
  exact Finset.prod_congr rfl fun v _ ↦
    Real.sq_sqrt (Finset.sum_nonneg fun a _ ↦ (hw v _ a).le)

include hw in
theorem stateCoeff_matched_ne_zero (t : Edge G → Fin q) :
    stateCoeff (tensor L w) (matched L t) ≠ 0 := by
  have hp := edgeWeight_pos hw t
  rw [← norm_stateCoeff_matched_sq L hw] at hp
  exact fun h ↦ by simp [h] at hp

/-- Canonical projector onto the orthogonal complement of the two-site PEPS image,
placed on the full physical space. -/
def edgePenalty (A : Tensor G d) (e : Edge G) :
    Matrix (V → Fin d) (V → Fin d) ℂ :=
  place (X := fun _ ↦ Fin d) (edgePairRegion e)
    (canonicalRegionParentInteraction A (edgePairRegion e))

theorem edgePenalty_isStarProjection (A : Tensor G d) (e : Edge G) :
    IsStarProjection (edgePenalty A e) :=
  isStarProjection_place _ (Submodule.isStarProjection_starProjectionMatrix _)


/-- The values of a two-site kernel vector at a fixed exterior are a linear
combination of the corresponding physical slices of the PEPS. -/
theorem exists_cut_expansion {A : Tensor G d} (hA : A.IsInjective) {e : Edge G}
    {u : (V → Fin d) → ℂ} (hu : edgePenalty A e *ᵥ u = 0)
    (σ : V → Fin d) :
    ∃ g : RegionPhysicalConfig (d := d) (Finset.univ \ edgePairRegion e) → ℂ,
      ∀ x : V → Fin d, (∀ v ∉ edgePairRegion e, x v = σ v) →
        u x = ∑ τ, stateCoeff A (assembleRegionσ (edgePairRegion e) (fun v ↦ x v.val) τ) * g τ := by
  have hm := (place_mulVec_eq_zero_iff A _ (isRegionParentInteraction_canonical A _) u).mp
    hu (fun v ↦ σ v.val)
  rw [← range_regionReducedDensity_eq_regionGroundSpace_of_isInjective A _ hA,
    range_regionReducedDensity_eq_cutRange] at hm
  obtain ⟨g, hg⟩ := hm
  refine ⟨g, fun x hx ↦ ?_⟩
  have he : assembleRegionσ (edgePairRegion e) (d := d) (fun v ↦ x v.val)
      (fun v ↦ σ v.val) = x := by
    funext v
    by_cases hv : v ∈ edgePairRegion e
    · simp [assembleRegionσ, hv]
    · simp [assembleRegionσ, hv, hx v hv]
  exact (congrArg u he).symm.trans (congrFun hg (fun v ↦ x v.val)).symm

variable [NeZero q]

include hw in
/-- Every kernel vector is supported on configurations matched at this edge. -/
theorem zero_of_edgePenalty_zero_of_mismatch {e : Edge G} {u : (V → Fin d) → ℂ}
    (hu : edgePenalty (tensor L w) e *ᵥ u = 0) (σ : V → Fin d) (h : ¬ AgreesAt L σ e) :
    u σ = 0 := by
  obtain ⟨g, hg⟩ := exists_cut_expansion (tensor_isInjective L hw (NeZero.pos q)) hu σ
  rw [hg σ fun _ _ ↦ rfl]
  refine Finset.sum_eq_zero fun τ _ ↦ mul_eq_zero_of_left
    (stateCoeff_eq_zero_of_mismatch L w (e := e) ?_) _
  simpa [AgreesAt, readEdges, assembleRegionσ, edgePairRegion] using h

omit [Nonempty α] [NeZero q] in
private lemma coeff_of_all_agree {w : (v : V) → (IncidentEdge G v → Fin q) → α → ℝ}
    {σ : V → Fin d} (h : ∀ f, AgreesAt L σ f) :
    stateCoeff (tensor L w) σ = ∏ v, (Real.sqrt (∑ a, w v ((L v).symm (σ v)) a) : ℂ) := by
  have he := matched_readEdges L h
  conv_lhs => rw [← he, stateCoeff_matched]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hv : (L v).symm (σ v) = (fun f ↦ readEdges L σ f.val) :=
    (L v).symm_apply_eq.mpr (congrFun he v).symm
  rw [hv]

omit [Nonempty α] [NeZero q] in
private lemma cut_cross_product (w : (v : V) → (IncidentEdge G v → Fin q) → α → ℝ)
    (e : Edge G) (t s : Edge G → Fin q) (h : ∀ f ≠ e, t f = s f)
    (τ : RegionPhysicalConfig (d := d) (Finset.univ \ edgePairRegion e)) :
    stateCoeff (tensor L w) (assembleRegionσ (edgePairRegion e) (fun v ↦ matched L t v.val) τ) *
      stateCoeff (tensor L w) (matched L s) =
    stateCoeff (tensor L w) (assembleRegionσ (edgePairRegion e) (fun v ↦ matched L s v.val) τ) *
      stateCoeff (tensor L w) (matched L t) := by
  let Z (a : Edge G → Fin q) := assembleRegionσ (edgePairRegion e) (d := d)
    (fun v ↦ matched L a v.val) τ
  have hv (v) (f : IncidentEdge G v) (hf : f.val ≠ e) :
      (L v).symm (Z t v) f = (L v).symm (Z s v) f := by
    by_cases hm : v ∈ edgePairRegion e <;> simp [Z, assembleRegionσ, hm, matched, h _ hf]
  have he : (∀ f, AgreesAt L (Z t) f) ↔ ∀ f, AgreesAt L (Z s) f := by
    apply forall_congr'
    intro f
    by_cases hf : f = e
    · subst f
      simp [Z, AgreesAt, readEdges, assembleRegionσ, edgePairRegion, matched,
        edgeLeftIncident, edgeRightIncident]
    · unfold AgreesAt readEdges
      rw [hv _ _ hf, hv _ (edgeRightIncident f) hf]
  by_cases ht : ∀ f, AgreesAt L (Z t) f
  · rw [coeff_of_all_agree L ht, coeff_of_all_agree L (he.mp ht),
      stateCoeff_matched, stateCoeff_matched, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hm : v ∈ edgePairRegion e
    · simp [Z, assembleRegionσ, hm, matched, mul_comm]
    · have ht' : (fun f : IncidentEdge G v ↦ t f.val) = fun f ↦ s f.val := by
        funext f
        refine h _ fun hfe ↦ hm ?_
        rcases f.property with hf | hf <;> simp [edgePairRegion, ← hf, hfe]
      simp [Z, assembleRegionσ, hm, ht']
  · have hs := he.not.mp ht
    obtain ⟨f, hf⟩ := not_forall.mp ht
    obtain ⟨g, hg⟩ := not_forall.mp hs
    rw [stateCoeff_eq_zero_of_mismatch L w hf, stateCoeff_eq_zero_of_mismatch L w hg,
      zero_mul, zero_mul]


omit [Nonempty α] [NeZero q] [Fintype V] [DecidableRel G.Adj] in
/-- Outside the two endpoints nothing changes when just one bond letter is updated. -/
theorem matched_eq_off_edge {e : Edge G} (t s : Edge G → Fin q)
    (h : ∀ f ≠ e, t f = s f) : ∀ v ∉ edgePairRegion e, matched L t v = matched L s v := by
  intro v hv
  apply congrArg (L v)
  funext f
  refine h _ fun hfe ↦ hv ?_
  rcases f.property with hf | hf <;> simp [edgePairRegion, ← hf, hfe]

include hw in
/-- The ratio to the PEPS amplitude of every vector in the kernel of the term at e
is constant when only the letter at e varies. -/
theorem ratio_eq_of_edgePenalty_zero {e : Edge G} {u : (V → Fin d) → ℂ}
    (hu : edgePenalty (tensor L w) e *ᵥ u = 0)
    (t s : Edge G → Fin q) (h : ∀ f ≠ e, t f = s f) :
    u (matched L t) / stateCoeff (tensor L w) (matched L t) =
      u (matched L s) / stateCoeff (tensor L w) (matched L s) := by
  obtain ⟨g, hg⟩ := exists_cut_expansion (tensor_isInjective L hw (NeZero.pos q)) hu (matched L s)
  rw [div_eq_div_iff (stateCoeff_matched_ne_zero L hw t) (stateCoeff_matched_ne_zero L hw s),
    hg _ (matched_eq_off_edge L t s h), hg _ (fun _ _ ↦ rfl), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [mul_right_comm, cut_cross_product L w e t s h, mul_right_comm]

end TNLean.PEPS.HiddenSpin
