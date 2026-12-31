/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.HiddenSpin.CanonicalGap
public import TNLean.PEPS.Examples.HiddenSpin.Decoder
public import TNLean.PEPS.ParentHamiltonian.Gap.GraphSweeps

/-!
# The canonical gap from a hidden correlation coefficient

Conditional expectation contracts the second moment. On disjoint regions it
preserves the cross moment. This lets the inverse-square estimate use unbounded
block magnetizations directly, with only classical second moments as inputs.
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

private theorem degree_edgePairRegion_le {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (e : Edge G) :
    (SimpleGraph.overlapGraph (edgePairRegion (G := G))).degree e ≤ 2 * D := by
  let I (v : V) := Finset.univ.filter fun f : Edge G ↦ v ∈ edgePairRegion f
  rw [← SimpleGraph.card_neighborFinset_eq_degree, two_mul]
  refine (Finset.card_le_card (t := I e.val.1 ∪ I e.val.2) ?_).trans
    ((Finset.card_union_le _ _).trans (add_le_add ?_ ?_))
  · intro f hf
    rw [SimpleGraph.mem_neighborFinset] at hf
    obtain ⟨_, v, hv⟩ := SimpleGraph.overlapGraph_adj.mp hf
    obtain ⟨he, hf⟩ := Finset.mem_inter.mp hv
    simp only [edgePairRegion, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
  · exact (card_filter_mem_edgePairRegion _).trans_le (hD _)
  · exact (card_filter_mem_edgePairRegion _).trans_le (hD _)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem edgePairRegion_diam (e : Edge G)
    (x : V) (hx : x ∈ edgePairRegion e) (y : V) (hy : y ∈ edgePairRegion e) :
    G.edist x y ≤ (↑(1 : ℕ) : ℕ∞) := by
  rw [ENat.natCast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
  simp only [edgePairRegion, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl e.property.2
  · exact Or.inl (SimpleGraph.Adj.symm e.property.2)
  · exact Or.inr rfl

private theorem inner_diagonal (x y : (V → Fin d) → ℝ) (ψ : EuclideanSpace ℂ (V → Fin d)) :
    ⟪toEuclideanLin (diagonal fun σ ↦ (x σ : ℂ)) ψ,
      toEuclideanLin (diagonal fun σ ↦ (y σ : ℂ)) ψ⟫_ℂ =
      ↑(∑ σ, ‖ψ σ‖ ^ 2 * (x σ * y σ)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, toLpLin_apply,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [mulVec_diagonal, Pi.star_apply, Complex.star_def, map_mul, Complex.conj_ofReal,
    Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

variable {w} [Nonempty α] (hw : ∀ v t a, 0 < w v t a)

include hw in
/-- The physical second moment after decoding is bounded by the hidden second moment. -/
theorem decode_sq_le (f : (V → α) → ℝ) :
    (∑ σ, ‖stateCoeff (tensor L w) σ‖ ^ 2 * decode L w f σ ^ 2) ≤
      ∑ s, hiddenWeight w s * f s ^ 2 := by
  rw [← decode_moment L hw (fun s ↦ f s ^ 2)]
  refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  let p := posterior L w σ
  let c := decode L w f σ
  have h : 0 ≤ ∑ s, p s * (f s - c) ^ 2 := by
    refine Finset.sum_nonneg fun s _ ↦ mul_nonneg ?_ (sq_nonneg _)
    exact Finset.prod_nonneg fun v _ ↦
      div_nonneg (hw _ _ _).le (Finset.sum_nonneg fun a _ ↦ (hw _ _ _).le)
  have he (s) : p s * (f s - c) ^ 2 = p s * f s ^ 2 - p s * f s * (2 * c) + p s * c ^ 2 :=
    by ring
  have hp : (∑ s, p s) = 1 := sum_posterior L hw σ
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hp] at h
  change c ^ 2 ≤ ∑ s, p s * f s ^ 2
  change 0 ≤ (∑ s, p s * f s ^ 2) - c * (2 * c) + 1 * c ^ 2 at h
  linarith


include hw in
/-- A centered hidden test and any test separated from it give a quantitative
bound on the canonical gap. Only second moments are needed. -/
theorem canonicalParent_gap_mul_cross_sq_le [NeZero q]
    (hG : ∀ v, ∃ z, G.Adj v z) {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    {γ : ℝ} (hγ : 0 ≤ γ) (hgap : IsGapped (canonicalParent (tensor L w)) 0 γ)
    {A B : Finset V} {m : ℕ} (hd : IsGraphSeparated G A B (2 * (2 * D + 1) * m))
    {f g : (V → α) → ℝ} (hf : DependsOn f A) (hg : DependsOn g B)
    (hc : (∑ s, hiddenWeight w s * g s) = 0) :
    γ * ((m : ℝ) * ∑ s, hiddenWeight w s * (f s * g s)) ^ 2 ≤
      (((↑(2 * D : ℕ) : ℝ) + 1) ^ 2 + γ) * (∑ s, hiddenWeight w s * g s ^ 2) *
        ∑ s, hiddenWeight w s * f s ^ 2 := by
  let a := tensor L w
  let ψ := WithLp.toLp 2 (stateCoeff a)
  let O (u : (V → α) → ℝ) := diagonal fun σ ↦ (decode L w u σ : ℂ)
  have hs {u : (V → α) → ℝ} {U : Finset V} (hu : DependsOn u U) :
      O u ∈ supportedOperators (fun _ : V ↦ Fin d) U :=
    diagonal_mem_supportedOperators fun _ _ h ↦ congrArg Complex.ofReal (decode_dependsOn L hw hu h)
  have hdis : Disjoint A B := Finset.disjoint_left.mpr fun v ha hb ↦ by
    simpa using hd v ha v hb
  have h0 (e) : edgePenalty a e *ᵥ ψ.ofLp = 0 :=
    (place_mulVec_eq_zero_iff a _ (isRegionParentInteraction_canonical _ _) _).mpr
      (stateCoeff_slice_mem_regionGroundSpace a _)
  have hcenter : ⟪ψ, toEuclideanLin (O g) ψ⟫_ℂ = 0 := by
    have h := inner_diagonal (fun _ ↦ 1) (decode L w g) ψ
    have heq : (diagonal fun _ : V → Fin d ↦ ((1 : ℝ) : ℂ)) = 1 := by simp
    have hi : toEuclideanLin (1 : Matrix (V → Fin d) (V → Fin d) ℂ) ψ = ψ := by
      rw [toLpLin_apply, one_mulVec, WithLp.toLp_ofLp]
    simp only [heq, hi, one_mul] at h
    rw [h, decode_moment L hw, hc, Complex.ofReal_zero]
  have hn (u) : ‖toEuclideanLin (O u) ψ‖ ^ 2 ≤ ∑ s, hiddenWeight w s * u s ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      inner_diagonal, RCLike.re_to_complex, Complex.ofReal_re]
    simpa only [sq] using decode_sq_le L hw u
  rw [isGapped_zero_iff_inner (canonicalParent_posSemidef _), ← groundSpace_zero,
    canonicalParent_groundSpace _ (tensor_isInjective L hw (NeZero.pos q)) hG] at hgap
  have h := gap_mul_sq_inner_le_of_separated (edgePenalty_isStarProjection a)
    (fun e ↦ show edgePenalty a e ∈ supportedOperators (fun _ : V ↦ Fin d) (edgePairRegion e)
      from place_mem_supportedOperators _) h0 (degree_edgePairRegion_le hD)
    edgePairRegion_diam hγ (fun x hx ↦
      hgap.2 x (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hx))
    (hs hf) (hs hg) hcenter (m := m) hd
  change γ * ((m : ℝ) * ‖⟪toEuclideanLin (O f) ψ, toEuclideanLin (O g) ψ⟫_ℂ‖) ^ 2 ≤
    (((↑(2 * D : ℕ) : ℝ) + 1) ^ 2 + γ) * ‖toEuclideanLin (O g) ψ‖ ^ 2 *
      ‖toEuclideanLin (O f) ψ‖ ^ 2 at h
  have he := inner_diagonal (decode L w f) (decode L w g) ψ
  simp only [← decode_mul L hw hf hg hdis] at he
  rw [he, decode_moment L hw, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← mul_pow] at h
  refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hn g) (by positivity))
    (hn f) (sq_nonneg _) ?_)
  exact mul_nonneg (by positivity) ((sq_nonneg _).trans (hn g))

end TNLean.PEPS.HiddenSpin
