/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.HiddenSpin.EdgeResampling
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# The gap of the canonical parent is the heat-bath gap

The matched subspace carries the edge heat bath. Each configuration outside it
pays at least one unit of energy, and a one-letter test bounds the heat-bath gap
by one. The result uses the canonical PEPS projectors on the two endpoints of
each edge and rate one for each individual edge refresh.
-/

@[expose] public section

noncomputable section

open ManyBody Matrix
open scoped InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.PEPS.HiddenSpin

variable {V α : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q d : ℕ} [Fintype α]
  (L : (v : V) → (IncidentEdge G v → Fin q) ≃ Fin d)
  (w : (v : V) → (IncidentEdge G v → Fin q) → α → ℝ)

/-- The nearest-neighbor parent with canonical orthogonal projectors. -/
def canonicalParent (A : Tensor G d) : Matrix (V → Fin d) (V → Fin d) ℂ :=
  ∑ e : Edge G, edgePenalty A e

theorem canonicalParent_posSemidef (A : Tensor G d) : (canonicalParent A).PosSemidef :=
  posSemidef_sum _ fun e _ ↦ nonneg_iff_posSemidef.mp (edgePenalty_isStarProjection A e).nonneg

/-- The native uniqueness theorem for the nearest-neighbor parent in Euclidean space. -/
theorem canonicalParent_groundSpace (A : Tensor G d) (hA : A.IsInjective)
    (hG : ∀ v, ∃ z, G.Adj v z) :
    groundSpace (canonicalParent A) 0 =
      Submodule.span ℂ {WithLp.toLp 2 (stateCoeff A)} := by
  have hk := ker_hamiltonian_ofPlace_edgePairs_eq_span A hA.isVertexInjective hG
    (fun e ↦ canonicalRegionParentInteraction A (edgePairRegion e))
    (fun e ↦ isRegionParentInteraction_canonical _ _)
  rw [Interaction.hamiltonian_ofPlace] at hk
  change (mulVecLin (canonicalParent A)).ker = _ at hk
  ext u
  rw [mem_groundSpace_iff_mulVec, Complex.ofReal_zero, zero_smul, Submodule.mem_span_singleton]
  change (u.ofLp ∈ (mulVecLin _).ker) ↔ _
  rw [hk, Submodule.mem_span_singleton]
  exact exists_congr fun c ↦ ⟨fun h ↦ congrArg (WithLp.toLp 2) h, fun h ↦ congrArg WithLp.ofLp h⟩

theorem canonicalParent_energy (A : Tensor G d) (u : EuclideanSpace ℂ (V → Fin d)) :
    (⟪u, toEuclideanLin (canonicalParent A) u⟫_ℂ).re =
      ∑ e, ‖toEuclideanLin (edgePenalty A e) u‖ ^ 2 := by
  rw [canonicalParent, map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h := edgePenalty_symmetric A e u (toEuclideanLin (edgePenalty A e) u)
  rw [edgePenalty_idem] at h
  rw [← h, inner_self_eq_norm_sq_to_K]
  simp [sq, Complex.mul_re]

variable {w} [Nonempty α] [NeZero q] (hw : ∀ v t a, 0 < w v t a)

include hw in
/-- The full Dirichlet form on the matched subspace. -/
theorem canonicalParent_energy_embed (f : (Edge G → Fin q) → ℂ) :
    (⟪embed L w f, toEuclideanLin (canonicalParent (tensor L w)) (embed L w f)⟫_ℂ).re =
      ∑ e, ∑ t, edgeWeight w t * ‖f t - resample (edgeWeight w) e f t‖ ^ 2 := by
  rw [canonicalParent_energy]
  simp_rw [edgePenalty_embed L hw, norm_embed_sq L hw, Pi.sub_apply]

include hw in
/-- A vector supported on mismatches has Rayleigh quotient at least one. -/
theorem norm_sq_le_energy_of_mismatch (u : EuclideanSpace ℂ (V → Fin d))
    (hu : ∀ t, u (matched L t) = 0) :
    ‖u‖ ^ 2 ≤ (⟪u, toEuclideanLin (canonicalParent (tensor L w)) u⟫_ℂ).re := by
  rw [canonicalParent_energy, EuclideanSpace.norm_sq_eq]
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  by_cases h : ∀ e, AgreesAt L σ e
  · rw [← matched_readEdges L h, hu, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨e, he⟩ := not_forall.mp h
  exact le_trans (by rw [edgePenalty_apply_of_mismatch L hw u he] :
    ‖u σ‖ ^ 2 ≤ ‖toEuclideanLin (edgePenalty (tensor L w) e) u σ‖ ^ 2)
    (Finset.single_le_sum (f := fun j ↦ ‖toEuclideanLin (edgePenalty (tensor L w) j) u σ‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e))

omit [NeZero q] in
include hw in
theorem inner_embed_eq_zero_of_mismatch {u : EuclideanSpace ℂ (V → Fin d)}
    (hu : ∀ t, u (matched L t) = 0) (f : (Edge G → Fin q) → ℂ) :
    ⟪u, embed L w f⟫_ℂ = 0 := by
  rw [inner_embed L hw]
  simp [restrict, hu]

omit [NeZero q] in
include hw in
theorem inner_stateCoeff_embed (f : (Edge G → Fin q) → ℂ) :
    ⟪WithLp.toLp 2 (stateCoeff (tensor L w)), embed L w f⟫_ℂ =
      ∑ t, (edgeWeight w t : ℂ) * f t := by
  rw [inner_embed L hw]
  simp [restrict, stateCoeff_matched_ne_zero L hw]

include hw in
private lemma split_energy {u : EuclideanSpace ℂ (V → Fin d)}
    (hu : ∀ t, u (matched L t) = 0) (f : (Edge G → Fin q) → ℂ) :
    let A := canonicalParent (tensor L w)
    let v := embed L w f
    (⟪u + v, toEuclideanLin A (u + v)⟫_ℂ).re =
      (⟪u, toEuclideanLin A u⟫_ℂ).re + (⟪v, toEuclideanLin A v⟫_ℂ).re := by
  dsimp only
  rw [canonicalParent_energy, canonicalParent_energy, canonicalParent_energy,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [map_add, edgePenalty_embed L hw]
  simp only [sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _
    (inner_embed_eq_zero_of_mismatch L hw (edgePenalty_vanishes_on_matched L hw e hu) _)


include L hw in
/-- With at least one bond and two letters, a single-coordinate function has
Rayleigh quotient at most one. -/
theorem heatBathGap_le_one {δ : ℝ} (hq : 2 ≤ q) (e : Edge G)
    (hh : IsHeatBathGap (edgeWeight w) δ) : δ ≤ 1 := by
  let p := edgeWeight w
  let b (t : Edge G → Fin q) := ((t e).val : ℂ)
  let c := (∑ t, (p t : ℂ) * b t) / ∑ t, (p t : ℂ)
  let f (t : Edge G → Fin q) := b t - c
  have hz : (∑ t, (p t : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_sum, Complex.ofReal_ne_zero]
    exact (Finset.sum_pos (fun t _ ↦ edgeWeight_pos hw t) Finset.univ_nonempty).ne'
  have hc : (∑ t, (p t : ℂ) * f t) = 0 := by
    simp only [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    unfold c
    rw [mul_div_cancel₀ _ hz, sub_self]
  let u := embed L w f
  have hn : u ≠ 0 := by
    intro h
    have ht (t : Edge G → Fin q) : b t = c := by
      have he := congrArg (fun z : EuclideanSpace ℂ (V → Fin d) ↦ z (matched L t)) h
      change embed L w f (matched L t) = 0 at he
      rw [embed_matched] at he
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (stateCoeff_matched_ne_zero L hw t))
    have he := (ht (fun _ ↦ ⟨0, by omega⟩)).trans (ht (fun _ ↦ ⟨1, by omega⟩)).symm
    simp [b] at he
  have he := hh f hc
  rw [← norm_embed_sq L hw, ← canonicalParent_energy_embed L hw, canonicalParent_energy] at he
  rw [Finset.sum_eq_single e] at he
  · apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hn) 2)
    rw [one_mul]
    refine he.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
    exact (norm_toEuclideanLin_apply_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (edgePenalty_isStarProjection _ _).norm_le)
  · intro j _ hj
    rw [edgePenalty_embed_eq_zero L w j f (fun t s h ↦ by simp [f, b, h e (Ne.symm hj)])]
    simp
  · simp

include hw in
/-- **Equality of gaps.** For the actual canonical nearest-neighbor Hamiltonian the
positive diagonal PEPS has precisely the same gap as its rate-one bond heat bath.
The graph has no isolated sites and at least one edge. -/
theorem canonicalParent_isGapped_iff {δ : ℝ} (hG : ∀ v, ∃ z, G.Adj v z)
    (hq : 2 ≤ q) (e : Edge G) :
    IsGapped (canonicalParent (tensor L w)) 0 δ ↔ IsHeatBathGap (edgeWeight w) δ := by
  let A := tensor L w
  let ψ := WithLp.toLp 2 (stateCoeff A)
  have hline := canonicalParent_groundSpace A (tensor_isInjective L hw (NeZero.pos q)) hG
  have hne : ψ ≠ 0 := fun h ↦ stateCoeff_matched_ne_zero L hw (fun _ ↦ 0)
    (congrArg (fun x : EuclideanSpace ℂ (V → Fin d) ↦ x (matched L fun _ ↦ 0)) h)
  have hnspan : Submodule.span ℂ {ψ} ≠ ⊥ := fun h ↦ hne (Submodule.span_singleton_eq_bot.mp h)
  rw [isGapped_zero_iff_inner (canonicalParent_posSemidef _), ← groundSpace_zero,
    hline, and_iff_right hnspan]
  constructor
  · intro hg f hf
    rw [← norm_embed_sq L hw, ← canonicalParent_energy_embed L hw]
    exact hg _ (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      ((inner_stateCoeff_embed L hw f).trans hf))
  · intro hh u hu
    let f := restrict L w u
    let r := u - embed L w f
    have hr : ∀ t, r (matched L t) = 0 := by
      intro t
      change u (matched L t) - embed L w (restrict L w u) (matched L t) = 0
      rw [embed_restrict_matched L hw, sub_self]
    have hdecomp : u = r + embed L w f := (sub_add_cancel _ _).symm
    have hψ : ψ = embed L w (fun _ ↦ 1) := by ext; simp [ψ, A, embed]
    have hc : (∑ t, (edgeWeight w t : ℂ) * f t) = 0 := by
      rw [← inner_stateCoeff_embed L hw]
      have he : ⟪ψ, u⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu
      have hr' : ⟪ψ, r⟫_ℂ = 0 := by
        rw [hψ]
        exact inner_eq_zero_symm.mp (inner_embed_eq_zero_of_mismatch L hw hr _)
      rw [hdecomp, inner_add_right, hr', zero_add] at he
      exact he
    have hn : ‖u‖ ^ 2 = ‖r‖ ^ 2 + ‖embed L w f‖ ^ 2 := by
      rw [hdecomp]
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
        _ _ (inner_embed_eq_zero_of_mismatch L hw hr f)
    rw [hn, mul_add]
    conv_rhs => rw [hdecomp, split_energy L hw hr f]
    refine add_le_add ((mul_le_of_le_one_left (sq_nonneg _) (heatBathGap_le_one L hw hq e hh)).trans
      (norm_sq_le_energy_of_mismatch L hw r hr)) ?_
    rw [norm_embed_sq L hw, canonicalParent_energy_embed L hw]
    exact hh f hc

end TNLean.PEPS.HiddenSpin
