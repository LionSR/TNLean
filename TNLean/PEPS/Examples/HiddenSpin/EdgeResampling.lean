/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.HiddenSpin.ConditionalSupport
public import TNLean.PEPS.Examples.HiddenSpin.HeatBath
public import QICLean.ManyBody.Hamiltonian.KernelGap

/-!
# Intertwining the nearest-neighbor PEPS projector and heat-bath resampling

Multiplication by the positive amplitudes identifies functions of bond labels with
vectors in the matched subspace. Under this identification, the placed canonical term
is exactly the identity minus a single-edge conditional expectation.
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

/-- Multiply a function of edge letters by the PEPS amplitudes. -/
def embed (f : (Edge G → Fin q) → ℂ) : EuclideanSpace ℂ (V → Fin d) :=
  WithLp.toLp 2 fun σ ↦ stateCoeff (tensor L w) σ * f (readEdges L σ)

/-- On matched configurations divide out the PEPS amplitude. -/
def restrict (u : EuclideanSpace ℂ (V → Fin d)) (t : Edge G → Fin q) : ℂ :=
  u (matched L t) / stateCoeff (tensor L w) (matched L t)

theorem embed_matched (f : (Edge G → Fin q) → ℂ) (t : Edge G → Fin q) :
    embed L w f (matched L t) = stateCoeff (tensor L w) (matched L t) * f t := by
  simp [embed]

theorem embed_sub (f g : (Edge G → Fin q) → ℂ) :
    embed L w (f - g) = embed L w f - embed L w g := by
  ext σ
  simp [embed, mul_sub]

theorem embed_eq_zero_off_range (f : (Edge G → Fin q) → ℂ) {σ : V → Fin d}
    (h : σ ∉ Set.range (matched L)) : embed L w f σ = 0 := by
  have hn : ¬ ∀ e, AgreesAt L σ e := fun ha ↦ h ⟨_, matched_readEdges L ha⟩
  obtain ⟨e, he⟩ := not_forall.mp hn
  exact mul_eq_zero_of_left (stateCoeff_eq_zero_of_mismatch L w he) _

omit [Fintype V] [DecidableRel G.Adj] in
/-- Equal exterior records determine every edge letter except the internal ones. -/
theorem eq_of_exterior {t s : Edge G → Fin q} {R : Finset V}
    (h : ∀ v ∉ R, matched L t v = matched L s v) (f : Edge G)
    (hf : ¬(f.val.1 ∈ R ∧ f.val.2 ∈ R)) : t f = s f := by
  by_cases hl : f.val.1 ∈ R
  · exact congrFun ((L _).injective (h _ (fun hr ↦ hf ⟨hl, hr⟩))) (edgeRightIncident f)
  · exact congrFun ((L _).injective (h _ hl)) (edgeLeftIncident f)

/-- Functions of all the letters except e give vectors killed by the term at e. -/
theorem edgePenalty_embed_eq_zero (e : Edge G) (f : (Edge G → Fin q) → ℂ)
    (hf : ∀ t s, (∀ j ≠ e, t j = s j) → f t = f s) :
    toEuclideanLin (edgePenalty (tensor L w) e) (embed L w f) = 0 := by
  let R := edgePairRegion e
  change WithLp.toLp 2 (_ *ᵥ (embed L w f).ofLp) = 0
  rw [WithLp.toLp_eq_zero, edgePenalty, place_mulVec_eq_zero_iff _ _
    (isRegionParentInteraction_canonical _ _)]
  intro τ
  let σ (x : RegionPhysicalConfig (d := d) R) := assembleRegionσ R x τ
  by_cases hex : ∃ x, σ x ∈ Set.range (matched L)
  · obtain ⟨x, s, hs⟩ := hex
    change (fun y ↦ embed L w f (σ y)) ∈ _
    suffices hsm : (fun y ↦ embed L w f (σ y)) =
      f s • (fun y ↦ stateCoeff (tensor L w) (σ y)) by
      rw [hsm]
      exact Submodule.smul_mem _ _ (stateCoeff_slice_mem_regionGroundSpace (tensor L w) R τ)
    · funext y
      by_cases hy : σ y ∈ Set.range (matched L)
      · obtain ⟨t, ht⟩ := hy
        have he (v) (hv : v ∉ R) : matched L t v = matched L s v := by
          rw [ht, hs]
          simp [σ, assembleRegionσ, hv]
        have hf' := hf t s fun j hj ↦ eq_of_exterior L he j fun h ↦
          hj (eq_of_mem_edgePairRegion _ _ h.1 h.2)
        simp only [Pi.smul_apply, smul_eq_mul, ← ht, embed_matched, hf', mul_comm]
      · have hz : stateCoeff (tensor L w) (σ y) = 0 := by
          rw [stateCoeff_tensor]
          exact Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun h ↦ hy ⟨t, h⟩
        simp [embed_eq_zero_off_range L w f hy, hz]
  · have hzero : (fun y ↦ embed L w f (σ y)) = 0 :=
      funext fun y ↦ embed_eq_zero_off_range L w f fun h ↦ hex ⟨y, h⟩
    change (fun y ↦ embed L w f (σ y)) ∈ _
    rw [hzero]
    exact Submodule.zero_mem _

variable {w} [Nonempty α] (hw : ∀ v t a, 0 < w v t a)

include hw in
theorem embed_restrict_matched (u : EuclideanSpace ℂ (V → Fin d)) (t : Edge G → Fin q) :
    embed L w (restrict L w u) (matched L t) = u (matched L t) := by
  rw [embed_matched, restrict, mul_div_cancel₀ _ (stateCoeff_matched_ne_zero L hw t)]

include hw in
theorem inner_embed (u : EuclideanSpace ℂ (V → Fin d)) (f : (Edge G → Fin q) → ℂ) :
    ⟪u, embed L w f⟫_ℂ =
      ∑ t, (edgeWeight w t : ℂ) * f t * star (restrict L w u t) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  symm
  refine Fintype.sum_of_injective (matched L) (matched_injective L) _ _ ?_ ?_
  · intro σ h
    rw [embed_eq_zero_off_range L w f h, zero_mul]
  · intro t
    rw [embed_matched, Pi.star_apply, ← norm_stateCoeff_matched_sq L hw t,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
    have hu := embed_restrict_matched L hw u t
    rw [embed_matched] at hu
    rw [← hu, star_mul]
    ring

omit [Nonempty α] in
include hw in
theorem norm_embed_sq (f : (Edge G → Fin q) → ℂ) :
    ‖embed L w f‖ ^ 2 = ∑ t, edgeWeight w t * ‖f t‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  symm
  refine Fintype.sum_of_injective (matched L) (matched_injective L) _ _ ?_ ?_
  · intro σ h
    simp [embed_eq_zero_off_range L w f h]
  · intro t
    rw [embed_matched, norm_mul, mul_pow, norm_stateCoeff_matched_sq L hw]


theorem edgePenalty_idem (A : Tensor G d) (e : Edge G)
    (u : EuclideanSpace ℂ (V → Fin d)) :
    toEuclideanLin (edgePenalty A e) (toEuclideanLin (edgePenalty A e) u) =
      toEuclideanLin (edgePenalty A e) u := by
  simp only [← coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe,
    ← mul_apply_eq_comp, ← map_mul, (edgePenalty_isStarProjection A e).isIdempotentElem.eq]

theorem edgePenalty_symmetric (A : Tensor G d) (e : Edge G) :
    (toEuclideanLin (edgePenalty A e)).IsSymmetric :=
  isSymmetric_toEuclideanLin_iff.mpr (edgePenalty_isStarProjection A e).isSelfAdjoint

variable [NeZero q]

include hw in
/-- **Single-edge intertwining.** On matched configurations the canonical term
is the heat-bath Dirichlet operator for the marginal on bond letters. -/
theorem edgePenalty_embed (e : Edge G) (f : (Edge G → Fin q) → ℂ) :
    toEuclideanLin (edgePenalty (tensor L w) e) (embed L w f) =
      embed L w (f - resample (edgeWeight w) e f) := by
  let Q := toEuclideanLin (edgePenalty (tensor L w) e)
  let v := embed L w (f - resample (edgeWeight w) e f)
  have hk : Q (v - Q v) = 0 := by
    rw [map_sub, show Q (Q v) = Q v from edgePenalty_idem _ _ _, sub_self]
  have ho : ⟪v - Q v, v⟫_ℂ = 0 := by
    have hk' : edgePenalty (tensor L w) e *ᵥ (v - Q v).ofLp = 0 :=
      (WithLp.toLp_eq_zero (p := 2)).mp hk
    change ⟪v - Q v, embed _ _ _⟫_ℂ = 0
    rw [inner_embed L hw]
    exact sum_resample_residual_eq_zero (edgeWeight w) (edgeWeight_pos hw) e f
      (fun t ↦ star (restrict L w (v - Q v) t))
      (fun t s h ↦ congrArg star (ratio_eq_of_edgePenalty_zero L hw hk' t s h))
  have hfix : v = Q v := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have hq : ⟪v - Q v, Q v⟫_ℂ = 0 := by
      rw [← show Q.IsSymmetric from edgePenalty_symmetric _ _, hk, inner_zero_left]
    rw [inner_sub_right, ho, hq, sub_zero]
  refine Eq.trans ?_ hfix.symm
  unfold v Q
  rw [embed_sub, map_sub, edgePenalty_embed_eq_zero L w e _
    (fun _ _ h ↦ resample_eq _ _ _ h), sub_zero]

include hw in
/-- The complementary subspace, supported on mismatches, is invariant too. -/
theorem edgePenalty_vanishes_on_matched (e : Edge G)
    {u : EuclideanSpace ℂ (V → Fin d)} (hu : ∀ t, u (matched L t) = 0)
    (t : Edge G → Fin q) :
    toEuclideanLin (edgePenalty (tensor L w) e) u (matched L t) = 0 := by
  classical
  let f (s : Edge G → Fin q) : ℂ := if s = t then 1 else 0
  have ho : ⟪toEuclideanLin (edgePenalty (tensor L w) e) u, embed L w f⟫_ℂ = 0 := by
    rw [edgePenalty_symmetric, edgePenalty_embed L hw, inner_embed L hw]
    simp [restrict, hu]
  rw [inner_embed L hw] at ho
  simp only [f, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at ho
  have h := (mul_eq_zero.mp ho).resolve_left (Complex.ofReal_ne_zero.mpr
    (edgeWeight_pos hw t).ne')
  simpa only [star_eq_zero, restrict, div_eq_zero_iff, stateCoeff_matched_ne_zero L hw t,
    or_false] using h

include hw in
/-- A mismatch at e costs one unit of energy under the term at e. -/
theorem edgePenalty_apply_of_mismatch {e : Edge G}
    (u : EuclideanSpace ℂ (V → Fin d)) {σ : V → Fin d} (h : ¬ AgreesAt L σ e) :
    toEuclideanLin (edgePenalty (tensor L w) e) u σ = u σ := by
  let Q := toEuclideanLin (edgePenalty (tensor L w) e)
  have hk : Q (u - Q u) = 0 := by
    rw [map_sub, show Q (Q u) = Q u from edgePenalty_idem _ _ _, sub_self]
  have hk' : edgePenalty (tensor L w) e *ᵥ (u - Q u).ofLp = 0 :=
    (WithLp.toLp_eq_zero (p := 2)).mp hk
  exact (sub_eq_zero.mp (zero_of_edgePenalty_zero_of_mismatch L hw hk' σ h)).symm

end TNLean.PEPS.HiddenSpin
