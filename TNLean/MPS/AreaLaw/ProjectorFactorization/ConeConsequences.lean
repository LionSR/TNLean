/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.SourceConsequences
public import TNLean.MPS.AreaLaw.ProjectorFactorization.OrderScale
public import TNLean.MPS.AreaLaw.ProjectorFactorization.OrderPropagation

/-!
# Entropy and approximation at the site propagation length

Project results for the setting of Hastings, arXiv:0705.2024v4, lines 96–112,
136–144 and 505–557. These constructors give all three consequences
`HasProjectorDecay.entropy`, `HasProjectorDecay.exists_isOpenMPS_infidelity_le`
and `HasProjectorDecay.exists_isOpenMPS_of_infidelity`. No unrestricted
support count enters the answers. On-site terms enter only the prefactor.
-/

@[expose] public section

noncomputable section

open Real Finset ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.Hastings

/-- Length from a moment at inverse range. The argument `b` excludes all
one-site fields. -/
def siteLength (R : ℕ) (b Δ : ℝ) := 24 * rangeStep R * max 2 (2 * b / Δ)

/-- Prefactor from an endpoint bound `A` and a moment bound `b`. -/
def siteConst (R : ℕ) (A b Δ : ℝ) :=
  12 * √(4 * (rangeStep R + 1) / 3) *
    max (2 * (rangeStep R * A) * exp 1 / Δ) (max 2 (2 * b / Δ))

/-- The site length always satisfies the MPS theorem's lower threshold. -/
theorem fortyEight_le_siteLength (R : ℕ) (b Δ : ℝ) : 48 ≤ siteLength R b Δ := by
  have := one_le_rangeStep_cast R
  have := le_max_left 2 (2 * b / Δ)
  exact (by norm_num : (48 : ℝ) ≤ 24 * 1 * 2).trans (by unfold siteLength; gcongr)

namespace HasProjectorDecay

variable {L q R : ℕ} {Ω : EuclideanSpace ℂ (Fin L → Fin q)}

/-- Larger lengths and larger amplitudes preserve uniform decay. -/
theorem mono {τ τ' C C' : ℝ} (hp : HasProjectorDecay Ω τ C) (ht : τ ≤ τ') (hc : C ≤ C') :
    HasProjectorDecay Ω τ' C' := by
  have := hp.pos
  have : 0 ≤ C' := zero_le_one.trans (hp.coeff.trans hc)
  refine ⟨hp.unit, hp.pos.trans_le ht, hp.coeff.trans hc, ?_⟩
  intro c l hcl
  obtain ⟨OB, OL, OR, hf⟩ := hp.factor c l hcl
  refine ⟨OB, OL, OR, hf.mono ?_⟩
  gcongr

private theorem coneConst_le_siteConst {A b Δ J : ℝ} (hJ : 0 ≤ J)
    (hA : ((max 1 (chainCutCount R) : ℕ) : ℝ) * J ≤ rangeStep R * A) (hΔ : 0 < Δ) :
    coneConst R (J / Δ) (4 * (rangeStep R + 1)) (2 * b / Δ) (rangeStep R) ≤
      siteConst R A b Δ := by
  have hs : chainTimeRate R (J / Δ) ≤ 2 * (rangeStep R * A) * exp 1 / Δ := by
    rw [chainTimeRate, abs_of_nonneg (by positivity), ← mul_div_assoc, ← mul_div_assoc,
      div_mul_eq_mul_div]
    gcongr
  have hx : (1 : ℝ) ≤ 4 * (rangeStep R + 1) / 3 := by
    linarith only [one_le_rangeStep_cast R]
  rw [coneConst, coneOffset, sub_self, mul_zero, zero_div, exp_zero, mul_one,
    coneAmplitude, max_eq_right hx, ← mul_assoc, siteConst, chainScale]
  refine mul_le_mul_of_nonneg_left (max_le ?_ (le_max_right _ _)) (by positivity)
  exact max_le ((le_max_left _ _).trans (le_max_right _ _)) (hs.trans (le_max_left _ _))

variable [NeZero q] {E₀ Δ A b a J u : ℝ} {f : ℕ → ℝ}
  (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian)
  (hΔ : 0 < Δ) (hΩ : ‖Ω‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
  (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω})

include hh hΔ hΩ hgap hspan

/-- The total strength at each endpoint and the spatial moment give
a dimension-free projector estimate. -/
theorem of_endpoint_moment (ha : 0 ≤ A)
    (he : ∀ (right : Bool) (i : ℕ),
      ∑ X ∈ univ.filter (fun X : ChainSupport L R ↦ (X.endpoint right).val = i),
        ‖h.term X‖ ≤ A)
    (hm : h.HasSiteMoment (rangeStep R : ℝ)⁻¹ b) :
    HasProjectorDecay Ω (siteLength R b Δ) (siteConst R A b Δ) := by
  have hb := (ChainInteraction.hasCutBound_of_start ha (he false)).rangeBudget ha he
  have ht := hm.timeCone hh (one_le_rangeStep_cast R) le_rfl
  refine (of_timeCone h hh hb hΔ hΩ hgap hspan ht).mono ?_
    (coneConst_le_siteConst hb.nonneg (rangeBudget_mul_count_le R ha le_rfl) hΔ)
  unfold coneLength siteLength
  exact le_of_eq (by ring)

/-- Order profiles allow the two strengths to be evaluated separately. -/
theorem of_order_moment (hf : h.HasOrderBound f)
    (ha : orderEndpointStrength R f ≤ A) (hb : orderMoment R (rangeStep R : ℝ)⁻¹ f ≤ b) :
    HasProjectorDecay Ω (siteLength R b Δ) (siteConst R A b Δ) :=
  of_endpoint_moment h hh hΔ hΩ hgap hspan
    ((orderEndpointStrength_nonneg R hf.nonneg).trans ha)
    (fun right i ↦ (hf.endpoint right i).trans ha) ((hf.moment (by positivity)).mono hb)


omit hh hΔ hΩ hgap hspan in
private theorem exp_range_le (R : ℕ) :
    exp ((rangeStep R : ℝ)⁻¹ * R) ≤ exp 1 := by
  rw [← div_eq_inv_mul, exp_le_exp, div_le_one (rangeStep_pos _)]
  exact_mod_cast le_rangeStep R

/-- At fixed order `k+2` the length grows at most as `R^(k+2)`. Fields
change neither the power nor its coefficient. -/
theorem of_fieldAndBody (k : ℕ) (hJ : 0 ≤ J) (hf : h.HasOrderBound (fieldAndBody k a J)) :
    let b := ((k + 2 : ℕ) : ℝ) * R.choose (k + 1) *
      ((1 + ((k + 1 : ℕ) : ℝ) * exp 1) * J)
    HasProjectorDecay Ω (siteLength R b Δ) (siteConst R (a + R.choose (k + 1) * J) b Δ) := by
  intro b
  refine of_order_moment h hh hΔ hΩ hgap hspan hf
    (orderEndpointStrength_fieldAndBody _ _ _ _).le ?_
  rw [orderMoment_fieldAndBody]
  unfold b
  gcongr
  exact exp_le_exp.mp (exp_range_le _)

/-- Inverse-range suppression for each additional site gives a length
linear in range even with unbounded interaction order. -/
theorem of_geometric (hf : h.HasOrderBound f) (hJ : 0 ≤ J) (hu : 0 ≤ u)
    (hc : ∀ k ≤ R, f (k + 1) ≤ J * (u / R) ^ k) :
    let b := u * J * exp u * (2 + (2 + u) * exp 1)
    HasProjectorDecay Ω (siteLength R b Δ) (siteConst R (J * exp u) b Δ) := by
  intro b
  refine of_order_moment h hh hΔ hΩ hgap hspan hf ?_ ?_
  · exact orderEndpointStrength_geometric_le R hf.nonneg hJ hu hc
  · refine (orderMoment_geometric_le R _ hJ hu (fun k hk ↦ hc (k + 1) hk)).trans ?_
    unfold b
    gcongr
    exact exp_le_exp.mp (exp_range_le _)

/-- Sparse chains. Only the incident strength and the sum weighted by
support size at a site are needed. The latter sum excludes fields. -/
theorem of_site_strengths (ha : 0 ≤ A) (hb : 0 ≤ b)
    (hs : ∀ i : Fin L, ∑ X ∈ univ.filter (fun X : ChainSupport L R ↦ i ∈ X.val),
      ‖h.term X‖ ≤ A)
    (ht : ∀ i : Fin L, ∑ X ∈ ChainInteraction.multiAt R i, X.val.card * ‖h.term X‖ ≤ b) :
    HasProjectorDecay Ω (siteLength R (exp 1 * b) Δ) (siteConst R A (exp 1 * b) Δ) := by
  refine of_endpoint_moment h hh hΔ hΩ hgap hspan ha ?_
    (h.hasSiteMoment_of_multiAt (by positivity) (by positivity) ?_)
  · intro right i
    by_cases hi : i < L
    · refine le_trans ?_ (hs ⟨i, hi⟩)
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ norm_nonneg _)
      intro X hX
      have he : X.endpoint right = ⟨i, hi⟩ := Fin.ext (mem_filter.mp hX).2
      exact mem_filter.mpr ⟨mem_univ _, he ▸ X.endpoint_mem right⟩
    · rw [filter_eq_empty_iff.mpr (fun X _ ↦ ne_of_lt ((X.endpoint right).isLt.trans_le
        (le_of_not_gt hi))), sum_empty]
      exact ha
  · intro i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht i) (exp_pos 1).le)
    rw [Finset.mul_sum]
    refine sum_le_sum fun X hX ↦ ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hp := (mem_filter.mp hX).2.2
    have hw := mul_le_mul_of_nonneg_left (exp_range_le R)
      (Nat.cast_nonneg (α := ℝ) (X.val.card - 1))
    rw [Nat.cast_sub hp.le, Nat.cast_one] at hw ⊢
    linarith only [hw, one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]

end HasProjectorDecay
end TNLean.MPS.AreaLaw.Hastings
