/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSMultiSpecies
public import Mathlib.Topology.UnitInterval
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesOpenGap
import TNLean.MPS.ParentHamiltonian.Continuity.OpenGapContinuity
import QICLean.ManyBody.Hamiltonian.KernelGap

/-!
# Gaps of product vacua with boundary states along paths of parameters

The two-site projection of the `n`-species model depends continuously on the parameters `q i ≠ 0`
and the exchange phases, and the kernel dimension of an open chain does not depend on them. By the
stability of the gap of translates of a projection, the open chains have one gap for all lengths
and all parameters in a compact set on which `q i ≠ 0` and `‖q i‖ ≠ 1`.

In particular two models with positive parameters, in which the same species have parameter less
than one, are joined by the path that interpolates linearly between the parameters and between the
angles of the exchange phases, and the gap along this path has a positive lower bound independent
of the length of the chain. This is the path in the proof of sufficiency in the theorem on PVBS
classes of Bachmann and Nachtergaele, arXiv:1212.3718, Section 5.

## Main results

* `MPSTensor.exists_uniform_isGapped_pvbsMultiOpen`: the uniform gap on a compact set.
* `MPSTensor.exists_uniform_isGapped_pvbsMultiOpen_segment`: the uniform gap on the path.
-/

@[expose] public section

open Matrix ManyBody
open scoped ComplexOrder MPSTensor.PVBS

namespace MPSTensor

variable {n : ℕ}

/-- The two-site projection of the `n`-species model depends continuously on the parameters and
the exchange phases as long as no parameter vanishes. -/
theorem continuousOn_pvbsMultiLocalMatrix :
    ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → Fin n → ℂ) ↦ pvbsMultiLocalMatrix p.1 p.2)
      {p | (∀ i, p.1 i ≠ 0) ∧ IsPVBSExchangePhase p.2} := by
  refine continuousOn_pi.mpr fun σ ↦ continuousOn_pi.mpr fun τ ↦ ?_
  have hq (a : Fin (n + 1)) : Continuous
      fun p : (Fin n → ℂ) × (Fin n → Fin n → ℂ) ↦ pvbsMultiExtParam p.1 a :=
    Fin.cases continuous_const (fun i ↦ (continuous_apply i).comp continuous_fst) a
  have hη (a b : Fin (n + 1)) : Continuous
      fun p : (Fin n → ℂ) × (Fin n → Fin n → ℂ) ↦ pvbsMultiExtPhase p.2 a b :=
    Fin.cases continuous_const (fun i ↦ Fin.cases continuous_const
      (fun j ↦ (continuous_apply_apply i j).comp continuous_snd) b) a
  refine ContinuousOn.congr (f := fun p ↦ pvbsLocalStep p.1 p.2 (σ 0) (σ 1)
    (Pi.single (M := fun _ ↦ ℂ) τ 1 σ) (Pi.single (M := fun _ ↦ ℂ) τ 1 (σ ∘ Equiv.swap 0 1))) ?_
    fun p hp ↦ (congrFun (Matrix.mulVec_single_one (pvbsMultiLocalMatrix p.1 p.2) τ) σ).symm.trans
      (pvbsMultiLocalMatrix_mulVec_apply p.1 hp.2 _ σ)
  unfold pvbsLocalStep
  split_ifs with hab h0
  · exact continuousOn_const
  · exact continuousOn_const
  · have hd : ∀ p ∈ {p : (Fin n → ℂ) × (Fin n → Fin n → ℂ) |
        (∀ i, p.1 i ≠ 0) ∧ IsPVBSExchangePhase p.2},
        ‖pvbsMultiExtParam p.1 (σ 0)‖ ^ 2 + ‖pvbsMultiExtParam p.1 (σ 1)‖ ^ 2 ≠ 0 := fun p hp ↦ by
      have h : pvbsMultiExtParam p.1 (σ 0) ≠ 0 := Fin.cases one_ne_zero hp.1 (σ 0)
      have := norm_pos_iff.mpr h
      positivity
    refine ContinuousOn.congr ?_ fun p hp ↦ ite_eq_right (hd p hp)
    refine ContinuousOn.div (Continuous.continuousOn ?_) (Continuous.continuousOn ?_)
      fun p hp ↦ Complex.ofReal_ne_zero.mpr (hd p hp)
    · have := hq (σ 0)
      have := hq (σ 1)
      have := hη (σ 1) (σ 0)
      fun_prop
    · have := hq (σ 0)
      have := hq (σ 1)
      fun_prop

/-- **A uniform gap on compact sets of parameters.** On a compact set of admissible exchange
phases and parameters with `q i ≠ 0` and `‖q i‖ ≠ 1`, the open chains of the `n`-species model
have one positive gap for all parameters and all lengths `N ≥ 2`. arXiv:1212.3718, Section 5. -/
theorem exists_uniform_isGapped_pvbsMultiOpen
    {K : Set ((Fin n → ℂ) × (Fin n → Fin n → ℂ))} (hK : IsCompact K)
    (h : ∀ p ∈ K, (∀ i, p.1 i ≠ 0 ∧ ‖p.1 i‖ ≠ 1) ∧ IsPVBSExchangePhase p.2) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ p ∈ K, ∀ N : ℕ, 2 ≤ N → IsGapped (Hopen p.1 p.2 N).hamiltonian 0 γ := by
  obtain ⟨γ, hγ, hgap⟩ := Interaction.exists_uniform_hasGapAboveKernel_chainTranslates hK
    (P := fun p ↦ pvbsMultiLocalMatrix p.1 p.2)
    (fun p _ ↦ isStarProjection_pvbsMultiLocalMatrix p.1 p.2)
    (continuousOn_pvbsMultiLocalMatrix.mono fun p hp ↦ ⟨fun i ↦ ((h p hp).1 i).1, (h p hp).2⟩)
    one_le_two (fun N _ p hp q hq ↦
      (finrank_ker_pvbsMultiOpenInteraction (fun i ↦ ((h p hp).1 i).1) (h p hp).2 N).trans
        (finrank_ker_pvbsMultiOpenInteraction (fun i ↦ ((h q hq).1 i).1) (h q hq).2 N).symm)
    fun p hp ↦ by
      obtain ⟨γ, hγ, hgap⟩ := exists_pos_isGapped_pvbsMultiOpen (fun i ↦ ((h p hp).1 i).2)
        (h p hp).2
      exact ⟨γ, hγ, fun N hN ↦ (isGapped_zero_iff.mp (hgap hN)).2⟩
  exact ⟨γ, hγ, fun p hp N hN ↦ isGapped_zero_iff.mpr
    ⟨groundSpace_pvbsMultiOpenInteraction_ne_bot p.1 (h p hp).2 N, hgap p hp N hN⟩⟩

/-- **The path between two models.** Let `x i, y i > 0` be different from `1`, with `x i < 1`
exactly when `y i < 1`, and let `θ`, `φ` be antisymmetric angles. The path of `n`-species models
with parameters `(1 - t) x i + t y i` and exchange phases `exp (i ((1 - t) θ i j + t φ i j))` has
one positive gap for all `t ∈ [0, 1]` and all lengths `N ≥ 2`. arXiv:1212.3718, Section 5, the
interpolating path in the proof of the theorem on PVBS classes, after the species of the two
models have been matched. -/
theorem exists_uniform_isGapped_pvbsMultiOpen_segment {x y : Fin n → ℝ}
    (hx : ∀ i, 0 < x i ∧ x i ≠ 1) (hy : ∀ i, 0 < y i ∧ y i ≠ 1) (hxy : ∀ i, x i < 1 ↔ y i < 1)
    {θ φ : Fin n → Fin n → ℝ} (hθ : ∀ i j, θ j i = -θ i j) (hφ : ∀ i j, φ j i = -φ i j) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ t : unitInterval, ∀ N : ℕ, 2 ≤ N →
      IsGapped (Hopen (fun i ↦ (((1 - t) * x i + t * y i : ℝ) : ℂ))
        (fun i j ↦ Complex.exp (((1 - t) * θ i j + t * φ i j : ℝ) * Complex.I)) N).hamiltonian
          0 γ := by
  let f : unitInterval → (Fin n → ℂ) × (Fin n → Fin n → ℂ) := fun t ↦
    (fun i ↦ (((1 - t) * x i + t * y i : ℝ) : ℂ),
      fun i j ↦ Complex.exp (((1 - t) * θ i j + t * φ i j : ℝ) * Complex.I))
  have hf : Continuous f := by fun_prop
  -- Between two parameters on the same side of `1` every parameter is on that side.
  have hside (t : unitInterval) (i : Fin n) :
      0 < (1 - (t : ℝ)) * x i + t * y i ∧ (1 - (t : ℝ)) * x i + t * y i ≠ 1 := by
    have h0 := t.property.1
    have h1 := sub_nonneg.mpr t.property.2
    rcases (hx i).2.lt_or_gt with h | h
    · have := convex_Ioo (0 : ℝ) 1 ⟨(hx i).1, h⟩ ⟨(hy i).1, (hxy i).mp h⟩ h1 h0
        (sub_add_cancel _ _)
      exact ⟨this.1, this.2.ne⟩
    · have h' : 1 < y i := lt_of_le_of_ne (not_lt.mp fun h' ↦ h.not_gt ((hxy i).mpr h'))
        (hy i).2.symm
      have : 1 < (1 - (t : ℝ)) * x i + t * y i :=
        convex_Ioi (1 : ℝ) h h' h1 h0 (sub_add_cancel _ _)
      exact ⟨zero_lt_one.trans this, this.ne'⟩
  have hphase (t : unitInterval) : IsPVBSExchangePhase (f t).2 := by
    refine ⟨fun i j ↦ Complex.norm_exp_ofReal_mul_I _, fun i j ↦ ?_, fun i ↦ ?_⟩
    · simp only [f, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, hθ i j, hφ i j]
      congr 1
      push_cast
      ring
    · simp [f, self_eq_neg.mp (hθ i i), self_eq_neg.mp (hφ i i)]
  have hparam (t : unitInterval) (i : Fin n) : (f t).1 i ≠ 0 ∧ ‖(f t).1 i‖ ≠ 1 := by
    refine ⟨Complex.ofReal_ne_zero.mpr (hside t i).1.ne', ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (hside t i).1.le]
    exact (hside t i).2
  obtain ⟨γ, hγ, hgap⟩ := exists_uniform_isGapped_pvbsMultiOpen (isCompact_range hf)
    (Set.forall_mem_range.mpr fun t ↦ ⟨hparam t, hphase t⟩)
  exact ⟨γ, hγ, fun t N hN ↦ hgap (f t) (Set.mem_range_self t) N hN⟩

end MPSTensor
