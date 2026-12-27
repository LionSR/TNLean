/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Tensor.Network.Defs
public import TNLean.PEPS.Examples.HiddenSpin.Moments
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Basic

/-!
# Injective diagonal PEPS from hidden spins

A vertex reads its incident edge labels `t` and multiplies the corresponding physical
basis vector by the square root of the local partition function `∑ a, w v t a`. The PEPS
has one nonzero coefficient for each edge configuration. Its squared amplitudes and the
hidden spin weights are the two marginals of the same positive measure.
-/

@[expose] public section

noncomputable section

open ManyBody (Edge)

namespace TNLean.PEPS.HiddenSpin

variable {V α : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q d : ℕ} [Fintype α]
  (L : (v : V) → (IncidentEdge G v → Fin q) ≃ Fin d)
  (w : (v : V) → (IncidentEdge G v → Fin q) → α → ℝ)

/-- The physical letter records every incident edge label. -/
def tensor : Tensor G d where
  bondDim _ := q
  component v t k := if L v t = k then (Real.sqrt (∑ a, w v t a) : ℂ) else 0

/-- The matched physical configurations, with one common label at both ends of each bond. -/
def matched (t : Edge G → Fin q) (v : V) : Fin d := L v fun e ↦ t e.val

omit [Fintype V] [DecidableRel G.Adj] in
lemma matched_injective : Function.Injective (matched L) := by
  intro t u h
  funext e
  exact congrFun ((L e.val.1).injective (congrFun h e.val.1)) (edgeLeftIncident e)

/-- Weight after summing out all edge labels. -/
def hiddenWeight (s : V → α) : ℝ :=
  ∑ t : Edge G → Fin q, ∏ v, w v (fun e ↦ t e.val) (s v)

/-- A physical diagonal observable estimating a hidden one-site observable. -/
def estimate (x : V → α → ℝ) (v : V) (k : Fin d) : ℝ :=
  mean (w v ((L v).symm k)) (x v)

variable [Nonempty α] {w} (hw : ∀ v t a, 0 < w v t a)

omit [Fintype V] in
include hw in
/-- Positive local weights give injective site maps in the physical dimension `q ^ degree`. -/
theorem tensor_isInjective [Finite V] (hq : 0 < q) : (tensor L w).IsInjective := by
  let := Fintype.ofFinite V
  refine ⟨fun v ↦ Fintype.linearIndependent_iff.mpr fun g hg t ↦ ?_, fun _ ↦ hq⟩
  have he := congrFun hg (L v t)
  have hp := Real.sqrt_pos.mpr
    (Finset.sum_pos (s := Finset.univ) (fun a _ ↦ hw v t a) Finset.univ_nonempty)
  rw [Finset.sum_apply, Finset.sum_eq_single t] at he
  · simpa [tensor, hp.ne'] using he
  · intro u _ hn
    have hu : L v u ≠ L v t := fun h ↦ hn ((L v).injective h)
    simp [tensor, hu]
  · simp

omit [Nonempty α] in
/-- Only the matched terms in the bond sum can have nonzero amplitude. -/
lemma stateCoeff_tensor (σ : V → Fin d) :
    stateCoeff (tensor L w) σ =
      ∑ t : Edge G → Fin q, if matched L t = σ then
        ∏ v, (Real.sqrt (∑ a, w v (fun e ↦ t e.val) a) : ℂ) else 0 := by
  unfold stateCoeff
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [tensor, Fintype.prod_ite_zero, funext_iff, matched]

omit [Nonempty α] in
include hw in
/-- Every diagonal moment is a sum over matched configurations with positive classical weights. -/
theorem diagonal_moment (f : (V → Fin d) → ℝ) :
    (∑ σ, ‖stateCoeff (tensor L w) σ‖ ^ 2 * f σ) =
      ∑ t : Edge G → Fin q, (∏ v, ∑ a, w v (fun e ↦ t e.val) a) * f (matched L t) := by
  symm
  refine Fintype.sum_of_injective (matched L) (matched_injective L) _ _ ?_ ?_
  · intro σ h
    have hz : stateCoeff (tensor L w) σ = 0 := by
      rw [stateCoeff_tensor]
      exact Finset.sum_eq_zero fun t _ ↦ ite_eq_right (fun he ↦ h ⟨t, he⟩)
    simp [hz]
  · intro t
    rw [stateCoeff_tensor]
    simp only [(matched_injective L).eq_iff, Fintype.sum_ite_eq', norm_prod, ← Finset.prod_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine congrArg (· * f (matched L t)) (Finset.prod_congr rfl fun v _ ↦ ?_)
    exact (Real.sq_sqrt (Finset.sum_nonneg fun a _ ↦ (hw v _ a).le)).symm

omit [Nonempty α] in
/-- Exchange the two finite sums in the joint spin and edge measure. -/
theorem sum_hiddenWeight_mul (f : (V → α) → ℝ) :
    (∑ s, hiddenWeight w s * f s) = ∑ t : Edge G → Fin q,
      ∑ s, (∏ v, w v (fun e ↦ t e.val) (s v)) * f s := by
  simp only [hiddenWeight, Finset.sum_mul]
  rw [Finset.sum_comm]

include hw

omit [Nonempty α] in
/-- The partition function of the hidden spins is the squared norm of the PEPS. -/
theorem sum_hiddenWeight :
    (∑ s, hiddenWeight w s) = ∑ σ, ‖stateCoeff (tensor L w) σ‖ ^ 2 := by
  have h := sum_hiddenWeight_mul (w := w) fun _ ↦ 1
  have h' := diagonal_moment L hw (fun _ ↦ 1)
  simp only [mul_one] at h h'
  rw [h, h']
  exact Finset.sum_congr rfl fun t _ ↦
    (Fintype.prod_sum (fun v a ↦ w v (fun e ↦ t e.val) a)).symm

/-- The mean of the sum of the estimators is exactly the mean of the hidden total spin. -/
theorem first_moment (x : V → α → ℝ) :
    (∑ s, hiddenWeight w s * ∑ v, x v (s v)) =
      ∑ σ, ‖stateCoeff (tensor L w) σ‖ ^ 2 * ∑ v, estimate L w x v (σ v) := by
  rw [sum_hiddenWeight_mul, diagonal_moment L hw]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [estimate, matched, Equiv.symm_apply_apply]
  exact sum_prod_mul_sum_eq (fun v a ↦ hw v (fun e ↦ t e.val) a) x

/-- The loss in second moment is the sum of the one-site conditional variances. -/
theorem second_moment (x : V → α → ℝ) :
    (∑ s, hiddenWeight w s * (∑ v, x v (s v)) ^ 2) =
      ∑ σ, ‖stateCoeff (tensor L w) σ‖ ^ 2 *
        ((∑ v, estimate L w x v (σ v)) ^ 2 +
          ∑ v, (estimate L w (fun u a ↦ x u a ^ 2) v (σ v) -
            estimate L w x v (σ v) ^ 2)) := by
  rw [sum_hiddenWeight_mul, diagonal_moment L hw]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [estimate, matched, Equiv.symm_apply_apply]
  exact sum_prod_mul_sum_sq_eq (fun v a ↦ hw v (fun e ↦ t e.val) a) x

/-- Conditional averaging preserves two-point functions between different sites. -/
theorem pair_moment (x : V → α → ℝ) {i j : V} (hne : i ≠ j) :
    (∑ s, hiddenWeight w s * (x i (s i) * x j (s j))) =
      ∑ σ, ‖stateCoeff (tensor L w) σ‖ ^ 2 *
        (estimate L w x i (σ i) * estimate L w x j (σ j)) := by
  rw [sum_hiddenWeight_mul, diagonal_moment L hw]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [estimate, matched, Equiv.symm_apply_apply]
  simpa only [ite_eq_right hne, add_zero] using
    sum_prod_mul_pair_eq (fun v a ↦ hw v (fun e ↦ t e.val) a) x i j

end TNLean.PEPS.HiddenSpin
