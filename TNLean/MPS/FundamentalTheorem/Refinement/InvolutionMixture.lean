/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.Defs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Odd roots of mixtures of commuting involutions

Use the difference of the two probabilities as the parameter.
For odd powers this parameter is raised to the same power. The
construction stays in the convex hull of the two channels.
-/

@[expose] public section

open Matrix

namespace MPSTensor.LayerCut

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "End" => Module.End ℂ Mat

/-- The affine combination with weights \((1+t)/2,(1-t)/2\). -/
noncomputable def mixture (A B : End) (t : ℝ) : End :=
  (((1 + t) / 2 : ℝ) : ℂ) • A + (((1 - t) / 2 : ℝ) : ℂ) • B

/-- A channel is a convex combination of two commuting channels
whose squares are the identity. -/
def IsInvolutionMixture (E : End) : Prop :=
  ∃ (A B : End) (t : ℝ), IsChannel A ∧ IsChannel B ∧ A * A = 1 ∧ B * B = 1 ∧
    A * B = B * A ∧ t ∈ Set.Icc (-1) 1 ∧ E = mixture A B t

variable {A B : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}

theorem isChannel_mixture (ha : IsChannel A) (hb : IsChannel B) {t : ℝ}
    (ht : t ∈ Set.Icc (-1) 1) : IsChannel (mixture A B t) := by
  have hp : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
  have hq : 0 ≤ (1 - t) / 2 := by linarith [ht.2]
  refine ⟨(ha.cp.smul_nonneg hp).add (hb.cp.smul_nonneg hq), fun X ↦ ?_⟩
  simp only [mixture, LinearMap.add_apply, LinearMap.smul_apply, Matrix.trace_add,
    Matrix.trace_smul, ha.tp X, hb.tp X, smul_eq_mul]
  push_cast
  ring

theorem mixture_triple (ha : A * A = 1) (hb : B * B = 1) (hc : A * B = B * A)
    (r s t : ℝ) :
    mixture A B r * mixture A B s * mixture A B t = mixture A B (r * s * t) := by
  have hm : B * A * B = A := by rw [← hc, mul_assoc, hb, mul_one]
  have hn : B * A * A = B := by rw [mul_assoc, ha, mul_one]
  simp only [mixture, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ha,
    hb, hc, hm, hn, one_mul]
  push_cast
  module

/-- Odd powers act by ordinary odd powers of the probability difference. -/
theorem mixture_pow_odd (ha : A * A = 1) (hb : B * B = 1) (hc : A * B = B * A)
    (t : ℝ) {p : ℕ} (hp : Odd p) : mixture A B t ^ p = mixture A B (t ^ p) := by
  obtain ⟨n, rfl⟩ := hp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega, pow_succ, pow_succ, ih,
      mixture_triple ha hb hc, pow_succ t (2 * n + 1 + 1), pow_succ t (2 * n + 1)]

/-- Each odd order can be realized with the same two involutions. -/
theorem IsInvolutionMixture.odd_root {E : End} (h : IsInvolutionMixture E)
    {p : ℕ} (hp : Odd p) : IsPDivisibleChannel E p := by
  obtain ⟨A, B, t, ha, hb, ha₂, hb₂, hc, ht, rfl⟩ := h
  have hm : t ∈ Set.Icc ((-1 : ℝ) ^ p) ((1 : ℝ) ^ p) := by rwa [hp.neg_one_pow, one_pow]
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (f := fun x : ℝ ↦ x ^ p)
    (by norm_num : (-1 : ℝ) ≤ 1) (by fun_prop) hm
  change s ^ p = t at he
  exact ⟨_, isChannel_mixture ha hb hs, by rw [mixture_pow_odd ha₂ hb₂ hc s hp, he]⟩

end MPSTensor.LayerCut
