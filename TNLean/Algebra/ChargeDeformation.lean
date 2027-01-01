/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.ChargeMetric
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Ring

/-!
# Realizing a descent of the probe energies

The Cayley transform of an infinitesimal isometry preserves the spin
pairing exactly. It fixes all charges in the kernel, and at sufficiently
small positive parameters it decreases all the other tested costs.
Combined with the commutator construction, this gives a finite system
of linear conditions for determining the metric on a fixed real charge
space. The integral gluing problem is separate.

See the finite probe criterion for TNLean #11725.
-/

@[expose] public section

namespace ChargeSpectrum

open Filter Topology
open LinearMap (BilinMap)

variable {ι U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  {Q : QuadraticForm ℝ U} {B : BilinMap ℝ U ℝ}
  {S K : Module.End ℝ U} {x : ι → U}

private theorem polar_continuous (Q : QuadraticForm ℝ U) (K : Module.End ℝ U) :
    Continuous fun u ↦ Q.polarBilin u (K u) := by
  let F : U →ₗ[ℝ] U →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Q.polarBilin
  exact F.continuous_of_finiteDimensional.clm_apply K.continuous_of_finiteDimensional

private theorem small_parameter [Finite ι]
    (test : ∀ i, K (x i) = 0 ∨ Q.polarBilin (x i) (K (x i)) < 0) :
    ∃ (t : ℝ) (Z : U →ₗ[ℝ] U), 0 < t ∧
      (∀ u, Z u - t • K (Z u) = u) ∧
      (∀ u, Z (u - t • K u) = u) ∧
      ∀ i, Q.polarBilin (Z (x i)) (K (Z (x i))) ≤ 0 := by
  let m (t : ℝ) : U →L[ℝ] U := 1 - t • LinearMap.toContinuousLinearMap K
  let Z (t : ℝ) := Ring.inverse (m t)
  have hm : ContinuousAt m 0 := continuousAt_const.sub (continuousAt_id.smul continuousAt_const)
  have mz : m 0 = 1 := by simp [m]
  have hz : Z 0 = 1 := by simp [Z, mz]
  have cont : ContinuousAt Z 0 := by
    have hi : ContinuousAt Ring.inverse (m 0) := by
      rw [mz]
      exact NormedRing.inverse_continuousAt 1
    exact hi.comp hm
  have good : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (m t) :=
    hm (Units.isOpen.mem_nhds (show IsUnit (m 0) from mz.symm ▸ isUnit_one))
  have neg : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, K (x i) = 0 ∨
      Q.polarBilin (Z t (x i)) (K (Z t (x i))) < 0 := by
    apply eventually_all.mpr
    intro i
    rcases test i with h | h
    · exact Eventually.of_forall fun _ ↦ Or.inl h
    have hc := (polar_continuous Q K).continuousAt.comp
      (cont.clm_apply (continuousAt_const (y := x i)))
    have val : Q.polarBilin (Z 0 (x i)) (K (Z 0 (x i))) < 0 := by rw [hz]; exact h
    exact (hc.eventually (gt_mem_nhds val)).mono fun _ hn ↦ Or.inr hn
  obtain ⟨t, ht, unit, ht'⟩ :=
    ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
      ((good.and neg).filter_mono nhdsWithin_le_nhds)).exists
  have cancel (u : U) : Z t (u - t • K u) = u :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ unit) u
  refine ⟨t, (Z t).toLinearMap, ht,
    fun u ↦ DFunLike.congr_fun (Ring.mul_inverse_cancel _ unit) u, cancel, ?_⟩
  intro i
  change Q.polarBilin (Z t (x i)) (K (Z t (x i))) ≤ 0
  rcases ht' i with h | h
  · have e := cancel (x i)
    rw [h, smul_zero, sub_zero] at e
    rw [e, h, map_zero]
  · exact h.le

omit [FiniteDimensional ℝ U] in
private theorem cayley_pair (skew : ∀ u v, B (K u) v + B u (K v) = 0) (t : ℝ) (u v : U) :
    B (u + t • K u) (v + t • K v) = B (u - t • K u) (v - t • K v) := by
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  linarith only [congrArg (fun a ↦ t * a) (skew u v)]

omit [FiniteDimensional ℝ U] in
private theorem cayley_energy (Q : QuadraticForm ℝ U) (K : Module.End ℝ U) (t : ℝ) (u : U) :
    Q (u + t • K u) - Q (u - t • K u) = 2 * t * Q.polarBilin u (K u) := by
  rw [sub_eq_add_neg u, QuadraticMap.map_add Q, QuadraticMap.map_add Q, Q.map_neg,
    Q.polar_neg_right, Q.polar_smul_right, QuadraticMap.polarBilin_apply_apply, smul_eq_mul]
  ring

namespace IsGeneralizedMetric

variable [Finite ι] (h : IsGeneralizedMetric Q B S)

include h

/-- A linear descent integrates to an actual spin isometry changing the
energy while meeting all the upper bounds. -/
theorem exists_isometry_of_descent (a : AdmitsDescent Q B x) :
    ∃ e : U ≃ₗ[ℝ] U, (∀ u v, B (e u) (e v) = B u v) ∧
      Q.comp e.toLinearMap ≠ Q ∧ ∀ i, Q (e (x i)) ≤ Q (x i) := by
  obtain ⟨K, skew, ⟨v, hv⟩, test⟩ := a
  obtain ⟨t, Z, ht, left, right, tested⟩ := small_parameter test
  let F := Z + t • K.comp Z
  have pair (u v : U) : B (F u) (F v) = B u v := by
    change B (Z u + t • K (Z u)) (Z v + t • K (Z v)) = B u v
    rw [cayley_pair skew, left, left]
  have injective : Function.Injective F := by
    intro u v e
    apply h.ext_of_pair
    intro z
    rw [← pair u, ← pair v, e]
  let e := LinearEquiv.ofBijective F ⟨injective, LinearMap.surjective_of_injective injective⟩
  have delta (u : U) : Q (F u) - Q u = 2 * t * Q.polarBilin (Z u) (K (Z u)) := by
    have d := cayley_energy Q K t (Z u)
    rw [left] at d
    exact d
  refine ⟨e, pair, ?_, fun i ↦ sub_nonpos.mp ?_⟩
  · intro eq
    have p : Q (F (v - t • K v)) = Q (v - t • K v) :=
      DFunLike.congr_fun eq (v - t • K v)
    have d := delta (v - t • K v)
    rw [p, sub_self, right] at d
    exact (mul_ne_zero (mul_ne_zero two_ne_zero ht.ne') hv) d.symm
  · change Q (F (x i)) - Q (x i) ≤ 0
    rw [delta]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two ht.le) (tested i)

/-- Exact criterion on a fixed real space. A finite list of probe costs admits
a different compatible metric below the thresholds precisely when there is a
first-order descent. -/
theorem admitsDescent_iff :
    AdmitsDescent Q B x ↔ ∃ (R : QuadraticForm ℝ U) (T : Module.End ℝ U),
      IsGeneralizedMetric R B T ∧ R ≠ Q ∧ ∀ i, R (x i) ≤ Q (x i) := by
  constructor
  · intro a
    obtain ⟨e, he, ne, le⟩ := h.exists_isometry_of_descent a
    exact ⟨_, _, h.pullback e he, ne, le⟩
  · rintro ⟨_, _, k, ne, le⟩
    exact h.admitsDescent k ne le

end IsGeneralizedMetric

end ChargeSpectrum
