/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.ChargeBalance
import Mathlib.Tactic.Linarith

/-!
# Detecting a different energy by a first-order deformation

Write the energy as the spin pairing with a sign change on the right-moving
space. For a second compatible energy with no higher costs on a list of
charges, the commutator of the sign changes gives an infinitesimal
isometry of the spin pairing. It decreases the cost strictly on every
tested charge it moves. Thus infinitesimal rigidity suffices to determine
the whole metric from one-sided measurements, even on a non-spanning list.

This is the real part of the finite probe criterion for TNLean #11725.
-/

@[expose] public section

namespace ChargeSpectrum

open LinearMap (BilinMap)

variable {ι U : Type*} [AddCommGroup U] [Module ℝ U]
  {Q R : QuadraticForm ℝ U} {B : BilinMap ℝ U ℝ}
  {S T : Module.End ℝ U} {x : ι → U}

/-- A compatible positive energy, with the involution that reverses the
right-moving space. Its positive and negative eigenspaces are the chiral spaces. -/
structure IsGeneralizedMetric (Q : QuadraticForm ℝ U) (B : BilinMap ℝ U ℝ)
    (S : Module.End ℝ U) : Prop where
  positive : Q.PosDef
  symmetric : ∀ u v, B u v = B v u
  involutive : Function.Involutive S
  polar : ∀ u v, Q.polarBilin u v = 2 * B (S u) v

/-- An infinitesimal isometry of the spin pairing changing the energy
to first order and strictly lowering it at every probe it moves. -/
def AdmitsDescent (Q : QuadraticForm ℝ U) (B : BilinMap ℝ U ℝ) (x : ι → U) : Prop :=
  ∃ K : Module.End ℝ U, (∀ u v, B (K u) v + B u (K v) = 0) ∧
    (∃ u, Q.polarBilin u (K u) ≠ 0) ∧
    ∀ i, K (x i) = 0 ∨ Q.polarBilin (x i) (K (x i)) < 0

namespace IsGeneralizedMetric

variable (h : IsGeneralizedMetric Q B S) (k : IsGeneralizedMetric R B T)

include h

/-- An energy is the pairing of a charge with its partner. -/
theorem energy (u : U) : Q u = B (S u) u := by
  have e := h.polar u u
  rw [QuadraticMap.polarBilin_apply_apply, Q.polar_self, two_nsmul] at e
  linarith

/-- The sign change preserves energy. -/
theorem invariant (u : U) : Q (S u) = Q u := by
  rw [h.energy, h.involutive, h.symmetric, ← h.energy]

/-- The sign change is self-adjoint for the spin pairing. -/
theorem adjoint (u v : U) : B (S u) v = B u (S v) := by
  have a := h.polar u v
  have b := h.polar v u
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm] at a
  rw [QuadraticMap.polarBilin_apply_apply, h.symmetric (S v)] at b
  linarith

/-- The bilinear estimate holds on the entire real space. -/
theorem bound (u v : U) : 2 * B u v ≤ Q u + Q v := by
  have p := h.positive.nonneg (S u + -v)
  rw [QuadraticMap.map_add Q, Q.map_neg, Q.polar_neg_right, h.invariant] at p
  have e := h.polar (S u) v
  rw [QuadraticMap.polarBilin_apply_apply, h.involutive] at e
  linarith

/-- The spin pairing separates charges. -/
theorem ext_of_pair {u v : U} (a : ∀ z, B u z = B v z) : u = v := by
  by_contra ne
  have pos := h.positive (u - v) (sub_ne_zero.mpr ne)
  rw [h.energy, h.symmetric, map_sub, LinearMap.sub_apply, a, sub_self] at pos
  exact lt_irrefl _ pos

/-- Pulling back the energy along a spin isometry conjugates the involution. -/
theorem pullback (e : U ≃ₗ[ℝ] U) (he : ∀ u v, B (e u) (e v) = B u v) :
    IsGeneralizedMetric (Q.comp e.toLinearMap) B
      (e.symm.toLinearMap.comp (S.comp e.toLinearMap)) where
  positive u hu := h.positive (e u) ((map_ne_zero_iff e e.injective).mpr hu)
  symmetric := h.symmetric
  involutive u := by
    change e.symm (S (e (e.symm (S (e u))))) = u
    rw [e.apply_symm_apply, h.involutive, e.symm_apply_apply]
  polar u v := by
    rw [Q.polarBilin_comp]
    change Q.polarBilin (e u) (e v) = 2 * B (e.symm (S (e u))) v
    rw [h.polar, ← he (e.symm (S (e u))) v, e.apply_symm_apply]

include k

/-- Compatible metrics cannot dominate each other strictly. -/
theorem eq_of_le (le : ∀ u, Q u ≤ R u) : R = Q := by
  ext u
  have a := h.bound (T u) u
  rw [← k.energy] at a
  have b := le (T u)
  rw [k.invariant] at b
  linarith [le u]

private theorem commutator (u : U) :
    Q.polarBilin u (S (T u) - T (S u)) = 2 * (R u - R (S u)) := by
  rw [h.polar, map_sub, h.adjoint u (S (T u)), h.involutive, h.symmetric u,
    h.symmetric (S u), ← k.energy, ← k.energy, mul_sub]

private theorem fixed_of_tight {u : U} (le : R u ≤ Q u) (tie : R (S u) ≤ R u) :
    S (T u) - T (S u) = 0 := by
  have lower := k.bound (S u) u
  rw [← h.energy] at lower
  have tight : R (S u) + R u = 2 * B (S u) u := by rw [← h.energy]; linarith
  have one : T u = S u := by
    apply h.ext_of_pair
    intro z
    linarith only [polar_of_tight k.bound tight z, k.polar u z]
  rw [one, h.involutive, ← one, k.involutive, sub_self]

/-- A different passing metric always gives a first-order descent.
No compactness, logarithm or nondegeneracy of the probe span is needed. -/
theorem admitsDescent (ne : R ≠ Q) (le : ∀ i, R (x i) ≤ Q (x i)) :
    AdmitsDescent Q B x := by
  refine ⟨S * T - T * S, ?_, ?_, ?_⟩
  · intro u v
    change B (S (T u) - T (S u)) v + B u (S (T v) - T (S v)) = 0
    rw [map_sub, LinearMap.sub_apply, map_sub, h.adjoint, k.adjoint, k.adjoint, h.adjoint]
    linarith
  · by_contra! hz
    apply ne
    apply h.eq_of_le k
    intro u
    have e := hz u
    change Q.polarBilin u (S (T u) - T (S u)) = 0 at e
    rw [h.commutator k] at e
    have l := k.bound (S u) u
    rw [← h.energy] at l
    linarith
  · intro i
    change S (T (x i)) - T (S (x i)) = 0 ∨
      Q.polarBilin (x i) (S (T (x i)) - T (S (x i))) < 0
    rw [h.commutator k]
    exact or_iff_not_imp_right.mpr fun hn ↦ h.fixed_of_tight k (le i) (by linarith)

end IsGeneralizedMetric

end ChargeSpectrum
