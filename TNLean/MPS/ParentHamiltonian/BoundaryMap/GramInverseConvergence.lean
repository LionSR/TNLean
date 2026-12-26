/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.PrimitiveFixedPoint
public import TNLean.MPS.ParentHamiltonian.BoundaryMap.GroundSpaceGram
import TNLean.MPS.ParentHamiltonian.BoundaryMap.GramConvergence
import QICLean.Channel.FixedPoint.MeanErgodic.LimitingGramMetric
import TNLean.Algebra.InstanceShortcuts
import Mathlib.Topology.GDelta.MetrizableSpace
import QICLean.Analysis.Calculus.NeumannInverse

/-!
# Convergence of inverse MPS Gram operators

For a primitive MPS tensor with a positive-definite transfer fixed point, the
finite-volume ground-space Gram operators converge to the limiting Gram operator
`Matrix.gramReshuffle (fixedPointProj ρ _)`. For all sufficiently large volumes
they are therefore invertible, with uniformly bounded inverses that converge to
the inverse of the limit. The Hilbert-space boundary maps are then injective, and
their `ContinuousLinearMap.inverseGram` operators obey the same bounds.

## Main results

* `MPSTensor.groundSpaceMapES_injective_of_isUnit_groundSpaceGram`
* `Kraus.HasComplementaryFixedPointGap.eventually_groundSpaceGram_isUnit_and_inverse_bound`
* `Kraus.HasComplementaryFixedPointGap.groundSpaceGram_ringInverse_tendsto`
* `Kraus.HasComplementaryFixedPointGap.eventually_groundSpaceMapES_injective_and_inverseGram_bound`
-/

@[expose] public section

open scoped ComplexOrder Matrix

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- Operators on the finite-dimensional boundary space have summable geometric series, since
that operator space is complete. Stating the completeness directly keeps instance search
from timing out on the Neumann-series lemmas below. -/
private local instance : HasSummableGeomSeries
    (EuclideanSpace ℂ (Fin D × Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D × Fin D)) :=
  have : CompleteSpace
      (EuclideanSpace ℂ (Fin D × Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D × Fin D)) :=
    FiniteDimensional.completeSpace ℂ _
  inferInstance

omit [DecidableEq α] in
/-- A unit finite-volume Gram operator implies injectivity of the corresponding
Hilbert-space boundary map. -/
theorem groundSpaceMapES_injective_of_isUnit_groundSpaceGram {A : MPTensor α (Fin D)} {n : ℕ}
    (hGramUnit : IsUnit (groundSpaceGram A n)) :
    Function.Injective (groundSpaceMapES A n) := by
  have hGramInj : Function.Injective (groundSpaceGram A n) :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp hGramUnit).1
  apply (groundSpaceMapES A n).adjoint_comp_self_injective_iff.mp
  intro x y hxy
  apply hGramInj
  change (groundSpaceMapES A n).adjoint (groundSpaceMapES A n x) =
    (groundSpaceMapES A n).adjoint (groundSpaceMapES A n y)
  exact hxy

end MPSTensor

namespace Kraus.HasComplementaryFixedPointGap

open MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
private local instance : HasSummableGeomSeries
    (EuclideanSpace ℂ (Fin D × Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D × Fin D)) :=
  have : CompleteSpace
      (EuclideanSpace ℂ (Fin D × Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D × Fin D)) :=
    FiniteDimensional.completeSpace ℂ _
  inferInstance

omit [DecidableEq α] in
/-- For every relative tolerance \(a\) strictly between zero and one, the
finite-volume Gram operator of a primitive MPS tensor is eventually a unit.
Its ring inverse differs from the inverse of the reshuffled fixed-point
projection by at most
\((1-a)^{-1}a\lVert K_\infty^{-1}\rVert\), where
\(K_\infty\) is `Matrix.gramReshuffle (fixedPointProj ρ _)`.

Positive definiteness of \(\rho\) is explicit: primitivity alone only supplies a
positive-semidefinite fixed point and does not justify invertibility of the
limiting Gram operator. -/
theorem eventually_groundSpaceGram_isUnit_and_inverse_bound
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef) {a : ℝ} (ha_pos : 0 < a)
    (ha_lt_one : a < 1) :
    ∀ᶠ n in Filter.atTop,
      IsUnit (groundSpaceGram A n) ∧
        ‖Ring.inverse (groundSpaceGram A n) -
            Ring.inverse (Matrix.gramReshuffle
              (fixedPointProj ρ (ne_of_gt hρ.trace_pos)))‖ ≤
          (1 - a)⁻¹ * a *
            ‖Ring.inverse (Matrix.gramReshuffle
              (fixedPointProj ρ (ne_of_gt hρ.trace_pos)))‖ := by
  classical
  let Kinf := Matrix.gramReshuffle (fixedPointProj ρ (ne_of_gt hρ.trace_pos))
  have hKinf : IsUnit Kinf := Matrix.gramReshuffle_fixedPointProj_isUnit hρ
  have hconv : Filter.Tendsto (fun n => groundSpaceGram A n) Filter.atTop (nhds Kinf) := by
    simpa only [Kinf] using hP.groundSpaceGram_tendsto_gramReshuffle_fixedPointProj
  have hpert_tendsto : Filter.Tendsto
      (fun n => ‖Ring.inverse Kinf‖ * ‖groundSpaceGram A n - Kinf‖)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hconv))
  filter_upwards [(tendsto_order.1 hpert_tendsto).2 a ha_pos] with n hn
  have hunit := NormedRing.isUnit_and_norm_inverse_le_of_norm_mul_norm_sub_le
    Kinf (groundSpaceGram A n) hKinf hn.le ha_lt_one
  refine ⟨hunit.1, ?_⟩
  simpa only [Kinf] using
    NormedRing.norm_inverse_sub_inverse_le_of_norm_mul_norm_sub_le
      Kinf (groundSpaceGram A n) hKinf hn.le ha_lt_one

omit [DecidableEq α] in
/-- The ring inverses of the finite-volume Gram operators of a primitive MPS
tensor converge to the inverse of the nonidentity limiting Gram operator.
Positive definiteness of the fixed point is required to place the limit in the
open set of units. -/
theorem groundSpaceGram_ringInverse_tendsto
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef) :
    Filter.Tendsto (fun n => Ring.inverse (groundSpaceGram A n)) Filter.atTop
      (nhds (Ring.inverse (Matrix.gramReshuffle
        (fixedPointProj ρ (ne_of_gt hρ.trace_pos))))) := by
  classical
  let Kinf := Matrix.gramReshuffle (fixedPointProj ρ (ne_of_gt hρ.trace_pos))
  have hKinf : IsUnit Kinf := Matrix.gramReshuffle_fixedPointProj_isUnit hρ
  have hconv : Filter.Tendsto (fun n => groundSpaceGram A n) Filter.atTop (nhds Kinf) := by
    simpa only [Kinf] using hP.groundSpaceGram_tendsto_gramReshuffle_fixedPointProj
  exact NormedRing.inverse_tendsto_of_tendsto_of_isUnit hKinf hconv

omit [DecidableEq α] in
/-- Eventually the Hilbert-space boundary map is injective. For any relative
tolerance \(a\in(0,1)\), one may choose an injectivity proof so that its
inverse-Gram operator is exactly the ring inverse of the finite-volume Gram
operator and satisfies the same arbitrary-base Neumann estimate around the
reshuffled fixed-point projection.

The equality is independent of the chosen injectivity proof by proof
irrelevance. -/
theorem eventually_groundSpaceMapES_injective_and_inverseGram_bound
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef) {a : ℝ} (ha_pos : 0 < a)
    (ha_lt_one : a < 1) :
    ∀ᶠ n in Filter.atTop,
      ∃ hInj : Function.Injective (groundSpaceMapES A n),
        ContinuousLinearMap.inverseGram (groundSpaceMapES A n) hInj =
            Ring.inverse (groundSpaceGram A n) ∧
          ‖ContinuousLinearMap.inverseGram (groundSpaceMapES A n) hInj -
              Ring.inverse (Matrix.gramReshuffle
                (fixedPointProj ρ (ne_of_gt hρ.trace_pos)))‖ ≤
            (1 - a)⁻¹ * a *
              ‖Ring.inverse (Matrix.gramReshuffle
                (fixedPointProj ρ (ne_of_gt hρ.trace_pos)))‖ := by
  classical
  filter_upwards [hP.eventually_groundSpaceGram_isUnit_and_inverse_bound
    hρ ha_pos ha_lt_one] with n hn
  have hInj : Function.Injective (groundSpaceMapES A n) :=
    groundSpaceMapES_injective_of_isUnit_groundSpaceGram hn.1
  refine ⟨hInj, ?_, ?_⟩
  · simpa only [groundSpaceGram] using
      ContinuousLinearMap.inverseGram_eq_ringInverse (groundSpaceMapES A n) hInj
  · rw [ContinuousLinearMap.inverseGram_eq_ringInverse]
    simpa only [groundSpaceGram] using hn.2

end Kraus.HasComplementaryFixedPointGap
