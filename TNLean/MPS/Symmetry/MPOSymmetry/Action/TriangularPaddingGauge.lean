/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Action.TriangularPhysicalPadding
import TNLean.MPS.Tensor.Gauge.GaugeUniqueness

/-!
# Scalar-gauge separation under triangular physical padding

A scalar-gauge relation between two padded operators or two padded states
restricts to the original tensors. The two kinds of padded tensors have
disjoint physical supports and cannot be scalar-gauge equivalent when the
target tensor is normal with positive virtual dimension.

These elementary restrictions supply the separation condition for the
auxiliary operator family used with the fusion and action tensors of
Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, `rawrels` and `coupledpent`.
-/

@[expose] public section

namespace MPOTensor

variable {d D : ℕ}

/-- Restriction to the retained physical corner recovers a scalar-gauge
relation between the original operator tensors. -/
theorem gaugePhaseEquiv_of_operatorPhysicalPadding {O P : MPOTensor d D}
    (h : MPTensor.GaugePhaseEquiv (operatorPhysicalPadding O)
      (operatorPhysicalPadding P)) :
    MPTensor.GaugePhaseEquiv O P := by
  obtain ⟨X, ζ, hζ, hrel⟩ := h
  exact ⟨X, ζ, hζ, fun q ↦ by simpa using hrel (q.1.castSucc, q.2.castSucc)⟩

/-- Restriction to the retained physical column recovers a scalar-gauge
relation between the original state tensors. -/
theorem gaugePhaseEquiv_of_statePhysicalPadding {A B : MPSTensor d D}
    (h : MPTensor.GaugePhaseEquiv (statePhysicalPadding A)
      (statePhysicalPadding B)) : MPTensor.GaugePhaseEquiv A B := by
  obtain ⟨X, ζ, hζ, hrel⟩ := h
  exact ⟨X, ζ, hζ, fun i ↦ by simpa using hrel (i.castSucc, Fin.last d)⟩

/-- A padded operator cannot be scalar-gauge equivalent to a padded
normal state of positive virtual dimension: its last column is zero. -/
theorem not_gaugePhaseEquiv_operatorPhysicalPadding_statePhysicalPadding
    (O : MPOTensor d D) {A : MPSTensor d D} (hD : 0 < D)
    (hA : Kraus.IsNormal A) :
    ¬ MPTensor.GaugePhaseEquiv (operatorPhysicalPadding O) (statePhysicalPadding A) := by
  rintro ⟨X, ζ, _, hrel⟩
  have : NeZero D := ⟨hD.ne'⟩
  obtain ⟨i, hi⟩ := MPSTensor.exists_apply_ne_zero_of_isNormal hA
  exact hi (by simpa using hrel (i.castSucc, Fin.last d))

/-- A padded state cannot be scalar-gauge equivalent to a padded
normal operator of positive virtual dimension: its retained corner is zero. -/
theorem not_gaugePhaseEquiv_statePhysicalPadding_operatorPhysicalPadding
    (A : MPSTensor d D) {O : MPOTensor d D} (hD : 0 < D)
    (hO : Kraus.IsNormal O) :
    ¬ MPTensor.GaugePhaseEquiv (statePhysicalPadding A) (operatorPhysicalPadding O) := by
  rintro ⟨X, ζ, _, hrel⟩
  have : NeZero D := ⟨hD.ne'⟩
  obtain ⟨q, hq⟩ := MPSTensor.exists_apply_ne_zero_of_isNormal hO
  exact hq (by simpa using hrel (q.1.castSucc, q.2.castSucc))

end MPOTensor
