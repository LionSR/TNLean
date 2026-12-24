/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Compression.UniquenessBlocks
public import TNLean.MPS.FundamentalTheorem.Periodic.RepeatedBlocks

/-!
# From gauge relations to the library's gauge equivalences

The fundamental theorem for arbitrary tensors concludes `IsGaugeRelated` (an invertible
rectangular matrix intertwining the letters). The library's fundamental theorems use
`GaugeEquiv`, `GaugePhaseEquiv`, `ScalarGaugeEquiv` and `HetRepeatedBlocks`. This file states the
conversions.

## Main results

* `MPSTensor.isGaugeRelated_iff_gaugeEquiv`: equal bond dimension, no scalar.
* `MPSTensor.gaugePhaseEquiv_iff_exists_ne_zero_and_isGaugeRelated_smul`: a nonzero scalar.
* `MPSTensor.scalarGaugeEquiv_iff_isGaugeRelated_smul`: a named scalar.
* `MPSTensor.hetRepeatedBlocks_iff_exists_isGaugeRelated_smul`: a scalar of modulus one.
-/

@[expose] public section

open MPTensor

namespace MPSTensor

variable {α : Type*} {d : ℕ}

/-- **No scalar.** At equal bond dimension, a gauge relation is a gauge equivalence with a
`GL` witness. -/
theorem isGaugeRelated_iff_gaugeEquiv {D : ℕ} {A B : MPTensor α (Fin D)} :
    IsGaugeRelated A B ↔ GaugeEquiv A B := by
  constructor
  · rintro ⟨X, Y, hXY, hYX, hint⟩
    refine ⟨⟨Y, X, hYX, hXY⟩, fun i => ?_⟩
    change B i = Y * A i * X
    rw [Matrix.mul_assoc, hint, ← Matrix.mul_assoc, hYX, Matrix.one_mul]
  · rintro ⟨G, hG⟩
    refine ⟨((G⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ), (G : Matrix (Fin D) (Fin D) ℂ),
      Units.inv_mul G, Units.mul_inv G, fun i => ?_⟩
    rw [hG i, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- **Nonzero scalar.** Gauge-phase equivalence of `A` and `B` is a gauge relation between a
nonzero multiple of `A` and `B`. -/
theorem gaugePhaseEquiv_iff_exists_ne_zero_and_isGaugeRelated_smul {D : ℕ}
    {A B : MPSTensor d D} :
    GaugePhaseEquiv A B ↔ ∃ c : ℂ, c ≠ 0 ∧ IsGaugeRelated (c • A) B := by
  constructor
  · rintro ⟨X, ζ, hζ, h⟩
    refine ⟨ζ, hζ, isGaugeRelated_iff_gaugeEquiv.2 ⟨X, fun i => ?_⟩⟩
    rw [h i, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]
  · rintro ⟨c, hc, h⟩
    obtain ⟨X, hX⟩ := isGaugeRelated_iff_gaugeEquiv.1 h
    refine ⟨X, c, hc, fun i => ?_⟩
    rw [hX i, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]

/-- **Named scalar.** `ScalarGaugeEquiv ζ A B`, that is `A = ζ • X B X⁻¹`, is the gauge relation
between `A` and `ζ • B`. -/
theorem scalarGaugeEquiv_iff_isGaugeRelated_smul {D₁ D₂ : ℕ} {A : MPSTensor d D₁}
    {B : MPSTensor d D₂} {ζ : ℂ} :
    ScalarGaugeEquiv ζ A B ↔ IsGaugeRelated A (ζ • B) := by
  refine exists₂_congr fun X Y => and_congr_right fun hXY => and_congr_right fun hYX =>
    forall_congr' fun i => ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, Matrix.smul_mul, Matrix.mul_assoc (X * B i), hYX, Matrix.mul_one, Pi.smul_apply,
      Matrix.mul_smul]
  · rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Pi.smul_apply, ← h, Matrix.mul_assoc, hXY,
      Matrix.mul_one]

/-- **Repeated blocks.** Two blocks are repeated exactly when they are gauge related up to a scalar
of modulus one. -/
theorem hetRepeatedBlocks_iff_exists_isGaugeRelated_smul {D₁ D₂ : ℕ} {A : MPSTensor d D₁}
    {B : MPSTensor d D₂} :
    HetRepeatedBlocks A B ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ IsGaugeRelated A (c • B) := by
  simp only [hetRepeatedBlocks_iff_exists_scalarGaugeEquiv,
    scalarGaugeEquiv_iff_isGaugeRelated_smul]

end MPSTensor
