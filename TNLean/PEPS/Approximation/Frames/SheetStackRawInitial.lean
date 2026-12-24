/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Frames.SheetStack
import TNLean.PEPS.Approximation.Frames.SheetStackEndpoints

/-!
# The initial memory of raw copies of `Ω`

In the protocol of Proposition 7.1 of the polynomial-PEPS manuscript every copy of `Ω`, the main
copy at the root and each auxiliary copy at its future owner, is initialized privately. At the
beginning the main guide has only the root label and the exterior placeholder, so it has no
true vertex and no hole (`06-geometry.tex`, lines 658–667). Every initial sheet is therefore a
frame without holes, held entirely by one party.

A frame without holes has reference vector `Ω` on its raw registers, of norm `‖Ω‖`
(`EncodedFrame.Frame.norm_refVec_of_holes_eq_nil`).

## References

* Polynomial-PEPS manuscript (September 24, 2026), Proposition 7.1 `prop:protocol`, item 1,
  `06-geometry.tex`, lines 21–23, and its proof, lines 658–667; `eq:frame-norm`,
  `05-frames.tex`, lines 84–94.
-/

@[expose] public section

noncomputable section

namespace TNLean.PEPS.EncodedFrame

open ManyBody QuantumCircuit.Party Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q] {Party : Type}
  {pos : ι → ℝ × ℝ}

/-- A frame without holes has the reference vector of the norm of `Ω`. -/
theorem Frame.norm_refVec_of_holes_eq_nil (F : Frame pos q Party) (h : F.holes = [])
    (Ω : EuclideanSpace ℂ (ι → Fin q)) : ‖F.refVec Ω‖ = ‖Ω‖ := by
  rw [F.norm_refVec_eq, Frame.patches, h, List.map_nil]
  simp [projProd]

variable [Fintype Party] [DecidableEq Party]

end TNLean.PEPS.EncodedFrame
