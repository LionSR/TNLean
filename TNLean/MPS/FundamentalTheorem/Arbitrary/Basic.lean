/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Fusion.ZipperUniqueness
import TNLean.MPS.Tensor.Words.TracePairing
import TNLean.MPS.Tensor.Words.ScaledNormality
import TNLean.MPS.FundamentalTheorem.WordModule.GaugeWordModule

/-!
# Word modules and word traces for the fundamental theorem for arbitrary tensors

Small facts about word-algebra modules and word traces used by several files of the
`Arbitrary` folder: promoting a letterwise compatible linear equivalence to a module equivalence,
the reformulation of equal states through word traces, and the consequences of gauge equivalence for
word traces.

## Main results

* `WordAlgebra.linearEquivOfLetter`: a complex-linear equivalence commuting with every letter is
  an equivalence of word-algebra modules (it extends `WordAlgebra.linearMapOfLetter`).
* `MPSTensor.sameMPV₂Pos_iff_forall_trace_evalWord_eq`: equal states at positive lengths are
  equal traces on nonempty words.
* `MPSTensor.IsGaugeRelated.trace_evalWord_eq`, `MPSTensor.IsGaugeRelated.sameMPV₂Pos`: gauge
  equivalent tensors have equal word traces and the same states.
-/

@[expose] public section

open MPTensor

section

namespace MPSTensor

open WordAlgebra

variable {α : Type*}

/-- Same states at every positive length means equal traces on every nonempty word. -/
theorem sameMPV₂Pos_iff_forall_trace_evalWord_eq {D₁ D₂ : ℕ} {A : MPTensor α (Fin D₁)}
    {A' : MPTensor α (Fin D₂)} :
    SameMPV₂Pos A A' ↔ ∀ w : List α, w ≠ [] →
      Matrix.trace (Kraus.evalWord A w) = Matrix.trace (Kraus.evalWord A' w) := by
  refine ⟨fun h w hw => h.trace_evalWord w hw, fun h N hN σ => ?_⟩
  simp only [mpv_eq, coeff_eq]
  refine h _ fun h0 => ?_
  have := congrArg List.length h0
  simp at this
  omega

/-- Gauge equivalent tensors have equal word traces. -/
theorem IsGaugeRelated.trace_evalWord_eq {D₁ D₂ : ℕ} {A : MPTensor α (Fin D₁)}
    {A' : MPTensor α (Fin D₂)} (h : IsGaugeRelated A A') (w : List α) :
    Matrix.trace (Kraus.evalWord A w) = Matrix.trace (Kraus.evalWord A' w) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_wordModule_of_isGaugeRelated h
  rw [← traceWord_wordModule, ← traceWord_wordModule, traceWord_congr e]

/-- Gauge equivalent tensors have the same states. -/
theorem IsGaugeRelated.sameMPV₂Pos {D₁ D₂ : ℕ} {A : MPTensor α (Fin D₁)} {A' : MPTensor α (Fin D₂)}
    (h : IsGaugeRelated A A') : SameMPV₂Pos A A' :=
  sameMPV₂Pos_iff_forall_trace_evalWord_eq.2 fun w _ => h.trace_evalWord_eq w

end MPSTensor

end
