/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Defs
public import TNLean.MPS.Transfer.Primitivity.Definitions
import TNLean.MPS.Tensor.Words.ScaledNormality
import QICLean.Kraus.Wielandt.SpanGrowth.VectorToMatrixSpan

/-!
# Both quantum Wielandt indices are invariant under gauge and rescaling

This transfers the exact thresholds of arXiv:0909.5347, Section II, from
algebraic examples to trace-preserving normalizations. Neither normality
nor a finite alphabet is needed for invariance.
-/

@[expose] public section

open Matrix MPTensor MPSTensor

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- Rescaling every letter by the same nonzero scalar preserves the
vector spread from each individual input at every length. -/
theorem vectorSpreadSpan_smul_eq {ζ : ℂ} (hζ : ζ ≠ 0) (A : MPTensor α (Fin D))
    (φ : Fin D → ℂ) (n : ℕ) :
    Kraus.vectorSpreadSpan (ζ • A) φ n = Kraus.vectorSpreadSpan A φ n := by
  rw [← Kraus.map_wordSpan_eq_vectorSpreadSpan, wordSpan_smul_eq hζ,
    Kraus.map_wordSpan_eq_vectorSpreadSpan]

/-- A virtual change of basis acts covariantly on all the spread spaces. -/
theorem vectorSpreadSpan_gauge {A B : MPTensor α (Fin D)} (X : GL (Fin D) ℂ)
    (hX : ∀ i, B i = X * A i * X⁻¹) (φ : Fin D → ℂ) (n : ℕ) :
    Kraus.vectorSpreadSpan B φ n =
      (Kraus.vectorSpreadSpan A (↑X⁻¹ *ᵥ φ) n).map (Matrix.mulVecLin X) := by
  rw [Kraus.vectorSpreadSpan, Kraus.vectorSpreadSpan, Submodule.map_span, ← Set.range_comp]
  refine congrArg (Submodule.span ℂ) (congrArg Set.range (funext fun σ ↦ ?_))
  simp only [Function.comp_apply, evalWord_gauge X hX, mulVecLin_apply, mulVec_mulVec,
    Matrix.mul_assoc]

end MPSTensor

namespace MPTensor.GaugePhaseEquiv

variable {α : Type*} {D : ℕ} {A B : MPTensor α (Fin D)}

private theorem exists_scaled_gauge (h : GaugePhaseEquiv A B) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ GaugeEquiv (ζ • A) B := by
  obtain ⟨X, ζ, hz, hX⟩ := h
  exact ⟨ζ, hz, X, fun i ↦ by simp [hX i]⟩

private theorem preserves_full (h : GaugePhaseEquiv A B) {n : ℕ}
    (ha : Kraus.wordSpan A n = ⊤) : Kraus.wordSpan B n = ⊤ := by
  obtain ⟨ζ, hz, hX⟩ := h.exists_scaled_gauge
  exact isNBlkInjective_of_gaugeEquiv ((isNBlkInjective_smul_iff hz A n).mpr ha) hX

private theorem preserves_spreading (h : GaugePhaseEquiv A B) {n : ℕ}
    (ha : ∀ φ, φ ≠ 0 → Kraus.vectorSpreadSpan A φ n = ⊤) :
    ∀ φ, φ ≠ 0 → Kraus.vectorSpreadSpan B φ n = ⊤ := by
  obtain ⟨ζ, hz, X, hX⟩ := h.exists_scaled_gauge
  intro φ hφ
  have hne : ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) *ᵥ φ ≠ 0 := by
    intro he
    apply hφ
    simpa [mulVec_mulVec] using congrArg (fun v ↦ (X : Matrix (Fin D) (Fin D) ℂ) *ᵥ v) he
  rw [vectorSpreadSpan_gauge X hX, vectorSpreadSpan_smul_eq hz, ha _ hne, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr fun v ↦ ⟨↑X⁻¹ *ᵥ v, by simp [mulVec_mulVec]⟩

/-- Invariance of the least positive spanning length under similarity and
nonzero scaling, including the empty-set convention. -/
theorem iIndex_eq (h : GaugePhaseEquiv A B) : iIndex A = iIndex B := by
  unfold iIndex
  refine congrArg sInf (Set.ext fun n ↦ ?_)
  exact and_congr Iff.rfl ⟨h.preserves_full, h.symm.preserves_full⟩

/-- Invariance of the least positive primitivity length under similarity
and nonzero scaling, including the empty-set convention. -/
theorem qIndex_eq (h : GaugePhaseEquiv A B) : qIndex A = qIndex B := by
  unfold qIndex
  refine congrArg sInf (Set.ext fun n ↦ ?_)
  exact and_congr Iff.rfl ⟨h.preserves_spreading, h.symm.preserves_spreading⟩

end MPTensor.GaugePhaseEquiv
