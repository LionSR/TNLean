/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.ImpliesStronglyIrreducible
public import QICLean.Kraus.Wielandt.ZeroErrorCapacity
import QICLean.Kraus.Wielandt.SpanGrowth.VectorToMatrixSpan

/-!
# Exact thresholds for vector spreading

Spreading from every nonzero input persists at every later length. The
positive-index convention of arXiv:0909.5347, Section II, then gives a
matching test for both indices of a normal family. No trace preservation,
finite alphabet or invertible letter is needed.
-/

@[expose] public section

open Matrix

namespace Kraus

variable {ι : Type*} {D n m : ℕ} {K : ι → Matrix (Fin D) (Fin D) ℂ}

/-- Spreading from one input is the interpolation property of its word span. -/
theorem vectorSpreadSpan_eq_top_iff {φ : Fin D → ℂ} :
    vectorSpreadSpan K φ n = ⊤ ↔
      ∀ ψ : Fin D → ℂ, ∃ X ∈ wordSpan K n, X *ᵥ φ = ψ := by
  rw [← map_wordSpan_eq_vectorSpreadSpan, Submodule.eq_top_iff']
  rfl

/-- If every nonzero input spreads at a positive length, the same holds
at all larger lengths. -/
theorem vectorSpreadSpan_eq_top_of_le (hn : 0 < n)
    (h : ∀ φ : Fin D → ℂ, φ ≠ 0 → vectorSpreadSpan K φ n = ⊤) (hnm : n ≤ m) :
    ∀ φ : Fin D → ℂ, φ ≠ 0 → vectorSpreadSpan K φ m = ⊤ := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    intro φ hφ
    obtain ⟨X, hX, hx⟩ : ∃ X ∈ wordSpan K 1, X *ᵥ φ ≠ 0 := by
      by_contra! hz
      obtain ⟨Y, hY, hy⟩ := vectorSpreadSpan_eq_top_iff.mp (h φ hφ) φ
      rw [show n = n - 1 + 1 by omega, wordSpan_succ] at hY
      apply hφ
      conv_lhs => rw [← hy]
      refine Submodule.mul_induction_on hY (C := fun M ↦ M *ᵥ φ = 0) ?_ ?_
      · intro U _ V hV
        rw [← mulVec_mulVec, hz V hV, mulVec_zero]
      · intro U V hu hv
        rw [add_mulVec, hu, hv, add_zero]
    apply vectorSpreadSpan_eq_top_iff.mpr
    intro ψ
    obtain ⟨Y, hY, hy⟩ := vectorSpreadSpan_eq_top_iff.mp (ih _ hx) ψ
    exact ⟨Y * X, by rw [wordSpan_succ]; exact Submodule.mul_mem_mul hY hX,
      by rwa [← mulVec_mulVec]⟩

end Kraus

namespace MPSTensor

variable {α : Type*} {D n : ℕ} {A : MPTensor α (Fin D)}

/-- Full word span at positive length is equivalent to crossing the injectivity
index of a normal family. -/
theorem iIndex_le_iff_of_isNormal (hA : Kraus.IsNormal A) (hn : 0 < n) :
    iIndex A ≤ n ↔ Kraus.IsNBlkInjective A n := by
  have h : 0 < iIndex A ∧ Kraus.IsNBlkInjective A (iIndex A) :=
    Nat.sInf_mem (s := {k | 0 < k ∧ Kraus.wordSpan A k = ⊤}) hA
  exact ⟨Kraus.isNBlkInjective_of_le h.1 h.2, fun he ↦ Nat.sInf_le ⟨hn, he⟩⟩

/-- All nonzero inputs spread at precisely the positive lengths at or above
the primitivity index of a normal family. -/
theorem qIndex_le_iff_of_isNormal (hA : Kraus.IsNormal A) (hn : 0 < n) :
    qIndex A ≤ n ↔ ∀ φ : Fin D → ℂ, φ ≠ 0 → Kraus.vectorSpreadSpan A φ n = ⊤ := by
  have h : 0 < qIndex A ∧
      ∀ φ : Fin D → ℂ, φ ≠ 0 → Kraus.vectorSpreadSpan A φ (qIndex A) = ⊤ :=
    Nat.sInf_mem (s := {k | 0 < k ∧ ∀ φ, φ ≠ 0 → Kraus.vectorSpreadSpan A φ k = ⊤})
      (exists_vectorSpreadSpan_eq_top_of_isNormal A hA)
  exact ⟨Kraus.vectorSpreadSpan_eq_top_of_le h.1 h.2, fun he ↦ Nat.sInf_le ⟨hn, he⟩⟩

/-- A single input that does not spread one step before full matrix span
certifies two exact indices at once. -/
theorem indices_eq_succ_of_not_spreading (hn : 0 < n) (h : Kraus.IsNBlkInjective A (n + 1))
    (hp : ∃ φ, φ ≠ 0 ∧ Kraus.vectorSpreadSpan A φ n ≠ ⊤) :
    qIndex A = n + 1 ∧ iIndex A = n + 1 := by
  have hA : Kraus.IsNormal A := ⟨n + 1, Nat.succ_pos _, h⟩
  have hi := (iIndex_le_iff_of_isNormal hA (Nat.succ_pos n)).mpr h
  have hq := qIndex_le_iIndex A hA
  obtain ⟨φ, hφ, he⟩ := hp
  have : ¬ qIndex A ≤ n := fun hl ↦ he ((qIndex_le_iff_of_isNormal hA hn).mp hl φ hφ)
  omega

/-- In dimension at least two, power zero cannot improve positivity.
The index of the map and the positive vector-spreading index then agree. -/
theorem positivityImprovingIndex_eq_qIndex {α : Type*} [Fintype α] {D : ℕ}
    [Nontrivial (Fin D)] (A : MPTensor α (Fin D)) :
    positivityImprovingIndex (Kraus.mapLM A) = qIndex A := by
  unfold positivityImprovingIndex qIndex
  refine congrArg sInf (Set.ext fun n ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  rw [← Kraus.isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan]
  exact ⟨fun h ↦ ⟨Nat.pos_of_ne_zero (fun he ↦ not_isPositivityImproving_one
    (by rwa [he, pow_zero] at h)), h⟩, And.right⟩

end MPSTensor
