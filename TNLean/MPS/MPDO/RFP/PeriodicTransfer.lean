/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.DensityOperator.RFPViaTS
public import TNLean.MPS.CanonicalForm.Definitions
import TNLean.MPS.CanonicalForm.BlockSeparation.WordTracePairing
import TNLean.MPS.Operator.PairAlphabet

/-!
# Exact operator families transfer the all-insertion equations

If one tensor satisfies the two channel equations of arXiv:1606.00608,
Definition 4.1, then the very same channels work for every canonical
tensor generating proportional periodic operators, with a common
proportionality factor across lengths. No channel assumption on the
second presentation is necessary. The proof tests local identities
against all tails and uses nondegeneracy on the full positive word span.
-/

@[expose] public section

open scoped Matrix
open MPTensor Matrix

namespace MPOTensor

variable {α : Type*} [Fintype α] {D E : ℕ}
  {M : MPTensor (α × α) (Fin D)} {N : MPTensor (α × α) (Fin E)} {z : ℂ}

local notation "Mat " ι:arg => Matrix ι ι ℂ

omit [Fintype α] in
private theorem exists_trace_test {β : Type*} [Finite β]
    (P : Mat (Fin E) →ₗ[ℂ] Mat β) (f : Mat β →ₗ[ℂ] ℂ)
    (A : β → β → Mat (Fin E)) (ha : ∀ i j, A i j ∈ positiveWordSpan N)
    (hp : ∀ X i j, P X i j = (A i j * X).trace) :
    ∃ Y ∈ positiveWordSpan N, ∀ X, f (P X) = (Y * X).trace := by
  classical
  let := Fintype.ofFinite β
  refine ⟨∑ i, ∑ j, f (Matrix.single i j 1) • A i j, ?_, fun X ↦ ?_⟩
  · exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (ha i j)
  conv_lhs => rw [Matrix.matrix_eq_sum_single (P X)]
  simp only [map_sum, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_one (P X i j), ← smul_eq_mul (P X i j) 1, ← Matrix.smul_single,
    map_smul, hp, smul_eq_mul, smul_eq_mul, mul_comm]

/-- Any linear identity between one- and two-site closures transfers from
one tensor to another canonical tensor with proportional periodic operators. -/
theorem physClose_congr_of_proportional {W : Type*} [AddCommGroup W] [Module ℂ W]
    (hN : N.IsCanonicalForm) (h : ∀ n, 0 < n → mpo N n = z • mpo M n)
    {F : Mat α →ₗ[ℂ] W} {G : Mat (α × α) →ₗ[ℂ] W}
    (hfg : ∀ X, F (physClose1 M X) = G (physClose2 M X)) :
    ∀ X, F (physClose1 N X) = G (physClose2 N X) := by
  intro X
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  obtain ⟨Y, hy, ey⟩ := exists_trace_test (N := N) (physClose1 N) (f ∘ₗ F)
    (fun i j ↦ N (i, j)) (fun i j ↦ by
      simpa using evalWord_mem_positiveWordSpan N [(i, j)] (by simp)) (fun _ _ _ ↦ rfl)
  obtain ⟨Z, hz, ez⟩ := exists_trace_test (N := N) (physClose2 N) (f ∘ₗ G)
    (fun i j ↦ N (i.1, j.1) * N (i.2, j.2)) (fun i j ↦ by
      simpa using evalWord_mem_positiveWordSpan N [(i.1, j.1), (i.2, j.2)] (by simp))
    (fun _ _ _ ↦ rfl)
  have he : Y - Z = 0 := by
    apply hN.eq_zero_of_trace_mul_evalWord (Submodule.sub_mem _ hy hz)
    intro w _
    have h₁ : physClose1 N (Kraus.evalWord N w) = z • physClose1 M (Kraus.evalWord M w) := by
      ext i j
      simp only [physClose1_apply, Matrix.smul_apply, ← Kraus.evalWord_cons,
        trace_kraus_evalWord, h _ (List.length_pos_of_ne_nil (List.cons_ne_nil _ _))]
    have h₂ : physClose2 N (Kraus.evalWord N w) = z • physClose2 M (Kraus.evalWord M w) := by
      ext i j
      simp only [physClose2_apply, Matrix.smul_apply, Matrix.mul_assoc,
        ← Kraus.evalWord_cons, trace_kraus_evalWord, h _ (List.length_pos_of_ne_nil
          (List.cons_ne_nil _ _))]
    rw [Matrix.sub_mul, Matrix.trace_sub, ← ey, ← ez, h₁, h₂]
    simp only [LinearMap.comp_apply, map_smul, hfg, sub_self]
  rw [map_sub, ← LinearMap.comp_apply, ← LinearMap.comp_apply f G,
    ey, ez, sub_eq_zero.mp he, sub_self]

/-- Exact equality of the periodic operators suffices. A common scalar
factor across all lengths is harmless. -/
theorem IsRFPViaTS.of_proportional (hr : IsRFPViaTS M) (hN : N.IsCanonicalForm)
    (h : ∀ n, 0 < n → mpo N n = z • mpo M n) : IsRFPViaTS N := by
  obtain ⟨S, T, hS, hT, hs, ht⟩ := hr
  exact ⟨S, T, hS, hT,
    fun X ↦ (physClose_congr_of_proportional hN h (F := LinearMap.id) (G := S)
      (fun Y ↦ (hs Y).symm) X).symm,
    physClose_congr_of_proportional hN h (F := T) (G := LinearMap.id) ht⟩

end MPOTensor
