/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.PairAlphabet
public import TNLean.MPS.CanonicalForm.Definitions
public import QICLean.Algebra.Unitary.MatrixCoordinateInclusion
import TNLean.MPS.Tensor.Words.CyclicTrace

/-!
# Extending an MPO by zero on new physical letters

A coordinate inclusion on one site acts on a ring by the coordinate inclusion on
configurations. The extension leaves the transfer map unchanged, so it preserves
normality in the sense of arXiv:1606.00608, Section 2.3.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder

namespace MPOTensor

variable {d f D : ℕ}

/-- Extend the physical alphabet by zero outside the selected coordinates. -/
def extendPhysical (e : Fin d ↪ Fin f) (A : MPOTensor d D) : MPOTensor f D :=
  Function.extend (e.prodMap e) A 0

@[simp]
theorem extendPhysical_apply (e : Fin d ↪ Fin f) (A : MPOTensor d D) (i j : Fin d) :
    extendPhysical e A (e i, e j) = A (i, j) :=
  (e.prodMap e).injective.extend_apply A 0 (i, j)

theorem extendPhysical_zero (e : Fin d ↪ Fin f) (A : MPOTensor d D) {p : Fin f × Fin f}
    (h : p ∉ Set.range (e.prodMap e)) : extendPhysical e A p = 0 :=
  Function.extend_apply' (f := e.prodMap e) A (0 : MPOTensor f D) p h

/-- Extending the physical alphabet preserves the transfer map. -/
theorem mapLM_extendPhysical (e : Fin d ↪ Fin f) (A : MPOTensor d D) :
    Kraus.mapLM (extendPhysical e A) = Kraus.mapLM A := by
  apply LinearMap.ext
  intro X
  simp only [Kraus.mapLM_apply, Kraus.map]
  refine (Fintype.sum_of_injective (e.prodMap e) (e.prodMap e).injective _ _
    (fun p hp ↦ ?_) (fun ⟨i, j⟩ ↦ ?_)).symm
  · simp [extendPhysical_zero e A hp]
  · simp [Function.Embedding.prodMap]

/-- Physical coordinate extension preserves normal tensors. -/
theorem isNormalTensor_extendPhysical (e : Fin d ↪ Fin f) {A : MPOTensor d D}
    (h : A.IsNormalTensor) : (extendPhysical e A).IsNormalTensor := by
  refine ⟨?_, by rw [mapLM_extendPhysical]; exact h.spectral_radius_one,
    by rw [mapLM_extendPhysical]; exact h.primitive_transfer⟩
  rintro ⟨P, hp, h0, h1, hP⟩
  refine h.no_invariant_proj ⟨P, hp, h0, h1, fun ⟨i, j⟩ ↦ ?_⟩
  simpa using hP (e i, e j)

/-- The sitewise inclusion of configurations. -/
def configurationEmbedding (e : Fin d ↪ Fin f) (L : ℕ) : (Fin L → Fin d) ↪ (Fin L → Fin f) :=
  ⟨fun σ ↦ e ∘ σ, fun _ _ h ↦ funext fun k ↦ e.injective (congrFun h k)⟩

private theorem extendPhysical_support (e : Fin d ↪ Fin f) (A : MPOTensor d D)
    {L : ℕ} {σ τ : Fin L → Fin f} (h : mpo (extendPhysical e A) L σ τ ≠ 0) :
    σ ∈ Set.range (configurationEmbedding e L) ∧ τ ∈ Set.range (configurationEmbedding e L) := by
  have hmem (k : Fin L) : (σ k, τ k) ∈ Set.range (e.prodMap e) := by
    by_contra hn
    apply h
    rw [mpo_apply_eq_trace_kraus_evalWord, MPSTensor.evalWord_ofFn_eq_prod,
      List.prod_eq_zero (List.mem_ofFn.mpr ⟨k, extendPhysical_zero e A hn⟩), Matrix.trace_zero]
  choose w hw using hmem
  exact ⟨⟨fun k ↦ (w k).1, funext fun k ↦ congrArg Prod.fst (hw k)⟩,
    ⟨fun k ↦ (w k).2, funext fun k ↦ congrArg Prod.snd (hw k)⟩⟩

/-- The periodic operator on the enlarged alphabet is a coordinate corner, at every length. -/
theorem mpo_extendPhysical (e : Fin d ↪ Fin f) (A : MPOTensor d D) (L : ℕ) :
    mpo (extendPhysical e A) L =
      Matrix.coordinateInclusion (configurationEmbedding e L) * mpo A L *
        (Matrix.coordinateInclusion (configurationEmbedding e L))ᴴ := by
  let E := configurationEmbedding e L
  let V := Matrix.coordinateInclusion E
  ext σ τ
  by_cases h : σ ∈ Set.range E ∧ τ ∈ Set.range E
  · obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := h
    have hc := Matrix.coordinateInclusion_compression E (V * mpo A L * Vᴴ)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.coordinateInclusion_isometry,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.coordinateInclusion_isometry, Matrix.mul_one] at hc
    change _ = (V * mpo A L * Vᴴ).submatrix E E x y
    rw [← hc, mpo_apply_eq_trace_kraus_evalWord, mpo_apply_eq_trace_kraus_evalWord,
      MPSTensor.evalWord_ofFn_eq_prod, MPSTensor.evalWord_ofFn_eq_prod]
    change (List.ofFn fun k ↦ extendPhysical e A (e (x k), e (y k))).prod.trace = _
    simp only [extendPhysical_apply]
  · rw [not_not.mp (mt (extendPhysical_support e A) h)]
    push Not at h
    symm
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy : τ = E y
    · have hn : ∀ x, σ ≠ E x := fun x hx ↦ h ⟨x, hx.symm⟩ ⟨y, hy.symm⟩
      simp [Matrix.mul_apply, Matrix.coordinateInclusion, show ∀ x, σ ≠
        configurationEmbedding e L x from hn]
    · simp [Matrix.coordinateInclusion, show τ ≠ configurationEmbedding e L y from hy]

end MPOTensor

end
