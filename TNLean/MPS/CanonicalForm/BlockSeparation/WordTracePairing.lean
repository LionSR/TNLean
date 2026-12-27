/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.RetainedBlockReconstruction
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.Tensor.Words.ScaledNormality
import QICLean.Spectral.Eigenvalue.ShiftedZeroTraceNilpotent

/-!
# Nondegeneracy of the trace pairing on the positive word span

The argument of arXiv:1606.00608, Lemma C.16 concerns relations between
single letters. For comparing the two lengths in Definition 4.1 one needs
relations mixing words of different lengths. In canonical form every
nonempty word is supported on the retained summands. If a polynomial in
those words annihilates every nonempty word under the trace pairing,
multiplying it by any such polynomial gives a nilpotent matrix. On an
individual normal block the second factor is arbitrary.
-/

@[expose] public section

open scoped Matrix
open Matrix MPSTensor

namespace MPTensor

variable {α : Type*} {D : ℕ} {A : MPTensor α (Fin D)}

/-- Span of words of arbitrary positive length. A zero complement in a
canonical form need not see the empty word. -/
def positiveWordSpan (A : MPTensor α (Fin D)) :=
  Submodule.span ℂ (Set.range fun p : α × List α ↦ Kraus.evalWord A (p.1 :: p.2))

theorem evalWord_mem_positiveWordSpan (A : MPTensor α (Fin D)) (w : List α) (hw : w ≠ []) :
    Kraus.evalWord A w ∈ positiveWordSpan A := by
  obtain ⟨i, w, rfl⟩ := List.exists_cons_of_ne_nil hw
  exact Submodule.subset_span ⟨(i, w), rfl⟩

theorem positiveWordSpan_mul {X Y : Matrix (Fin D) (Fin D) ℂ}
    (hx : X ∈ positiveWordSpan A) (hy : Y ∈ positiveWordSpan A) :
    X * Y ∈ positiveWordSpan A := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem _ _ hx hy =>
    obtain ⟨⟨i, u⟩, rfl⟩ := hx
    obtain ⟨⟨j, v⟩, rfl⟩ := hy
    rw [← Kraus.evalWord_append]
    exact evalWord_mem_positiveWordSpan _ _ (by simp)
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ hx hy =>
    rw [Matrix.add_mul]
    exact Submodule.add_mem _ hx hy
  | add_right _ _ _ _ _ _ hx hy =>
    rw [Matrix.mul_add]
    exact Submodule.add_mem _ hx hy
  | smul_left s _ _ _ _ h =>
    rw [Matrix.smul_mul]
    exact Submodule.smul_mem _ s h
  | smul_right s _ _ _ _ h =>
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ s h

private theorem intertwining_nilpotent {m : ℕ} {V : Matrix (Fin D) (Fin m) ℂ}
    (hV : Vᴴ * V = 1) {X : Matrix (Fin D) (Fin D) ℂ} {Y : Matrix (Fin m) (Fin m) ℂ}
    (h : X * V = V * Y) (hx : IsNilpotent X) : IsNilpotent Y := by
  have he (n : ℕ) : X ^ n * V = V * Y ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, pow_succ]
  obtain ⟨n, hn⟩ := hx
  refine ⟨n, ?_⟩
  rw [← Matrix.one_mul (Y ^ n), ← hV, Matrix.mul_assoc, ← he, hn, Matrix.zero_mul, Matrix.mul_zero]

private theorem mul_eq_zero_of_pairing {m : ℕ} {B : MPTensor α (Fin m)}
    (hB : Kraus.IsNormal B) {V : Matrix (Fin D) (Fin m) ℂ}
    (hV : Vᴴ * V = 1) (h : ∀ i, A i * V = V * B i)
    {X : Matrix (Fin D) (Fin D) ℂ} (hx : X ∈ positiveWordSpan A)
    (hn : ∀ Y ∈ positiveWordSpan A, IsNilpotent (X * Y)) :
    X * V = 0 := by
  have hi : ∃ Z, X * V = V * Z := by
    clear hn
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨p, rfl⟩ := hx
      exact ⟨_, Kraus.evalWord_intertwine _ _ _ h _⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨Z, hZ⟩ := h₁
      obtain ⟨W, hW⟩ := h₂
      exact ⟨Z + W, by rw [Matrix.add_mul, hZ, hW, Matrix.mul_add]⟩
    | smul c _ _ hh =>
      obtain ⟨Z, hZ⟩ := hh
      exact ⟨c • Z, by rw [Matrix.smul_mul, hZ, Matrix.mul_smul]⟩
  obtain ⟨Z, hZ⟩ := hi
  obtain ⟨l, hl, htop⟩ := hB
  have lift (W : Matrix (Fin m) (Fin m) ℂ) : ∃ Y ∈ positiveWordSpan A, Y * V = V * W := by
    have hw : W ∈ Kraus.wordSpan B l := by rw [htop]; exact Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem _ hw =>
      obtain ⟨w, rfl⟩ := hw
      exact ⟨_, evalWord_mem_positiveWordSpan A (List.ofFn w)
        (fun e ↦ hl.ne' (by simpa using congrArg List.length e)),
        Kraus.evalWord_intertwine _ _ _ h _⟩
    | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨Y, hy, ey⟩ := h₁
      obtain ⟨T, ht, et⟩ := h₂
      exact ⟨Y + T, Submodule.add_mem _ hy ht, by rw [Matrix.add_mul, ey, et, Matrix.mul_add]⟩
    | smul c _ _ hh =>
      obtain ⟨Y, hy, ey⟩ := hh
      exact ⟨c • Y, Submodule.smul_mem _ c hy, by rw [Matrix.smul_mul, ey, Matrix.mul_smul]⟩
  have hz : Z = 0 := by
    ext i j
    obtain ⟨Y, hy, ey⟩ := lift (Matrix.single j i 1)
    have he : X * Y * V = V * (Z * Matrix.single j i 1) := by
      rw [Matrix.mul_assoc, ey, ← Matrix.mul_assoc, hZ, Matrix.mul_assoc]
    simpa [Matrix.trace_mul_single] using IsNilpotent.eq_zero
      (Matrix.isNilpotent_trace_of_isNilpotent (intertwining_nilpotent hV he (hn Y hy)))
  rw [hZ, hz, Matrix.mul_zero]

private theorem supported_on_retained (P : RetainedBlockReconstructionData A)
    {X : Matrix (Fin D) (Fin D) ℂ} (hx : X ∈ positiveWordSpan A) :
    X * P.ambient_coisometryᴴ * P.ambient_coisometry = X := by
  let U := P.ambient_coisometry
  have hi (i) : A i * Uᴴ * U = A i := by
    rw [P.reconstruct i]
    dsimp only [U]
    rw [Matrix.mul_assoc _ P.ambient_coisometry, P.coisometric, Matrix.mul_one]
  have hw (w : List α) (i) : Kraus.evalWord A (i :: w) * Uᴴ * U =
      Kraus.evalWord A (i :: w) := by
    induction w generalizing i with
    | nil => simpa using hi i
    | cons j w ih =>
      rw [Kraus.evalWord_cons, Matrix.mul_assoc (A i), Matrix.mul_assoc (A i), ih]
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨p, rfl⟩ := h; exact hw _ _
  | zero => simp
  | add _ _ _ _ e f => rw [Matrix.add_mul, Matrix.add_mul, e, f]
  | smul _ _ _ e => rw [Matrix.smul_mul, Matrix.smul_mul, e]

/-- In canonical form the trace pairing on the span of all nonempty
words is nondegenerate. In particular a relation tested against arbitrary
positive tails can mix words of different lengths. -/
theorem IsCanonicalForm.eq_zero_of_trace_mul_evalWord [Fintype α]
    (hA : IsCanonicalForm A) {X : Matrix (Fin D) (Fin D) ℂ} (hx : X ∈ positiveWordSpan A)
    (h : ∀ w : List α, w ≠ [] → (X * Kraus.evalWord A w).trace = 0) : X = 0 := by
  have hz (Y) (hy : Y ∈ positiveWordSpan A) : (X * Y).trace = 0 := by
    induction hy using Submodule.span_induction with
    | mem _ he => obtain ⟨p, rfl⟩ := he; exact h _ (List.cons_ne_nil _ _)
    | zero => simp
    | add _ _ _ _ e f => rw [Matrix.mul_add, Matrix.trace_add, e, f, add_zero]
    | smul _ _ _ e => rw [Matrix.mul_smul, Matrix.trace_smul, e, smul_zero]
  have hn (Y) (hy : Y ∈ positiveWordSpan A) : IsNilpotent (X * Y) := by
    have hp (n : ℕ) : Y * (X * Y) ^ n ∈ positiveWordSpan A := by
      induction n with
      | zero => simpa using hy
      | succ n ih =>
        rw [pow_succ, ← Matrix.mul_assoc]
        exact positiveWordSpan_mul ih (positiveWordSpan_mul hx hy)
    apply Matrix.isNilpotent_of_forall_trace_pow_eq_zero_of_one_lt
    rintro (_ | n) hN
    · omega
    · rw [pow_succ', Matrix.mul_assoc]
      exact hz _ (hp n)
  let P := hA.data.toRetainedBlockReconstructionData
  have he (k : Fin P.r) : X * P.ambientBlockInclusion k = 0 := by
    have hb := (isNormal_smul_iff (P.weights_ne_zero k) (P.blocks k)).mpr
      (hA.data.blocks_normal k).isNormal
    exact mul_eq_zero_of_pairing hb (P.ambientBlockInclusion_conjTranspose_mul_self k)
      (P.mul_ambientBlockInclusion k) hx hn
  have hu : X * P.ambient_coisometryᴴ = 0 := by
    ext i j
    obtain ⟨⟨k, t⟩, rfl⟩ := finSigmaFinEquiv.surjective j
    have e := he k
    rw [RetainedBlockReconstructionData.ambientBlockInclusion, ← Matrix.mul_assoc] at e
    simpa [Matrix.mul_apply, blockInclusion_apply] using congrFun₂ e i t
  rw [← supported_on_retained P hx, hu, Matrix.zero_mul]

end MPTensor
