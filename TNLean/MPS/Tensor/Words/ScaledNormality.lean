/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Defs
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Rescaling invariance of block injectivity and normality

Multiplying every matrix of a matrix product state tensor by one nonzero complex scalar
multiplies every length-`N` word by the unit `ζ ^ N`.  The span of the length-`N` words is
therefore unchanged, and both block injectivity and normality are invariant under such a
rescaling.

## Main results

* `MPSTensor.wordSpan_smul_eq`: the span of the length-`N` words is invariant.
* `MPSTensor.isNBlkInjective_smul_iff`: block injectivity at every blocking length is invariant.
* `MPSTensor.isNormal_smul_iff`: normality is invariant.
* `MPSTensor.mpv_smul`: scaling a tensor by `c` multiplies the coefficients of length `N` by
  `c ^ N`.
* `MPSTensor.isNormal_of_forall_mem_span`: a tensor whose letters span the letters of a normal
  tensor is normal.

## References

* D. Pérez-García, F. Verstraete, M. Wolf, J. I. Cirac, arXiv:quant-ph/0608197, Theorem 4,
  proof lines 765--767 (the scalar normalization taken without loss of generality).
-/

@[expose] public section

open MPTensor

open scoped Matrix

namespace MPSTensor

variable {α α' : Type*} {D : ℕ}

/-- Scaling a tensor by `c` scales MPVs by `c^N`. -/
theorem mpv_smul (c : ℂ) (A : MPTensor α (Fin D)) {N : ℕ} (σ : Fin N → α) :
    mpv (fun i => c • A i) σ = c ^ N * mpv A σ := by
  simp only [mpv, coeff]
  rw [Kraus.evalWord_smul]
  simp [List.length_ofFn, Matrix.trace_smul]

/-- Rescaling every matrix of a tensor by a nonzero scalar preserves the span of
the length-\(N\) words.

Each length-\(N\) word acquires the common factor \(\zeta^N\), which is a unit,
and the span of a set is unchanged by a unit scalar. -/
theorem wordSpan_smul_eq {ζ : ℂ} (hζ : ζ ≠ 0) (A : MPTensor α (Fin D)) (N : ℕ) :
    Kraus.wordSpan (ζ • A) N = Kraus.wordSpan A N := by
  have hword : ∀ σ : Fin N → α,
      Kraus.evalWord (ζ • A) (List.ofFn σ) =
        (ζ ^ N) • Kraus.evalWord A (List.ofFn σ) := fun σ => by
    have h := Kraus.evalWord_smul ζ A (List.ofFn σ)
    rw [List.length_ofFn] at h
    exact h
  simp only [Kraus.wordSpan]
  simp_rw [hword]
  rw [Set.range_smul]
  exact Submodule.span_smul_eq_of_isUnit _ _ (pow_ne_zero N hζ).isUnit

/-- Rescaling every matrix of a tensor by a nonzero scalar preserves block
injectivity at every blocking length. -/
theorem isNBlkInjective_smul_iff {ζ : ℂ} (hζ : ζ ≠ 0) (A : MPTensor α (Fin D)) (N : ℕ) :
    Kraus.IsNBlkInjective (ζ • A) N ↔ Kraus.IsNBlkInjective A N := by
  simp only [Kraus.IsNBlkInjective, wordSpan_smul_eq hζ A N]

/-- Rescaling every matrix of a tensor by a nonzero scalar preserves normality.

This is the scalar half of the normalization taken without loss of generality at
arXiv:quant-ph/0608197, proof lines 765--767. -/
theorem isNormal_smul_iff {ζ : ℂ} (hζ : ζ ≠ 0) (A : MPTensor α (Fin D)) :
    Kraus.IsNormal (ζ • A) ↔ Kraus.IsNormal A := by
  constructor
  · rintro ⟨N, hN, hInj⟩
    exact ⟨N, hN, (isNBlkInjective_smul_iff hζ A N).1 hInj⟩
  · rintro ⟨N, hN, hInj⟩
    exact ⟨N, hN, (isNBlkInjective_smul_iff hζ A N).2 hInj⟩

/-- If every letter of `A` is a linear combination of the letters of `B`, then the words of `A`
of each length lie in the span of the words of `B` of the same length. -/
theorem wordSpan_le_of_forall_mem_span {A : MPTensor α (Fin D)} {B : MPTensor α' (Fin D)}
    (h : ∀ a, A a ∈ Submodule.span ℂ (Set.range B)) (N : ℕ) :
    Kraus.wordSpan A N ≤ Kraus.wordSpan B N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Kraus.wordSpan_succ A, Kraus.wordSpan_succ B]
      refine mul_le_mul' ih ?_
      rw [Kraus.wordSpan_one, Kraus.wordSpan_one]
      exact Submodule.span_le.2 (Set.range_subset_iff.2 h)

/-- A tensor whose letters span the letters of a normal tensor is normal. -/
theorem isNormal_of_forall_mem_span {A : MPTensor α (Fin D)} {B : MPTensor α' (Fin D)}
    (h : ∀ a, A a ∈ Submodule.span ℂ (Set.range B)) (hA : Kraus.IsNormal A) :
    Kraus.IsNormal B := by
  obtain ⟨N, hN, hA⟩ := hA
  refine ⟨N, hN, ?_⟩
  unfold Kraus.IsNBlkInjective at hA ⊢
  exact eq_top_iff.2 (hA.symm.le.trans (wordSpan_le_of_forall_mem_span h N))

end MPSTensor
