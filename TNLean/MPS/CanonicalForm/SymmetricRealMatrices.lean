/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Defs
import QICLean.Kraus.Word
import TNLean.MPS.CanonicalForm.NormalBlocks.Conjugation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Symmetric and real matrices for reflection-symmetric and real states

A translation-invariant matrix product state on `N` sites that does not change under the reflection
of the chain has a representation with symmetric matrices, and a state with real amplitudes has one
with real matrices. In both cases the bond dimension is doubled: the direct sum of `A` and `Aᵀ`, or of
`A` and its complex conjugate, represents twice the state, and one unitary change of basis makes
it symmetric, or real. Real amplitudes are meant in the computational basis. The empty chain is
excluded, since its amplitude is the bond dimension.

## References

* [Pérez-García, Verstraete, Wolf, Cirac, *Matrix product state representations*,
  arXiv:quant-ph/0608197, Section 3.2, lines 612–619]
-/

public section

open Matrix MPTensor

namespace MPSTensor

variable {d D : ℕ}

/-- `W⁻¹ (P ⊕ Q) W` in blocks, for the unitary `W = 2^{-1/2} (1, i; 1, -i)`. It is symmetric for
`Q = Pᵀ`, and real if `Q` is the complex conjugate of `P`. -/
private noncomputable def mixed (P Q : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℂ :=
  fromBlocks ((1 / 2 : ℂ) • (P + Q)) ((Complex.I / 2) • (P - Q))
    ((-Complex.I / 2) • (P - Q)) ((1 / 2 : ℂ) • (P + Q))

private lemma trace_mixed (P Q : Matrix (Fin D) (Fin D) ℂ) :
    (mixed P Q).trace = P.trace + Q.trace := by
  simp only [mixed, trace_fromBlocks, trace_smul, trace_add, smul_eq_mul]
  ring

private lemma mixed_mul (P Q P' Q' : Matrix (Fin D) (Fin D) ℂ) :
    mixed P Q * mixed P' Q' = mixed (P * P') (Q * Q') := by
  have hI : Complex.I / 2 * (-Complex.I / 2) = 1 / 4 := by
    linear_combination (-1 / 4 : ℂ) * Complex.I_mul_I
  simp only [mixed, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI,
    mul_comm (-Complex.I / 2) (Complex.I / 2)]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
  congr 1 <;> module

private lemma mixed_one : mixed (1 : Matrix (Fin D) (Fin D) ℂ) 1 = 1 := by
  rw [mixed, sub_self, smul_zero, smul_zero, ← fromBlocks_one]
  congr 1 <;> module

/-- Two tensors `A` and `A'` have the sum of their states as the state of a tensor in blocks. -/
private lemma exists_scaled {N : ℕ} (A A' : MPSTensor d D)
    (h : ∀ σ : Fin N → Fin d, mpv A' σ = mpv A σ) (c : ℂ) (hc : c ^ N = 1 / 2) (σ : Fin N → Fin d) :
    mpv (fun i ↦ (c • mixed (A i) (A' i)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) σ =
      mpv A σ := by
  have hw (w : List (Fin d)) : Kraus.evalWord
      (fun i ↦ (c • mixed (A i) (A' i)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) w =
        (c ^ w.length • mixed (Kraus.evalWord A w) (Kraus.evalWord A' w)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
    induction w with
    | nil => simp [mixed_one]
    | cons i w ih =>
      rw [Kraus.evalWord, ih, submatrix_mul_equiv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mixed_mul, List.length_cons, pow_succ', Kraus.evalWord, Kraus.evalWord]
  have h1 := h σ
  rw [mpv_eq, mpv_eq, coeff_eq, coeff_eq] at h1
  rw [mpv_eq, mpv_eq, coeff_eq, coeff_eq, hw, trace_submatrix_equiv, trace_smul, trace_mixed, h1,
    List.length_ofFn, hc, smul_eq_mul]
  ring

/-- **Symmetric matrices for a reflection-symmetric state.** If the state of `A` on `N ≥ 1` sites
does not change when the chain is reflected, then it is the state of symmetric matrices of twice the
size. Source: PGVWC07, lines 612–616. -/
theorem exists_transpose_eq_of_reflection {N : ℕ} (hN : N ≠ 0) (A : MPSTensor d D)
    (h : ∀ σ : Fin N → Fin d, mpv A (σ ∘ Fin.rev) = mpv A σ) :
    ∃ B : MPSTensor d (D + D), (∀ i, (B i)ᵀ = B i) ∧ ∀ σ : Fin N → Fin d, mpv B σ = mpv A σ := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 2 : ℂ) (Nat.pos_of_ne_zero hN)
  refine ⟨_, fun i ↦ ?_, exists_scaled A (fun i ↦ (A i)ᵀ) (fun σ ↦ ?_) c hc⟩
  · rw [transpose_submatrix, transpose_smul, mixed, fromBlocks_transpose]
    congr 3 <;> simp only [transpose_smul, transpose_add, transpose_sub, transpose_transpose] <;>
      module
  · rw [← h, mpv_eq, mpv_eq, coeff_eq, coeff_eq, ← trace_transpose, Kraus.evalWord_transpose,
      ← List.ofFn_reverse]
    simp only [transpose_transpose]

/-- **Real matrices for a real state.** If the amplitudes of `A` on `N ≥ 1` sites are real, then the
state is the one of real matrices of twice the size. Source: PGVWC07, lines 612–616. -/
theorem exists_real_of_im_eq_zero {N : ℕ} (hN : N ≠ 0) (A : MPSTensor d D)
    (h : ∀ σ : Fin N → Fin d, (mpv A σ).im = 0) :
    ∃ B : Fin d → Matrix (Fin (D + D)) (Fin (D + D)) ℝ, ∀ σ : Fin N → Fin d,
      mpv (fun i ↦ (B i).map ((↑) : ℝ → ℂ)) σ = mpv A σ := by
  have hc : (((1 / 2 : ℝ) ^ (N⁻¹ : ℝ) : ℝ) : ℂ) ^ N = 1 / 2 := by
    rw [← Complex.ofReal_pow, Real.rpow_inv_natCast_pow (by norm_num) hN]
    norm_num
  let R (i : Fin d) : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℝ :=
    fromBlocks ((A i).map Complex.re) (-(A i).map Complex.im) ((A i).map Complex.im)
      ((A i).map Complex.re)
  refine ⟨fun i ↦ (((1 / 2 : ℝ) ^ (N⁻¹ : ℝ)) • R i).submatrix finSumFinEquiv.symm
    finSumFinEquiv.symm, fun σ ↦ ?_⟩
  rw [← exists_scaled A (mapStar A) (fun σ ↦ ?_) _ hc σ]
  · congr 1
    funext i
    have hR : (R i).map ((↑) : ℝ → ℂ) = mixed (A i) (mapStar A i) := by
      rw [fromBlocks_map, mixed]
      congr 1 <;> ext a b <;> apply Complex.ext <;> simp <;> ring
    rw [← hR]
    ext a b
    simp
  · rw [mpv_eq, coeff_eq, evalWord_mapStar, ← AddMonoidHom.map_trace]
    exact Complex.conj_eq_iff_im.mpr (h σ)

end MPSTensor
