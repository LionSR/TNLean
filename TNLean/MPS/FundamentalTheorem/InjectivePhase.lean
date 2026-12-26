/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Defs
public import Mathlib.Analysis.Complex.Norm
import QICLean.Algebra.Polynomial.TailPowerSumUniqueness
import TNLean.MPS.Tensor.Words.ScaledNormality
import TNLean.MPS.Transfer.ReductionExistence
import TNLean.MPS.FundamentalTheorem.SectorBNT.UnblockedPowerSumCoefficients
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic

/-!
# The fundamental theorem for one normal tensor, up to a scalar

If the periodic vectors of a tensor `B` are, at every positive length `N`, a multiple `c_N` of
those of a normal tensor `A` with the same bond dimension, and do not all vanish, then
`B = λ X A X⁻¹` for an invertible `X` and a scalar `λ ≠ 0`.

This is the single-block case of the Fundamental Theorem of MPV, arXiv:1606.00608, Theorem
`thm1`, `Papers/1606.00608/MPDO-22-12-17-2.tex` lines 1167–1170. For unimodular constants and
an injective target, the length-dependent constants form a geometric sequence, as in the
footnote to `eq:UpsiA-eq-psiB` of arXiv:2405.00439 (`Papers/2405.00439/MPU-DW.tex` lines
571–574); there the bond dimensions may differ.

## Main results

* `MPSTensor.exists_mpv_ne_zero_of_isInjective`: an injective tensor of positive bond dimension
  has a nonzero periodic vector at every positive length.
* `MPSTensor.exists_eq_pow_of_mpv_eq_smul`: unimodular proportionality constants between an
  arbitrary tensor and an injective one are the powers of a phase.
* `MPSTensor.gaugeEquiv_of_isNormal_of_sameMPV₂Pos`: a tensor with the same periodic vectors
  as a normal tensor of the same bond dimension is gauge equivalent to it.
* `MPSTensor.exists_gaugeEquiv_smul_of_mpv_eq_smul_of_isNormal`: proportional periodic vectors
  give gauge equivalence up to a nonzero scalar.

## References

- [arXiv:1606.00608](https://arxiv.org/abs/1606.00608) -- Cirac, Pérez-García, Schuch,
  Verstraete, *Matrix product density operators: Renormalization fixed points and boundary
  theories*
- [arXiv:2405.00439](https://arxiv.org/abs/2405.00439) -- Garre-Rubio, Schuch,
  *Fractional domain wall statistics in spin chains with anomalous symmetries*
-/

@[expose] public section

open MPTensor

open scoped Matrix

namespace MPSTensor

variable {α : Type*} {D DA : ℕ}

/-- Project result: an injective tensor of positive bond dimension has a nonzero periodic
vector at every positive length. At length one the traces of the letters cannot all vanish,
because the letters span the full matrix algebra; from length two on this is
`MPSTensor.mpv_ne_zero_of_isNBlkInjective`. -/
theorem exists_mpv_ne_zero_of_isInjective [Finite α] [NeZero D] {B : MPTensor α (Fin D)}
    (hB : Kraus.IsInjective B) {N : ℕ} (hN : 0 < N) :
    ∃ σ : Fin N → α, mpv B σ ≠ 0 := by
  have : Fintype α := Fintype.ofFinite α
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · obtain rfl : N = 1 := by omega
    by_contra hall
    push Not at hall
    refine Kraus.not_isInjective_of_linearMap (Matrix.traceLinearMap (Fin D) ℂ ℂ)
      (fun i ↦ ?_) 1 ?_ hB
    · simpa [mpv, coeff] using hall (fun _ ↦ i)
    · simp [NeZero.ne D]
  · have hne := mpv_ne_zero_of_isNBlkInjective (Kraus.isNBlkInjective_one_of_isInjective hB)
      one_pos (N := N) hN2
    by_contra hall
    push Not at hall
    exact hne (funext hall)

/-- Source: arXiv:2405.00439, `Papers/2405.00439/MPU-DW.tex` lines 571–574 (footnote to
`eq:UpsiA-eq-psiB`). **Unimodular proportionality constants are powers**: if
`|ψ_N(A)⟩ = c_N |ψ_N(B)⟩` with `|c_N| = 1` at every positive length `N` and `B` injective,
then `c_N = λ^N` for a phase `λ`.  The tensor `A` is arbitrary.  The proof expands `A` in
the single normal tensor `B` (`MPSTensor.exists_unblocked_powerSum_coeff_unique`), so that
`c_N = ∑ₖ μₖ^N`, and then `Complex.exists_norm_eq_one_sum_pow_eq_pow` leaves one phase. -/
theorem exists_eq_pow_of_mpv_eq_smul [Finite α] [NeZero D] (A : MPTensor α (Fin DA))
    {B : MPTensor α (Fin D)}
    (hB : Kraus.IsInjective B) (c : ℕ → ℂ)
    (hC : ∀ N, 0 < N → ∀ σ : Fin N → α, mpv A σ = c N * mpv B σ)
    (hnorm : ∀ N, 0 < N → ‖c N‖ = 1) :
    ∃ lam : ℂ, ‖lam‖ = 1 ∧ ∀ N, 0 < N → c N = lam ^ N := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨n, μ, hμne, hexp, -⟩ :=
    exists_unblocked_powerSum_coeff_unique A (Γ := Unit) (fun _ ↦ B)
      (fun _ ↦ hB.isNormal) (fun _ ↦ Nat.pos_of_ne_zero (NeZero.ne D))
      (fun γ δ hγδ ↦ absurd (Subsingleton.elim γ δ) hγδ)
      (fun N hN ↦ ⟨fun _ ↦ c N, fun σ ↦ by rw [hC N hN σ]; simp⟩)
  have hcoef : ∀ N, 0 < N → c N = ∑ k, μ () k ^ N := by
    intro N hN
    obtain ⟨σ, hσ⟩ := exists_mpv_ne_zero_of_isInjective hB hN
    have h := (hC N hN σ).symm.trans (hexp N hN σ)
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at h
    exact mul_right_cancel₀ hσ h
  obtain ⟨-, lam, hlam, hpow⟩ := Complex.exists_norm_eq_one_sum_pow_eq_pow (μ ()) (hμne ())
    (fun L hL ↦ by rw [← hcoef L hL]; exact hnorm L hL)
  exact ⟨lam, hlam, fun N hN ↦ (hcoef N hN).trans (hpow N)⟩

/-- **Fundamental theorem for normal tensors of equal bond dimension.**
Source: arXiv:2011.12127, §III.A, `Papers/2011.12127/TN-Review-main.tex` line 1084, with
trivial phase: if `A` is normal and a tensor `B` of the same bond dimension has the same
periodic vectors at every positive length, then `B` is gauge equivalent to `A`. A reduction
from `B` to `A` between bond spaces of equal dimension is a gauge. -/
theorem gaugeEquiv_of_isNormal_of_sameMPV₂Pos [Finite α] {A B : MPTensor α (Fin D)}
    (hA : Kraus.IsNormal A) (hBA : SameMPV₂Pos B A) : GaugeEquiv A B := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact ⟨1, fun _ ↦ Subsingleton.elim _ _⟩
  have : NeZero D := ⟨hD.ne'⟩
  obtain ⟨V, W, hVW⟩ := exists_isReduction_of_isNormal_of_sameMPV₂Pos A B hA hBA
  have hWV : W * V = 1 := mul_eq_one_comm.mp hVW.mul_eq_one
  refine ⟨⟨W, V, hWV, hVW.mul_eq_one⟩, fun i ↦ ?_⟩
  have hi := hVW.evalWord [i]
  simp only [Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one] at hi
  change B i = W * A i * V
  rw [← hi]
  simp only [Matrix.mul_assoc, hWV, Matrix.mul_one]
  rw [← Matrix.mul_assoc, hWV, Matrix.one_mul]

/-- **Fundamental theorem for normal tensors, up to a scalar.**
Source: arXiv:1606.00608, Theorem `thm1`, `Papers/1606.00608/MPDO-22-12-17-2.tex`
lines 1167–1170, in the single-block case, and arXiv:2011.12127, §III.A,
`Papers/2011.12127/TN-Review-main.tex` line 1084: if `A` is normal and, for every positive
length `N`, `|ψ_N(B)⟩` is a multiple of `|ψ_N(A)⟩`, then `Bⁱ = λ X Aⁱ X⁻¹` for an
invertible `X` and a scalar `λ ≠ 0`. The tensor `B` is arbitrary of the same bond
dimension, with some nonzero periodic vector; the multiples may depend on `N`. The
expansion of `B` in the single normal tensor `A` has at most one weight, because the bond
dimensions agree. -/
theorem exists_gaugeEquiv_smul_of_mpv_eq_smul_of_isNormal [Finite α] [NeZero D]
    {A B : MPTensor α (Fin D)} (hA : Kraus.IsNormal A)
    (hBA : ∀ N, 0 < N → ∃ c : ℂ, ∀ σ : Fin N → α, mpv B σ = c * mpv A σ)
    (hB : ∃ N, 0 < N ∧ ∃ σ : Fin N → α, mpv B σ ≠ 0) :
    ∃ lam : ℂ, lam ≠ 0 ∧ GaugeEquiv (lam • A) B := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨n, μ, hμ, hexp, -, hn, -⟩ :=
    exists_unblocked_powerSum_coeff_unique B (Γ := Unit) (fun _ ↦ A)
      (fun _ ↦ hA) (fun _ ↦ Nat.pos_of_ne_zero (NeZero.ne D))
      (fun γ δ hγδ ↦ absurd (Subsingleton.elim γ δ) hγδ)
      (fun N hN ↦ let ⟨c, hc⟩ := hBA N hN; ⟨fun _ ↦ c, fun σ ↦ by rw [hc σ]; simp⟩)
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hexp hn
  have hn1 : n () ≤ 1 := Nat.le_of_mul_le_mul_right (by simpa using hn) (NeZero.pos D)
  obtain ⟨N, hN, σ, hσ⟩ := hB
  have hn0 : n () ≠ 0 := fun h0 ↦ hσ <| by
    have : IsEmpty (Fin (n ())) := by rw [h0]; infer_instance
    rw [hexp N hN σ, Finset.univ_eq_empty, Finset.sum_empty, zero_mul]
  have : Unique (Fin (n ())) := by
    rw [show n () = 1 by omega]; infer_instance
  simp only [Finset.univ_unique, Finset.sum_singleton] at hexp
  exact ⟨μ () default, hμ () default,
    gaugeEquiv_of_isNormal_of_sameMPV₂Pos ((isNormal_smul_iff (hμ () default) A).2 hA)
      fun N hN σ ↦ (hexp N hN σ).trans (mpv_smul _ A σ).symm⟩

end MPSTensor
