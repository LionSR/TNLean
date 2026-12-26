/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.ReversibleWeights
import QICLean.Spectral.Eigenvalue.ShiftedZeroTraceNilpotent
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Set.Finite.Lattice

/-!
# Repeating ring matrix elements

A nonzero matrix trace survives arbitrarily many repetitions along a
subsequence. A nontrivial positive eigenvalue ratio has distinct powers,
so it cannot occur on these repetitions under joint recovery to a fixed
reference pair. The last theorem separates the contraction identities of
the tensor from the dimension-independent argument.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Step 5.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder

namespace Matrix

variable {δ : Type*} [Fintype δ] [DecidableEq δ] {W : Matrix δ δ ℂ}

/-- A sequence of traces of powers of a complex matrix with nonzero trace
has a nonzero value beyond every threshold. -/
theorem exists_trace_pow_ne_zero_gt (h : trace W ≠ 0) (m : ℕ) :
    ∃ n > m, trace (W ^ n) ≠ 0 := by
  by_contra! hz
  have hn := isNilpotent_of_forall_trace_pow_eq_zero_of_one_lt (W ^ (m + 1)) (by
    intro n hn
    rw [← pow_mul]
    exact hz _ (lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_mul_of_pos_right _ (by omega))))
  obtain ⟨k, hk⟩ := hn
  have hw : IsNilpotent W := ⟨(m + 1) * k, by rw [pow_mul, hk]⟩
  exact h (isNilpotent_trace_of_isNilpotent hw).eq_zero

/-- If all powers indexed by surviving traces lie in one finite set, a
positive ratio must be one. No lower bound on the traces is needed. -/
theorem eq_one_of_finite_trace_pow_ratios (h : trace W ≠ 0) {r : ℝ} (hr : 0 < r)
    {s : Set ℝ} (hs : s.Finite) (hpow : ∀ n : ℕ, 0 < n → trace (W ^ n) ≠ 0 → r ^ n ∈ s) :
    r = 1 := by
  by_contra hne
  have hi : Function.Injective (fun n : ℕ ↦ r ^ n) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_right_strictAnti₀ hr hlt).injective
    · exact (pow_right_strictMono₀ hgt).injective
  obtain ⟨m, hm⟩ := (hs.preimage hi.injOn).bddAbove
  obtain ⟨n, hn, ht⟩ := exists_trace_pow_ne_zero_gt h m
  exact hn.not_ge (hm (show n ∈ (fun l : ℕ ↦ r ^ l) ⁻¹' s from hpow n (by omega) ht))

end Matrix

namespace MPOTensor

/-- Commutation for a family of ring matrices in reference eigenbases.
The index `m` counts extra copies of the initial ring. The hypotheses give
the two channels to a common finite reference and the three scalar
contractions for each repeated pair of basis vectors. -/
theorem commute_diagonal_of_repeated_ring
    {ι : ℕ → Type*} [∀ m, Fintype (ι m)] [∀ m, DecidableEq (ι m)]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : ∀ m, Matrix (ι m) (ι m) ℂ) (g : ∀ m, ι m → ℝ)
    (Y : Matrix κ κ ℂ) (k : κ → ℝ)
    (hg : ∀ m i, 0 < g m i) (hk : ∀ a, 0 < k a)
    (hrec : ∀ m, ∃ (A : Matrix (ι m) (ι m) ℂ →ₗ[ℂ] Matrix κ κ ℂ)
      (B : Matrix κ κ ℂ →ₗ[ℂ] Matrix (ι m) (ι m) ℂ),
      IsChannel A ∧ IsChannel B ∧ A (X m) = Y ∧ B Y = X m ∧
      A (diagonal fun i ↦ (g m i : ℂ)) = (diagonal fun a ↦ (k a : ℂ)) ∧
      B (diagonal fun a ↦ (k a : ℂ)) = diagonal fun i ↦ (g m i : ℂ))
    {D : ℕ} (z : ℂ)
    (hrep : ∀ i j, ∃ (W : Matrix (Fin D) (Fin D) ℂ) (u v : ∀ m, ι m),
      u 0 = i ∧ v 0 = j ∧ ∀ m,
        X m (u m) (v m) = z * trace (W ^ (m + 1)) ∧
        g m (u m) = g 0 i ^ (m + 1) ∧ g m (v m) = g 0 j ^ (m + 1)) :
    Commute (diagonal fun i ↦ (g 0 i : ℂ)) (X 0) := by
  rw [commute_iff_eq]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hx : X 0 i j = 0
  · rw [hx, mul_zero, zero_mul]
  obtain ⟨W, u, v, hu, hv, he⟩ := hrep i j
  have h0 := (he 0).1
  rw [hu, hv, pow_one] at h0
  rw [h0] at hx
  have hs := Set.finite_range (fun p : κ × κ ↦ k p.1 / k p.2)
  have heq : g 0 i / g 0 j = 1 := by
    apply eq_one_of_finite_trace_pow_ratios (right_ne_zero_of_mul hx)
      (div_pos (hg 0 i) (hg 0 j)) hs
    rintro (_ | m) hn ht
    · omega
    obtain ⟨A, B, ha, hb, hX, hY, hG, hK⟩ := hrec m
    obtain ⟨hentry, hl, hr⟩ := he m
    have hnz : X m (u m) (v m) ≠ 0 := by
      rw [hentry]
      exact mul_ne_zero (left_ne_zero_of_mul hx) ht
    obtain ⟨a, b, hab⟩ :=
      IsWeightPreserving.exists_ratio_of_channels (hg m) hk ha hb hG hK hX hY hnz
    rw [hl, hr, ← div_pow] at hab
    exact ⟨(a, b), hab.symm⟩
  rw [(div_eq_one_iff_eq (hg 0 j).ne').mp heq, mul_comm]

end MPOTensor
