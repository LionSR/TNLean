/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.MixedProjector.WeightedRealignment
import QICLean.Entropy.StrongSubadditivity.StrongSubadditivityPosDef

/-!
# Mixed-state AGSP bound for a normalized ground-space projector

For `ρ = c • P` of trace one the canonical purification is `√c` times the
vectorized projector. The doubled right system bounds the mutual information
by strong subadditivity. Combine this with weighted realignment and the powers
of an approximate ground-space projector (AGSP). The small parameter is the
squared operator-norm error. No smooth max-information estimate is asserted.

References are Dutta and Faulkner, arXiv:1905.00577, for reflected entropy and
Arad, Firanko and Jain, arXiv:2310.19028v2, for the mixed AGSP problem.
-/

@[expose] public section

open Matrix Finset Majorization
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.MixedProjector

variable {m n : ℕ}

private def split (Z : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    Matrix (Fin m × Fin n × Fin n) (Fin m) ℂ :=
  fun i a ↦ Z (i.1, i.2.1) (a, i.2.2)

private theorem unsplit_left {P ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hP : P.IsHermitian) (he : P * ρ = ρ) :
    (split P)ᴴ * split ρ = partialTraceRight ρ := by
  calc
    _ = partialTraceRight (Pᴴ * ρ) := by
      ext i j
      simp only [partialTraceRight, Matrix.mul_apply, Fintype.sum_prod_type, split,
        conjTranspose_apply]
      conv_lhs =>
        arg 2
        ext a
        rw [sum_comm]
      rw [sum_comm]
    _ = _ := by rw [hP.eq, he]

private theorem unsplit_pair {P ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hP : P.IsHermitian) (he : ρ * P = ρ) :
    traceC_ABC (split ρ * (split P)ᴴ) = ρ := by
  calc
    _ = ρ * Pᴴ := by
      ext i j
      simp only [traceC_ABC, Matrix.mul_apply, Fintype.sum_prod_type, split, conjTranspose_apply]
      rw [sum_comm]
    _ = _ := by rw [hP.eq, he]

private theorem unsplit_right (ρ P : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    traceA_ABC (split ρ * (split P)ᴴ) = doubledRight ρ P := by
  ext i j
  simp only [traceA_ABC, doubledRight, Matrix.mul_apply, Fintype.sum_prod_type, split,
    conjTranspose_apply, transpose_apply, realign]

private theorem split_psd {P ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    {c : ℝ} (hc : 0 ≤ c) (he : ρ = c • P) :
    (split ρ * (split P)ᴴ).PosSemidef := by
  have hs : split ρ = c • split P := by rw [he]; rfl
  rw [hs, Matrix.smul_mul]
  exact (posSemidef_self_mul_conjTranspose _).smul hc

private theorem fixed {P ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hP : IsStarProjection P) {c : ℝ} (he : ρ = c • P) : P * ρ = ρ ∧ ρ * P = ρ := by
  have hid : P * P = P := hP.isIdempotentElem
  rw [he, Matrix.mul_smul, Matrix.smul_mul, hid]
  exact ⟨rfl, rfl⟩

private theorem split_trace {P ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hP : IsStarProjection P) {c : ℝ} (he : ρ = c • P) (htr : ρ.trace = 1) :
    (split ρ * (split P)ᴴ).trace = 1 := by
  rw [trace_mul_comm, unsplit_left hP.isSelfAdjoint (fixed hP he).1, trace_partialTraceRight,
    htr]

/-- The right reduction of the canonical purification is a density matrix. -/
theorem doubledRight_density {P ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hP : IsStarProjection P) {c : ℝ} (hc : 0 ≤ c) (he : ρ = c • P) (htr : ρ.trace = 1) :
    (doubledRight ρ P).PosSemidef ∧ (doubledRight ρ P).trace = 1 := by
  rw [← unsplit_right]
  refine ⟨(split_psd hc he).partialTraceLeft, ?_⟩
  exact (trace_partialTraceLeft _).trans (split_trace hP he htr)

private theorem filter_power {ι : Type*} [Fintype ι] [DecidableEq ι] {K P : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hl : K * P = P) (hr : P * K = P) (s : ℕ) :
    K ^ (s + 1) - P = (K - P) ^ (s + 1) := by
  have hid : P * P = P := hP.isIdempotentElem
  have hkp (j : ℕ) : K ^ j * P = P := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, Matrix.mul_assoc, hl, ih]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ K (s + 1), pow_succ (K - P) (s + 1), ← ih, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, hkp, hr, hid, sub_self, sub_zero]

/-- Even powers of a filter fixing the projector on both sides give
independent approximations at the geometric scales used for weighted realignment. -/
theorem approximations_of_agsp
    {P K : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hP : IsStarProjection P) (hl : K * P = P) (hr : P * K = P)
    {D : ℕ} (hrank : operatorSchmidtRank K ≤ D) {Δ : ℝ} (herr : ‖K - P‖ ^ 2 ≤ Δ) :
    ∀ j : ℕ, ∃ Z : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      operatorSchmidtRank Z ≤ D ^ (2 * (j + 1)) ∧ ‖P - Z‖ ^ 2 ≤ (Δ ^ 2) ^ (j + 1) := by
  intro j
  refine ⟨K ^ (2 * (j + 1)), (operatorSchmidtRank_pow_le K _).trans
    (Nat.pow_le_pow_left hrank _), ?_⟩
  have heq : K ^ (2 * (j + 1)) - P = (K - P) ^ (2 * (j + 1)) := by
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, filter_power hP hl hr]
  rw [norm_sub_rev, heq]
  calc
    _ ≤ (‖K - P‖ ^ (2 * (j + 1))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_pow_le' _ (by omega)) _
    _ = (‖K - P‖ ^ 2) ^ (2 * (j + 1)) := by rw [← pow_mul, mul_comm, pow_mul]
    _ ≤ Δ ^ (2 * (j + 1)) := pow_le_pow_left₀ (sq_nonneg _) herr _
    _ = _ := pow_mul _ _ _

/-- **Mixed AGSP, reflected entropy.** An operator of product rank `D` fixing
the ground space on both sides and shrinking the orthogonal complement by
`√Δ` controls the entropy of the vectorized projector. The exponent condition
can be met whenever `D * Δ < 1` by taking `t` sufficiently close to `1/2`. -/
theorem entropy_doubledRight_le_of_agsp
    {P ρ K : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hP : IsStarProjection P) {c : ℝ} (hc : 0 ≤ c) (he : ρ = c • P)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hA : partialTraceRight ρ = diagonal fun i ↦ (p i : ℂ))
    (hB : partialTraceLeft ρ = diagonal fun i ↦ (q i : ℂ))
    (hl : K * P = P) (hr : P * K = P)
    {D : ℕ} (hD : 2 ≤ D) (hrank : operatorSchmidtRank K ≤ D)
    {Δ t : ℝ} (herr : ‖K - P‖ ^ 2 ≤ Δ) (ht : 0 < t) (ht' : 2 * t < 1)
    (hu : ((D : ℝ) ^ 2) ^ (1 - t) * (Δ ^ 2) ^ t < 1) :
    vonNeumannEntropy _ (doubledRight_density hP hc he htr).1.isHermitian ≤
      Real.log (((D : ℝ) ^ 2) ^ (1 - t) / (1 - ((D : ℝ) ^ 2) ^ (1 - t) * (Δ ^ 2) ^ t)) /
        (1 - 2 * t) := by
  have hd := doubledRight_density hP hc he htr
  exact entropy_doubledRight_le_of_approximations hρ htr hp hq hA hB hd.1 hd.2
    hP.norm_le hD ht ht' hu (approximations_of_agsp hP hl hr hrank herr)

/-- The entropy of the vectorized projector upper-bounds ordinary mutual
information. The state used in strong subadditivity has `AB` marginal `ρ`
and entropy equal to that of `ρ_A`, by cyclically exchanging two matrices. -/
theorem mutualInformation_le_doubledRight
    {P ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hP : IsStarProjection P) {c : ℝ} (hc : 0 ≤ c) (he : ρ = c • P)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    mutualInformation ρ hρ.isHermitian ≤
      vonNeumannEntropy _ (doubledRight_density hP hc he htr).1.isHermitian := by
  have hs := split_psd hc he
  have hssa := strong_subadditivity_general _ ⟨hs, split_trace hP he htr⟩
  have hleft := unsplit_left hP.isSelfAdjoint (fixed hP he).1
  have hright := unsplit_pair hP.isSelfAdjoint (fixed hP he).2
  have hmid : traceAC_ABC (split ρ * (split P)ᴴ) = partialTraceLeft ρ := by
    exact congrArg partialTraceLeft hright
  have hrev : ((split P)ᴴ * split ρ).IsHermitian := by
    rw [hleft]
    exact hρ.partialTraceRight.isHermitian
  have hx := (vonNeumannEntropy_mul_comm _ _ hs.isHermitian hrev).trans
    (entropy_congr (hN := hρ.partialTraceRight.isHermitian) hleft)
  rw [hx, entropy_congr (hN := hρ.partialTraceLeft.isHermitian) hmid,
    entropy_congr (hN := hρ.isHermitian) hright,
    entropy_congr (hN := (doubledRight_density hP hc he htr).1.isHermitian)
      (unsplit_right ρ P)] at hssa
  rw [mutualInformation, sub_le_iff_le_add, add_comm (vonNeumannEntropy (doubledRight ρ P) _)]
  exact hssa

/-- **Mixed AGSP, ordinary mutual information.** This dimension-free estimate
uses the squared operator-norm error `Δ`. The hypotheses on the marginals
specify eigenbases after restricting to their supports. -/
theorem mutualInformation_le_of_agsp_diagonal
    {P ρ K : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hP : IsStarProjection P) {c : ℝ} (hc : 0 ≤ c) (he : ρ = c • P)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hA : partialTraceRight ρ = diagonal fun i ↦ (p i : ℂ))
    (hB : partialTraceLeft ρ = diagonal fun i ↦ (q i : ℂ))
    (hl : K * P = P) (hr : P * K = P)
    {D : ℕ} (hD : 2 ≤ D) (hrank : operatorSchmidtRank K ≤ D)
    {Δ t : ℝ} (herr : ‖K - P‖ ^ 2 ≤ Δ) (ht : 0 < t) (ht' : 2 * t < 1)
    (hu : ((D : ℝ) ^ 2) ^ (1 - t) * (Δ ^ 2) ^ t < 1) :
    mutualInformation ρ hρ.isHermitian ≤
      Real.log (((D : ℝ) ^ 2) ^ (1 - t) / (1 - ((D : ℝ) ^ 2) ^ (1 - t) * (Δ ^ 2) ^ t)) /
        (1 - 2 * t) := by
  exact (mutualInformation_le_doubledRight hP hc he hρ htr).trans
    (entropy_doubledRight_le_of_agsp hP hc he hρ htr hp hq hA hB hl hr hD hrank
      herr ht ht' hu)

end TNLean.MPS.AreaLaw.MixedProjector
