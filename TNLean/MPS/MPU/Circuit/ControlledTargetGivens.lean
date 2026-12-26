/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import QICLean.Circuit.Gate.TwoLevel
public import Mathlib.Analysis.CStarAlgebra.Matrix
import QICLean.Analysis.Norm.MatrixL2Contraction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Star.Real

/-!
# Error propagation in Givens elimination

Normalize the complex pair used at an elimination pivot. The resulting
two-level unitary clears one row entry, and its change under a perturbation
is controlled by the norm of the pair and the distance between the entries.
This gives a uniform bound along a prescribed sequence of pivot rows.

Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`, the comparison
between exact and approximate elimination using the same pivot rows.
-/

@[expose] public section

open Matrix QuantumCircuit
open scoped Matrix.Norms.L2Operator

namespace MPUCircuit

/-- The unnormalized Givens matrix that sends `(a, b)` to a multiple of the first basis vector. -/
def givensNumerator (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![star a, star b; -b, a]

private theorem givensNumerator_gram (a b : ℂ) :
    (givensNumerator a b)ᴴ * givensNumerator a b =
      ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hstar : (givensNumerator a b)ᴴ = !![a, -star b; b, star a] := Matrix.ext fun
    | 0, 0 => star_star a
    | 0, 1 => star_neg b
    | 1, 0 => star_star b
    | 1, 1 => rfl
  have hsq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [hstar, givensNumerator, Matrix.mul_fin_two, Complex.ofReal_add, ← hsq, ← hsq]
  refine Matrix.ext fun
    | 0, 0 => ?_
    | 0, 1 => ?_
    | 1, 0 => ?_
    | 1, 1 => ?_
  · change a * star a + -star b * -b = (a * star a + b * star b) * 1
    ring
  · change a * star b + -star b * a = (a * star a + b * star b) * 0
    ring
  · change b * star a + star a * -b = (a * star a + b * star b) * 0
    ring
  · change b * star b + star a * a = (a * star a + b * star b) * 1
    ring

private theorem norm_givensNumerator (a b : ℂ) :
    ‖givensNumerator a b‖ = Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hn := l2_opNorm_conjTranspose_mul_self (givensNumerator a b)
  rw [givensNumerator_gram, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_one, mul_one] at hn
  have hsq := Real.sq_sqrt (show 0 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 by positivity)
  have := norm_nonneg (givensNumerator a b)
  have := Real.sqrt_nonneg (‖a‖ ^ 2 + ‖b‖ ^ 2)
  nlinarith

private theorem givensNumerator_sub (a b a' b' : ℂ) :
    givensNumerator a b - givensNumerator a' b' = givensNumerator (a-a') (b-b') :=
  Matrix.ext fun
    | 0, 0 => (star_sub a a').symm
    | 0, 1 => (star_sub b b').symm
    | 1, 0 => neg_sub_neg b b' |>.trans (neg_sub b b').symm
    | 1, 1 => rfl

/-- The complex Givens matrix used to eliminate the second coordinate of
a column. The numerator is divided by the Euclidean length of the pair. -/
noncomputable def givensPair (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (‖givensNumerator a b‖⁻¹ : ℝ) • givensNumerator a b


/-- Comparing two nonzero normalized vectors costs at most twice their
distance divided by the norm of the first vector. -/
theorem norm_normalized_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A B : E)
    (hA : 0 < ‖A‖) (hB : 0 < ‖B‖) :
    ‖(‖A‖⁻¹ : ℝ) • A - (‖B‖⁻¹ : ℝ) • B‖ ≤
      2 * ‖A - B‖ / ‖A‖ := by
  let r := ‖A‖
  let s := ‖B‖
  have hr : 0 < r := hA
  have hs : 0 < s := hB
  have hscalar : (r⁻¹ - s⁻¹) * s = r⁻¹ * (s - r) := by
    field_simp
  have hsplit : r⁻¹ • A - s⁻¹ • B =
      r⁻¹ • (A - B) + (r⁻¹ - s⁻¹) • B := by
    rw [smul_sub, sub_smul]
    abel
  have hsecond : ‖(r⁻¹ - s⁻¹) • B‖ = r⁻¹ * |s - r| := by
    rw [norm_smul, Real.norm_eq_abs]
    change |r⁻¹ - s⁻¹| * s = _
    calc
      _ = |(r⁻¹ - s⁻¹) * s| := by rw [abs_mul, abs_of_nonneg hs.le]
      _ = _ := by rw [hscalar, abs_mul, abs_of_nonneg (inv_nonneg.mpr hr.le)]
  have habs : |s - r| ≤ ‖A - B‖ := by
    rw [norm_sub_rev]
    exact abs_norm_sub_norm_le B A
  change ‖r⁻¹ • A - s⁻¹ • B‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ ‖r⁻¹ • (A - B)‖ + ‖(r⁻¹ - s⁻¹) • B‖ := norm_add_le _ _
    _ = r⁻¹ * ‖A - B‖ + r⁻¹ * |s - r| := by
      rw [hsecond, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    _ ≤ r⁻¹ * ‖A - B‖ + r⁻¹ * ‖A - B‖ := by gcongr
    _ = _ := by change _ = 2 * ‖A - B‖ / r; ring

/-- On a pair whose Euclidean length is bounded below, the complex Givens
matrix is Lipschitz in the two entries. This bound uses the entries rather
than their arguments, so it applies at an argument branch cut. -/
theorem norm_givensPair_sub_le (a b a' b' : ℂ)
    (h : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2) (h' : 0 < ‖a'‖ ^ 2 + ‖b'‖ ^ 2) :
    ‖givensPair a b - givensPair a' b'‖ ≤
      2 * Real.sqrt (‖a - a'‖ ^ 2 + ‖b - b'‖ ^ 2) /
        Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have ha : 0 < ‖givensNumerator a b‖ := by rw [norm_givensNumerator]; exact Real.sqrt_pos.mpr h
  have ha' : 0 < ‖givensNumerator a' b'‖ := by
    rw [norm_givensNumerator]
    exact Real.sqrt_pos.mpr h'
  simpa only [givensPair, givensNumerator_sub, norm_givensNumerator] using
    norm_normalized_sub_le (givensNumerator a b) (givensNumerator a' b') ha ha'

/-- Replacing a small entry by zero in a Givens step has error at most
twice its modulus divided by the modulus of the nonzero pivot. -/
theorem norm_givensPair_sub_givensPair_zero_le (a b : ℂ) (ha : a ≠ 0) :
    ‖givensPair a b - givensPair a 0‖ ≤ 2 * ‖b‖ / ‖a‖ := by
  have ha' := norm_pos_iff.mpr ha
  have hp := sq_pos_of_pos ha'
  have h₁ : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 := add_pos_of_pos_of_nonneg hp (sq_nonneg _)
  have h₂ : 0 < ‖a‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 := add_pos_of_pos_of_nonneg hp (sq_nonneg _)
  have hle : ‖a‖ ≤ Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    calc
      ‖a‖ = Real.sqrt (‖a‖ ^ 2) := (Real.sqrt_sq (norm_nonneg a)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  calc
    _ ≤ 2 * ‖b‖ / Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      simpa only [sub_self, sub_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        zero_add, Real.sqrt_sq (norm_nonneg b)] using norm_givensPair_sub_le a b a 0 h₁ h₂
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) ha' hle

/-- The Givens matrix of a nonzero pair is unitary. -/
theorem givensPair_mem_unitaryGroup (a b : ℂ) (h : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2) :
    givensPair a b ∈ unitaryGroup (Fin 2) ℂ := by
  let r := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr h
  have hsq : r ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := Real.sq_sqrt h.le
  rw [mem_unitaryGroup_iff']
  change (givensPair a b)ᴴ * givensPair a b = 1
  unfold givensPair
  rw [norm_givensNumerator]
  change ((r⁻¹ : ℝ) • givensNumerator a b)ᴴ * ((r⁻¹ : ℝ) • givensNumerator a b) = 1
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    givensNumerator_gram, ← hsq]
  have hc : ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (r ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  rw [hc, smul_smul]
  have hu : r⁻¹ * r⁻¹ * r ^ 2 = 1 := by field_simp
  rw [hu, one_smul]


/-- The two numerators in a Givens update share the length of the pivot pair
as their denominator. -/
theorem givensPair_mulVec_eq_div (a b x y : ℂ) :
    let r : ℂ := (Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) : ℝ)
    givensPair a b *ᵥ ![x, y] = ![(star a * x + star b * y) / r, (-b * x + a * y) / r] := by
  intro r
  have hN : givensNumerator a b *ᵥ ![x, y] = ![star a * x + star b * y, -b * x + a * y] := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    match i with
    | 0 | 1 => rfl
  have hr (z : ℂ) : (Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2))⁻¹ • z = z / r := by
    rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  rw [givensPair, norm_givensNumerator, Matrix.smul_mulVec, hN]
  exact funext fun
    | 0 => hr _
    | 1 => hr _

/-- A Givens step sends the pair to its nonnegative length in the pivot row
and zero in the eliminated row. -/
theorem givensPair_mulVec (a b : ℂ) (h : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2) :
    givensPair a b *ᵥ ![a, b] = ![(Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) : ℂ), 0] := by
  let r := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr h
  have hsq : r ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := Real.sq_sqrt h.le
  have hN : givensNumerator a b *ᵥ ![a, b] = ![((r ^ 2 : ℝ) : ℂ), 0] := by
    funext i
    fin_cases i <;>
      simp [givensNumerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsq,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
  rw [givensPair, norm_givensNumerator, Matrix.smul_mulVec, hN]
  change ((r⁻¹ : ℝ) • ![((r ^ 2 : ℝ) : ℂ), 0]) = ![(r : ℂ), 0]
  have hr' : r⁻¹ * r ^ 2 = r := by field_simp
  funext i
  fin_cases i
  · change ((r⁻¹ : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ) = (r : ℂ)
    rw [← Complex.ofReal_mul, hr']
  · simp


/-- Embedding two matrices on the same pair of basis vectors does not
increase the operator norm of their difference. -/
theorem norm_twoLevel_sub_le {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {p q : ρ} (hpq : p ≠ q) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖twoLevel p q X - twoLevel p q Y‖ ≤ ‖X - Y‖ := by
  let e : Fin 2 ↪ ρ := ⟨![p, q], by
    intro i j h
    match i, j, h with
    | 0, 0, _ | 1, 1, _ => rfl
    | 0, 1, h => exact absurd h hpq
    | 1, 0, h => exact absurd h.symm hpq⟩
  let J := basisInclusion e
  have he (x : ρ) : x ∈ Set.range e ↔ x = p ∨ x = q := by
    constructor
    · rintro ⟨i, rfl⟩
      match i with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hidx (i : Fin 2) : twoLevelIdx p (e i) = i :=
    match i with
    | 0 => twoLevelIdx_self p
    | 1 => twoLevelIdx_of_ne hpq
  have hentry (Z : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
      twoLevel p q Z (e i) (e j) = Z i j := by
    rw [twoLevel, of_apply, ite_eq_left ⟨(he _).mp ⟨i, rfl⟩, (he _).mp ⟨j, rfl⟩⟩, hidx, hidx]
  have hsub : twoLevel p q X - twoLevel p q Y = J * (X - Y) * Jᴴ := by
    ext x y
    by_cases hx : x ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hx
      by_cases hy : y ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hy
        rw [mul_conjTranspose_basisInclusion_apply_self, basisInclusion_mul_apply_self,
          Matrix.sub_apply, Matrix.sub_apply, hentry, hentry]
      · rw [mul_conjTranspose_basisInclusion_apply_of_notMem _ _ _ hy, Matrix.sub_apply,
          twoLevel_apply_of_not_mem_right _ _ (mt (he y).mpr hy),
          twoLevel_apply_of_not_mem_right _ _ (mt (he y).mpr hy), sub_self]
    · rw [Matrix.mul_assoc, basisInclusion_mul_apply_of_notMem _ _ hx, Matrix.sub_apply,
        twoLevel_apply_of_not_mem_left _ (mt (he x).mpr hx),
        twoLevel_apply_of_not_mem_left _ (mt (he x).mpr hx), sub_self]
  have hJ : ‖J‖ ≤ 1 := (basisInclusion_isIsometry e).l2_opNorm_le_one
  have hJ' : ‖Jᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact hJ
  rw [hsub]
  calc
    _ ≤ ‖J * (X - Y)‖ * ‖Jᴴ‖ := l2_opNorm_mul _ _
    _ ≤ ‖J * (X - Y)‖ := mul_le_of_le_one_right (norm_nonneg _) hJ'
    _ ≤ ‖J‖ * ‖X - Y‖ := l2_opNorm_mul _ _
    _ ≤ ‖X - Y‖ := mul_le_of_le_one_left (norm_nonneg _) hJ


/-- Apply the Givens matrix on two rows to eliminate the second row in the
specified column. -/
noncomputable def givensRowStep {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (p q k : ρ) (M : Matrix ρ ρ ℂ) : Matrix ρ ρ ℂ :=
  twoLevel p q (givensPair (M p k) (M q k)) * M

/-- A perturbation of a pivot pair reduces its length by at most the
length of the perturbation. -/
theorem givensPair_length_sub_le (a b a' b' : ℂ) :
    Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) - Real.sqrt (‖a'‖ ^ 2 + ‖b'‖ ^ 2) ≤
      Real.sqrt (‖a - a'‖ ^ 2 + ‖b - b'‖ ^ 2) := by
  simpa only [givensNumerator_sub, norm_givensNumerator] using
    norm_sub_norm_le (givensNumerator a b) (givensNumerator a' b')

/-- Two Givens updates using the same pivot rows and column obey a norm
estimate. If the exact pair has length at least `s` and the input error is
at most `s/4`, the approximate rotation is also defined by a nonzero pair.
The update enlarges the input error by at most `1 + 4 * ‖M‖ / s`. -/
theorem norm_givensRowStep_sub_le {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (M N : Matrix ρ ρ ℂ) {p q k : ρ} (hpq : p ≠ q) {s : ℝ} (hs : 0 < s)
    (hM : s ≤ Real.sqrt (‖M p k‖ ^ 2 + ‖M q k‖ ^ 2))
    (hnear : ‖N - M‖ ≤ s / 4) :
    ‖givensRowStep p q k N - givensRowStep p q k M‖ ≤
      (1 + 4 * ‖M‖ / s) * ‖N - M‖ := by
  let A := givensNumerator (M p k) (M q k)
  let B := givensNumerator (N p k) (N q k)
  let U := twoLevel p q (givensPair (M p k) (M q k))
  let V := twoLevel p q (givensPair (N p k) (N q k))
  have hsA : s ≤ ‖A‖ := by simpa only [A, norm_givensNumerator] using hM
  have hpair : ‖A - B‖ ≤ 2 * ‖N - M‖ := by
    dsimp [A, B]
    rw [givensNumerator_sub, norm_givensNumerator]
    have h₁ : ‖M p k - N p k‖ ≤ ‖N - M‖ := by
      rw [norm_sub_rev N M]
      exact norm_apply_le_l2_opNorm (M - N) p k
    have h₂ : ‖M q k - N q k‖ ≤ ‖N - M‖ := by
      rw [norm_sub_rev N M]
      exact norm_apply_le_l2_opNorm (M - N) q k
    refine (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    calc
      _ ≤ ‖N - M‖ ^ 2 + ‖N - M‖ ^ 2 :=
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ _)
          (pow_le_pow_left₀ (norm_nonneg _) h₂ _)
      _ ≤ _ := by nlinarith only
  have hNnorm : 0 < ‖B‖ := by linarith [norm_sub_norm_le A B]
  have hN : 0 < ‖N p k‖ ^ 2 + ‖N q k‖ ^ 2 := by
    dsimp [B] at hNnorm
    rw [norm_givensNumerator] at hNnorm
    exact Real.sqrt_pos.mp hNnorm
  have hViso : V.IsIsometry := mem_unitaryGroup_iff'.mp
    (twoLevel_mem_unitary hpq (givensPair_mem_unitaryGroup _ _ hN))
  have hV : ‖V‖ ≤ 1 := hViso.l2_opNorm_le_one
  have hVU : ‖V - U‖ ≤ 4 * ‖N - M‖ / s := by
    have hnorm := norm_normalized_sub_le A B (hs.trans_le hsA) hNnorm
    rw [norm_sub_rev]
    refine (norm_twoLevel_sub_le hpq _ _).trans (hnorm.trans ?_)
    apply (div_le_div_iff₀ (hs.trans_le hsA) hs).mpr
    calc
      2 * ‖A - B‖ * s ≤ 4 * ‖N - M‖ * s :=
        mul_le_mul_of_nonneg_right (by linarith) hs.le
      _ ≤ 4 * ‖N - M‖ * ‖A‖ := by gcongr
  change ‖V * N - U * M‖ ≤ _
  have hsplit : V * N - U * M = V * (N - M) + (V - U) * M := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hsplit]
  calc
    _ ≤ ‖V * (N - M)‖ + ‖(V - U) * M‖ := norm_add_le _ _
    _ ≤ ‖V‖ * ‖N - M‖ + ‖V - U‖ * ‖M‖ :=
      add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _)
    _ ≤ 1 * ‖N - M‖ + (4 * ‖N - M‖ / s) * ‖M‖ := by gcongr
    _ = _ := by ring


/-- Uniform error propagation through a prescribed sequence of Givens
updates. Exact and approximate elimination use the same pairs of rows and
columns. The exact pair lengths are bounded below by `s`; the initial
error and the error committed by each arithmetic update are at most `u`.
If the resulting bound at the last step is at most `s/4`, all the
approximate pairs are nonzero where a rotation is used. -/
theorem norm_approximateGivens_sub_le {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (X Y : ℕ → Matrix ρ ρ ℂ) (p q k : ℕ → ρ) (N : ℕ)
    {s M u : ℝ} (hs : 0 < s) (hM : 0 ≤ M) (hu : 0 ≤ u)
    (h₀ : ‖Y 0 - X 0‖ ≤ u)
    (hrows : ∀ i < N, p i ≠ q i)
    (hpiv : ∀ i < N, s ≤ Real.sqrt (‖X i (p i) (k i)‖ ^ 2 + ‖X i (q i) (k i)‖ ^ 2))
    (hX : ∀ i < N, ‖X i‖ ≤ M)
    (hexact : ∀ i < N, X (i + 1) = givensRowStep (p i) (q i) (k i) (X i))
    (hround : ∀ i < N, ‖Y (i + 1) - givensRowStep (p i) (q i) (k i) (Y i)‖ ≤ u) :
    let C := 2 + 4 * M / s
    C ^ N * u ≤ s / 4 → ∀ i ≤ N, ‖Y i - X i‖ ≤ C ^ i * u := by
  intro C hsmall i hi
  have hC : 1 ≤ C := by
    have := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hM) hs.le
    dsimp [C]
    linarith
  induction i with
  | zero => simpa only [pow_zero, one_mul] using h₀
  | succ i ih =>
    have hiN : i < N := hi
    have hbound := ih (Nat.le_of_lt hiN)
    have hnear : ‖Y i - X i‖ ≤ s / 4 :=
      hbound.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hiN.le) hu).trans hsmall)
    have hstep := norm_givensRowStep_sub_le (X i) (Y i) (hrows i hiN) hs (hpiv i hiN) hnear
    have hscale : 1 + 4 * ‖X i‖ / s ≤ C - 1 := by
      have h := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hX i hiN) (by norm_num : (0 : ℝ) ≤ 4)) hs.le
      dsimp [C]
      linarith
    have hsplit : Y (i + 1) - X (i + 1) =
        (Y (i + 1) - givensRowStep (p i) (q i) (k i) (Y i)) +
        (givensRowStep (p i) (q i) (k i) (Y i) -
          givensRowStep (p i) (q i) (k i) (X i)) := by
      rw [hexact i hiN]
      abel
    rw [hsplit]
    calc
      _ ≤ u + (1 + 4 * ‖X i‖ / s) * ‖Y i - X i‖ :=
        (norm_add_le _ _).trans (add_le_add (hround i hiN) hstep)
      _ ≤ u + (C - 1) * (C ^ i * u) := by gcongr
      _ ≤ C ^ i * u + (C - 1) * (C ^ i * u) := by
        have hunit : u ≤ C ^ i * u := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hC : 1 ≤ C ^ i) hu
        exact add_le_add hunit le_rfl
      _ = C ^ (i + 1) * u := by rw [pow_succ]; ring

private theorem sqrt_one_add_norm_div_sq (a b : ℂ) (ha : a ≠ 0) :
    Real.sqrt (1 + (‖b‖ / ‖a‖) ^ 2) = Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) / ‖a‖ := by
  have ha' := norm_pos_iff.mpr ha
  have hid : 1 + (‖b‖ / ‖a‖) ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) / ‖a‖ ^ 2 := by
    field_simp
  rw [hid, Real.sqrt_div (by positivity), Real.sqrt_sq ha'.le]

/-- The unit complex number of a real angle. -/
noncomputable def phaseOfAngle (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

@[simp] theorem phaseOfAngle_zero : phaseOfAngle 0 = 1 := by simp [phaseOfAngle]

theorem phaseOfAngle_add (u v : ℝ) : phaseOfAngle (u + v) = phaseOfAngle u * phaseOfAngle v := by
  simp only [phaseOfAngle, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem norm_phaseOfAngle (θ : ℝ) : ‖phaseOfAngle θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

/-- A real angle error bounds the chord distance between the unit
complex phases, uniformly across the choice of angle representative. -/
theorem norm_phaseOfAngle_sub_le (u v : ℝ) :
    ‖phaseOfAngle u - phaseOfAngle v‖ ≤ ‖u - v‖ := by
  have h : phaseOfAngle u - phaseOfAngle v =
      (phaseOfAngle (u - v) - 1) * phaseOfAngle v := by
    rw [sub_mul, one_mul, ← phaseOfAngle_add, sub_add_cancel]
  rw [h, norm_mul, norm_phaseOfAngle, mul_one]
  simpa only [phaseOfAngle, mul_comm] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := u - v)

private theorem phaseOfAngle_star (θ : ℝ) : star (phaseOfAngle θ) = phaseOfAngle (-θ) := by
  simp [phaseOfAngle, ← Complex.exp_conj, mul_neg, neg_mul]

/-- The diagonal, real, diagonal product constructed from the two
entry phases and the mixing angle. As a product of rotations and phases,
this matrix is exactly unitary for every choice of angles. -/
noncomputable def givensEuler (α β θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagTwo (phaseOfAngle (-(α + β) / 2)) *
    rotTwo (phaseOfAngle (-θ)) *
    diagTwo (phaseOfAngle (-(α - β) / 2))

/-- The three-factor realization gives an exact unitary even at
rounded angle values. -/
theorem givensEuler_mem_unitaryGroup (α β θ : ℝ) :
    givensEuler α β θ ∈ unitaryGroup (Fin 2) ℂ :=
  mul_mem (mul_mem (diagTwo_mem_unitary (norm_phaseOfAngle _))
    (rotTwo_mem_unitary (norm_phaseOfAngle _))) (diagTwo_mem_unitary (norm_phaseOfAngle _))

private theorem givensEuler_eq_givensNumerator (α β θ : ℝ) :
    givensEuler α β θ =
      givensNumerator ((Real.cos θ : ℂ) * phaseOfAngle α) ((Real.sin θ : ℂ) * phaseOfAngle β) := by
  let u := -(α + β) / 2
  let v := -(α - β) / 2
  have hre : (phaseOfAngle (-θ)).re = Real.cos θ := by
    rw [phaseOfAngle, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re]
  have him : (phaseOfAngle (-θ)).im = -Real.sin θ := by
    rw [phaseOfAngle, Complex.exp_mul_I]
    simp [Complex.sin_ofReal_re]
  have h11 : u + v = -α := by dsimp [u, v]; ring
  have h12 : u + -v = -β := by dsimp [u, v]; ring
  have h21 : -u + v = β := by dsimp [u, v]; ring
  have h22 : -u + -v = α := by dsimp [u, v]; ring
  have entry (s t r : ℝ) :
      phaseOfAngle s * (r : ℂ) * phaseOfAngle t = (r : ℂ) * phaseOfAngle (s + t) := by
    rw [phaseOfAngle_add]
    ring
  change diagTwo (phaseOfAngle u) * rotTwo (phaseOfAngle (-θ)) * diagTwo (phaseOfAngle v) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, givensNumerator, diagTwo, rotTwo,
      of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, hre, him, Complex.ofReal_neg, phaseOfAngle_star,
      mul_neg, neg_mul, zero_mul, mul_zero, zero_add, add_zero, neg_neg, neg_inj,
      star_mul', RCLike.star_def, Complex.conj_ofReal]
  · rw [entry, h11]
  · rw [entry, h12]
  · rw [entry, h21]
  · rw [entry, h22]

private theorem norm_real_mul_phase_sub_le {r s u v : ℝ} (hs : ‖s‖ ≤ 1) :
    ‖(r : ℂ) * phaseOfAngle u - (s : ℂ) * phaseOfAngle v‖ ≤ ‖r - s‖ + ‖u - v‖ := by
  have hsplit : (r : ℂ) * phaseOfAngle u - (s : ℂ) * phaseOfAngle v =
      (↑(r - s) : ℂ) * phaseOfAngle u + (s : ℂ) * (phaseOfAngle u - phaseOfAngle v) := by
    push_cast
    ring
  rw [hsplit]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, norm_mul, norm_phaseOfAngle, mul_one, Complex.norm_real, Complex.norm_real]
      exact add_le_add le_rfl
        ((mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans
          (by rw [one_mul]; exact norm_phaseOfAngle_sub_le u v))

/-- Changing the three angles changes the resulting unitary by at
most the sum of the two phase-angle errors and twice the mixing-angle
error. The bound holds for all real angle representatives. -/
theorem norm_givensEuler_sub_le (α β θ α' β' θ' : ℝ) :
    ‖givensEuler α' β' θ' - givensEuler α β θ‖ ≤
      ‖α' - α‖ + ‖β' - β‖ + 2 * ‖θ' - θ‖ := by
  have ha :
      ‖(Real.cos θ' : ℂ) * phaseOfAngle α' - (Real.cos θ : ℂ) * phaseOfAngle α‖ ≤
        ‖θ' - θ‖ + ‖α' - α‖ :=
    (norm_real_mul_phase_sub_le (by
      simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one θ)).trans
      (add_le_add (by simpa only [Real.norm_eq_abs] using Real.abs_cos_sub_cos_le θ' θ) le_rfl)
  have hb :
      ‖(Real.sin θ' : ℂ) * phaseOfAngle β' - (Real.sin θ : ℂ) * phaseOfAngle β‖ ≤
        ‖θ' - θ‖ + ‖β' - β‖ :=
    (norm_real_mul_phase_sub_le (by
      simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one θ)).trans
      (add_le_add (by simpa only [Real.norm_eq_abs] using Real.abs_sin_sub_sin_le θ' θ) le_rfl)
  rw [givensEuler_eq_givensNumerator, givensEuler_eq_givensNumerator, givensNumerator_sub,
    norm_givensNumerator]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  have h1 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  linarith [mul_nonneg (show 0 ≤ ‖θ' - θ‖ + ‖α' - α‖ by positivity)
    (show 0 ≤ ‖θ' - θ‖ + ‖β' - β‖ by positivity)]

/-- The diagonal, rotation, diagonal expression of a Givens step for
any angles giving the phases of its two entries. The eliminated entry
may vanish. Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem givensPair_eq_phase_rotation_phase_of_phase (a b : ℂ) (ha : a ≠ 0) (α β : ℝ)
    (hα : (‖a‖ : ℂ) * phaseOfAngle α = a) (hβ : (‖b‖ : ℂ) * phaseOfAngle β = b) :
    let θ := Real.arctan (‖b‖ / ‖a‖)
    givensPair a b =
      diagTwo (phaseOfAngle (-(α + β) / 2)) *
      rotTwo (phaseOfAngle (-θ)) *
      diagTwo (phaseOfAngle (-(α - β) / 2)) := by
  let r := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
  let θ := Real.arctan (‖b‖ / ‖a‖)
  have hcos : Real.cos θ = ‖a‖ / r := by
    rw [show θ = Real.arctan (‖b‖ / ‖a‖) from rfl, Real.cos_arctan,
      sqrt_one_add_norm_div_sq a b ha, one_div_div]
  have hsin : Real.sin θ = ‖b‖ / r := by
    rw [show θ = Real.arctan (‖b‖ / ‖a‖) from rfl, Real.sin_arctan,
      sqrt_one_add_norm_div_sq a b ha, div_div_div_cancel_right₀ (norm_pos_iff.mpr ha).ne']
  have hfirst : (Real.cos θ : ℂ) * phaseOfAngle α = (↑(r⁻¹) : ℂ) * a := by
    rw [hcos, Complex.ofReal_div, Complex.ofReal_inv, div_eq_mul_inv]
    calc
      _ = (r : ℂ)⁻¹ * (↑‖a‖ * phaseOfAngle α) := by ring
      _ = _ := congrArg ((r : ℂ)⁻¹ * ·) hα
  have hsecond : (Real.sin θ : ℂ) * phaseOfAngle β = (↑(r⁻¹) : ℂ) * b := by
    rw [hsin, Complex.ofReal_div, Complex.ofReal_inv, div_eq_mul_inv]
    calc
      _ = (r : ℂ)⁻¹ * (↑‖b‖ * phaseOfAngle β) := by ring
      _ = _ := congrArg ((r : ℂ)⁻¹ * ·) hβ
  change givensPair a b = givensEuler α β θ
  rw [givensEuler_eq_givensNumerator, hfirst, hsecond, givensPair, norm_givensNumerator]
  change ((r⁻¹ : ℝ) • givensNumerator a b) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [givensNumerator, star_mul', Complex.conj_ofReal]

/-- The diagonal, rotation, diagonal expression of the source Givens step.
The pivot entry is nonzero and the eliminated entry may vanish.
Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem givensPair_eq_phase_rotation_phase (a b : ℂ) (ha : a ≠ 0) :
    let α := a.arg
    let β := b.arg
    let θ := Real.arctan (‖b‖ / ‖a‖)
    givensPair a b =
      diagTwo (phaseOfAngle (-(α + β) / 2)) *
      rotTwo (phaseOfAngle (-θ)) *
      diagTwo (phaseOfAngle (-(α - β) / 2)) := by
  exact givensPair_eq_phase_rotation_phase_of_phase a b ha a.arg b.arg
    (Complex.norm_mul_exp_arg_mul_I a) (Complex.norm_mul_exp_arg_mul_I b)


/-- The synthesized Givens matrix is close to the exact elimination
matrix if the computed angles are close to phase representatives and
the true mixing angle. -/
theorem norm_givensEuler_sub_givensPair_le (a b : ℂ) (ha : a ≠ 0)
    (α β α' β' θ' : ℝ) (hα : (‖a‖ : ℂ) * phaseOfAngle α = a)
    (hβ : (‖b‖ : ℂ) * phaseOfAngle β = b) :
    ‖givensEuler α' β' θ' - givensPair a b‖ ≤
      ‖α' - α‖ + ‖β' - β‖ + 2 * ‖θ' - Real.arctan (‖b‖ / ‖a‖)‖ := by
  rw [givensPair_eq_phase_rotation_phase_of_phase a b ha α β hα hβ]
  exact norm_givensEuler_sub_le α β (Real.arctan (‖b‖ / ‖a‖)) α' β' θ'

end MPUCircuit
