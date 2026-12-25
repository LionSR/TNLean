/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ChebyshevAGSP.SequentialApproximation
public import TNLean.MPS.AreaLaw.ChebyshevAGSP.OptimizedTailParameters
public import QICLean.Spectral.Eigenvalue.KyFanNorm
import TNLean.MPS.AreaLaw.ChebyshevAGSP.SharpPerCutApproximation
import TNLean.MPS.AreaLaw.ChebyshevAGSP.SequenceEntropyParameters
import TNLean.MPS.AreaLaw.ChebyshevAGSP.CenteredWindow
import TNLean.MPS.AreaLaw.ChebyshevAGSP.OptimizedRankBound
import Mathlib.Analysis.Complex.ExponentialBounds
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Sharp AKLV matrix product approximation by sequential truncation

The physical accuracy-dependent windows give a Schmidt-tail estimate at
every cut. Their uniform fourth-root logarithmic rank bound passes to the
actual normalized ordered product of leading regional spectral projections.
Only the general sequential truncation and normalization inequalities are
used for the final passage to a matrix product state.

Source: AKLV, arXiv:1301.1162v1, lines 1503--1517. The actual first excited
energy is specified in the physical data. No window-fit, upper-gap,
local-dimension, filter-rank or parameter-feasibility hypothesis is added.
The local support and normalization corrections are recorded in
`docs/paper-gaps/aklv13_two_block_robustness.tex`.

**Scope restriction (actual first excited energy):** The positive projector
lower bound is also required to be an actual first excitation (retaining
logarithms of the inverse gap in the entropy bound). The theorem is not
asserted for an arbitrary lower bound without choosing an actual gap. The
local support and normalization conventions are recorded in
`docs/paper-gaps/aklv13_two_block_robustness.tex`. Applies to
`exists_aklv_sharp_physical_sequential_mps_approximation`,
`exists_aklv_fixed_gap_physical_sequential_mps_approximation`, and
`exists_aklv_physical_entropy_bound` (the scalar certificate bounds
`aklv_certificate_log_rank_gt`, `aklv_certificate_not_uniform_log_cube`, and
`aklv_regionEntropy_le_short_side` do not require an actual first excitation).
-/

@[expose] public section

section SharpMPSApproximation

open ManyBody (interval)

open Matrix
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw

/-- The logarithmic accuracy scale used by sequential truncation, written in
terms of the chain length and final norm accuracy. -/
theorem aklvAccuracyLog_sequential {L : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    aklvAccuracyLog (epsilon ^ 2 / (16 * ((L : ℝ) + 1))) =
      Real.log (2048 * ((L : ℝ) + 1) / epsilon ^ 2) := by
  unfold aklvAccuracyLog
  congr 1
  field_simp
  ring

/-- Actual uniform Schmidt tails and their normalized sequential matrix product
approximation, with both the fourth-root and LVV-form logarithmic rank bounds
of the AKLV accuracy-dependent window construction. The universal constants are chosen
before the physical chain, gap and requested accuracy. -/
theorem exists_aklv_sharp_physical_sequential_mps_approximation :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧
      ∀ (L q : ℕ)
        (Φ : ManyBody.BondInteraction L q)
        (mu g : ℝ) (Ω : EuclideanSpace ℂ (Fin L → Fin q)),
      (∀ j, 0 ≤ Φ.term j) → (∀ j, Φ.term j ≤ 1) → ‖Ω‖ = 1 →
      Φ.hamiltonian *ᵥ WithLp.ofLp Ω = (mu : ℂ) • WithLp.ofLp Ω →
      (Φ.hamiltonian - (mu : ℂ) • 1 - (g : ℂ) •
        (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef →
      0 < g → mu + g ∈ spectrum ℝ Φ.hamiltonian →
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ 1 →
      let rho := epsilon ^ 2 / (16 * ((L : ℝ) + 1))
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      let z := aklvAccuracyLog rho
      let s0 : ℕ := ⌈A * u ^ 2 / g⌉₊
      let D := aklvAccuracyRankBound q s0 g rho
      Real.log (D : ℝ) ≤
        C * (u ^ 3 / g + Real.sqrt (Real.sqrt (z ^ 3 / g)) * (u + Real.log (z + 1))) ∧
      Real.log (D : ℝ) ≤ 11 * C * (u ^ 3 / g) * z ∧
      Real.log (D : ℝ) ≤ 11 * C * (u ^ 3 / g) *
        Real.log (2048 * ((L : ℝ) + 1) / epsilon ^ 2) ∧
      (∀ k : ℕ, k ≤ L →
        1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
          (interval L 0 k) Ω).kyFanNorm D ≤ rho) ∧
      aklvSpectralTruncation Ω D ≠ 0 ∧
      ‖aklvNormalizedSpectralTruncation Ω D‖ = 1 ∧
      IsOpenMPS L q D (fun x ↦ aklvNormalizedSpectralTruncation Ω D x) ∧
      ‖aklvNormalizedSpectralTruncation Ω D - Ω‖ ≤ epsilon := by
  obtain ⟨A, C, hA, hC, hphysical⟩ := exists_aklv_sharp_physical_per_cut_approximation
  refine ⟨A, C, hA, hC, ?_⟩
  intro L q Φ mu g Ω h0 h1 hΩ hground hgap hg hexcited epsilon hepsilon hepsilon1
    rho u z s0 D
  have hrho : 0 < rho := by dsimp [rho]; positivity
  have hrho1 : rho ≤ 1 := by
    dsimp only [rho]
    apply (div_le_iff₀ (by positivity : 0 < 16 * ((L : ℝ) + 1))).2
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    nlinarith only [hepsilon, hepsilon1]
  obtain ⟨_hq, _hg1, hlog, hlogLVV, hcut⟩ :=
    hphysical L q Φ mu g Ω h0 h1 hΩ hground hgap hg hexcited rho hrho hrho1
  have hlogExplicit : Real.log (D : ℝ) ≤ 11 * C * (u ^ 3 / g) *
      Real.log (2048 * ((L : ℝ) + 1) / epsilon ^ 2) := by
    rw [← aklvAccuracyLog_sequential hepsilon]
    exact hlogLVV
  have htail (k : ℕ) (hk : k ≤ L) :
      1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
        (interval L 0 k) Ω).kyFanNorm D ≤ rho := by
    obtain ⟨y, hy, herror, _hoverlap, hrank, _hactual⟩ := hcut k hk
    exact one_sub_kyFanNorm_le_of_unit_cut_rank_approximation Ω y hΩ hy herror hrank
  refine ⟨hlog, hlogLVV, hlogExplicit, htail, ?_⟩
  exact aklvNormalizedSpectralTruncation_spec Ω hΩ hepsilon hepsilon1 fun k hk ↦
    htail k (Finset.mem_Ico.mp hk).2.le

/-- On a fixed-gap interval, the actual sequentially truncated matrix product
state has the cubic local-dimension dependence printed in the AKLV estimate.

Source: AKLV, arXiv:1301.1162v1, lines 1503--1517, restricted to a fixed
positive lower bound for the gap. -/
theorem exists_aklv_fixed_gap_physical_sequential_mps_approximation :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧
      ∀ (g₀ : ℝ), 0 < g₀ →
      ∀ (L q : ℕ)
        (Φ : ManyBody.BondInteraction L q)
        (mu g : ℝ) (Ω : EuclideanSpace ℂ (Fin L → Fin q)),
      (∀ j, 0 ≤ Φ.term j) → (∀ j, Φ.term j ≤ 1) → ‖Ω‖ = 1 →
      Φ.hamiltonian *ᵥ WithLp.ofLp Ω = (mu : ℂ) • WithLp.ofLp Ω →
      (Φ.hamiltonian - (mu : ℂ) • 1 - (g : ℂ) •
        (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef →
      g₀ ≤ g → mu + g ∈ spectrum ℝ Φ.hamiltonian →
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ 1 →
      let rho := epsilon ^ 2 / (16 * ((L : ℝ) + 1))
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      let z := aklvAccuracyLog rho
      let s0 : ℕ := ⌈A * u ^ 2 / g⌉₊
      let D := aklvAccuracyRankBound q s0 g rho
      let C₀ := ((1 + 1 / Real.log 2) * (1 + Real.log (1 / g₀))) ^ 3
      Real.log (D : ℝ) ≤ 11 * C * C₀ * Real.log (q : ℝ) ^ 3 / g * z ∧
      aklvSpectralTruncation Ω D ≠ 0 ∧
      ‖aklvNormalizedSpectralTruncation Ω D‖ = 1 ∧
      IsOpenMPS L q D (fun x ↦ aklvNormalizedSpectralTruncation Ω D x) ∧
      ‖aklvNormalizedSpectralTruncation Ω D - Ω‖ ≤ epsilon := by
  obtain ⟨A, C, hA, hC, hsequential⟩ :=
    exists_aklv_sharp_physical_sequential_mps_approximation
  refine ⟨A, C, hA, hC, ?_⟩
  intro g₀ hg₀ L q Φ mu g Ω h0 h1 hΩ hground hgap hg₀g hexcited
    epsilon hepsilon hepsilon1 rho u z s0 D C₀
  have hg : 0 < g := hg₀.trans_le hg₀g
  obtain ⟨_hfourth, hlog, _hexplicit, _htail, hnonzero, hnorm, hmps, herror⟩ :=
    hsequential L q Φ mu g Ω h0 h1 hΩ hground hgap hg hexcited
      epsilon hepsilon hepsilon1
  obtain ⟨_hL, hq, hg1⟩ :=
    aklv_chain_dimension_and_gap_bounds Φ h0 h1 mu g Ω hΩ hground hgap hg hexcited
  have hcubic := aklv_cubic_cost_of_fixed_gap hg₀ hg₀g hg1 q hq
  change u ^ 3 / g ≤ C₀ * Real.log (q : ℝ) ^ 3 / g at hcubic
  have hz : 0 ≤ z := by
    dsimp only [z]
    exact (aklvAccuracyLog_bounds (by dsimp only [rho]; positivity) (by
      dsimp only [rho]
      apply (div_le_iff₀ (by positivity : 0 < 16 * ((L : ℝ) + 1))).2
      have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      nlinarith only [hepsilon, hepsilon1])).1.trans' (by norm_num)
  have hcoef : 0 ≤ 11 * C := by positivity
  with_reducible_and_instances refine ⟨hlog.trans ?_, hnonzero, hnorm, hmps, herror⟩
  calc
    11 * C * (u ^ 3 / g) * z ≤ 11 * C * (C₀ * Real.log (q : ℝ) ^ 3 / g) * z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcubic hcoef) hz
    _ = 11 * C * C₀ * Real.log (q : ℝ) ^ 3 / g * z := by ring

end TNLean.MPS.AreaLaw

end SharpMPSApproximation

section CertificateRateLowerBound

/-!
## The inverse-gap logarithm is forced by the AKLV certificates

The entropy bound of Arad, Kitaev, Landau and Vazirani passes through one
favorable pair: a polynomial filter of degree `ℓ` whose operator Schmidt rank
`D` and squared perpendicular shrinking factor `Δ` satisfy `D Δ ≤ 1/2`. The
rank lemma bounds `D` by `(q(ℓ + 1))^(c(⌊ℓ/s⌋ + ⌊√ℓ⌋ + 1))` and the Chebyshev
estimate bounds `Δ` by `4 exp(-4ℓ√(γ/w))`, where `s` is the window width,
`w ≥ s` is the spectral ceiling of the clipped Hamiltonian and `γ ≤ g` is the
gap used in the Chebyshev estimate.

This file proves that whenever these two certificates multiply to at most one,
the rank certificate satisfies
`log D > c³ (log q + 2 log(1/g))³ / (16 g)`. No choice of `ℓ`, `s`, clipping
height or gap parameter avoids it. With `c ≥ 4`, the certificate route therefore
cannot give the printed rate `O(log³ q / g)`: at fixed `q`, the forced
`log(1/g)³ / g` is not a bounded multiple of `log³ q / g`.
`aklv_certificate_not_uniform_log_cube` states this. The integrated upper bound
`C (1 + log q + log(1/g))³ / g` is optimal for the route up to the universal
constant. The statement concerns the two upper-bound certificates only. It
gives no lower bound for the actual operator Schmidt rank, and it does not
refute the printed entropy theorem.

Source: AKLV, arXiv:1301.1162v1, `1dfrustrated34.tex`, Lemma 4.2 (line 590),
proof of Theorem `t:ent` (lines 827–846), Lemma `l:5` (lines 1003–1052).

**Local fix (rate):** The printed `O(log³ d / ε)` drops the factor
`log(s² + s)` at lines 840–843; this file shows that the factor cannot be
removed within the source's certificates. Recorded in
`docs/paper-gaps/aklv13_entropy_inverse_gap_logarithm.tex`.
-/

open Real

namespace TNLean.MPS.AreaLaw

/-- The real-variable core of `aklv_certificate_log_rank_gt`. Here `N` is the
exponent count, `Lg` the logarithm of the rank base, `X` the Chebyshev exponent
and `M = c N Lg` the logarithm of the rank certificate. -/
private lemma aklv_certificate_core {c N Lg ell s g X : ℝ}
    (hc : 4 ≤ c) (hL : 1 ≤ Lg) (hell : 1 ≤ ell) (hs : 0 < s) (hg : 0 < g) (hN : 0 < N)
    (hdiv : ell < s * N) (hsq : ell < N ^ 2) (hM : c * N * Lg < X)
    (hX2 : X ^ 2 ≤ 16 * ell ^ 2 * (g / s)) :
    c ^ 3 * Lg ^ 3 / (16 * g) < c * N * Lg ∧ 1 / g ^ 2 ≤ ell + 1 := by
  have hc0 : 0 < c := by linarith only [hc]
  have hL0 : 0 < Lg := by linarith only [hL]
  have hM0 : 0 < c * N * Lg := by positivity
  have hell0 : 0 < ell := by linarith only [hell]
  have hsq' : (c * N * Lg) ^ 2 < X ^ 2 := by nlinarith only [hM, hM0]
  -- `(c N Lg)² s < 16 ℓ² g`.
  have hA0 : (c * N * Lg) ^ 2 * s < 16 * ell ^ 2 * g := by
    have h' : 16 * ell ^ 2 * (g / s) * s = 16 * ell ^ 2 * g := by field_simp
    have := mul_lt_mul_of_pos_right (lt_of_lt_of_le hsq' hX2) hs
    linarith only [h', this]
  -- `c² N Lg² < 16 g ℓ`.
  have hA : c ^ 2 * N * Lg ^ 2 < 16 * g * ell := by
    have hl2 : ell ^ 2 < ell * (s * N) := by
        linarith only [hell, hdiv, mul_nonneg (sub_nonneg.2 hell) (sub_pos.2 hdiv).le]
    have h2 : (c ^ 2 * N * Lg ^ 2) * (s * N) < (16 * g * ell) * (s * N) := by
      have : 16 * ell ^ 2 * g < 16 * g * (ell * (s * N)) := by nlinarith only [hg, hl2]
      linarith only [hA0, this]
    exact lt_of_mul_lt_mul_right h2 (by positivity)
  -- `c² Lg² < 16 g N`.
  have hB : c ^ 2 * Lg ^ 2 < 16 * g * N := by
    have h1 : (c ^ 2 * Lg ^ 2) * N < (16 * g * N) * N := by
      have : 16 * g * ell < 16 * g * N ^ 2 := by nlinarith only [hg, hsq]
      linarith only [hA, this]
    exact lt_of_mul_lt_mul_right h1 hN.le
  refine ⟨?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    have hcL : 0 < c * Lg := by positivity
    have := mul_lt_mul_of_pos_left hB hcL
    linarith only [this]
  · have h4 : 4 ≤ c * Lg := by nlinarith only [hc, hL]
    have hc4 : 256 ≤ (c * Lg) ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) h4 4
      norm_num at this
      exact this
    have hlow : (c * Lg) ^ 4 < 256 * g ^ 2 * ell := by
      have h1 := mul_lt_mul_of_pos_left hB (by positivity : 0 < c ^ 2 * Lg ^ 2)
      have h2 := mul_lt_mul_of_pos_left hA (by positivity : 0 < 16 * g)
      linarith only [h1, h2]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hc4, hlow]

/-- A favorable pair of AKLV certificates forces a cubic inverse-gap
logarithm in the logarithm of the rank certificate. Here the rank certificate
is `(q(ℓ + 1))^(c(⌊ℓ/s⌋ + ⌊√ℓ⌋ + 1))`, as in Lemma 4.2 of AKLV,
arXiv:1301.1162v1 (line 590, with the corrected count of
https://sirui-lu.com/QICLean/paper-gaps/aklv13_interpolation_and_word_count.pdf),
and the squared shrinking certificate is `4 exp(-4ℓ√(γ/w))`, as in Lemma 4.1
(lines 530–583) at gap `γ ≤ g` and ceiling `w ≥ s`. The proof of Theorem `t:ent`
(lines 827–846) needs such a favorable pair. -/
theorem aklv_certificate_log_rank_gt {q ell s c : ℕ} {g γ w : ℝ}
    (hq : 2 ≤ q) (hs : 0 < s) (hc : 4 ≤ c) (hg : 0 < g) (hγ : 0 ≤ γ)
    (hγg : γ ≤ g) (hsw : (s : ℝ) ≤ w)
    (hfav : (((q * (ell + 1)) ^ (c * (ell / s + Nat.sqrt ell + 1)) : ℕ) : ℝ) *
      (4 * exp (-(4 * (ell : ℝ) * sqrt (γ / w)))) ≤ 1) :
    (c : ℝ) ^ 3 * (log q + 2 * log (1 / g)) ^ 3 / (16 * g) <
      log (((q * (ell + 1)) ^ (c * (ell / s + Nat.sqrt ell + 1)) : ℕ) : ℝ) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ell / s + Nat.sqrt ell + 1 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 4 * (ell : ℝ) * sqrt (γ / w) := ⟨_, rfl⟩
  rw [← hN] at hfav ⊢
  rw [← hX] at hfav
  have hq1 : 1 ≤ q := by omega
  have hBpos : 0 < q * (ell + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have hDpos : (0 : ℝ) < (((q * (ell + 1)) ^ (c * N) : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos hBpos
  have hlogD : log ((((q * (ell + 1)) ^ (c * N) : ℕ) : ℝ)) =
      (c : ℝ) * N * log ((q : ℝ) * ((ell : ℝ) + 1)) := by
    rw [Nat.cast_pow, log_pow]; push_cast; ring
  -- The favorable product gives `log D < X`.
  have hDlt : (((q * (ell + 1)) ^ (c * N) : ℕ) : ℝ) < exp X := by
    have hexp : exp (-X) * exp X = 1 := by rw [← exp_add]; simp
    nlinarith only [exp_pos (-X), exp_pos X, hfav, hDpos, hexp]
  have hMlt := (log_lt_iff_lt_exp hDpos).mpr hDlt
  rw [hlogD] at hMlt
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hNpos : (0 : ℝ) < N := by rw [hN]; positivity
  have hdiv : (ell : ℝ) < s * N := by
    have h := Nat.lt_mul_div_succ ell hs
    have h' : ell < s * N :=
      lt_of_lt_of_le h (Nat.mul_le_mul_left s
        (by rw [hN]; exact Nat.add_le_add_right (Nat.le_add_right _ _) 1))
    exact_mod_cast h'
  have hsqrt : (ell : ℝ) < (N : ℝ) ^ 2 := by
    have h := Nat.lt_succ_sqrt' ell
    have h' : ell < N ^ 2 :=
      lt_of_lt_of_le h (Nat.pow_le_pow_left
        (by rw [hN]; exact Nat.add_le_add_right (Nat.le_add_left _ _) 1) 2)
    exact_mod_cast h'
  have hX2 : X ^ 2 ≤ 16 * (ell : ℝ) ^ 2 * (g / s) := by
    have hq0 : 0 ≤ γ / w := div_nonneg hγ (hsR.le.trans hsw)
    have hratio : γ / w ≤ g / s := div_le_div₀ hg.le hγg hsR hsw
    rw [hX, mul_pow, mul_pow, sq_sqrt hq0]
    have : (0 : ℝ) ≤ 4 ^ 2 * (ell : ℝ) ^ 2 := by positivity
    nlinarith only [hratio]
  -- The degree is positive, so the rank base is at least four.
  have hell : 1 ≤ ell := by
    rcases Nat.eq_zero_or_pos ell with h0 | h
    · exfalso
      have hX0 : X = 0 := by simp [hX, h0]
      have hlogB : 0 ≤ log ((q : ℝ) * ((ell : ℝ) + 1)) :=
        log_nonneg (by
          have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
          nlinarith only [(Nat.cast_nonneg ell : (0 : ℝ) ≤ ell), this])
      have : 0 ≤ (c : ℝ) * N * log ((q : ℝ) * ((ell : ℝ) + 1)) := by positivity
      linarith only [hMlt, hX0, this]
    · exact h
  have hL : 1 ≤ log ((q : ℝ) * ((ell : ℝ) + 1)) := by
    have hB4 : (4 : ℝ) ≤ (q : ℝ) * ((ell : ℝ) + 1) := by
      have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
      have h1 : (1 : ℝ) ≤ ell := by exact_mod_cast hell
      nlinarith only [h2, h1]
    have h4 : (1 : ℝ) ≤ log 4 := by
      rw [le_log_iff_exp_le (by norm_num)]
      linarith only [Real.exp_one_lt_three]
    exact h4.trans (log_le_log (by norm_num) hB4)
  have hcR : (4 : ℝ) ≤ c := by exact_mod_cast hc
  obtain ⟨hMain, hellg⟩ :=
    aklv_certificate_core hcR hL (by exact_mod_cast hell) hsR hg hNpos hdiv hsqrt hMlt hX2
  have hLb : log q + 2 * log (1 / g) ≤ log ((q : ℝ) * ((ell : ℝ) + 1)) := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    rw [log_mul hq0.ne' (by positivity)]
    have hlog : 2 * log (1 / g) ≤ log ((ell : ℝ) + 1) := by
      have := log_le_log (by positivity) hellg
      rwa [one_div, ← inv_pow, log_pow, ← one_div] at this
    linarith only [hlog]
  have hcube := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).monotone hLb
  rw [hlogD]
  calc
    (c : ℝ) ^ 3 * (log q + 2 * log (1 / g)) ^ 3 / (16 * g) ≤
        (c : ℝ) ^ 3 * log ((q : ℝ) * ((ell : ℝ) + 1)) ^ 3 / (16 * g) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcube (by positivity)) (by positivity)
    _ < _ := hMain

/-- The certificate route cannot give the printed rate. For every local
dimension `q ≥ 2` and every constant `C`, there is a gap `0 < g ≤ 1` such that every
favorable pair of AKLV certificates at that gap has rank certificate with
`log D > C log³ q / g`. AKLV, arXiv:1301.1162v1, proof of Theorem `t:ent`,
lines 827–846, where the factor `log(s² + s)` is dropped. -/
theorem aklv_certificate_not_uniform_log_cube {q : ℕ} (hq : 2 ≤ q) (C : ℝ) :
    ∃ g : ℝ, 0 < g ∧ g ≤ 1 ∧
      ∀ {ell s c : ℕ} {γ w : ℝ}, 0 < s → 4 ≤ c → 0 ≤ γ → γ ≤ g → (s : ℝ) ≤ w →
        (((q * (ell + 1)) ^ (c * (ell / s + Nat.sqrt ell + 1)) : ℕ) : ℝ) *
          (4 * exp (-(4 * (ell : ℝ) * sqrt (γ / w)))) ≤ 1 →
        C * log q ^ 3 / g <
          log (((q * (ell + 1)) ^ (c * (ell / s + Nat.sqrt ell + 1)) : ℕ) : ℝ) := by
  set x : ℝ := |C| * log q ^ 3 + 1 with hxdef
  have hlogq : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hx1 : 1 ≤ x := by rw [hxdef]; nlinarith [abs_nonneg C, pow_nonneg hlogq 3]
  refine ⟨exp (-x), exp_pos _, exp_le_one_iff.mpr (by linarith), ?_⟩
  intro ell s c γ w hs hc hγ hγg hsw hfav
  have hlower := aklv_certificate_log_rank_gt hq hs hc (exp_pos _) hγ hγg hsw hfav
  refine lt_of_le_of_lt ?_ hlower
  have hlog : log (1 / exp (-x)) = x := by rw [one_div, ← exp_neg, neg_neg, log_exp]
  rw [hlog]
  have hb : 2 * x ≤ log q + 2 * x := by linarith only [hlogq]
  have hcube : (2 * x) ^ 3 ≤ (log q + 2 * x) ^ 3 :=
    pow_le_pow_left₀ (by linarith only [hx1]) hb 3
  have hcR : (64 : ℝ) ≤ (c : ℝ) ^ 3 := by
    have h4 : (4 : ℝ) ≤ c := by exact_mod_cast hc
    have := pow_le_pow_left₀ (by norm_num) h4 3
    norm_num at this
    exact this
  have hCx : C * log q ^ 3 ≤ x := by
    rw [hxdef]; nlinarith only [le_abs_self C, pow_nonneg hlogq 3, hlogq]
  have hx3 : x ≤ 4 * (2 * x) ^ 3 := by
    have hxx : 0 ≤ (x - 1) * (x * (x + 1)) :=
      mul_nonneg (by linarith only [hx1]) (by positivity)
    nlinarith only [hx1, hxx]
  have hg : 0 < exp (-x) := exp_pos _
  rw [div_le_div_iff₀ hg (by positivity)]
  have hstep : C * log q ^ 3 * 16 ≤ (c : ℝ) ^ 3 * (log q + 2 * x) ^ 3 := by
    have h0 : 0 ≤ (log q + 2 * x) ^ 3 := by positivity
    nlinarith only [hx1, hcube, hcR, hCx, hx3]
  linarith only [mul_le_mul_of_nonneg_right hstep hg.le, hg, hstep]

end TNLean.MPS.AreaLaw

end CertificateRateLowerBound

section PhysicalEntropy

/-!
## Physical AKLV entropy from the actual changing-target sequence

The actual coherent normalized filter sequence gives dyadic marginal tails.
Finite entropy summation then gives a uniform bound at every cut. If the
initial window does not fit, the exact smaller-side dimension bound suffices.
No independent area-law theorem is used.

Source: AKLV, arXiv:1301.1162v1, lines 1003--1075.
-/

open ManyBody (interval)
open ManyBody (cutMatrix)

open Matrix Real
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw

theorem aklv_regionEntropy_le_short_side {L q k : ℕ}
    (hk : k ≤ L) (Ω : EuclideanSpace ℂ (Fin L → Fin q)) (hΩ : ‖Ω‖ = 1) :
    ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 k) ≤
      ((min k (L - k) : ℕ) : ℝ) * log (q : ℝ) := by
  classical
  let ρ := ManyBody.regionState (X := fun _ ↦ Fin q) Ω (interval L 0 k)
  have hρ := ManyBody.regionState_posSemidef (X := fun _ ↦ Fin q) (interval L 0 k) Ω
  have htrace : ρ.trace = 1 := ManyBody.trace_regionState_eq_one hΩ
  have hrank : ρ.rank ≤ q ^ min k (L - k) := by
    rw [show ρ = cutMatrix (interval L 0 k) Ω * (cutMatrix (interval L 0 k) Ω)ᴴ from
      ManyBody.regionState_eq_cutMatrix_mul_conjTranspose Ω (interval L 0 k)]
    exact (rank_mul_le_left _ _).trans (aklv_rank_cutMatrix_le_pow_min hk Ω)
  have hpos : 0 < (ρ.rank : ℝ) := by exact_mod_cast hρ.rank_pos_of_trace_one htrace
  change vonNeumannEntropy ρ _ ≤ _
  calc
    _ ≤ log (ρ.rank : ℝ) := vonNeumannEntropy_le_log_rank hρ htrace
    _ ≤ log ((q ^ min k (L - k) : ℕ) : ℝ) :=
      log_le_log hpos (by exact_mod_cast hrank)
    _ = _ := by rw [Nat.cast_pow, log_pow]

/-- The actual coherent changing-target filters imply a uniform entropy
bound at every physical cut. Exact finite-dimensional boundary estimates
cover endpoints and chains shorter than the initial window. -/
theorem exists_aklv_physical_entropy_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (L q : ℕ)
      (Φ : ManyBody.BondInteraction L q)
      (mu g : ℝ) (Ω : EuclideanSpace ℂ (Fin L → Fin q)),
      (∀ j, 0 ≤ Φ.term j) → (∀ j, Φ.term j ≤ 1) → ‖Ω‖ = 1 →
      Φ.hamiltonian *ᵥ WithLp.ofLp Ω = (mu : ℂ) • WithLp.ofLp Ω →
      (Φ.hamiltonian - (mu : ℂ) • 1 - (g : ℂ) •
        (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef →
      0 < g → mu + g ∈ spectrum ℝ Φ.hamiltonian →
      ∀ k : ℕ, k ≤ L →
      ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 k) ≤
        C / g * (1 + log (q : ℝ) + log (1 / g)) ^ 3 := by
  classical
  obtain ⟨A, hA, _hA21, hsequence⟩ := exists_aklv_physical_changing_target_sequence
  let C := 300000 * aklvInitialRankLogCoefficient A + (A + 1)
  have hC0 : 0 < aklvInitialRankLogCoefficient A := by
    have hlog : 0 ≤ log (A + 1) := log_nonneg (by linarith)
    unfold aklvInitialRankLogCoefficient
    positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro L q Φ mu g Ω h0 h1 hΩ hground hgap hg hexcited k hk
  obtain ⟨_hL, hq, hg1⟩ :=
    aklv_chain_dimension_and_gap_bounds Φ h0 h1 mu g Ω hΩ hground hgap hg hexcited
  let u := 1 + log (q : ℝ) + log (1 / g)
  let s : ℕ := ⌈A * u ^ 2 / g⌉₊
  obtain ⟨hu, hs, hgapS, _hloggap, hT, hupper, hlogD⟩ :=
    aklv_initial_width_bounds hA hg hg1 q (by omega)
  change 1 ≤ u at hu
  change 1 ≤ s at hs
  change 1 / g ≤ (s : ℝ) at hgapS
  change aklvLogarithmicThreshold g ≤ 1040 * (s : ℝ) at hT
  change (s : ℝ) ≤ (A + 1) * u ^ 2 / g at hupper
  change log (((q * (s ^ 2 + 1)) ^ (32 * (2 * s + 1)) : ℕ) : ℝ) ≤
    aklvInitialRankLogCoefficient A / g * u ^ 3 at hlogD
  by_cases hfit : ∃ a : ℕ, a + s / 2 = k ∧ a + s + 1 ≤ L
  · obtain ⟨a, hcenter, hfit⟩ := hfit
    obtain ⟨_hq, _hg1, _hs, _hlog, e, E0, ψ,
        _hregional, _henergy, _hE0, _hE6, hstates, _hinit, _hsteps⟩ :=
      hsequence L q a Φ mu g Ω h0 h1 hΩ hground hgap hg hexcited hfit
    let ρ := ManyBody.regionState (X := fun _ ↦ Fin q) Ω (interval L 0 k)
    let H := ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q) (interval L 0 k) Ω
    have hρ := ManyBody.regionState_posSemidef (X := fun _ ↦ Fin q) (interval L 0 k) Ω
    have htrace : ρ.trace = 1 := ManyBody.trace_regionState_eq_one hΩ
    have htail (i : ℕ) : 1 - H.kyFanNorm (aklvSequenceRankBound q g s i) ≤
        aklvSequenceWeight i / 16 := by
      obtain ⟨hunit, herror, hrank⟩ := hstates i
      change (cutMatrix (interval L 0 (a + s / 2)) (ψ i)).rank ≤
        aklvSequenceRankBound q g s i at hrank
      rw [hcenter] at hrank
      exact one_sub_kyFanNorm_le_of_unit_cut_rank_approximation Ω (ψ i)
        hΩ hunit herror hrank
    have hp (b : Fin (Fintype.card (ManyBody.RegionConfig (fun _ ↦ Fin q) (interval L 0 k)))) : 0
        ≤ H.eigenvalues₀ b := by
      simpa only [Matrix.IsHermitian.descEigenvalue, dite_eq_left b.isLt] using
        hρ.descEigenvalue_nonneg b.val
    have hsum : ∑ b, H.eigenvalues₀ b = 1 := by
      have h := H.sum_eigenvalues₀_filter_le 0
      rw [ManyBody.trace_regionState_eq_one hΩ, Complex.one_re] at h
      simpa only [Nat.zero_le, Finset.filter_true, Matrix.IsHermitian.kyFanNorm_zero,
        sub_zero] using h
    have hent := probabilityEntropy_le_aklvSequenceRankBound hq hg hg1 hs hgapS hT
      (fun b ↦ H.eigenvalues₀ b) hp hsum (fun i _ ↦ by
        rw [H.sum_eigenvalues₀_filter_le, ManyBody.trace_regionState_eq_one hΩ, Complex.one_re]
        exact htail i)
    have hbound : ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 k) ≤
        300000 * log (aklvSequenceRankBound q g s 0 : ℝ) := by
      rw [ManyBody.regionEntropy, vonNeumannEntropy_eq_probabilityEntropy_eigenvalues₀]
      exact hent
    rw [(aklvSequenceRankBound_zero_succ q g s 0).1] at hbound
    calc
      _ ≤ 300000 * log (((q * (s ^ 2 + 1)) ^ (32 * (2 * s + 1)) : ℕ) : ℝ) := hbound
      _ ≤ 300000 * (aklvInitialRankLogCoefficient A / g * u ^ 3) :=
        mul_le_mul_of_nonneg_left hlogD (by norm_num)
      _ = (300000 * aklvInitialRankLogCoefficient A) / g * u ^ 3 := by ring
      _ ≤ C / g * u ^ 3 := by gcongr; dsimp only [C]; linarith only [_hA21]
  · have hshort := aklv_short_side_of_no_centered_window hk hfit
    have hsmall : min k (L - k) ≤ s := hshort.trans (Nat.sub_le _ _)
    have hlogq : log (q : ℝ) ≤ u := by
      have hgaplog : 0 ≤ log (1 / g) := log_nonneg ((one_le_div hg).mpr hg1)
      dsimp only [u]
      linarith only [hgaplog]
    calc
      _ ≤ ((min k (L - k) : ℕ) : ℝ) * log (q : ℝ) :=
        aklv_regionEntropy_le_short_side hk Ω hΩ
      _ ≤ (s : ℝ) * u := mul_le_mul (by exact_mod_cast hsmall) hlogq
        (log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))) (Nat.cast_nonneg s)
      _ ≤ ((A + 1) * u ^ 2 / g) * u := mul_le_mul_of_nonneg_right hupper (by linarith only [hu])
      _ = (A + 1) / g * u ^ 3 := by ring
      _ ≤ C / g * u ^ 3 := by gcongr; dsimp only [C]; linarith only [hC0]

end TNLean.MPS.AreaLaw

end PhysicalEntropy
