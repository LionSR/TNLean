/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ChebyshevAGSP.SequentialApproximation
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import TNLean.MPS.AreaLaw.ChebyshevAGSP.OptimizedTailParameters
import TNLean.MPS.AreaLaw.ChebyshevAGSP.CenteredWindow
import TNLean.MPS.AreaLaw.ChebyshevAGSP.FrustrationFree.FrustrationFreeAccuracyParameters
import TNLean.MPS.AreaLaw.ChebyshevAGSP.FrustrationFree.FrustrationFreeFilter
import QICLean.ManyBody.Entropy.AGSPRegionalEntropy
import TNLean.MPS.AreaLaw.ChebyshevAGSP.SharpMPSApproximation
import TNLean.MPS.AreaLaw.ChebyshevAGSP.ClippedFilter
import QICLean.Spectral.Eigenvalue.KyFanNorm
import QICLean.Spectral.Filter.DensityPowerIteration

/-!
# Matrix product approximation of a frustration-free ground vector

At every cut, a product vector of good overlap with the original frustration-free
ground vector is filtered twice. The first filter, on the window of the entropy
theorem, gives a vector within squared distance `1/16` of the ground vector. The
second filter, of degree `s²` on a window enlarged by a cube-root increment, brings
it within squared distance `ρ`. If the enlarged window does not fit, the ground
vector itself has the boundary rank. Sequential truncation then gives a normalized
open-boundary matrix product state within `ε` of the ground vector.

Source: AKLV, arXiv:1301.1162v1, Section 5, lines 851–870, using Lemma 2.2
(`lem:mu1`, lines 332–337), Lemma `l:agsp` (lines 586–663) and the frustration-free
clipping preceding Theorem `t:ent` (lines 810–818). The source's gap `ε` is the
actual first excitation, so local dimension at least two and `g ≤ 1` are derived.

**Local fix (rate):** The bound on `log D` retains the factor
`u + log(z+1)`, with `u = 1 + log q + log(1/g)` and `z = log(2048(L+1)/ε²)`, and the
additive term `u³/g`. For accuracy `L^{-c}` at fixed `q` and `g` it is of order
`log^{2/3} L · log log L`. The printed `exp(O(ε^{-1/3} log^{2/3} n))` omits the factor
`log ℓ` of Lemma `l:agsp` (line 590) and is not asserted; see
`docs/paper-gaps/aklv13_frustration_free_mps_rate.tex`.
-/

@[expose] public section

section FrustrationFreeMPSApproximation

open ManyBody (interval)

open Matrix Polynomial Real
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open ManyBody (IsGapped groundSpace)
open ManyBody (cutMatrix)

namespace TNLean.MPS.AreaLaw

/-- Two physical filters at one cut. The filter of degree `s₀²` on the window of width
`s₀`, applied to a product vector of good overlap, gives a vector of rank at most `D₀`
within squared distance `1/16` of the frustration-free ground vector. The filter of
degree `s²` on the window of width `s = s₀ + 2m` with the same centre then brings it
within eight times its squared shrinking amplitude, at rank at most `D₀D₁`.
AKLV, arXiv:1301.1162v1, Section 5, lines 862–868, with Lemma 2.2 (`lem:mu1`). -/
theorem exists_aklv_frustrationFree_two_filter_approximant {L q a s0 m s : ℕ}
    (hq : 1 ≤ q) (hs0 : 6 ≤ s0) (hs : s = s0 + 2 * m) (ha : a + s + 1 ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, 0 ≤ Φ.term j) (h1 : ∀ j, Φ.term j ≤ 1)
    (Ω : EuclideanSpace ℂ (Fin L → Fin q)) (hΩ : ‖Ω‖ = 1)
    (g : ℝ) (hg : 0 < g) (hg1 : g ≤ 1)
    (hzero : Ω ∈ Φ.zeroSpace)
    (hgap : (Φ.hamiltonian - (g : ℂ) •
      (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef)
    (htrade : (((q * (s0 ^ 2 + 1)) ^ (32 * (2 * s0 + 1)) : ℕ) : ℝ) *
      (4 * exp (-(4 * ((s0 ^ 2 : ℕ) : ℝ) * sqrt ((g / 2) / (2 * (1024 / g) + s0))))) ≤
        1 / 100000) :
    ∃ y : EuclideanSpace ℂ (Fin L → Fin q), ‖y‖ = 1 ∧
      ‖y - Ω‖ ^ 2 ≤
        8 * (2 * exp (-2 * ((s ^ 2 : ℕ) : ℝ) * sqrt ((g / 2) / (2 * (1024 / g) + s)))) ^ 2 ∧
      (cutMatrix (interval L 0 (a + s / 2)) y).rank ≤
        (q * (s0 ^ 2 + 1)) ^ (32 * (2 * s0 + 1)) * (q * (s ^ 2 + 1)) ^ (32 * (2 * s + 1)) := by
  classical
  let t := 1024 / g
  let k := a + s / 2
  let D0 : ℕ := (q * (s0 ^ 2 + 1)) ^ (32 * (2 * s0 + 1))
  let D1 : ℕ := (q * (s ^ 2 + 1)) ^ (32 * (2 * s + 1))
  let delta0 := 4 * exp (-(4 * ((s0 ^ 2 : ℕ) : ℝ) * sqrt ((g / 2) / (2 * t + s0))))
  change (D0 : ℝ) * delta0 ≤ 1 / 100000 at htrade
  have hk0 : a + m + s0 / 2 = k := by dsimp only [k]; omega
  have ha0 : a + m + s0 + 1 ≤ L := by omega
  have hsquare (n : ℕ) (hn : 0 < n) : n ^ 2 / n = n ∧ Nat.sqrt (n ^ 2) = n :=
    ⟨by rw [pow_two, Nat.mul_div_cancel _ hn], Nat.sqrt_eq' n⟩
  -- The filter at the initial window and its product-overlap initialization.
  obtain ⟨-, -, -, -, -, hfilter0⟩ :=
    exists_aklv_frustrationFree_chebyshev_filter (a := a + m) (s := s0) hq hs0 ha0
      Φ h0 h1 Ω hΩ g t hg hg1 le_rfl hzero hgap
  obtain ⟨p0, -, -, hfix0, -, -, hrank0, hperp0⟩ := hfilter0 (s0 ^ 2)
  let K0 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Polynomial.aeval
    (ManyBody.BondInteraction.twoBlockTruncatedHamiltonian
      (a + m + 2) (a + m + s0 - 1) Φ (fun _ ↦ 0) t Finset.univ) p0
  have hrank0' : operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q)
      (interval L 0 k) K0) ≤ D0 := by
    rw [← hk0]
    change _ ≤ (q * (s0 ^ 2 + 1)) ^ (32 * (2 * s0 + 1))
    obtain ⟨hdiv, hsqrt⟩ := hsquare s0 (by omega)
    simpa only [hdiv, hsqrt, two_mul] using hrank0
  have hDelta0 :
      (2 * exp (-2 * ((s0 ^ 2 : ℕ) : ℝ) * sqrt ((g / 2) / (2 * t + s0)))) ^ 2 = delta0 := by
    dsimp only [delta0]
    rw [mul_pow, ← exp_natCast_mul]
    norm_num only [Nat.cast_ofNat, show (2 : ℝ) ^ 2 = 4 by norm_num]
    congr 1
    congr 1
    ring
  have hperp0' (ψ : EuclideanSpace ℂ (Fin L → Fin q)) (hψ : ‖ψ‖ = 1)
      (horth : ⟪Ω, ψ⟫_ℂ = 0) :
      ⟪Ω, toEuclideanLin K0 ψ⟫_ℂ = 0 ∧ ‖toEuclideanLin K0 ψ‖ ^ 2 ≤ delta0 := by
    obtain ⟨horthK, hnormK⟩ := hperp0 ψ hψ horth
    exact ⟨horthK, hnormK.trans_eq hDelta0⟩
  have hD0pos : 0 < D0 := Nat.pow_pos (Nat.mul_pos (by omega) (Nat.succ_pos _))
  have hdelta0 : 0 ≤ delta0 := by dsimp only [delta0]; positivity
  obtain ⟨χ, _vL, _vR, c0, _hχ, _hproduct, _hoverlapχ, _hK0χ, _hc0, hx, hxrank, hxΩ⟩ :=
    exists_cut_product_filtered_output (k := k) K0 Ω hΩ hfix0 hdelta0 hD0pos
      hperp0' hrank0' (by linarith only [htrade])
  set x := c0 • (‖toEuclideanLin K0 χ‖⁻¹ : ℂ) • toEuclideanLin K0 χ
  have hxΩ' : ‖x - Ω‖ ^ 2 ≤ 1 / 16 := by linarith only [hxΩ, htrade]
  -- The filter of degree `s²` at the enlarged window.
  obtain ⟨-, -, -, -, -, hfilter1⟩ :=
    exists_aklv_frustrationFree_chebyshev_filter (a := a) (s := s) hq (by omega) ha
      Φ h0 h1 Ω hΩ g t hg hg1 le_rfl hzero hgap
  obtain ⟨p1, -, -, hfix1, -, -, hrank1, hperp1⟩ := hfilter1 (s ^ 2)
  let K1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Polynomial.aeval
    (ManyBody.BondInteraction.twoBlockTruncatedHamiltonian
      (a + 2) (a + s - 1) Φ (fun _ ↦ 0) t Finset.univ) p1
  have hrank1' : operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q)
      (interval L 0 k) K1) ≤ D1 := by
    change _ ≤ (q * (s ^ 2 + 1)) ^ (32 * (2 * s + 1))
    obtain ⟨hdiv, hsqrt⟩ := hsquare s (by omega)
    simpa only [hdiv, hsqrt, two_mul] using hrank1
  let b := 2 * exp (-2 * ((s ^ 2 : ℕ) : ℝ) * sqrt ((g / 2) / (2 * t + s)))
  -- The overlap of the initialized vector and the filtered output.
  have hoverlap : 1 / 2 ≤ ‖⟪Ω, x⟫_ℂ‖ := by
    have hid := norm_sub_sq (𝕜 := ℂ) Ω x
    rw [hΩ, hx, norm_sub_rev Ω x] at hid
    change ‖x - Ω‖ ^ 2 = 1 ^ 2 - 2 * (⟪Ω, x⟫_ℂ).re + 1 ^ 2 at hid
    have hre := Complex.re_le_norm ⟪Ω, x⟫_ℂ
    linarith only [hid, hre, hxΩ']
  have hoverlap0 : ⟪Ω, x⟫_ℂ ≠ 0 := by
    intro hz0
    rw [hz0, norm_zero] at hoverlap
    linarith only [hoverlap]
  have hres : ‖x - ⟪Ω, x⟫_ℂ • Ω‖ ^ 2 ≤ 1 := by
    have hp := (Submodule.span ℂ {Ω})ᗮ.norm_starProjection_apply_le x
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton ℂ hΩ] at hp
    simpa only [hx, one_pow] using pow_le_pow_left₀ (norm_nonneg _) hp 2
  obtain ⟨hK1x, c, hc, hyunit, hyerror⟩ :=
    exists_phase_normalized_filter_output K1 Ω x hΩ hfix1 (b ^ 2) hperp1 hoverlap0
  refine ⟨c • (‖toEuclideanLin K1 x‖⁻¹ : ℂ) • toEuclideanLin K1 x, hyunit, ?_, ?_⟩
  · have hinner : (1 : ℝ) / 4 ≤ ‖⟪Ω, x⟫_ℂ‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (by norm_num) hoverlap 2
      linarith only [h2]
    calc
      _ ≤ 2 * b ^ 2 * ‖x - ⟪Ω, x⟫_ℂ • Ω‖ ^ 2 / ‖⟪Ω, x⟫_ℂ‖ ^ 2 := hyerror
      _ ≤ 2 * b ^ 2 * 1 / (1 / 4) := by
        apply div_le_div₀ (by positivity) _ (by norm_num) hinner
        exact mul_le_mul_of_nonneg_left hres (by positivity)
      _ = 8 * b ^ 2 := by ring
  · have hc0 : c ≠ 0 := by
      intro hz0
      simp only [hz0, norm_zero, zero_ne_one] at hc
    have hyrank := normalized_cut_schmidtRank_le (k := k) K1 x c hc0 hK1x
    change (cutMatrix (interval L 0 k)
      ⇑(c • (‖toEuclideanLin K1 x‖⁻¹ : ℂ) • toEuclideanLin K1 x)).rank ≤
      _ * (cutMatrix (interval L 0 k) x).rank at hyrank
    change (cutMatrix (interval L 0 k) x).rank ≤ D0 at hxrank
    change _ ≤ D0 * D1
    exact hyrank.trans ((Nat.mul_le_mul hrank1' hxrank).trans_eq (Nat.mul_comm _ _))

/-- At every cut of a frustration-free chain, a unit vector within squared distance `ρ`
of the original ground vector has Schmidt rank at most one common `D`, with the
cube-root logarithmic bound. The gap is a projector lower bound with `0 < g ≤ 1`.
AKLV, arXiv:1301.1162v1, Section 5, lines 862–870, with the rate of the module's
local fix. -/
theorem exists_aklv_frustrationFree_per_cut_approximation :
    ∃ C : ℝ, 0 < C ∧ ∀ (L q : ℕ)
      (Φ : ManyBody.BondInteraction L q)
      (g : ℝ) (Ω : EuclideanSpace ℂ (Fin L → Fin q)),
      2 ≤ q →
      (∀ j, 0 ≤ Φ.term j) → (∀ j, Φ.term j ≤ 1) → ‖Ω‖ = 1 →
      Ω ∈ Φ.zeroSpace →
      (Φ.hamiltonian - (g : ℂ) •
        (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef →
      0 < g → g ≤ 1 → ∀ rho : ℝ, 0 < rho → rho ≤ 1 →
      let u := 1 + log (q : ℝ) + log (1 / g)
      let z := aklvAccuracyLog rho
      ∃ D : ℕ, log (D : ℝ) ≤
          C * (u ^ 3 / g + (z ^ 2 / g) ^ ((1 : ℝ) / 3) * (u + log (z + 1))) ∧
        ∀ k : ℕ, k ≤ L → ∃ y : EuclideanSpace ℂ (Fin L → Fin q),
          ‖y‖ = 1 ∧ ‖y - Ω‖ ^ 2 ≤ rho ∧
            (cutMatrix (interval L 0 k) y).rank ≤ D := by
  obtain ⟨A, hA, _hA21, hscalar⟩ := exists_aklv_frustrationFree_scalar_parameters
  let W := 8192 * (A + 1) * (1 + log 8192) ^ 2
  let R := 8192 * (198 * (A + 1) * (6 + 2 * log (A + 1))) * (1 + log 8192) ^ 3
  have hlogA : 0 ≤ log (A + 1) := log_nonneg (by linarith only [hA])
  have hlog8192 : 0 ≤ log (8192 : ℝ) := log_nonneg (by norm_num)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  refine ⟨10001 * R + W + 8400000, by positivity, ?_⟩
  intro L q Φ g Ω hq h0 h1 hΩ hzero hgap hg hg1 rho hrho hrho1 u z
  let g0 := g / 8192
  let u0 := 1 + log (q : ℝ) + log (1 / g0)
  let s0 : ℕ := ⌈A * u0 ^ 2 / g0⌉₊
  let D0 : ℕ := (q * (s0 ^ 2 + 1)) ^ (32 * (2 * s0 + 1))
  obtain ⟨hs21, hsInv, hsUpper, -, -, -, -, htrade, -, hlogD⟩ := hscalar q g hq hg hg1
  change 21 ≤ s0 at hs21
  change 1 / g ≤ (s0 : ℝ) at hsInv
  change (s0 : ℝ) ≤ W / g * u ^ 2 at hsUpper
  change log (D0 : ℝ) ≤ R / g * u ^ 3 at hlogD
  let m := aklvFrustrationFreeIncrement g rho
  let s := s0 + 2 * m
  let D1 : ℕ := (q * (s ^ 2 + 1)) ^ (32 * (2 * s + 1))
  let r := (z ^ 2 / g) ^ ((1 : ℝ) / 3)
  have hz : 1 ≤ z := (aklvAccuracyLog_bounds hrho hrho1).1
  have hlogg : 0 ≤ log (1 / g) := log_nonneg ((one_le_div hg).mpr hg1)
  have hlogq : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hu : 1 ≤ u := by dsimp only [u]; linarith only [hlogg, hlogq]
  have hr0 : 0 ≤ r := rpow_nonneg (by positivity) _
  have hB : aklvFrustrationFreeRankBound q s0 g rho = max (D0 * D1) (q ^ (s - s / 2)) := by
    unfold aklvFrustrationFreeRankBound
    rfl
  refine ⟨aklvFrustrationFreeRankBound q s0 g rho, ?_, ?_⟩
  · have hbound := aklvFrustrationFreeRankBound_log_le hq hg hg1 hrho hrho1
      (show 1 ≤ s0 by omega) hR hW hlogD hsUpper
    change log (aklvFrustrationFreeRankBound q s0 g rho : ℝ) ≤
      (10001 * R + W) * (u ^ 3 / g) + 8400000 * (r * (u + log (z + 1))) at hbound
    change _ ≤ (10001 * R + W + 8400000) * (u ^ 3 / g + r * (u + log (z + 1)))
    have hX : 0 ≤ u ^ 3 / g := by positivity
    have hY : 0 ≤ r * (u + log (z + 1)) := by
      have := log_nonneg (show (1 : ℝ) ≤ z + 1 by linarith only [hz])
      positivity
    linarith only [hbound, hX, mul_nonneg (show 0 ≤ 10001 * R + W by positivity) hY]
  · intro k hk
    rw [hB]
    rcases aklv_centered_window_or_exact_rank (by omega : 1 ≤ q) hk Ω (s := s) with
      hfit | hexact
    · obtain ⟨a, hcenter, ha⟩ := hfit
      obtain ⟨y, hy, hyerror, hyrank⟩ := exists_aklv_frustrationFree_two_filter_approximant
        (s0 := s0) (m := m) (s := s) (by omega) (by omega) rfl ha Φ h0 h1 Ω hΩ g hg hg1
        hzero hgap htrade
      rw [hcenter] at hyrank
      refine ⟨y, hy, ?_, hyrank.trans (le_max_left _ _)⟩
      -- The shrinking factor of the second filter.
      obtain ⟨_hr1, hr3, hm6, -, -⟩ := aklvFrustrationFreeIncrement_bounds hg hg1 hrho hrho1
      change r ^ 3 = z ^ 2 / g at hr3
      change 6 * r ≤ (m : ℝ) at hm6
      have hs12 : 12 * r ≤ (s : ℝ) := by
        have hsR : (s : ℝ) = s0 + 2 * m := by dsimp only [s]; push_cast; ring
        have hs0R : (0 : ℝ) ≤ s0 := Nat.cast_nonneg _
        linarith only [hsR, hs0R, hm6]
      have hscale : 1728 * z ^ 2 ≤ g * (s : ℝ) ^ 3 := by
        have hcube := pow_le_pow_left₀ (by linarith only [hr0]) hs12 3
        have hid : (12 * r) ^ 3 = 1728 * (z ^ 2 / g) := by rw [mul_pow, hr3]; norm_num
        rw [hid] at hcube
        calc
          1728 * z ^ 2 = g * (1728 * (z ^ 2 / g)) := by field_simp
          _ ≤ g * (s : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hcube hg.le
      have hsInv' : 1 / g ≤ (s : ℝ) :=
        hsInv.trans (by exact_mod_cast (Nat.le_add_right s0 (2 * m)))
      have hb := aklvFrustrationFree_shrink_le hg hrho hrho1 hsInv' hscale
      have hb0 : 0 ≤ 2 * exp (-2 * ((s ^ 2 : ℕ) : ℝ) * sqrt ((g / 2) / (2 * (1024 / g) + s))) :=
        by positivity
      have hbsq := pow_le_pow_left₀ hb0 hb 2
      have hrho2 : rho ^ 2 ≤ rho := pow_le_of_le_one hrho.le hrho1 two_ne_zero
      calc
        _ ≤ 8 * (2 * exp (-2 * ((s ^ 2 : ℕ) : ℝ) *
            sqrt ((g / 2) / (2 * (1024 / g) + s)))) ^ 2 := hyerror
        _ ≤ 8 * (rho / 64) ^ 2 := mul_le_mul_of_nonneg_left hbsq (by norm_num)
        _ ≤ rho := by linarith only [hrho2, hrho]
    · exact ⟨Ω, hΩ, by simpa using hrho.le, hexact.trans (le_max_right _ _)⟩

/-- The approximation theorem below for a projector lower bound `0 < g ≤ 1` on the gap, which need
not be attained, and local dimension at least two. AKLV, arXiv:1301.1162v1, Section 5,
lines 851–870, with the rate of the module's local fix. -/
theorem exists_aklv_frustrationFree_sequential_mps_approximation_of_le_one :
    ∃ C : ℝ, 0 < C ∧ ∀ (L q : ℕ)
      (Φ : ManyBody.BondInteraction L q)
      (g : ℝ) (Ω : EuclideanSpace ℂ (Fin L → Fin q)),
      2 ≤ q → (∀ j, 0 ≤ Φ.term j) → (∀ j, Φ.term j ≤ 1) → ‖Ω‖ = 1 →
      Ω ∈ Φ.zeroSpace →
      (Φ.hamiltonian - (g : ℂ) •
        (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef →
      0 < g → g ≤ 1 →
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ 1 →
      let rho := epsilon ^ 2 / (16 * ((L : ℝ) + 1))
      let u := 1 + log (q : ℝ) + log (1 / g)
      let z := aklvAccuracyLog rho
      ∃ D : ℕ, log (D : ℝ) ≤
          C * (u ^ 3 / g + (z ^ 2 / g) ^ ((1 : ℝ) / 3) * (u + log (z + 1))) ∧
        aklvSpectralTruncation Ω D ≠ 0 ∧
        ‖aklvNormalizedSpectralTruncation Ω D‖ = 1 ∧
        IsOpenMPS L q D (fun x ↦ aklvNormalizedSpectralTruncation Ω D x) ∧
        ‖aklvNormalizedSpectralTruncation Ω D - Ω‖ ≤ epsilon := by
  obtain ⟨C, hC, hcut⟩ := exists_aklv_frustrationFree_per_cut_approximation
  refine ⟨C, hC, ?_⟩
  intro L q Φ g Ω hq h0 h1 hΩ hzero hgap hg hg1 epsilon hepsilon hepsilon1 rho u z
  have hrho : 0 < rho := by dsimp only [rho]; positivity
  have hrho1 : rho ≤ 1 := by
    dsimp only [rho]
    apply (div_le_iff₀ (by positivity : 0 < 16 * ((L : ℝ) + 1))).2
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have he2 : epsilon ^ 2 ≤ 1 := pow_le_one₀ hepsilon.le hepsilon1
    linarith only [hL, he2]
  obtain ⟨D, hlog, hcuts⟩ := hcut L q Φ g Ω hq h0 h1 hΩ hzero hgap hg hg1 rho hrho hrho1
  refine ⟨D, hlog, ?_⟩
  have htail (k : ℕ) (hk : k ≤ L) :
      1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
        (interval L 0 k) Ω).kyFanNorm D ≤ rho := by
    obtain ⟨y, hy, herror, hrank⟩ := hcuts k hk
    exact one_sub_kyFanNorm_le_of_unit_cut_rank_approximation Ω y hΩ hy herror hrank
  exact aklvNormalizedSpectralTruncation_spec Ω hΩ hepsilon hepsilon1 fun k hk ↦
    htail k (Finset.mem_Ico.mp hk).2.le

/-- A frustration-free unit ground vector with gap `g`, the actual first excited energy,
is within `ε` of a normalized open-boundary matrix product state of bond dimension `D`
with `log D ≤ C[u³/g + (z²/g)^{1/3}(u + log(z+1))]`, where `u = 1 + log q + log(1/g)`
and `z = log(2048(L+1)/ε²)`. The constant `C` is universal.

AKLV, arXiv:1301.1162v1, Section 5, lines 851–870. The hypotheses are those of the
source; the rate is that of the module's local fix. -/
theorem exists_aklv_frustrationFree_sequential_mps_approximation :
    ∃ C : ℝ, 0 < C ∧ ∀ (L q : ℕ)
      (Φ : ManyBody.BondInteraction L q)
      (g : ℝ) (Ω : EuclideanSpace ℂ (Fin L → Fin q)),
      (∀ j, 0 ≤ Φ.term j) → (∀ j, Φ.term j ≤ 1) → ‖Ω‖ = 1 →
      Ω ∈ Φ.zeroSpace →
      (Φ.hamiltonian - (g : ℂ) •
        (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef →
      0 < g → g ∈ spectrum ℝ Φ.hamiltonian →
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ 1 →
      let rho := epsilon ^ 2 / (16 * ((L : ℝ) + 1))
      let u := 1 + log (q : ℝ) + log (1 / g)
      let z := aklvAccuracyLog rho
      ∃ D : ℕ, log (D : ℝ) ≤
          C * (u ^ 3 / g + (z ^ 2 / g) ^ ((1 : ℝ) / 3) * (u + log (z + 1))) ∧
        aklvSpectralTruncation Ω D ≠ 0 ∧
        ‖aklvNormalizedSpectralTruncation Ω D‖ = 1 ∧
        IsOpenMPS L q D (fun x ↦ aklvNormalizedSpectralTruncation Ω D x) ∧
        ‖aklvNormalizedSpectralTruncation Ω D - Ω‖ ≤ epsilon := by
  obtain ⟨C, hC, hbound⟩ := exists_aklv_frustrationFree_sequential_mps_approximation_of_le_one
  refine ⟨C, hC, fun L q Φ g Ω h0 h1 hΩ hzero hgap hg hexcited ↦ ?_⟩
  obtain ⟨hq, hg1⟩ :=
    aklv_frustrationFree_dimension_and_gap_bounds Φ h0 h1 g Ω hΩ hzero hgap hg hexcited
  exact hbound L q Φ g Ω hq h0 h1 hΩ hzero hgap hg hg1

end TNLean.MPS.AreaLaw

end FrustrationFreeMPSApproximation

section FrustrationFreeEntropy

/-!
## Entropy of the original frustration-free ground vector at every cut

One universal constant bounds the original vector's regional entropy at every
physical cut. A fitting window uses the actual clipped Chebyshev filter, which
fixes that same vector. If the window does not fit, the smaller-side dimension
bound suffices. No first-excited-energy, product-overlap, spectral-tail, filter,
or fitting-window hypothesis is supplied.

`exists_aklv_frustrationFree_entropy_bound_of_mem_spectrum` has the hypotheses of
the source theorem: the gap `g` is a spectral value of the Hamiltonian, and local
dimension at least two and `g ≤ 1` are derived. The bound
`exists_aklv_frustrationFree_physical_entropy_bound`, from which it follows, takes
instead an explicit projector lower bound `0 < g ≤ 1`, which need not be attained,
together with `q ≥ 2`.

Source: AKLV, arXiv:1301.1162v1, Theorem `t:ent`, lines 820–846, its proof, lines
810–846, and the favorable approximate-projector entropy consequence `col:half`,
lines 350–361.

**Local fix (inverse-gap logarithm):** The bound is
`C/g · (1 + log q + log(1/g))³`. The printed `O(log³ d/ε)` drops the factor
`log(s² + s)` at lines 840–843, and that rate is not asserted. The correction is
recorded in `docs/paper-gaps/aklv13_entropy_inverse_gap_logarithm.tex`; the clipping
step is recorded in `docs/paper-gaps/aklv13_two_block_robustness.tex`.
-/

open ManyBody (interval)

open Matrix Polynomial Real
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- A universal inverse-gap cubic-logarithmic entropy bound for the original
frustration-free unit ground vector, uniformly over chain lengths and cuts.
The gap is a projector lower bound; it need not be an attained excitation.
AKLV, arXiv:1301.1162v1, `t:ent`, lines 810–846, with the logarithmic rate of the
module's local fix. -/
theorem exists_aklv_frustrationFree_physical_entropy_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (L q : ℕ)
      (Φ : ManyBody.BondInteraction L q)
      (g : ℝ) (Ω : EuclideanSpace ℂ (Fin L → Fin q)),
      2 ≤ q →
      (∀ j, 0 ≤ Φ.term j) → (∀ j, Φ.term j ≤ 1) → ‖Ω‖ = 1 →
      Ω ∈ Φ.zeroSpace →
      (Φ.hamiltonian - (g : ℂ) •
        (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef →
      0 < g → g ≤ 1 → ∀ k : ℕ, k ≤ L →
      ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 k) ≤
        C / g * (1 + log (q : ℝ) + log (1 / g)) ^ 3 := by
  obtain ⟨A, hA, _hA21, hscalar⟩ := exists_aklv_frustrationFree_scalar_parameters
  let W := 8192 * (A + 1) * (1 + log 8192) ^ 2
  let R := 8192 * (198 * (A + 1) * (6 + 2 * log (A + 1))) * (1 + log 8192) ^ 3
  let C := 4 * R + W
  have hA0 : 0 ≤ A := by linarith only [hA]
  have hlogA : 0 ≤ log (A + 1) := log_nonneg (by linarith only [hA])
  have hlog8192 : 0 ≤ log (8192 : ℝ) := log_nonneg (by norm_num)
  have hW : 0 < W := by dsimp only [W]; positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hRC : 4 * R ≤ C := by dsimp only [C]; linarith only [hW]
  have hWC : W ≤ C := by dsimp only [C]; linarith only [hR]
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro L q Φ g Ω hq h0 h1 hΩ hzero hgap hg hg1 k hk
  classical
  let g0 := g / 8192
  let u := 1 + log (q : ℝ) + log (1 / g)
  let u0 := 1 + log (q : ℝ) + log (1 / g0)
  let s : ℕ := ⌈A * u0 ^ 2 / g0⌉₊
  let ell := s ^ 2
  let t := 1024 / g
  let D := (q * (s ^ 2 + 1)) ^ (32 * (2 * s + 1))
  let delta := 4 * exp (-(4 * (ell : ℝ) * sqrt ((g / 2) / (2 * t + s))))
  obtain ⟨hs21, _hsInv, hsUpper, hdiv, hsqrt, _hpositive, _hdelta,
      htrade, _htradeSmall, hlogD⟩ := hscalar q g hq hg hg1
  change 21 ≤ s at hs21
  change (s : ℝ) ≤ W / g * u ^ 2 at hsUpper
  change ell / s = s at hdiv
  change Nat.sqrt ell = s at hsqrt
  change (D : ℝ) * delta ≤ 1 / 100000 at htrade
  change log (D : ℝ) ≤ R / g * u ^ 3 at hlogD
  have hlogg : 0 ≤ log (1 / g) := log_nonneg ((one_le_div hg).mpr hg1)
  have hlogq : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hu : 1 ≤ u := by dsimp only [u]; linarith only [hlogg, hlogq]
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hlogqu : log (q : ℝ) ≤ u := by dsimp only [u]; linarith only [hlogg]
  by_cases hfit : ∃ a : ℕ, a + s / 2 = k ∧ a + s + 1 ≤ L
  · obtain ⟨a, hcenter, hfit⟩ := hfit
    obtain ⟨_hBpos, _hBH, _hBnorm, _hBΩ, _hBgap, hfilter⟩ :=
      exists_aklv_frustrationFree_chebyshev_filter (a := a) (s := s)
        (by omega : 1 ≤ q) (by omega : 6 ≤ s) hfit Φ h0 h1 Ω hΩ
        g t hg hg1 le_rfl hzero hgap
    obtain ⟨p, _hdegree, _hp0, hfix, _herror, _hshortRank, hrank, hperp⟩ := hfilter ell
    let B := ManyBody.BondInteraction.twoBlockTruncatedHamiltonian
      (a + 2) (a + s - 1) Φ (fun _ ↦ 0) t Finset.univ
    let K : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Polynomial.aeval B p
    have hrankD : operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q)
        (interval L 0 (a + s / 2)) K) ≤ D := by
      change _ ≤ (q * (ell + 1)) ^ (32 * (2 * s + 1))
      simpa only [hdiv, hsqrt, two_mul] using hrank
    have hDeltaEq :
        (2 * exp (-2 * (ell : ℝ) * sqrt ((g / 2) / (2 * t + s)))) ^ 2 = delta := by
      dsimp only [delta]
      rw [mul_pow, ← exp_natCast_mul]
      norm_num only [Nat.cast_ofNat, show (2 : ℝ) ^ 2 = 4 by norm_num]
      congr 1
      congr 1
      ring
    have hperpDelta (ψ : EuclideanSpace ℂ (Fin L → Fin q))
        (hψ : ‖ψ‖ = 1) (horth : ⟪Ω, ψ⟫_ℂ = 0) :
        ⟪Ω, toEuclideanLin K ψ⟫_ℂ = 0 ∧ ‖toEuclideanLin K ψ‖ ^ 2 ≤ delta := by
      obtain ⟨horthK, hnormK⟩ := hperp ψ hψ horth
      exact ⟨horthK, hnormK.trans_eq hDeltaEq⟩
    have hbound := Entropy.regionEntropy_le_four_log_of_cutOperatorSchmidtRank
      (D := D) (δ := delta) (interval L 0 (a + s / 2)) K Ω hΩ hfix hperpDelta hrankD
      (htrade.trans (by norm_num))
    rw [hcenter] at hbound
    calc
      _ ≤ 4 * log (D : ℝ) := hbound
      _ ≤ 4 * (R / g * u ^ 3) := mul_le_mul_of_nonneg_left hlogD (by norm_num)
      _ = (4 * R) / g * u ^ 3 := by ring
      _ ≤ C / g * u ^ 3 := by
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hRC hg.le)
          (pow_nonneg hu0 3)
  · have hsmall := (aklv_short_side_of_no_centered_window hk hfit).trans (Nat.sub_le _ _)
    calc
      _ ≤ ((min k (L - k) : ℕ) : ℝ) * log (q : ℝ) :=
        aklv_regionEntropy_le_short_side hk Ω hΩ
      _ ≤ (s : ℝ) * u := mul_le_mul (by exact_mod_cast hsmall) hlogqu hlogq
        (Nat.cast_nonneg s)
      _ ≤ (W / g * u ^ 2) * u := mul_le_mul_of_nonneg_right hsUpper hu0
      _ = W / g * u ^ 3 := by ring
      _ ≤ C / g * u ^ 3 := by
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hWC hg.le)
          (pow_nonneg hu0 3)

/-- The entropy bound under the hypotheses of the source theorem: a positive
nearest-neighbour frustration-free chain whose unit ground vector `Ω` is unique, with
gap `g`, a spectral value of the Hamiltonian. Local dimension at least two and `g ≤ 1`
are derived, not assumed.
AKLV, arXiv:1301.1162v1, Theorem `t:ent`, lines 820–846, with the logarithmic rate of
the module's local fix. -/
theorem exists_aklv_frustrationFree_entropy_bound_of_mem_spectrum :
    ∃ C : ℝ, 0 < C ∧ ∀ (L q : ℕ)
      (Φ : ManyBody.BondInteraction L q)
      (g : ℝ) (Ω : EuclideanSpace ℂ (Fin L → Fin q)),
      (∀ j, 0 ≤ Φ.term j) → (∀ j, Φ.term j ≤ 1) → ‖Ω‖ = 1 →
      Ω ∈ Φ.zeroSpace →
      (Φ.hamiltonian - (g : ℂ) •
        (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef →
      0 < g → g ∈ spectrum ℝ Φ.hamiltonian → ∀ k : ℕ, k ≤ L →
      ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 k) ≤
        C / g * (1 + log (q : ℝ) + log (1 / g)) ^ 3 := by
  obtain ⟨C, hC, hbound⟩ := exists_aklv_frustrationFree_physical_entropy_bound
  refine ⟨C, hC, fun L q Φ g Ω h0 h1 hΩ hzero hgap hg hexcited k hk ↦ ?_⟩
  obtain ⟨hq, hg1⟩ :=
    aklv_frustrationFree_dimension_and_gap_bounds Φ h0 h1 g Ω hΩ hzero hgap hg hexcited
  exact hbound L q Φ g Ω hq h0 h1 hΩ hzero hgap hg hg1 k hk

end TNLean.MPS.AreaLaw

end FrustrationFreeEntropy
