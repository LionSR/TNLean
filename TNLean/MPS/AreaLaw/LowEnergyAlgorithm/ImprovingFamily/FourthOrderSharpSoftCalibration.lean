/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.EfficientSoftLowDensityParameters
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.EfficientSoftLowDensityFamily
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeCalibration
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.EnergyEstimate.SoftParentEnergy

/-!
# Fourth-order sharp parameter calibration and unrestricted regional energy estimate (ALVV)

This file specializes the parameterized fourth-order soft-truncation scalar calibration of
`SoftLDTreeCalibration.lean` to the sharp `1 / 200`-accuracy parameters (`m = 4`, `t = 3 ℓ`,
`k = ℓ²` at `ℓ = ⌈10¹⁰ (η_max + 3)² S² / w⌉₊`, where `S = log(q / w) + log(η_max + 3) + 20`),
derives the corresponding cluster-expansion order and member MPO bond estimates, and proves the
unrestricted regional soft-truncation energy estimate `|eSoftHat - eP| < 1 / 2`.

Combined with `FourthOrderSharpSoftFamily.lean` and `RestrictedRegionalEnergyCounterexample.lean`,
this resolves the sharp parameter exponents, lower band bound removal, strict `D¹² Δ < 10⁻⁵`
contraction, and regional energy clauses of ALVV, arXiv:1602.08828v2, Theorems 5.8
(`t:aisefficient`, lines 1373–1420) and 5.9 (`t:aisgaplessefficient`, lines 1424–1437).

**Scope restriction (running time and lower-estimate convention):** as in the preceding ALVV
modules, computational running time is outside scope and soft-truncation centers satisfy the
one-sided estimate `e_j - 10 ≤ p_j ≤ e_j` of Definition `def:soft-trunc`. See
`docs/paper-gaps/alvv16_soft_regional_residuals.tex` and
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`.

## Main definitions

* `TNLean.MPS.AreaLaw.ALVV.fourthOrderEll`: the sharp fourth-order length scale
  `⌈10¹⁰ (η_max + 3)² S² / w⌉₊` (using `fourthOrderLogScale` from `SoftLDTreeCalibration`).

## Main results

* `TNLean.MPS.AreaLaw.ALVV.fourthOrder_scalar_calibration`: uniform residual, norm, count, and
  strict `D¹² Δ < 10⁻⁵` contraction inequalities at `m = 4, t = 3 ℓ, k = ℓ²`.
* `TNLean.MPS.AreaLaw.ALVV.fourthOrder_cluster_order_and_bond`: sharp truncation-order and
  member-bond upper bounds.
* `TNLean.MPS.AreaLaw.ALVV.exists_fourthOrder_unrestricted_regional_energy_lt_half`: unrestricted
  regional soft-truncation energy estimate `|eSoftHat - eP| < 1 / 2`.
-/

@[expose] public section

open ManyBody (interval)
open Matrix QuantumCircuit
open scoped BigOperators Kronecker TensorProduct Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

/-! ## Fourth-order scale definitions and scalar estimates -/

/-- Sharp fourth-order collar length `ℓ = ⌈10¹⁰ (η_max + 3)² S² / w⌉₊` (`m = 4`, `t = 3 ℓ`,
`k = ℓ²`) for ALVV, arXiv:1602.08828v2, `t:aisefficient` and `t:aisgaplessefficient`. -/
noncomputable def fourthOrderEll (q : ℕ) (w etaMax : ℝ) : ℕ :=
  ⌈(10000000000 : ℝ) * (etaMax + 3) ^ 2 * (fourthOrderLogScale q w etaMax) ^ 2 / w⌉₊

/-- Uniform scalar inequalities for the fourth-order sharp calibration (`m = 4`, `t = 3 ℓ`,
`k = ℓ²`): scale bounds, soft-operator norm, error tolerance `ξ`, window residual budget `Bres`,
family-count exponent `log D ≤ 581 ℓ S`, and strict contraction `D¹² Δ < 10⁻⁵`.
ALVV, arXiv:1602.08828v2, Theorems `t:aisefficient` and `t:aisgaplessefficient`. -/
theorem fourthOrder_scalar_calibration {q : ℕ} {w etaMax : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hw1 : w ≤ 1) (hetaMax : 0 ≤ etaMax) :
    let S := fourthOrderLogScale q w etaMax
    let ell := fourthOrderEll q w etaMax
    let t := 3 * (ell : ℝ)
    let k := ell ^ 2
    let Dc := (4 * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
    let Msoft := 3 * t * (1 + Real.log (4 : ℝ)) + 4 * (ell : ℝ) + 34
    let Bres := w ^ 2 / (2000000 * (8 * etaMax + 24))
    let T := 2 * (etaMax + 44) + 8 * Real.log (192 / Bres)
    let xi := min 1 (w ^ 4 / (80000 * (Msoft + 8)))
    20 ≤ S ∧ 100 ≤ ell ∧
      (10000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 / w ≤ (ell : ℝ) ∧
      (ell : ℝ) ≤ (20000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 / w ∧
      etaMax + 34 ≤ Msoft ∧ Msoft ≤ 30 * (ell : ℝ) ∧
      0 < xi ∧ xi ≤ 1 ∧ xi = w ^ 4 / (80000 * (Msoft + 8)) ∧
      2 * (etaMax + 44) ≤ t ∧ 2 * (etaMax + 44) ≤ T ∧
      Real.log (Dc : ℝ) ≤ 581 * (ell : ℝ) * S ∧
      (∀ C V : ℝ, 0 ≤ C → C ≤ 4 → V ≤ 2 * (etaMax + 44) →
        3 * ((8 * C) * Real.exp (-(T - V) / 8) + (t / (4 : ℝ)) * (T / t) ^ 4) ≤ Bres) ∧
      (∀ c0 c1 : ℝ, -32 ≤ c0 → c0 ≤ etaMax + 4 → w / 2 ≤ c1 - c0 →
        (Dc : ℝ) ^ 12 *
          (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2 <
          1 / 100000) := by
  obtain ⟨hS20, hell100, hell_lo, hell_hi, hrest⟩ :=
    fourthOrder_scalar_calibration_of_scale hq hw hw1 hetaMax
      (C_ell := 10000000000) (K_res := 2000000) (K_xi := 80000)
      le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * 10000000000 = 20000000000 by norm_num] at hell_hi
  exact ⟨hS20, hell100, hell_lo, hell_hi, hrest⟩

/-- Sharp cluster-expansion truncation order and member MPO bond bound for the fourth-order
calibration (`m = 4`, `t = 3 ℓ`, `k = ℓ²`).
ALVV, arXiv:1602.08828v2, Theorems `t:aisefficient` and `t:aisgaplessefficient`. -/
theorem fourthOrder_cluster_order_and_bond {q N : ℕ} {w etaMax : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hw1 : w ≤ 1) (hetaMax : 0 ≤ etaMax) :
    let S := fourthOrderLogScale q w etaMax
    let ell := fourthOrderEll q w etaMax
    let t := 3 * (ell : ℝ)
    let k := ell ^ 2
    let Msoft := 3 * t * (1 + Real.log (4 : ℝ)) + 4 * (ell : ℝ) + 34
    let xi := min 1 (w ^ 4 / (80000 * (Msoft + 8)))
    let base := 2 * (Real.exp (1 / 3 : ℝ) - 1)
    let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
      Real.log (Real.log (1 + xi / (t * 2 ^ 5)))) / (-Real.log base)⌉₊
    let B := ((order ^ 2 * q ^ order) * 2) * 5
    (order : ℝ) ≤ 10 * Real.log ((N : ℝ) + 2) + 101 * S ∧
      (((B + 2) ^ k : ℕ) : ℝ) ≤
        Real.exp (11 * (ell : ℝ) ^ 2 * (10 * Real.log ((N : ℝ) + 2) + 101 * S) *
          Real.log (q : ℝ)) :=
  fourthOrder_cluster_order_and_bond_of_scale hq hw hw1 hetaMax
    (C_ell := 10000000000) (K_xi := 80000) le_rfl (by norm_num) (by norm_num) (by norm_num)

/-! ## Unrestricted regional soft-truncation energy estimate within `1 / 2` -/

/-- **Unrestricted regional energy estimate `|eSoftHat - eP| < 1 / 2`:** under the fourth-order
calibration (`m = 4`, `t = 3 ℓ`, `ℓ = fourthOrderEll q w etaMax`), for every middle interval
`[l, r)` and inner soft region `[u, v)` with collar widths at most `2 ℓ`, the exact soft-truncated
regional Hamiltonian `R` has unrestricted minimum `eSoft` satisfying `eSoft ≤ eP` and
`eP - eSoft < 1 / 4`, and every Hermitian operator `Rhat` within `ξ` of `R` has unrestricted
minimum `eSoftHat` satisfying `|eSoftHat - eP| < 1 / 2`.
Positive unrestricted counterpart to `RestrictedRegionalEnergyCounterexample.lean` for ALVV,
arXiv:1602.08828v2, Theorem `t:aisgaplessefficient`, lines 1424–1437. -/
theorem exists_fourthOrder_unrestricted_regional_energy_lt_half
    {L q l u v r : ℕ} {w etaMax : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hw1 : w ≤ 1) (hetaMax : 0 ≤ etaMax)
    (hlu : l ≤ u) (huv : u ≤ v) (hvr : v ≤ r) (hrL : r ≤ L)
    (hleft : u - l ≤ 2 * fourthOrderEll q w etaMax)
    (hright : r - v ≤ 2 * fourthOrderEll q w etaMax)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let ell := fourthOrderEll q w etaMax
    let t := 3 * (ell : ℝ)
    let Msoft := 3 * t * (1 + Real.log (4 : ℝ)) + 4 * (ell : ℝ) + 34
    let xi := min 1 (w ^ 4 / (80000 * (Msoft + 8)))
    let P := Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin (L - 1) ↦ l ≤ i.val ∧ i.val + 1 < r))
    let M := Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin (L - 1) ↦ u ≤ i.val ∧ i.val + 1 < v))
    ∃ (eP eM : ℝ) (xP xM : (Fin L → Fin q) → ℂ),
      star xP ⬝ᵥ xP = 1 ∧ P *ᵥ xP = (eP : ℂ) • xP ∧ (P - (eP : ℂ) • 1).PosSemidef ∧
      star xM ⬝ᵥ xM = 1 ∧ M *ᵥ xM = (eM : ℂ) • xM ∧ (M - (eM : ℂ) • 1).PosSemidef ∧
      ∀ (p : ℝ), eM - 10 ≤ p → p ≤ eM →
        let R := P - M + (p : ℂ) • 1 + cfc (Real.softTruncation t 4) (M - (p : ℂ) • 1)
        ∃ (eSoft : ℝ) (w0 : (Fin L → Fin q) → ℂ),
          star w0 ⬝ᵥ w0 = 1 ∧ R *ᵥ w0 = (eSoft : ℂ) • w0 ∧ (R - (eSoft : ℂ) • 1).PosSemidef ∧
          eSoft ≤ eP ∧ eP - eSoft < 1 / 4 ∧
          ∀ (Rhat : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (eSoftHat : ℝ)
            (wHat : (Fin L → Fin q) → ℂ),
            ‖R - Rhat‖ ≤ xi →
            star wHat ⬝ᵥ wHat = 1 → Rhat *ᵥ wHat = (eSoftHat : ℂ) • wHat →
            (Rhat - (eSoftHat : ℂ) • 1).PosSemidef →
            |eSoftHat - eP| < 1 / 2 := by
  intro ell t Msoft xi P M
  obtain ⟨_, hell100, _, _, hM_lo, _, _, _, hxi_eq, _, hT_floor, _, hres, _⟩ :=
    fourthOrder_scalar_calibration hq hw hw1 hetaMax
  change etaMax + 34 ≤ Msoft at hM_lo
  change xi = w ^ 4 / (80000 * (Msoft + 8)) at hxi_eq
  obtain ⟨eP, eM, xP, xM, hxP, hPxP, hPmin, hxM, hMxM, hMmin, hsoft⟩ :=
    exists_native_soft_parent_energy_bound (by omega : 0 < q) hlu huv hvr hrL hleft hright Φ h0 h1
  refine ⟨eP, eM, xP, xM, hxP, hPxP, hPmin, hxM, hMxM, hMmin, ?_⟩
  intro p hpl hpu R
  have ht48 : 48 ≤ t := by
    have : (100 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell100
    dsimp only [t]; linarith only [this]
  obtain ⟨eSoft, _, w0, _, _, _, hw0, hRw0, hRmin, _, hresid⟩ :=
    hsoft p t 4 hpl hpu (by linarith only [ht48]) (by decide)
  let Bres := w ^ 2 / (2000000 * (8 * etaMax + 24))
  let T := 2 * (etaMax + 44) + 8 * Real.log (192 / Bres)
  change 2 * (etaMax + 44) ≤ T at hT_floor
  have hT48 : 48 ≤ T := by linarith only [hT_floor, hetaMax]
  obtain ⟨hSoftLE, hShift, _⟩ := hresid T ht48 hT48
  have hBres_lt : Bres < 1 / 4 := by
    dsimp only [Bres]
    have hw2 : w ^ 2 ≤ 1 := pow_le_one₀ hw.le hw1
    rw [div_lt_iff₀ (by linarith only [hetaMax])]
    linarith only [hw2, hetaMax]
  have hrho_le : 32 * Real.exp (-(T - 48) / 8) + (t / (4 : ℝ)) * (T / t) ^ 4 ≤ Bres := by
    have h1 : 3 * (32 * Real.exp (-(T - 48) / 8) + (t / (4 : ℝ)) * (T / t) ^ 4) ≤ Bres := by
      simpa only [show (8 : ℝ) * 4 = 32 by norm_num] using
        hres 4 48 (by norm_num) le_rfl (by linarith only [hetaMax])
    have hpos : 0 ≤ 32 * Real.exp (-(T - 48) / 8) + (t / (4 : ℝ)) * (T / t) ^ 4 := by
      have hT0 : 0 ≤ T := by linarith only [hT48]
      have ht0 : 0 ≤ t := by linarith only [ht48]
      positivity
    linarith only [h1, hpos]
  have hShift_lt : eP - eSoft < 1 / 4 := lt_of_le_of_lt (hShift.trans hrho_le) hBres_lt
  have hxi_lt : xi < 1 / 4 := by
    rw [hxi_eq]
    have hw4 : w ^ 4 ≤ 1 := pow_le_one₀ hw.le hw1
    have hM34 : 34 ≤ Msoft := by linarith only [hM_lo, hetaMax]
    rw [div_lt_iff₀ (by linarith only [hM34])]
    linarith only [hw4, hM34]
  refine ⟨eSoft, w0, hw0, hRw0, hRmin, hSoftLE, hShift_lt, ?_⟩
  intro Rhat eSoftHat wHat hnorm hwHat hRhatw hRhatmin
  have hdiff_eval : ∀ (u : (Fin L → Fin q) → ℂ), star u ⬝ᵥ u = 1 →
      |(star u ⬝ᵥ ((R - Rhat) *ᵥ u)).re| ≤ xi := by
    intro u hu1
    let uE : EuclideanSpace ℂ (Fin L → Fin q) := (WithLp.linearEquiv 2 ℂ _).symm u
    have huE1 : ‖uE‖ = 1 := by
      have hsq : ‖uE‖ ^ 2 = 1 := by
        have hi : (inner ℂ uE uE).re = 1 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          have hdot : u ⬝ᵥ star u = star u ⬝ᵥ u := dotProduct_comm u (star u)
          change (u ⬝ᵥ star u).re = 1
          rw [hdot, hu1]; simp
        rw [inner_self_eq_norm_sq_to_K] at hi
        simpa [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] using hi
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith only [norm_nonneg uE])
    have hin : inner ℂ uE (Matrix.toEuclideanCLM (𝕜 := ℂ) (R - Rhat) uE) =
        star u ⬝ᵥ ((R - Rhat) *ᵥ u) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    rw [← hin]
    calc |(inner ℂ uE (Matrix.toEuclideanCLM (𝕜 := ℂ) (R - Rhat) uE)).re|
        ≤ ‖inner ℂ uE (Matrix.toEuclideanCLM (𝕜 := ℂ) (R - Rhat) uE)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖uE‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R - Rhat) uE‖ := norm_inner_le_norm _ _
      _ ≤ ‖uE‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R - Rhat)‖ * ‖uE‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖R - Rhat‖ := by rw [huE1, one_mul, mul_one]; exact Matrix.l2_opNorm_def _
      _ ≤ xi := hnorm
  have hray : ∀ (A B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (eA eB : ℝ)
      (u : (Fin L → Fin q) → ℂ), (A - (eA : ℂ) • 1).PosSemidef →
      star u ⬝ᵥ u = 1 → B *ᵥ u = (eB : ℂ) • u →
      |(star u ⬝ᵥ ((A - B) *ᵥ u)).re| ≤ xi → eA ≤ eB + xi := by
    intro A B eA eB u hAmin hu hBu hdiff
    have hlow : 0 ≤ (star u ⬝ᵥ ((A - (eA : ℂ) • 1) *ᵥ u)).re :=
      Matrix.PosSemidef.re_dotProduct_nonneg hAmin u
    have hterm : star u ⬝ᵥ ((B - (eA : ℂ) • 1) *ᵥ u) = ((eB - eA : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, hBu, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      norm_cast
    have hlin : star u ⬝ᵥ ((A - (eA : ℂ) • 1) *ᵥ u) =
        star u ⬝ᵥ ((A - B) *ᵥ u) + ((eB - eA : ℝ) : ℂ) := by
      rw [show A - (eA : ℂ) • 1 = (A - B) + (B - (eA : ℂ) • 1) by abel,
        Matrix.add_mulVec, dotProduct_add, hterm]
    rw [hlin, Complex.add_re, Complex.ofReal_re] at hlow
    linarith only [hlow, (abs_le.mp hdiff).right]
  have h1 : eSoft ≤ eSoftHat + xi := hray R Rhat eSoft eSoftHat wHat hRmin hwHat hRhatw
    (hdiff_eval wHat hwHat)
  have h2 : eSoftHat ≤ eSoft + xi := hray Rhat R eSoftHat eSoft w0 hRhatmin hw0 hRw0 <| by
    have hneg : star w0 ⬝ᵥ ((Rhat - R) *ᵥ w0) = -(star w0 ⬝ᵥ ((R - Rhat) *ᵥ w0)) := by
      rw [show Rhat - R = -(R - Rhat) by abel, Matrix.neg_mulVec, dotProduct_neg]
    simpa only [hneg, Complex.neg_re, abs_neg] using hdiff_eval w0 hw0
  rw [abs_lt]
  constructor <;> linarith only [h1, h2, hSoftLE, hShift_lt, hxi_lt]

end TNLean.MPS.AreaLaw.ALVV
