/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.FourthOrderSharpSoftCalibration
public import QICLean.ManyBody.Entropy.Cut.RegionalViability
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.EfficientSoftLowDensityParameters
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalIntervalTransport
import QICLean.Analysis.Projection.CoordinateRangeProjector
import QICLean.Spectral.Filter.EnergyTruncation
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.EfficientSoftLowDensityFamily
import Mathlib.Analysis.Complex.ExponentialBounds
import QICLean.Analysis.Subspace.FamilyImage

/-!
# Fourth-order sharp efficient soft improving families (ALVV Theorems 5.8 and 5.9)

This file applies the fourth-order calibration of `FourthOrderSharpSoftCalibration.lean`
(`m = 4`, `t = 3 ℓ`, `k = ℓ²` at `ℓ = ⌈10¹⁰ (η_max + 3)² S² / w⌉₊`) to
`exists_efficient_soft_low_density_family`, yielding:

1. **`fourthOrder_soft_family_core`**: arbitrary buffer `0 < w ≤ 1` and every `0 ≤ η ≤ η_max`
   (with NO lower band bound `3 w ≤ η`, since for `η < 3 w` the lower target cutoff lies below the
   ground energy so `H_{[E, E + η - 3 w]} = ⊥`), strict contraction `D¹² Δ < 10⁻⁵`, `1 / 200`
   closeness on both windows, viability improvement, and `‖Ghat‖ ≤ Msoft + xi`.
2. **`exists_sharp_fourthOrder_low_density_family`** (Theorem 5.9 `(LD)` scaling): at the shrinking
   buffer `w(N) = min 1 (μ / (3 log(N + 2)))`, sharp asymptotic bounds on the parameters of
   `fourthOrder_soft_family_core`:
   `D ≤ exp(C_D * (log(N + 2) / μ) * S³)`,
   `(bond + 2) ^ k ≤ exp(C_B * (log³(N + 2) / μ²) * log q * S⁵)`, and
   `Msoft + xi ≤ C_M * (log(N + 2) / μ) * S²` (bounding `‖Ghat‖`), where `S = O(log log N)`.
3. **`exists_sharp_fourthOrder_gapped_family`** (Theorem 5.8 `(DG)` scaling): at a fixed gap buffer
   `w = min 1 (γ / 4)`, `N`-independent `D ≤ exp(C_D * (1 + 4 / γ) * S³)` and
   `Msoft + xi ≤ C_M * (1 + 4 / γ) * S²`, with polynomial member bond
   `(bond + 2) ^ k ≤ C_B * (N + 2) ^ (P_B * (1 + 4 / γ)² * log q * S⁴)`.

**Scope restriction (running time and lower-estimate convention):** as in the preceding ALVV
modules, computational running time is outside scope and soft-truncation centers satisfy the
one-sided estimate `e_j - 10 ≤ p_j ≤ e_j` of Definition `def:soft-trunc`. See
`docs/paper-gaps/alvv16_soft_regional_residuals.tex` and
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`.
-/

@[expose] public section

open ManyBody (interval)
open Matrix QuantumCircuit
open scoped BigOperators Kronecker TensorProduct Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

private lemma spectralSpanLE_eq_bot_of_lt_ground {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {E c : ℝ} (hHmin : (H - (E : ℂ) • 1).PosSemidef)
    (bH : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (aH : ι → ℝ)
    (hEig : ∀ v, Matrix.toEuclideanCLM (𝕜 := ℂ) H (bH v) = (aH v : ℂ) • bH v)
    (hc : c < E) :
    Submodule.spectralSpanLE bH aH c = ⊥ := by
  have hge : ∀ v, E ≤ aH v := by
    intro v
    have hpos : 0 ≤ (inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (H - (E : ℂ) • 1) (bH v))
        (bH v)).re := hHmin.isPositive_toEuclideanCLM.re_inner_nonneg_left (bH v)
    have hsub : Matrix.toEuclideanCLM (𝕜 := ℂ) (H - (E : ℂ) • 1) (bH v) =
        ((aH v - E : ℝ) : ℂ) • bH v := by
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (H - (E : ℂ) • 1) (bH v) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) H (bH v) - (E : ℂ) • bH v := by
        ext σ
        change ((H - (E : ℂ) • 1) *ᵥ (bH v).ofLp) σ =
          (H *ᵥ (bH v).ofLp) σ - (E : ℂ) * (bH v).ofLp σ
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
      rw [h1, hEig v, ← sub_smul]
      norm_cast
    rw [hsub, inner_smul_left, inner_self_eq_norm_sq_to_K, bH.orthonormal.1 v] at hpos
    simpa using hpos
  unfold Submodule.spectralSpanLE
  rw [Submodule.span_eq_bot]
  rintro x ⟨v, hv, rfl⟩
  exact absurd (hv.trans_lt hc) (not_lt.mpr (hge v))

/-- Every subspace is `δ`-close to the zero subspace. -/
private lemma isCloseTo_bot_right {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (δ : ℝ) (T : Submodule ℂ V) : Submodule.IsCloseTo δ T ⊥ :=
  Submodule.isCloseTo_iff.mpr fun v hv ↦ by
    rw [(Submodule.mem_bot ℂ).mp hv, map_zero, norm_zero, zero_pow two_ne_zero, mul_zero]

private lemma trivial_window_of_lt_three_w
    {ι mid ext : Type*} [Fintype ι] [DecidableEq ι] [Fintype mid] [DecidableEq mid]
    [Fintype ext]
    {H : Matrix ι ι ℂ} {E eta w : ℝ} {Dc n : ℕ}
    (hHmin : (H - (E : ℂ) • 1).PosSemidef)
    (bH : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (aH : ι → ℝ)
    (hEig : ∀ v, Matrix.toEuclideanCLM (𝕜 := ℂ) H (bH v) = (aH v : ℂ) • bH v)
    (h3w : eta < 3 * w)
    (Tm : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ mid ⊗[ℂ] EuclideanSpace ℂ ext)
    (W : Fin n → Matrix mid mid ℂ) :
    ∃ (Thi Tlo : Submodule ℂ (EuclideanSpace ℂ ι)) (Delta : ℝ),
      0 ≤ Delta ∧ Tlo ≤ Thi ∧
      Submodule.IsCloseTo (1 / 200) (Submodule.spectralSpanLE bH aH (E + eta)) Thi ∧
      Submodule.IsCloseTo (1 / 200) Tlo (Submodule.spectralSpanLE bH aH (E + eta - 3 * w)) ∧
      (Dc : ℝ) ^ 12 * Delta < 1 / 100000 ∧
      ∀ (Ssub : Submodule ℂ (EuclideanSpace ℂ mid)) (delta : ℝ),
        Submodule.IsViable (F := EuclideanSpace ℂ ext) delta Ssub
          (Thi.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
        let grow := ⨆ i : Fin n, Ssub.map
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := mid) (W i)).toLinearMap
        Module.finrank ℂ grow ≤ n * Module.finrank ℂ Ssub ∧
          Submodule.IsViable (F := EuclideanSpace ℂ ext)
            (Delta / (1 - delta) ^ 2) grow
            (Tlo.map Tm.toLinearEquiv.toLinearMap) := by
  have hbot : Submodule.spectralSpanLE bH aH (E + eta - 3 * w) = ⊥ :=
    spectralSpanLE_eq_bot_of_lt_ground hHmin bH aH hEig (by linarith only [h3w])
  refine ⟨Submodule.spectralSpanLE bH aH (E + eta), ⊥, 0, le_rfl, bot_le, ?_, ?_, ?_, ?_⟩
  · rw [Submodule.isCloseTo_iff]
    intro v hv
    rw [Submodule.starProjection_eq_self_iff.mpr hv]
    nlinarith only [sq_nonneg ‖v‖]
  · rw [hbot]
    exact isCloseTo_bot_right _ _
  · norm_num
  · intro Ssub delta _ _
    refine ⟨?_, ?_⟩
    · calc Module.finrank ℂ (⨆ i : Fin n, Ssub.map
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := mid) (W i)).toLinearMap :
              Submodule ℂ (EuclideanSpace ℂ mid))
          ≤ ∑ i : Fin n, Module.finrank ℂ (Ssub.map
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := mid) (W i)).toLinearMap) :=
            Submodule.finrank_iSup_le_sum _
        _ ≤ ∑ _i : Fin n, Module.finrank ℂ Ssub :=
            Finset.sum_le_sum fun i _ ↦ Submodule.finrank_map_le _ _
        _ = n * Module.finrank ℂ Ssub := by simp
    · rw [Submodule.map_bot]
      exact isCloseTo_bot_right _ _

/-- Scalar estimates for the band case `3 w ≤ η` of `fourthOrder_soft_family_core`: the window
resolution, the residual scales `ρ ≤ w / 2`, and the two `1 / 200` window losses. Numerical
auxiliary to ALVV, arXiv:1602.08828v2, `t:aisefficient` (lines 1373–1420) and
`t:aisgaplessefficient` (lines 1424–1437). -/
private lemma fourthOrder_band_window_scalars {m : ℕ}
    {C R w eta etaMax t T Msoft xi mu0 E : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) (hetaMax : 0 ≤ etaMax) (heta0 : 0 ≤ eta)
    (hetaMax_le : eta ≤ etaMax) (h3w : 3 * w ≤ eta) (hC0 : 0 ≤ C) (hC4 : C ≤ 4)
    (ht_floor : 2 * (etaMax + 44) ≤ t) (hT_floor : 2 * (etaMax + 44) ≤ T)
    (hres : ∀ C V : ℝ, 0 ≤ C → C ≤ 4 → V ≤ 2 * (etaMax + 44) →
      3 * ((8 * C) * Real.exp (-(T - V) / 8) + (t / (m : ℝ)) * (T / t) ^ m) ≤
        w ^ 2 / (2000000 * (8 * etaMax + 24)))
    (hM_lo : etaMax + 34 ≤ Msoft) (hR : R ≤ Msoft + 2) (hxi_pos : 0 < xi)
    (hxi_one : xi ≤ 1) (hxi_le : xi ≤ w ^ 4 / (80000 * (Msoft + 8)))
    (hmu30 : -30 ≤ mu0) (hmuE : mu0 ≤ E) (hE4 : E ≤ 4) :
    let hwin := w ^ 2 / (1000 * (8 * eta + 24))
    let eta1 := eta - 3 * w
    let eta2 := eta - w / 2
    let rhoH1 := 3 * ((8 * C) * Real.exp (-(T - eta1 - 3 * C - 12) / 8) +
      (t / (m : ℝ)) * (T / t) ^ m)
    let rho1 := 3 * ((8 * C) * Real.exp (-(T - 2 * (eta1 + 30 + 3 * C + 2)) / 8) +
      (t / (m : ℝ)) * (T / t) ^ m)
    let rho2 := 3 * ((8 * C) * Real.exp (-(T - 2 * (eta2 + 30 + 3 * C + 2)) / 8) +
      (t / (m : ℝ)) * (T / t) ^ m)
    0 < hwin ∧ 2 * (eta + 30 + 3 * C + 2) ≤ t ∧ 2 * (eta + 30 + 3 * C + 2) ≤ T ∧
      eta + 3 * C + 12 ≤ T ∧ 0 ≤ rho1 ∧ rho1 ≤ w / 2 ∧ rho1 < w ∧
      2 * ((⌈(eta2 + hwin) / (2 * hwin)⌉₊ : ℝ) * (rho2 + hwin) ^ 2 / (w / 2 + hwin) ^ 2 +
          softWindowPerturbationLoss R xi w (mu0 + eta - w)) ≤ 1 / 200 ∧
      2 * (softWindowPerturbationLoss R xi w (mu0 + eta - 2 * w + rho1 - w / 2) +
          (⌈(eta1 + hwin) / (2 * hwin)⌉₊ : ℝ) * (rhoH1 + hwin) ^ 2 / (w / 2 + hwin) ^ 2) ≤
        1 / 200 := by
  intro hwin eta1 eta2 rhoH1 rho1 rho2
  have hhwin : 0 < hwin := div_pos (by positivity) (by linarith only [heta0])
  have hU : 2 * (eta + 30 + 3 * C + 2) ≤ 2 * (etaMax + 44) := by
    linarith only [hetaMax_le, hC4]
  have hTorig : eta + 3 * C + 12 ≤ T := by
    linarith only [hetaMax_le, hC4, hT_floor, hetaMax]
  have hsmall_win : w ^ 2 / (2000000 * (8 * etaMax + 24)) ≤ hwin := by
    dsimp only [hwin]
    apply div_le_div_of_nonneg_left (by positivity) (by linarith only [heta0])
    linarith only [hetaMax_le, hetaMax]
  have hsmall_num : w ^ 2 / (2000000 * (8 * etaMax + 24)) ≤ w ^ 2 / 2000000 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    linarith only [hetaMax]
  have hrho1_le : rho1 ≤ w ^ 2 / (2000000 * (8 * etaMax + 24)) :=
    hres _ _ hC0 hC4 (by dsimp only [eta1]; linarith only [hetaMax_le, hC4, hw])
  have hrho2_le : rho2 ≤ w ^ 2 / (2000000 * (8 * etaMax + 24)) :=
    hres _ _ hC0 hC4 (by dsimp only [eta2]; linarith only [hetaMax_le, hC4, hw])
  have hrhoH1_le : rhoH1 ≤ w ^ 2 / (2000000 * (8 * etaMax + 24)) := by
    have harg : -(T - eta1 - 3 * C - 12) / 8 = -(T - (eta1 + 3 * C + 12)) / 8 := by ring
    dsimp only [rhoH1]
    rw [harg]
    exact hres _ _ hC0 hC4
      (by dsimp only [eta1]; linarith only [hetaMax_le, hetaMax, hC4, hw])
  have hT0 : 0 ≤ T := by linarith only [hT_floor, hetaMax]
  have ht0 : 0 ≤ t := by linarith only [ht_floor, hetaMax]
  have hpow_nn : 0 ≤ (t / (m : ℝ)) * (T / t) ^ m :=
    mul_nonneg (div_nonneg ht0 (Nat.cast_nonneg m)) (pow_nonneg (div_nonneg hT0 ht0) m)
  have hrho_nn : ∀ V : ℝ, 0 ≤ 3 * ((8 * C) * Real.exp V + (t / (m : ℝ)) * (T / t) ^ m) :=
    fun V ↦ mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0)
      (Real.exp_pos _).le) hpow_nn)
  have hrho1_nn : 0 ≤ rho1 := hrho_nn _
  have hw2 : w ^ 2 ≤ w := by nlinarith only [hw, hw1]
  have hrho1_num : rho1 ≤ w ^ 2 / 2000000 := hrho1_le.trans hsmall_num
  have hrho1_lt : rho1 < w := by linarith only [hrho1_num, hw2, hw]
  have hL1 : (⌈(eta1 + hwin) / (2 * hwin)⌉₊ : ℝ) * (rhoH1 + hwin) ^ 2 / (w / 2 + hwin) ^ 2 ≤
      1 / 1000 :=
    soft_window_loss_le hw hw1 (by dsimp only [eta1]; linarith only [h3w])
      (by dsimp only [eta1]; linarith only [hw]) (hrho_nn _) (hrhoH1_le.trans hsmall_win)
  have hL2 : (⌈(eta2 + hwin) / (2 * hwin)⌉₊ : ℝ) * (rho2 + hwin) ^ 2 / (w / 2 + hwin) ^ 2 ≤
      1 / 1000 :=
    soft_window_loss_le hw hw1 (by dsimp only [eta2]; linarith only [h3w, hw])
      (by dsimp only [eta2]; linarith only [hw]) (hrho_nn _) (hrho2_le.trans hsmall_win)
  have hP1 : softWindowPerturbationLoss R xi w (mu0 + eta - w) ≤ 1 / 1000 :=
    softWindowPerturbationLoss_le_of_band hw hw1 hetaMax hM_lo hR
      (by rw [abs_le]; constructor <;>
        linarith only [hmu30, hmuE, hE4, h3w, hetaMax_le, hw, hetaMax])
      hxi_pos hxi_one hxi_le
  have hP0 : softWindowPerturbationLoss R xi w (mu0 + eta - 2 * w + rho1 - w / 2) ≤
      1 / 1000 :=
    softWindowPerturbationLoss_le_of_band hw hw1 hetaMax hM_lo hR
      (by rw [abs_le]; constructor <;>
        linarith only [hmu30, hmuE, hE4, h3w, hetaMax_le, hw, hw2, hrho1_nn, hrho1_num, hetaMax])
      hxi_pos hxi_one hxi_le
  exact ⟨hhwin, hU.trans ht_floor, hU.trans hT_floor, hTorig, hrho1_nn,
    by linarith only [hrho1_num, hw2, hw], hrho1_lt, by linarith only [hL2, hP1],
    by linarith only [hL1, hP0]⟩

/-! ## Core fourth-order sharp family (arbitrary buffer, no lower band bound) -/

open Classical in
/-- **Sharp fourth-order calibrated efficient soft improving family for arbitrary buffer `0 < w ≤ 1`
and every `0 ≤ η ≤ η_max`:** uses `m = 4`, `t = 3 ℓ`, `k = ℓ²` at `ℓ = fourthOrderEll q w etaMax`,
achieving strict `D¹² Δ < 10⁻⁵`, `1 / 200`-closeness on both windows, viability improvement,
sharp count/bond/norm bounds, and no lower band bound `3 w ≤ η`.
Corrected sharp form of ALVV, arXiv:1602.08828v2, `t:aisefficient` (lines 1373–1420) and
`t:aisgaplessefficient` (lines 1424–1437). -/
theorem fourthOrder_soft_family_core
    (q : ℕ) (hq : 2 ≤ q) (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1)
    (etaMax : ℝ) (hetaMax : 0 ≤ etaMax) :
    let S := fourthOrderLogScale q w etaMax
    let ell := fourthOrderEll q w etaMax
    let m : ℕ := 4
    let t := 3 * (ell : ℝ)
    let k := ell ^ 2
    let Dc := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
    let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
    let xi := min 1 (w ^ 4 / (80000 * (Msoft + 8)))
    100 ≤ ell ∧ 0 < xi ∧
      (Dc : ℝ) ≤ Real.exp (581 * (ell : ℝ) * S) ∧
      Msoft + xi ≤ 31 * (ell : ℝ) ∧
      ∀ (N a b : ℕ) (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ N)
        (Φ : ManyBody.BondInteraction (N + 1) q)
        (_h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      (by
        exact (show Prop from
        let Sbulk : Finset (Fin 5) := {0, 2, 4}
        let cuts : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, N + 1]
        let A : Fin 5 → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
          fun j ↦ Φ.partialHamiltonian (Finset.univ.filter
            (fun i : Fin N ↦ cuts j.castSucc ≤ i.val ∧ i.val + 1 < cuts j.succ))
        let crossings := Finset.univ.filter
          (fun i : Fin N ↦ i.val + 1 ∈
            ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
        let Y := Φ.partialHamiltonian crossings
        let Ksites := interval (N + 1) (a + 2 * ell) (b + 1)
        let eK := intervalShiftOrderIso
          (hab.trans (Nat.le_succ b))
          (Nat.succ_le_succ ((Nat.le_add_right b (2 * ell)).trans hb))
        let J := interval (N + 1) (a + ell) (b + ell + 1)
        let eJ := intervalShiftOrderIso
          ((Nat.add_le_add_right ((Nat.le_add_right a (2 * ell)).trans hab) ell).trans
            (Nat.le_succ (b + ell)))
          (Nat.succ_le_succ ((Nat.add_le_add_left
            (Nat.le_mul_of_pos_left ell Nat.zero_lt_two) b).trans hb))
        let beta := fun _ : Fin (N + 1) ↦ Fin q
        let midConfig := ManyBody.RegionConfig beta J
        let extConfig := ManyBody.ComplConfig beta J
        let Tm := Entropy.regionTensorCoordinates q J
        let heatWeight := t * (2 : ℝ) ^ (m + 1)
        let clusterBase := 2 * (Real.exp (1 / 3 : ℝ) - 1)
        let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
          Real.log (Real.log (1 + xi / heatWeight))) / (-Real.log clusterBase)⌉₊
        let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
        (((bond + 2) ^ k : ℕ) : ℝ) ≤
          Real.exp (11 * (ell : ℝ) ^ 2 * (10 * Real.log ((N : ℝ) + 2) + 101 * S) *
            Real.log (q : ℝ)) ∧
        ∃ (e : Fin 5 → ℝ) (x : (Fin (N + 1) → Fin q) → ℂ) (E : ℝ),
          star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
          (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧ 0 ≤ E ∧ E ≤ 4 ∧
          let H := Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1
          (∃ z : (Fin (N + 1) → Fin q) → ℂ, star z ⬝ᵥ z = 1 ∧ H *ᵥ z = (E : ℂ) • z ∧
            (H - (E : ℂ) • 1).PosSemidef) ∧
          ∃ (bH : OrthonormalBasis (Fin (N + 1) → Fin q) ℂ
              (EuclideanSpace ℂ (Fin (N + 1) → Fin q)))
            (aH : (Fin (N + 1) → Fin q) → ℝ),
            (∀ v, toEuclideanCLM (n := Fin (N + 1) → Fin q) (𝕜 := ℂ) H (bH v) =
              (aH v : ℂ) • bH v) ∧
          ∃ (Acore : Fin ((b + 1) - (a + 2 * ell)) → MPOTensor q bond)
            (C : Fin (m + 1) → Matrix (Fin bond) (Fin bond) ℂ),
            let Z := fun z : ℂ ↦ MPOTensor.traceChainOperator Acore
              (∑ j : Fin (m + 1), z ^ j.val • C j)
            let Zphys := fun z : ℂ ↦ ManyBody.place (X := fun _ ↦ Fin q) Ksites
              (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding (Z z))
            ∃ (n : ℕ) (W : Fin n → Matrix midConfig midConfig ℂ),
              n ≤ Dc ∧
              (∀ i, IsOpenMPS ((b + ell + 1) - (a + ell)) (q * q)
                ((bond + 2) ^ k) (fun w ↦ W i
                  (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).1)
                  (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).2))) ∧
              ∀ (p : Fin 5 → ℝ)
                (_hp0 : ∀ j : Fin 5, j ∈ Sbulk → e j - 10 ≤ p j)
                (_hp1 : ∀ j : Fin 5, j ∈ Sbulk → p j ≤ e j),
                let z := Real.exp ((p 2 - e 2) / t)
                let Fraw : Fin 5 → Matrix (Fin (N + 1) → Fin q)
                    (Fin (N + 1) → Fin q) ℂ := fun j ↦ (p j : ℂ) • 1 +
                  cfc (Real.softTruncation t m) (A j - (p j : ℂ) • 1)
                let G : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
                  (∑ j, ((if j ∈ Sbulk then Fraw j else A j) - (e j : ℂ) • 1)) + Y
                let Ghat : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
                  G - Fraw 2 + (p 2 : ℂ) • 1 + Zphys (z : ℂ)
                ∃ (hGhat : Ghat.IsHermitian),
                  ‖G - Ghat‖ ≤ xi ∧ ‖Ghat‖ ≤ Msoft + xi ∧ ‖Ghat‖ ≤ 31 * (ell : ℝ) ∧
                  ∀ eta : ℝ, 0 ≤ eta → eta ≤ etaMax →
                    ∃ (Thi Tlo : Submodule ℂ (EuclideanSpace ℂ (Fin (N + 1) → Fin q)))
                      (Delta : ℝ),
                      0 ≤ Delta ∧ Tlo ≤ Thi ∧
                      Submodule.IsCloseTo (1 / 200)
                        (Submodule.spectralSpanLE bH aH (E + eta)) Thi ∧
                      Submodule.IsCloseTo (1 / 200) Tlo
                        (Submodule.spectralSpanLE bH aH (E + eta - 3 * w)) ∧
                      (Dc : ℝ) ^ 12 * Delta < 1 / 100000 ∧
                      ∀ (Ssub : Submodule ℂ (EuclideanSpace ℂ midConfig)) (delta : ℝ),
                        Submodule.IsViable (F := EuclideanSpace ℂ extConfig) delta Ssub
                          (Thi.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
                        let grow := ⨆ i : Fin n, Ssub.map
                          (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := midConfig) (W i)).toLinearMap
                        Module.finrank ℂ grow ≤ n * Module.finrank ℂ Ssub ∧
                          Submodule.IsViable (F := EuclideanSpace ℂ extConfig)
                            (Delta / (1 - delta) ^ 2) grow
                            (Tlo.map Tm.toLinearEquiv.toLinearMap))) := by
  classical
  intro S ell m t k Dc Msoft xi
  obtain ⟨_, hell100, _, _, hM_lo, hM_hi, hxi_pos, hxi_one, hxi_eq,
    ht_floor, hT_floor, hlogD, hres, hcontr⟩ := fourthOrder_scalar_calibration hq hw hw1 hetaMax
  change etaMax + 34 ≤ Msoft at hM_lo
  change Msoft ≤ 30 * (ell : ℝ) at hM_hi
  change 0 < xi at hxi_pos
  change xi ≤ 1 at hxi_one
  change xi = w ^ 4 / (80000 * (Msoft + 8)) at hxi_eq
  change Real.log (Dc : ℝ) ≤ 581 * (ell : ℝ) * S at hlogD
  have hell1 : 1 ≤ ell := by omega
  have hk1 : 1 ≤ k := Nat.one_le_pow 2 ell hell1
  have hell100R : (100 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell100
  have hscale : 3 * (m : ℝ) ≤ t := by
    dsimp only [m, t]; norm_num; linarith only [hell100R]
  have hDpos : (0 : ℝ) < (Dc : ℝ) := by
    have : 1 ≤ Dc := by
      dsimp only [Dc]
      exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (by dsimp only [k]; positivity) _)
    exact_mod_cast this
  have hDexp : (Dc : ℝ) ≤ Real.exp (581 * (ell : ℝ) * S) := by
    rw [← Real.exp_log hDpos]
    exact Real.exp_le_exp.mpr hlogD
  have hMxi : Msoft + xi ≤ 31 * (ell : ℝ) := by
    linarith only [hM_hi, hxi_one, hell100R]
  refine ⟨hell100, hxi_pos, hDexp, hMxi, ?_⟩
  intro N a b hab hb Φ h0 h1 resultType
  unfold resultType
  intro Sbulk cuts A crossings Y Ksites eK J eJ beta midConfig extConfig Tm
    heatWeight clusterBase order bond
  have hbond_bound := (fourthOrder_cluster_order_and_bond (N := N) hq hw hw1 hetaMax).2
  refine ⟨hbond_bound, ?_⟩
  obtain ⟨e, x, E, hx, hxe, he, hE0, hE4, hground, bH, aH, hEigH, Acore, C, hrest⟩ :=
    exists_efficient_soft_low_density_family q ell m k t xi hq hell1 (by decide) hk1 hscale
      hxi_pos N a b hab hb Φ h0 h1
  refine ⟨e, x, E, hx, hxe, he, hE0, hE4, hground, bH, aH, hEigH, Acore, C, ?_⟩
  intro Z Zphys
  obtain ⟨n, W, hnD, hWbond, hcenter⟩ := hrest
  refine ⟨n, W, hnD, hWbond, ?_⟩
  intro p hpl hpu z Fraw G Ghat
  obtain ⟨hGhat, hError, hNorm, mu0, hmu30, hmuE, hwins⟩ := hcenter p hpl hpu
  refine ⟨hGhat, hError, hNorm, hNorm.trans hMxi, ?_⟩
  intro eta heta0 hetaMax_le
  by_cases h3w : 3 * w ≤ eta
  · let T := 2 * (etaMax + 44) + 8 * Real.log (192 / (w ^ 2 / (2000000 * (8 * etaMax + 24))))
    change 2 * (etaMax + 44) ≤ t at ht_floor
    change 2 * (etaMax + 44) ≤ T at hT_floor
    have hCc4 : (crossings.card : ℝ) ≤ 4 := by
      have hc : crossings.card ≤ 4 := by
        calc crossings.card
            ≤ ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ).card :=
              Finset.card_le_card_of_injOn (fun i : Fin N ↦ i.val + 1)
                (fun i hi ↦ by
                  exact Finset.mem_coe.mpr (Finset.mem_filter.mp hi).2)
                (fun i _ j _ hij ↦ Fin.ext (by simpa using hij))
          _ ≤ 4 := Finset.card_le_four
      exact_mod_cast hc
    have hGnorm : ‖G‖ ≤ Msoft + 2 := by
      change ‖Ghat‖ ≤ Msoft + xi at hNorm
      have htri : ‖G‖ ≤ ‖Ghat‖ + ‖G - Ghat‖ := by
        simpa [sub_add_cancel] using norm_add_le (G - Ghat) Ghat |>.trans_eq (add_comm _ _)
      linarith only [htri, hNorm, hError, hxi_one]
    let rho1 := 3 * ((8 * (crossings.card : ℝ)) * Real.exp (-(T - 2 * (eta - 3 * w + 30 +
      3 * (crossings.card : ℝ) + 2)) / 8) + (t / (m : ℝ)) * (T / t) ^ m)
    obtain ⟨hhwin, hUt, hUT, hTorig, hrho1_nn : 0 ≤ rho1, hrho1_half : rho1 ≤ w / 2,
        hrho1_lt : rho1 < w, hLossHi, hLossLo⟩ :=
      fourthOrder_band_window_scalars (m := m) (C := (crossings.card : ℝ)) (T := T)
        (mu0 := mu0) hw hw1 hetaMax heta0 hetaMax_le h3w (Nat.cast_nonneg _) hCc4 ht_floor
        hT_floor hres hM_lo hGnorm hxi_pos hxi_one hxi_eq.le hmu30 hmuE hE4
    obtain ⟨hTle, hHi_raw, hLo_raw, hViab⟩ :=
      hwins eta T _ w hhwin hw h3w hUt hUT hTorig hrho1_lt
    have hstrict := hcontr (mu0 + eta - 2 * w + rho1) (mu0 + eta - w)
      (by linarith only [hmu30, h3w, hw, hrho1_nn])
      (by linarith only [hmuE, hE4, hetaMax_le, hw, hrho1_lt])
      (by linarith only [hrho1_half])
    refine ⟨Submodule.spectralSpanLE hGhat.eigenvectorBasis hGhat.eigenvalues (mu0 + eta - w),
      Submodule.spectralSpanLE hGhat.eigenvectorBasis hGhat.eigenvalues (mu0 + eta - 2 * w + rho1),
      (2 * Real.exp (-2 * (k : ℝ) *
        Real.sqrt (((mu0 + eta - w) - (mu0 + eta - 2 * w + rho1)) /
          (Msoft + xi - (mu0 + eta - 2 * w + rho1))))) ^ 2,
      sq_nonneg _, hTle, hHi_raw.of_le hLossHi,
      by
        have hEq : E + eta - 3 * w = E + (eta - 3 * w) := by ring
        exact hEq ▸ hLo_raw.of_le hLossLo, hstrict, hViab⟩
  · push Not at h3w
    obtain ⟨_, _, _, hHmin⟩ := hground
    exact trivial_window_of_lt_three_w (Dc := Dc) hHmin bH aH hEigH h3w Tm W

/-! ## Sharp Theorem 5.9 (LD) and Theorem 5.8 (DG) corollaries -/

open Classical in
/-- **Sharp fourth-order Theorem 5.9 (`(LD)`) scaling:** at the shrinking buffer
`w(N) = min 1 (μ / (3 log(N+2)))`, for every chain length `N`, with doubly-logarithmic factor
`S(N) = fourthOrderLogScale q (shrinkingBuffer mu N) etaMax`, the parameters of
`fourthOrder_soft_family_core` obey:
* `D(N) ≤ exp(C_D * (log(N+2) / μ) * S(N)³)` (`e^{\tilde O(\frac{\log n}{\mu} \log^3 q)}`),
* `Msoft + xi ≤ C_M * (log(N+2) / μ) * S(N)²` (`\tilde O(\log(n) / μ)`, bounding `‖Ghat‖`),
* `(bond(N) + 2) ^ k(N) ≤ exp(C_B * (log³(N+2) / μ²) * log q * S(N)⁵)` (`e^{\tilde O(\log^3 n)}`).
Combined with `fourthOrder_soft_family_core`, this gives the full `1 / 200`-closeness, viability
improvement, and strict `D(N)¹² Δ < 10⁻⁵` contraction for every `0 ≤ η ≤ η_max` in ALVV,
arXiv:1602.08828v2, Theorem `t:aisgaplessefficient`, lines 1424–1437. -/
theorem exists_sharp_fourthOrder_low_density_family
    (q : ℕ) (hq : 2 ≤ q) (mu : ℝ) (hmu : 0 < mu) (etaMax : ℝ) (hetaMax : 0 ≤ etaMax) :
    ∃ C_D C_B C_M : ℝ, 0 < C_D ∧ 0 < C_B ∧ 0 < C_M ∧
      ∀ N : ℕ,
        let w := shrinkingBuffer mu N
        let S := fourthOrderLogScale q w etaMax
        let ell := fourthOrderEll q w etaMax
        let m : ℕ := 4
        let t := 3 * (ell : ℝ)
        let k := ell ^ 2
        let Dc := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
        let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
        let xi := min 1 (w ^ 4 / (80000 * (Msoft + 8)))
        let L := Real.log ((N : ℝ) + 2)
        let heatWeight := t * (2 : ℝ) ^ (m + 1)
        let clusterBase := 2 * (Real.exp (1 / 3 : ℝ) - 1)
        let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
          Real.log (Real.log (1 + xi / heatWeight))) / (-Real.log clusterBase)⌉₊
        let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
        0 < w ∧ w ≤ 1 ∧ 3 * w ≤ mu / L ∧
        (mu ≤ 3 * L → 3 * w = mu / L) ∧
        (Dc : ℝ) ≤ Real.exp (C_D * (L / mu) * S ^ 3) ∧
        Msoft + xi ≤ C_M * (L / mu) * S ^ 2 ∧
        (((bond + 2) ^ k : ℕ) : ℝ) ≤
          Real.exp (C_B * (L ^ 3 / mu ^ 2) * Real.log (q : ℝ) * S ^ 5) := by
  let K : ℝ := (20000000000 : ℝ) * (etaMax + 3) ^ 2 * (2 * mu + 3)
  have hK : 0 < K := by positivity
  refine ⟨581 * K, 11 * K ^ 2 * (10 + 202), 31 * K, by positivity, by positivity, by positivity,
    fun N ↦ ?_⟩
  intro w S ell m t k Dc Msoft xi L heatWeight clusterBase order bond
  obtain ⟨hw, hw1, h3w, h3weq, -⟩ := shrinkingBuffer_bounds hmu N
  obtain ⟨hS20, _, _, hell_hi, -, -, -, -, -, -, -, -, -, -⟩ :=
    fourthOrder_scalar_calibration hq hw hw1 hetaMax
  obtain ⟨-, -, hDexp, hMxi, _⟩ := fourthOrder_soft_family_core q hq w hw hw1 etaMax hetaMax
  have hL : (1 / 2 : ℝ) ≤ L :=
    (by linarith only [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) N]))
  have hinvw : w⁻¹ ≤ (2 * mu + 3) * (L / mu) := by
    rcases min_choice 1 (mu / (3 * L)) with h | h
    · change (min 1 (mu / (3 * L)))⁻¹ ≤ (2 * mu + 3) * (L / mu)
      rw [h, inv_one]
      have h1 : 1 ≤ 2 * L := by linarith only [hL]
      have h2 : (2 * mu + 3) * (L / mu) = 2 * L + 3 * (L / mu) := by field_simp [hmu.ne']
      rw [h2]; linarith only [h1, (by positivity : 0 ≤ 3 * (L / mu))]
    · change (min 1 (mu / (3 * L)))⁻¹ ≤ (2 * mu + 3) * (L / mu)
      rw [h, inv_div]
      have h2 : (2 * mu + 3) * (L / mu) = 2 * L + 3 * L / mu := by field_simp [hmu.ne']
      rw [h2]; linarith only [hL]
  have hell_L : (ell : ℝ) ≤ K * (L / mu) * S ^ 2 := by
    calc (ell : ℝ)
        ≤ (20000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 * w⁻¹ := by
          simpa [div_eq_mul_inv] using hell_hi
      _ ≤ (20000000000 : ℝ) * (etaMax + 3) ^ 2 * S ^ 2 * ((2 * mu + 3) * (L / mu)) :=
          mul_le_mul_of_nonneg_left hinvw (by positivity)
      _ = K * (L / mu) * S ^ 2 := by dsimp only [K]; ring
  refine ⟨hw, hw1, h3w, h3weq, ?_, ?_, ?_⟩
  · refine hDexp.trans (Real.exp_le_exp.mpr ?_)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hell_L (by norm_num : (0 : ℝ) ≤ 581)) (by linarith only [hS20])
    linarith only [hmul, show 581 * (K * (L / mu) * S ^ 2) * S = 581 * K * (L / mu) * S ^ 3 by ring]
  · refine hMxi.trans ?_
    have := mul_le_mul_of_nonneg_left hell_L (by norm_num : (0 : ℝ) ≤ 31)
    linarith only [this, show 31 * (K * (L / mu) * S ^ 2) = 31 * K * (L / mu) * S ^ 2 by ring]
  · have hbb := (fourthOrder_cluster_order_and_bond (N := N) hq hw hw1 hetaMax).2
    refine hbb.trans (Real.exp_le_exp.mpr ?_)
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith only [hqR])
    have hell2 : (ell : ℝ) ^ 2 ≤ K ^ 2 * (L ^ 2 / mu ^ 2) * S ^ 4 := by
      have hpow := pow_le_pow_left₀ (by positivity) hell_L 2
      simpa [mul_pow, div_pow, ← pow_mul] using hpow
    have hlin : 10 * L + 101 * S ≤ (10 + 202) * L * S := by
      have hS1 : 1 ≤ S := by linarith only [hS20]
      nlinarith only [hL, hS1, hS20]
    have h1 := mul_le_mul hell2 hlin (by linarith only [hL, hS20]) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 11)) hlogq0
    linarith only [h2, show 11 * (K ^ 2 * (L ^ 2 / mu ^ 2) * S ^ 4 * ((10 + 202) * L * S)) *
        Real.log (q : ℝ) =
        11 * K ^ 2 * (10 + 202) * (L ^ 3 / mu ^ 2) * Real.log (q : ℝ) * S ^ 5 by ring]

open Classical in
/-- **Sharp fourth-order Theorem 5.8 (`(DG)`) scaling:** at a fixed gap buffer `w = min 1 (γ / 4)`,
the length scale `ℓ`, family count `D`, and norm ceiling `Msoft + xi` (bounding `‖Ghat‖` in
`fourthOrder_soft_family_core`) are independent of the chain length `N`, while the member MPO bond
grows polynomially in `N + 2` with degree at most `P_B * (1 + 4 / γ)² * log q * S⁴` (where
`P_B = 110 * K²` depends only on `η_max`):
* `D ≤ exp(C_D * (1 + 4 / γ) * S³)`,
* `Msoft + xi ≤ C_M * (1 + 4 / γ) * S²`,
* `(bond(N) + 2) ^ k ≤ C_B * (N + 2) ^ (P_B * (1 + 4 / γ)² * log q * S⁴)`.
ALVV, arXiv:1602.08828v2, Theorem `t:aisefficient`, lines 1373–1420. -/
theorem exists_sharp_fourthOrder_gapped_family
    (q : ℕ) (hq : 2 ≤ q) (gamma : ℝ) (hgamma : 0 < gamma) (etaMax : ℝ) (hetaMax : 0 ≤ etaMax) :
    let w := min 1 (gamma / 4)
    let S := fourthOrderLogScale q w etaMax
    let ell := fourthOrderEll q w etaMax
    let m : ℕ := 4
    let t := 3 * (ell : ℝ)
    let k := ell ^ 2
    let Dc := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
    let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
    let xi := min 1 (w ^ 4 / (80000 * (Msoft + 8)))
    ∃ C_D C_M C_B P_B : ℝ, 0 < C_D ∧ 0 < C_M ∧ 0 < C_B ∧ 0 < P_B ∧
      (Dc : ℝ) ≤ Real.exp (C_D * (1 + 4 / gamma) * S ^ 3) ∧
      Msoft + xi ≤ C_M * (1 + 4 / gamma) * S ^ 2 ∧
      ∀ N : ℕ,
        let heatWeight := t * (2 : ℝ) ^ (m + 1)
        let clusterBase := 2 * (Real.exp (1 / 3 : ℝ) - 1)
        let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
          Real.log (Real.log (1 + xi / heatWeight))) / (-Real.log clusterBase)⌉₊
        let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
        (((bond + 2) ^ k : ℕ) : ℝ) ≤
          C_B * ((N : ℝ) + 2) ^ (P_B * (1 + 4 / gamma) ^ 2 * Real.log (q : ℝ) * S ^ 4) := by
  intro w S ell m t k Dc Msoft xi
  have hw : 0 < w := lt_min zero_lt_one (by positivity)
  have hw1 : w ≤ 1 := min_le_left _ _
  obtain ⟨hS20, _, _, hell_hi, -, -, -, -, -, -, -, -, -, -⟩ :=
    fourthOrder_scalar_calibration hq hw hw1 hetaMax
  obtain ⟨-, -, hDexp, hMxi, -⟩ := fourthOrder_soft_family_core q hq w hw hw1 etaMax hetaMax
  have hinvw : w⁻¹ ≤ 1 + 4 / gamma := by
    rcases min_choice 1 (gamma / 4) with h | h
    · change (min 1 (gamma / 4))⁻¹ ≤ 1 + 4 / gamma
      rw [h, inv_one]; linarith only [(by positivity : 0 < 4 / gamma)]
    · change (min 1 (gamma / 4))⁻¹ ≤ 1 + 4 / gamma
      rw [h, inv_div]; linarith only
  let K : ℝ := (20000000000 : ℝ) * (etaMax + 3) ^ 2
  have hell_g : (ell : ℝ) ≤ K * (1 + 4 / gamma) * S ^ 2 := by
    calc (ell : ℝ)
        ≤ K * S ^ 2 * w⁻¹ := by simpa [K, div_eq_mul_inv] using hell_hi
      _ ≤ K * S ^ 2 * (1 + 4 / gamma) := mul_le_mul_of_nonneg_left hinvw (by positivity)
      _ = K * (1 + 4 / gamma) * S ^ 2 := by ring
  let C_B : ℝ := Real.exp (1111 * (ell : ℝ) ^ 2 * S * Real.log (q : ℝ))
  refine ⟨581 * K, 31 * K, C_B, 110 * K ^ 2, by positivity, by positivity,
    Real.exp_pos _, by positivity, ?_, ?_, ?_⟩
  · refine hDexp.trans (Real.exp_le_exp.mpr ?_)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hell_g (by norm_num : (0 : ℝ) ≤ 581)) (by linarith only [hS20])
    linarith only [hmul, show 581 * (K * (1 + 4 / gamma) * S ^ 2) * S =
      581 * K * (1 + 4 / gamma) * S ^ 3 by ring]
  · refine hMxi.trans ?_
    have := mul_le_mul_of_nonneg_left hell_g (by norm_num : (0 : ℝ) ≤ 31)
    linarith only [this, show 31 * (K * (1 + 4 / gamma) * S ^ 2) =
      31 * K * (1 + 4 / gamma) * S ^ 2 by ring]
  · intro N heatWeight clusterBase order bond
    have hbb := (fourthOrder_cluster_order_and_bond (N := N) hq hw hw1 hetaMax).2
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith only [hqR])
    have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hL0 : 0 ≤ Real.log ((N : ℝ) + 2) :=
      Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) N])
    have hell2 : (ell : ℝ) ^ 2 ≤ K ^ 2 * (1 + 4 / gamma) ^ 2 * S ^ 4 := by
      have hpow := pow_le_pow_left₀ (by positivity) hell_g 2
      simpa [mul_pow, ← pow_mul] using hpow
    rw [Real.rpow_def_of_pos hN2, ← Real.exp_add]
    refine hbb.trans (Real.exp_le_exp.mpr ?_)
    have hexp_split :
        11 * (ell : ℝ) ^ 2 * (10 * Real.log ((N : ℝ) + 2) + 101 * S) * Real.log (q : ℝ) =
        1111 * (ell : ℝ) ^ 2 * S * Real.log (q : ℝ) +
          Real.log ((N : ℝ) + 2) * (110 * (ell : ℝ) ^ 2 * Real.log (q : ℝ)) := by ring
    rw [hexp_split]
    have hdeg : 110 * (ell : ℝ) ^ 2 * Real.log (q : ℝ) ≤
        110 * K ^ 2 * (1 + 4 / gamma) ^ 2 * Real.log (q : ℝ) * S ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hell2 (by norm_num : (0 : ℝ) ≤ 110)) hlogq0
      linarith only [h1, show 110 * (K ^ 2 * (1 + 4 / gamma) ^ 2 * S ^ 4) * Real.log (q : ℝ) =
        110 * K ^ 2 * (1 + 4 / gamma) ^ 2 * Real.log (q : ℝ) * S ^ 4 by ring]
    have hmul := mul_le_mul_of_nonneg_left hdeg hL0
    linarith only [hmul]

end TNLean.MPS.AreaLaw.ALVV
