/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.EfficientSoftLowDensityFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.EfficientSoftLowDensitySharpParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.EfficientSoftLowDensityShrinkingBuffer
import QICLean.Spectral.Perturbation.ResidualComparison

/-!
# Sharp calibrated efficient soft improving family for low-density spectra

Instantiates `exists_efficient_soft_low_density_family` with the decoupled calibration of
`EfficientSoftLowDensitySharpParameters`, achieving the exact polylogarithmic and
quasi-polynomial exponents of ALVV, arXiv:1602.08828v2, `t:aisgaplessefficient`,
lines 1424–1457, together with the strict Chebyshev contraction `D¹² Δ < 10⁻⁵` and the global
ground-energy approximation `|E - μ̂| < 1 / 2` for the represented soft approximant `Ghat`.

For any declared band ceiling `η_max ≥ 0`, there exist constants `C_M, C_D > 0` depending only
on `η_max` (independent of `q`, `μ`, and `N`) and, for each `q ≥ 2` and `μ > 0`, a constant
`C_B > 0` independent of `N`, such that at the shrinking buffer
`w(N) = min 1 (μ / (3 log (N + 2)))` with `r = max 1 (log (N + 2) / μ)`:
* `‖Ghat‖ ≤ C_M r (log q + log r + 1)²` (exact `\tilde O(log N / μ)`),
* `log D ≤ C_D r (log q + log r + 1)³` (exact `D = exp (\tilde O((log N / μ) log³ q))`),
* `log ((bond + 2) ^ k) ≤ C_B (log (N + 2))³ (log (log (N + 3)) + 1)⁴`
  (exact `exp (\tilde O(log³ N))`),
* `1 / 200` closeness on both windows and viability improvement with strict `D¹² Δ < 10⁻⁵`
  for every `3 w(N) ≤ η ≤ η_max`, and
* global ground-energy error `|E - μ̂| < 1 / 2` for the attained minimum eigenvalue `μ̂` of `Ghat`.

**Scope restriction (lower band edge, local regional energy, and running time):** the lower
band edge `3 w(N) ≤ η` is retained, the soft order is logarithmic rather than the source's
fourth-order choice `t' = 4`, the global energy bound `|E - μ̂| < 1 / 2` concerns the full
represented approximant `Ghat` rather than the source's local regional minimal energy
`|ε_M - \tilde ε_M| < 1 / 2` (whose printed proof used the refuted uniform `eq:exp-approx-0`),
and the running-time claim is not formalized. See
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex` and
`docs/paper-gaps/alvv16_soft_regional_residuals.tex`.
-/

open ManyBody (interval)
open Matrix QuantumCircuit
open scoped BigOperators Kronecker TensorProduct Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

private lemma card_four_crossings_sharp_le (N a b ell : ℕ) :
    (Finset.univ.filter (fun i : Fin N ↦ i.val + 1 ∈
      ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))).card ≤ 4 := by
  calc (Finset.univ.filter (fun i : Fin N ↦ i.val + 1 ∈
        ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))).card
      ≤ ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ).card :=
        Finset.card_le_card_of_injOn (fun i : Fin N ↦ i.val + 1)
          (fun i hi ↦ by simpa using hi)
          (fun i _ j _ hij ↦ Fin.ext (by simpa using hij))
    _ ≤ 4 := Finset.card_le_four

private lemma opNorm_toEuclideanCLM_domRestrict_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (S : Submodule ℂ (EuclideanSpace ℂ n)) :
    ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M).domRestrict S‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) (fun v ↦ ?_)
  have h := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M).le_opNorm v.val
  rwa [Matrix.l2_opNorm_toEuclideanCLM] at h

open Classical in
/-- **Global ground-energy approximation for the represented five-region soft approximant.**
Under the five-region three-bulk soft replacement, if the barrier cutoff `T` and scale `t`
satisfy `88 ≤ t, T` and control the `η = 0` reverse residual by `ρ`, then every Hermitian
operator `Ghat` within operator norm `ξ` of the exact soft Hamiltonian `G` has an attained
minimum eigenvalue `μ̂` satisfying `|E - μ̂| ≤ ρ + ξ`, where `E` is the attained ground energy
of the centered original Hamiltonian `H`. Auxiliary to ALVV, arXiv:1602.08828v2,
`t:aisgaplessefficient`, lines 1424–1457. -/
theorem global_groundEnergy_error_of_five_region_soft_approximant
    {N q ell m : ℕ} {t T xi rho E : ℝ}
    (hq : 2 ≤ q) (hell : 1 ≤ ell) (hm : 2 ≤ m)
    (ht88 : 88 ≤ t) (hT88 : 88 ≤ T)
    {a b : ℕ} (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ N)
    (Φ : ManyBody.BondInteraction (N + 1) q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (e : Fin 5 → ℝ) (x z : (Fin (N + 1) → Fin q) → ℂ)
    (hx : star x ⬝ᵥ x = 1)
    (hxe : ∀ j : Fin 5,
      let cuts : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, N + 1]
      Φ.partialHamiltonian (Finset.univ.filter
        (fun i : Fin N ↦ cuts j.castSucc ≤ i.val ∧ i.val + 1 < cuts j.succ)) *ᵥ x =
        (e j : ℂ) • x)
    (he : ∀ j : Fin 5,
      let cuts : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, N + 1]
      (Φ.partialHamiltonian (Finset.univ.filter
        (fun i : Fin N ↦ cuts j.castSucc ≤ i.val ∧ i.val + 1 < cuts j.succ)) -
        (e j : ℂ) • 1).PosSemidef)
    (hz : star z ⬝ᵥ z = 1)
    (hHz : (Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1) *ᵥ z = (E : ℂ) • z)
    (hE : ((Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1) - (E : ℂ) • 1).PosSemidef)
    (p : Fin 5 → ℝ)
    (hp0 : ∀ j : Fin 5, j ∈ ({0, 2, 4} : Finset (Fin 5)) → e j - 10 ≤ p j)
    (hp1 : ∀ j : Fin 5, j ∈ ({0, 2, 4} : Finset (Fin 5)) → p j ≤ e j)
    (Ghat : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hGhat : Ghat.IsHermitian)
    (hR : 3 * (32 * Real.exp (-(T - 88) / 8) + (t / (m : ℝ)) * (T / t) ^ m) ≤ rho)
    (herr :
      let Sbulk : Finset (Fin 5) := {0, 2, 4}
      let cuts : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, N + 1]
      let A : Fin 5 → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
        fun j ↦ Φ.partialHamiltonian (Finset.univ.filter
          (fun i : Fin N ↦ cuts j.castSucc ≤ i.val ∧ i.val + 1 < cuts j.succ))
      let crossings := Finset.univ.filter
        (fun i : Fin N ↦ i.val + 1 ∈
          ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
      let Y := Φ.partialHamiltonian crossings
      let Fraw : Fin 5 → Matrix (Fin (N + 1) → Fin q)
          (Fin (N + 1) → Fin q) ℂ := fun j ↦ (p j : ℂ) • 1 +
        cfc (Real.softTruncation t m) (A j - (p j : ℂ) • 1)
      let G := (∑ j, ((if j ∈ Sbulk then Fraw j else A j) - (e j : ℂ) • 1)) + Y
      ‖G - Ghat‖ ≤ xi) :
    ∃ muHat : ℝ,
      (∃ v : (Fin (N + 1) → Fin q) → ℂ, star v ⬝ᵥ v = 1 ∧ Ghat *ᵥ v = (muHat : ℂ) • v ∧
        (Ghat - (muHat : ℂ) • 1).PosSemidef) ∧
      |E - muHat| ≤ rho + xi := by
  let _ : Nonempty (Fin (N + 1) → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have ht : 0 < t := by linarith only [ht88]
  obtain ⟨hJ, e', x', z', E', hx', hxe', he', hz', hHz', hE', _hE0', _hEC', _hH',
      _bH', _aH', _hEigH', hfamily⟩ :=
    exists_five_region_soft_representation (N := N) (q := q)
      (k1 := a + 1) (k2 := a + 2 * ell) (k3 := b + 1) (k4 := b + 2 * ell)
      (by omega) (by omega) (by omega) (by omega) (by omega) Φ h0 h1
  have he_eq : e' = e := by
    funext j
    exact Matrix.groundEnergy_eq_of_normalized_eigenvectors _ (e' j) (e j) x' x
      (hxe' j) hx' (hxe j) hx (he' j) (he j)
  subst he_eq
  have hE_eq : E' = E :=
    Matrix.groundEnergy_eq_of_normalized_eigenvectors _ E' E z' z hHz' hz' hHz hz hE' hE
  subst hE_eq
  let Sbulk : Finset (Fin 5) := {0, 2, 4}
  obtain ⟨mu, w, hG, _hBpos, _hGH, hw, hGw, hGlow, _hmuD, _hmuE, _hmuC,
      _bG, _aG, _hEigG, _hfwd, _hrev, hwins, _hmpo⟩ :=
    hfamily Sbulk p t m hp0 hp1 ht hm
  have hSbulk : (Sbulk.card : ℝ) = 3 := by norm_num [Sbulk]
  have hC4 : ((Finset.univ.filter (fun i : Fin N ↦ i.val + 1 ∈
      ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))).card : ℝ) ≤ 4 := by
    exact_mod_cast hJ
  have hU88 : 2 * (0 + 10 * (Sbulk.card : ℝ) + 3 * ((Finset.univ.filter (fun i : Fin N ↦
      i.val + 1 ∈ ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))).card : ℝ) + 2) ≤ 88 := by
    rw [hSbulk]; linarith only [hC4]
  obtain ⟨hEmu0, hEmu_raw, -, -⟩ := hwins 0 T 1 1 le_rfl one_pos one_pos
    (hU88.trans ht88) (hU88.trans hT88) (by linarith only [hC4, hT88])
  have hEmu : E' - mu ≤ rho := by
    rw [hSbulk] at hEmu_raw
    exact hEmu_raw.trans (soft_residual_le_of_floor_le hC4 (by linarith only [hC4]) hR)
  have hGmin : minEigenvalue hG = mu := by
    have h0' := hG.minEigenvalue_eq_add_of_centered_ground 0 mu w hw
      (by simpa only [Complex.ofReal_zero, zero_smul, sub_zero] using hGw)
      (by simpa only [Complex.ofReal_zero, zero_smul, sub_zero] using hGlow)
    simpa only [add_zero] using h0'
  have hdiff1 : minEigenvalue hG - minEigenvalue hGhat ≤ xi := by
    refine Matrix.IsHermitian.minEigenvalue_sub_le_of_spectralSpanLE_residual _ Ghat hG hGhat
      0 xi le_rfl ?_
    exact (opNorm_toEuclideanCLM_domRestrict_le _ _).trans herr
  have hdiff2 : minEigenvalue hGhat - minEigenvalue hG ≤ xi := by
    refine Matrix.IsHermitian.minEigenvalue_sub_le_of_spectralSpanLE_residual Ghat _ hGhat hG
      0 xi le_rfl ?_
    refine (opNorm_toEuclideanCLM_domRestrict_le _ _).trans ?_
    rwa [norm_sub_rev]
  obtain ⟨i, hi⟩ := minEigenvalue_achieved hGhat
  refine ⟨minEigenvalue hGhat, ⟨⇑(hGhat.eigenvectorBasis i), ?_, ?_,
    sub_minEigenvalue_smul_one_posSemidef hGhat⟩, ?_⟩
  · have h := hGhat.eigenvectorBasis.inner_eq_one i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa only [dotProduct_comm] using h
  · change Ghat *ᵥ ⇑(hGhat.eigenvectorBasis i) =
      (minEigenvalue hGhat : ℂ) • ⇑(hGhat.eigenvectorBasis i)
    rw [hGhat.mulVec_eigenvectorBasis, hi, Complex.coe_smul]
  · rw [abs_le]
    constructor <;> linarith only [hEmu0, hEmu, hGmin, hdiff1, hdiff2]

private lemma mul_reassoc_ell (a b c d e f : ℝ) :
    a * b * ((c * d) * (e ^ 2 * f ^ 2)) = (a * b * c * e ^ 2) * d * f ^ 2 := by ring

private lemma mul_reassoc_count (a b c d e : ℝ) :
    a * ((b * c * d ^ 2) * (e * d)) = (a * b * e) * c * d ^ 3 := by ring

private lemma mul_reassoc_bond (a b c d e f : ℝ) :
    (a * f) * ((b ^ 2 * c ^ 2 * d ^ 4) * (e * c)) = (a * b ^ 2 * f * e) * c ^ 3 * d ^ 4 := by ring

/-- **Sharp shrinking-buffer asymptotic parameter bounds.** Specializing
`exists_sharp_soft_low_density_parameters` to `w(N) = min 1 (μ / (3 log (N + 2)))` yields
norm and count constants `C_M, C_D > 0` depending only on the declared band ceiling `η_max`
(independent of `q`, `μ`, and `N`) and a bond constant `C_B > 0` depending only on `η_max`,
`q`, and `μ` (independent of `N`) achieving `M_soft + ξ ≤ C_M r (log q + log r + 1)²`,
`log D ≤ C_D r (log q + log r + 1)³` with `r = max 1 (log (N + 2) / μ)`, and
`log ((bond + 2) ^ k) ≤ C_B (log (N + 2))³ (log (log (N + 3)) + 1)⁴`. Numerical auxiliary to
ALVV, arXiv:1602.08828v2, `t:aisgaplessefficient`, lines 1424–1457. -/
theorem exists_sharp_shrinking_buffer_parameters (etaMax : ℝ) (hetaMax : 0 ≤ etaMax) :
    ∃ C_M C_D : ℝ, 0 < C_M ∧ 0 < C_D ∧
      ∀ (q : ℕ), 2 ≤ q → ∀ (mu : ℝ), 0 < mu →
        ∃ C_B : ℝ, 0 < C_B ∧
          ∀ N : ℕ,
            let w := shrinkingBuffer mu N
            let L := Real.log ((N : ℝ) + 2)
            let r := max 1 (L / mu)
            ∃ (ell m k : ℕ) (t T xi : ℝ),
              let Bres := sharpSoftResidualBudget w etaMax
              let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
              let D := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
              let d := -Real.log (2 * (Real.exp (1 / 3 : ℝ) - 1))
              let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
                Real.log (Real.log (1 + xi / (t * (2 : ℝ) ^ (m + 1))))) / d⌉₊
              let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
              1 ≤ ell ∧ 2 ≤ m ∧ 1 ≤ k ∧ k = ell ^ 2 ∧
                3 * (m : ℝ) ≤ t ∧ 2 * etaMax + 88 ≤ T ∧ 2 * etaMax + 88 ≤ t ∧
                etaMax + 34 ≤ Msoft ∧ 0 < xi ∧ xi ≤ 1 ∧
                xi = w ^ 4 / (80000 * (Msoft + 8)) ∧
                3 * (32 * Real.exp (-(T - (2 * etaMax + 88)) / 8) +
                  (t / (m : ℝ)) * (T / t) ^ m) ≤ Bres ∧
                Msoft + xi ≤ C_M * r * (Real.log (q : ℝ) + Real.log r + 1) ^ 2 ∧
                Real.log (D : ℝ) ≤ C_D * r * (Real.log (q : ℝ) + Real.log r + 1) ^ 3 ∧
                Real.log (((bond + 2) ^ k : ℕ) : ℝ) ≤
                  C_B * L ^ 3 * (Real.log (Real.log ((N : ℝ) + 3)) + 1) ^ 4 ∧
                ∀ c0 c1 : ℝ, w / 2 ≤ c1 - c0 → -30 ≤ c0 → c0 < Msoft →
                  (D : ℝ) ^ 12 *
                    (2 * Real.exp (-2 * (k : ℝ) *
                      Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2 <
                    1 / 100000 := by
  have hElog1 : 1 ≤ Real.log (etaMax + 3) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (etaMax + 3) :=
        Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_three, hetaMax])
  let Efac : ℝ := (etaMax + 3) * Real.log (etaMax + 3) + 27
  let C_M : ℝ := 12000000000 * Efac
  let C_D : ℝ := 6000000000000 * Efac * (Real.log (etaMax + 3) + 3)
  have hEfac : 0 < Efac := by dsimp only [Efac]; positivity
  refine ⟨C_M, C_D, by dsimp only [C_M]; positivity, by dsimp only [C_D]; positivity, ?_⟩
  intro q hq mu hmu
  have hbase := TNLean.MPS.AreaLaw.softHeat_base_bounds
  let d : ℝ := -Real.log (2 * (Real.exp (1 / 3 : ℝ) - 1))
  have hd : 0 < d := neg_pos.mpr (Real.log_neg hbase.1 hbase.2)
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith only [hqR])
  let K_mu : ℝ := Real.log (q : ℝ) + max 0 (-Real.log mu) + 1
  let K_ell : ℝ := 2000000000 * Efac * (2 + 1 / mu) * K_mu ^ 2
  let K_ord : ℝ := 1 + 2 * (Real.log (etaMax + 3) + Real.log (q : ℝ) + 1) + (6 + 1 / mu)
  let C_B : ℝ := (7 * (88 / d + 1) + 50) * K_ell ^ 2 * Real.log (q : ℝ) * K_ord
  have hKmu : 0 < K_mu := by
    have h0 : 0 ≤ max 0 (-Real.log mu) := le_max_left _ _
    dsimp only [K_mu]; linarith only [hlogq, h0]
  have hKell : 0 < K_ell := by dsimp only [K_ell]; positivity
  have hKord : 0 < K_ord := by dsimp only [K_ord]; positivity
  refine ⟨C_B, by dsimp only [C_B]; positivity, ?_⟩
  intro N w L r
  obtain ⟨hw, hw1, -, -, -⟩ := shrinkingBuffer_bounds hmu N
  obtain ⟨ell, m, k, t, T, xi, hell, hm, hk, hk_eq, hscale, -, hTfloor, htfloor, hMband,
    hxi0, hxi1, hxi_eq, -, -, hRes, hell_up, hMxi_raw, -, hlogD_raw, hcontr, hN⟩ :=
    exists_sharp_soft_low_density_parameters q hq w hw hw1 etaMax hetaMax
  have hL_half : (1 / 2 : ℝ) ≤ L :=
    (by linarith only [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) N]))
  have hL0 : 0 < L := by linarith only [hL_half]
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr_L : r ≤ (2 + 1 / mu) * L := by
    dsimp only [r]; rw [max_le_iff]
    exact ⟨by nlinarith only [hL_half, show 0 < 1 / mu by positivity],
      by nlinarith only [hL0, show L / mu = (1 / mu) * L by ring]⟩
  have hwinv_r : w⁻¹ ≤ 3 * r := by
    rcases min_choice 1 (mu / (3 * L)) with h | h
    · change (min 1 (mu / (3 * L)))⁻¹ ≤ 3 * r; rw [h, inv_one]; linarith only [hr1]
    · change (min 1 (mu / (3 * L)))⁻¹ ≤ 3 * r; rw [h, inv_div]
      have h1 : L / mu ≤ r := le_max_right _ _
      linarith only [h1, show 3 * L / mu = 3 * (L / mu) by ring]
  have hlogw0 : 0 ≤ Real.log w⁻¹ := Real.log_nonneg ((one_le_inv₀ hw).mpr hw1)
  have hlogw_r : Real.log w⁻¹ ≤ 2 + Real.log r := by
    have h1 := Real.log_le_log (inv_pos.mpr hw) hwinv_r
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hr1).ne'] at h1
    have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith only [h1, hlog3]
  set Q := Real.log (q : ℝ) + Real.log r + 1
  have hQ1 : 1 ≤ Q := by
    have hrlog : 0 ≤ Real.log r := Real.log_nonneg hr1
    dsimp only [Q]; linarith only [hlogq, hrlog]
  have hA_Q : Real.log (q : ℝ) + Real.log w⁻¹ + 1 ≤ 3 * Q := by
    dsimp only [Q]; linarith only [hlogw_r, hQ1]
  have hcomb : (etaMax + 3) * Real.log (etaMax + 3) +
      w⁻¹ * (Real.log (q : ℝ) + Real.log w⁻¹ + 1) ^ 2 ≤ Efac * r * Q ^ 2 := by
    have h1 : (etaMax + 3) * Real.log (etaMax + 3) ≤
        (etaMax + 3) * Real.log (etaMax + 3) * (r * Q ^ 2) := by
      have hprod1 : 1 ≤ r * Q ^ 2 := by nlinarith only [hr1, hQ1]
      nlinarith only [hprod1, show 0 ≤ (etaMax + 3) * Real.log (etaMax + 3) by positivity]
    have h2 : w⁻¹ * (Real.log (q : ℝ) + Real.log w⁻¹ + 1) ^ 2 ≤ 27 * r * Q ^ 2 := by
      have hsq : (Real.log (q : ℝ) + Real.log w⁻¹ + 1) ^ 2 ≤ (3 * Q) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hA_Q 2
      have hmul := mul_le_mul hwinv_r hsq (sq_nonneg _) (by positivity)
      linarith only [hmul, show (3 * r) * (3 * Q) ^ 2 = 27 * r * Q ^ 2 by ring]
    dsimp only [Efac]; nlinarith only [h1, h2]
  set LL := Real.log (Real.log ((N : ℝ) + 3)) + 1
  have hlogN3 : 1 < Real.log ((N : ℝ) + 3) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log ((N : ℝ) + 3) :=
        Real.log_lt_log (Real.exp_pos 1)
          (by linarith only [Real.exp_one_lt_three, Nat.cast_nonneg (α := ℝ) N])
  have hll0 : 0 < Real.log (Real.log ((N : ℝ) + 3)) := Real.log_pos hlogN3
  have hlogr_LL : Real.log r ≤ Real.log (Real.log ((N : ℝ) + 3)) + max 0 (-Real.log mu) := by
    rcases le_total (L / mu) 1 with hle | hge
    · rw [show r = 1 from max_eq_left hle, Real.log_one]
      linarith only [hll0, le_max_left (0 : ℝ) (-Real.log mu)]
    · rw [show r = L / mu from max_eq_right hge, Real.log_div hL0.ne' hmu.ne']
      have hLL' : Real.log L ≤ Real.log (Real.log ((N : ℝ) + 3)) :=
        Real.log_le_log hL0 (Real.log_le_log (by positivity)
          (by linarith only [Nat.cast_nonneg (α := ℝ) N]))
      linarith only [hLL', le_max_right (0 : ℝ) (-Real.log mu)]
  have hQ_LL : Q ≤ K_mu * LL := by
    have h0 : 0 ≤ max 0 (-Real.log mu) := le_max_left _ _
    dsimp only [Q, K_mu, LL]; nlinarith only [hlogr_LL, hlogq, h0, hll0]
  have hell_L : (ell : ℝ) ≤ K_ell * L * LL ^ 2 := by
    have hQsq : Q ^ 2 ≤ K_mu ^ 2 * LL ^ 2 := by
      calc Q ^ 2 ≤ (K_mu * LL) ^ 2 := pow_le_pow_left₀ (by linarith only [hQ1]) hQ_LL 2
        _ = K_mu ^ 2 * LL ^ 2 := mul_pow K_mu LL 2
    have hmul := mul_le_mul hr_L hQsq (sq_nonneg Q) (by positivity)
    calc (ell : ℝ) ≤ 2000000000 * (Efac * r * Q ^ 2) :=
          hell_up.trans (mul_le_mul_of_nonneg_left hcomb (by norm_num))
      _ = 2000000000 * Efac * (r * Q ^ 2) := by simp only [mul_assoc]
      _ ≤ 2000000000 * Efac * (((2 + 1 / mu) * L) * (K_mu ^ 2 * LL ^ 2)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = K_ell * L * LL ^ 2 := mul_reassoc_ell _ _ _ _ _ _
  have hk_L : (k : ℝ) ≤ K_ell ^ 2 * L ^ 2 * LL ^ 4 := by
    rw [hk_eq, Nat.cast_pow]
    calc (ell : ℝ) ^ 2 ≤ (K_ell * L * LL ^ 2) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg ell) hell_L 2
      _ = K_ell ^ 2 * L ^ 2 * LL ^ 4 := by
          rw [mul_pow, mul_pow, ← pow_mul]
  have hS_L : L + Real.log (etaMax + 3) + Real.log (q : ℝ) + Real.log w⁻¹ + 1 ≤ K_ord * L := by
    have hlogr_r : Real.log r ≤ r := by
      linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hr1)]
    have hlogw_L : Real.log w⁻¹ ≤ (6 + 1 / mu) * L := by
      nlinarith only [hlogw_r, hlogr_r, hr_L, hL_half]
    have hconst_L : Real.log (etaMax + 3) + Real.log (q : ℝ) + 1 ≤
        2 * (Real.log (etaMax + 3) + Real.log (q : ℝ) + 1) * L := by
      nlinarith only [hElog1, hlogq, hL_half]
    dsimp only [K_ord]; linarith only [hlogw_L, hconst_L]
  refine ⟨ell, m, k, t, T, xi, ?_⟩
  intro Bres Msoft D d' order bond
  have hMxi_goal : Msoft + xi ≤ C_M * r * Q ^ 2 := by
    calc Msoft + xi ≤ 12000000000 * ((etaMax + 3) * Real.log (etaMax + 3) +
          w⁻¹ * (Real.log (q : ℝ) + Real.log w⁻¹ + 1) ^ 2) := hMxi_raw
      _ ≤ 12000000000 * (Efac * r * Q ^ 2) :=
          mul_le_mul_of_nonneg_left hcomb (by norm_num)
      _ = C_M * r * Q ^ 2 := by dsimp only [C_M]; simp only [mul_assoc]
  have hlogD_goal : Real.log (D : ℝ) ≤ C_D * r * Q ^ 3 := by
    have hEA : Real.log (etaMax + 3) + (Real.log (q : ℝ) + Real.log w⁻¹ + 1) ≤
        (Real.log (etaMax + 3) + 3) * Q := by nlinarith only [hA_Q, hElog1, hQ1]
    have hmul := mul_le_mul hcomb hEA (by positivity) (by positivity)
    calc Real.log (D : ℝ) ≤ 6000000000000 * (((etaMax + 3) * Real.log (etaMax + 3) +
            w⁻¹ * (Real.log (q : ℝ) + Real.log w⁻¹ + 1) ^ 2) *
          (Real.log (etaMax + 3) + (Real.log (q : ℝ) + Real.log w⁻¹ + 1))) := by
            simpa only [mul_assoc] using hlogD_raw
      _ ≤ 6000000000000 * ((Efac * r * Q ^ 2) * ((Real.log (etaMax + 3) + 3) * Q)) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = C_D * r * Q ^ 3 := mul_reassoc_count _ _ _ _ _
  have hlogB_goal : Real.log (((bond + 2) ^ k : ℕ) : ℝ) ≤ C_B * L ^ 3 * LL ^ 4 := by
    have hconst_pos : 0 ≤ (7 * (88 / d + 1) + 50) * Real.log (q : ℝ) := by positivity
    have hbond_raw : Real.log (((bond + 2) ^ k : ℕ) : ℝ) ≤
        ((7 * (88 / d + 1) + 50) * Real.log (q : ℝ)) *
          ((k : ℝ) * (L + Real.log (etaMax + 3) + Real.log (q : ℝ) + Real.log w⁻¹ + 1)) := by
      have h : Real.log (((bond + 2) ^ k : ℕ) : ℝ) ≤
          (7 * (88 / d + 1) + 50) * (k : ℝ) * Real.log (q : ℝ) *
            (L + Real.log (etaMax + 3) + Real.log (q : ℝ) + Real.log w⁻¹ + 1) := (hN N).2
      linarith only [h]
    have hmul := mul_le_mul hk_L hS_L (by positivity) (by positivity)
    calc Real.log (((bond + 2) ^ k : ℕ) : ℝ)
        ≤ ((7 * (88 / d + 1) + 50) * Real.log (q : ℝ)) *
          ((k : ℝ) * (L + Real.log (etaMax + 3) + Real.log (q : ℝ) + Real.log w⁻¹ + 1)) :=
          hbond_raw
      _ ≤ ((7 * (88 / d + 1) + 50) * Real.log (q : ℝ)) *
          ((K_ell ^ 2 * L ^ 2 * LL ^ 4) * (K_ord * L)) :=
          mul_le_mul_of_nonneg_left hmul hconst_pos
      _ = C_B * L ^ 3 * LL ^ 4 := mul_reassoc_bond _ _ _ _ _ _
  exact ⟨hell, hm, hk, hk_eq, hscale, hTfloor, htfloor, hMband, hxi0, hxi1, hxi_eq, hRes,
    hMxi_goal, hlogD_goal, hlogB_goal, hcontr⟩

open Classical in
private theorem sharp_efficient_soft_family_of_parameters
    {q ell m k : ℕ} {w etaMax t T xi : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hw1 : w ≤ 1) (hetaMax : 0 ≤ etaMax)
    (hell : 1 ≤ ell) (hm : 2 ≤ m) (hk : 1 ≤ k) (hscale : 3 * (m : ℝ) ≤ t)
    (hTfloor : 2 * etaMax + 88 ≤ T) (htfloor : 2 * etaMax + 88 ≤ t)
    (hMband : etaMax + 34 ≤ 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34)
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hxi_eq : xi = w ^ 4 / (80000 * (3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34 + 8)))
    (hRes : 3 * (32 * Real.exp (-(T - (2 * etaMax + 88)) / 8) +
      (t / (m : ℝ)) * (T / t) ^ m) ≤ sharpSoftResidualBudget w etaMax)
    (hcontr : ∀ c0 c1 : ℝ, w / 2 ≤ c1 - c0 → -30 ≤ c0 →
      c0 < 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34 →
      (((m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell)) : ℕ) : ℝ) ^ 12 *
        (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((c1 - c0) /
          (3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34 + xi - c0)))) ^ 2 < 1 / 100000)
    (N a b : ℕ) (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ N)
    (Φ : ManyBody.BondInteraction (N + 1) q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    (by
      exact (show Prop from
      let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
      let D := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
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
          (Nat.le_mul_of_pos_left ell (by decide : 0 < 2)) b).trans hb))
      let beta := fun _ : Fin (N + 1) ↦ Fin q
      let midConfig := ManyBody.RegionConfig beta J
      let extConfig := ManyBody.ComplConfig beta J
      let split := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let Tm := ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split).trans
        ((EuclideanSpace.basisFun extConfig ℂ).tensorProduct
          (EuclideanSpace.basisFun midConfig ℂ)).repr.symm).trans
        (TensorProduct.commIsometry ℂ (EuclideanSpace ℂ extConfig)
          (EuclideanSpace ℂ midConfig))
      let heatWeight := t * (2 : ℝ) ^ (m + 1)
      let clusterBase := 2 * (Real.exp (1 / 3 : ℝ) - 1)
      let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
        Real.log (Real.log (1 + xi / heatWeight))) / (-Real.log clusterBase)⌉₊
      let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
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
            n ≤ D ∧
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
                ‖G - Ghat‖ ≤ xi ∧ ‖Ghat‖ ≤ Msoft + xi ∧
                (∃ muHat : ℝ,
                  (∃ v : (Fin (N + 1) → Fin q) → ℂ, star v ⬝ᵥ v = 1 ∧
                    Ghat *ᵥ v = (muHat : ℂ) • v ∧ (Ghat - (muHat : ℂ) • 1).PosSemidef) ∧
                  |E - muHat| < 1 / 2) ∧
                ∃ mu0 : ℝ, -30 ≤ mu0 ∧ mu0 ≤ E ∧
                  ∀ eta : ℝ, 3 * w ≤ eta → eta ≤ etaMax →
                    let C := (crossings.card : ℝ)
                    let eta1 := eta - 3 * w
                    let rho1 := 3 * ((8 * C) *
                      Real.exp (-(T - 2 * (eta1 + 30 + 3 * C + 2)) / 8) +
                      (t / (m : ℝ)) * (T / t) ^ m)
                    let c1 := mu0 + eta - w
                    let c0 := mu0 + eta - 2 * w + rho1
                    let Thi := Submodule.spectralSpanLE hGhat.eigenvectorBasis
                      hGhat.eigenvalues c1
                    let Tlo := Submodule.spectralSpanLE hGhat.eigenvectorBasis
                      hGhat.eigenvalues c0
                    let Delta := (2 * Real.exp (-2 * (k : ℝ) *
                      Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2
                    rho1 ≤ sharpSoftResidualBudget w etaMax ∧ Tlo ≤ Thi ∧
                    Submodule.IsCloseTo (1 / 200)
                      (Submodule.spectralSpanLE bH aH (E + eta)) Thi ∧
                    Submodule.IsCloseTo (1 / 200) Tlo
                      (Submodule.spectralSpanLE bH aH (E + eta1)) ∧
                    (D : ℝ) ^ 12 * Delta < 1 / 100000 ∧
                    ∀ (S : Submodule ℂ (EuclideanSpace ℂ midConfig)) (delta : ℝ),
                      Submodule.IsViable (F := EuclideanSpace ℂ extConfig) delta S
                        (Thi.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
                      let grow := ⨆ i : Fin n, S.map
                        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := midConfig) (W i)).toLinearMap
                      Module.finrank ℂ grow ≤ n * Module.finrank ℂ S ∧
                        Submodule.IsViable (F := EuclideanSpace ℂ extConfig)
                          (Delta / (1 - delta) ^ 2) grow
                          (Tlo.map Tm.toLinearEquiv.toLinearMap))) := by
  classical
  intro resultType
  unfold resultType
  intro Msoft D Sbulk cuts A crossings Y Ksites eK J eJ
    beta midConfig extConfig split Tm heatWeight clusterBase order bond
  obtain ⟨e, x, E, hx, hxe, he, hE0, hE4, hground, bH, aH, hEigH, Acore, C, hrest⟩ :=
    exists_efficient_soft_low_density_family q ell m k t xi hq hell hm hk hscale hxi0
      N a b hab hb Φ h0 h1
  refine ⟨e, x, E, hx, hxe, he, hE0, hE4, hground, bH, aH, hEigH, Acore, C, ?_⟩
  intro Z Zphys
  obtain ⟨n, W, hnD, hWbond, hcenter⟩ := hrest
  refine ⟨n, W, hnD, hWbond, ?_⟩
  intro p hpl hpu z Fraw G Ghat
  obtain ⟨hGhat, hError, hNorm, mu0, hmu30, hmuE, hwins⟩ := hcenter p hpl hpu
  obtain ⟨z0, hz0, hHz0, hE0psd⟩ := hground
  have hR88 : 3 * (32 * Real.exp (-(T - 88) / 8) + (t / (m : ℝ)) * (T / t) ^ m) ≤
      sharpSoftResidualBudget w etaMax := by
    simpa only [show (8 * (4 : ℝ)) = 32 by norm_num] using
      soft_residual_le_of_floor_le (C := 4) le_rfl (by linarith only [hetaMax]) hRes
  obtain ⟨muHat, hmuHat_att, hmuHat_err⟩ :=
    global_groundEnergy_error_of_five_region_soft_approximant hq hell hm
      (by linarith only [htfloor, hetaMax]) (by linarith only [hTfloor, hetaMax])
      hab hb Φ h0 h1 e x z0 hx hxe he hz0 hHz0 hE0psd p hpl hpu Ghat hGhat hR88 hError
  have hBsmall : sharpSoftResidualBudget w etaMax ≤ 1 / 24000 := by
    have h1 : sharpSoftResidualBudget w etaMax ≤ w ^ 2 / 24000 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hetaMax])
    have hw2 : w ^ 2 ≤ 1 := by nlinarith only [hw, hw1]
    linarith only [h1, hw2]
  have hxismall : xi ≤ 1 / 80000 := by
    rw [hxi_eq]
    have h1 : w ^ 4 / (80000 * (Msoft + 8)) ≤ 1 / 80000 := by
      rw [div_le_div_iff₀ (by linarith only [hMband, hetaMax]) (by norm_num)]
      have hw4 : w ^ 4 ≤ 1 := pow_le_one₀ hw.le hw1
      linarith only [hw4, hMband, hetaMax]
    exact h1
  have hEhat : |E - muHat| < 1 / 2 := by linarith only [hmuHat_err, hBsmall, hxismall]
  refine ⟨hGhat, hError, hNorm, ⟨muHat, hmuHat_att, hEhat⟩, mu0, hmu30, hmuE, ?_⟩
  intro eta h3w heta Cc eta1 rho1 c1 c0 Thi Tlo Delta
  have hC4 : Cc ≤ 4 := by
    change ((crossings.card : ℕ) : ℝ) ≤ 4
    exact_mod_cast card_four_crossings_sharp_le N a b ell
  have hC0 : 0 ≤ Cc := Nat.cast_nonneg _
  have hGnorm : ‖G‖ ≤ Msoft + 2 := by
    linarith only [norm_le_norm_add_norm_sub' G Ghat, hNorm, hError, hxi1]
  obtain ⟨hhwin, hUt, hUT, hTo, hrho1, hrho1w, hlo1, hlo0, hDD⟩ :=
    sharp_soft_low_density_losses (eta := eta) (etaMax := etaMax) (mu := mu0) (E := E)
      (R := ‖G‖) (D := (D : ℝ)) (Cc := Cc) (m := m) (k := k)
      hw hw1 hetaMax h3w heta hmu30 hmuE hE4 hC0 hC4 htfloor hTfloor hMband hRes
      (fun c hc ↦ softWindowPerturbationLoss_le_of_band hw hw1 hetaMax hMband hGnorm hc
        hxi0 hxi1 hxi_eq.le) hcontr
  obtain ⟨hTlo, hHi, hLo, hview⟩ := hwins eta T _ w hhwin hw h3w hUt hUT hTo hrho1w
  exact ⟨hrho1, by convert hTlo using 0, hHi.of_le hlo1, hLo.of_le hlo0, hDD, hview⟩

open Classical in
/-- **Sharp calibrated efficient soft improving family for arbitrary buffer and band ceiling.**
For arbitrary local dimension `q ≥ 2`, buffer `0 < w ≤ 1`, and declared band ceiling
`η_max ≥ 0`, the decoupled parameters `(ℓ, m, k, t, T, ξ)` of
`exists_sharp_soft_low_density_parameters` yield an efficient soft improving family for every
chain, every admissible bulk estimate, and every band width `3 w ≤ η ≤ η_max`, with `1 / 200`
closeness on both windows, strict Chebyshev contraction `D¹² Δ < 10⁻⁵`, global ground-energy
error `|E - μ̂| < 1 / 2`, and sharp decoupled bounds on `‖Ghat‖`, `log D`, and the middle-MPO
bond. Corrected version of ALVV, arXiv:1602.08828v2, `t:aisgaplessefficient`,
lines 1424–1437. -/
theorem exists_sharp_calibrated_efficient_soft_low_density_family
    (q : ℕ) (hq : 2 ≤ q) (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1)
    (etaMax : ℝ) (hetaMax : 0 ≤ etaMax) :
    ∃ (ell m k : ℕ) (t T xi : ℝ),
      let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
      let D := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
      let A := Real.log (q : ℝ) + Real.log w⁻¹ + 1
      let d := -Real.log (2 * (Real.exp (1 / 3 : ℝ) - 1))
      1 ≤ ell ∧ 2 ≤ m ∧ 1 ≤ k ∧ k = ell ^ 2 ∧ 3 * (m : ℝ) ≤ t ∧ 0 < xi ∧
        Msoft + xi ≤ 12000000000 * ((etaMax + 3) * Real.log (etaMax + 3) + w⁻¹ * A ^ 2) ∧
        Real.log (D : ℝ) ≤ 6000000000000 *
          ((etaMax + 3) * Real.log (etaMax + 3) + w⁻¹ * A ^ 2) *
          (Real.log (etaMax + 3) + A) ∧
        ∀ (N a b : ℕ) (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ N)
          (Φ : ManyBody.BondInteraction (N + 1) q)
          (_h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
          let heatWeight := t * (2 : ℝ) ^ (m + 1)
          let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
            Real.log (Real.log (1 + xi / heatWeight))) / d⌉₊
          let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
          let S := Real.log ((N : ℝ) + 2) + Real.log (etaMax + 3) + Real.log (q : ℝ) +
            Real.log w⁻¹ + 1
          Real.log (((bond + 2) ^ k : ℕ) : ℝ) ≤
            (7 * (88 / d + 1) + 50) * (k : ℝ) * Real.log (q : ℝ) * S ∧
          (by
            exact (show Prop from
            let Sbulk : Finset (Fin 5) := {0, 2, 4}
            let cuts : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, N + 1]
            let Aop : Fin 5 → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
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
                (Nat.le_mul_of_pos_left ell (by decide : 0 < 2)) b).trans hb))
            let beta := fun _ : Fin (N + 1) ↦ Fin q
            let midConfig := ManyBody.RegionConfig beta J
            let extConfig := ManyBody.ComplConfig beta J
            let split := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
            let Tm := ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split).trans
              ((EuclideanSpace.basisFun extConfig ℂ).tensorProduct
                (EuclideanSpace.basisFun midConfig ℂ)).repr.symm).trans
              (TensorProduct.commIsometry ℂ (EuclideanSpace ℂ extConfig)
                (EuclideanSpace ℂ midConfig))
            ∃ (e : Fin 5 → ℝ) (x : (Fin (N + 1) → Fin q) → ℂ) (E : ℝ),
              star x ⬝ᵥ x = 1 ∧ (∀ j, Aop j *ᵥ x = (e j : ℂ) • x) ∧
              (∀ j, (Aop j - (e j : ℂ) • 1).PosSemidef) ∧ 0 ≤ E ∧ E ≤ 4 ∧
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
                  n ≤ D ∧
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
                      cfc (Real.softTruncation t m) (Aop j - (p j : ℂ) • 1)
                    let G : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
                      (∑ j, ((if j ∈ Sbulk then Fraw j else Aop j) - (e j : ℂ) • 1)) + Y
                    let Ghat : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
                      G - Fraw 2 + (p 2 : ℂ) • 1 + Zphys (z : ℂ)
                    ∃ (hGhat : Ghat.IsHermitian),
                      ‖G - Ghat‖ ≤ xi ∧ ‖Ghat‖ ≤ Msoft + xi ∧
                      (∃ muHat : ℝ,
                        (∃ v : (Fin (N + 1) → Fin q) → ℂ, star v ⬝ᵥ v = 1 ∧
                          Ghat *ᵥ v = (muHat : ℂ) • v ∧ (Ghat - (muHat : ℂ) • 1).PosSemidef) ∧
                        |E - muHat| < 1 / 2) ∧
                      ∃ mu0 : ℝ, -30 ≤ mu0 ∧ mu0 ≤ E ∧
                        ∀ eta : ℝ, 3 * w ≤ eta → eta ≤ etaMax →
                          let C := (crossings.card : ℝ)
                          let eta1 := eta - 3 * w
                          let rho1 := 3 * ((8 * C) *
                            Real.exp (-(T - 2 * (eta1 + 30 + 3 * C + 2)) / 8) +
                            (t / (m : ℝ)) * (T / t) ^ m)
                          let c1 := mu0 + eta - w
                          let c0 := mu0 + eta - 2 * w + rho1
                          let Thi := Submodule.spectralSpanLE hGhat.eigenvectorBasis
                            hGhat.eigenvalues c1
                          let Tlo := Submodule.spectralSpanLE hGhat.eigenvectorBasis
                            hGhat.eigenvalues c0
                          let Delta := (2 * Real.exp (-2 * (k : ℝ) *
                            Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2
                          rho1 ≤ sharpSoftResidualBudget w etaMax ∧ Tlo ≤ Thi ∧
                          Submodule.IsCloseTo (1 / 200)
                            (Submodule.spectralSpanLE bH aH (E + eta)) Thi ∧
                          Submodule.IsCloseTo (1 / 200) Tlo
                            (Submodule.spectralSpanLE bH aH (E + eta1)) ∧
                          (D : ℝ) ^ 12 * Delta < 1 / 100000 ∧
                          ∀ (S : Submodule ℂ (EuclideanSpace ℂ midConfig)) (delta : ℝ),
                            Submodule.IsViable (F := EuclideanSpace ℂ extConfig) delta S
                              (Thi.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
                            let grow := ⨆ i : Fin n, S.map
                              (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := midConfig) (W i)).toLinearMap
                            Module.finrank ℂ grow ≤ n * Module.finrank ℂ S ∧
                              Submodule.IsViable (F := EuclideanSpace ℂ extConfig)
                                (Delta / (1 - delta) ^ 2) grow
                                (Tlo.map Tm.toLinearEquiv.toLinearMap))) := by
  obtain ⟨ell, m, k, t, T, xi, hell, hm, hk, hk_eq, hscale, -, hTfloor, htfloor, hMband,
    hxi0, hxi1, hxi_eq, -, -, hRes, -, hMxi, -, hlogD, hcontr, hN⟩ :=
    exists_sharp_soft_low_density_parameters q hq w hw hw1 etaMax hetaMax
  refine ⟨ell, m, k, t, T, xi, hell, hm, hk, hk_eq, hscale, hxi0, hMxi, hlogD, ?_⟩
  intro N a b hab hb Φ h0 h1
  refine ⟨(hN N).2, ?_⟩
  exact sharp_efficient_soft_family_of_parameters hq hw hw1 hetaMax hell hm hk hscale
    hTfloor htfloor hMband hxi0 hxi1 hxi_eq hRes hcontr N a b hab hb Φ h0 h1

open Classical in
/-- **Sharp shrinking-buffer efficient soft improving family matching ALVV Theorem 5.9.**
For any declared band ceiling `η_max ≥ 0`, there exist constants `C_M, C_D > 0` depending only
on `η_max` (independent of `q`, `μ`, and `N`) and, for every local dimension `q ≥ 2` and window
parameter `μ > 0`, a constant `C_B > 0` independent of `N`, such that at the shrinking buffer
`w(N) = min 1 (μ / (3 log (N + 2)))` with `r = max 1 (log (N + 2) / μ)`, every chain of
length `N + 1` admits a family of at most `D` middle matrix product operators of open bond
`(bond + 2) ^ k` satisfying:
* `‖Ghat‖ ≤ C_M r (log q + log r + 1)²` (and whenever `μ ≤ log (N + 2)`,
  `r = log (N + 2) / μ`),
* `log D ≤ C_D r (log q + log r + 1)³`,
* `log ((bond + 2) ^ k) ≤ C_B (log (N + 2))³ (log (log (N + 3)) + 1)⁴`,
* global ground-energy error `|E - μ̂| < 1 / 2` for the attained minimum eigenvalue `μ̂` of `Ghat`,
* `1 / 200` closeness on both windows at `E + η` and `E + η - 3 w(N)` and viability improvement
  with strict `D¹² Δ < 10⁻⁵` for every band width `3 w(N) ≤ η ≤ η_max`.
No spectral gap is assumed. Corrected version of ALVV, arXiv:1602.08828v2,
`t:aisgaplessefficient`, lines 1424–1437. -/
theorem exists_sharp_shrinking_buffer_efficient_soft_low_density_family
    (etaMax : ℝ) (hetaMax : 0 ≤ etaMax) :
    ∃ C_M C_D : ℝ, 0 < C_M ∧ 0 < C_D ∧
      ∀ (q : ℕ), 2 ≤ q → ∀ (mu : ℝ), 0 < mu →
        ∃ C_B : ℝ, 0 < C_B ∧
          ∀ N : ℕ,
            let w := shrinkingBuffer mu N
            let L := Real.log ((N : ℝ) + 2)
            let r := max 1 (L / mu)
            ∃ (ell m k : ℕ) (t T xi : ℝ),
              let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
              let D := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
              let d := -Real.log (2 * (Real.exp (1 / 3 : ℝ) - 1))
              let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
                Real.log (Real.log (1 + xi / (t * (2 : ℝ) ^ (m + 1))))) / d⌉₊
              let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
              1 ≤ ell ∧ 2 ≤ m ∧ 1 ≤ k ∧ k = ell ^ 2 ∧ 0 < w ∧ w ≤ 1 ∧
                3 * w ≤ mu / L ∧ (mu ≤ 3 * L → 3 * w = mu / L) ∧ (mu ≤ L → r = L / mu) ∧
                0 < xi ∧
                Msoft + xi ≤ C_M * r * (Real.log (q : ℝ) + Real.log r + 1) ^ 2 ∧
                Real.log (D : ℝ) ≤ C_D * r * (Real.log (q : ℝ) + Real.log r + 1) ^ 3 ∧
                (mu ≤ L → Real.log (D : ℝ) ≤
                  C_D * (L / mu) * (Real.log (q : ℝ) + Real.log (L / mu) + 1) ^ 3) ∧
                Real.log (((bond + 2) ^ k : ℕ) : ℝ) ≤
                  C_B * L ^ 3 * (Real.log (Real.log ((N : ℝ) + 3)) + 1) ^ 4 ∧
                ∀ (a b : ℕ) (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ N)
                  (Φ : ManyBody.BondInteraction (N + 1) q)
                  (_h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
                  (by
                    exact (show Prop from
                    let Sbulk : Finset (Fin 5) := {0, 2, 4}
                    let cuts : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, N + 1]
                    let Aop : Fin 5 → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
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
                        (Nat.le_mul_of_pos_left ell (by decide : 0 < 2)) b).trans hb))
                    let beta := fun _ : Fin (N + 1) ↦ Fin q
                    let midConfig := ManyBody.RegionConfig beta J
                    let extConfig := ManyBody.ComplConfig beta J
                    let split := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
                    let Tm := ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split).trans
                      ((EuclideanSpace.basisFun extConfig ℂ).tensorProduct
                        (EuclideanSpace.basisFun midConfig ℂ)).repr.symm).trans
                      (TensorProduct.commIsometry ℂ (EuclideanSpace ℂ extConfig)
                        (EuclideanSpace ℂ midConfig))
                    ∃ (e : Fin 5 → ℝ) (x : (Fin (N + 1) → Fin q) → ℂ) (E : ℝ),
                      star x ⬝ᵥ x = 1 ∧ (∀ j, Aop j *ᵥ x = (e j : ℂ) • x) ∧
                      (∀ j, (Aop j - (e j : ℂ) • 1).PosSemidef) ∧ 0 ≤ E ∧ E ≤ 4 ∧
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
                          n ≤ D ∧
                          (∀ i, IsOpenMPS ((b + ell + 1) - (a + ell)) (q * q)
                            ((bond + 2) ^ k) (fun w ↦ W i
                              (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm
                                (w (eJ.symm v))).1)
                              (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm
                                (w (eJ.symm v))).2))) ∧
                          ∀ (p : Fin 5 → ℝ)
                            (_hp0 : ∀ j : Fin 5, j ∈ Sbulk → e j - 10 ≤ p j)
                            (_hp1 : ∀ j : Fin 5, j ∈ Sbulk → p j ≤ e j),
                            let z := Real.exp ((p 2 - e 2) / t)
                            let Fraw : Fin 5 → Matrix (Fin (N + 1) → Fin q)
                                (Fin (N + 1) → Fin q) ℂ := fun j ↦ (p j : ℂ) • 1 +
                              cfc (Real.softTruncation t m) (Aop j - (p j : ℂ) • 1)
                            let G : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
                              (∑ j, ((if j ∈ Sbulk then Fraw j else Aop j) - (e j : ℂ) • 1)) + Y
                            let Ghat : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
                              G - Fraw 2 + (p 2 : ℂ) • 1 + Zphys (z : ℂ)
                            ∃ (hGhat : Ghat.IsHermitian),
                              ‖G - Ghat‖ ≤ xi ∧ ‖Ghat‖ ≤ Msoft + xi ∧
                              ‖Ghat‖ ≤ C_M * r * (Real.log (q : ℝ) + Real.log r + 1) ^ 2 ∧
                              (mu ≤ L → ‖Ghat‖ ≤ C_M * (L / mu) *
                                (Real.log (q : ℝ) + Real.log (L / mu) + 1) ^ 2) ∧
                              (∃ muHat : ℝ,
                                (∃ v : (Fin (N + 1) → Fin q) → ℂ, star v ⬝ᵥ v = 1 ∧
                                  Ghat *ᵥ v = (muHat : ℂ) • v ∧
                                  (Ghat - (muHat : ℂ) • 1).PosSemidef) ∧
                                |E - muHat| < 1 / 2) ∧
                              ∃ mu0 : ℝ, -30 ≤ mu0 ∧ mu0 ≤ E ∧
                                ∀ eta : ℝ, 3 * w ≤ eta → eta ≤ etaMax →
                                  let C := (crossings.card : ℝ)
                                  let eta1 := eta - 3 * w
                                  let rho1 := 3 * ((8 * C) *
                                    Real.exp (-(T - 2 * (eta1 + 30 + 3 * C + 2)) / 8) +
                                    (t / (m : ℝ)) * (T / t) ^ m)
                                  let c1 := mu0 + eta - w
                                  let c0 := mu0 + eta - 2 * w + rho1
                                  let Thi := Submodule.spectralSpanLE hGhat.eigenvectorBasis
                                    hGhat.eigenvalues c1
                                  let Tlo := Submodule.spectralSpanLE hGhat.eigenvectorBasis
                                    hGhat.eigenvalues c0
                                  let Delta := (2 * Real.exp (-2 * (k : ℝ) *
                                    Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2
                                  rho1 ≤ sharpSoftResidualBudget w etaMax ∧ Tlo ≤ Thi ∧
                                  Submodule.IsCloseTo (1 / 200)
                                    (Submodule.spectralSpanLE bH aH (E + eta)) Thi ∧
                                  Submodule.IsCloseTo (1 / 200) Tlo
                                    (Submodule.spectralSpanLE bH aH (E + eta1)) ∧
                                  (D : ℝ) ^ 12 * Delta < 1 / 100000 ∧
                                  ∀ (S : Submodule ℂ (EuclideanSpace ℂ midConfig)) (delta : ℝ),
                                    Submodule.IsViable (F := EuclideanSpace ℂ extConfig) delta S
                                      (Thi.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
                                    let grow := ⨆ i : Fin n, S.map
                                      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := midConfig)
                                        (W i)).toLinearMap
                                    Module.finrank ℂ grow ≤ n * Module.finrank ℂ S ∧
                                      Submodule.IsViable (F := EuclideanSpace ℂ extConfig)
                                        (Delta / (1 - delta) ^ 2) grow
                                        (Tlo.map Tm.toLinearEquiv.toLinearMap))) := by
  obtain ⟨C_M, C_D, hCM, hCD, hparams⟩ :=
    exists_sharp_shrinking_buffer_parameters etaMax hetaMax
  refine ⟨C_M, C_D, hCM, hCD, ?_⟩
  intro q hq mu hmu
  obtain ⟨C_B, hCB, hN⟩ := hparams q hq mu hmu
  refine ⟨C_B, hCB, ?_⟩
  intro N w L r
  obtain ⟨hw, hw1, h3w, h3weq, -⟩ := shrinkingBuffer_bounds hmu N
  obtain ⟨ell, m, k, t, T, xi, hell, hm, hk, hk_eq, hscale, hTfloor, htfloor, hMband,
    hxi0, hxi1, hxi_eq, hRes, hMxi, hlogD, hlogB, hcontr⟩ := hN N
  have hreq : mu ≤ L → r = L / mu := fun hle ↦ max_eq_right ((one_le_div hmu).mpr hle)
  refine ⟨ell, m, k, t, T, xi, ?_⟩
  intro Msoft D d order bond
  have hlogD' : Real.log (D : ℝ) ≤ C_D * r * (Real.log (q : ℝ) + Real.log r + 1) ^ 3 := hlogD
  refine ⟨hell, hm, hk, hk_eq, hw, hw1, h3w, h3weq, hreq, hxi0, hMxi, hlogD',
    fun hle ↦ by simpa only [hreq hle] using hlogD', hlogB, ?_⟩
  intro a b hab hb Φ h0 h1 resultType
  unfold resultType
  intro Sbulk cuts Aop crossings Y Ksites eK J eJ beta midConfig extConfig split Tm
  obtain ⟨e, x, E, hx, hxe, he, hE0, hE4, hground, bH, aH, hEigH, Acore, C, hrest⟩ :=
    sharp_efficient_soft_family_of_parameters hq hw hw1 hetaMax hell hm hk hscale
      hTfloor htfloor hMband hxi0 hxi1 hxi_eq hRes hcontr N a b hab hb Φ h0 h1
  refine ⟨e, x, E, hx, hxe, he, hE0, hE4, hground, bH, aH, hEigH, Acore, C, ?_⟩
  intro Z Zphys
  obtain ⟨n, W, hnD, hWbond, hcenter⟩ := hrest
  refine ⟨n, W, hnD, hWbond, ?_⟩
  intro p hpl hpu z Fraw G Ghat
  obtain ⟨hGhat, hError, hNorm, hEhat, mu0, hmu30, hmuE, hwins⟩ := hcenter p hpl hpu
  have hNormCM : ‖Ghat‖ ≤ C_M * r * (Real.log (q : ℝ) + Real.log r + 1) ^ 2 :=
    hNorm.trans hMxi
  refine ⟨hGhat, hError, hNorm, hNormCM,
    fun hle ↦ by simpa only [hreq hle] using hNormCM, hEhat, mu0, hmu30, hmuE,
    by convert hwins using 0⟩

end TNLean.MPS.AreaLaw.ALVV
