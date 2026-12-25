/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Circuit.Geometry.Ring
public import QICLean.Circuit.Model.Unitary
public import TNLean.MPS.CanonicalForm.Definitions
public import TNLean.MPS.Transfer.Correlation.Correlations
import TNLean.MPS.Preparation.Correlations.DecayingCorrelationBound
import TNLean.MPS.Preparation.Normal.DepthLowerBoundCore
import TNLean.MPS.FundamentalTheorem.SectorBNT.NormalGauge
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge

/-!
# No preparation of a normal matrix product state in depth `o(log N)`

For a normal tensor `A` in the gauge `eq:ldp_normal_gauge` with correlation length `ξ > 0`, a
unit vector `ψ` prepared from a product vector by a local circuit of depth `T` has overlap
`|⟨φ_N|ψ⟩| < 1/2` with the normalized periodic vector `φ_N` unless `N ≤ C (T+1) e^{4T/ξ}`
(`exists_depth_lower_bound`). In logarithmic form, `|⟨φ_N|ψ⟩| ≥ 1/2` forces
`(ξ/4) log N ≤ T + (ξ/4) log(T + 1) + C`. Hence for depths `T_N = o(log N)` the error
`ε(φ_N, ψ_N) = 1 - |⟨φ_N|ψ_N⟩|` exceeds `1/2` for all large `N`
(`eventually_one_half_lt_infidelity_of_isLittleO_log`); this is arXiv:2307.01696, Theorem 1,
for a normal tensor in the gauge of its eq. (5).

The proof is the chapter's proof of `thm:ldp_depth_lower_bound`, not the source's. The source
(Supplemental Material, "Proof of Theorem 1") replaces `φ_N` by the blocked approximation of its
Lemma 1, bounds a fidelity of product states, and applies its Lemma 2 at the single separation
`s = 2T + 1` together with the exact vanishing of one-point functions. That vanishing is exact
for the source's non-Hermitian observables, and the source's route is correct once the real
inequality of Lemma 2 is read in modulus, the factor `1/2` is restored in the trace-distance
step, `s = 2T + 1` is replaced by a separation larger than `2T`, and the lemma is applied on
blocks where `A` spans the matrix algebra (see
`docs/paper-gaps/mswc24_decaying_correlations_windowed_connected.tex`). The formal correlation
estimate is stated for Hermitian observables, so the chapter does not follow that route: it
takes the separation `s'` from the windowed correlation estimate
`exists_decayingCorrelations`, places the centred observables on `n ≈ N/Δ` windows spaced
`Δ = s' + L + 2T` apart, and compares the averages `Z₁ = (1/n) ∑ ±𝒪^{(k)}` and
`Z₂ = (1/n) ∑ 𝒪^{(k)} 𝒪'^{(k)}` in `φ_N` and `ψ` through the expectation-overlap inequality
`LinearMap.IsSymmetric.norm_inner_mul_norm_sub_le`. The variances are of order `1/n` in both states
(`exists_norm_sub_inner_smul_sq_le_mpv`,
`MPSPreparation.norm_sub_inner_smul_sq_le_of_isPreparedInDepth`), which gives
`c e^{-(s'-1)/ξ} ≤ |G_N(𝒪, 𝒪'; s')| ≤ 6S/√n` (eq. `eq:ldp_depth_contradiction`).

**Scope restriction (gauge):** the tensor is assumed to be in the gauge
`∑ᵢ (Aⁱ)† Aⁱ = 1`, `E_A(ρ) = ρ`, `ρ > 0`, `Tr ρ = 1` of arXiv:2307.01696, eq. (5), with a
blocking length `L` at which `A` is injective and a subleading eigenvalue `λ₂` of `E_A`, so the
results here are tagged against the gauge-form entry `thm:ldp_depth_lower_bound_gauge`. The
source's Theorem 1 is stated for every normal tensor; the reduction to this gauge is proved in
`TNLean/MPS/FundamentalTheorem/SectorBNT/NormalGauge.lean`, and the source statement in
the next section. Documented, as resolved, in
`docs/paper-gaps/mswc24_depth_lower_bound_gauge.tex`.

## No preparation of a normal matrix product state in depth `o(log N)`, for every normal tensor

arXiv:2307.01696, Theorem 1 (label `th:1`: "If `T=o(log N)` there is some `N_0` such that for all
`N>N_0` we have `ε > 1/2`"), for `φ_N` generated "by a normal tensor `A`, with finite correlation
length `ξ>0`" and `ψ_N` "obtained from depth-`T` local quantum circuits applied to product
states". The gauge-form theorem `eventually_one_half_lt_infidelity_of_isLittleO_log` assumes the
gauge `∑ᵢ (Aⁱ)† Aⁱ = 1`, `E_A(ρ) = ρ`, `ρ > 0`, `Tr ρ = 1` of the source's eq. (5); here that
gauge is reached from an arbitrary normal tensor (`NormalGauge.lean`), which leaves the
normalized vectors `φ_N/‖φ_N‖` and the correlation length unchanged.

* `exists_log_le_of_infidelity_le_one_half`: in the gauge of the source's eq. (5),
  `ε(φ_N, ψ) ≤ 1/2` for `ψ` prepared in depth `T` forces
  `(ξ/4) log N ≤ T + (ξ/4) log(T + 1) + C`, with `C` independent of `N` and `T`.
* `exists_log_le_of_infidelity_le_one_half_of_isNormal`: the same for every tensor
  some blocking of which is injective, with `ξ = -1/log|λ₂/λ₁|`.
* `eventually_one_half_lt_infidelity_of_isNormalTensor`: the theorem for a normal tensor in the
  source's sense (irreducible, `E_A` with the unique largest eigenvalue `λ₁ = 1`), with
  `ξ = -1/ln|λ₂|` for the subleading eigenvalue `λ₂` of `E_A`.
* `eventually_one_half_lt_infidelity_of_isNormal`: the theorem for a tensor some blocking of which
  is injective (the chapter's `def:normal`), with no normalization of the leading eigenvalue
  `λ₁`; the correlation length is `ξ = -1/ln|λ₂/λ₁|`.
-/

@[expose] public section

open MPTensor

section

open scoped Matrix BigOperators InnerProductSpace Matrix.Norms.Operator ComplexOrder
open Filter Asymptotics

namespace MPSTensor

variable {d D : ℕ}

/-! ### The quantitative bound -/

/-- **Depth lower bound, quantitative form.** Let `A` be normal in the gauge
`eq:ldp_normal_gauge` (arXiv:2307.01696, eq. (5)), with the products of `L` matrices spanning
the matrix algebra, and let `λ₂` be an eigenvalue of `E_A` of largest modulus among those
different from `1`, with correlation length `ξ = -1/log|λ₂| > 0`. There are constants `B` and
`C > 0` such that for every depth `T` and every `N ≥ B (T + 1)`: if a unit vector `ψ`
prepared in depth `T` satisfies `|⟨φ_N|ψ⟩| ≥ 1/2`, then `N ≤ C (T + 1) e^{4T/ξ}`.

This is the quantitative content of the chapter's proof of `thm:ldp_depth_lower_bound`,
eq. `eq:ldp_depth_contradiction` (the chapter's version of arXiv:2307.01696, Supplemental
Material, "Proof of Theorem 1"). The rate `4/ξ` in the exponent is the source's: its final
inequality compares `N/log N` with a multiple of `e^{4T/ξ}`. It comes from the square of the
correlator bound `c e^{-(s'-1)/ξ}` at a separation `s' ≤ 2T + O(1)`; the constant `C` absorbs
the remaining `O(1)` of `s'`. -/
theorem exists_depth_lower_bound {A : MPSTensor d D} {L : ℕ} (hL1 : 1 ≤ L)
    (hL : Kraus.IsNBlkInjective A L) (hA : ∑ i, (A i)ᴴ * A i = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hρfix : Kraus.mapLM A ρ = ρ)
    (hρtr : Matrix.trace ρ = 1) {lam₂ : ℂ}
    (hlam₂ : Module.End.HasEigenvalue (Kraus.mapLM A) lam₂) (hlam₂1 : lam₂ ≠ 1)
    (hmax : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖lam₂‖)
    (hξ : 0 < correlationLength lam₂) :
    ∃ B : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (T N : ℕ) [NeZero N] (ψ : Cfg d N → ℂ),
      QuantumCircuit.IsPreparedInDepth (QuantumCircuit.Geometry.ring N) T ψ →
        star ψ ⬝ᵥ ψ = 1 → B * (T + 1) ≤ N →
        1 / 2 ≤ ‖⟪normalizedMPVState A N, (WithLp.toLp 2 ψ : EuclideanSpace ℂ (Cfg d N))⟫_ℂ‖ →
          (N : ℝ) ≤ C * (T + 1) * Real.exp (4 * T / correlationLength lam₂) := by
  classical
  have : NeZero D := ⟨by rintro rfl; simp [Matrix.trace] at hρtr⟩
  obtain ⟨hpos, hlt1⟩ := norm_pos_and_lt_one_of_correlationLength_pos hξ
  set ξ := correlationLength lam₂ with hξ_def
  obtain ⟨O, O', hOh, hO'h, hOn, hO'n, c, hc, K, hK1, hK2, -, s₀, hs₀, hdec⟩ :=
    exists_decayingCorrelations hL1 hL hA hρ hρfix hρtr hlam₂ hlam₂1 hmax hξ
  obtain ⟨S, hS0, hS⟩ := exists_norm_sub_inner_smul_add_le_div_sqrt hL1 hL hA hρ hρfix hρtr
    hmax hlt1
  set Bn : ℕ := s₀ + 2 * L + 4 with hBn_def
  set β : ℕ := s₀ + L + 1 with hβ_def
  refine ⟨3 * Bn, (72 * S ^ 2 * Bn / c ^ 2 + 1) * Real.exp (2 * β / ξ), by positivity, ?_⟩
  intro T N _ ψ hψ hψ1 hN hover
  /- If `φ_N(A) = 0` the overlap vanishes. -/
  by_cases hne : mpvState A N = 0
  · exfalso
    have : normalizedMPVState A N = 0 := by rw [normalizedMPVState, hne, smul_zero]
    rw [this, inner_zero_left, norm_zero] at hover
    norm_num at hover
  have hφeq : normalizedMPVState A N = ((‖mpvState A N‖ : ℂ)⁻¹) • mpvState A N := rfl
  rw [hφeq] at hover
  /- The separation `s'` and the spacing `Δ`. -/
  obtain ⟨s', hss', hs'K, hdecN⟩ := hdec (max s₀ (2 * T + L + 1)) (le_max_left _ _)
  have hs'1 : 2 * T + L + 1 ≤ s' := (le_max_right _ _).trans hss'
  have hs'2 : s' ≤ s₀ + 2 * T + L + 2 := by
    have := max_le_iff.mpr ⟨Nat.le_add_right s₀ (2 * T + L + 1),
      (by omega : 2 * T + L + 1 ≤ s₀ + (2 * T + L + 1))⟩
    omega
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = s' + L + 2 * T := ⟨_, rfl⟩
  have hΔB : Δ ≤ Bn * (T + 1) := by
    have h4 : (s₀ + 2 * L + 4) * (T + 1) = (s₀ + 2 * L) * (T + 1) + 4 * T + 4 := by ring
    have h5 : s₀ + 2 * L ≤ (s₀ + 2 * L) * (T + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [hBn_def]
    omega
  have hN3 : 3 * Δ ≤ N := by
    have := Nat.mul_le_mul_left 3 hΔB
    rw [← Nat.mul_assoc] at this
    omega
  have hΔpos : 0 < Δ := by omega
  obtain ⟨n, hn_def⟩ : ∃ n, n = N / Δ := ⟨_, rfl⟩
  have hnΔ : n * Δ ≤ N := hn_def ▸ Nat.div_mul_le_self N Δ
  have hn3 : 3 ≤ n := hn_def ▸ (Nat.le_div_iff_mul_le hΔpos).mpr (by omega)
  have hNlt : N < n * Δ + Δ := hn_def ▸ Nat.lt_div_mul_add hΔpos
  have hN2 : N ≤ 2 * (n * Δ) := by
    have : Δ ≤ n * Δ := Nat.le_mul_of_pos_left Δ (by omega)
    omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  /- The two bounds on the correlator. -/
  have hG := norm_mpvConnectedCorrelator_le_of_overlap hS hψ hψ1 hne hOh hO'h hOn hO'n
    (by omega) hs'1 (by omega) hover
  simp only [← hΔ, ← hn_def] at hG
  have hlow := hdecN N (by omega)
  set E : ℝ := Real.exp (-((s' : ℝ) - 1) / ξ) with hE_def
  have hE0 : 0 < E := Real.exp_pos _
  have hcE : c * E ≤ 6 * (S / Real.sqrt n) := hlow.trans hG
  have hsq : (c * E) ^ 2 ≤ 36 * S ^ 2 / n := by
    have h := pow_le_pow_left₀ (by positivity) hcE 2
    calc (c * E) ^ 2 ≤ (6 * (S / Real.sqrt n)) ^ 2 := h
      _ = 36 * S ^ 2 / n := by rw [mul_pow, div_pow, Real.sq_sqrt hn0.le]; ring
  have hN2' : (N : ℝ) ≤ 2 * n * Δ := by exact_mod_cast (by linarith only [hN2] : N ≤ 2 * n * Δ)
  have hkey : (N : ℝ) * (c * E) ^ 2 ≤ 72 * S ^ 2 * Δ := by
    calc (N : ℝ) * (c * E) ^ 2 ≤ (2 * n * Δ) * (36 * S ^ 2 / n) :=
          mul_le_mul hN2' hsq (by positivity) (by positivity)
      _ = 72 * S ^ 2 * Δ := by field_simp; ring
  have hΔB' : (Δ : ℝ) ≤ Bn * (T + 1) := by exact_mod_cast hΔB
  have hs'β' : (s' : ℝ) ≤ β + 2 * T + 1 := by
    have : s' ≤ β + 2 * T + 1 := by rw [hβ_def]; omega
    exact_mod_cast this
  have hEinv : (E ^ 2)⁻¹ ≤ Real.exp (2 * β / ξ) * Real.exp (4 * T / ξ) := by
    rw [hE_def, ← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : -((2 : ℕ) * (-((s' : ℝ) - 1) / ξ)) = 2 / ξ * ((s' : ℝ) - 1) := by
      push_cast; ring
    have h2 : 2 * (β : ℝ) / ξ + 4 * T / ξ = 2 / ξ * (β + 2 * T) := by ring
    rw [h1, h2]
    gcongr
    linarith only [hs'β']
  have hc2 : 0 < c ^ 2 := by positivity
  calc (N : ℝ) = N * (c * E) ^ 2 * (E ^ 2)⁻¹ / c ^ 2 := by
        field_simp
    _ ≤ 72 * S ^ 2 * Δ * (E ^ 2)⁻¹ / c ^ 2 := by gcongr
    _ ≤ 72 * S ^ 2 * (Bn * (T + 1)) * (Real.exp (2 * β / ξ) * Real.exp (4 * T / ξ)) / c ^ 2 := by
        gcongr
    _ = 72 * S ^ 2 * Bn / c ^ 2 * Real.exp (2 * β / ξ) * (T + 1) * Real.exp (4 * T / ξ) := by
        ring
    _ ≤ (72 * S ^ 2 * Bn / c ^ 2 + 1) * Real.exp (2 * β / ξ) * (T + 1) *
          Real.exp (4 * T / ξ) := by
        gcongr
        linarith only []

/-- **The depth lower bound with the constant `ξ/4`, gauge form.** Let `A` be normal in the
gauge of arXiv:2307.01696, eq. (5), with the products of `L` matrices spanning the matrix
algebra, and let `λ₂` be an eigenvalue of `E_A` of largest modulus among those different from
`1`, with correlation length `ξ = -1/log|λ₂| > 0`. There is `C`, independent of `N` and `T`,
such that a unit vector `ψ` prepared from a product vector in depth `T` with
`ε(φ_N, ψ) = 1 - |⟨φ_N|ψ⟩| ≤ 1/2` satisfies `(ξ/4) log N ≤ T + (ξ/4) log(T + 1) + C`.

This is the explicit form of arXiv:2307.01696, Theorem 1, as its proof gives it: the closing
inequality of the Supplemental Material, "Proof of Theorem 1", compares `N/log N` with
`(18/c₁²) e^{4T/ξ}`. Here the comparison is `N ≤ C' (T + 1) e^{4T/ξ}`
(`exists_depth_lower_bound`), and for `N < B (T + 1)` the bound holds trivially. -/
theorem exists_log_le_of_infidelity_le_one_half {A : MPSTensor d D} {L : ℕ} (hL1 : 1 ≤ L)
    (hL : Kraus.IsNBlkInjective A L) (hA : ∑ i, (A i)ᴴ * A i = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hρfix : Kraus.mapLM A ρ = ρ)
    (hρtr : Matrix.trace ρ = 1) {lam₂ : ℂ}
    (hlam₂ : Module.End.HasEigenvalue (Kraus.mapLM A) lam₂) (hlam₂1 : lam₂ ≠ 1)
    (hmax : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖lam₂‖)
    (hξ : 0 < correlationLength lam₂) :
    ∃ C : ℝ, ∀ (T N : ℕ) [NeZero N] (ψ : Cfg d N → ℂ),
      QuantumCircuit.IsPreparedInDepth (QuantumCircuit.Geometry.ring N) T ψ → star ψ ⬝ᵥ ψ = 1 →
        1 - ‖⟪normalizedMPVState A N, (WithLp.toLp 2 ψ : EuclideanSpace ℂ (Cfg d N))⟫_ℂ‖ ≤
          1 / 2 →
          correlationLength lam₂ / 4 * Real.log N ≤
            T + correlationLength lam₂ / 4 * Real.log (T + 1) + C := by
  obtain ⟨B, C₀, hC₀, hcore⟩ :=
    exists_depth_lower_bound hL1 hL hA hρ hρfix hρtr hlam₂ hlam₂1 hmax hξ
  set ξ := correlationLength lam₂ with hξ_def
  set K : ℝ := |Real.log C₀| + Real.log (B + 1) with hK_def
  refine ⟨ξ / 4 * K, fun T N _ ψ hψ hψ1 herr => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hT1 : (0 : ℝ) < T + 1 := by positivity
  have hξ0 : ξ ≠ 0 := hξ.ne'
  have hlogB : 0 ≤ Real.log ((B : ℝ) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg B))
  /- In both cases `log N ≤ K + log(T + 1) + 4T/ξ`. -/
  have hkey : Real.log N ≤ K + Real.log ((T : ℝ) + 1) + 4 * T / ξ := by
    have h4T : 0 ≤ 4 * (T : ℝ) / ξ := by positivity
    by_cases hBN : B * (T + 1) ≤ N
    · have hle := hcore T N ψ hψ hψ1 hBN (by linarith)
      have hlog := Real.log_le_log hNpos hle
      rw [Real.log_mul (mul_pos hC₀ hT1).ne' (Real.exp_pos _).ne', Real.log_mul hC₀.ne' hT1.ne',
        Real.log_exp] at hlog
      have := le_abs_self (Real.log C₀)
      rw [hK_def]
      linarith
    · push Not at hBN
      have hlt : (N : ℝ) < (B + 1) * (T + 1) := by
        have : N < (B + 1) * (T + 1) :=
          hBN.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ B))
        exact_mod_cast this
      have hlog := Real.log_le_log hNpos hlt.le
      rw [Real.log_mul (by positivity) hT1.ne'] at hlog
      have := abs_nonneg (Real.log C₀)
      rw [hK_def]
      linarith
  have h := mul_le_mul_of_nonneg_left hkey (by linarith : (0 : ℝ) ≤ ξ / 4)
  have e : ξ / 4 * (K + Real.log ((T : ℝ) + 1) + 4 * T / ξ) =
      T + ξ / 4 * Real.log ((T : ℝ) + 1) + ξ / 4 * K := by
    field_simp
    ring
  linarith

/-- **The depth lower bound with the constant `ξ/4`**, arXiv:2307.01696, Theorem 1, in the
explicit form its proof gives. Let the products of some fixed number of matrices of `A` span the
matrix algebra (`Kraus.IsNormal`), let `λ₁` be an eigenvalue of `E_A` of largest modulus, and
let `λ₂` be an eigenvalue of largest modulus among those different from `λ₁`, with correlation
length `ξ = -1/log|λ₂/λ₁| > 0`. There is `C`, independent of `N` and `T`, such that a unit vector
`ψ` prepared from a product vector in depth `T` with `ε(φ_N, ψ) ≤ 1/2` satisfies
`(ξ/4) log N ≤ T + (ξ/4) log(T + 1) + C`.

The proof reduces to the gauge of the source's eq. (5) (`exists_normalGauge_of_isNormal`), which
changes `φ_N` by a nonzero factor and divides the eigenvalues of `E_A` by `λ₁`. -/
theorem exists_log_le_of_infidelity_le_one_half_of_isNormal {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) {lam₁ lam₂ : ℂ}
    (hlam₁ : Module.End.HasEigenvalue (Kraus.mapLM A) lam₁)
    (hlam₁max : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → ‖μ‖ ≤ ‖lam₁‖)
    (hlam₂ : Module.End.HasEigenvalue (Kraus.mapLM A) lam₂) (hlam₂1 : lam₂ ≠ lam₁)
    (hmax : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ lam₁ → ‖μ‖ ≤ ‖lam₂‖)
    (hξ : 0 < correlationLength (lam₂ / lam₁)) :
    ∃ C : ℝ, ∀ (T N : ℕ) [NeZero N] (ψ : Cfg d N → ℂ),
      QuantumCircuit.IsPreparedInDepth (QuantumCircuit.Geometry.ring N) T ψ → star ψ ⬝ᵥ ψ = 1 →
        1 - ‖⟪normalizedMPVState A N, (WithLp.toLp 2 ψ : EuclideanSpace ℂ (Cfg d N))⟫_ℂ‖ ≤
          1 / 2 →
          correlationLength (lam₂ / lam₁) / 4 * Real.log N ≤
            T + correlationLength (lam₂ / lam₁) / 4 * Real.log (T + 1) + C := by
  obtain ⟨hl0, B, ζ, L, ρ, hζ, -, hL1, hL, hTP, hρ, hfix, htr, heig, hmpv⟩ :=
    exists_normalGauge_of_isNormal hA hlam₁ hlam₁max
  have hback : ∀ ν, Module.End.HasEigenvalue (Kraus.mapLM B) ν →
      Module.End.HasEigenvalue (Kraus.mapLM A) (ν * lam₁) := fun ν hν =>
    (heig _).2 (by rwa [mul_div_cancel_right₀ _ hl0])
  obtain ⟨C, hC⟩ := exists_log_le_of_infidelity_le_one_half hL1 hL hTP hρ hfix htr
    ((heig lam₂).1 hlam₂) (fun h1 => hlam₂1 ((div_eq_one_iff_eq hl0).1 h1))
    (fun ν hν hν1 => by
      have hle := hmax _ (hback ν hν) fun h1 =>
        hν1 (mul_right_cancel₀ hl0 (h1.trans (one_mul _).symm))
      rw [norm_div]
      rw [norm_mul] at hle
      exact (le_div_iff₀ (norm_pos_iff.mpr hl0)).2 hle)
    hξ
  refine ⟨C, fun T N _ ψ hψ hψ1 herr => hC T N ψ hψ hψ1 ?_⟩
  rwa [norm_inner_normalizedMPVState_smul (pow_ne_zero N hζ) (hmpv N)]

/-! ### Depths `o(log N)` -/

/-- A depth `T_N = o(log N)` eventually violates `x log N ≤ T_N + x log(T_N + 1) + C`. -/
private theorem eventually_add_log_lt_mul_log {T : ℕ → ℕ}
    (hT : (fun N ↦ (T N : ℝ)) =o[atTop] fun N ↦ Real.log N) {x : ℝ} (hx : 0 < x) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, (T N : ℝ) + x * Real.log (T N + 1) + C < x * Real.log N := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hT.bound (by positivity : 0 < x / (2 * (1 + x))),
    hlog.eventually_gt_atTop (2 * C / x), hlog.eventually_ge_atTop 0] with N hTN hC h0
  simp only [Function.comp_apply] at hC h0
  rw [Real.norm_natCast, Real.norm_of_nonneg h0, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)] at hTN
  rw [div_lt_iff₀ hx] at hC
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (by positivity : (0 : ℝ) < T N + 1)) hx.le
  linarith only [hTN, hC, h1]

/-- **No preparation in depth `o(log N)`, gauge form.** Let `A` be normal in the gauge
`eq:ldp_normal_gauge` (arXiv:2307.01696, eq. (5)), with the products of `L` matrices spanning
the matrix algebra, and let `λ₂` be an eigenvalue of `E_A` of largest modulus among those
different from `1`, with correlation length `ξ = -1/log|λ₂| > 0`. Let `ψ_N` be unit vectors
prepared in depth `T_N` with `T_N = o(log N)`. Then `ε(φ_N, ψ_N) = 1 - |⟨φ_N|ψ_N⟩| > 1/2`
for all sufficiently large `N`.

This is arXiv:2307.01696, Theorem 1 (label `th:1`: "If `T=o(log N)` there is some `N_0` such
that for all `N>N_0` we have `ε > 1/2`"), in the setting stated before it: `φ_N` generated
"by a normal tensor `A`, with finite correlation length `ξ>0`", and `ψ_N` "obtained from
depth-`T` local quantum circuits applied to product states". The tensor is taken in the gauge
of the source's eq. (5); see the module docstring for this scope restriction. The hypothesis
`T_N = o(log N)` is `Asymptotics.IsLittleO` along `atTop`. -/
theorem eventually_one_half_lt_infidelity_of_isLittleO_log {A : MPSTensor d D} {L : ℕ}
    (hL1 : 1 ≤ L) (hL : Kraus.IsNBlkInjective A L) (hA : ∑ i, (A i)ᴴ * A i = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hρfix : Kraus.mapLM A ρ = ρ)
    (hρtr : Matrix.trace ρ = 1) {lam₂ : ℂ}
    (hlam₂ : Module.End.HasEigenvalue (Kraus.mapLM A) lam₂) (hlam₂1 : lam₂ ≠ 1)
    (hmax : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖lam₂‖)
    (hξ : 0 < correlationLength lam₂) {T : ℕ → ℕ}
    (hT : (fun N ↦ (T N : ℝ)) =o[atTop] fun N ↦ Real.log N) (ψ : ∀ N, Cfg d N → ℂ)
    (hψ : ∀ (N : ℕ) [NeZero N],
      QuantumCircuit.IsPreparedInDepth (QuantumCircuit.Geometry.ring N) (T N) (ψ N))
    (hψ1 : ∀ N, star (ψ N) ⬝ᵥ ψ N = 1) :
    ∀ᶠ N in atTop, 1 / 2 <
      1 - ‖⟪normalizedMPVState A N, (WithLp.toLp 2 (ψ N) : EuclideanSpace ℂ (Cfg d N))⟫_ℂ‖ := by
  obtain ⟨C, hC⟩ := exists_log_le_of_infidelity_le_one_half hL1 hL hA hρ hρfix hρtr hlam₂ hlam₂1
    hmax hξ
  filter_upwards [eventually_add_log_lt_mul_log hT (div_pos hξ four_pos) C, eventually_ne_atTop 0]
    with N hN hN0
  have : NeZero N := ⟨hN0⟩
  exact lt_of_not_ge fun h => (hC (T N) N (ψ N) (hψ N) (hψ1 N) h).not_gt hN

/-- **No preparation in depth `o(log N)`, for a tensor normal by block injectivity**
(arXiv:2307.01696, Theorem 1). Let the products of some fixed number of matrices of `A` span the
matrix algebra (`Kraus.IsNormal`, the chapter's `def:normal`), let `λ₁` be an eigenvalue of `E_A`
of largest modulus, and let `λ₂` be an eigenvalue of largest modulus among those different from
`λ₁`, with correlation length `ξ = -1/ln|λ₂/λ₁| > 0`. If unit vectors `ψ_N` are prepared from
product vectors by local circuits of depth `T_N = o(log N)`, then `ε(φ_N, ψ_N) > 1/2` for all
sufficiently large `N`.

The source normalizes "`λ_1 = 1`" in its definition of a normal tensor; here the normalization
is part of the proof of `exists_log_le_of_infidelity_le_one_half_of_isNormal`. -/
theorem eventually_one_half_lt_infidelity_of_isNormal {A : MPSTensor d D} (hA : Kraus.IsNormal A)
    {lam₁ lam₂ : ℂ} (hlam₁ : Module.End.HasEigenvalue (Kraus.mapLM A) lam₁)
    (hlam₁max : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → ‖μ‖ ≤ ‖lam₁‖)
    (hlam₂ : Module.End.HasEigenvalue (Kraus.mapLM A) lam₂) (hlam₂1 : lam₂ ≠ lam₁)
    (hmax : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ lam₁ → ‖μ‖ ≤ ‖lam₂‖)
    (hξ : 0 < correlationLength (lam₂ / lam₁)) {T : ℕ → ℕ}
    (hT : (fun N ↦ (T N : ℝ)) =o[atTop] fun N ↦ Real.log N) (ψ : ∀ N, Cfg d N → ℂ)
    (hψ : ∀ (N : ℕ) [NeZero N],
      QuantumCircuit.IsPreparedInDepth (QuantumCircuit.Geometry.ring N) (T N) (ψ N))
    (hψ1 : ∀ N, star (ψ N) ⬝ᵥ ψ N = 1) :
    ∀ᶠ N in atTop, 1 / 2 <
      1 - ‖⟪normalizedMPVState A N, (WithLp.toLp 2 (ψ N) : EuclideanSpace ℂ (Cfg d N))⟫_ℂ‖ := by
  obtain ⟨C, hC⟩ := exists_log_le_of_infidelity_le_one_half_of_isNormal hA hlam₁ hlam₁max hlam₂
    hlam₂1 hmax hξ
  filter_upwards [eventually_add_log_lt_mul_log hT (div_pos hξ four_pos) C, eventually_ne_atTop 0]
    with N hN hN0
  have : NeZero N := ⟨hN0⟩
  exact lt_of_not_ge fun h => (hC (T N) N (ψ N) (hψ N) (hψ1 N) h).not_gt hN

/-- **No preparation in depth `o(log N)`** (arXiv:2307.01696, Theorem 1). Let `A` be normal in
the source's sense: irreducible, with `E_A` having "a unique largest eigenvalue `λ_1 = 1` and no
other of the same magnitude" (the definition after eq. (4); `IsNormalTensor`). Let `λ₂` be an
eigenvalue of `E_A` of largest modulus among those different from `1`, with correlation length
`ξ = -1/ln|λ₂| > 0`. If unit vectors `ψ_N` are prepared from product vectors by local circuits
of depth `T_N = o(log N)`, then `ε(φ_N, ψ_N) = 1 - |⟨φ_N|ψ_N⟩| > 1/2` for all sufficiently
large `N`.

This is `eventually_one_half_lt_infidelity_of_isNormal` with `λ₁ = 1`. -/
theorem eventually_one_half_lt_infidelity_of_isNormalTensor {A : MPSTensor d D}
    (hA : IsNormalTensor A) {lam₂ : ℂ}
    (hlam₂ : Module.End.HasEigenvalue (Kraus.mapLM A) lam₂) (hlam₂1 : lam₂ ≠ 1)
    (hmax : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖lam₂‖)
    (hξ : 0 < correlationLength lam₂) {T : ℕ → ℕ}
    (hT : (fun N ↦ (T N : ℝ)) =o[atTop] fun N ↦ Real.log N) (ψ : ∀ N, Cfg d N → ℂ)
    (hψ : ∀ (N : ℕ) [NeZero N],
      QuantumCircuit.IsPreparedInDepth (QuantumCircuit.Geometry.ring N) (T N) (ψ N))
    (hψ1 : ∀ N, star (ψ N) ⬝ᵥ ψ N = 1) :
    ∀ᶠ N in atTop, 1 / 2 <
      1 - ‖⟪normalizedMPVState A N, (WithLp.toLp 2 (ψ N) : EuclideanSpace ℂ (Cfg d N))⟫_ℂ‖ := by
  have h1 : Module.End.HasEigenvalue (Kraus.mapLM A) 1 :=
    (hA.primitive_transfer.ge (Set.mem_singleton 1)).1
  exact eventually_one_half_lt_infidelity_of_isNormal hA.isNormal h1 (fun μ hμ => by
    rcases eq_or_ne μ 1 with rfl | hμ1
    · rfl
    · simpa using (hmax μ hμ hμ1).trans (norm_pos_and_lt_one_of_correlationLength_pos hξ).2.le)
    hlam₂ hlam₂1 hmax (by rwa [div_one]) hT ψ hψ hψ1

end MPSTensor

end
