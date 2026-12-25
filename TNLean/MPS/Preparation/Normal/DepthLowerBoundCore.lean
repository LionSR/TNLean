/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Correlation.WindowCorrelator
public import TNLean.MPS.CanonicalForm.Correlation.WindowSeparation
public import QICLean.Circuit.Model.Unitary
import QICLean.Analysis.Norm.ExpectationOverlap
import TNLean.MPS.Preparation.Correlations.BlockVariance
import QICLean.Circuit.Model.UnitaryRing
import TNLean.MPS.CanonicalForm.Correlation.WindowClustering
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# The averaging step of the depth lower bound

This file carries out, for one system size `N` and one depth `T`, the comparison of averages of
translated observables in the normalized periodic vector `φ_N` of a normal tensor and in a unit
vector `ψ` prepared in depth `T`, in the chapter's proof of `thm:ldp_depth_lower_bound` (the
chapter's version of arXiv:2307.01696, Theorem 1).

With `e = ⟨𝒪_1⟩_φ`, `e' = ⟨𝒪'_{s'}⟩_φ`, the centred observables `𝒪 - e` and `𝒪' - e'` are
placed on the windows starting at `kΔ` and `kΔ + s' - 1`, `k < n`, with `Δ = s' + L + 2T` and
`n = ⌊N/Δ⌋`. If `|⟨φ_N|ψ⟩| ≥ 1/2`, the expectation-overlap inequality
(`LinearMap.IsSymmetric.norm_inner_mul_norm_sub_le`)
applied to the averages `Z₁ = (1/n) ∑ ±(𝒪 - e)^{(k)}` and
`Z₂ = (1/n) ∑ (𝒪 - e)^{(k)} (𝒪' - e')^{(k)}` gives
`|G_N(𝒪, 𝒪'; s')| ≤ 6S/√n` (`norm_mpvConnectedCorrelator_le_of_overlap`), where `S/√n` bounds
the standard deviations of such averages in both states
(`exists_norm_sub_inner_smul_add_le_div_sqrt`).

## Main results

* `MPSPreparation.sum_norm_inner_div_le_of_overlap`: the sign-choice step for `Z₁`.
* `MPSTensor.mpvExpectation_centred_pair`: the pair expectations in `φ_N` equal the connected
  correlator.
* `MPSTensor.HasAverageDeviationBound`: the bound `S/√n` on standard deviations of averages.
* `MPSTensor.exists_norm_sub_inner_smul_add_le_div_sqrt`: it holds for some `S`.
* `MPSTensor.norm_mpvConnectedCorrelator_le_of_overlap`: the bound `|G_N| ≤ 6S/√n`.
-/

@[expose] public section

open scoped Matrix BigOperators InnerProductSpace Matrix.Norms.Operator ComplexOrder

namespace MPSPreparation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- For a symmetric `Z` and unit vectors with `|⟨φ|ψ⟩| ≥ 1/2`,
`|⟨Z⟩_φ| ≤ 2 (σ_φ(Z) + σ_ψ(Z)) + |⟨Z⟩_ψ|` (chapter's proof of `thm:ldp_depth_lower_bound`,
from `LinearMap.IsSymmetric.norm_inner_mul_norm_sub_le`). -/
theorem norm_inner_le_of_overlap {φ ψ : E} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1)
    (hov : 1 / 2 ≤ ‖⟪φ, ψ⟫_ℂ‖) {Z : E →ₗ[ℂ] E} (hZ : Z.IsSymmetric) :
    ‖⟪φ, Z φ⟫_ℂ‖ ≤
      2 * (‖Z φ - ⟪φ, Z φ⟫_ℂ • φ‖ + ‖Z ψ - ⟪ψ, Z ψ⟫_ℂ • ψ‖) + ‖⟪ψ, Z ψ⟫_ℂ‖ := by
  have hov1 := hZ.norm_inner_mul_norm_sub_le hφ hψ
  have h1 := mul_le_mul_of_nonneg_right hov (norm_nonneg (⟪φ, Z φ⟫_ℂ - ⟪ψ, Z ψ⟫_ℂ))
  have h2 := norm_le_norm_sub_add ⟪φ, Z φ⟫_ℂ ⟪ψ, Z ψ⟫_ℂ
  linarith

/-- **The sign-choice step.** Let `φ, ψ` be unit vectors with `|⟨φ|ψ⟩| ≥ 1/2`, and let
`T_k`, `k < n`, be symmetric operators with `⟨T_k⟩_φ = 0`. If the standard deviations of every
average `Z = ∑ c_k T_k` with real `|c_k| ≤ 1/n` in `φ` and `ψ` add up to at most `S`, then
`(1/n) ∑ |⟨T_k⟩_ψ| ≤ 2S`.

This is the step "the choice `ε_k = sign x_k` gives `(1/n) ∑ |x_k| ≤ C₂ n^{-1/2}`" of the
chapter's proof of `thm:ldp_depth_lower_bound` (the chapter's version of arXiv:2307.01696,
Theorem 1). -/
theorem sum_norm_inner_div_le_of_overlap {φ ψ : E} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1)
    (hov : 1 / 2 ≤ ‖⟪φ, ψ⟫_ℂ‖) {n : ℕ} (T : Fin n → E →ₗ[ℂ] E) (hT : ∀ k, (T k).IsSymmetric)
    (h0 : ∀ k, ⟪φ, T k φ⟫_ℂ = 0) {S : ℝ}
    (hS : ∀ c : Fin n → ℝ, (∀ k, |c k| ≤ 1 / n) →
      ‖(∑ k, (c k : ℂ) • T k) φ - ⟪φ, (∑ k, (c k : ℂ) • T k) φ⟫_ℂ • φ‖ +
        ‖(∑ k, (c k : ℂ) • T k) ψ - ⟪ψ, (∑ k, (c k : ℂ) • T k) ψ⟫_ℂ • ψ‖ ≤ S) :
    (∑ k, ‖⟪ψ, T k ψ⟫_ℂ‖) / n ≤ 2 * S := by
  classical
  set x : Fin n → ℂ := fun k ↦ ⟪ψ, T k ψ⟫_ℂ with hx_def
  let ε : Fin n → ℝ := fun k ↦ if 0 ≤ (x k).re then 1 else -1
  have hεx : ∀ k, (ε k : ℂ) * x k = (‖x k‖ : ℂ) := by
    intro k
    have hx : ((x k).re : ℂ) = x k := (hT k).coe_re_inner_self_apply ψ
    have hn : ‖x k‖ = |(x k).re| := by
      conv_lhs => rw [← hx]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hn]
    simp only [ε]
    split_ifs with h
    · rw [abs_of_nonneg h, ← hx]; simp
    · rw [abs_of_neg (not_le.mp h)]
      conv_lhs => rw [← hx]
      push_cast
      ring
  let c : Fin n → ℝ := fun k ↦ ε k / n
  have hc : ∀ k, |c k| ≤ 1 / n := by
    intro k
    simp only [c, ε, abs_div, Nat.abs_cast]
    split_ifs <;> simp
  have hZsym : (∑ k, (c k : ℂ) • T k).IsSymmetric :=
    LinearMap.isSymmetric_sum _ fun k _ ↦ (hT k).smul (Complex.conj_ofReal _)
  have hZφ : ⟪φ, (∑ k, (c k : ℂ) • T k) φ⟫_ℂ = 0 := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right, h0,
      mul_zero, Finset.sum_const_zero]
  have hZψ : ⟪ψ, (∑ k, (c k : ℂ) • T k) ψ⟫_ℂ = (((∑ k, ‖x k‖) / n : ℝ) : ℂ) := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right, c]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [div_mul_eq_mul_div, hεx]
  have h := norm_inner_le_of_overlap hψ hφ (by rwa [norm_inner_symm]) hZsym
  have h' := hS c hc
  rw [hZφ, hZψ] at h h'
  rw [norm_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  change (∑ k, ‖x k‖) / n ≤ 2 * S
  linarith

/-- **The averaging step.** Let `φ, ψ` be unit vectors with `|⟨φ|ψ⟩| ≥ 1/2`, and let `T_k` and
`W_k`, `k < n`, be symmetric operators with `⟨T_k⟩_φ = 0`, `⟨W_k⟩_φ = G` and
`|⟨W_k⟩_ψ| ≤ 2 |⟨T_k⟩_ψ|`. If the standard deviations in `φ` and `ψ` of the averages of the `T_k`
and of the `W_k` with real weights `|c_k| ≤ 1/n` add up to at most `S`, then `|G| ≤ 6S`. -/
private theorem norm_le_six_mul_of_overlap {φ ψ : E} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1)
    (hov : 1 / 2 ≤ ‖⟪φ, ψ⟫_ℂ‖) {n : ℕ} (hn : 0 < n) {T W : Fin n → E →ₗ[ℂ] E}
    (hT : ∀ k, (T k).IsSymmetric) (hW : ∀ k, (W k).IsSymmetric) {G : ℂ}
    (hTφ : ∀ k, ⟪φ, T k φ⟫_ℂ = 0) (hWφ : ∀ k, ⟪φ, W k φ⟫_ℂ = G)
    (hWψ : ∀ k, ‖⟪ψ, W k ψ⟫_ℂ‖ ≤ 2 * ‖⟪ψ, T k ψ⟫_ℂ‖) {S : ℝ}
    (hS : ∀ X ∈ ({T, W} : Set (Fin n → E →ₗ[ℂ] E)), ∀ c : Fin n → ℝ, (∀ k, |c k| ≤ 1 / n) →
      ‖(∑ k, (c k : ℂ) • X k) φ - ⟪φ, (∑ k, (c k : ℂ) • X k) φ⟫_ℂ • φ‖ +
        ‖(∑ k, (c k : ℂ) • X k) ψ - ⟪ψ, (∑ k, (c k : ℂ) • X k) ψ⟫_ℂ • ψ‖ ≤ S) :
    ‖G‖ ≤ 6 * S := by
  have h1 := sum_norm_inner_div_le_of_overlap hφ hψ hov T hT hTφ (hS T (by simp))
  have h2 := norm_inner_le_of_overlap hφ hψ hov (Z := ∑ k, (((1 : ℝ) / n : ℝ) : ℂ) • W k)
    (LinearMap.isSymmetric_sum _ fun k _ ↦ (hW k).smul (Complex.conj_ofReal _))
  have h3 := hS W (by simp) (fun _ ↦ 1 / n) fun _ ↦ (abs_of_nonneg (by positivity)).le
  have hφW : ⟪φ, (∑ k, (((1 : ℝ) / n : ℝ) : ℂ) • W k) φ⟫_ℂ = G := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right, hWφ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hψW : ‖⟪ψ, (∑ k, (((1 : ℝ) / n : ℝ) : ℂ) • W k) ψ⟫_ℂ‖ ≤
      2 * ((∑ k, ‖⟪ψ, T k ψ⟫_ℂ‖) / n) := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right]
    rw [Finset.sum_div, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun k _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div,
      ← mul_div_assoc]
    gcongr
    exact hWψ k
  rw [hφW] at h2 h3
  linarith

end MPSPreparation

namespace MPSTensor

variable {d D : ℕ}

/-! ### Linearity and reality of normalized expectations -/

theorem mpvExpectation_sub (A : MPSTensor d D) (N : ℕ) (O O' : Matrix (Cfg d N) (Cfg d N) ℂ) :
    mpvExpectation A N (O - O') = mpvExpectation A N O - mpvExpectation A N O' := by
  simp only [mpvExpectation, map_sub, LinearMap.sub_apply, inner_sub_right]

theorem mpvExpectation_smul (A : MPSTensor d D) (N : ℕ) (c : ℂ)
    (O : Matrix (Cfg d N) (Cfg d N) ℂ) :
    mpvExpectation A N (c • O) = c * mpvExpectation A N O := by
  simp only [mpvExpectation, map_smul, LinearMap.smul_apply, inner_smul_right]
  ring

/-- The normalized expectation of the identity is `1` when `φ_N(A) ≠ 0`. -/
theorem mpvExpectation_one (A : MPSTensor d D) {N : ℕ} (h : mpvState A N ≠ 0) :
    mpvExpectation A N 1 = 1 := by
  have hχ : ‖((‖mpvState A N‖ : ℂ)⁻¹) • mpvState A N‖ = 1 := norm_normalizedMPVState h
  simp only [mpvExpectation, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [inner_self_eq_norm_sq_to_K, hχ]
  norm_num

/-- The normalized expectation of a Hermitian operator is real. -/
theorem star_mpvExpectation_of_isHermitian (A : MPSTensor d D) {N : ℕ}
    {O : Matrix (Cfg d N) (Cfg d N) ℂ} (hO : O.IsHermitian) :
    star (mpvExpectation A N O) = mpvExpectation A N O := by
  have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hO
  have h := hS.coe_re_inner_self_apply (((‖mpvState A N‖ : ℂ)⁻¹) • mpvState A N)
  change star ⟪_, _⟫_ℂ = ⟪_, _⟫_ℂ
  rw [← h]
  exact Complex.conj_ofReal _

/-! ### Pair expectations -/

/-- **Centred pairs.** With `e = ⟨𝒪_1⟩_φ` and `e' = ⟨𝒪'_{s'}⟩_φ`, the expectation in `φ_N` of
`(𝒪 - e)` on the window starting at `b` times `(𝒪' - e')` on the window starting at
`b + s' - 1` is the connected correlator `G_N(𝒪, 𝒪'; s')`, whatever `b`.

This is "`⟨φ_N|𝒪^{(k)} 𝒪'^{(k)}|φ_N⟩ = G_N(𝒪, 𝒪'; s')`" in the chapter's proof of
`thm:ldp_depth_lower_bound` (arXiv:2307.01696, eq. (TI-MPS2), translation invariance). -/
theorem mpvExpectation_centred_pair (A : MPSTensor d D) {L N b s : ℕ}
    (hLs : L + 1 ≤ s) (hb : b + (s - 1) + L ≤ N) (hne : mpvState A N ≠ 0)
    (O O' : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) {e e' : ℂ}
    (he : e = mpvExpectation A N
      (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow 0 (by omega)) O))
    (he' : e' = mpvExpectation A N
      (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow (s - 1) (by omega)) O')) :
    mpvExpectation A N
        ((ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow b (by omega)) O -
            e • 1) *
          (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow (b + (s - 1)) hb) O' -
            e' • 1)) =
      mpvConnectedCorrelator A N 0 (s - 1) O O' := by
  have hmul := mpvExpectation_placeAlong_chainWindow_mul_eq A (N := N) (a := b)
    (m := s - 1 - L) (by omega) O O'
  simp only [show L + (s - 1 - L) = s - 1 by omega] at hmul
  have hP : mpvExpectation A N
      (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow b (by omega)) O) = e := by
    rw [he, mpvExpectation_placeAlong_chainWindow_eq A (by omega) O]
  have hQ : mpvExpectation A N
      (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow (b + (s - 1)) hb) O') =
        e' := by
    rw [he', mpvExpectation_placeAlong_chainWindow_eq A hb O',
      mpvExpectation_placeAlong_chainWindow_eq A (a := s - 1) (by omega) O']
  simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
    mpvExpectation_sub, mpvExpectation_smul, mpvExpectation_one A hne, hmul, hP, hQ]
  rw [mpvConnectedCorrelator, ← he, ← he']
  ring

/-! ### Standard deviations of averages -/

/-- The standard deviations of averages are at most `S/√n`: for a Hermitian operator `X` of norm at
most `4` on `w` sites, placed on the windows starting at `kΔ`, `k < n`, with `w < Δ`,
`w + 2T ≤ Δ`, `nΔ ≤ N` and `n ≥ 1`, and for real weights `|c_k| ≤ 1/n`, the average
`Z = ∑ c_k X^{(k)}` satisfies `σ_φ(Z) + σ_ψ(Z) ≤ S/√n` in the normalized vector `φ = φ_N` and in
any unit vector `ψ` prepared in depth `T`. -/
def HasAverageDeviationBound (A : MPSTensor d D) (S : ℝ) : Prop :=
  ∀ (T w Δ n N : ℕ) [NeZero N] (ψ : Cfg d N → ℂ),
  QuantumCircuit.IsPreparedInDepth (QuantumCircuit.Geometry.ring N) T ψ →
  star ψ ⬝ᵥ ψ = 1 → ∀ (hw : 0 < w) (hwΔ : w < Δ),
  w + 2 * T ≤ Δ → ∀ (hnΔ : n * Δ ≤ N), 0 < n → mpvState A N ≠ 0 →
  ∀ X : Matrix (Fin w → Fin d) (Fin w → Fin d) ℂ, X.IsHermitian →
    ‖Matrix.toEuclideanCLM (n := Fin w → Fin d) (𝕜 := ℂ) X‖ ≤ 4 →
    ∀ c : Fin n → ℝ, (∀ k, |c k| ≤ 1 / n) →
      ‖(∑ k : Fin n, (c k : ℂ) • Matrix.toEuclideanLin
            (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow (k.val * Δ)
              (MPSPreparation.window_lt_and_le hw hwΔ.le hnΔ k.isLt).2) X))
            (((‖mpvState A N‖ : ℂ)⁻¹) • mpvState A N) -
          ⟪((‖mpvState A N‖ : ℂ)⁻¹) • mpvState A N,
            (∑ k : Fin n, (c k : ℂ) • Matrix.toEuclideanLin
              (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow (k.val * Δ)
                (MPSPreparation.window_lt_and_le hw hwΔ.le hnΔ k.isLt).2) X))
              (((‖mpvState A N‖ : ℂ)⁻¹) • mpvState A N)⟫_ℂ •
            (((‖mpvState A N‖ : ℂ)⁻¹) • mpvState A N)‖ +
        ‖(∑ k : Fin n, (c k : ℂ) • Matrix.toEuclideanLin
              (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow (k.val * Δ)
                (MPSPreparation.window_lt_and_le hw hwΔ.le hnΔ k.isLt).2) X))
            (WithLp.toLp 2 ψ) -
          ⟪(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Cfg d N)),
            (∑ k : Fin n, (c k : ℂ) • Matrix.toEuclideanLin
              (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow (k.val * Δ)
                (MPSPreparation.window_lt_and_le hw hwΔ.le hnΔ k.isLt).2) X))
              (WithLp.toLp 2 ψ)⟫_ℂ • (WithLp.toLp 2 ψ : EuclideanSpace ℂ (Cfg d N))‖ ≤
        S / Real.sqrt n

/-- **Standard deviations of averages in both states.** For a normal tensor in the gauge
`eq:ldp_normal_gauge` there is `S ≥ 0` with `HasAverageDeviationBound A S`.

This combines the two variance bounds of the chapter's proof of `thm:ldp_depth_lower_bound`
("every average of `n` of these operators … has variance at most `C₁/n` in `φ_N`" and "by
factorization its variance there is at most `4/n`"; the chapter's version of
arXiv:2307.01696, Theorem 1). -/
theorem exists_norm_sub_inner_smul_add_le_div_sqrt [NeZero D] {A : MPSTensor d D} {L₀ : ℕ}
    (hL1 : 1 ≤ L₀) (hL : Kraus.IsNBlkInjective A L₀) (hA : ∑ i, (A i)ᴴ * A i = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hρfix : Kraus.mapLM A ρ = ρ)
    (hρtr : Matrix.trace ρ = 1) {lam₂ : ℂ}
    (hmax : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖lam₂‖)
    (hlt1 : ‖lam₂‖ < 1) :
    ∃ S : ℝ, 0 ≤ S ∧ HasAverageDeviationBound A S := by
  set r : ℝ := (‖lam₂‖ + 1) / 2 with hr_def
  obtain ⟨C', hC'0, hvarφ⟩ := exists_norm_sub_inner_smul_sq_le_mpv hL1 hL hA hρ hρfix hρtr hmax
    (r := r) (by rw [hr_def]; linarith) (by rw [hr_def]; linarith) (M := 4) (by norm_num)
  refine ⟨Real.sqrt (3 * C') + Real.sqrt (3 * (2 * 4 ^ 2)), by positivity, ?_⟩
  intro T w Δ n N _ ψ hψ hψ1 hw hwΔ hwT hnΔ hn hne X hX hXn c hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ : ∀ {v a : ℝ}, 0 ≤ v → 0 ≤ a → v ^ 2 ≤ (1 / n) ^ 2 * (3 * n * a) →
      v ≤ Real.sqrt (3 * a) / Real.sqrt n := by
    intro v a hv ha h
    have e1 : (1 / (n : ℝ)) ^ 2 * (3 * n * a) = (Real.sqrt (3 * a) / Real.sqrt n) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hn0.le]
      field_simp
    rw [e1] at h
    exact (pow_le_pow_iff_left₀ hv (by positivity) two_ne_zero).mp h
  have h1 := hσ (norm_nonneg _) hC'0 (hvarφ w Δ n N hw hwΔ hnΔ hne X hX hXn c (1 / n) hc)
  have h2 := hσ (norm_nonneg _) (by norm_num)
    (MPSPreparation.norm_sub_inner_smul_sq_le_of_isPreparedInDepth hw hwT hnΔ hψ hψ1 hX hXn c hc)
  rw [add_div]
  exact add_le_add h1 h2

/-! ### The correlator bound -/

private theorem norm_mpvExpectation_placeAlong_le (A : MPSTensor d D) {L N : ℕ} [NeZero N]
    (w : Fin L ↪ Fin N) {O : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ}
    (hO : ‖Matrix.toEuclideanCLM (n := Fin L → Fin d) (𝕜 := ℂ) O‖ ≤ 1) :
    ‖mpvExpectation A N (ManyBody.placeAlong (X := fun _ ↦ Fin d) w O)‖ ≤ 1 :=
  (norm_mpvExpectation_le A N _).trans
    ((ManyBody.norm_placeAlong_le (X := fun _ ↦ Fin d) _ O).trans hO)

/-- In a state prepared in depth `T`, the expectation of a product of two operators on windows of
`L` sites at distance more than `2T` factorizes. -/
private theorem inner_window_mul_window_eq {T N L p r : ℕ} [NeZero N] {ψ : Cfg d N → ℂ}
    (hψ : QuantumCircuit.IsPreparedInDepth (QuantumCircuit.Geometry.ring N) T ψ)
    (hψ1 : star ψ ⬝ᵥ ψ = 1) (hr : 2 * T + L ≤ r) (hN : r + L + 2 * T ≤ N) (hp : p + L ≤ N)
    (hpr : p + r + L ≤ N) (X Y : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    ⟪(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Cfg d N)), Matrix.toEuclideanLin
        (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow p hp) X *
          ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow (p + r) hpr) Y)
        (WithLp.toLp 2 ψ)⟫_ℂ =
      ⟪(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Cfg d N)), Matrix.toEuclideanLin
          (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow p hp) X)
          (WithLp.toLp 2 ψ)⟫_ℂ *
        ⟪(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Cfg d N)), Matrix.toEuclideanLin
          (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow (p + r) hpr) Y)
          (WithLp.toLp 2 ψ)⟫_ℂ := by
  have hsep : ManyBody.IsGraphSeparated (SimpleGraph.cycleGraph N)
      (MPSPreparation.window N p L) (MPSPreparation.window N (p + r) L) (2 * T) :=
    MPSPreparation.isGraphSeparated_window (by omega) (by omega)
  have hmX := ManyBody.placeAlong_mem_supportedOperators (X := fun _ ↦ Fin d)
    (ManyBody.chainWindow p hp) X
  have hmY := ManyBody.placeAlong_mem_supportedOperators (X := fun _ ↦ Fin d)
    (ManyBody.chainWindow (p + r) hpr) Y
  rw [ManyBody.map_chainWindow] at hmX hmY
  rw [MPSPreparation.inner_toLp_toEuclideanLin, MPSPreparation.inner_toLp_toEuclideanLin,
    MPSPreparation.inner_toLp_toEuclideanLin]
  exact hψ.dotProduct_mul_eq_of_isGraphSeparated hψ1 hsep hmX hmY

/-- **The averaging bound.** Let `S` bound the standard deviations of averages as in
`exists_norm_sub_inner_smul_add_le_div_sqrt`, let `𝒪, 𝒪'` be Hermitian of norm one on `L`
sites, let `2T + L + 1 ≤ s'`, `Δ = s' + L + 2T` and `n = ⌊N/Δ⌋ ≥ 1`. If a unit vector `ψ`
prepared in depth `T` satisfies `|⟨φ_N|ψ⟩| ≥ 1/2`, then `|G_N(𝒪, 𝒪'; s')| ≤ 6S/√n`.

This is the right-hand inequality of eq. `eq:ldp_depth_contradiction` in the chapter's proof of
`thm:ldp_depth_lower_bound` (the chapter's version of arXiv:2307.01696, Theorem 1). -/
theorem norm_mpvConnectedCorrelator_le_of_overlap {A : MPSTensor d D} {S : ℝ}
    (hS : HasAverageDeviationBound A S)
    {T N L s' : ℕ} [NeZero N] {ψ : Cfg d N → ℂ}
    (hψ : QuantumCircuit.IsPreparedInDepth (QuantumCircuit.Geometry.ring N) T ψ)
    (hψ1 : star ψ ⬝ᵥ ψ = 1) (hne : mpvState A N ≠ 0)
    {O O' : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ} (hOh : O.IsHermitian)
    (hO'h : O'.IsHermitian) (hOn : ‖Matrix.toEuclideanCLM (n := Fin L → Fin d) (𝕜 := ℂ) O‖ = 1)
    (hO'n : ‖Matrix.toEuclideanCLM (n := Fin L → Fin d) (𝕜 := ℂ) O'‖ = 1) (hL0 : 0 < L)
    (hs' : 2 * T + L + 1 ≤ s') (hN : s' + L + 2 * T ≤ N)
    (hov : 1 / 2 ≤ ‖⟪((‖mpvState A N‖ : ℂ)⁻¹) • mpvState A N,
      (WithLp.toLp 2 ψ : EuclideanSpace ℂ (Cfg d N))⟫_ℂ‖) :
    ‖mpvConnectedCorrelator A N 0 (s' - 1) O O'‖ ≤
      6 * (S / Real.sqrt (N / (s' + L + 2 * T) : ℕ)) := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = s' + L + 2 * T := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n, n = N / Δ := ⟨_, rfl⟩
  rw [← hΔ, ← hn_def]
  have hnΔ : n * Δ ≤ N := hn_def ▸ Nat.div_mul_le_self N Δ
  have hn1 : 0 < n := hn_def ▸ Nat.div_pos (by omega) (by omega)
  have hχ : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Cfg d N))‖ = 1 :=
    MPSPreparation.norm_toLp_eq_one hψ1
  /- The centred observables. -/
  obtain ⟨e, he⟩ : ∃ e, e = mpvExpectation A N (ManyBody.placeAlong (X := fun _ ↦ Fin d)
    (ManyBody.chainWindow 0 (by omega)) O) := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ e', e' = mpvExpectation A N (ManyBody.placeAlong (X := fun _ ↦ Fin d)
    (ManyBody.chainWindow (s' - 1) (by omega)) O') := ⟨_, rfl⟩
  have hX : (O - e • 1).IsHermitian := hOh.sub_smul_one <| he ▸
    star_mpvExpectation_of_isHermitian A
      (ManyBody.isHermitian_placeAlong (X := fun _ ↦ Fin d) _ hOh)
  have hY : (O' - e' • 1).IsHermitian := hO'h.sub_smul_one <| he' ▸
    star_mpvExpectation_of_isHermitian A
      (ManyBody.isHermitian_placeAlong (X := fun _ ↦ Fin d) _ hO'h)
  have hXn : ‖Matrix.toEuclideanCLM (n := Fin L → Fin d) (𝕜 := ℂ) (O - e • 1)‖ ≤ 2 := by
    linarith [Matrix.norm_toEuclideanCLM_sub_smul_one_le O e,
      he ▸ norm_mpvExpectation_placeAlong_le A (ManyBody.chainWindow 0 (by omega)) hOn.le]
  have hYn : ‖Matrix.toEuclideanCLM (n := Fin L → Fin d) (𝕜 := ℂ) (O' - e' • 1)‖ ≤ 2 := by
    linarith [Matrix.norm_toEuclideanCLM_sub_smul_one_le O' e',
      he' ▸ norm_mpvExpectation_placeAlong_le A (ManyBody.chainWindow (s' - 1) (by omega)) hO'n.le]
  have hcentred : ∀ b (hb : b + (s' - 1) + L ≤ N), mpvExpectation A N
      (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow b (by omega)) (O - e • 1) *
        ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow (b + (s' - 1)) hb)
          (O' - e' • 1)) = mpvConnectedCorrelator A N 0 (s' - 1) O O' := fun b hb ↦ by
    simp only [ManyBody.placeAlong_sub, ManyBody.placeAlong_smul, ManyBody.placeAlong_one]
    exact mpvExpectation_centred_pair A (by omega) hb hne O O' he he'
  have hcentred₁ : ∀ b (hb : b + L ≤ N), mpvExpectation A N (ManyBody.placeAlong
      (X := fun _ ↦ Fin d) (ManyBody.chainWindow b hb) (O - e • 1)) = 0 := fun b hb ↦ by
    rw [ManyBody.placeAlong_sub, ManyBody.placeAlong_smul, ManyBody.placeAlong_one,
      mpvExpectation_sub, mpvExpectation_smul, mpvExpectation_one A hne, he,
      mpvExpectation_placeAlong_chainWindow_eq A hb O, mul_one, sub_self]
  generalize O - e • 1 = X at *
  generalize O' - e' • 1 = Y at *
  /- The pair operator on `w = s' - 1 + L` sites. -/
  obtain ⟨w, hw⟩ : ∃ w, w = s' - 1 + L := ⟨_, rfl⟩
  set P := ManyBody.placeAlong (X := fun _ ↦ Fin d)
    (ManyBody.chainWindow (N := w) 0 (by omega)) X
  set Q := ManyBody.placeAlong (X := fun _ ↦ Fin d)
    (ManyBody.chainWindow (N := w) (s' - 1) (by omega)) Y
  have hcomm : Commute P Q := by
    refine ManyBody.commute_placeAlong_of_disjoint (X := fun _ ↦ Fin d) _ ?_ X Y
    rw [ManyBody.map_chainWindow, ManyBody.map_chainWindow, Finset.disjoint_left]
    intro k hk hk'
    rw [ManyBody.mem_interval] at hk hk'
    omega
  have hW : (P * Q).IsHermitian :=
    ((ManyBody.isHermitian_placeAlong _ hX).commute_iff (ManyBody.isHermitian_placeAlong _ hY)).1
      hcomm
  have hWn : ‖Matrix.toEuclideanCLM (n := Fin w → Fin d) (𝕜 := ℂ) (P * Q)‖ ≤ 4 := by
    have hP : ‖Matrix.toEuclideanCLM (n := Fin w → Fin d) (𝕜 := ℂ) P‖ ≤ 2 :=
      (ManyBody.norm_placeAlong_le (X := fun _ ↦ Fin d) _ X).trans hXn
    have hQ : ‖Matrix.toEuclideanCLM (n := Fin w → Fin d) (𝕜 := ℂ) Q‖ ≤ 2 :=
      (ManyBody.norm_placeAlong_le (X := fun _ ↦ Fin d) _ Y).trans hYn
    exact (Matrix.norm_toEuclideanCLM_mul_le _ _).trans
      ((mul_le_mul hP hQ (norm_nonneg _) zero_le_two).trans_eq (by norm_num))
  /- The operators of the blocks. -/
  have hwinL := fun k : Fin n ↦ (MPSPreparation.window_lt_and_le (N := N) (w := L) hL0
    (by omega) hnΔ k.isLt).2
  have hwinW := fun k : Fin n ↦ (MPSPreparation.window_lt_and_le (N := N) (w := w) (by omega)
    (by omega) hnΔ k.isLt).2
  have hQwin : ∀ k : Fin n, k.val * Δ + (s' - 1) + L ≤ N := fun k ↦ by
    have := hwinW k
    omega
  have hPQ : ∀ k : Fin n, ManyBody.placeAlong (X := fun _ ↦ Fin d)
      (ManyBody.chainWindow (k.val * Δ) (hwinW k)) (P * Q) =
        ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow (k.val * Δ) (hwinL k)) X *
          ManyBody.placeAlong (X := fun _ ↦ Fin d)
            (ManyBody.chainWindow (k.val * Δ + (s' - 1)) (hQwin k)) Y := fun k ↦ by
    simp only [P, Q, ManyBody.placeAlong_mul, ManyBody.placeAlong_placeAlong,
      ManyBody.chainWindow_trans_chainWindow, add_zero]
  refine MPSPreparation.norm_le_six_mul_of_overlap (norm_normalizedMPVState hne) hχ hov hn1
    (T := fun k ↦ Matrix.toEuclideanLin (ManyBody.placeAlong (X := fun _ ↦ Fin d)
      (ManyBody.chainWindow (k.val * Δ) (hwinL k)) X))
    (W := fun k ↦ Matrix.toEuclideanLin (ManyBody.placeAlong (X := fun _ ↦ Fin d)
      (ManyBody.chainWindow (k.val * Δ) (hwinW k)) (P * Q)))
    (fun k ↦ Matrix.isSymmetric_toEuclideanLin_iff.mpr (ManyBody.isHermitian_placeAlong _ hX))
    (fun k ↦ Matrix.isSymmetric_toEuclideanLin_iff.mpr (ManyBody.isHermitian_placeAlong _ hW))
    (fun k ↦ hcentred₁ _ (hwinL k)) (fun k ↦ ?_) (fun k ↦ ?_) ?_
  · change mpvExpectation A N _ = _
    rw [hPQ k]
    exact hcentred _ (hQwin k)
  · rw [hPQ k, inner_window_mul_window_eq hψ hψ1 (by omega) (by omega) (hwinL k) (hQwin k) X Y,
      norm_mul, mul_comm]
    gcongr
    exact (MPSPreparation.norm_inner_apply_le (Matrix.toEuclideanCLM (n := Cfg d N) (𝕜 := ℂ) _)
      hχ).trans ((ManyBody.norm_placeAlong_le (X := fun _ ↦ Fin d) _ Y).trans hYn)
  · rintro _ (rfl | rfl) c hc
    · exact hS T L Δ n N ψ hψ hψ1 hL0 (by omega) (by omega) hnΔ hn1 hne X hX
        (hXn.trans (by norm_num)) c hc
    · exact hS T w Δ n N ψ hψ hψ1 (by omega) (by omega) (by omega) hnΔ hn1 hne _ hW hWn c hc

end MPSTensor
