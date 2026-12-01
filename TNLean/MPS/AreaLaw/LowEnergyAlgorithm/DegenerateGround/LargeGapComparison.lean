/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.ManyBody.Hamiltonian.Chain.GapUpperBound
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalDGSharpApproximation
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.LowDensityEntropy

/-!
# The capped-gap estimates in the printed large-gap form

The Schmidt-rank, matrix product state, and regional entropy estimates for a
degenerate ground space use the capped gap `g = min γ 1`. Theorem 4.9 of Arad,
Landau, Vazirani and Vidick, arXiv:1602.08828v2, source lines 1048–1099, prints
the exponent

  `γ⁻¹ log³ d + γ^{-1/4} log^{3/4}(1/δ) log d`

and entropy remainder `γ⁻¹ log³ d` with the uncapped gap. Since
`1 / g = max γ 1 / γ`, the capped exponent and entropy remainder are at most
`max γ 1` times the printed ones. The gap bound of
`QICLean.ManyBody.Hamiltonian.Chain.GapUpperBound` gives
`max γ 1 ≤ 1 + log r / log q`, so the two expressions differ by at most this
factor; it equals one when `r < q`, in particular for a unique ground state.
For frustration-free chains, `TNLean.MPS.AreaLaw.ALVV.FrustrationFreeLargeGap`
improves this factor to the rank-independent sharp bound `γ ≤ 2`.

**Scope restriction (gap dependence):** For general (possibly frustrated)
chains with `γ > 1` and `r ≥ q`, the printed expression is reached only up to
the factor `max γ 1 ≤ 1 + log r / log q` in the exponent and entropy
remainder; the printed improvement with a single factor `r` is not proved in
the frustrated regime. Documented in
`docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

open ManyBody (interval)

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace
open ManyBody.BondInteraction (gap_le_one_add_log_div_log)

namespace TNLean.MPS.AreaLaw.ALVV

/-- The capped exponent is at most `max γ 1` times the uncapped printed
exponent. ALVV, arXiv:1602.08828v2, Theorem 4.9, source line 1080. -/
theorem capped_exponent_le_max_mul (gamma u a : ℝ) (hgamma : 0 < gamma) (hu : 0 ≤ u)
    (ha : 0 ≤ a) :
    u ^ 3 / min gamma 1 + (1 / min gamma 1) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u ≤
      max gamma 1 *
        (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) := by
  rcases le_or_gt gamma 1 with h | h
  · rw [min_eq_left h, max_eq_right h, one_mul]
  · rw [min_eq_right h.le, max_eq_left h.le, mul_add]
    have hinv0 : 0 < 1 / gamma := by positivity
    have hinv1 : 1 / gamma ≤ 1 := by rw [div_le_one hgamma]; exact h.le
    have hroot : 1 / gamma ≤ (1 / gamma) ^ (1 / 4 : ℝ) :=
      Real.self_le_rpow_of_le_one hinv0.le hinv1 (by norm_num)
    have hone : 1 ≤ gamma * (1 / gamma) ^ (1 / 4 : ℝ) := by
      calc (1 : ℝ) = gamma * (1 / gamma) := by field_simp
        _ ≤ gamma * (1 / gamma) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hroot hgamma.le
    have hfirst : u ^ 3 / 1 = gamma * (u ^ 3 / gamma) := by field_simp
    have hrest : 0 ≤ a ^ (3 / 4 : ℝ) * u := by positivity
    rw [div_one, div_one, Real.one_rpow, one_mul]
    rw [div_one] at hfirst
    nlinarith

/-- **Fixed-cut estimate with the uncapped gap.** Every original unit ground
vector has a normalized approximant whose Schmidt rank at the interval cut
satisfies the printed bound with the uncapped gap, up to the factor
`max γ 1` in the exponent, and `max γ 1 ≤ 1 + log r / log q`. The universal
constant precedes every physical input. ALVV, arXiv:1602.08828v2,
Theorem 4.9, fixed-cut conclusion, source lines 1048–1085. -/
theorem exists_physical_dg_interval_normalized_approximation_uncapped :
    ∃ K : ℝ, 0 < K ∧
      ∀ (L q p r : ℕ), p ≤ r → r ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1
      let u : ℝ := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      let J := interval L p r
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      let e := Tm.trans (Submodule.euclideanTensorEquiv (J → Fin q) ({v // v ∉ J} → Fin q)).symm
      max gamma 1 ≤ 1 + Real.log (Module.finrank ℂ G : ℝ) / Real.log q ∧
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let a := 16 + Real.log (1 / g) + Real.log (1 / delta)
      ∀ (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ∃ φ : EuclideanSpace ℂ (Fin L → Fin q), ‖φ‖ = 1 ∧
        1 - delta ≤ ‖⟪φ, ψ⟫_ℂ‖ ∧
        Real.log (Matrix.schmidtRank (WithLp.ofLp (e φ)) : ℝ) ≤
          Real.log (Module.finrank ℂ G : ℝ) +
          K * max gamma 1 *
            (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
            (1 + Real.log a) := by
  obtain ⟨K, hK, hfixed⟩ := exists_physical_dg_interval_normalized_approximation
  refine ⟨K, hK, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap
    G g u J beta tau U Phi Tm e
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hg : 0 < g := lt_min hgamma (by norm_num)
  have hg1 : g ≤ 1 := min_le_right gamma 1
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).2 hg1)
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlogq, hlogg]
  refine ⟨?_, ?_⟩
  · have hgapbound := gap_le_one_add_log_div_log L q Φ h0 h1 mu nu gamma hmu hnu hmunu hgap
    have hGne : G ≠ ⊥ := hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl
    have hr : 1 ≤ Module.finrank ℂ G := Submodule.one_le_finrank_iff.mpr hGne
    have hlogr : 0 ≤ Real.log (Module.finrank ℂ G : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hr)
    have := div_nonneg hlogr hlogq
    exact max_le hgapbound (by linarith)
  intro delta hdelta hdelta1 a ψ hψG hψ
  obtain ⟨φ, hφ, hoverlap, hrank⟩ :=
    hfixed L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
      delta hdelta hdelta1 ψ hψG hψ
  refine ⟨φ, hφ, hoverlap, hrank.trans ?_⟩
  have ha : 1 ≤ a := by
    have hlogdelta := Real.log_nonneg ((one_le_div hdelta).2 hdelta1)
    dsimp only [a]
    linarith only [hlogg, hlogdelta]
  have hloga : 0 ≤ 1 + Real.log a := by linarith [Real.log_nonneg ha]
  have hcmp := capped_exponent_le_max_mul gamma u a hgamma hu (by linarith)
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcmp hK.le) hloga
  have : K * max gamma 1 *
      (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) * (1 + Real.log a) =
      K * (max gamma 1 *
      (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u)) *
        (1 + Real.log a) := by ring
  rw [this]
  linarith

/-- **One matrix product approximant with the uncapped gap.** Every original
unit ground vector has a normalized open-boundary matrix product approximant
of bond dimension `r B`, where `log B` satisfies the printed bound with the
uncapped gap up to the factor `max γ 1 ≤ 1 + log r / log q` in the exponent.
ALVV, arXiv:1602.08828v2, Theorem 4.9, global conclusion, source lines
1080–1086. -/
theorem exists_physical_dg_normalized_isOpenMPS_approximation_uncapped :
    ∃ K : ℝ, 0 < K ∧
      ∀ (L q : ℕ),
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      max gamma 1 ≤ 1 + Real.log (Module.finrank ℂ G : ℝ) / Real.log q ∧
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let b := 16 + Real.log (1 / g) + Real.log (16 * ((L : ℝ) + 1) / delta)
      ∃ B : ℕ, 1 ≤ B ∧
      Real.log (B : ℝ) ≤
        K * max gamma 1 *
          (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log b) ∧
      ∀ (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ∃ Φ : EuclideanSpace ℂ (Fin L → Fin q), ‖Φ‖ = 1 ∧
        IsOpenMPS L q (Module.finrank ℂ G * B) (fun x ↦ Φ x) ∧
        1 - delta ≤ ‖⟪Φ, ψ⟫_ℂ‖ ∧ ‖Φ - ψ‖ ^ 2 ≤ delta / 2 := by
  obtain ⟨K, hK, hglobal⟩ := exists_physical_dg_normalized_isOpenMPS_approximation
  refine ⟨K, hK, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap G g u
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hg : 0 < g := lt_min hgamma (by norm_num)
  have hg1 : g ≤ 1 := min_le_right gamma 1
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).2 hg1)
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlogq, hlogg]
  refine ⟨?_, ?_⟩
  · have hgapbound := gap_le_one_add_log_div_log L q Φ h0 h1 mu nu gamma hmu hnu hmunu hgap
    have hGne : G ≠ ⊥ := hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl
    have hr : 1 ≤ Module.finrank ℂ G := Submodule.one_le_finrank_iff.mpr hGne
    have hlogr : 0 ≤ Real.log (Module.finrank ℂ G : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hr)
    have := div_nonneg hlogr hlogq
    exact max_le hgapbound (by linarith)
  intro delta hdelta hdelta1 b
  obtain ⟨B, hB, hlogB, hvec⟩ :=
    hglobal L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap delta hdelta hdelta1
  refine ⟨B, hB, hlogB.trans ?_, hvec⟩
  have hb : 1 ≤ b := by
    have hL : (1 : ℝ) ≤ 16 * ((L : ℝ) + 1) / delta := by
      rw [le_div_iff₀ hdelta]
      have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      nlinarith
    have hlogL := Real.log_nonneg hL
    dsimp only [b]
    linarith only [hlogg, hlogL]
  have hlogb : 0 ≤ 1 + Real.log b := by linarith [Real.log_nonneg hb]
  have hcmp := capped_exponent_le_max_mul gamma u b hgamma hu (by linarith)
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcmp hK.le) hlogb
  have : K * max gamma 1 *
      (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u) * (1 + Real.log b) =
      K * (max gamma 1 *
      (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u)) *
        (1 + Real.log b) := by ring
  rw [this]
  linarith

/-- **Designated-cut and global matrix product approximant with the uncapped
gap.** Every original unit ground vector admits one normalized open-boundary
matrix product approximant satisfying both the sharper designated-cut rank
bound and the global bond-dimension bound simultaneously, with the uncapped
gap up to the factor `max γ 1 ≤ 1 + log r / log q`, together with strict
overlap, squared Euclidean accuracy, and pure-state trace-distance accuracy.
ALVV, arXiv:1602.08828v2, Theorem 4.9, source lines 1048–1086. -/
theorem exists_physical_dg_designated_isOpenMPS_approximation_uncapped :
    ∃ K : ℝ, 0 < K ∧
      ∀ (L q : ℕ),
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      max gamma 1 ≤ 1 + Real.log (Module.finrank ℂ G : ℝ) / Real.log q ∧
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let a := 16 + Real.log (1 / g) + Real.log (64 / delta)
      let b := 16 + Real.log (1 / g) + Real.log (64 * ((L : ℝ) + 1) / delta)
      ∃ Bs Bg : ℕ, 1 ≤ Bs ∧ Bs ≤ Bg ∧
        Real.log (Bs : ℝ) ≤
          K * max gamma 1 *
            (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
            (1 + Real.log a) ∧
        Real.log (Bg : ℝ) ≤
          K * max gamma 1 *
            (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u) *
            (1 + Real.log b) ∧
      ∀ (k0 : ℕ) (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ∃ Φ : EuclideanSpace ℂ (Fin L → Fin q), ‖Φ‖ = 1 ∧
        IsOpenMPS L q (Module.finrank ℂ G * Bg) (fun x ↦ Φ x) ∧
        (ManyBody.cutMatrix (interval L 0 k0) Φ).rank ≤ Module.finrank ℂ G * Bs ∧
        1 - delta < ‖⟪Φ, ψ⟫_ℂ‖ ∧ ‖Φ - ψ‖ ^ 2 ≤ delta / 2 ∧
        Matrix.traceDistance
          (Matrix.vecMulVec (WithLp.ofLp Φ) (star (WithLp.ofLp Φ)))
          (Matrix.vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ))) ≤ delta := by
  obtain ⟨K, hK, hdes⟩ := exists_physical_dg_designated_isOpenMPS_approximation
  refine ⟨K, hK, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap G g u
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hg : 0 < g := lt_min hgamma (by norm_num)
  have hg1 : g ≤ 1 := min_le_right gamma 1
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).2 hg1)
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlogq, hlogg]
  refine ⟨?_, ?_⟩
  · have hgapbound := gap_le_one_add_log_div_log L q Φ h0 h1 mu nu gamma hmu hnu hmunu hgap
    have hr : 1 ≤ Module.finrank ℂ G := Submodule.one_le_finrank_iff.mpr
      (hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl)
    have hlogr : 0 ≤ Real.log (Module.finrank ℂ G : ℝ) := Real.log_nonneg (by exact_mod_cast hr)
    exact max_le hgapbound (by linarith [div_nonneg hlogr hlogq])
  intro delta hdelta hdelta1 a b
  obtain ⟨Bs, Bg, hBs, hBsg, hlogBs, hlogBg, hvec⟩ :=
    hdes L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap delta hdelta hdelta1
  have hscale (x : ℝ) (hx : 1 ≤ x) :
      K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) * (1 + Real.log x) ≤
        K * max gamma 1 *
          (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log x) := by
    have hlogx : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
    have hcmp := capped_exponent_le_max_mul gamma u x hgamma hu (by linarith)
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcmp hK.le) hlogx
    have hrw : K * max gamma 1 *
        (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) * (1 + Real.log x) =
        K * (max gamma 1 *
        (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u)) *
          (1 + Real.log x) := by ring
    rw [hrw]
    exact hmul
  have ha : 1 ≤ a := by
    have hl : 0 ≤ Real.log (64 / delta) :=
      Real.log_nonneg ((one_le_div hdelta).2 (by linarith only [hdelta1]))
    dsimp only [a]; linarith only [hlogg, hl]
  have hb : 1 ≤ b := by
    have hden : 1 ≤ 64 * ((L : ℝ) + 1) / delta := by
      rw [le_div_iff₀ hdelta]
      have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      nlinarith
    dsimp only [b]; linarith only [hlogg, Real.log_nonneg hden]
  exact ⟨Bs, Bg, hBs, hBsg, hlogBs.trans (hscale a ha), hlogBg.trans (hscale b hb), hvec⟩

/-- **Regional entropy bound with the uncapped gap.** Every original unit ground
vector has regional von Neumann entropy bounded by `log r` plus the uncapped
cubic-logarithm remainder multiplied by `max γ 1 ≤ 1 + log r / log q`.
ALVV, arXiv:1602.08828v2, Theorem 4.9, entropy conclusion, source lines
1085–1099. -/
theorem exists_physical_dg_interval_entropy_bound_uncapped :
    ∃ Cbound : ℝ, 0 < Cbound ∧
      ∀ (L q p r : ℕ), p ≤ r → r ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1
      let J := interval L p r
      max gamma 1 ≤ 1 + Real.log (Module.finrank ℂ G : ℝ) / Real.log q ∧
      ∀ (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ManyBody.regionEntropy ψ J ≤ Real.log (Module.finrank ℂ G : ℝ) +
        Cbound * max gamma 1 / gamma *
          (1 + Real.log (q : ℝ) + Real.log (1 / g)) ^ 3 := by
  obtain ⟨Cbound, hC, hent⟩ := exists_physical_dg_interval_entropy_bound
  refine ⟨Cbound, hC, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap G g J
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  refine ⟨?_, ?_⟩
  · have hgapbound := gap_le_one_add_log_div_log L q Φ h0 h1 mu nu gamma hmu hnu hmunu hgap
    have hr : 1 ≤ Module.finrank ℂ G := Submodule.one_le_finrank_iff.mpr
      (hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl)
    have hlogr : 0 ≤ Real.log (Module.finrank ℂ G : ℝ) := Real.log_nonneg (by exact_mod_cast hr)
    exact max_le hgapbound (by linarith [div_nonneg hlogr hlogq])
  intro ψ hψG hψ
  have hbound := hent L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap ψ hψG hψ
  have hinv : 1 / g = max gamma 1 / gamma := by
    dsimp only [g]
    rcases le_or_gt gamma 1 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h.le, max_eq_left h.le, div_self hgamma.ne', div_one]
  have hEq : Cbound / g = Cbound * max gamma 1 / gamma := by
    calc Cbound / g = Cbound * (1 / g) := by ring
      _ = Cbound * (max gamma 1 / gamma) := by rw [hinv]
      _ = Cbound * max gamma 1 / gamma := by ring
  change ManyBody.regionEntropy ψ J ≤
    Real.log (Module.finrank ℂ G : ℝ) + Cbound / g * (1 + Real.log (q : ℝ) + Real.log (1 / g)) ^ 3
    at hbound
  rwa [hEq] at hbound

end TNLean.MPS.AreaLaw.ALVV
