/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Entropy.Cut.RightLocalLift
public import TNLean.MPS.Tensor.VaryingBond.OpenMPS
public import QICLean.Analysis.Order.LowEnergyPerturbation
public import QICLean.Analysis.TraceNorm.TraceDistance
public import QICLean.ManyBody.Hamiltonian.Models
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.GapAtMostTwo
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalDGSharpApproximation
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalDGViability
import QICLean.Spectral.LowEnergy.Coordinates

/-!
# The capped-gap estimates in the printed large-gap form

The Schmidt-rank, matrix product state, and regional entropy estimates for a
degenerate ground space use the capped gap `g = min γ 1`. Theorem 4.9 of Arad,
Landau, Vazirani and Vidick, arXiv:1602.08828v2, source lines 1048–1099, prints
the exponent

  `γ⁻¹ log³ d + γ^{-1/4} log^{3/4}(1/δ) log d`

and entropy remainder `γ⁻¹ log³ d` with the uncapped gap. Every nearest-neighbour
chain with `0 ≤ h_i ≤ 1` has `γ ≤ 2` (`TNLean.MPS.AreaLaw.ALVV.gap_le_two`), so
`1 / g ≤ 2 / γ` and the two forms differ only by a universal constant. The four
conclusions of the theorem follow with the uncapped gap.
-/

@[expose] public section

open ManyBody (interval)

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace

namespace TNLean.MPS.AreaLaw.ALVV

/-- A gap at most two and its cap at one have comparable inverses. -/
theorem one_div_min_one_le_two_div {gamma : ℝ} (hgamma : 0 < gamma) (hγ2 : gamma ≤ 2) :
    1 / min gamma 1 ≤ 2 / gamma := by
  rcases le_or_gt gamma 1 with h | h
  · rw [min_eq_left h]
    exact div_le_div_of_nonneg_right (by norm_num) hgamma.le
  · rw [min_eq_right h.le, div_one]
    exact (le_div_iff₀ hgamma).mpr (by linarith only [hγ2])

/-- For a gap at most two the capped exponent is at most twice the printed one. ALVV,
arXiv:1602.08828v2, Theorem 4.9, source line 1080. -/
theorem capped_exponent_le_two_mul {K gamma u x : ℝ} (hK : 0 < K) (hgamma : 0 < gamma)
    (hγ2 : gamma ≤ 2) (hu : 0 ≤ u) (hx : 1 ≤ x) :
    K * (u ^ 3 / min gamma 1 + (1 / min gamma 1) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) *
      (1 + Real.log x) ≤
    2 * K * (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) *
      (1 + Real.log x) := by
  have hinv := one_div_min_one_le_two_div hgamma hγ2
  have hg : 0 < min gamma 1 := lt_min hgamma one_pos
  have hroot : (1 / min gamma 1) ^ (1 / 4 : ℝ) ≤ 2 * (1 / gamma) ^ (1 / 4 : ℝ) := by
    calc (1 / min gamma 1) ^ (1 / 4 : ℝ) ≤ (2 * (1 / gamma)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (hinv.trans_eq (by ring)) (by norm_num)
      _ = 2 ^ (1 / 4 : ℝ) * (1 / gamma) ^ (1 / 4 : ℝ) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (1 / gamma) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right
          (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  have hcube : u ^ 3 / min gamma 1 ≤ 2 * (u ^ 3 / gamma) :=
    calc u ^ 3 / min gamma 1 = u ^ 3 * (1 / min gamma 1) := by ring
      _ ≤ u ^ 3 * (2 / gamma) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 2 * (u ^ 3 / gamma) := by ring
  have hlog : 0 ≤ 1 + Real.log x := by linarith only [Real.log_nonneg hx]
  calc _ ≤ K * (2 * (u ^ 3 / gamma) + 2 * (1 / gamma) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) *
        (1 + Real.log x) := by gcongr
    _ = _ := by ring

/-- The logarithmic parameter `1 + log q + log (1 / min γ 1)` is nonnegative. -/
theorem dg_log_dim_param_nonneg (q : ℕ) {gamma : ℝ} (hgamma : 0 < gamma) :
    0 ≤ 1 + Real.log (q : ℝ) + Real.log (1 / min gamma 1) := by
  linarith only [Real.log_natCast_nonneg q, log_one_div_min_one_nonneg hgamma]

/-- **Fixed-cut estimate with the uncapped gap.** Every original unit ground
vector has a normalized approximant whose Schmidt rank at the interval cut
satisfies the printed bound with the uncapped gap and a single factor `r`. The
universal constant precedes every physical input. ALVV, arXiv:1602.08828v2,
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
      let e := Entropy.regionConfigurationSplit q J
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let a := 16 + Real.log (1 / g) + Real.log (1 / delta)
      ∀ (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ∃ φ : EuclideanSpace ℂ (Fin L → Fin q), ‖φ‖ = 1 ∧
        1 - delta ≤ ‖⟪φ, ψ⟫_ℂ‖ ∧
        Real.log (Matrix.schmidtRank (WithLp.ofLp (e φ)) : ℝ) ≤
          Real.log (Module.finrank ℂ G : ℝ) +
          K * (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
            (1 + Real.log a) := by
  obtain ⟨K, hK, hfixed⟩ := exists_physical_dg_interval_normalized_approximation
  refine ⟨2 * K, by positivity, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap
    G g u J e delta hdelta hdelta1 a ψ hψG hψ
  obtain ⟨φ, hφ, hoverlap, hrank⟩ :=
    hfixed L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
      delta hdelta hdelta1 ψ (by convert hψG using 0) hψ
  with_reducible_and_instances
    exact ⟨φ, hφ, hoverlap, hrank.trans (add_le_add_right
      (capped_exponent_le_two_mul hK hgamma (gap_le_two Φ h0 h1 hmu hnu hmunu hgap)
        (dg_log_dim_param_nonneg q hgamma) (one_le_dg_log_param hgamma hdelta hdelta1)) _)⟩

/-- **One matrix product approximant with the uncapped gap.** Every original
unit ground vector has a normalized open-boundary matrix product approximant
of bond dimension `r B`, where `log B` satisfies the printed bound with the
uncapped gap. ALVV, arXiv:1602.08828v2, Theorem 4.9, global conclusion, source
lines 1080–1086. -/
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
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let b := 16 + Real.log (1 / g) + Real.log (16 * ((L : ℝ) + 1) / delta)
      ∃ B : ℕ, 1 ≤ B ∧
      Real.log (B : ℝ) ≤
        K * (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log b) ∧
      ∀ (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ∃ Φ : EuclideanSpace ℂ (Fin L → Fin q), ‖Φ‖ = 1 ∧
        IsOpenMPS L q (Module.finrank ℂ G * B) (fun x ↦ Φ x) ∧
        1 - delta ≤ ‖⟪Φ, ψ⟫_ℂ‖ ∧ ‖Φ - ψ‖ ^ 2 ≤ delta / 2 := by
  obtain ⟨K, hK, hglobal⟩ := exists_physical_dg_normalized_isOpenMPS_approximation
  refine ⟨2 * K, by positivity, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap G g u delta hdelta hdelta1 b
  obtain ⟨B, hB, hlogB, hvec⟩ :=
    hglobal L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap delta hdelta hdelta1
  exact ⟨B, hB, hlogB.trans (capped_exponent_le_two_mul hK hgamma
    (gap_le_two Φ h0 h1 hmu hnu hmunu hgap) (dg_log_dim_param_nonneg q hgamma)
    (one_le_dg_log_param hgamma hdelta (by linarith only [Nat.cast_nonneg (α := ℝ) L, hdelta1]))),
    by convert hvec using 0⟩

/-- **Designated-cut and global matrix product approximant with the uncapped
gap.** Every original unit ground vector admits one normalized open-boundary
matrix product approximant satisfying both the sharper designated-cut rank
bound and the global bond-dimension bound with the uncapped gap, together with
strict overlap, squared Euclidean accuracy, and pure-state trace-distance
accuracy. ALVV, arXiv:1602.08828v2, Theorem 4.9, source lines 1048–1086. -/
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
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let a := 16 + Real.log (1 / g) + Real.log (64 / delta)
      let b := 16 + Real.log (1 / g) + Real.log (64 * ((L : ℝ) + 1) / delta)
      ∃ Bs Bg : ℕ, 1 ≤ Bs ∧ Bs ≤ Bg ∧
        Real.log (Bs : ℝ) ≤
          K * (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
            (1 + Real.log a) ∧
        Real.log (Bg : ℝ) ≤
          K * (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u) *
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
  refine ⟨2 * K, by positivity, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap G g u delta hdelta hdelta1 a b
  obtain ⟨Bs, Bg, hBs, hBsg, hlogBs, hlogBg, hvec⟩ :=
    hdes L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap delta hdelta hdelta1
  have hγ2 := gap_le_two Φ h0 h1 hmu hnu hmunu hgap
  have hu := dg_log_dim_param_nonneg q hgamma
  exact ⟨Bs, Bg, hBs, hBsg,
    hlogBs.trans (capped_exponent_le_two_mul hK hgamma hγ2 hu
      (one_le_dg_log_param hgamma hdelta (by linarith only [hdelta1]))),
    hlogBg.trans (capped_exponent_le_two_mul hK hgamma hγ2 hu
      (one_le_dg_log_param hgamma hdelta
        (by linarith only [Nat.cast_nonneg (α := ℝ) L, hdelta1]))),
    by convert hvec using 0⟩

/-- **Regional entropy bound with the uncapped gap.** Every original unit ground
vector has regional von Neumann entropy at most `log r` plus the printed remainder
`γ⁻¹ (1 + log q + log (1 / min γ 1))³` times a universal constant. ALVV,
arXiv:1602.08828v2, Theorem 4.9, entropy conclusion, source lines 1085–1099. -/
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
      ∀ (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ManyBody.regionEntropy ψ J ≤ Real.log (Module.finrank ℂ G : ℝ) +
        Cbound / gamma * (1 + Real.log (q : ℝ) + Real.log (1 / g)) ^ 3 := by
  obtain ⟨C, hC, hent⟩ := exists_physical_dg_interval_entropy_bound
  refine ⟨2 * C, by positivity, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap G g J ψ hψG hψ
  refine (hent L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap ψ
    (by convert hψG using 0) hψ).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (dg_log_dim_param_nonneg q hgamma) 3)) _)
  calc C / min gamma 1 = C * (1 / min gamma 1) := by ring
    _ ≤ C * (2 / gamma) := mul_le_mul_of_nonneg_left
        (one_div_min_one_le_two_div hgamma (gap_le_two Φ h0 h1 hmu hnu hmunu hgap)) hC.le
    _ = 2 * C / gamma := by ring

end TNLean.MPS.AreaLaw.ALVV
