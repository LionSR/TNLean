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
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.SharpApproximationParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLowDensityApproximation
import TNLean.Algebra.SpectralGapWindow
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalDGViability
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.IndependentPhysicalDGPower
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.ShortRegionViableFamily
import QICLean.Channel.Schmidt.ViableSubspaceSchmidtRank
import QICLean.Probability.Sampling.ViableSubspaceMinimum
import TNLean.MPS.Tensor.OpenMPS.NormalizedSequentialApproximation
import QICLean.Spectral.LowEnergy.Coordinates
import QICLean.Analysis.TraceNorm.PureStateTraceDistance

/-!
# The explicit sharp logarithmic-rank estimate

The physical normalized approximation retains one logarithm of the full
ground-space dimension. Its remaining rank cost has inverse-gap cubic local
logarithms and a quarter-power gap, three-quarter-power accuracy term, with
an explicit logarithmic correction. This supports the fixed-cut conclusion
of ALVV, arXiv:1602.08828v2, Theorem 4.9, source lines 1048–1085.

Inside the gap every low-energy span is the ground space, so the fixed-cut estimate is derived
from the low-density one, Theorem `thm:al-ld`, lines 1096–1105, at window `min gamma 1 / 2`.
The source proves Theorem 4.9 directly.

**Local fix (parameter choice):** Independent scales replace the printed
nonuniform prescription; see `docs/paper-gaps/alvv16_approximation_parameters.tex`.
Applies to `exists_physical_dg_interval_normalized_approximation`,
`exists_physical_dg_normalized_isOpenMPS_approximation`,
`exists_physical_dg_designated_isOpenMPS_approximation`.

**Scope restriction (gap dependence):** The bounds use `min gamma 1`.
For `0 < gamma ≤ 1` this is the printed quantitative dependence; for larger
gaps it costs the factor `max gamma 1 ≤ 1 + log r / log q` in the exponent,
as proved in `TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.LargeGapComparison` and
recorded in `docs/paper-gaps/alvv16_approximation_parameters.tex`. Applies to
`exists_physical_dg_interval_normalized_approximation`,
`exists_physical_dg_normalized_isOpenMPS_approximation`,
`exists_physical_dg_designated_isOpenMPS_approximation`.

The distinct spectral values express Assumption (DG) of the source,
lines 275–279, which requires a second smallest eigenvalue.

It also contains the following results.

* `TNLean.MPS.AreaLaw.exists_physical_dg_normalized_isOpenMPS_approximation`: one physical matrix
  product approximant at all cuts.
* `TNLean.MPS.AreaLaw.exists_physical_dg_designated_isOpenMPS_approximation`: one physical matrix
  product approximant with a sharper designated cut, strict overlap, and trace-distance accuracy.
-/

@[expose] public section

section PhysicalDGApproximation

/-!
## Normalized approximations from the full physical ground space

A fixed viable subspace is enlarged using the independently chosen
truncation and polynomial scales. The approximating vectors are normalized
in the original Hilbert space, and their Schmidt ranks have the full original
ground-space dimension as a linear factor. This supports the fixed-cut
conclusion of ALVV, arXiv:1602.08828v2, Theorem 4.9, source lines 1048–1085.

The distinct spectral values express Assumption (DG) of the source,
lines 275–279, which requires a second smallest eigenvalue.
-/

open ManyBody (card_interval_le interval)

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace

namespace TNLean.MPS.AreaLaw

end TNLean.MPS.AreaLaw

end PhysicalDGApproximation

section PhysicalDGSharpApproximation

namespace TNLean.MPS.AreaLaw

/-- For any positive gap `γ`, `log (1 / min γ 1) ≥ 0`. Numerical auxiliary for ALVV,
arXiv:1602.08828v2, Theorem 4.9, source line 1080. -/
theorem log_one_div_min_one_nonneg {gamma : ℝ} (hgamma : 0 < gamma) :
    0 ≤ Real.log (1 / min gamma 1) :=
  Real.log_nonneg ((one_le_div (lt_min hgamma (by norm_num))).2 (min_le_right gamma 1))

/-- For any positive gap `γ` and `0 < δ ≤ c`, the logarithmic accuracy parameter
`16 + log (1 / min γ 1) + log (c / δ)` is at least `1`. Numerical auxiliary for ALVV,
arXiv:1602.08828v2, Theorem 4.9, source line 1080. -/
theorem one_le_dg_log_param {gamma delta c : ℝ} (hgamma : 0 < gamma) (hdelta : 0 < delta)
    (hdc : delta ≤ c) :
    1 ≤ 16 + Real.log (1 / min gamma 1) + Real.log (c / delta) := by
  linarith only [log_one_div_min_one_nonneg hgamma, Real.log_nonneg ((one_le_div hdelta).2 hdc)]

end TNLean.MPS.AreaLaw

open ManyBody (interval)

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace

namespace TNLean.MPS.AreaLaw

/-- A normalized approximation to every original unit ground vector satisfies
the explicit logarithmic Schmidt-rank estimate at each actual interval cut.
No rank, overlap or approximation premise is supplied. The universal constant
precedes the chain, Hamiltonian, gap, interval, accuracy and ground vector.
Supporting ALVV, arXiv:1602.08828v2, Theorem 4.9, fixed-cut conclusion,
source lines 1048–1085. -/
theorem exists_physical_dg_interval_normalized_approximation :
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
          K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
            (1 + Real.log a) := by
  classical
  obtain ⟨K, hK, hld⟩ := exists_uniform_bandwidth_low_density_fixed_cut_approximation
  refine ⟨32956 * K, by positivity, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap
    G g u J e delta hdelta hdelta1 a ψ hψG hψ
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hg : 0 < g := lt_min hgamma (by norm_num)
  have hg1 : g ≤ 1 := min_le_right gamma 1
  let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hwin (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ g / 2) :
      Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH + c) = G :=
    Submodule.spectralSpanLE_minEigenvalue_add_eq_of_gap hH hmu hgamma hc0
      (by linarith only [hc, hg, min_le_left gamma 1]) hgap
  have hψ' : ψ ∈ Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues
      (minEigenvalue hH + (g / 2 - g / 2)) := by
    rw [hwin _ (by rw [sub_self]) (by linarith only [hg])]; exact hψG
  obtain ⟨φ, hφ, hoverlap, hrank⟩ := hld (g / 2) (by positivity) L q p r (g / 2) (by omega)
    hpr hrL (by positivity) Φ h0 h1 delta hdelta hdelta1 ψ hψ' hψ
  obtain ⟨-, hinv, hinvL, h24, h24'⟩ := Real.log_one_div_low_density_gap_param hg hg1
  have hdl : 0 ≤ Real.log (1 / delta) := Real.log_nonneg ((one_le_div hdelta).2 hdelta1)
  have h2d : Real.log (2 / delta) = Real.log 2 + Real.log (1 / delta) := by
    rw [show 2 / delta = 2 * (1 / delta) by ring, Real.log_mul (by norm_num) (by positivity)]
  have hl2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have he0 : 0 ≤ Real.log (1 + g / 2) := Real.log_nonneg (by linarith only [hg])
  have he1 : Real.log (1 + g / 2) ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only [hg1])
  exact ⟨φ, hφ, hoverlap.le, hrank.trans (add_le_add
    (congrArg (fun S : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)) ↦
      Real.log (Module.finrank ℂ S : ℝ)) (hwin _ (by positivity) le_rfl)).le
    (Real.low_density_sharp_rate_le_of_gap (by omega) hg hg1 hK.le
      (by dsimp only [a]; linarith only [hinv, hdl])
      (by rw [hinvL, h2d]; linarith only [hinv, h24, Real.log_nonneg one_le_two, hdl, he0])
      (by rw [hinvL, h2d]; dsimp only [a]; linarith only [hinv, h24', hl2, hdl, he1])))⟩

end TNLean.MPS.AreaLaw

end PhysicalDGSharpApproximation

section PhysicalDGDesignatedApproximation

/-!
## One physical matrix product approximant with a sharper designated cut

The designated cut receives a constant fraction of the squared accuracy budget
while all remaining internal cuts share a length-dependent budget. Applying
the variable-rank sequential truncation at accuracy `delta ^ 2` produces one
normalized open-boundary matrix product state satisfying both the sharper
designated-cut rank bound and the global bond bound, together with strict
overlap, squared Euclidean error, and pure-state trace-distance accuracy.
This gives the simultaneous fixed-cut and global MPS reading of ALVV,
arXiv:1602.08828v2, Theorem 4.9, source lines 1048–1086.
-/

open ManyBody (cutMatrix interval)

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace Matrix

namespace TNLean.MPS.AreaLaw

/-- Every original unit ground vector admits one normalized open-boundary matrix
product approximant satisfying both the sharper designated-cut rank bound and
the global bond-dimension bound simultaneously, with strict overlap, squared
Euclidean accuracy, and pure-state trace-distance accuracy. Both integer
factors are chosen before the designated cut and vector. Supporting ALVV,
arXiv:1602.08828v2, Theorem 4.9, source lines 1048–1086. -/
theorem exists_physical_dg_designated_isOpenMPS_approximation :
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
          K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
            (1 + Real.log a) ∧
        Real.log (Bg : ℝ) ≤
          K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u) *
            (1 + Real.log b) ∧
      ∀ (k0 : ℕ) (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ∃ Φ : EuclideanSpace ℂ (Fin L → Fin q), ‖Φ‖ = 1 ∧
        IsOpenMPS L q (Module.finrank ℂ G * Bg) (fun x ↦ Φ x) ∧
        (cutMatrix (interval L 0 k0) Φ).rank ≤ Module.finrank ℂ G * Bs ∧
        1 - delta < ‖⟪Φ, ψ⟫_ℂ‖ ∧ ‖Φ - ψ‖ ^ 2 ≤ delta / 2 ∧
        Matrix.traceDistance
          (Matrix.vecMulVec (WithLp.ofLp Φ) (star (WithLp.ofLp Φ)))
          (Matrix.vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ))) ≤ delta := by
  classical
  obtain ⟨K, hK, hld⟩ := exists_uniform_bandwidth_low_density_single_vector_approximation
  refine ⟨32956 * K, by positivity, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap G g u delta hdelta hdelta1 a b
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hg : 0 < g := lt_min hgamma (by norm_num)
  have hg1 : g ≤ 1 := min_le_right gamma 1
  let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hwin (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ g / 2) :
      Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH + c) = G :=
    Submodule.spectralSpanLE_minEigenvalue_add_eq_of_gap hH hmu hgamma hc0
      (by linarith only [hc, hg, min_le_left gamma 1]) hgap
  have hGe := hwin (g / 2) (by positivity) le_rfl
  have hd2 : 0 < delta ^ 2 := by positivity
  have hd2le : delta ^ 2 ≤ delta := by nlinarith only [hdelta, hdelta1]
  obtain ⟨Bs, Bg, hBs, hBsg, hlogBs, hlogBg, hvec⟩ := hld (g / 2) (by positivity) L q (g / 2)
    (by omega) (by positivity) Φ h0 h1 (delta ^ 2) hd2 (hd2le.trans hdelta1)
  -- squaring the accuracy at most doubles the logarithmic accuracy variables
  obtain ⟨-, hinv, hinvL, h24, h24'⟩ := Real.log_one_div_low_density_gap_param hg hg1
  have hld0 : Real.log delta ≤ 0 := Real.log_nonpos hdelta.le hdelta1
  have hl2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hl20 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have h128 : Real.log 128 = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; push_cast; ring
  have h64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; push_cast; ring
  have he0 : 0 ≤ Real.log (1 + g / 2) := Real.log_nonneg (by linarith only [hg])
  have he1 : Real.log (1 + g / 2) ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only [hg1])
  have hLl : 0 ≤ Real.log ((L : ℝ) + 1) := Real.log_nonneg (by linarith only [L.cast_nonneg (α := ℝ)])
  have hdiv (c e : ℝ) (hc : 0 < c) (he : 0 < e) : Real.log (c / e) = Real.log c - Real.log e :=
    Real.log_div hc.ne' he.ne'
  have hsq : Real.log (delta ^ 2) = 2 * Real.log delta := by rw [Real.log_pow]; push_cast; ring
  have hmul : Real.log (128 * ((L : ℝ) + 1)) = Real.log 128 + Real.log ((L : ℝ) + 1) :=
    Real.log_mul (by norm_num) (by positivity)
  have hmul' : Real.log (64 * ((L : ℝ) + 1)) = Real.log 64 + Real.log ((L : ℝ) + 1) :=
    Real.log_mul (by norm_num) (by positivity)
  have ha := hdiv 64 delta (by norm_num) hdelta
  have hb := hdiv (64 * ((L : ℝ) + 1)) delta (by positivity) hdelta
  have haL := hdiv 128 (delta ^ 2) (by norm_num) hd2
  have hbL := hdiv (128 * ((L : ℝ) + 1)) (delta ^ 2) (by positivity) hd2
  refine ⟨Bs, Bg, hBs, hBsg,
    hlogBs.trans (Real.low_density_sharp_rate_le_of_gap (by omega) hg hg1 hK.le
      (by dsimp only [a]; rw [ha, h64]; linarith only [hinv, hld0, hl20])
      (by rw [hinvL, haL, hsq, h128]; linarith only [hinv, h24, hld0, hl20, he0])
      (by dsimp only [a]; rw [hinvL, haL, hsq, h128, ha, h64]
          linarith only [hinv, h24', hld0, hl2, hl20, he1])),
    hlogBg.trans (Real.low_density_sharp_rate_le_of_gap (by omega) hg hg1 hK.le
      (by dsimp only [b]; rw [hb, hmul', h64]; linarith only [hinv, hld0, hl20, hLl])
      (by rw [hinvL, hbL, hsq, hmul, h128]; linarith only [hinv, h24, hld0, hl20, he0, hLl])
      (by dsimp only [b]; rw [hinvL, hbL, hsq, hmul, h128, hb, hmul', h64]
          linarith only [hinv, h24', hld0, hl2, hl20, he1, hLl])), fun k0 ψ hψG hψ ↦ ?_⟩
  obtain ⟨Φout, hΦ, hmps, hrank, hoverlap, hdist⟩ := hvec k0 ψ
    (by beta_reduce; rw [hwin _ (by rw [sub_self]) (by linarith only [hg])]; exact hψG) hψ
  have hdist' : ‖Φout - ψ‖ ^ 2 ≤ delta ^ 2 / 2 := hdist
  have hnormle : ‖Φout - ψ‖ ≤ delta :=
    (sq_le_sq₀ (norm_nonneg _) hdelta.le).mp (by linarith only [hdist', sq_nonneg delta])
  refine ⟨Φout, hΦ, hGe ▸ hmps, hGe ▸ hrank, by linarith only [hoverlap, hd2le],
    by linarith only [hdist', hd2le], ?_⟩
  exact (Matrix.traceDistance_vecMulVec_le_norm_sub hΦ hψ).trans hnormle

end TNLean.MPS.AreaLaw

end PhysicalDGDesignatedApproximation

section PhysicalDGGlobalApproximation

/-!
## One physical matrix product approximant at all cuts

The approximant with a sharper designated cut already has the global bond bound.
Its accuracy variable exceeds the one used here by `log 4`, which changes only the
universal constant. This supports the global matrix product state
conclusion of ALVV, arXiv:1602.08828v2, Theorem 4.9, source lines 1080–1086.

The distinct spectral values express Assumption (DG) of the source,
lines 275–279, which requires a second smallest eigenvalue.
-/

open ManyBody (interval)

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace Matrix

namespace TNLean.MPS.AreaLaw

/-- Every original ground vector has one normalized open-boundary matrix
product approximant with simultaneous bond control at all cuts. The factor
beyond the ground-space dimension is chosen before the vector.
Supporting ALVV, arXiv:1602.08828v2, Theorem 4.9, global conclusion,
source lines 1080–1086. -/
theorem exists_physical_dg_normalized_isOpenMPS_approximation :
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
        K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log b) ∧
      ∀ (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ∃ Φ : EuclideanSpace ℂ (Fin L → Fin q), ‖Φ‖ = 1 ∧
        IsOpenMPS L q (Module.finrank ℂ G * B) (fun x ↦ Φ x) ∧
        1 - delta ≤ ‖⟪Φ, ψ⟫_ℂ‖ ∧ ‖Φ - ψ‖ ^ 2 ≤ delta / 2 := by
  classical
  obtain ⟨K, hK, hdesignated⟩ := exists_physical_dg_designated_isOpenMPS_approximation
  refine ⟨4 * K, by positivity, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap G g u delta hdelta hdelta1 b
  have hg : 0 < g := lt_min hgamma (by norm_num)
  have hlogg : 0 ≤ Real.log (1 / g) := log_one_div_min_one_nonneg hgamma
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlogg, Real.log_natCast_nonneg q]
  have hN : 1 ≤ 16 * ((L : ℝ) + 1) / delta := (one_le_div hdelta).2
    (by linarith only [hdelta1, show (0 : ℝ) ≤ L from Nat.cast_nonneg L])
  have hb : 16 ≤ b := by dsimp only [b]; linarith only [hlogg, Real.log_nonneg hN]
  obtain ⟨_, B, hBs, hBsg, _, hlogB, hvec⟩ :=
    hdesignated L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap delta hdelta hdelta1
  -- the designated-cut statement has the logarithm argument `b + log 4 ≤ 2 b`
  have hlog4 : Real.log (64 * ((L : ℝ) + 1) / delta) =
      Real.log 4 + Real.log (16 * ((L : ℝ) + 1) / delta) := by
    rw [← Real.log_mul (by norm_num) (zero_lt_one.trans_le hN).ne']
    congr 1; ring
  rw [hlog4] at hlogB
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h4' : Real.log 4 ≤ 3 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)).trans_eq (by norm_num)
  refine ⟨B, hBs.trans hBsg, hlogB.trans ((Real.sharp_rate_le_four_mul (x := b) hK.le
    (by positivity) (by positivity) hu (by linarith only [hb]) ?_ ?_).trans_eq (by ring)),
    fun ψ hψG hψ ↦ ?_⟩
  · dsimp only [b] at hb; linarith only [hb, h4]
  · dsimp only [b] at hb ⊢; linarith only [hb, h4']
  · obtain ⟨Φout, hΦ, hmps, _, hoverlap, hdist, _⟩ := hvec 0 ψ (by convert hψG using 0) hψ
    exact ⟨Φout, hΦ, by convert hmps using 0, hoverlap.le, hdist⟩

end TNLean.MPS.AreaLaw

end PhysicalDGGlobalApproximation
