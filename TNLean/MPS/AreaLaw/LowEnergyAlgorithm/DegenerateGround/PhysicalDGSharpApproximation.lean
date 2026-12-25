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
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalDGViability
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.IndependentPhysicalDGPower
import QICLean.Channel.Schmidt.ViableSubspaceSchmidtRank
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

**Local fix (parameter choice):** Independent scales replace the printed
nonuniform prescription; see `docs/paper-gaps/alvv16_approximation_parameters.tex`.
Applies to `exists_physical_dg_normalized_approximation_of_independent_scales`,
`exists_physical_dg_interval_normalized_approximation`,
`exists_physical_dg_normalized_isOpenMPS_approximation`,
`exists_physical_dg_designated_isOpenMPS_approximation`.

**Scope restriction (gap dependence):** The bounds use `min gamma 1`.
For `0 < gamma ≤ 1` this is the printed quantitative dependence; for larger
gaps it costs the factor `max gamma 1 ≤ 1 + log r / log q` in the exponent,
as proved in `TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.LargeGapComparison` and
recorded in `docs/paper-gaps/alvv16_approximation_parameters.tex`. Applies to
`exists_physical_dg_normalized_approximation_of_independent_scales`,
`exists_physical_dg_interval_normalized_approximation`,
`exists_physical_dg_normalized_isOpenMPS_approximation`,
`exists_physical_dg_designated_isOpenMPS_approximation`.

The distinct spectral values express Assumption (DG) of the source,
lines 275–279, which requires a second smallest eigenvalue.

It also contains the following results.

* `TNLean.MPS.AreaLaw.exists_physical_dg_normalized_approximation_of_independent_scales`: normalized
  approximations from the full physical ground space.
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

/-- Every original unit ground vector has a normalized approximation at an
actual interval cut. The integer rank budget retains a single factor equal
to the full ground-space dimension. Both universal constants precede the
Hamiltonian, interval and error. Supporting ALVV, arXiv:1602.08828v2,
Theorem 4.9, fixed-cut conclusion, source lines 1048–1085. -/
theorem exists_physical_dg_normalized_approximation_of_independent_scales :
    ∃ A C : ℝ, 1 ≤ A ∧ 21 ≤ C ∧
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
      let ell : ℕ := ⌈A * u ^ 2 / g⌉₊
      let D0 : ℕ := (q * ell ^ 2) ^ (22 * ell)
      let cA : ℝ := 6 + 2 * Real.log (A + 1)
      let J := interval L p r
      2 ≤ D0 ∧
      Real.log (D0 : ℝ) ≤ 22 * (A + 1) * cA / g * u ^ 3 ∧
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let a := 16 + Real.log (1 / g) + Real.log (1 / delta)
      ∃ ell1 : ℕ, 1 ≤ ell1 ∧
      (ell1 : ℝ) ≤ 8 / (4 * g / 5) +
        (7 * C) ^ (1 / 4 : ℝ) * (1 / (4 * g / 5)) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) ∧
      let D1 : ℕ := (q * ell1 ^ 2) ^ (22 * ell1)
      let e := Entropy.regionConfigurationSplit q J
      ∀ (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ∃ φ : EuclideanSpace ℂ (Fin L → Fin q), ‖φ‖ = 1 ∧
        1 - delta ≤ ‖⟪φ, ψ⟫_ℂ‖ ∧
        Matrix.schmidtRank (WithLp.ofLp (e φ)) ≤ Module.finrank ℂ G * D0 ^ 24 * D1 ^ 2 := by
  classical
  with_reducible_and_instances
    obtain ⟨A, hA, _hA21, hphysical⟩ := exists_accuracy_physical_interval_family_and_bootstrap
  obtain ⟨C, hC, hscalar⟩ := Real.exists_sharp_approximation_scalar_parameters
  refine ⟨A, C, hA, hC, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap
    G g u ell D0 cA J
  let Tm := Entropy.regionTensorCoordinates q J
  let EM := EuclideanSpace ℂ (J → Fin q)
  let EE := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)
  obtain ⟨hD0, hlogD0, W0, hWdim, hW0, _hcoarse⟩ :=
    hphysical L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hg : 0 < g := lt_min hgamma (by norm_num)
  have hg1 : g ≤ 1 := min_le_right gamma 1
  have hgapg : ∀ x ∈ spectrum ℝ H, x = mu ∨ mu + g ≤ x := by
    intro x hx
    rcases hgap x hx with heq | hge
    · exact Or.inl heq
    · have hgg : g ≤ gamma := min_le_left gamma 1
      exact Or.inr (by linarith only [hgg, hge])
  have hGne : G ≠ ⊥ := hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl
  have hrG : 1 ≤ Module.finrank ℂ G := Submodule.one_le_finrank_iff.mpr hGne
  refine ⟨hD0, hlogD0, ?_⟩
  intro delta hdelta hdelta1 a
  let t := C * a
  obtain ⟨ell1, hell1, hbound, ht, htail, hfilter⟩ := hscalar g delta hg hg1 hdelta hdelta1
  refine ⟨ell1, hell1, hbound, ?_⟩
  intro D1 e ψ hψG hψ
  have hD02 : 2 ≤ D0 := hD0
  have hD0pos : 0 < D0 := Nat.lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hD02
  have hbasepos : 0 < Module.finrank ℂ G * D0 ^ 24 :=
    Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < (1 : ℕ)) hrG) (pow_pos hD0pos 24)
  by_cases hshort : r - p ≤ 4 * ell1
  · have hJ : J.card ≤ 4 * ell1 := (card_interval_le (L := L) p r).trans hshort
    have hell2 : 1 ≤ ell1 ^ 2 :=
      hell1.trans (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) ell1)
    have hbase : q ≤ q * ell1 ^ 2 := by
      simpa only [mul_one] using Nat.mul_le_mul_left q hell2
    have hcount : Fintype.card (J → Fin q) ≤ D1 ^ 2 := by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      calc
        q ^ J.card ≤ q ^ (4 * ell1) := Nat.pow_le_pow_right (by omega) hJ
        _ ≤ (q * ell1 ^ 2) ^ (4 * ell1) := Nat.pow_le_pow_left hbase _
        _ ≤ (q * ell1 ^ 2) ^ ((22 * ell1) * 2) :=
          Nat.pow_le_pow_right ((by omega : 0 < q).trans_le hbase) (by omega)
        _ = D1 ^ 2 := pow_mul _ _ _
    have hbaseone : 1 ≤ Module.finrank ℂ G * D0 ^ 24 := Nat.succ_le_iff.mpr hbasepos
    have hbudget : D1 ^ 2 ≤ Module.finrank ℂ G * D0 ^ 24 * D1 ^ 2 := by
      simpa only [one_mul] using (Nat.mul_le_mul_right (D1 ^ 2) hbaseone)
    refine ⟨ψ, hψ, ?_, (Matrix.schmidtRank_le_left _).trans (hcount.trans hbudget)⟩
    have hinner : ‖⟪ψ, ψ⟫_ℂ‖ = 1 := by norm_num [inner_self_eq_norm_sq_to_K, hψ]
    rw [hinner]
    linarith only [hdelta]
  · obtain ⟨T, Fops, hTG, hGT, _hdim, himprove⟩ :=
      exists_independent_long_middle_actual_dg_family q q ell1 t g delta (delta / 8)
        hq le_rfl hell1 ht hg hg1 hdelta hdelta1 htail hfilter
        L p r hpr hrL (Nat.lt_of_not_ge hshort) Φ h0 h1 mu hmu hgapg
    with_reducible_and_instances have hGTmap := (Submodule.isCloseTo_map_iff Tm).mpr hGT
    have hTGmap := (Submodule.isCloseTo_map_iff Tm).mpr hTG
    have hstart : Submodule.IsViable (F := EE) 0.04 W0
        (T.map Tm.toLinearEquiv.toLinearMap) :=
      (Submodule.IsCloseTo.trans hW0 hGTmap (by norm_num)).of_le (by linarith only [hdelta1])
    with_reducible_and_instances obtain ⟨hdimension, hraw⟩ := himprove W0 0.04 hstart (by norm_num)
    let V : Submodule ℂ EM := ⨆ j : Fin (D1 ^ 2), W0.map (Fops j).toLinearMap
    have herr : (delta / 8) / (1 - (0.04 : ℝ)) ^ 2 ≤ delta / 5 := by
      norm_num
      linarith only [hdelta]
    have hsmall : Submodule.IsViable (F := EE) (delta / 5) V
        (T.map Tm.toLinearEquiv.toLinearMap) := Submodule.IsCloseTo.of_le hraw herr
    have hV : Submodule.IsViable (F := EE) (delta / 2) V
        (G.map Tm.toLinearEquiv.toLinearMap) :=
      (Submodule.IsCloseTo.trans hsmall hTGmap (by positivity)).of_le (by linarith only [hdelta])
    obtain ⟨φ, hφ, _hφV, hoverlap, hrank⟩ :=
      Submodule.IsViable.exists_unit_schmidtRank_le_of_equiv e hV
        (by linarith only [hdelta1]) hψG hψ
    refine ⟨φ, hφ, ?_, hrank.trans ?_⟩
    · nlinarith only [norm_nonneg ⟪φ, ψ⟫_ℂ, hdelta, hoverlap]
    · calc
        Module.finrank ℂ V ≤ D1 ^ 2 * Module.finrank ℂ W0 := hdimension
        _ ≤ D1 ^ 2 * (Module.finrank ℂ G * D0 ^ 24) :=
          Nat.mul_le_mul_left _ (by convert hWdim.le using 0)
        _ = Module.finrank ℂ G * D0 ^ 24 * D1 ^ 2 := Nat.mul_comm _ _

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
  with_reducible_and_instances
    obtain ⟨A, C, hA, hC, hraw⟩ :=
      exists_physical_dg_normalized_approximation_of_independent_scales
  let cA : ℝ := 6 + 2 * Real.log (A + 1)
  let K0 : ℝ := 22 * (A + 1) * cA
  let b : ℝ := (7 * C) ^ (1 / 4 : ℝ) * (5 / 4 : ℝ) ^ (1 / 4 : ℝ)
  have hlogA : 0 ≤ Real.log (A + 1) := Real.log_nonneg (by linarith only [hA])
  have hK0 : 0 ≤ K0 := by dsimp only [K0, cA]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hlogb : 0 ≤ Real.log (11 + b) := Real.log_nonneg (by linarith only [hb])
  let K := 24 * K0 + 88 * (1 + Real.log (11 + b)) * (11 + b)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap
    G g u J e
  let ell0 : ℕ := ⌈A * u ^ 2 / g⌉₊
  let D0 : ℕ := (q * ell0 ^ 2) ^ (22 * ell0)
  obtain ⟨hD0, hlogD0, happrox⟩ :=
    hraw L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  have hD02 : 2 ≤ D0 := hD0
  have hbootstrap : Real.log (D0 : ℝ) ≤ K0 / g * u ^ 3 := hlogD0
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hg : 0 < g := lt_min hgamma (by norm_num)
  have hg1 : g ≤ 1 := min_le_right gamma 1
  have hGne : G ≠ ⊥ := hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl
  have hrG : 1 ≤ Module.finrank ℂ G := Submodule.one_le_finrank_iff.mpr hGne
  intro delta hdelta hdelta1 a ψ hψG hψ
  obtain ⟨ell1, hell1, hwindow, hvectors⟩ := happrox delta hdelta hdelta1
  let D1 : ℕ := (q * ell1 ^ 2) ^ (22 * ell1)
  obtain ⟨φ, hφ, hoverlap, hrank⟩ := hvectors ψ (by convert hψG using 0) hψ
  have hfrac : 1 / (4 * g / 5) = (5 / 4 : ℝ) * (1 / g) := by field_simp
  have hten : 8 / (4 * g / 5) = 10 / g := by
    field_simp
    norm_num
  have hwindow' : (ell1 : ℝ) ≤
      10 / g + b * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) := by
    rw [hten, hfrac, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5 / 4)
      (by positivity : (0 : ℝ) ≤ 1 / g)] at hwindow
    simpa only [b, mul_assoc] using hwindow
  have ha : 1 ≤ a := by
    have hlogg := log_one_div_min_one_nonneg hgamma
    have hlogdelta := Real.log_nonneg ((one_le_div hdelta).2 hdelta1)
    dsimp only [a]
    linarith only [hlogg, hlogdelta]
  have hbudget : Real.log ((Module.finrank ℂ G * D0 ^ 24 * D1 ^ 2 : ℕ) : ℝ) ≤
      Real.log (Module.finrank ℂ G : ℝ) +
        K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log a) :=
    Real.sharp_approximation_log_rank_budget (Module.finrank ℂ G) D0 q ell1 g a K0 b
      hrG (by omega) (by omega) hell1 hg hg1 ha hK0 hb hwindow' hbootstrap
  refine ⟨φ, hφ, hoverlap, ?_⟩
  by_cases hzero : Matrix.schmidtRank (WithLp.ofLp (e φ)) = 0
  · rw [hzero, Nat.cast_zero, Real.log_zero]
    exact (Real.log_natCast_nonneg (Module.finrank ℂ G * D0 ^ 24 * D1 ^ 2)).trans hbudget
  · have hpos : (0 : ℝ) < (Matrix.schmidtRank (WithLp.ofLp (e φ)) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hzero
    have hrank' : Matrix.schmidtRank (WithLp.ofLp (e φ)) ≤
        Module.finrank ℂ G * D0 ^ 24 * D1 ^ 2 := by
      convert hrank using 0
    exact (Real.log_le_log hpos (by exact_mod_cast hrank')).trans hbudget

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
  obtain ⟨K, hK, hfixed⟩ := exists_physical_dg_interval_normalized_approximation
  refine ⟨4 * K + 1, by linarith only [hK], ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap G g u
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hg : 0 < g := lt_min hgamma (by norm_num)
  have hg1 : g ≤ 1 := min_le_right gamma 1
  have hrG : 1 ≤ Module.finrank ℂ G := Submodule.one_le_finrank_iff.mpr
    (hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl)
  have hlogg : 0 ≤ Real.log (1 / g) := log_one_div_min_one_nonneg hgamma
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hu : 1 ≤ u := by dsimp only [u]; linarith only [hlogg, hlogq]
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hX : 1 ≤ u ^ 3 / g :=
    (le_div_iff₀ hg).2 (by linarith only [one_le_pow₀ (n := 3) hu, hg1])
  have hc : 0 ≤ (1 / g) ^ (1 / 4 : ℝ) := by positivity
  intro delta hdelta hdelta1 a b
  let d2 := delta ^ 2
  have hd2 : 0 < d2 := by dsimp only [d2]; positivity
  have hd2le : d2 ≤ delta := by dsimp only [d2]; nlinarith only [hdelta, hdelta1]
  have hd21 : d2 ≤ 1 := hd2le.trans hdelta1
  have hL : (1 : ℝ) ≤ (L : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg L)
  -- squaring the accuracy at most doubles the logarithmic accuracy variable
  have harg {N : ℝ} (hN : 1 ≤ N) :
      16 ≤ 16 + Real.log (1 / g) + Real.log (N / delta) ∧
      16 ≤ 16 + Real.log (1 / g) + Real.log (N / d2) ∧
      16 + Real.log (1 / g) + Real.log (N / d2) ≤
        2 * (16 + Real.log (1 / g) + Real.log (N / delta)) := by
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
    have hlogdelta : Real.log delta ≤ 0 := Real.log_nonpos hdelta.le hdelta1
    have hN0 : N ≠ 0 := by linarith only [hN]
    rw [Real.log_div hN0 hdelta.ne', Real.log_div hN0 hd2.ne', Real.log_pow]
    push_cast
    exact ⟨by linarith only [hlogg, hlogN, hlogdelta], by linarith only [hlogg, hlogN, hlogdelta],
      by linarith only [hlogg, hlogN]⟩
  let E : ℝ → ℝ := fun eps ↦
    let x := 16 + Real.log (1 / g) + Real.log (1 / eps)
    K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) * (1 + Real.log x)
  have hround {N : ℝ} (hN : 1 ≤ N) := Real.log_ceil_exp_sharp_rate_le hK.le hX hc hu0
    (by linarith only [(harg hN).1]) (by linarith only [(harg hN).2.1]) (harg hN).2.2
  have hNg : 1 ≤ 64 * ((L : ℝ) + 1) := by linarith only [hL]
  have hEa : 1 / (d2 / 64) = 64 / d2 := by field_simp
  have hEb : 1 / (d2 / (64 * ((L : ℝ) + 1))) = 64 * ((L : ℝ) + 1) / d2 := by field_simp
  have hEab : E (d2 / 64) ≤ E (d2 / (64 * ((L : ℝ) + 1))) := by
    dsimp only [E]
    rw [hEa, hEb]
    refine Real.sharp_rate_mono hK.le (zero_le_one.trans hX) hc hu0
      (by linarith only [(harg (by norm_num : (1 : ℝ) ≤ 64)).2.1]) ?_
    gcongr
    linarith only [hL]
  refine ⟨⌈Real.exp (E (d2 / 64))⌉₊, ⌈Real.exp (E (d2 / (64 * ((L : ℝ) + 1))))⌉₊,
    ?_, Nat.ceil_mono (Real.exp_le_exp.mpr hEab), ?_, ?_, fun k0 ψ hψG hψ ↦ ?_⟩
  · dsimp only [E]; rw [hEa]; exact (hround (by norm_num)).1
  · dsimp only [E]; rw [hEa]; exact (hround (by norm_num)).2
  · dsimp only [E]; rw [hEb]; exact (hround hNg).2
  obtain ⟨Φout, hΦ, hmps, hrank, hoverlap, hdist⟩ :=
    exists_unit_mps_of_prefix_log_rank ψ hψ hrG E (fun k hkL eps heps heps1 ↦ by
      obtain ⟨φ, hφ, hoverlap, hlogrank⟩ :=
        hfixed L q 0 k (Nat.zero_le k) hkL Φ h0 h1 mu nu gamma hgamma
          hmu hnu hmunu hgap eps heps heps1 ψ (by convert hψG using 0) hψ
      exact ⟨φ, hφ, hoverlap, by convert hlogrank using 0⟩) k0 d2 hd2 hd21 hEab
  have hnormle : ‖Φout - ψ‖ ≤ delta := by
    have hsq : ‖Φout - ψ‖ ^ 2 ≤ delta ^ 2 := by
      dsimp only [d2] at hdist
      linarith only [hdist, sq_nonneg delta]
    exact (sq_le_sq₀ (norm_nonneg _) hdelta.le).mp hsq
  refine ⟨Φout, hΦ, hmps, hrank, by linarith only [hoverlap, hd2le],
    by linarith only [hdist, hd2le], ?_⟩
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
