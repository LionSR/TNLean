/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.SharpApproximationParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalDGViability
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.IndependentPhysicalDGPower
import QICLean.Channel.Schmidt.ViableSubspaceSchmidtRank
import TNLean.MPS.Tensor.OpenMPS.NormalizedSequentialApproximation
import QICLean.Analysis.Real.LogRankRounding
import QICLean.ManyBody.Entropy.ViableSubspaceEntropy
import QICLean.Channel.Schmidt.MaximalOverlap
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
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      2 ≤ D0 ∧
      Real.log (D0 : ℝ) ≤ 22 * (A + 1) * cA / g * u ^ 3 ∧
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let a := 16 + Real.log (1 / g) + Real.log (1 / delta)
      ∃ ell1 : ℕ, 1 ≤ ell1 ∧
      (ell1 : ℝ) ≤ 8 / (4 * g / 5) +
        (7 * C) ^ (1 / 4 : ℝ) * (1 / (4 * g / 5)) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) ∧
      let D1 : ℕ := (q * ell1 ^ 2) ^ (22 * ell1)
      let e := Tm.trans
        (Submodule.euclideanTensorEquiv (J → Fin q) ({v // v ∉ J} → Fin q)).symm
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
    G g u ell D0 cA J beta tau U Phi Tm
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
    have hcomp : e.trans (Submodule.euclideanTensorEquiv (J → Fin q) ({v // v ∉ J} → Fin q)) =
        Tm := by
      ext x
      simp only [e, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    have hV' : Submodule.IsViable (F := EE) (delta / 2) V
        (G.map (e.trans (Submodule.euclideanTensorEquiv
          (J → Fin q) ({v // v ∉ J} → Fin q))).toLinearEquiv.toLinearMap) := by
      rw [hcomp]
      exact hV
    obtain ⟨φ, hφ, _hφV, hoverlap, hrank⟩ :=
      hV'.exists_unit_schmidtRank_le_of_equiv e (by linarith only [hdelta1]) hψG hψ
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
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      let e := Tm.trans (Submodule.euclideanTensorEquiv (J → Fin q) ({v // v ∉ J} → Fin q)).symm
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
    G g u J beta tau U Phi Tm e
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

section PhysicalDGGlobalApproximation

/-!
## One physical matrix product approximant at all cuts

Fixed-cut normalized approximants control the discarded spectral mass of the
original marginals. The output vector is the single sequential truncation
onto their leading eigenspaces, followed by normalization. This supports the
global matrix product state conclusion of ALVV, arXiv:1602.08828v2,
Theorem 4.9, source lines 1080–1086.

The distinct spectral values express Assumption (DG) of the source,
lines 275–279, which requires a second smallest eigenvalue.
-/

open ManyBody (interval)

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace Matrix

namespace TNLean.MPS.AreaLaw

/-- Every original ground vector has one normalized open-boundary matrix
product approximant with simultaneous bond control at all cuts. The factor
beyond the ground-space dimension is chosen before the vector. The proof
constructs one sequential projection product and then normalizes it.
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
  obtain ⟨K, hK, hfixed⟩ := exists_physical_dg_interval_normalized_approximation
  refine ⟨K + 1, by linarith only [hK], ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap G g u
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hg : 0 < g := lt_min hgamma (by norm_num)
  have hg1 : g ≤ 1 := min_le_right gamma 1
  have hGne : G ≠ ⊥ := hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl
  have hrG : 1 ≤ Module.finrank ℂ G := Submodule.one_le_finrank_iff.mpr hGne
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hlogg : 0 ≤ Real.log (1 / g) := log_one_div_min_one_nonneg hgamma
  have hu : 1 ≤ u := by dsimp only [u]; linarith only [hlogq, hlogg]
  intro delta hdelta hdelta1 b
  let deltaCut := delta / (16 * ((L : ℝ) + 1))
  have hden : 0 < 16 * ((L : ℝ) + 1) := by positivity
  have hcut : 0 < deltaCut := div_pos hdelta hden
  have hcut1 : deltaCut ≤ 1 := by
    apply (div_le_iff₀ hden).2
    have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    linarith only [hdelta1, hL]
  have hrecip : 1 / deltaCut = 16 * ((L : ℝ) + 1) / delta := by
    dsimp only [deltaCut]
    field_simp
  have hb : 16 ≤ b := by
    have hlogcut := Real.log_nonneg ((one_le_div hcut).2 hcut1)
    rw [hrecip] at hlogcut
    dsimp only [b]
    linarith only [hlogg, hlogcut]
  let F := u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u
  have hbase : 1 ≤ u ^ 3 / g := (le_div_iff₀ hg).2 (by
    have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu
    linarith only [hu3, hg1])
  have hroot : 0 ≤ (1 / g) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u := by positivity
  have hsum : 1 ≤ u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u := by
    linarith only [hbase, hroot]
  have hlogb : 0 ≤ Real.log b := Real.log_nonneg (by linarith only [hb])
  have hF : 1 ≤ F := hsum
  have hPone : 1 ≤ 1 + Real.log b := by linarith only [hlogb]
  have hFP : 1 ≤ F * (1 + Real.log b) := by
    simpa only [one_mul] using
      (mul_le_mul hF hPone (by norm_num : (0 : ℝ) ≤ 1) (zero_le_one.trans hF))
  let E := K * F * (1 + Real.log b)
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg hK.le (zero_le_one.trans hF))
    (zero_le_one.trans hPone)
  let B : ℕ := ⌈Real.exp E⌉₊
  obtain ⟨hB, hlogB⟩ := Real.log_ceil_exp_le_add_one E hE
  refine ⟨B, hB, ?_, ?_⟩
  · change Real.log (B : ℝ) ≤ (K + 1) * F * (1 + Real.log b)
    change Real.log (B : ℝ) ≤ E + 1 at hlogB
    dsimp only [E] at hlogB
    linarith only [hFP, hlogB]
  · intro ψ hψG hψ
    have htail : ∀ k ∈ Finset.Ico 1 L,
        1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
          (interval L 0 k) ψ).kyFanNorm (Module.finrank ℂ G * B) ≤
            delta / (8 * ((L : ℝ) + 1)) := by
      intro k hk
      have hkL : k ≤ L := (Finset.mem_Ico.mp hk).2.le
      obtain ⟨φ, hφ, hoverlap, hlogrank⟩ :=
        hfixed L q 0 k (Nat.zero_le k) hkL Φ h0 h1 mu nu gamma hgamma
          hmu hnu hmunu hgap deltaCut hcut hcut1 ψ (by convert hψG using 0) hψ
      rw [hrecip] at hlogrank
      have hregional := one_sub_regional_kyFanNorm_le_twice_error
        (interval L 0 k) ψ φ hφ deltaCut hcut1 (Module.finrank ℂ G * B)
        (Nat.le_mul_ceil_exp_of_log_le hrG E (by convert hlogrank using 0)) hoverlap
      convert hregional using 1
      dsimp only [deltaCut]
      field_simp; ring
    exact exists_unit_mps_of_uniform_prefix_mass ψ hψ (Module.finrank ℂ G * B)
      delta hdelta hdelta1 htail

end TNLean.MPS.AreaLaw

end PhysicalDGGlobalApproximation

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

/-- Monotonicity of the logarithmic rank rate `x ↦ K (u³/g + g^{-1/4} x^{3/4} u)(1 + log x)`
on `[1, ∞)`. Numerical auxiliary for ALVV, arXiv:1602.08828v2, Theorem 4.9, source line 1080. -/
private theorem dg_rate_mono {K u g x y : ℝ} (hK : 0 ≤ K) (hu0 : 0 ≤ u) (hg : 0 < g)
    (hx : 1 ≤ x) (hxy : x ≤ y) :
    K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) * (1 + Real.log x) ≤
      K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * y ^ (3 / 4 : ℝ) * u) * (1 + Real.log y) := by
  have hy : 1 ≤ y := hx.trans hxy
  have hpow := Real.rpow_le_rpow (zero_le_one.trans hx) hxy (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hlog := Real.log_le_log (zero_lt_one.trans_le hx) hxy
  have hleft : u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u ≤
      u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * y ^ (3 / 4 : ℝ) * u := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (1 / g) ^ (1 / 4 : ℝ))) hu0
    linarith only [hm]
  have hPx : 0 ≤ 1 + Real.log x := by linarith only [Real.log_nonneg hx]
  have hY : 0 ≤ K *
      (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * y ^ (3 / 4 : ℝ) * u) := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left hleft hK)
    (by linarith only [hlog]) hPx hY

/-- Doubling the argument of the logarithmic rank rate at most quadruples it. Numerical
auxiliary for ALVV, arXiv:1602.08828v2, Theorem 4.9, source line 1080. -/
private theorem dg_rate_double {K u g x : ℝ} (hK : 0 ≤ K) (hu0 : 0 ≤ u) (hg : 0 < g)
    (hx : 1 ≤ x) :
    K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * (2 * x) ^ (3 / 4 : ℝ) * u) *
        (1 + Real.log (2 * x)) ≤
      4 * (K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) *
        (1 + Real.log x)) := by
  have hpow2 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hpow : (2 * x) ^ (3 / 4 : ℝ) ≤ 2 * x ^ (3 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (zero_le_one.trans hx)]
    exact mul_le_mul_of_nonneg_right hpow2 (Real.rpow_nonneg (zero_le_one.trans hx) _)
  have hsum : u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * (2 * x) ^ (3 / 4 : ℝ) * u ≤
      2 * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (1 / g) ^ (1 / 4 : ℝ))) hu0
    have hX0 : 0 ≤ u ^ 3 / g := by positivity
    linarith only [hm, hX0]
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hP : 1 + Real.log (2 * x) ≤ 2 * (1 + Real.log x) := by
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hx).ne']
    linarith only [hlog2, hlogx]
  have hP0 : 0 ≤ 1 + Real.log (2 * x) := by
    linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith only [hx])]
  have hRHS0 : 0 ≤ K * (2 * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u)) := by
    positivity
  calc K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * (2 * x) ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log (2 * x))
      ≤ K * (2 * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u)) *
          (2 * (1 + Real.log x)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum hK) hP hP0 hRHS0
    _ = 4 * (K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log x)) := by ring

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
  have hX : 1 ≤ u ^ 3 / g := (le_div_iff₀ hg).2 (by
    have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu
    linarith only [hu3, hg1])
  intro delta hdelta hdelta1 a b
  let F : ℝ → ℝ := fun x ↦ K *
    (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) * (1 + Real.log x)
  have hF0 {x : ℝ} (hx : 1 ≤ x) : 0 ≤ F x := by
    have hP : 0 ≤ 1 + Real.log x := by linarith only [Real.log_nonneg hx]
    dsimp only [F]; positivity
  have hFmono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : F x ≤ F y :=
    dg_rate_mono hK.le hu0 hg hx hxy
  have hFdouble {x : ℝ} (hx : 1 ≤ x) : F (2 * x) ≤ 4 * F x :=
    dg_rate_double hK.le hu0 hg hx
  let d2 := delta ^ 2
  have hd2 : 0 < d2 := by dsimp only [d2]; positivity
  have hd2le : d2 ≤ delta := by dsimp only [d2]; nlinarith only [hdelta, hdelta1]
  have hd21 : d2 ≤ 1 := hd2le.trans hdelta1
  let a' := 16 + Real.log (1 / g) + Real.log (64 / d2)
  let b' := 16 + Real.log (1 / g) + Real.log (64 * ((L : ℝ) + 1) / d2)
  have ha : 16 ≤ a := by
    have hl : 0 ≤ Real.log (64 / delta) :=
      Real.log_nonneg ((one_le_div hdelta).2 (by linarith only [hdelta1]))
    dsimp only [a]; linarith only [hlogg, hl]
  have hab : a ≤ b := by
    have harg : 64 / delta ≤ 64 * ((L : ℝ) + 1) / delta :=
      div_le_div_of_nonneg_right
        (by nlinarith only [show 0 ≤ (L : ℝ) from Nat.cast_nonneg L]) hdelta.le
    have hl := Real.log_le_log (by positivity : 0 < 64 / delta) harg
    dsimp only [a, b]; linarith only [hl]
  have ha' : 16 ≤ a' := by
    have hl : 0 ≤ Real.log (64 / d2) :=
      Real.log_nonneg ((one_le_div hd2).2 (by linarith only [hd21]))
    dsimp only [a']; linarith only [hlogg, hl]
  have ha'b' : a' ≤ b' := by
    have harg : 64 / d2 ≤ 64 * ((L : ℝ) + 1) / d2 :=
      div_le_div_of_nonneg_right
        (by nlinarith only [show 0 ≤ (L : ℝ) from Nat.cast_nonneg L]) hd2.le
    have hl := Real.log_le_log (by positivity : 0 < 64 / d2) harg
    dsimp only [a', b']; linarith only [hl]
  have ha'le : a' ≤ 2 * a := by
    have hsplit : 64 / d2 = (64 / delta) * (1 / delta) := by dsimp only [d2]; field_simp
    have h1 : 1 / delta ≤ 64 / delta := div_le_div_of_nonneg_right (by norm_num) hdelta.le
    have hl : Real.log (64 / d2) ≤ 2 * Real.log (64 / delta) := by
      rw [hsplit, Real.log_mul (by positivity) (by positivity)]
      linarith only [Real.log_le_log (by positivity) h1, hdelta, h1]
    dsimp only [a', a]; linarith only [hlogg, hl]
  have hb'le : b' ≤ 2 * b := by
    have hsplit : 64 * ((L : ℝ) + 1) / d2 = (64 * ((L : ℝ) + 1) / delta) * (1 / delta) := by
      dsimp only [d2]; field_simp
    have h1 : 1 / delta ≤ 64 * ((L : ℝ) + 1) / delta :=
      div_le_div_of_nonneg_right
        (by nlinarith only [show 0 ≤ (L : ℝ) from Nat.cast_nonneg L]) hdelta.le
    have hl : Real.log (64 * ((L : ℝ) + 1) / d2) ≤ 2 * Real.log (64 * ((L : ℝ) + 1) / delta) := by
      rw [hsplit, Real.log_mul (by positivity) (by positivity)]
      linarith only [Real.log_le_log (by positivity) h1, hdelta, h1]
    dsimp only [b', b]; linarith only [hlogg, hl]
  have hround {x x' : ℝ} (hx : 1 ≤ x) (hx' : 1 ≤ x') (hle : x' ≤ 2 * x) :
      1 ≤ ⌈Real.exp (F x')⌉₊ ∧ Real.log (⌈Real.exp (F x')⌉₊ : ℕ) ≤
        (4 * K + 1) * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log x) := by
    obtain ⟨hB, hlog⟩ := Real.log_ceil_exp_le_add_one (F x') (hF0 hx')
    have hFx' : F x' ≤ 4 * F x := (hFmono hx' hle).trans (hFdouble hx)
    have hsum : 1 ≤ u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u := by
      have hy : 0 ≤ (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u := by positivity
      linarith only [hX, hy]
    have hP : 1 ≤ 1 + Real.log x := by linarith only [Real.log_nonneg hx]
    have hprod : 1 ≤ (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) *
        (1 + Real.log x) := by
      simpa only [one_mul] using
        mul_le_mul hsum hP (by norm_num : (0 : ℝ) ≤ 1) (zero_le_one.trans hsum)
    refine ⟨hB, ?_⟩
    dsimp only [F] at hFx'
    linarith only [hlog, hFx', hprod]
  let Bs : ℕ := ⌈Real.exp (F a')⌉₊
  let Bg : ℕ := ⌈Real.exp (F b')⌉₊
  obtain ⟨hBs, hlogs⟩ := hround (by linarith only [ha]) (by linarith only [ha']) ha'le
  obtain ⟨_hBg, hloggBound⟩ :=
    hround (by linarith only [ha, hab]) (by linarith only [ha', ha'b']) hb'le
  have hBsg : Bs ≤ Bg := Nat.ceil_mono
    (Real.exp_le_exp.mpr (hFmono (by linarith only [ha']) ha'b'))
  refine ⟨Bs, Bg, hBs, hBsg, hlogs, hloggBound, ?_⟩
  intro k0 ψ hψG hψ
  have hmassAt (k : ℕ) (hkL : k ≤ L) (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1) :
      1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
        (interval L 0 k) ψ).kyFanNorm
          (Module.finrank ℂ G *
            ⌈Real.exp (F (16 + Real.log (1 / g) + Real.log (1 / eps)))⌉₊) ≤ 2 * eps := by
    obtain ⟨φ, hφ, hoverlap, hlogrank⟩ :=
      hfixed L q 0 k (Nat.zero_le k) hkL Φ h0 h1 mu nu gamma hgamma
        hmu hnu hmunu hgap eps heps heps1 ψ (by convert hψG using 0) hψ
    exact one_sub_regional_kyFanNorm_le_twice_error
      (interval L 0 k) ψ φ hφ eps heps1
      (Module.finrank ℂ G *
        ⌈Real.exp (F (16 + Real.log (1 / g) + Real.log (1 / eps)))⌉₊)
      (Nat.le_mul_ceil_exp_of_log_le hrG _ (by convert hlogrank using 0)) hoverlap
  have hDs : 1 ≤ Module.finrank ℂ G * Bs := by
    simpa only [one_mul] using Nat.mul_le_mul hrG hBs
  obtain ⟨Φout, hΦ, hmps, hrank, hoverlap, hdist⟩ :=
    exists_unit_mps_of_designated_prefix_mass ψ hψ k0
      (Module.finrank ℂ G * Bs) (Module.finrank ℂ G * Bg)
      hDs (Nat.mul_le_mul_left _ hBsg) d2 hd2 hd21
      (by
        intro hk0
        have hm := hmassAt k0 (Finset.mem_Ico.mp hk0).2.le (d2 / 64)
          (by positivity) (by linarith only [hd21])
        have heq : 1 / (d2 / 64) = 64 / d2 := by field_simp
        rw [heq] at hm
        change 1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
          (interval L 0 k0) ψ).kyFanNorm (Module.finrank ℂ G * Bs) ≤ _ at hm
        convert hm using 1; ring)
      (by
        intro k hk _hne
        have hden : 0 < 64 * ((L : ℝ) + 1) := by positivity
        have heps1 : d2 / (64 * ((L : ℝ) + 1)) ≤ 1 := by
          apply (div_le_iff₀ hden).2
          have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
          linarith only [hd21, hL]
        have hm := hmassAt k (Finset.mem_Ico.mp hk).2.le
          (d2 / (64 * ((L : ℝ) + 1))) (by positivity) heps1
        have heq : 1 / (d2 / (64 * ((L : ℝ) + 1))) = 64 * ((L : ℝ) + 1) / d2 := by
          field_simp
        rw [heq] at hm
        change 1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
          (interval L 0 k) ψ).kyFanNorm (Module.finrank ℂ G * Bg) ≤ _ at hm
        convert hm using 1; field_simp; ring)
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
