/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLowDensityParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLowDensity
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.ChebyshevNestedViability
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalIntervalTransport
import TNLean.MPS.Tensor.OpenMPS.NormalizedSequentialApproximation
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank
import QICLean.Channel.Schmidt.ViableSubspaceSchmidtRank
import QICLean.Analysis.Real.LogRankRounding
import QICLean.Spectral.LowEnergy.ShiftedLowEnergyCoordinates
import QICLean.Probability.Sampling.ViableSubspaceMinimum
import QICLean.Analysis.Subspace.ViableSubspace

/-!
# Bandwidth-uniform sharp low-density fixed-cut and MPS approximation

Combining the universal-constant capped-width viable subspace from
`UniformBandwidthLowDensity` with the bandwidth-uniform independent approximation scales from
`UniformBandwidthLowDensityParameters` and the budget-parameterized sharp regional family from
`ChebyshevNestedViability`, one universal constant quantified before `etaLD > 0` controls
fixed-cut Schmidt rank, global open-boundary MPS bond dimension, simultaneous designated-cut
and global approximation by a single vector, and an approximate orthonormal MPS basis in every
positive local dimension.

These results remove the fixed-bandwidth dependence of the leading constants in the
approximation conclusions of ALVV, arXiv:1602.08828v2, Theorem `thm:al-ld` (lines 1096–1105)
and line 288. See `docs/paper-gaps/alvv16_low_energy_family_scope.tex`.

## Main results

* `TNLean.MPS.AreaLaw.exists_uniform_bandwidth_low_density_fixed_cut_approximation`:
  bandwidth-uniform strict fixed-cut approximation in every positive local dimension.
* `TNLean.MPS.AreaLaw.exists_uniform_bandwidth_low_density_single_vector_approximation`:
  one normalized MPS simultaneously satisfying the sharp designated-cut and global bond bounds.
* `TNLean.MPS.AreaLaw.exists_uniform_bandwidth_low_density_mps_approximation`:
  bandwidth-uniform global open-boundary MPS approximation in every positive local dimension.
* `TNLean.MPS.AreaLaw.exists_uniform_bandwidth_low_density_orthonormal_mps_basis`:
  bandwidth-uniform orthonormal MPS basis approximating the inner low-energy band.
-/

open ManyBody (card_interval_le cutMatrix interval)
open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace
  Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

open Matrix

section UniformFixedCutApproximation

/-- A window of at most `4 ell` sites carries at most `W D1 ^ 2` configurations, where
`D1 = (q ell ^ 2) ^ (22 ell)` and `1 ≤ W`. Counting step of ALVV, arXiv:1602.08828v2,
Theorem `thm:al-ld`, lines 1096–1105. -/
private theorem card_fun_le_window_budget {L q ell W : ℕ} {J : Finset (Fin L)}
    (hJ : J.card ≤ 4 * ell) (hell : 1 ≤ ell) (hq : 2 ≤ q) (hW : 1 ≤ W) :
    Fintype.card (J → Fin q) ≤ W * ((q * ell ^ 2) ^ (22 * ell)) ^ 2 := by
  have hellsq : 1 ≤ ell ^ 2 := hell.trans (Nat.le_self_pow (by decide) ell)
  have hbase : q ≤ q * ell ^ 2 := by
    simpa only [mul_one] using Nat.mul_le_mul_left q hellsq
  have hcount : Fintype.card (J → Fin q) ≤ ((q * ell ^ 2) ^ (22 * ell)) ^ 2 := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    calc
      q ^ J.card ≤ q ^ (4 * ell) := Nat.pow_le_pow_right (by omega) hJ
      _ ≤ (q * ell ^ 2) ^ (4 * ell) := Nat.pow_le_pow_left hbase _
      _ ≤ (q * ell ^ 2) ^ ((22 * ell) * 2) :=
        Nat.pow_le_pow_right ((by omega : 0 < q).trans_le hbase) (by omega)
      _ = ((q * ell ^ 2) ^ (22 * ell)) ^ 2 := pow_mul _ _ _
  exact hcount.trans (by simpa only [one_mul] using Nat.mul_le_mul_right _ hW)

/-- The logarithmic rank budget at a fixed cut: a Schmidt rank bounded by `W * D1 ^ 2`, with
`W` controlled by the capped minimum-dimension bound and `D1` by the polynomial-family count,
has logarithm within the bandwidth-uniform rate of `log R`. Numerical step of ALVV,
arXiv:1602.08828v2, Theorem `thm:al-ld`, lines 1096–1105. -/
private theorem uniform_fixed_cut_log_rank_le {Kc b0 etaLD b g g' u u' a : ℝ}
    {q n W R D1 : ℕ} (hKc : 0 < Kc) (hb0 : 0 ≤ b0) (hLD : 0 < etaLD) (hb : 0 < b)
    (hbcap : b ≤ etaLD / 2) (hq : 1 ≤ q) (hgdef : g = min (b / 6) 1)
    (hg' : g' = min (min (b / 2) (etaLD / 2) / 6) 1)
    (hu : u = 1 + Real.log (q : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD))
    (hu' : u' = 1 + Real.log (q : ℝ) + Real.log (1 / g') + Real.log (1 + etaLD))
    (ha1 : 1 ≤ a) (hWone : 1 ≤ W) (hrank : n ≤ W * D1 ^ 2) (hD1 : 0 < D1)
    (hWdim : (W : ℝ) ≤ (R : ℝ) * Real.exp (Kc * (u' ^ 3 / g' + etaLD * u')))
    (hcount : Real.log (D1 : ℝ) ≤ 44 * (1 + Real.log (12 + b0)) * (12 + b0) *
      (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
        (1 + Real.log a)) :
    Real.log (n : ℝ) ≤ Real.log (R : ℝ) +
      (16 * Kc + 88 * (1 + Real.log (12 + b0)) * (12 + b0)) *
        (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log a) := by
  have hg : 0 < g := hgdef ▸ lt_min (by positivity) zero_lt_one
  have hg1 : g ≤ 1 := hgdef ▸ min_le_right _ _
  have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).mpr hg1)
  have hlogeta : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hu1 : 1 ≤ u := by rw [hu]; linarith only [hlogq, hlogg, hlogeta]
  have hP : 1 ≤ 1 + Real.log a := by linarith only [Real.log_nonneg ha1]
  have hlogb0 : 0 ≤ Real.log (12 + b0) := Real.log_nonneg (by linarith only [hb0])
  set X : ℝ := u ^ 3 / g + etaLD * u with hX
  set Y : ℝ := (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u with hY
  set K : ℝ := 16 * Kc + 88 * (1 + Real.log (12 + b0)) * (12 + b0) with hK
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hXgrow : X ≤ (X + Y) * (1 + Real.log a) := by
    linarith only [mul_nonneg (add_nonneg hX0 hY0) (sub_nonneg.mpr hP), hP, hX0, hY0]
  by_cases hzero : n = 0
  · rw [hzero, Nat.cast_zero, Real.log_zero]
    exact add_nonneg (Real.log_natCast_nonneg _) (by positivity)
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hrpos : (0 : ℝ) < (R : ℝ) :=
    pos_of_mul_pos_left (hWpos.trans_le hWdim) (Real.exp_pos _).le
  have hminb2 : min (b / 2) (etaLD / 2) = b / 2 := min_eq_left (by linarith only [hbcap, hb])
  have hg'eq : g' = min (b / 12) 1 := by
    rw [hg', hminb2, show b / 2 / 6 = b / 12 by ring]
  have hg'pos : 0 < g' := by rw [hg'eq]; exact lt_min (by positivity) zero_lt_one
  have hg'ge : g / 2 ≤ g' := by
    rw [hg'eq, hgdef]
    rcases le_total (b / 12) 1 with h12 | h12
    · rw [min_eq_left h12]; linarith only [min_le_left (b / 6) (1 : ℝ)]
    · rw [min_eq_right h12]; linarith only [min_le_right (b / 6) (1 : ℝ)]
  have hinvg' : 1 / g' ≤ 2 / g :=
    (div_le_div_iff₀ hg'pos hg).mpr (by linarith only [hg'ge])
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hu'le : u' ≤ 2 * u := by
    have hl := Real.log_le_log (by positivity : 0 < 1 / g') hinvg'
    rw [show (2 : ℝ) / g = 2 * (1 / g) by ring,
      Real.log_mul (by norm_num) (by positivity)] at hl
    rw [hu', hu]; linarith only [hl, hlog2, hlogq, hlogg, hlogeta]
  have hlogW : Real.log (W : ℝ) ≤ Real.log (R : ℝ) + 16 * Kc * X := by
    have hl := Real.log_le_log hWpos hWdim
    rw [Real.log_mul hrpos.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    have hu'nn : 0 ≤ u' := by
      have hlg' : 0 ≤ Real.log (1 / g') :=
        Real.log_nonneg ((one_le_div hg'pos).mpr (by rw [hg'eq]; exact min_le_right _ _))
      rw [hu']; linarith only [hlogq, hlg', hlogeta]
    have hcube : u' ^ 3 ≤ (2 * u) ^ 3 := pow_le_pow_left₀ hu'nn hu'le 3
    have hterm1 : u' ^ 3 / g' ≤ 16 * (u ^ 3 / g) := by
      calc
        u' ^ 3 / g' = u' ^ 3 * (1 / g') := by ring
        _ ≤ (2 * u) ^ 3 * (2 / g) := mul_le_mul hcube hinvg' (by positivity) (by positivity)
        _ = 16 * (u ^ 3 / g) := by ring
    have hterm2 : etaLD * u' ≤ 16 * (etaLD * u) := by
      have := mul_le_mul_of_nonneg_left hu'le hLD.le
      nlinarith only [this, mul_nonneg hLD.le (zero_le_one.trans hu1)]
    rw [hX]; linarith only [hKc, hl, hterm1, hterm2, mul_nonneg (sub_nonneg.2 hterm1) hKc.le,
        mul_nonneg (sub_nonneg.2 hterm2) hKc.le]
  have hbudget : Real.log ((W * D1 ^ 2 : ℕ) : ℝ) ≤
      Real.log (R : ℝ) + K * (X + Y) * (1 + Real.log a) := by
    have hDpos : (0 : ℝ) < (D1 : ℝ) := by exact_mod_cast hD1
    rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul hWpos.ne' (pow_pos hDpos 2).ne', Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    have hbasegrow := mul_le_mul_of_nonneg_left hXgrow (by positivity : 0 ≤ 16 * Kc)
    rw [hK]
    nlinarith only [hlogW, hcount, hbasegrow]
  have hsrPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
  have hsrLe : (n : ℝ) ≤ ((W * D1 ^ 2 : ℕ) : ℝ) := by exact_mod_cast hrank
  exact (Real.log_le_log hsrPos hsrLe).trans hbudget

set_option maxHeartbeats 800000 in
-- The fixed-cut rank proof retains dependent physical interval configuration coordinates.
/-- One universal constant, quantified before `etaLD > 0`, controls the strict fixed-cut
approximation rank for every positive local dimension `q ≥ 1`, every prescribed interval `J`,
every positive deficit `v`, and every accuracy `0 < delta ≤ 1`. Bandwidth-uniform version of
the fixed-cut conclusion of ALVV, arXiv:1602.08828v2, Theorem `thm:al-ld`, lines 1096–1105. -/
lemma exists_uniform_bandwidth_low_density_fixed_cut_approximation :
    ∃ K : ℝ, 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q p r : ℕ) (v : ℝ) (hq : 0 < q), p ≤ r → r ≤ L → 0 < v →
      ∀ (Φ : ManyBody.BondInteraction L q),
      ∀ h0 : ∀ i, 0 ≤ Φ.term i, (∀ i, Φ.term i ≤ 1) →
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let J := interval L p r
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      let G := fun c : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + c)
      let e := Tm.trans (Submodule.euclideanTensorEquiv (J → Fin q) ({x // x ∉ J} → Fin q)).symm
      let b := min v (etaLD / 2)
      let g := min (b / 6) 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let a := 16 + Real.log (1 / g) + Real.log (2 / delta) + Real.log (1 + etaLD)
      ∀ ψ : EuclideanSpace ℂ (Fin L → Fin q), ψ ∈ G (etaLD - v) → ‖ψ‖ = 1 →
      ∃ φ : EuclideanSpace ℂ (Fin L → Fin q), ‖φ‖ = 1 ∧
        1 - delta < ‖⟪φ, ψ⟫_ℂ‖ ∧
        Real.log (Matrix.schmidtRank (WithLp.ofLp (e φ)) : ℝ) ≤
          Real.log (Module.finrank ℂ (G etaLD) : ℝ) +
          K * (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
            (1 + Real.log a) := by
  classical
  obtain ⟨Kc, hKc, hcapped⟩ := exists_uniform_bandwidth_low_density_minimum_dimension_capped
  obtain ⟨C, hC, hsharp⟩ := Real.exists_uniform_bandwidth_sharp_approximation_parameters
  let b0 : ℝ := (7 * C) ^ (1 / 4 : ℝ) + 2
  let K : ℝ := 16 * Kc + 88 * (1 + Real.log (12 + b0)) * (12 + b0)
  have hb0 : 0 ≤ b0 := by dsimp only [b0]; positivity
  have hlogb0 : 0 ≤ Real.log (12 + b0) := Real.log_nonneg (by linarith only [hb0])
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro etaLD hLD L q p r v hq hpr hrL hv Φ h0 h1 config H hRaw
    J betaCoord tau U Phi Tm G eCoord b g u delta hdelta hdelta1 a ψ hψG hψ
  let : Nonempty (Fin L → Fin q) := config
  have hb : 0 < b := lt_min hv (by positivity)
  have hbcap : b ≤ etaLD / 2 := min_le_right _ _
  have hbv : b ≤ v := min_le_left _ _
  have hw : 0 < b / 6 := by positivity
  have hg : 0 < g := lt_min hw zero_lt_one
  have hg1 : g ≤ 1 := min_le_right _ _
  have hgw : g ≤ b / 6 := min_le_left _ _
  have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).mpr hg1)
  have hlogeta : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
  have hlogdelta : 0 ≤ Real.log (2 / delta) :=
    Real.log_nonneg ((one_le_div hdelta).mpr (by linarith only [hdelta1]))
  have ha16 : 16 ≤ a := by dsimp only [a]; linarith only [hlogg, hlogdelta, hlogeta]
  have ha1 : 1 ≤ a := by linarith only [ha16]
  have hP : 1 ≤ 1 + Real.log a := by linarith only [Real.log_nonneg ha1]
  by_cases hq2 : 2 ≤ q
  · let EM := EuclideanSpace ℂ (J → Fin q)
    let EE := EuclideanSpace ℂ ({x // x ∉ J} → Fin q)
    obtain ⟨W0, hWdim, hW0⟩ :=
      hcapped etaLD hLD L q p r (b / 2) hq2 hpr hrL (by positivity) Φ h0 h1
    let g' := min (min (b / 2) (etaLD / 2) / 6) 1
    let u' := 1 + Real.log (q : ℝ) + Real.log (1 / g') + Real.log (1 + etaLD)
    replace hWdim : (Module.finrank ℂ W0 : ℝ) ≤ (Module.finrank ℂ (G etaLD) : ℝ) *
        Real.exp (Kc * (u' ^ 3 / g' + etaLD * u')) := by
      convert hWdim using 0
    have hG {c d : ℝ} (hcd : c ≤ d) : G c ≤ G d :=
      Submodule.spectralSpanLE_mono_cutoff hRaw.eigenvectorBasis hRaw.eigenvalues
        (by linarith only [hcd])
    have hψupper : ψ ∈ G (etaLD - b / 2) := hG (by linarith only [hbv, hb]) hψG
    have htargetne : (G (etaLD - b / 2)).map Tm.toLinearEquiv.toLinearMap ≠ ⊥ := by
      apply (Submodule.ne_bot_iff _).mpr
      refine ⟨Tm ψ, ⟨ψ, hψupper, rfl⟩, ?_⟩
      intro hz
      have hn : ‖Tm ψ‖ = 1 := by simpa only [LinearIsometryEquiv.norm_map] using hψ
      rw [hz, norm_zero] at hn; norm_num at hn
    have hWone : 1 ≤ Module.finrank ℂ W0 := Submodule.one_le_finrank_iff.mpr
      (Submodule.isViable_ne_bot_of_target_ne_bot hW0 (by norm_num) htargetne)
    let eps := delta / 2
    have heps : 0 < eps := by dsimp only [eps]; positivity
    have heps1 : eps ≤ 1 := by dsimp only [eps]; linarith only [hdelta1]
    have hrecip : 1 / eps = 2 / delta := by dsimp only [eps]; field_simp
    obtain ⟨ell, hell, hwindowRaw, ht, hxi1, hsmallg, hfilter⟩ :=
      hsharp etaLD g eps hLD hg hg1 heps heps1
    rw [hrecip] at hwindowRaw ht hxi1 hsmallg hfilter
    let t : ℝ := C * a + etaLD
    let D1 : ℕ := (q * ell ^ 2) ^ (22 * ell)
    have hvec : ∃ φ : EuclideanSpace ℂ (Fin L → Fin q), ‖φ‖ = 1 ∧
        1 - eps ≤ ‖⟪φ, ψ⟫_ℂ‖ ∧
        Matrix.schmidtRank (WithLp.ofLp (eCoord φ)) ≤ Module.finrank ℂ W0 * D1 ^ 2 := by
      by_cases hshort : r - p ≤ 4 * ell
      · have hJ : J.card ≤ 4 * ell := (card_interval_le (L := L) p r).trans hshort
        refine ⟨ψ, hψ, ?_, (Matrix.schmidtRank_le_left _).trans
          (card_fun_le_window_budget hJ hell hq2 hWone)⟩
        have hinner : ‖⟪ψ, ψ⟫_ℂ‖ = 1 := by norm_num [inner_self_eq_norm_sq_to_K, hψ]
        rw [hinner]; linarith only [heps]
      · let aCut := max p ell - ell
        let cCut := min r (L - ell) - ell - 1
        obtain ⟨_ha, _hc, hac, hcL, _hpp, _hpq, _hqq, _hlen,
          _hleft, _hright, _htotal, hsub, hcollar⟩ :=
          inward_effective_cuts L ell p r hell hpr hrL (Nat.lt_of_not_ge hshort)
        have hcost : (interval L (aCut + ell) (cCut + ell + 1) \ J).card +
            (J \ interval L (aCut + ell) (cCut + ell + 1)).card ≤ 2 * ell := by
          have hsub' : interval L (aCut + ell) (cCut + ell + 1) ⊆ J := hsub
          rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub', Finset.card_empty, zero_add]
          exact hcollar
        have hsmall : 2 * (6 + etaLD) * ((288 * Real.exp (11 / 8)) *
            Real.exp (-(t - etaLD) / 8)) ≤ (eps / 100) * (b / 6) ^ 2 :=
          hsmallg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le hgw 2) (by positivity))
        have ht0 : 0 ≤ t := by linarith only [ht, hLD]
        have hspec := exists_sharp_regional_family_of_scalar_budgets ell t etaLD (b / 6) eps g
          hell hw heps hgw ht0 ht hxi1 hsmall hfilter
          L q q aCut cCut hq2 le_rfl hac hcL J hcost Φ h0 h1
        refine hspec.elim fun energies hspec ↦ hspec.elim fun E0 hspec ↦
          hspec.elim fun _x hspec ↦ hspec.elim fun z hspec ↦ hspec.elim fun hO hspec ↦
          hspec.elim fun hC' hspec ↦ ?_
        have hcenter := hspec.2.2.2.1
        have hzunit := hspec.2.2.2.2.1
        have hz := hspec.2.2.2.2.2.1
        have hE0low := hspec.2.2.2.2.2.2.1
        have hfamilies := hspec.2.2.2.2.2.2.2.2.2.2
        obtain ⟨_hminimum, hidentity⟩ :=
          hRaw.spectralSpanLE_centered_ground_of_eq hO (∑ j, energies j) E0 z
            hcenter hzunit hz hE0low
        obtain ⟨N, W, hN, hfilters⟩ := hfamilies
        let eta1 := etaLD - b / 2
        have hbuffer : 3 * (b / 6) ≤ eta1 := by dsimp only [eta1]; linarith only [hbcap, hb]
        obtain ⟨_hnest, hupper, hlower, hDelta, _poly, _hdegree, _hp0, _M, _hM, himprove⟩ :=
          hfilters eta1 hbuffer (by dsimp only [eta1]; linarith only [hb])
        let Tlo := Submodule.spectralSpanLE hC'.eigenvectorBasis hC'.eigenvalues
          (E0 + eta1 - 2 * (b / 6))
        let Thi := Submodule.spectralSpanLE hC'.eigenvectorBasis hC'.eigenvalues
          (E0 + eta1 - b / 6)
        have hupperRaw : Submodule.IsCloseTo (eps / 100) (G eta1) Thi :=
          Eq.mp (congrArg (fun T ↦ Submodule.IsCloseTo (eps / 100) T Thi) (hidentity eta1)) hupper
        have hleft : E0 + (etaLD - b) = E0 + eta1 - 3 * (b / 6) := by dsimp only [eta1]; ring
        have hsource : Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues
            (E0 + eta1 - 3 * (b / 6)) = G (etaLD - b) :=
          (congrArg (fun c ↦ Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues c)
            hleft.symm).trans (hidentity (etaLD - b))
        have hlowerRaw : Submodule.IsCloseTo (eps / 100) Tlo (G (etaLD - b)) :=
          Eq.mp (congrArg (fun T ↦ Submodule.IsCloseTo (eps / 100) Tlo T) hsource) hlower
        let Aops : Fin N → EM →L[ℂ] EM := fun j ↦
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) (W j)
        let V : Submodule ℂ EM := ⨆ j : Fin N, W0.map (Aops j).toLinearMap
        obtain ⟨hdim, hVinner⟩ := Submodule.viable_enlargement_of_close_nested_targets
          Tm (G eta1) (G (etaLD - b)) (G (etaLD - v)) Tlo Thi W0 Aops eps _
          heps heps1 (hG (by linarith only [hbv])) hW0 hupperRaw hlowerRaw hDelta himprove
        have hcomp : eCoord.trans (Submodule.euclideanTensorEquiv
            (J → Fin q) ({x // x ∉ J} → Fin q)) = Tm := by
          dsimp only [eCoord]
          rw [← LinearIsometryEquiv.trans_assoc, LinearIsometryEquiv.symm_trans_self,
            LinearIsometryEquiv.trans_refl]
        have hVcoord : Submodule.IsViable (F := EE) (eps / 2) V
            ((G (etaLD - v)).map (eCoord.trans (Submodule.euclideanTensorEquiv
              (J → Fin q) ({x // x ∉ J} → Fin q))).toLinearEquiv.toLinearMap) := by
          rw [hcomp]; exact hVinner
        obtain ⟨φ, hφ, _hφV, hoverlap, hrank⟩ :=
          hVcoord.exists_unit_schmidtRank_le_of_equiv eCoord
            (by linarith only [heps1]) hψG hψ
        refine ⟨φ, hφ, ?_, hrank.trans ?_⟩
        · have hx0 : 0 ≤ ‖⟪φ, ψ⟫_ℂ‖ := norm_nonneg _
          rcases le_total 1 ‖⟪φ, ψ⟫_ℂ‖ with h1 | h1
          · linarith only [h1, heps]
          · have hsq : ‖⟪φ, ψ⟫_ℂ‖ ^ 2 ≤ ‖⟪φ, ψ⟫_ℂ‖ := by
              rw [sq]; exact mul_le_of_le_one_left hx0 h1
            linarith only [hsq, hoverlap, heps]
        · calc
            Module.finrank ℂ V ≤ N * Module.finrank ℂ W0 := hdim
            _ ≤ D1 ^ 2 * Module.finrank ℂ W0 := Nat.mul_le_mul_right _ hN
            _ = Module.finrank ℂ W0 * D1 ^ 2 := Nat.mul_comm _ _
    obtain ⟨φ, hφ, hoverlap, hrank⟩ := hvec
    refine ⟨φ, hφ, by dsimp only [eps] at hoverlap; linarith only [hoverlap, hdelta], ?_⟩
    exact uniform_fixed_cut_log_rank_le hKc hb0 hLD hb hbcap (by omega) rfl rfl rfl rfl ha1 hWone
      hrank (by dsimp only [D1]; positivity) hWdim
      (Real.sharp_uniform_bandwidth_log_count q ell etaLD g a b0
        (by omega) hell hLD hg hg1 ha1 hb0 hwindowRaw)
  · have hq1 : q = 1 := by omega
    subst q
    have hu : 0 ≤ u := by
      simp only [u, Nat.cast_one, Real.log_one, add_zero]; linarith only [hlogg, hlogeta]
    have hcost : 0 ≤ K *
        (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log a) := by positivity
    have hrank : Matrix.schmidtRank (WithLp.ofLp (eCoord ψ)) ≤ 1 := by
      have h := Matrix.schmidtRank_le_left (WithLp.ofLp (eCoord ψ))
      simpa only [Fintype.card_fun, Fintype.card_fin, one_pow] using h
    refine ⟨ψ, hψ, ?_, ?_⟩
    · have hi : ‖⟪ψ, ψ⟫_ℂ‖ = 1 := by norm_num [inner_self_eq_norm_sq_to_K, hψ]
      rw [hi]; linarith only [hdelta]
    · exact (Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast hrank)).trans
        (add_nonneg (Real.log_natCast_nonneg _) hcost)

end UniformFixedCutApproximation

section UniformGlobalAndSimultaneousApproximation

/-- One universal constant, quantified before `etaLD > 0`, yields a single normalized MPS
simultaneously satisfying the sharp designated-cut rank bound and the global open-boundary
bond bound in every positive local dimension. Both integer rank factors precede the designated
cut and vector. Bandwidth-uniform version of the simultaneous-witness approximation conclusion
of ALVV, arXiv:1602.08828v2, Theorem `thm:al-ld`, lines 1096–1105. -/
theorem exists_uniform_bandwidth_low_density_single_vector_approximation :
    ∃ K : ℝ, 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q : ℕ) (v : ℝ) (hq : 0 < q), 0 < v →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun c : ℝ ↦ Submodule.spectralSpanLE
        hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH + c)
      let bcap := min v (etaLD / 2)
      let g := min (bcap / 6) 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let a := 16 + Real.log (1 / g) + Real.log (128 / delta) + Real.log (1 + etaLD)
      let b := 16 + Real.log (1 / g) + Real.log (128 * ((L : ℝ) + 1) / delta) +
        Real.log (1 + etaLD)
      ∃ Bs Bg : ℕ, 1 ≤ Bs ∧ Bs ≤ Bg ∧
        Real.log (Bs : ℝ) ≤
          K * (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
            (1 + Real.log a) ∧
        Real.log (Bg : ℝ) ≤
          K * (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u) *
            (1 + Real.log b) ∧
      ∀ (k0 : ℕ) (ψ : EuclideanSpace ℂ (Fin L → Fin q)),
        ψ ∈ G (etaLD - v) → ‖ψ‖ = 1 →
      ∃ Φ : EuclideanSpace ℂ (Fin L → Fin q), ‖Φ‖ = 1 ∧
        IsOpenMPS L q (Module.finrank ℂ (G etaLD) * Bg) (fun x ↦ Φ x) ∧
        (cutMatrix (interval L 0 k0) Φ).rank ≤ Module.finrank ℂ (G etaLD) * Bs ∧
        1 - delta < ‖⟪Φ, ψ⟫_ℂ‖ ∧ ‖Φ - ψ‖ ^ 2 ≤ delta / 2 := by
  classical
  obtain ⟨K, hK, hfixed⟩ := exists_uniform_bandwidth_low_density_fixed_cut_approximation
  refine ⟨K + 1, by linarith only [hK], ?_⟩
  intro etaLD hLD L q v hq hv Φ h0 h1 config H hH G bcap g u
  let : Nonempty (Fin L → Fin q) := config
  have hg : 0 < g := lt_min (by dsimp only [bcap]; positivity) (by norm_num)
  have hg1 : g ≤ 1 := min_le_right _ _
  have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).mpr hg1)
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hlogeta : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
  have hu : 1 ≤ u := by dsimp only [u]; linarith only [hlogg, hlogq, hlogeta]
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hX : 1 ≤ u ^ 3 / g := (le_div_iff₀ hg).mpr (by linarith only [one_le_pow₀ (n := 3) hu, hg1])
  have hminspec : minEigenvalue hH ∈ spectrum ℝ H := by
    obtain ⟨i, hi⟩ := minEigenvalue_achieved hH
    rw [← hi]; exact hH.eigenvalues_mem_spectrum_real i
  have hrG : 1 ≤ Module.finrank ℂ (G etaLD) := Submodule.one_le_finrank_iff.mpr
    (hH.spectralSpanLE_ne_bot_of_mem_spectrum hminspec (by linarith only [hLD]))
  intro delta hdelta hdelta1 a b
  let F : ℝ → ℝ := fun x ↦ K *
    (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) * (1 + Real.log x)
  have hF0 {x : ℝ} (hx : 1 ≤ x) : 0 ≤ F x := by
    have hP : 0 ≤ 1 + Real.log x := by linarith only [Real.log_nonneg hx]
    dsimp only [F]; positivity
  have hFmono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : F x ≤ F y := by
    have hpow := Real.rpow_le_rpow (zero_le_one.trans hx) hxy (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have hlog := Real.log_le_log (zero_lt_one.trans_le hx) hxy
    have hleft : u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u ≤
        u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * y ^ (3 / 4 : ℝ) * u := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (1 / g) ^ (1 / 4 : ℝ))) hu0
      linarith only [hm]
    have hPx : 0 ≤ 1 + Real.log x := by linarith only [Real.log_nonneg hx]
    have hy0 : 0 ≤ y := (zero_le_one.trans hx).trans hxy
    have hY : 0 ≤ K *
        (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * y ^ (3 / 4 : ℝ) * u) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hleft hK.le) (by linarith only [hlog]) hPx hY
  have ha : 16 ≤ a := by
    have hl : 0 ≤ Real.log (128 / delta) :=
      Real.log_nonneg ((one_le_div hdelta).mpr (by linarith only [hdelta1]))
    dsimp only [a]; linarith only [hlogg, hl, hlogeta]
  have hab : a ≤ b := by
    have harg : 128 / delta ≤ 128 * ((L : ℝ) + 1) / delta :=
      div_le_div_of_nonneg_right
        (by nlinarith only [show 0 ≤ (L : ℝ) from Nat.cast_nonneg L]) hdelta.le
    have hl := Real.log_le_log (by positivity : 0 < 128 / delta) harg
    dsimp only [a, b]; linarith only [hl]
  have hb : 16 ≤ b := ha.trans hab
  have hround {x : ℝ} (hx : 1 ≤ x) :
      1 ≤ ⌈Real.exp (F x)⌉₊ ∧ Real.log (⌈Real.exp (F x)⌉₊ : ℕ) ≤
        (K + 1) * (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log x) := by
    obtain ⟨hB, hlog⟩ := Real.log_ceil_exp_le_add_one (F x) (hF0 hx)
    have hsum : 1 ≤ u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u := by
      have hy : 0 ≤ etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u := by positivity
      linarith only [hX, hy]
    have hP : 1 ≤ 1 + Real.log x := by linarith only [Real.log_nonneg hx]
    have hprod : 1 ≤ (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) *
        (1 + Real.log x) := by
      simpa only [one_mul] using
        mul_le_mul hsum hP (by norm_num : (0 : ℝ) ≤ 1) (zero_le_one.trans hsum)
    refine ⟨hB, ?_⟩
    dsimp only [F] at hlog
    linarith only [hlog, hprod]
  let Bs : ℕ := ⌈Real.exp (F a)⌉₊
  let Bg : ℕ := ⌈Real.exp (F b)⌉₊
  obtain ⟨hBs, hlogs⟩ := hround (show 1 ≤ a by linarith only [ha])
  obtain ⟨_hBg, hloggBound⟩ := hround (show 1 ≤ b by linarith only [hb])
  have hBsg : Bs ≤ Bg := Nat.ceil_mono (Real.exp_le_exp.mpr (hFmono (by linarith only [ha]) hab))
  refine ⟨Bs, Bg, hBs, hBsg, hlogs, hloggBound, ?_⟩
  intro k0 ψ hψG hψ
  have hmassAt (k : ℕ) (hkL : k ≤ L) (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1) :
      1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
        (interval L 0 k) ψ).kyFanNorm
          (Module.finrank ℂ (G etaLD) *
            ⌈Real.exp (F (16 + Real.log (1 / g) + Real.log (2 / eps) + Real.log (1 + etaLD)))⌉₊) ≤
        2 * eps := by
    obtain ⟨φ, hφ, hoverlap, hlogrank⟩ :=
      hfixed etaLD hLD L q 0 k v hq (Nat.zero_le k) hkL hv Φ h0 h1 eps heps heps1 ψ
        (by convert hψG using 0) hψ
    exact one_sub_regional_kyFanNorm_le_twice_error
      (interval L 0 k) ψ φ hφ eps heps1
      (Module.finrank ℂ (G etaLD) *
        ⌈Real.exp (F (16 + Real.log (1 / g) + Real.log (2 / eps) + Real.log (1 + etaLD)))⌉₊)
      (Nat.le_mul_ceil_exp_of_log_le hrG _ (by convert hlogrank using 0)) hoverlap.le
  have hDs : 1 ≤ Module.finrank ℂ (G etaLD) * Bs := by
    simpa only [one_mul] using Nat.mul_le_mul hrG hBs
  apply exists_unit_mps_of_designated_prefix_mass ψ hψ k0
    (Module.finrank ℂ (G etaLD) * Bs) (Module.finrank ℂ (G etaLD) * Bg)
    hDs (Nat.mul_le_mul_left _ hBsg) delta hdelta hdelta1
  · intro hk0
    have hm := hmassAt k0 (Finset.mem_Ico.mp hk0).2.le (delta / 64)
      (by positivity) (by linarith only [hdelta1])
    have heq : 2 / (delta / 64) = 128 / delta := by field_simp; ring
    rw [heq] at hm
    change 1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
      (interval L 0 k0) ψ).kyFanNorm (Module.finrank ℂ (G etaLD) * Bs) ≤ _ at hm
    convert hm using 1; ring
  · intro k hk _hne
    have hden : 0 < 64 * ((L : ℝ) + 1) := by positivity
    have heps1 : delta / (64 * ((L : ℝ) + 1)) ≤ 1 := by
      apply (div_le_iff₀ hden).mpr
      have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
      linarith only [hdelta1, hL]
    have hm := hmassAt k (Finset.mem_Ico.mp hk).2.le
      (delta / (64 * ((L : ℝ) + 1))) (by positivity) heps1
    have heq : 2 / (delta / (64 * ((L : ℝ) + 1))) = 128 * ((L : ℝ) + 1) / delta := by
      field_simp; ring
    rw [heq] at hm
    change 1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
      (interval L 0 k) ψ).kyFanNorm (Module.finrank ℂ (G etaLD) * Bg) ≤ _ at hm
    convert hm using 1; field_simp; ring

/-- One universal constant, quantified before `etaLD > 0`, supplies a global strict-overlap
open-boundary MPS approximation for every unit vector in `G (etaLD - v)` in every positive
local dimension `q ≥ 1`. Bandwidth-uniform version of the global MPS conclusion of ALVV,
arXiv:1602.08828v2, Theorem `thm:al-ld`, lines 1096–1105. -/
theorem exists_uniform_bandwidth_low_density_mps_approximation :
    ∃ K : ℝ, 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q : ℕ) (v : ℝ) (hq : 0 < q), 0 < v →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun c : ℝ ↦ Submodule.spectralSpanLE
        hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH + c)
      let bcap := min v (etaLD / 2)
      let g := min (bcap / 6) 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let b := 16 + Real.log (1 / g) + Real.log (64 * ((L : ℝ) + 1) / delta) +
        Real.log (1 + etaLD)
      ∃ B : ℕ, 1 ≤ B ∧
      Real.log (B : ℝ) ≤
        K * (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log b) ∧
      ∀ (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G (etaLD - v) → ‖ψ‖ = 1 →
      ∃ Φ : EuclideanSpace ℂ (Fin L → Fin q), ‖Φ‖ = 1 ∧
        IsOpenMPS L q (Module.finrank ℂ (G etaLD) * B) (fun x ↦ Φ x) ∧
        1 - delta < ‖⟪Φ, ψ⟫_ℂ‖ ∧ ‖Φ - ψ‖ ^ 2 ≤ delta / 4 := by
  classical
  obtain ⟨K, hK, hfixed⟩ := exists_uniform_bandwidth_low_density_fixed_cut_approximation
  refine ⟨K + 1, by linarith only [hK], ?_⟩
  intro etaLD hLD L q v hq hv Φ h0 h1 config H hH G bcap g u delta hdelta hdelta1 b
  let : Nonempty (Fin L → Fin q) := config
  have hg : 0 < g := lt_min (by dsimp only [bcap]; positivity) (by norm_num)
  have hg1 : g ≤ 1 := min_le_right _ _
  have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).mpr hg1)
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hlogeta : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
  have hu : 1 ≤ u := by dsimp only [u]; linarith only [hlogg, hlogq, hlogeta]
  have hminspec : minEigenvalue hH ∈ spectrum ℝ H := by
    obtain ⟨i, hi⟩ := minEigenvalue_achieved hH
    rw [← hi]; exact hH.eigenvalues_mem_spectrum_real i
  have hrG : 1 ≤ Module.finrank ℂ (G etaLD) := Submodule.one_le_finrank_iff.mpr
    (hH.spectralSpanLE_ne_bot_of_mem_spectrum hminspec (by linarith only [hLD]))
  let deltaCut := delta / (32 * ((L : ℝ) + 1))
  have hden : 0 < 32 * ((L : ℝ) + 1) := by positivity
  have hcut : 0 < deltaCut := div_pos hdelta hden
  have hcut1 : deltaCut ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    linarith only [hdelta1, hL]
  have hrecip : 2 / deltaCut = 64 * ((L : ℝ) + 1) / delta := by
    dsimp only [deltaCut]; field_simp; ring
  have hb16 : 16 ≤ b := by
    have hlogcut := Real.log_nonneg ((one_le_div hcut).mpr hcut1)
    have hle : 1 / deltaCut ≤ 2 / deltaCut := by
      apply div_le_div_of_nonneg_right (by norm_num) hcut.le
    have hlog2cut := hlogcut.trans (Real.log_le_log (by positivity) hle)
    rw [hrecip] at hlog2cut
    dsimp only [b]; linarith only [hlogg, hlog2cut, hlogeta]
  let F := u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u
  have hbase : 1 ≤ u ^ 3 / g :=
    (le_div_iff₀ hg).mpr (by linarith only [one_le_pow₀ (n := 3) hu, hg1])
  have hrest : 0 ≤ etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u := by positivity
  have hF : 1 ≤ F := by dsimp only [F]; linarith only [hbase, hrest]
  have hPone : 1 ≤ 1 + Real.log b := by
    linarith only [Real.log_nonneg (show 1 ≤ b by linarith only [hb16])]
  have hFP : 1 ≤ F * (1 + Real.log b) := by
    simpa only [one_mul] using
      mul_le_mul hF hPone (by norm_num : (0 : ℝ) ≤ 1) (zero_le_one.trans hF)
  let E := K * F * (1 + Real.log b)
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg hK.le (zero_le_one.trans hF)) (zero_le_one.trans hPone)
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
          (interval L 0 k) ψ).kyFanNorm (Module.finrank ℂ (G etaLD) * B) ≤
            (delta / 2) / (8 * ((L : ℝ) + 1)) := by
      intro k hk
      have hkL : k ≤ L := (Finset.mem_Ico.mp hk).2.le
      obtain ⟨φ, hφ, hoverlap, hlogrank⟩ :=
        hfixed etaLD hLD L q 0 k v hq (Nat.zero_le k) hkL hv Φ h0 h1
          deltaCut hcut hcut1 ψ (by convert hψG using 0) hψ
      rw [hrecip] at hlogrank
      have hregional := one_sub_regional_kyFanNorm_le_twice_error
        (interval L 0 k) ψ φ hφ deltaCut hcut1 (Module.finrank ℂ (G etaLD) * B)
        (Nat.le_mul_ceil_exp_of_log_le hrG E (by convert hlogrank using 0)) hoverlap.le
      convert hregional using 1
      dsimp only [deltaCut]; field_simp; ring
    obtain ⟨Φout, hΦout, hmps, hoverlap, hdist⟩ :=
      exists_unit_mps_of_uniform_prefix_mass ψ hψ (Module.finrank ℂ (G etaLD) * B)
        (delta / 2) (by positivity) (by linarith only [hdelta1]) htail
    exact ⟨Φout, hΦout, hmps, by linarith only [hoverlap, hdelta], by linarith only [hdist]⟩

/-- One universal constant, quantified before `etaLD > 0`, constructs an approximate
orthonormal MPS basis for the inner low-energy band `G (etaLD - v)` in every positive local
dimension `q ≥ 1`. Bandwidth-uniform mathematical basis consequence of ALVV, arXiv:1602.08828v2,
line 288 and Theorem `thm:al-ld`, lines 1096–1105. -/
theorem exists_uniform_bandwidth_low_density_orthonormal_mps_basis :
    ∃ K : ℝ, 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q : ℕ) (v : ℝ) (hq : 0 < q), 0 < v →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun c : ℝ ↦ Submodule.spectralSpanLE
        hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH + c)
      let rInner := Module.finrank ℂ (G (etaLD - v))
      let rOuter := Module.finrank ℂ (G etaLD)
      let g := min (min v (etaLD / 2) / 6) 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let eps := delta / (8 * ((rInner : ℝ) + 1))
      let a := 16 + Real.log (1 / g) +
        Real.log (1024 * ((L : ℝ) + 1) * ((rInner : ℝ) + 1) / delta) + Real.log (1 + etaLD)
      ∃ B : ℕ, 1 ≤ B ∧ Real.log (B : ℝ) ≤
        K * (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log a) ∧
      let targetBasis := stdOrthonormalBasis ℂ (G (etaLD - v))
      ∃ phi : Fin rInner → EuclideanSpace ℂ (Fin L → Fin q),
        (∀ i, ‖phi i‖ = 1 ∧ IsOpenMPS L q (rOuter * B) (fun x ↦ phi i x) ∧
          ‖phi i - (targetBasis i : EuclideanSpace ℂ (Fin L → Fin q))‖ ^ 2 ≤ eps / 2) ∧
      let F := targetBasis.toBasis.constr ℂ phi
      let V := LinearMap.range F
      Function.Injective F ∧ Module.finrank ℂ V = rInner ∧ Module.finrank ℂ V ≤ rOuter ∧
        V = Submodule.span ℂ (Set.range phi) ∧
        Submodule.IsCloseTo delta V (G (etaLD - v)) ∧
        Submodule.IsCloseTo delta (G (etaLD - v)) V ∧
        Submodule.IsCloseTo delta (G etaLD) V ∧
        (∀ x ∈ V, IsOpenMPS L q (rInner * rOuter * B) (fun w ↦ x w)) ∧
      let basis := stdOrthonormalBasis ℂ V
      ∀ i, IsOpenMPS L q (rInner * rOuter * B)
        (fun w ↦ (basis i : EuclideanSpace ℂ (Fin L → Fin q)) w) := by
  classical
  obtain ⟨K, hK, hactual⟩ := exists_uniform_bandwidth_low_density_single_vector_approximation
  refine ⟨K, hK, ?_⟩
  intro etaLD hLD L q v hq hv Φ h0 h1 config H hH G rInner rOuter g u
    delta hdelta hdelta1 eps a
  let : Nonempty (Fin L → Fin q) := config
  have heps : 0 < eps := by dsimp only [eps]; positivity
  have heps1 : eps ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * ((rInner : ℝ) + 1))).mpr
    have hn : 0 ≤ (rInner : ℝ) := Nat.cast_nonneg rInner
    linarith only [hdelta1, hn]
  obtain ⟨Bs, B, hBs, hBsg, _hlogs, hlogB, hvec⟩ :=
    hactual etaLD hLD L q v hq hv Φ h0 h1 eps heps heps1
  have hscale : 128 * ((L : ℝ) + 1) / eps =
      1024 * ((L : ℝ) + 1) * ((rInner : ℝ) + 1) / delta := by
    dsimp only [eps]; field_simp; ring
  rw [hscale] at hlogB
  refine ⟨B, hBs.trans hBsg, hlogB, ?_⟩
  intro targetBasis
  have happrox (i : Fin rInner) :
      ∃ x : EuclideanSpace ℂ (Fin L → Fin q), ‖x‖ = 1 ∧
        IsOpenMPS L q (rOuter * B) (fun w ↦ x w) ∧
        ‖x - (targetBasis i : EuclideanSpace ℂ (Fin L → Fin q))‖ ^ 2 ≤ eps / 2 := by
    obtain ⟨x, hx, hmps, _hrank, _hoverlap, hdist⟩ :=
      hvec 0 (targetBasis i) (by convert (targetBasis i).property using 0)
        (targetBasis.norm_eq_one i)
    exact ⟨x, hx, by convert hmps using 0, hdist⟩
  choose phi hnorm hmps herr using happrox
  refine ⟨phi, fun i ↦ ⟨hnorm i, hmps i, herr i⟩, ?_⟩
  intro F V
  have hsum : (∑ i, ‖phi i -
      (targetBasis i : EuclideanSpace ℂ (Fin L → Fin q))‖ ^ 2) ≤ delta / 16 := by
    calc
      _ ≤ ∑ _i : Fin rInner, eps / 2 := Finset.sum_le_sum fun i _ ↦ herr i
      _ = (rInner : ℝ) * (eps / 2) := by simp only [Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      _ = ((rInner : ℝ) * delta) / (16 * ((rInner : ℝ) + 1)) := by
        dsimp only [eps]; field_simp; ring
      _ ≤ delta / 16 := by
        apply (div_le_iff₀ (by positivity : 0 < 16 * ((rInner : ℝ) + 1))).mpr
        nlinarith only [hdelta]
  obtain ⟨hinj, hdim, hspan, hVT, hTV⟩ :=
    OrthonormalBasis.range_constr_isCloseTo_of_sum_norm_sq_le (G (etaLD - v))
      targetBasis phi (delta / 16) (by linarith only [hdelta1]) hsum
  have hmono : G (etaLD - v) ≤ G etaLD :=
    Submodule.spectralSpanLE_mono_cutoff hH.eigenvectorBasis hH.eigenvalues
      (by linarith only [hv])
  have hforward : Submodule.IsCloseTo delta V (G (etaLD - v)) :=
    hVT.of_le (by linarith only [hdelta])
  have hback : Submodule.IsCloseTo delta (G (etaLD - v)) V :=
    hTV.of_le (by linarith only [hdelta])
  have hall : ∀ x ∈ V, IsOpenMPS L q (rInner * rOuter * B) (fun w ↦ x w) := by
    intro x hx
    let R : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ] ((Fin L → Fin q) → ℂ) :=
      (WithLp.linearEquiv 2 ℂ ((Fin L → Fin q) → ℂ)).toLinearMap
    have hxspan : x ∈ Submodule.span ℂ (Set.range phi) := by rw [← hspan]; exact hx
    have hxread : R x ∈ Submodule.span ℂ (Set.range (fun i ↦ R (phi i))) := by
      simpa only [← Set.range_comp, Function.comp_def] using
        Submodule.apply_mem_span_image_of_mem_span R hxspan
    simpa [R, Nat.mul_assoc] using
      isOpenMPS_of_mem_span_range (fun i ↦ R (phi i)) hmps hxread
  refine ⟨hinj, hdim, ?_, hspan, hforward, hback, hback.mono hmono, hall, ?_⟩
  · rw [hdim]; exact Submodule.finrank_mono hmono
  · intro basis i; exact hall (basis i) (basis i).property

end UniformGlobalAndSimultaneousApproximation

end TNLean.MPS.AreaLaw
