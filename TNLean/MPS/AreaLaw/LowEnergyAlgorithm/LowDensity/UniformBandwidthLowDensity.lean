/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Parameter.PolynomialFilterCounts
import QICLean.Analysis.Parameter.PolynomialFilterParameters
import QICLean.Analysis.Parameter.LowDensityCountParameters
import QICLean.Spectral.LowEnergy.ShiftedLowEnergyCoordinates
import QICLean.Analysis.Subspace.ViableSubspace
import QICLean.Analysis.Subspace.ViableSubspaceCoordinates
import QICLean.Probability.Sampling.ViableSubspaceBootstrap
import QICLean.Probability.Sampling.ViableSubspaceNestedSampling
import QICLean.Entropy.Classical.ProbabilityEntropyRankTails
import QICLean.ManyBody.Entropy.ViableSubspaceEntropy
import QICLean.ManyBody.Entropy.RegionEntropyInequalities
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.IndependentLowDensityBufferedTargets
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.ShortRegionViableFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalPolynomialTensorFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalIntervalTransport
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.ChebyshevNestedViability
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLowDensityParameters

/-!
# Bandwidth-uniform low-density improving families, dimension, and entropy

Using the additive-bandwidth filter scale `ell = ⌈A * v^2 / g + etaLD⌉₊` from
`UniformBandwidthLowDensityParameters`, a single universal constant quantified before
`etaLD > 0` controls the dyadic regional improving families on every prescribed interval,
the viable-subspace dimension estimate, and the regional entropy area law in every positive
local dimension.

These results remove the fixed-bandwidth dependence of the leading constants in the low-density
development supporting ALVV, arXiv:1602.08828v2, Theorem `t:aisgapless` (lines 1027–1041),
Proposition `prop:albootstrap-ld` (lines 1107–1128), and the entropy conclusion of Theorem
`thm:al-ld` (lines 1096–1105). See `docs/paper-gaps/alvv16_low_energy_family_scope.tex`.

## Main results

* `TNLean.MPS.AreaLaw.exists_uniform_bandwidth_regional_low_density_family`: bandwidth-uniform
  dyadic improving families on every prescribed interval (long, short, boundary, empty).
* `TNLean.MPS.AreaLaw.exists_uniform_bandwidth_low_density_minimum_dimension_capped`:
  capped-width viable-subspace dimension bound with a universal constant.
* `TNLean.MPS.AreaLaw.exists_uniform_bandwidth_low_density_minimum_dimension`: regularized
  viable-subspace dimension bound in every positive local dimension.
* `TNLean.MPS.AreaLaw.exists_uniform_bandwidth_low_density_probability_entropy`: the entropy
  estimate for a probability vector whose tails are controlled by viable subspaces.
* `TNLean.MPS.AreaLaw.exists_uniform_bandwidth_low_density_regional_entropy`: bandwidth-uniform
  regional entropy area law in every positive local dimension.
-/

open ManyBody (card_interval_le interval)
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator TensorProduct

namespace TNLean.MPS.AreaLaw

open Matrix

section UniformRegionalFamily

/-- The squared Chebyshev contraction at width `w` is bounded by the one at the capped
width `4 * min w 1 / 5`, so a count budget for the latter bounds the former. -/
private lemma uniform_bandwidth_delta_budget {ell : ℕ} {w R X : ℝ}
    (hw : 0 < w) (hR : 0 < R) (hX : 0 ≤ X)
    (htrade : X * (4 * Real.exp (-(4 * (ell : ℝ) ^ 2 *
      Real.sqrt ((4 * min w 1 / 5) / R)))) ≤ 1 / 100000) :
    X * (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) * Real.sqrt (w / R))) ^ 2 ≤ 1 / 100000 := by
  have hgs : 4 * min w 1 / 5 ≤ w := by
    have hg : 0 < min w 1 := lt_min hw zero_lt_one
    have hgw : min w 1 ≤ w := min_le_left _ _
    linarith only [hg, hgw]
  have hsqrt := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hgs hR.le)
  have hDelta : (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) * Real.sqrt (w / R))) ^ 2 ≤
      4 * Real.exp (-(4 * (ell : ℝ) ^ 2 * Real.sqrt ((4 * min w 1 / 5) / R))) := by
    have heq : (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) * Real.sqrt (w / R))) ^ 2 =
        4 * Real.exp (-(4 * (ell : ℝ) ^ 2 * Real.sqrt (w / R))) := by
      rw [Nat.cast_pow, mul_pow, ← Real.exp_natCast_mul]
      norm_num only [Nat.cast_ofNat]
      congr 2; ring
    rw [heq]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    nlinarith only [mul_nonneg (sq_nonneg (ell : ℝ)) (sub_nonneg.mpr hsqrt)]
  exact (mul_le_mul_of_nonneg_left hDelta hX).trans htrade

/-- One universal constant, quantified before the bandwidth `etaLD > 0`, supplies dyadic
improving families on every prescribed interval `J = interval L p r` (long, short, boundary,
or empty), with additive-bandwidth scale `ell = ⌈A * v^2 / g + etaLD⌉₊`, count envelope
`D = (mi * ell^2)^(22 * ell)`, and comparison loss `nu = (1 / 200) / 2^(4 * i)`.
Bandwidth-uniform version of ALVV, arXiv:1602.08828v2, Theorem `t:aisgapless`,
lines 1027–1041. -/
theorem exists_uniform_bandwidth_regional_low_density_family :
    ∃ A : ℝ, 100 ≤ A ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q m p r i : ℕ) (w : ℝ) (hq : 2 ≤ q), q ≤ m → p ≤ r → r ≤ L → 0 < w →
      let mi := m * 2 ^ i
      let g := min w 1
      let v := 1 + Real.log (mi : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
      let ell : ℕ := ⌈A * v ^ 2 / g + etaLD⌉₊
      let D := (mi * ell ^ 2) ^ (22 * ell)
      let nu := (1 / 200 : ℝ) / 2 ^ (4 * i)
      ∀ (Φ : ManyBody.BondInteraction L q),
      ∀ (h0 : ∀ j, 0 ≤ Φ.term j), (∀ j, Φ.term j ≤ 1) →
      let _ : Nonempty (Fin L → Fin q) :=
        ⟨fun _ ↦ ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hq⟩⟩
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun j _ ↦ h0 j)).isHermitian
      21 ≤ ell ∧
      Real.log (D : ℝ) ≤
        22 * (6 + 2 * Real.log (A + 2)) * ((A + 1) * v ^ 3 / g + etaLD * v) ∧
      let J := interval L p r
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      let EM := EuclideanSpace ℂ (J → Fin q)
      let EE := EuclideanSpace ℂ ({x // x ∉ J} → Fin q)
      ∃ F : Fin (D ^ 2) → EM →L[ℂ] EM,
        ∀ eta : ℝ, 3 * w ≤ eta → eta ≤ etaLD →
        ∃ (Tlo Thi : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (Delta : ℝ),
          Tlo ≤ Thi ∧
          Submodule.IsCloseTo nu
            (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
              (minEigenvalue hRaw + eta)) Thi ∧
          Submodule.IsCloseTo nu Tlo
            (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
              (minEigenvalue hRaw + eta - 3 * w)) ∧
          0 < Delta ∧ (D : ℝ) ^ 12 * Delta ≤ 1 / 100000 ∧
          ∀ (S : Submodule ℂ EM) (delta : ℝ),
            Submodule.IsViable (F := EE) delta S (Thi.map Tm.toLinearEquiv.toLinearMap) →
            delta < 1 →
            let grow := ⨆ j : Fin (D ^ 2), S.map (F j).toLinearMap
            Module.finrank ℂ grow ≤ D ^ 2 * Module.finrank ℂ S ∧
              Submodule.IsViable (F := EE) (Delta / (1 - delta) ^ 2)
                grow (Tlo.map Tm.toLinearEquiv.toLinearMap) := by
  classical
  obtain ⟨A, hA100, hparams⟩ := Real.exists_uniform_bandwidth_low_density_filter_parameters
  refine ⟨A, hA100, ?_⟩
  intro etaLD hLD L q m p r i w hq hqm hpr hrL hw mi g v ell D nu Φ h0 h1 config H hRaw
  let : Nonempty (Fin L → Fin q) := config
  have hmmi : m ≤ mi := Nat.le_mul_of_pos_right m (pow_pos (by decide) i)
  have hqmi : q ≤ mi := hqm.trans hmmi
  have hparamsMi := hparams etaLD hLD mi w (hq.trans hqmi) hw
  have hell := hparamsMi.1
  have hcut := hparamsMi.2.1
  have hlogD := hparamsMi.2.2.1
  have hresBudget := hparamsMi.2.2.2.1
  have htrade := hparamsMi.2.2.2.2
  have hell1 : 1 ≤ ell := (by decide : 1 ≤ 21).trans hell
  refine ⟨hell, hlogD, ?_⟩
  intro J beta tau U Phi Tm EM EE
  have hnu : 0 ≤ nu := by dsimp only [nu]; positivity
  by_cases hshort : r - p ≤ 4 * ell
  · have hJ : J.card ≤ 4 * ell := (card_interval_le (L := L) p r).trans hshort
    obtain ⟨F, Delta, hDelta, hbudget, himprove⟩ :=
      exists_short_actual_region_improving_family_of_count_base (F := EE)
        L q mi ell J hq hqmi hell1 hJ
    refine ⟨F, ?_⟩
    intro eta _hbuffer _hetaLD
    let Gup := Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
      (minEigenvalue hRaw + eta)
    let Glow := Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
      (minEigenvalue hRaw + eta - 3 * w)
    have hle : Glow ≤ Gup := Submodule.span_mono
      (Set.image_mono (fun _ hi ↦ hi.trans
        (show minEigenvalue hRaw + eta - 3 * w ≤ minEigenvalue hRaw + eta by
          linarith only [hw])))
    refine ⟨Gup, Gup, Delta, le_rfl, Submodule.isCloseTo_of_le hnu le_rfl,
      Submodule.isCloseTo_of_le hnu hle, hDelta, hbudget, ?_⟩
    intro S delta hS hdelta
    refine ⟨?_, himprove (Gup.map Tm.toLinearEquiv.toLinearMap) S delta hS hdelta⟩
    simpa only [Fintype.card_fin] using
      Submodule.finrank_iSup_map_le_card_mul S (fun j ↦ (F j).toLinearMap)
  · have hxi1 : (288 * Real.exp (11 / 8)) * Real.exp (-((ell : ℝ) - etaLD) / 8) ≤ 1 :=
      (hresBudget etaLD hLD.le le_rfl).1
    have hsmall : 2 * (6 + etaLD) * ((288 * Real.exp (11 / 8)) *
        Real.exp (-((ell : ℝ) - etaLD) / 8)) ≤ nu * w ^ 2 := by
      have hsmall0 := ((hparams etaLD hLD m w (hq.trans hqm) hw).2.2.2.1 etaLD hLD.le le_rfl).2
      have hg : 0 < g := lt_min hw zero_lt_one
      have hg1 : g ≤ 1 := min_le_right _ _
      have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hq.trans hqm
      have hm0 : (0 : ℝ) < m := by linarith only [hmR]
      let v0 := 1 + Real.log (m : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
      have hv0 : 1 ≤ v0 := by
        have h1 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith only [hmR])
        have h2 : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).mpr hg1)
        have h3 : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
        dsimp only [v0]; linarith only [h1, h2, h3]
      have hlogmi : Real.log (mi : ℝ) = Real.log (m : ℝ) + (i : ℝ) * Real.log 2 := by
        simp only [mi, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          Real.log_mul hm0.ne' (pow_ne_zero i (by norm_num : (2 : ℝ) ≠ 0)), Real.log_pow]
      have hvshift : v = v0 + (i : ℝ) * Real.log 2 := by
        dsimp only [v, v0]; rw [hlogmi]; ring
      have hexp : Real.exp (-((ell : ℝ) - etaLD) / 8) ≤
          Real.exp (-((⌈A * v0 ^ 2 / g + etaLD⌉₊ : ℝ) - etaLD) / 8) / (2 : ℝ) ^ (4 * i) := by
        simpa only [ell, hvshift] using
          Real.uniform_bandwidth_dyadic_residual_le hA100 hv0 hg hg1 hLD i
      have h1 := mul_le_mul_of_nonneg_left hexp
        (by positivity : 0 ≤ 2 * (6 + etaLD) * (288 * Real.exp (11 / 8)))
      have h2 := div_le_div_of_nonneg_right hsmall0 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * i))
      have h3 : 2 * (6 + etaLD) * ((288 * Real.exp (11 / 8)) * Real.exp (-((ell : ℝ) - etaLD) / 8))
          = (2 * (6 + etaLD) * (288 * Real.exp (11 / 8))) * Real.exp (-((ell : ℝ) - etaLD) / 8) :=
        by ring
      have h4 : (2 * (6 + etaLD) * (288 * Real.exp (11 / 8))) *
          (Real.exp (-((⌈A * v0 ^ 2 / g + etaLD⌉₊ : ℝ) - etaLD) / 8) / (2 : ℝ) ^ (4 * i)) =
          (2 * (6 + etaLD) * ((288 * Real.exp (11 / 8)) *
            Real.exp (-((⌈A * v0 ^ 2 / g + etaLD⌉₊ : ℝ) - etaLD) / 8))) / (2 : ℝ) ^ (4 * i) :=
        by simp only [div_eq_mul_inv]; ring
      have h5 : ((1 / 200 : ℝ) * w ^ 2) / (2 : ℝ) ^ (4 * i) = nu * w ^ 2 := by
        dsimp only [nu]; simp only [div_eq_mul_inv]; ring
      linarith only [h1, h2, h3, h4, h5]
    let a := max p ell - ell
    let b := min r (L - ell) - ell - 1
    obtain ⟨_ha, _hb, hab, hbL, _hpp, _hpq, _hqq, _hlen,
      _hleft, _hright, _htotal, hsub, hcollar⟩ :=
      inward_effective_cuts L ell p r hell1 hpr hrL (Nat.lt_of_not_ge hshort)
    have hcost : (interval L (a + ell) (b + ell + 1) \ J).card +
        (J \ interval L (a + ell) (b + ell + 1)).card ≤ 2 * ell := by
      have hsub' : interval L (a + ell) (b + ell + 1) ⊆ J := hsub
      rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub', Finset.card_empty, zero_add]
      exact hcollar
    have htargetData :=
      exists_five_region_low_energy_targets_of_residual_budget_at_error
        L q a b ell etaLD w nu hw hnu hcut hxi1 hsmall hq hell1 hab hbL Φ h0 h1
    rcases htargetData with ⟨e, E0, _x, z, hO, hClip, _, _, _, hcenter, hzunit, hz,
      hE0low, hE0, hE04, hnorm, htargets⟩
    obtain ⟨_hminimum, hidentity⟩ :=
      hRaw.spectralSpanLE_centered_ground_of_eq hO (∑ j, e j) E0 z hcenter hzunit hz hE0low
    have hdegree : 1 ≤ ell ^ 2 := hell1.trans (Nat.le_self_pow (by decide) ell)
    obtain ⟨N, W, hNraw, hdecomp⟩ :=
      exists_actual_regional_clipped_polynomial_family_fin
        L q a b ell (ell ^ 2) hell1 hq hdegree hab hbL Φ e (ell : ℝ) J
    have hN : N ≤ D ^ 2 := hNraw.trans (by
      simpa only [Nat.mul_add] using
        Nat.collar_card_le_square_of_larger_count_base q mi ell
          ((interval L (a + ell) (b + ell + 1) \ J).card +
            (J \ interval L (a + ell) (b + ell + 1)).card)
          (((q * ell ^ 2) ^ (18 * ell + 2 * (ell ^ 2 / ell))) ^ 2)
          hq hqmi hell1 hcost le_rfl)
    let F0 : Fin N → EM →L[ℂ] EM := fun j ↦
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) (W j)
    have hcard : Fintype.card (Fin N) ≤ D ^ 2 := by simpa only [Fintype.card_fin] using hN
    obtain ⟨_f, F, _hF, _hzero, hspan⟩ :=
      Submodule.exists_clm_family_extension_of_card_le hcard F0
    refine ⟨F, ?_⟩
    intro eta hbuffer hetaLD
    let lower := Submodule.spectralSpanLE hClip.eigenvectorBasis hClip.eigenvalues
      (E0 + eta - 2 * w)
    let higher := Submodule.spectralSpanLE hClip.eigenvectorBasis hClip.eigenvalues
      (E0 + eta - w)
    let Delta := (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) *
      Real.sqrt (w / (7 * (ell : ℝ) - (E0 + eta - 2 * w))))) ^ 2
    obtain ⟨hnest, hupperClose, hlowerClose⟩ := htargets eta hbuffer hetaLD
    have hupper : E0 + eta - w ≤ 7 * (ell : ℝ) := by
      linarith only [hE04, hcut, hetaLD, hw, (Nat.cast_nonneg ell : (0 : ℝ) ≤ ell)]
    have hR : 0 < 7 * (ell : ℝ) - (E0 + eta - 2 * w) := by linarith only [hupper, hw]
    have hRup : 7 * (ell : ℝ) - (E0 + eta - 2 * w) ≤ 7 * (ell : ℝ) := by
      linarith only [hE0, hbuffer, hw]
    have hwords := ALVV.soft_low_density_chebyshev_word_power_viability tau _ hClip W
      (fun Q hQ ↦ (hdecomp Q hQ).imp fun _ hM ↦ hM.1)
      (E0 + eta - 2 * w) (E0 + eta - w) (7 * (ell : ℝ))
      (by linarith only [hw]) hupper hnorm
    have hbudget : (D : ℝ) ^ 12 * Delta ≤ 1 / 100000 :=
      uniform_bandwidth_delta_budget hw hR (by positivity) (htrade _ hR hRup)
    have hidentityLower :
        Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + eta - 3 * w) =
          Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
            (minEigenvalue hRaw + eta - 3 * w) := by
      simpa only [add_sub_assoc] using hidentity (eta - 3 * w)
    refine ⟨lower, higher, Delta, hnest, ?_, ?_, by dsimp only [Delta]; positivity, hbudget, ?_⟩
    · simpa only [hidentity eta] using hupperClose
    · simpa only [hidentityLower] using hlowerClose
    · intro S delta hS hdelta
      obtain ⟨_hdim, hviable⟩ := hwords 1 S delta hS hdelta
      rw [Submodule.iSup_map_ofFn_prod_fin_one F0 S, pow_one,
        show (E0 + eta - w) - (E0 + eta - 2 * w) = w by ring] at hviable
      refine ⟨?_, ?_⟩
      · simpa only [Fintype.card_fin] using
          Submodule.finrank_iSup_map_le_card_mul S (fun j ↦ (F j).toLinearMap)
      · rw [hspan S]; exact hviable

end UniformRegionalFamily

section UniformMinimumDimension

private lemma uniform_bandwidth_scaled_cubic_linear_le
    {A etaLD g u x : ℝ} (hA100 : 100 ≤ A) (hLD : 0 < etaLD) (hg : 0 < g)
    (hu1 : 1 ≤ u) (hx0 : 0 ≤ x) (hxle : x ≤ 102 * u) :
    (A + 1) * x ^ 3 / g + etaLD * x ≤
      (A + 1) * 102 ^ 3 * (u ^ 3 / g + etaLD * u) := by
  have hA1 : 0 ≤ A + 1 := by linarith only [hA100]
  have hcube : x ^ 3 ≤ (102 * u) ^ 3 := pow_le_pow_left₀ hx0 hxle 3
  have h1 : (A + 1) * x ^ 3 / g ≤ (A + 1) * 102 ^ 3 * (u ^ 3 / g) := by
    have hm1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcube hA1) hg.le
    have hrew : (A + 1) * (102 * u) ^ 3 / g = (A + 1) * 102 ^ 3 * (u ^ 3 / g) := by ring
    linarith only [hm1, hrew]
  have h2 : etaLD * x ≤ (A + 1) * 102 ^ 3 * (etaLD * u) := by
    have hmul := mul_le_mul_of_nonneg_left hxle hLD.le
    have hfac : (102 : ℝ) ≤ (A + 1) * 102 ^ 3 := by nlinarith only [hA100]
    have hmul2 := mul_le_mul_of_nonneg_right hfac (mul_nonneg hLD.le (zero_le_one.trans hu1))
    linarith only [hmul, hmul2]
  linarith only [h1, h2]

/-- Bandwidth-uniform capped-width viable-subspace dimension bound. One universal constant
precedes `etaLD > 0`, the chain, interactions, interval, and deficit.
Auxiliary to `exists_uniform_bandwidth_low_density_minimum_dimension` and sharp approximation. -/
lemma exists_uniform_bandwidth_low_density_minimum_dimension_capped :
    ∃ K : ℝ, 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q p r : ℕ) (v : ℝ) (hq : 2 ≤ q), p ≤ r → r ≤ L → 0 < v →
      ∀ (Φ : ManyBody.BondInteraction L q),
      ∀ (h0 : ∀ j, 0 ≤ Φ.term j), (∀ j, Φ.term j ≤ 1) →
      let _ : Nonempty (Fin L → Fin q) :=
        ⟨fun _ ↦ ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hq⟩⟩
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun j _ ↦ h0 j)).isHermitian
      let J := interval L p r
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let EM := EuclideanSpace ℂ (J → Fin q)
      let EE := EuclideanSpace ℂ ({x // x ∉ J} → Fin q)
      let b := min v (etaLD / 2)
      let g := min (b / 6) 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
      ∃ W : Submodule ℂ EM,
        (Module.finrank ℂ W : ℝ) ≤ (Module.finrank ℂ (G etaLD) : ℝ) *
          Real.exp (K * (u ^ 3 / g + etaLD * u)) ∧
        Submodule.IsViable (F := EE) (3 / 200) W
          ((G (etaLD - v)).map Tm.toLinearEquiv.toLinearMap) := by
  classical
  with_reducible_and_instances
    obtain ⟨A, hA100, hfamily⟩ := exists_uniform_bandwidth_regional_low_density_family
  let cA : ℝ := 6 + 2 * Real.log (A + 2)
  let K : ℝ := 66 * cA * (A + 1) * 102 ^ 3
  have hcA : 0 < cA := by
    have hl : 0 ≤ Real.log (A + 2) := Real.log_nonneg (by linarith only [hA100])
    dsimp only [cA]; linarith only [hl]
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro etaLD hLD L q p r v hq hpr hrL hv Φ h0 h1 config H hRaw
    J beta tau U Phi Tm G EM EE b g u
  let : Nonempty (Fin L → Fin q) := config
  let m := q * ⌈Real.exp 100⌉₊
  obtain ⟨hqm, hm, hlogm, hlogmup⟩ := Real.regularized_filter_count_base_bounds q hq
  have hb : 0 < b := lt_min hv (by positivity)
  let w := fun j : ℕ ↦ b / (6 * (2 : ℝ) ^ j)
  let gj := fun j : ℕ ↦ min (w j) 1
  let vj := fun j : ℕ ↦ 1 + Real.log (m : ℝ) + Real.log (1 / gj j) + Real.log (1 + etaLD)
  let ell := fun j : ℕ ↦ ⌈A * vj j ^ 2 / gj j + etaLD⌉₊
  let D := fun j : ℕ ↦ (m * ell j ^ 2) ^ (22 * ell j)
  have hw (j : ℕ) : 0 < w j := by dsimp only [w]; positivity
  have hhalf (j : ℕ) : w (j + 1) = w j / 2 := by dsimp only [w]; rw [pow_succ]; ring
  have hgj (j : ℕ) : 0 < gj j := lt_min (hw j) zero_lt_one
  have hratio (j : ℕ) : gj j ≤ 2 * gj (j + 1) := by
    by_cases hh : w (j + 1) ≤ 1
    · rw [show gj (j + 1) = w (j + 1) from min_eq_left hh]
      exact (min_le_left _ _).trans_eq (by rw [hhalf]; ring)
    · rw [show gj (j + 1) = 1 from min_eq_right (le_of_not_ge hh)]
      exact (min_le_right _ _).trans (by norm_num)
  have hcounts (j : ℕ) : 100 ≤ Real.log (D j : ℝ) ∧
      Real.log (D (j + 1) : ℝ) ≤ (13 / 6) * Real.log (D j : ℝ) :=
    Real.log_uniform_bandwidth_filter_count_half_step hA100 hLD hlogm
      (hgj j) (min_le_right _ _) (hgj (j + 1)) (min_le_right _ _) (hratio j)
  have hwcap (j : ℕ) : 6 * w j ≤ etaLD / 2 := by
    have hpow : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have heq : 6 * w j = b / (2 : ℝ) ^ j := by dsimp only [w]; ring
    rw [heq]; exact (div_le_self hb.le hpow).trans (min_le_right _ _)
  have hG {a c : ℝ} (hac : a ≤ c) : G a ≤ G c :=
    Submodule.spectralSpanLE_mono_cutoff hRaw.eigenvectorBasis hRaw.eigenvalues
      (by linarith only [hac])
  have hnonzero : G etaLD ≠ ⊥ := by
    obtain ⟨i, hi⟩ := minEigenvalue_achieved hRaw
    exact hRaw.spectralSpanLE_ne_bot_of_mem_spectrum
      (by simpa only [hi] using hRaw.eigenvalues_mem_spectrum_real i) (by linarith only [hLD])
  let rho := Module.finrank ℂ (G etaLD)
  have hrho : 1 ≤ rho := Submodule.one_le_finrank_iff.mpr hnonzero
  let T : ℕ → Submodule ℂ (EM ⊗[ℂ] EE) := fun j ↦
    (G (etaLD - 6 * w j)).map Tm.toLinearEquiv.toLinearMap
  have hT (j : ℕ) : T j ≤ T (j + 1) :=
    Submodule.map_mono (hG (by rw [hhalf]; linarith only [hw j]))
  have htarget (j : ℕ) : Module.finrank ℂ (T j) ≤ rho :=
    (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono (hG (by linarith only [hw j])))
  have hcap : ∃ j, Module.finrank ℂ EM ≤ rho * D j ^ 3 := by
    obtain ⟨j, _hell, hD0⟩ := Real.exists_dyadic_polynomial_filter_count_ge A b m
      (Module.finrank ℂ EM) (by linarith only [hA100]) hb hm
    have hlogeta : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
    have hlgj : 0 ≤ Real.log (1 / gj j) :=
      Real.log_nonneg ((one_le_div (hgj j)).mpr (min_le_right _ _))
    have hellle : ⌈A * (1 + Real.log (m : ℝ) + Real.log (1 / gj j)) ^ 2 / gj j⌉₊ ≤ ell j := by
      apply Nat.ceil_le_ceil
      have hsq := pow_le_pow_left₀ (by linarith only [hlogm, hlgj])
        (show 1 + Real.log (m : ℝ) + Real.log (1 / gj j) ≤ vj j by
          dsimp only [vj]; linarith only [hlogeta]) 2
      have hdiv := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by linarith only [hA100] : 0 ≤ A)) (hgj j).le
      linarith only [hdiv, hLD]
    have hellpos : 1 ≤ ell j := by
      have hvj1 : 1 ≤ vj j := by dsimp only [vj]; linarith only [hlogm, hlgj, hlogeta]
      have hv2g : 1 ≤ vj j ^ 2 / gj j := (le_div_iff₀ (hgj j)).mpr
        (by linarith only [one_le_pow₀ (n := 2) hvj1, min_le_right (w j) 1])
      have h1 : (1 : ℝ) ≤ (ell j : ℝ) := by
        have hceil : A * (vj j ^ 2 / gj j) + etaLD ≤ (ell j : ℝ) := by
          rw [← mul_div_assoc]; exact Nat.le_ceil _
        have hmul : A ≤ A * (vj j ^ 2 / gj j) := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hv2g (by linarith only [hA100] : 0 ≤ A)
        linarith only [hA100, hLD, hceil, hmul]
      exact_mod_cast h1
    have hDle : ((m * ⌈A * (1 + Real.log (m : ℝ) + Real.log (1 / gj j)) ^ 2 / gj j⌉₊ ^ 2) ^
        (22 * ⌈A * (1 + Real.log (m : ℝ) + Real.log (1 / gj j)) ^ 2 / gj j⌉₊)) ≤ D j :=
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left m (Nat.pow_le_pow_left hellle 2)) _).trans
        (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (pow_pos hellpos 2))
          (Nat.mul_le_mul_left 22 hellle))
    refine ⟨j, (hD0.trans hDle).trans ((Nat.le_self_pow (by decide : 3 ≠ 0) (D j)).trans ?_)⟩
    simpa only [one_mul] using Nat.mul_le_mul_right (D j ^ 3) hrho
  have hrun : ∃ W : Submodule ℂ EM,
      Module.finrank ℂ W ≤ rho * D 0 ^ 3 ∧ Submodule.IsViable (F := EE) (3 / 200) W (T 0) := by
    apply Submodule.exists_isViable_finrank_le_of_dyadic_families T D rho
      hT hrho htarget (fun j ↦ (hcounts j).1) (fun j ↦ (hcounts j).2) hcap
    intro j
    have hf := hfamily etaLD hLD L q m p r 0 (w j) hq hqm hpr hrL (hw j) Φ h0 h1
    rw [show m * 2 ^ (0 : ℕ) = m by simp,
      show (1 / 200 : ℝ) / 2 ^ (4 * (0 : ℕ)) = 1 / 200 by norm_num] at hf
    obtain ⟨_hell, _hlogD, Fops, hF⟩ := hf
    obtain ⟨Tlo, Thi, Delta, _hle, hupper, hlower, hDelta, htrade, himprove⟩ :=
      hF (etaLD - 3 * w j) (by linarith only [hwcap j, hLD]) (by linarith only [hw j])
    have hupcut : etaLD - 3 * w j = etaLD - 6 * w (j + 1) := by rw [hhalf]; ring
    have hlocut : minEigenvalue hRaw + (etaLD - 3 * w j) - 3 * w j =
        minEigenvalue hRaw + (etaLD - 6 * w j) := by ring
    with_reducible_and_instances
      refine ⟨Fops, Tlo.map Tm.toLinearEquiv.toLinearMap, Thi.map Tm.toLinearEquiv.toLinearMap,
        Delta, ?_, ?_, hDelta.le, htrade, fun delta hdelta S hS ↦ (himprove S delta hS hdelta).2⟩
    · apply (Submodule.isCloseTo_map_iff Tm).mpr
      change Submodule.IsCloseTo (1 / 200) (G (etaLD - 6 * w (j + 1))) Thi
      rw [← hupcut]; exact hupper
    · apply (Submodule.isCloseTo_map_iff Tm).mpr
      simpa only [G, hlocut] using hlower
  obtain ⟨W, hdimNat, hW⟩ := hrun
  have hw0 : w 0 = b / 6 := by dsimp only [w]; norm_num
  have hlogD0 : Real.log (D 0 : ℝ) ≤
      22 * cA * ((A + 1) * vj 0 ^ 3 / g + etaLD * vj 0) := by
    have h := (hfamily etaLD hLD L q m p r 0 (w 0) hq hqm hpr hrL (hw 0) Φ h0 h1).2.1
    rw [show m * 2 ^ (0 : ℕ) = m by simp] at h
    simpa only [D, ell, vj, gj, g, hw0] using h
  have hg : 0 < g := lt_min (by positivity) zero_lt_one
  have hg1 : g ≤ 1 := min_le_right _ _
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).mpr hg1)
  have hlogeta : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
  have hu1 : 1 ≤ u := by dsimp only [u]; linarith only [hlogq, hlogg, hlogeta]
  have hv0eq : vj 0 = 1 + Real.log (m : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD) := by
    simp only [vj, gj, w, pow_zero, mul_one, g]
  have hv0le : vj 0 ≤ 102 * u := by
    rw [hv0eq]; dsimp only [u]; linarith only [hlogmup, hlogq, hlogg, hlogeta]
  have hv0nn : 0 ≤ vj 0 := by rw [hv0eq]; linarith only [hlogm, hlogg, hlogeta]
  have hD0pos : (0 : ℝ) < (D 0 : ℝ) := by
    have h1 := (hcounts 0).1
    by_contra h
    have h0 : D 0 = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast le_of_not_gt h)
    norm_num [h0] at h1
  have hbudget : Real.log ((D 0 : ℝ) ^ 3) ≤ K * (u ^ 3 / g + etaLD * u) := by
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    have hscaled := uniform_bandwidth_scaled_cubic_linear_le hA100 hLD hg hu1 hv0nn hv0le
    dsimp only [K]
    nlinarith only [hlogD0, hscaled, hcA]
  have hdimR : (Module.finrank ℂ W : ℝ) ≤ (rho : ℝ) * (D 0 : ℝ) ^ 3 := by exact_mod_cast hdimNat
  have hDexp : (D 0 : ℝ) ^ 3 ≤ Real.exp (K * (u ^ 3 / g + etaLD * u)) := by
    rw [← Real.exp_log (pow_pos hD0pos 3)]
    exact Real.exp_le_exp.mpr hbudget
  refine ⟨W, hdimR.trans (mul_le_mul_of_nonneg_left hDexp (Nat.cast_nonneg _)),
    hW.of_target_le (Submodule.map_mono (hG ?_))⟩
  have hinit : 6 * w 0 = b := by dsimp only [w]; ring
  rw [hinit]; linarith only [min_le_left v (etaLD / 2)]

/-- Bandwidth-uniform viable-subspace dimension bound in every positive local dimension.
One universal constant `K` precedes `etaLD > 0`, the chain, interactions, interval, and deficit.
Bandwidth-uniform version of ALVV, arXiv:1602.08828v2, Proposition `prop:albootstrap-ld`,
lines 1107–1128. -/
theorem exists_uniform_bandwidth_low_density_minimum_dimension :
    ∃ K : ℝ, 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q p r : ℕ) (v : ℝ) (hq : 0 < q), p ≤ r → r ≤ L → 0 < v →
      ∀ (Φ : ManyBody.BondInteraction L q),
      ∀ (h0 : ∀ j, 0 ≤ Φ.term j), (∀ j, Φ.term j ≤ 1) →
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun j _ ↦ h0 j)).isHermitian
      let J := interval L p r
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let EM := EuclideanSpace ℂ (J → Fin q)
      let EE := EuclideanSpace ℂ ({x // x ∉ J} → Fin q)
      let V := 1 + Real.log (q : ℝ) + Real.log (1 + 1 / v) + Real.log (1 + etaLD)
      ∃ W : Submodule ℂ EM,
        (Module.finrank ℂ W : ℝ) ≤ (Module.finrank ℂ (G etaLD) : ℝ) *
          Real.exp (K * ((1 + 1 / v) * V ^ 3 + etaLD * V)) ∧
        Submodule.IsViable (F := EE) (3 / 200) W
          ((G (etaLD - v)).map Tm.toLinearEquiv.toLinearMap) := by
  classical
  obtain ⟨Kc, hKc, hcapped⟩ := exists_uniform_bandwidth_low_density_minimum_dimension_capped
  refine ⟨1500 * Kc, by positivity, ?_⟩
  intro etaLD hLD L q p r v hq hpr hrL hv Φ h0 h1 config H hRaw
    J beta tau U Phi Tm G EM EE V
  let : Nonempty (Fin L → Fin q) := config
  by_cases hq2 : 2 ≤ q
  · by_cases hveta : v ≤ etaLD
    · obtain ⟨W, hWdim, hW⟩ := hcapped etaLD hLD L q p r v hq2 hpr hrL hv Φ h0 h1
      have hconv := (Real.uniform_bandwidth_capped_width_to_deficit hLD hv hveta hq2).2.2.2.2
      have hmul := mul_le_mul_of_nonneg_left hconv hKc.le
      rw [← mul_assoc, mul_comm Kc 1500] at hmul
      with_reducible_and_instances refine ⟨W, ?_, hW⟩
      convert hWdim.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul)
        (Nat.cast_nonneg _)) using 2
    · have hzero : G (etaLD - v) = ⊥ := by
        apply Submodule.span_eq_bot.mpr
        rintro _ ⟨i, hi, rfl⟩
        change hRaw.eigenvalues i ≤ minEigenvalue hRaw + (etaLD - v) at hi
        exact False.elim (by linarith only [hi, minEigenvalue_le hRaw i, lt_of_not_ge hveta])
      refine ⟨⊥, ?_, ?_⟩
      · simpa only [finrank_bot, Nat.cast_zero] using
          mul_nonneg (Nat.cast_nonneg (Module.finrank ℂ (G etaLD))) (Real.exp_pos _).le
      · rw [hzero, Submodule.map_bot]
        exact Submodule.isCloseTo_of_le (by norm_num) bot_le
  · have hq1 : q = 1 := by omega
    subst q
    have hGne : G etaLD ≠ ⊥ := by
      obtain ⟨i, hi⟩ := minEigenvalue_achieved hRaw
      exact hRaw.spectralSpanLE_ne_bot_of_mem_spectrum
        (by simpa only [hi] using hRaw.eigenvalues_mem_spectrum_real i) (by linarith only [hLD])
    have hrG : 1 ≤ Module.finrank ℂ (G etaLD) := Submodule.one_le_finrank_iff.mpr hGne
    have hEM : Module.finrank ℂ (⊤ : Submodule ℂ EM) = 1 := by simp [EM, finrank_top]
    have hVnn : 0 ≤ V := by
      have h1 : 0 ≤ Real.log (1 + 1 / v) := Real.log_nonneg (by linarith only [one_div_pos.mpr hv])
      have h2 : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
      simp only [V, Nat.cast_one, Real.log_one, add_zero]; linarith only [h1, h2]
    have hexp1 : (1 : ℝ) ≤ Real.exp (1500 * Kc * ((1 + 1 / v) * V ^ 3 + etaLD * V)) :=
      Real.one_le_exp (by positivity)
    refine ⟨⊤, ?_, Submodule.isViable_top (3 / 200) (by norm_num) _⟩
    rw [hEM, Nat.cast_one]
    have hrGR : (1 : ℝ) ≤ (Module.finrank ℂ (G etaLD) : ℝ) := by exact_mod_cast hrG
    nlinarith only [hrGR, hexp1]

end UniformMinimumDimension

section UniformRegionalEntropy

private lemma uniform_bandwidth_dyadic_nu_and_final (i : ℕ) :
    let nu : ℝ := (1 / 200 : ℝ) / 2 ^ (4 * i)
    nu ≤ 1 / 200 ∧
      2 * (1 / (8 * (2 : ℝ) ^ i) + nu) ≤ 1 / (2 : ℝ) ^ (i + 1) ∧
      (1 : ℝ) / 2 ^ (i + 1) < 1 := by
  intro nu
  have hx : (0 : ℝ) < 2 ^ i := pow_pos (by norm_num) i
  have hpow1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hnu : nu ≤ 1 / (200 * (2 : ℝ) ^ i) := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 200) hx
      (pow_le_pow_right₀ (by norm_num) (by omega : i ≤ 4 * i))
    have h2 : (1 / 200 : ℝ) / 2 ^ i = 1 / (200 * (2 : ℝ) ^ i) := by
      simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring
    dsimp only [nu]; linarith only [h1, h2]
  have hnuSmall : nu ≤ 1 / 200 :=
    hnu.trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [hpow1]))
  have hfinal : 2 * (1 / (8 * (2 : ℝ) ^ i) + nu) ≤ 1 / (2 : ℝ) ^ (i + 1) := by
    have h1 : 2 * (1 / (8 * (2 : ℝ) ^ i) + 1 / (200 * (2 : ℝ) ^ i)) =
        (13 / 50 : ℝ) * ((2 : ℝ) ^ i)⁻¹ := by
      simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring
    have h2 : (13 / 50 : ℝ) * ((2 : ℝ) ^ i)⁻¹ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ i)⁻¹ :=
      mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr hx.le)
    have h3 : (1 / 2 : ℝ) * ((2 : ℝ) ^ i)⁻¹ = 1 / (2 : ℝ) ^ (i + 1) := by
      rw [pow_succ]; simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring
    linarith only [hnu, h1, h2, h3]
  have hlt : (1 : ℝ) / 2 ^ (i + 1) < 1 :=
    (div_lt_one (by positivity)).mpr (by rw [pow_succ]; nlinarith only [hpow1])
  exact ⟨hnuSmall, hfinal, hlt⟩

private lemma uniform_bandwidth_dyadic_viability_step
    {EM EE : Type*} [NormedAddCommGroup EM] [InnerProductSpace ℂ EM] [FiniteDimensional ℂ EM]
    [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
    {i D : ℕ} {Delta : ℝ}
    {S : Submodule ℂ EM} {Tup Tlo Thi Ttarget : Submodule ℂ (EM ⊗[ℂ] EE)}
    {Fops : Fin (D ^ 2) → EM →L[ℂ] EM}
    (htwoD : 2 ^ i ≤ D)
    (hS : Submodule.IsViable (F := EE) (3 / 200) S Tup)
    (hupper : Submodule.IsCloseTo ((1 / 200 : ℝ) / 2 ^ (4 * i)) Tup Thi)
    (hlower : Submodule.IsCloseTo ((1 / 200 : ℝ) / 2 ^ (4 * i)) Tlo Ttarget)
    (hbudget : (D : ℝ) ^ 12 * Delta ≤ 1 / 100000)
    (himprove : ∀ (S : Submodule ℂ EM) (delta : ℝ),
      Submodule.IsViable (F := EE) delta S Thi → delta < 1 →
      let grow := ⨆ j : Fin (D ^ 2), S.map (Fops j).toLinearMap
      Module.finrank ℂ grow ≤ D ^ 2 * Module.finrank ℂ S ∧
        Submodule.IsViable (F := EE) (Delta / (1 - delta) ^ 2) grow Tlo) :
    let grow := ⨆ j : Fin (D ^ 2), S.map (Fops j).toLinearMap
    Module.finrank ℂ grow ≤ D ^ 2 * Module.finrank ℂ S ∧
      Submodule.IsViable (F := EE) (1 / (2 : ℝ) ^ (i + 1)) grow Ttarget := by
  obtain ⟨hnuSmall, hfinal, _⟩ := uniform_bandwidth_dyadic_nu_and_final i
  have hsum1 : 2 * ((3 / 200 : ℝ) + (1 / 200 : ℝ) / 2 ^ (4 * i)) ≤ 1 / 25 := by
    linarith only [hnuSmall]
  have hstart : Submodule.IsViable (F := EE) (1 / 25) S Thi :=
    (Submodule.IsCloseTo.trans hS hupper (by norm_num)).of_le hsum1
  obtain ⟨hdim, hrawV⟩ := himprove S (1 / 25) hstart (by norm_num)
  have hshrink : Delta / (1 - (1 / 25 : ℝ)) ^ 2 ≤ 1 / (8 * (2 : ℝ) ^ i) := by
    have hb' : (D : ℝ) ^ 12 * Delta ≤ 0.00001 := by
      simpa only [show (0.00001 : ℝ) = 1 / 100000 by norm_num] using hbudget
    simpa only [Nat.cast_pow, Nat.cast_ofNat, show (0.04 : ℝ) = 1 / 25 by norm_num] using
      Submodule.improving_error_le_inverse_scale (2 ^ i) D Delta
        (Nat.one_le_pow i 2 (by decide)) htwoD hb'
  exact ⟨hdim,
    (Submodule.IsCloseTo.trans (hrawV.of_le hshrink) hlower (by positivity)).of_le hfinal⟩

/-- Halving the buffer changes the capped width by a factor of two at most, so a dimension bound at
the halved buffer controls the logarithm at the original one. Numerical step of ALVV,
arXiv:1602.08828v2, Theorem `thm:al-ld`, lines 1096–1105. -/
lemma uniform_bandwidth_initial_log_dim_le
    {Kc etaLD b rW0 rG : ℝ} {q : ℕ}
    (hKc : 0 < Kc) (hLD : 0 < etaLD) (hb : 0 < b) (hbcap : b ≤ etaLD / 2)
    (hq : 1 ≤ q) (hrW0 : 0 < rW0) (hrG : 0 < rG) :
    let g := min (b / 6) 1
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
    let g' := min (min (b / 2) (etaLD / 2) / 6) 1
    let u' := 1 + Real.log (q : ℝ) + Real.log (1 / g') + Real.log (1 + etaLD)
    rW0 ≤ rG * Real.exp (Kc * (u' ^ 3 / g' + etaLD * u')) →
    Real.log rW0 ≤ Real.log rG + 16 * Kc * (u ^ 3 / g + etaLD * u) := by
  intro g u g' u' hWdim
  have hg : 0 < g := lt_min (by positivity) zero_lt_one
  have hg1 : g ≤ 1 := min_le_right _ _
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).mpr hg1)
  have hlogeta : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
  have hu1 : 1 ≤ u := by dsimp only [u]; linarith only [hlogq, hlogg, hlogeta]
  have hminb2 : min (b / 2) (etaLD / 2) = b / 2 := min_eq_left (by linarith only [hbcap, hb])
  have hg'eq : g' = min (b / 12) 1 := by
    dsimp only [g']; rw [hminb2, show b / 2 / 6 = b / 12 by ring]
  have hg'pos : 0 < g' := by rw [hg'eq]; exact lt_min (by positivity) zero_lt_one
  have hg'ge : g / 2 ≤ g' := by
    rw [hg'eq]; dsimp only [g]
    rcases le_total (b / 12) 1 with h12 | h12
    · rw [min_eq_left h12]; linarith only [min_le_left (b / 6) (1 : ℝ)]
    · rw [min_eq_right h12]; linarith only [min_le_right (b / 6) (1 : ℝ)]
  have hinvg' : 1 / g' ≤ 2 / g := (div_le_div_iff₀ hg'pos hg).mpr (by linarith only [hg'ge])
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hu'le : u' ≤ 2 * u := by
    have hl := Real.log_le_log (by positivity : 0 < 1 / g') hinvg'
    rw [show (2 : ℝ) / g = 2 * (1 / g) by ring, Real.log_mul (by norm_num) (by positivity)] at hl
    dsimp only [u', u]; linarith only [hl, hlog2, hlogq, hlogg, hlogeta]
  have h := Real.log_le_log hrW0 hWdim
  rw [Real.log_mul hrG.ne' (Real.exp_ne_zero _), Real.log_exp] at h
  have hu'nn : 0 ≤ u' := by
    have hlg' : 0 ≤ Real.log (1 / g') :=
      Real.log_nonneg ((one_le_div hg'pos).mpr (by rw [hg'eq]; exact min_le_right _ _))
    dsimp only [u']; linarith only [hlogq, hlg', hlogeta]
  have hterm1 : u' ^ 3 / g' ≤ 16 * (u ^ 3 / g) := by
    have h1 := mul_le_mul (pow_le_pow_left₀ hu'nn hu'le 3) hinvg' (by positivity) (by positivity)
    have h2 : u' ^ 3 / g' = u' ^ 3 * (1 / g') := div_eq_mul_one_div _ _
    have h3 : (2 * u) ^ 3 * (2 / g) = 16 * (u ^ 3 / g) := by simp only [div_eq_mul_inv]; ring
    linarith only [h1, h2, h3]
  have hterm2 : etaLD * u' ≤ 16 * (etaLD * u) := by
    have hmul := mul_le_mul_of_nonneg_left hu'le hLD.le
    nlinarith only [hmul, mul_nonneg hLD.le (zero_le_one.trans hu1)]
  linarith only [hKc, h, hterm1, hterm2, mul_nonneg (sub_nonneg.2 hterm1) hKc.le,
    mul_nonneg (sub_nonneg.2 hterm2) hKc.le]

private lemma uniform_bandwidth_log_count_le_Keff_cube
    {A cA etaLD g D : ℝ} {m i : ℕ}
    (hA100 : 100 ≤ A) (hcA : 0 < cA) (hLD : 0 < etaLD) (hg : 0 < g) (hg1 : g ≤ 1)
    (hm : 2 ≤ m) (hlogm : 100 ≤ Real.log (m : ℝ)) :
    let um := 1 + Real.log (m : ℝ) + Real.log (1 / g)
    let vm := um + Real.log (1 + etaLD)
    let ui := 1 + Real.log ((m * 2 ^ i : ℕ) : ℝ) + Real.log (1 / g)
    let vi := ui + Real.log (1 + etaLD)
    Real.log D ≤ 22 * cA * ((A + 1) * vi ^ 3 / g + etaLD * vi) →
    Real.log D ≤ (22 * cA * ((A + 1) * vm ^ 3 / g + etaLD * vm) / um ^ 3) * ui ^ 3 := by
  intro um vm ui vi hraw
  have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).mpr hg1)
  have hlogeta : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
  have hum1 : 1 ≤ um := by dsimp only [um]; linarith only [hlogm, hlogg]
  have humpos : 0 < um := zero_lt_one.trans_le hum1
  have hui_ge : um ≤ ui := by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hpow : (m : ℝ) ≤ ((m * 2 ^ i : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right m (pow_pos (by decide) i)
    have hl := Real.log_le_log hmpos hpow
    dsimp only [um, ui]; linarith only [hl]
  have huipos : 0 < ui := humpos.trans_le hui_ge
  have hvile : vi * um ≤ vm * ui := by dsimp only [vi, vm]; nlinarith only [hlogeta, hui_ge]
  have hvi_ratio : vi ≤ (vm / um) * ui := by
    rw [div_mul_eq_mul_div, le_div_iff₀ humpos]; linarith only [hvile]
  have hvinn : 0 ≤ vi := by dsimp only [vi]; linarith only [huipos, hlogeta]
  have hvm0 : 0 ≤ vm / um := by dsimp only [vm]; positivity
  clear_value um vm ui vi
  have hcube : vi ^ 3 ≤ (vm ^ 3 / um ^ 3) * ui ^ 3 := by
    have hp := pow_le_pow_left₀ hvinn hvi_ratio 3
    have hrew : ((vm / um) * ui) ^ 3 = (vm ^ 3 / um ^ 3) * ui ^ 3 := by rw [mul_pow, div_pow]
    linarith only [hp, hrew]
  have hlin : vi ≤ (vm / um ^ 3) * ui ^ 3 := by
    have hsq : um ^ 2 ≤ ui ^ 2 := pow_le_pow_left₀ humpos.le hui_ge 2
    have h1 : ui ≤ ui ^ 3 / um ^ 2 :=
      (le_div_iff₀ (pow_pos humpos 2)).mpr (by nlinarith only [hsq, huipos])
    have hm1 := mul_le_mul_of_nonneg_left h1 hvm0
    have hrew : (vm / um) * (ui ^ 3 / um ^ 2) = (vm / um ^ 3) * ui ^ 3 := by
      rw [div_mul_div_comm, ← pow_succ', div_mul_eq_mul_div]
    linarith only [hvi_ratio, hm1, hrew]
  have hsum : (A + 1) * vi ^ 3 / g + etaLD * vi ≤
      ((A + 1) * vm ^ 3 / g + etaLD * vm) / um ^ 3 * ui ^ 3 := by
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcube (by linarith only [hA100] : 0 ≤ A + 1)) hg.le
    have h2 := mul_le_mul_of_nonneg_left hlin hLD.le
    have hrew : (A + 1) * ((vm ^ 3 / um ^ 3) * ui ^ 3) / g + etaLD * ((vm / um ^ 3) * ui ^ 3) =
        ((A + 1) * vm ^ 3 / g + etaLD * vm) / um ^ 3 * ui ^ 3 := by
      simp only [div_eq_mul_inv]; ring
    linarith only [h1, h2, hrew]
  have hstep := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 22 * cA)
  rw [← mul_assoc, ← mul_div_assoc (22 * cA)] at hstep
  exact hraw.trans hstep

private lemma uniform_bandwidth_entropy_combine_capped
    {A Kc cA etaLD v um S rW0 rG : ℝ} {q : ℕ}
    (hA100 : 100 ≤ A) (hKc : 0 < Kc) (hcA : 0 < cA) (hLD : 0 < etaLD)
    (hv : 0 < v) (hveta : v ≤ etaLD) (hq2 : 2 ≤ q) (hum1 : 1 ≤ um) :
    let b := min v (etaLD / 2)
    let g := min (b / 6) 1
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
    let vm := um + Real.log (1 + etaLD)
    let Kcap : ℝ := 16 * Kc + 14872 * cA * (A + 1) * 102 ^ 3 + 54
    let V := 1 + Real.log (q : ℝ) + Real.log (1 + 1 / v) + Real.log (1 + etaLD)
    vm ≤ 102 * u →
    Real.log rW0 ≤ Real.log rG + 16 * Kc * (u ^ 3 / g + etaLD * u) →
    S ≤ Real.log rW0 +
      676 * (22 * cA * ((A + 1) * vm ^ 3 / g + etaLD * vm) / um ^ 3) * um ^ 3 +
      54 * Real.log 2 →
    S ≤ Real.log rG + 1500 * Kcap * ((1 + 1 / v) * V ^ 3 + etaLD * V) := by
  intro b g u vm Kcap V hvmle hlogW0 hraw
  have hbpos : 0 < b := lt_min hv (by positivity)
  have hgpos : 0 < g := lt_min (by positivity) zero_lt_one
  have hg1 : g ≤ 1 := min_le_right _ _
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hgpos).mpr hg1)
  have hlogeta : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
  have hu1 : 1 ≤ u := by dsimp only [u]; linarith only [hlogq, hlogg, hlogeta]
  have hvmnn : 0 ≤ vm := by dsimp only [vm]; linarith only [hum1, hlogeta]
  have humpos : 0 < um := zero_lt_one.trans_le hum1
  have hcancel : 676 * (22 * cA * ((A + 1) * vm ^ 3 / g + etaLD * vm) / um ^ 3) * um ^ 3 =
      14872 * cA * ((A + 1) * vm ^ 3 / g + etaLD * vm) := by
    rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 3 humpos.ne')]; ring
  have hvmterm := uniform_bandwidth_scaled_cubic_linear_le hA100 hLD hgpos hu1 hvmnn hvmle
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h54 : 54 * Real.log 2 ≤ 54 * (u ^ 3 / g + etaLD * u) := by
    have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
    have h1 : 1 ≤ u ^ 3 / g := (le_div_iff₀ hgpos).mpr (by linarith only [hu3, hg1])
    have h2 : 0 ≤ etaLD * u := mul_nonneg hLD.le (zero_le_one.trans hu1)
    linarith only [hlog2, h1, h2]
  have hcA14872 : 0 ≤ 14872 * cA := by positivity
  have hmul := mul_le_mul_of_nonneg_left hvmterm hcA14872
  have hKcap : 0 < Kcap := by dsimp only [Kcap]; positivity
  have hconv := (Real.uniform_bandwidth_capped_width_to_deficit hLD hv hveta hq2).2.2.2.2
  have hfinal := mul_le_mul_of_nonneg_left hconv hKcap.le
  dsimp only [Kcap] at hfinal ⊢
  linarith only [hraw, hcancel, hlogW0, hmul, h54, hfinal]

/-- The entropy estimate behind the regional entropy laws, for an arbitrary probability vector
on the coordinates of the interval `J`: if every subspace that is viable for the inner band
`G (etaLD - v)` controls the tail of the vector beyond its dimension, the entropy of the vector
is bounded with coefficient one on `log dim G (etaLD)`. Pure and mixed states enter only through
their regional spectra. Bandwidth-uniform version of the entropy conclusion of ALVV,
arXiv:1602.08828v2, Theorem `thm:al-ld`, lines 1096–1105. -/
theorem exists_uniform_bandwidth_low_density_probability_entropy :
    ∃ K : ℝ, 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q p r : ℕ) (v : ℝ) (hq : 2 ≤ q), p ≤ r → r ≤ L → 0 < v → v ≤ etaLD →
      ∀ (Φ : ManyBody.BondInteraction L q),
      ∀ (h0 : ∀ j, 0 ≤ Φ.term j), (∀ j, Φ.term j ≤ 1) →
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, two_pos.trans_le hq⟩⟩
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun j _ ↦ h0 j)).isHermitian
      let J := interval L p r
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let V := 1 + Real.log (q : ℝ) + Real.log (1 + 1 / v) + Real.log (1 + etaLD)
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      let EE := EuclideanSpace ℂ ({x // x ∉ J} → Fin q)
      G (etaLD - v) ≠ ⊥ →
      ∀ probability : Fin (Fintype.card (J → Fin q)) → ℝ,
        (∀ a, 0 ≤ probability a) → ∑ a, probability a = 1 →
        (∀ (delta : ℝ) (S : Submodule ℂ (EuclideanSpace ℂ (J → Fin q))) (R : ℕ), delta < 1 →
          Module.finrank ℂ S ≤ R →
          Submodule.IsViable (F := EE) delta S
            ((G (etaLD - v)).map Tm.toLinearEquiv.toLinearMap) →
          (∑ a ∈ Finset.univ.filter (fun a : Fin (Fintype.card (J → Fin q)) ↦ R ≤ a.val),
            probability a) ≤ delta) →
        Entropy.probabilityEntropy probability ≤ Real.log (Module.finrank ℂ (G etaLD) : ℝ) +
          K * ((1 + 1 / v) * V ^ 3 + etaLD * V) := by
  classical
  obtain ⟨Kc, hKc, hcapped⟩ := exists_uniform_bandwidth_low_density_minimum_dimension_capped
  with_reducible_and_instances
    obtain ⟨A, hA100, hfamily⟩ := exists_uniform_bandwidth_regional_low_density_family
  let cA : ℝ := 6 + 2 * Real.log (A + 2)
  have hcA : 0 < cA := by
    have hl : 0 ≤ Real.log (A + 2) := Real.log_nonneg (by linarith only [hA100])
    dsimp only [cA]; linarith only [hl]
  let Kcap : ℝ := 16 * Kc + 14872 * cA * (A + 1) * 102 ^ 3 + 54
  have hKcap : 0 < Kcap := by dsimp only [Kcap]; positivity
  refine ⟨1500 * Kcap, by positivity, ?_⟩
  intro etaLD hLD L q p r v hq2 hpr hrL hv hveta Φ h0 h1 config H hRaw J G V beta tau U Phi Tm EE
    hinner probability hp hsum htailOfViable
  let : Nonempty (Fin L → Fin q) := config
  let b := min v (etaLD / 2)
  let g := min (b / 6) 1
  let m := q * ⌈Real.exp 100⌉₊
  let u := 1 + Real.log (q : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
  have hb : 0 < b := lt_min hv (by positivity)
  have hbv : b ≤ v := min_le_left _ _
  have hbcap : b ≤ etaLD / 2 := min_le_right _ _
  have hw : 0 < b / 6 := by positivity
  have hg : 0 < g := lt_min hw zero_lt_one
  have hg1 : g ≤ 1 := min_le_right _ _
  have hG {a c : ℝ} (hac : a ≤ c) : G a ≤ G c :=
    Submodule.spectralSpanLE_mono_cutoff hRaw.eigenvectorBasis hRaw.eigenvalues
      (by linarith only [hac])
  have hb2pos : 0 < b / 2 := by positivity
  obtain ⟨W0, hWdim, hW0⟩ := hcapped etaLD hLD L q p r (b / 2) hq2 hpr hrL hb2pos Φ h0 h1
  have hupperne : (G (etaLD - b / 2)).map Tm.toLinearEquiv.toLinearMap ≠ ⊥ := fun h ↦
    hinner (eq_bot_iff.mpr ((hG (by linarith only [hbv, hb])).trans
      ((Submodule.map_eq_bot_iff (e := Tm.toLinearEquiv)).mp h).le))
  with_reducible_and_instances
    have hr0 : 1 ≤ Module.finrank ℂ W0 := Submodule.one_le_finrank_iff.mpr
      (Submodule.isViable_ne_bot_of_target_ne_bot hW0 (by norm_num) hupperne)
  have hGne : G etaLD ≠ ⊥ := fun h ↦
    hinner (eq_bot_iff.mpr ((hG (by linarith only [hv])).trans h.le))
  have hr0R : (0 : ℝ) < Module.finrank ℂ W0 := Nat.cast_pos.mpr (by omega)
  have hrR : (0 : ℝ) < Module.finrank ℂ (G etaLD) := by
    exact_mod_cast (Submodule.one_le_finrank_iff.mpr hGne)
  have hlogW0 := uniform_bandwidth_initial_log_dim_le (q := q) hKc hLD hb hbcap (by omega)
    hr0R hrR (by convert hWdim using 2)
  obtain ⟨hqm, hm, hlogm, hlogmup⟩ := Real.regularized_filter_count_base_bounds q hq2
  let ellD : ℕ → ℕ := fun i ↦
    ⌈A * (1 + Real.log ((m * 2 ^ i : ℕ) : ℝ) + Real.log (1 / g) +
      Real.log (1 + etaLD)) ^ 2 / g + etaLD⌉₊
  let D : ℕ → ℕ := fun i ↦ ((m * 2 ^ i) * ellD i ^ 2) ^ (22 * ellD i)
  let um := 1 + Real.log (m : ℝ) + Real.log (1 / g)
  let vm := um + Real.log (1 + etaLD)
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).mpr hg1)
  have hlogeta : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
  have hum1 : 1 ≤ um := by dsimp only [um]; linarith only [hlogm, hlogg]
  have hvmle : vm ≤ 102 * u := by
    dsimp only [vm, um, u]; linarith only [hlogmup, hlogq, hlogg, hlogeta]
  let Keff : ℝ := 22 * cA * ((A + 1) * vm ^ 3 / g + etaLD * vm) / um ^ 3
  have hKeff : 0 ≤ Keff := by
    have hvm0 : 0 ≤ vm := by dsimp only [vm]; linarith only [hum1, hlogeta]
    dsimp only [Keff]; positivity
  have hcounts (i : ℕ) : 1 ≤ D i ∧ 2 ^ i ≤ D i ∧ Real.log (D i : ℝ) ≤
      Keff * (1 + Real.log ((m * 2 ^ i : ℕ) : ℝ) + Real.log (1 / g)) ^ 3 := by
    obtain ⟨hell, hlog, _⟩ :=
      hfamily etaLD hLD L q m p r i (b / 6) hq2 hqm hpr hrL hw Φ h0 h1
    have hell1 : 1 ≤ ellD i := (by decide : 1 ≤ 21).trans hell
    have h1 : 2 ^ i ≤ m * 2 ^ i := by
      simpa only [mul_comm] using Nat.le_mul_of_pos_right (2 ^ i) (by omega : 0 < m)
    have htwoD : 2 ^ i ≤ D i := (h1.trans (Nat.le_mul_of_pos_right _ (pow_pos hell1 2))).trans
      (Nat.le_self_pow (by omega : 22 * ellD i ≠ 0) _)
    exact ⟨(Nat.one_le_pow i 2 (by decide)).trans htwoD, htwoD,
      uniform_bandwidth_log_count_le_Keff_cube hA100 hcA hLD hg hg1 hm hlogm hlog⟩
  have htail (i : ℕ) (_hi : i < Fintype.card (J → Fin q)) :
      (∑ a ∈ Finset.univ.filter (fun a : Fin (Fintype.card (J → Fin q)) ↦
        Module.finrank ℂ W0 * D 0 ^ 24 * D i ^ 2 ≤ a.val), probability a) ≤
          1 / (2 : ℝ) ^ (i + 1) := by
    obtain ⟨_hell, _hlog, Fops, hF⟩ :=
      hfamily etaLD hLD L q m p r i (b / 6) hq2 hqm hpr hrL hw Φ h0 h1
    have hbuffer : 3 * (b / 6) ≤ etaLD - b / 2 := by linarith only [hbcap, hb]
    have hsub : etaLD - b / 2 ≤ etaLD := by linarith only [hb]
    obtain ⟨Tlo, Thi, Delta, _hle, hupper, hlower, _hDelta, hbudget, himprove⟩ :=
      hF (etaLD - b / 2) hbuffer hsub
    have hupperMap := (Submodule.isCloseTo_map_iff Tm).mpr hupper
    have hshift : minEigenvalue hRaw + (etaLD - b / 2) - 3 * (b / 6) =
        minEigenvalue hRaw + (etaLD - b) := by ring
    have hlowerMap : Submodule.IsCloseTo ((1 / 200 : ℝ) / 2 ^ (4 * i))
        (Tlo.map Tm.toLinearEquiv.toLinearMap)
        ((G (etaLD - b)).map Tm.toLinearEquiv.toLinearMap) :=
      (Submodule.isCloseTo_map_iff Tm).mpr (by simpa only [G, hshift] using hlower)
    with_reducible_and_instances
      obtain ⟨hdim, hVb⟩ := uniform_bandwidth_dyadic_viability_step (hcounts i).2.1
        hW0 hupperMap hlowerMap hbudget himprove
    have hle : etaLD - v ≤ etaLD - b := by linarith only [hbv]
    have hVinner := hVb.of_target_le (Submodule.map_mono (hG hle))
    have hdim' : Module.finrank ℂ ↥(⨆ j : Fin (D i ^ 2), W0.map (Fops j).toLinearMap) ≤
        Module.finrank ℂ W0 * D 0 ^ 24 * D i ^ 2 := by
      have hp24 : 1 ≤ D 0 ^ 24 := Nat.one_le_pow 24 (D 0) (hcounts 0).1
      have hstep : Module.finrank ℂ W0 ≤ Module.finrank ℂ W0 * D 0 ^ 24 := by
        simpa only [mul_one] using Nat.mul_le_mul_left (Module.finrank ℂ W0) hp24
      exact (hdim.trans_eq (Nat.mul_comm _ _)).trans (Nat.mul_le_mul_right (D i ^ 2) hstep)
    exact htailOfViable _ _ _ (uniform_bandwidth_dyadic_nu_and_final i).2.2 hdim' hVinner
  have hraw := Entropy.probabilityEntropy_le_of_logarithmic_rank_tail_bounds
    m (Module.finrank ℂ W0) g Keff D hm hr0 hg hg1 hKeff
    (fun i ↦ (hcounts i).1) (fun i ↦ (hcounts i).2.2) probability hp hsum htail
  exact uniform_bandwidth_entropy_combine_capped hA100 hKc hcA hLD hv hveta hq2 hum1
    hvmle hlogW0 hraw

/-- Bandwidth-uniform regional entropy area law in every positive local dimension.
One universal constant `K`, quantified before `etaLD > 0`, controls the entropy of every unit
vector in `G (etaLD - v)` on every prescribed interval `J`, with coefficient exactly one on
`log dim G (etaLD)`. Bandwidth-uniform version of the entropy conclusion of ALVV,
arXiv:1602.08828v2, Theorem `thm:al-ld`, lines 1096–1105. -/
theorem exists_uniform_bandwidth_low_density_regional_entropy :
    ∃ K : ℝ, 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q p r : ℕ) (v : ℝ) (hq : 0 < q), p ≤ r → r ≤ L → 0 < v →
      ∀ (Φ : ManyBody.BondInteraction L q),
      ∀ (h0 : ∀ j, 0 ≤ Φ.term j), (∀ j, Φ.term j ≤ 1) →
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun j _ ↦ h0 j)).isHermitian
      let J := interval L p r
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let V := 1 + Real.log (q : ℝ) + Real.log (1 + 1 / v) + Real.log (1 + etaLD)
      ∀ ψ : EuclideanSpace ℂ (Fin L → Fin q), ψ ∈ G (etaLD - v) → ‖ψ‖ = 1 →
        ManyBody.regionEntropy ψ J ≤ Real.log (Module.finrank ℂ (G etaLD) : ℝ) +
          K * ((1 + 1 / v) * V ^ 3 + etaLD * V) := by
  obtain ⟨K, hK, hbound⟩ := exists_uniform_bandwidth_low_density_probability_entropy
  refine ⟨K, hK, ?_⟩
  intro etaLD hLD L q p r v hq hpr hrL hv Φ h0 h1 config H hRaw J G V ψ hψG hψ
  let : Nonempty (Fin L → Fin q) := config
  by_cases hq2 : 2 ≤ q
  · by_cases hveta : v ≤ etaLD
    · let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      obtain ⟨hp, hsum, hentropy, htailOfViable⟩ :=
        Submodule.unit_cut_spectral_probability Tm (G (etaLD - v)) ψ hψG hψ
      have hactual := (Submodule.actualRegionSplit_marginal_and_entropy
        (n := fun _ : Fin L ↦ q) J ψ).2
      rw [← hactual, hentropy]
      exact hbound etaLD hLD L q p r v hq2 hpr hrL hv hveta Φ h0 h1
        ((Submodule.ne_bot_iff _).mpr ⟨ψ, hψG, fun hz ↦ by
          rw [hz, norm_zero] at hψ; norm_num at hψ⟩) _ hp hsum htailOfViable
    · have hzero : G (etaLD - v) = ⊥ := by
        apply Submodule.span_eq_bot.mpr
        rintro _ ⟨i, hi, rfl⟩
        change hRaw.eigenvalues i ≤ minEigenvalue hRaw + (etaLD - v) at hi
        exact False.elim (by linarith only [hi, minEigenvalue_le hRaw i, lt_of_not_ge hveta])
      have hz : ψ = 0 := by simpa only [hzero, Submodule.mem_bot] using hψG
      rw [hz, norm_zero] at hψ; norm_num at hψ
  · have hq1 : q = 1 := by omega
    subst q
    have hzero : ManyBody.regionEntropy ψ J ≤ 0 := by
      simpa only [Nat.cast_one, Real.log_one, mul_zero] using
        ManyBody.regionEntropy_le_card_mul_log hψ J
    have hVnn : 0 ≤ V := by
      have h1 : 0 ≤ Real.log (1 + 1 / v) := Real.log_nonneg (by linarith only [one_div_pos.mpr hv])
      have h2 : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
      simp only [V, Nat.cast_one, Real.log_one, add_zero]; linarith only [h1, h2]
    exact hzero.trans (add_nonneg (Real.log_natCast_nonneg _) (by positivity))

end UniformRegionalEntropy

end TNLean.MPS.AreaLaw
