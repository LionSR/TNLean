/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLDTreeParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.LDPrintedNodeTree

/-!
# Bandwidth-uniform sampled merge tree and high-probability Ritz output

This module lifts the universal bandwidth-free constants `(A, K)` (`100 ≤ A`, `0 < K`, chosen
before `etaLD > 0`) from `UniformBandwidthLDTreeParameters` into both the canonical (`D⁶ s³`)
and single-base printed-node (`count = D^c s ≤ D s²`) sampled merge trees, root refinement, and
high-probability (`β = 1 / L²`, `μ(Good) > 1 - 1 / L`) orthonormal open-MPS Ritz outputs for ALVV,
arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`, lines 1869–1878).

Specifically, one universal pair `(A, K)` preceding `etaLD > 0` governs:
- the additive-bandwidth tree window scale `ell = ⌈A * v² / g + etaLD⌉₊`
  (`v = 1 + log (4 m) + log (1 / g) + log (1 + etaLD)`) and operator count `D` (`(4 m ℓ²)^{22 ℓ}`
  in the canonical tree, `(4 m ℓ²)^{44 ℓ}` in the single-base `D s²`-bounded tree);
- the explicit uniform tree reference bond `Dref = rG² · ⌊exp Etree⌋`
  (`log Dref ≤ 2 log rG + Etree`);
- the Borel viability event `Good` (`μ(Goodᶜ) ≤ (L - 1) β`, `μ(Good) ≥ 1 - (L - 1) β`, and
  `μ.real Good > 1 - 1 / L` at `β = 1 / L²` for `L ≥ 2`);
- sample-independent refined bond bounds `Bout` and per-sample literal root refinement and
  orthonormal open-MPS Ritz extraction (`HasUniformLDRefinedRitzOutput`) for both the exact-margin
  buffer `w = μ / (3 (⌈log₂ L⌉ + 1))` (`dim G(η_LD - μ)` states of energy `≤ E₀ + η_LD - μ + δ`)
  and the source buffer `w = μ / (3 log L)` (`dim G(x)` states of energy `≤ E₀ + η_LD - μ + δ`).

**Local fix (state count and sampling):** `r = dim G(η_LD)` is false-source
(`exists_chain_no_orthonormal_full_window_energy_le`); exact-margin extraction gives
`dim G(η_LD - μ)` states (line 1880). `β` and `s` parametrize sampling; `β = 1 / L²` gives
`> 1 - 1 / L`.

**Scope restriction (modified tree, extra buffer level, running time):** the tree retains full
leaves (`≤ 4 ℓ`), one final collective trim per long node, `q ≥ 2`, the extra buffer level
`3 w (⌈log₂ L⌉ + 2) ≤ η_LD` (or `+ 1` without root refinement), and asserts no running-time bound
or identification with the printed `Generate` procedure; the fixed-bandwidth dependence of the
leading constants is eliminated here. See `docs/paper-gaps/alvv16_low_energy_family_scope.tex` and
`docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

open ManyBody (interval)
open MeasureTheory
open scoped MatrixOrder ENNReal

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw Matrix

section TreeHelpers

private theorem spectralSpanLE_ne_bot_nonneg {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    Submodule.spectralSpanLE hA.eigenvectorBasis hA.eigenvalues (minEigenvalue hA + c) ≠ ⊥ := by
  obtain ⟨i, hi⟩ := minEigenvalue_achieved hA
  exact hA.spectralSpanLE_ne_bot_of_mem_spectrum
    (by simpa only [hi] using hA.eigenvalues_mem_spectrum_real i) (by linarith only [hc])

private theorem clog_half_lt {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 (n / 2) + 1 ≤ Nat.clog 2 n ∧ Nat.clog 2 (n - n / 2) + 1 ≤ Nat.clog 2 n := by
  have hrec := Nat.clog_of_two_le (by norm_num : 1 < 2) hn
  exact ⟨by rw [hrec]; exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1,
    by rw [hrec, show n - n / 2 = (n + 2 - 1) / 2 by omega]⟩

private theorem sampling_failure_mono {Q s a b : ℕ} (hab : a ≤ b) :
    (if Q ≤ s then (0 : ℝ) else
      (1 + 2 / Real.sqrt ((1 - (1 / 4 : ℝ)) * (s : ℝ) / (8 * (Q : ℝ)))) ^ (2 * a) *
        (Q : ℝ) * Real.exp (-(s / 16 : ℝ))) ≤
    (if Q ≤ s then (0 : ℝ) else
      (1 + 2 / Real.sqrt ((1 - (1 / 4 : ℝ)) * (s : ℝ) / (8 * (Q : ℝ)))) ^ (2 * b) *
        (Q : ℝ) * Real.exp (-(s / 16 : ℝ))) := by
  split_ifs
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (le_add_of_nonneg_right (by positivity)) (by omega)) (Nat.cast_nonneg _)) (Real.exp_pos _).le

private theorem tree_xi_le_one {L Dref : ℕ} (hDref : 1 ≤ Dref) :
    1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1)) ≤ 1 := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hprod := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hDref : (1 : ℝ) ≤ Dref) (Real.one_le_sqrt.mpr hL1)
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hprod])

private theorem tree_level_window_bounds {etaLD w : ℝ} {Klev L : ℕ} (hw : 0 < w)
    (hdepth : 3 * w * ((Nat.clog 2 L : ℝ) + 1) ≤ etaLD) (hKL : Klev + 1 ≤ Nat.clog 2 L) :
    6 * w ≤ etaLD - 3 * w * Klev ∧ etaLD - 3 * w * Klev ≤ etaLD := by
  have h1 : 3 * w * ((Klev : ℝ) + 1) ≤ 3 * w * (Nat.clog 2 L : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hKL) (by positivity)
  have h2 : 0 ≤ 3 * w * (Klev : ℝ) := by positivity
  exact ⟨by linarith only [hdepth, h1, hw], by linarith only [h2]⟩

private theorem tree_root_window_bounds {etaLD w : ℝ} {L : ℕ} (hw : 0 < w)
    (hdepth2 : 3 * w * ((Nat.clog 2 L : ℝ) + 2) ≤ etaLD) :
    6 * w ≤ etaLD - 3 * w * Nat.clog 2 L ∧ etaLD - 3 * w * Nat.clog 2 L ≤ etaLD := by
  have h0 : 0 ≤ 3 * w * (Nat.clog 2 L : ℝ) := by positivity
  exact ⟨by linarith only [hdepth2], by linarith only [h0]⟩

private theorem inv_sq_lt_one_of_two_le {L : ℕ} (hL : 2 ≤ L) :
    1 / (L : ℝ) ^ 2 < 1 := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  rw [div_lt_one (by positivity), sq]
  exact one_lt_mul_of_lt_of_le (by linarith only [hLR]) (by linarith only [hLR])

end TreeHelpers

section UniformCanonicalTreeOutput

/-- **Bandwidth-uniform probabilistic canonical merge tree and Borel-event Ritz output.** One
universal pair `(A, K)` (`100 ≤ A`, `0 < K`), quantified before `etaLD > 0`, governs the canonical
merge tree (`ell = ⌈A * v² / g + etaLD⌉₊`, `D = (4 m ℓ²)^{22 ℓ}`, `count = D⁶ s³`), its uniform
reference bond `Dref = rG² · ⌊exp Etree⌋`, its Borel viability event `Good`
(`μ(Goodᶜ) ≤ (L - 1) β`, `μ(Good) ≥ 1 - (L - 1) β`), deterministic refined bond bounds on `Bout`,
and per-sample root closeness and `HasUniformLDRefinedRitzOutput` at
`x = etaLD - 3 w (⌈log₂ L⌉ + 1)`. Bandwidth-uniform lifting of
`exists_physical_ld_canonical_tree_output` for ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`),
lines 1869–1878. -/
theorem exists_uniform_bandwidth_ld_canonical_tree_output :
    ∃ A K : ℝ, 100 ≤ A ∧ 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q m : ℕ) (w : ℝ) (hq : 2 ≤ q), q ≤ m → 0 < w →
      3 * w * ((Nat.clog 2 L : ℝ) + 2) ≤ etaLD →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let mi := 4 * m
      let g := min w 1
      let v := 1 + Real.log (mi : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
      let ell : ℕ := ⌈A * v ^ 2 / g + etaLD⌉₊
      let D := (mi * ell ^ 2) ^ (22 * ell)
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let rG := Module.finrank ℂ (G etaLD)
      let eta := etaLD - 3 * w * Nat.clog 2 L
      let x := eta - 3 * w
      ∃ _hell : 21 ≤ ell,
        Real.log (D : ℝ) ≤
          22 * (6 + 2 * Real.log (A + 2)) * ((A + 1) * v ^ 3 / g + etaLD * v) ∧
        let width := 4 * ell
        let hwidth : 1 ≤ width := by omega
        let target := fun p r : ℕ ↦ G (etaLD - 3 * w * Nat.clog 2 (r - p))
        ∃ (N : LongIntervalIndex L width → ℕ)
          (F : ∀ J : LongIntervalIndex L width,
            Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
              EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)),
          (∀ J, N J ≤ D ^ 2) ∧
          let Etree := uniformLDBasisLogBound K L q rG etaLD (3 * w) (1 / 10000)
          let Btree := ⌊Real.exp Etree⌋₊
          let Dref := rG ^ 2 * Btree
          1 ≤ Btree ∧ Real.log (Btree : ℝ) ≤ Etree ∧
          1 ≤ Dref ∧ Real.log (Dref : ℝ) ≤ 2 * Real.log (rG : ℝ) + Etree ∧
          let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
          ∀ beta : ℝ, 0 < beta → beta < 1 →
          let A_s := 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)
          let s := Nat.ceil (4096 * (rG : ℝ) * A_s)
          let count := D ^ 6 * s ^ 3
          let power := Nat.clog D (D ^ 2 * s)
          let Good := canonicalWordTrimTreeGoodOfTargets hwidth N F power s xi target (3 / 200)
          (s : ℝ) ≤ 4097 * (rG : ℝ) * A_s ∧
          (∀ (U : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
            Module.finrank ℂ (balancedIntervalSpace (canonicalWordTrimOperation N F power s xi U)
              width hwidth p r) ≤ count) ∧
          MeasurableSet Good ∧
          intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
          1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ≤
            intervalSamplingMeasure L q Good ∧
          ∀ δ : ℝ, 0 < δ → δ < 1 →
            let rInner := Module.finrank ℂ (G x)
            let delta' := ldOutputAccuracy x ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
              (n := Fin L → Fin q) (Φ.hamiltonian - (minEigenvalue hRaw : ℂ) • 1)‖ δ
            let DrefR := rInner * rG *
              ⌊Real.exp (uniformLDBasisLogBound K L q rInner etaLD (etaLD - x) (delta' / 48))⌋₊
            let M := uniformLDRefinementGeneratorCount A q m count etaLD w delta'
            let Bout :=
              uniformLDRefinedOutputBond A K L q m count rInner rG etaLD w (etaLD - x) delta'
            (Bout : ℝ) ≤ 257 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (M : ℝ) ^ 2 / delta' ^ 2 ∧
            Real.log (Bout : ℝ) ≤ Real.log 257 + 2 * Real.log (DrefR : ℝ) +
              Real.log ((L : ℝ) + 1) + 2 * Real.log (M : ℝ) + 2 * Real.log (1 / delta') ∧
            ∀ U ∈ Good,
              let S0 := balancedIntervalSpace (canonicalWordTrimOperation N F power s xi U)
                width hwidth 0 L
              Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q S0) (G eta) ∧
              HasUniformLDRefinedRitzOutput A K m count etaLD w x (etaLD - x) x δ h0 hq S0 := by
  classical
  obtain ⟨A, Kref, hA100, hKref, hlong, href⟩ :=
    exists_uniform_bandwidth_ld_word_family_and_refinement
  obtain ⟨Ktree, hKtree, htreeRef⟩ := exists_uniform_bandwidth_ld_tree_reference_bond_log_bound
  let K : ℝ := max Ktree Kref
  have hK : 0 < K := lt_of_lt_of_le hKtree (le_max_left _ _)
  refine ⟨A, K, hA100, hK, ?_⟩
  intro etaLD hLD L q m w hq hqm hw hdepth2 Φ h0 h1 mi g v ell D config hRaw G rG eta x
  let : Nonempty (Fin L → Fin q) := config
  have hfamily (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) := by
    have hfam := hlong etaLD hLD L q m p r 2 w hq hqm hpr hrL hw Φ h0 h1
    rwa [show m * 2 ^ 2 = mi by dsimp only [mi]; ring,
      show (1 / 200 : ℝ) / 2 ^ (4 * 2) = 1 / 51200 by norm_num] at hfam
  obtain ⟨hell, hlogD, -⟩ := hfamily 0 0 le_rfl (Nat.zero_le L)
  refine ⟨hell, hlogD, ?_⟩
  intro width hwidth target
  have hell1 : 1 ≤ ell := (by decide : 1 ≤ 21).trans hell
  have hqmi : q ≤ mi := hqm.trans (by dsimp only [mi]; omega)
  have hmi2 : 2 ≤ mi := hq.trans hqmi
  have hD : 2 ≤ D := Nat.one_lt_pow (by omega : 22 * ell ≠ 0) (by
    have hbase : 2 ≤ mi * ell ^ 2 := hmi2.trans
      (by simpa only [mul_one] using Nat.mul_le_mul_left mi (Nat.one_le_pow 2 ell hell1))
    omega)
  choose N F hN hwords using fun J : LongIntervalIndex L width ↦
    ((hfamily J.val.1 J.val.2 J.property.1 J.property.2.1).2.2 J.property.2.2)
  refine ⟨N, F, hN, ?_⟩
  intro Etree Btree Dref
  have hGmono {a b : ℝ} (hab : a ≤ b) : G a ≤ G b :=
    Submodule.spectralSpanLE_mono_cutoff hRaw.eigenvectorBasis hRaw.eigenvalues (by linarith)
  have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hLD.le)
  obtain ⟨hBtree, hlogBtree, hDref, hlogDref, hUref⟩ :=
    htreeRef K (le_max_left _ _) etaLD hLD L q w (by omega) hw Φ h0 h1
  refine ⟨hBtree, hlogBtree, hDref, hlogDref, ?_⟩
  intro xi beta hbeta hbeta1 A_s s count power Good
  obtain ⟨hs, hscount, htail, hfailure⟩ :=
    Real.viable_node_uniform_sampling_size hD hrG hbeta hbeta1.le
  have hxi :=
    (Real.viable_node_trimming_radius_budget (L := L) (cuts := 0) (Nat.zero_le L) hDref).1
  have hxi1 : xi ≤ 1 := tree_xi_le_one hDref
  have hleaf : q ^ width ≤ count := Nat.viable_tree_leaf_count_le hqmi hmi2 hell1 hs
  have hcount : D ^ (2 * power) * s ≤ count := by
    rw [Nat.mul_comm 2 power, pow_mul]; exact (Nat.viable_node_power_bounds hD hs).2.2.2
  have hfinrank := finrank_balancedIntervalSpace_canonicalWordTrimOperation_le hwidth (by omega)
    N F hN hxi.le hxi1 hleaf hcount
  have hGoodMeas : MeasurableSet Good :=
    measurableSet_canonicalWordTrimTreeGoodOfTargets hwidth N F power s xi target (3 / 200)
  have hGoodCompl : intervalSamplingMeasure L q Goodᶜ ≤
      ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta := by
    apply intervalSamplingMeasure_canonicalWordTrimTreeGoodOfTargets_compl_le hwidth (by omega) N F
      hN hxi.le hxi1 hleaf hcount target (by norm_num)
    intro J; obtain ⟨⟨p, r⟩, hpr, hrL, hlongJ⟩ := J; dsimp only
    intro hpk hkr S1 S2 hS1 hS2 hd1 hd2
    obtain ⟨hleft, hright⟩ := clog_half_lt (n := r - p) (by omega)
    obtain ⟨Klev, hKlev⟩ : ∃ Klev, Nat.clog 2 (r - p) = Klev + 1 :=
      ⟨Nat.clog 2 (r - p) - 1, by omega⟩
    have hKL' : Klev + 1 ≤ Nat.clog 2 L := by
      have := Nat.clog_mono_right 2 (show r - p ≤ L by omega); omega
    let etaJ := etaLD - 3 * w * Klev
    obtain ⟨hbuffer, hetaLD⟩ :=
      tree_level_window_bounds (etaLD := etaLD) hw (by linarith only [hdepth2, hw]) hKL'
    have hchild (a b : ℕ) (hab : Nat.clog 2 (b - a) + 1 ≤ Nat.clog 2 (r - p)) :
        G etaJ ≤ target a b := hGmono (by
      have hmul : 3 * w * (Nat.clog 2 (b - a) : ℝ) ≤ 3 * w * (Klev : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : _ ≤ Klev)) (by positivity)
      dsimp only [etaJ]; linarith only [hmul])
    have hS1' := hS1.of_target_le (Submodule.map_mono (hchild p (p + (r - p) / 2)
      (by simpa only [Nat.add_sub_cancel_left] using hleft)))
    have hS2' := hS2.of_target_le (Submodule.map_mono (hchild (p + (r - p) / 2) r
      (by simpa only [show r - (p + (r - p) / 2) = (r - p) - (r - p) / 2 by omega]
        using hright)))
    obtain ⟨Tlo, Thi, Delta, _, hupper, hlower, hDelta, htrade, himprove⟩ :=
      hwords ⟨(p, r), hpr, hrL, hlongJ⟩ etaJ hbuffer hetaLD
    let RC := Entropy.regionTensorCoordinates q (interval L p r)
    have hbad := rankUnitaryHaar_canonical_interval_word_image_failure_le_of_nested hpk hkr hD hs
      (G etaJ) (G (etaJ - 3 * w)) Thi Tlo
      (spectralSpanLE_ne_bot_nonneg hRaw (by linarith only [hbuffer, hw]))
      (by norm_num) hupper (by simpa only [G, add_sub_assoc] using hlower) hDelta.le htrade
      (F ⟨(p, r), hpr, hrL, hlongJ⟩) (fun a S delta hS hdelta ↦ by
        rw [Entropy.regionTensorCoordinates_eq_exteriorFirst] at hS ⊢
        exact (himprove a S delta hS hdelta).2) S1 S2 hS1' hS2' hd1 hd2
    have hdimThi : Module.finrank ℂ (Thi.map RC.toLinearEquiv.toLinearMap) ≤ rG := by
      rw [LinearEquiv.finrank_map_eq]
      exact (hupper.finrank_le (by norm_num)).trans (Submodule.finrank_mono (hGmono hetaLD))
    refine (measure_mono ?_).trans (hbad.trans (ENNReal.ofReal_le_ofReal
      (((sampling_failure_mono hdimThi).trans (hfailure _
        (((finrank_adjacentIntervalMerge_le hpk hkr S1 S2).trans
          (Nat.mul_le_mul hd1 hd2)).trans_eq (by ring)))).trans htail)))
    intro u hfail himage; apply hfail
    have hratio : (1024 / 9 : ℝ) * (1 / 100000) / (s : ℝ) ^ 2 ≤
        (1024 / 9 : ℝ) * (1 / 100000) := by
      have hs2 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hs)
      exact (div_le_iff₀ (by positivity)).mpr (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hs2 (by norm_num))
    obtain ⟨Uref, hGU, hUG, hUMPS⟩ := hUref (Klev + 1) (by omega) hKL'
    rw [show etaLD - 3 * w * ((Klev + 1 : ℕ) : ℝ) = etaJ - 3 * w by
      dsimp only [etaJ]; push_cast; ring] at hGU hUG
    have hsmall : Submodule.IsViable (1 / 400 : ℝ)
        (⨆ i, (canonicalIntervalRangeSample L q p r s
          (adjacentIntervalMerge L q p (p + (r - p) / 2) r hpk hkr S1 S2) u).map
            (wordFamily (F ⟨(p, r), hpr, hrL, hlongJ⟩) power i).toLinearMap)
        ((G (etaJ - 3 * w)).map RC.toLinearEquiv.toLinearMap) := by
      rw [iSup_map_wordFamily]; exact Submodule.IsCloseTo.of_le himage (by linarith only [hratio])
    have hT : G (etaJ - 3 * w) = target p r :=
      congrArg G (by dsimp only [etaJ]; rw [hKlev]; push_cast; ring)
    unfold canonicalSampledIntervalWordTrim intervalFamilyTrimStep; dsimp only; rw [← hT]
    exact Submodule.IsCloseTo.of_le (isViable_intervalTrimSubspace_of_reference hDref
      (by norm_num : (0 : ℝ) ≤ 1 / 10000) (by norm_num : (0 : ℝ) ≤ 1 / 400) hxi hGU hUG
      hUMPS _ hsmall) (by linarith only [(Real.viable_node_trimming_radius_budget (L := L)
        (D := Dref) (show r - p - 1 ≤ L by omega) hDref).2])
  refine ⟨hscount, hfinrank, hGoodMeas, hGoodCompl,
    one_sub_le_probMeasure_of_compl_le (intervalSamplingMeasure L q) hGoodMeas hGoodCompl,
    fun δ hδ hδ1 ↦ ?_⟩
  obtain ⟨hbufferEta, hetaLe⟩ := tree_root_window_bounds hw hdepth2
  have hBounds := uniform_ld_refined_bond_bounds (A := A) (m := m) (count := count) (w := w)
    (x := x) (v := etaLD - x) hK hLD hq (by dsimp only [x]; linarith only [hbufferEta, hw])
    (by dsimp only [x]; linarith only [hetaLe, hw]) hδ h0
  refine ⟨hBounds.2.2.2.2.2.2.2.1, hBounds.2.2.2.2.2.2.2.2, fun U hU ↦ ?_⟩
  have hS0close := (isViable_fullInterval_iff_isCloseTo _ (G eta)).mp
    (by simpa only [target, Nat.sub_zero] using hU.1)
  exact ⟨hS0close, href K (le_max_right _ _) etaLD hLD L q m w hq hqm hw Φ h0 h1 eta
    hbufferEta hetaLe count δ hδ hδ1 _ hS0close (hfinrank U 0 L (Nat.zero_le L) le_rfl)⟩

/-- **Bandwidth-uniform high-probability (`> 1 - 1 / L`) exact-margin canonical tree output.**
Specializing `exists_uniform_bandwidth_ld_canonical_tree_output` to `w = μ / (3 (⌈log₂ L⌉ + 1))`
and `β = 1 / L²` (`L ≥ 2`) yields, with one universal pair `(A, K)` before `etaLD > 0`, a Borel
event `Good` of probability `> 1 - 1 / L` on which every sample produces `dim G(etaLD - μ)`
orthonormal open-MPS Ritz vectors of energy `≤ E₀ + (etaLD - μ) + δ`. ALVV, arXiv:1602.08828v2,
Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
theorem exists_uniform_bandwidth_ld_canonical_tree_output_high_prob :
    ∃ A K : ℝ, 100 ≤ A ∧ 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q m : ℕ) (μ : ℝ) (_hL : 2 ≤ L) (hq : 2 ≤ q), q ≤ m → 0 < μ →
      μ * ((Nat.clog 2 L : ℝ) + 2) ≤ etaLD * ((Nat.clog 2 L : ℝ) + 1) →
      let w : ℝ := μ / (3 * ((Nat.clog 2 L : ℝ) + 1))
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let mi := 4 * m
      let g := min w 1
      let v := 1 + Real.log (mi : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
      let ell : ℕ := ⌈A * v ^ 2 / g + etaLD⌉₊
      let D := (mi * ell ^ 2) ^ (22 * ell)
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let rG := Module.finrank ℂ (G etaLD)
      ∃ _hell : 21 ≤ ell,
        Real.log (D : ℝ) ≤
          22 * (6 + 2 * Real.log (A + 2)) * ((A + 1) * v ^ 3 / g + etaLD * v) ∧
        let width := 4 * ell
        let hwidth : 1 ≤ width := by omega
        let target := fun p r : ℕ ↦ G (etaLD - 3 * w * Nat.clog 2 (r - p))
        ∃ (N : LongIntervalIndex L width → ℕ)
          (F : ∀ J : LongIntervalIndex L width,
            Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
              EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)),
          (∀ J, N J ≤ D ^ 2) ∧
          let Etree := uniformLDBasisLogBound K L q rG etaLD (3 * w) (1 / 10000)
          let Btree := ⌊Real.exp Etree⌋₊
          let Dref := rG ^ 2 * Btree
          1 ≤ Btree ∧ Real.log (Btree : ℝ) ≤ Etree ∧
          1 ≤ Dref ∧ Real.log (Dref : ℝ) ≤ 2 * Real.log (rG : ℝ) + Etree ∧
          let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
          let beta := 1 / (L : ℝ) ^ 2
          let A_s := 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)
          let s := Nat.ceil (4096 * (rG : ℝ) * A_s)
          let count := D ^ 6 * s ^ 3
          let power := Nat.clog D (D ^ 2 * s)
          let Good := canonicalWordTrimTreeGoodOfTargets hwidth N F power s xi target (3 / 200)
          (s : ℝ) ≤ 4097 * (rG : ℝ) * A_s ∧
          (∀ (U : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
            Module.finrank ℂ (balancedIntervalSpace (canonicalWordTrimOperation N F power s xi U)
              width hwidth p r) ≤ count) ∧
          MeasurableSet Good ∧
          intervalSamplingMeasure L q Goodᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
          1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (L : ℝ) ^ 2) ≤
            intervalSamplingMeasure L q Good ∧
          1 - ENNReal.ofReal (1 / (L : ℝ)) < intervalSamplingMeasure L q Good ∧
          1 - 1 / (L : ℝ) < (intervalSamplingMeasure L q).real Good ∧
          ∀ δ : ℝ, 0 < δ → δ < 1 →
            ∀ U ∈ Good,
              HasUniformLDRefinedRitzOutput A K m count etaLD w (etaLD - μ) μ (etaLD - μ) δ h0 hq
                (balancedIntervalSpace (canonicalWordTrimOperation N F power s xi U)
                  width hwidth 0 L) := by
  obtain ⟨A, K, hA100, hK, hout⟩ := exists_uniform_bandwidth_ld_canonical_tree_output
  refine ⟨A, K, hA100, hK, ?_⟩
  intro etaLD hLD L q m μ hL hq hqm hμ hμLD w Φ h0 h1
  have hK1 : (0 : ℝ) < (Nat.clog 2 L : ℝ) + 1 := by positivity
  have hwin : etaLD - 3 * w * (Nat.clog 2 L : ℝ) - 3 * w = etaLD - μ := by
    have : 3 * w * ((Nat.clog 2 L : ℝ) + 1) = μ := by dsimp only [w]; field_simp [hK1.ne']
    linarith only [this]
  have hv_eq : etaLD - (etaLD - μ) = μ := by ring
  have hdepth2 : 3 * w * ((Nat.clog 2 L : ℝ) + 2) ≤ etaLD := by
    rw [show 3 * w * ((Nat.clog 2 L : ℝ) + 2) =
        μ * ((Nat.clog 2 L : ℝ) + 2) / ((Nat.clog 2 L : ℝ) + 1) by
      dsimp only [w]; field_simp [hK1.ne'], div_le_iff₀ hK1]
    exact hμLD
  obtain ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, hbeta⟩ :=
    hout etaLD hLD L q m w hq hqm (by dsimp only [w]; positivity) hdepth2 Φ h0 h1
  have hb0 : 0 < 1 / (L : ℝ) ^ 2 := by positivity
  obtain ⟨hs, hfin, hMeas, hCompl, _, hOut⟩ :=
    hbeta (1 / (L : ℝ) ^ 2) hb0 (inv_sq_lt_one_of_two_le hL)
  obtain ⟨hComplLt, hSuccGe, hSuccLt, hRealLt⟩ :=
    one_sub_inv_lt_probMeasure_of_inv_sq_compl_le (intervalSamplingMeasure L q) hL hMeas hCompl
  refine ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref,
    hs, hfin, hMeas, hComplLt, hSuccGe, hSuccLt, hRealLt, fun δ hδ hδ1 U hU ↦ ?_⟩
  have h := ((hOut δ hδ hδ1).2.2 U hU).2
  rwa [hwin, hv_eq] at h

/-- **Bandwidth-uniform high-probability (`> 1 - 1 / L`) source-buffer canonical tree output.**
Specializing `exists_uniform_bandwidth_ld_canonical_tree_output` to `w = μ / (3 log L)` and
`β = 1 / L²` (`L ≥ 2`) yields, with one universal pair `(A, K)` before `etaLD > 0`, a Borel event
`Good` of probability `> 1 - 1 / L` on which every sample produces `dim G(x)` orthonormal open-MPS
Ritz vectors of energy `≤ E₀ + (etaLD - μ) + δ`. ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`),
lines 1869–1878. -/
theorem exists_uniform_bandwidth_ld_canonical_tree_output_source_buffer_high_prob :
    ∃ A K : ℝ, 100 ≤ A ∧ 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q m : ℕ) (μ : ℝ) (_hL : 2 ≤ L) (hq : 2 ≤ q), q ≤ m → 0 < μ →
      μ * ((Nat.clog 2 L : ℝ) + 2) ≤ etaLD * Real.log L →
      let w : ℝ := μ / (3 * Real.log L)
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let mi := 4 * m
      let g := min w 1
      let v := 1 + Real.log (mi : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
      let ell : ℕ := ⌈A * v ^ 2 / g + etaLD⌉₊
      let D := (mi * ell ^ 2) ^ (22 * ell)
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let rG := Module.finrank ℂ (G etaLD)
      let x := (etaLD - 3 * w * Nat.clog 2 L) - 3 * w
      ∃ _hell : 21 ≤ ell,
        Real.log (D : ℝ) ≤
          22 * (6 + 2 * Real.log (A + 2)) * ((A + 1) * v ^ 3 / g + etaLD * v) ∧
        let width := 4 * ell
        let hwidth : 1 ≤ width := by omega
        let target := fun p r : ℕ ↦ G (etaLD - 3 * w * Nat.clog 2 (r - p))
        ∃ (N : LongIntervalIndex L width → ℕ)
          (F : ∀ J : LongIntervalIndex L width,
            Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
              EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)),
          (∀ J, N J ≤ D ^ 2) ∧
          let Etree := uniformLDBasisLogBound K L q rG etaLD (3 * w) (1 / 10000)
          let Btree := ⌊Real.exp Etree⌋₊
          let Dref := rG ^ 2 * Btree
          1 ≤ Btree ∧ Real.log (Btree : ℝ) ≤ Etree ∧
          1 ≤ Dref ∧ Real.log (Dref : ℝ) ≤ 2 * Real.log (rG : ℝ) + Etree ∧
          let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
          let beta := 1 / (L : ℝ) ^ 2
          let A_s := 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)
          let s := Nat.ceil (4096 * (rG : ℝ) * A_s)
          let count := D ^ 6 * s ^ 3
          let power := Nat.clog D (D ^ 2 * s)
          let Good := canonicalWordTrimTreeGoodOfTargets hwidth N F power s xi target (3 / 200)
          (s : ℝ) ≤ 4097 * (rG : ℝ) * A_s ∧
          (∀ (U : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
            Module.finrank ℂ (balancedIntervalSpace (canonicalWordTrimOperation N F power s xi U)
              width hwidth p r) ≤ count) ∧
          MeasurableSet Good ∧
          intervalSamplingMeasure L q Goodᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
          1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (L : ℝ) ^ 2) ≤
            intervalSamplingMeasure L q Good ∧
          1 - ENNReal.ofReal (1 / (L : ℝ)) < intervalSamplingMeasure L q Good ∧
          1 - 1 / (L : ℝ) < (intervalSamplingMeasure L q).real Good ∧
          ∀ δ : ℝ, 0 < δ → δ < 1 →
            ∀ U ∈ Good,
              HasUniformLDRefinedRitzOutput A K m count etaLD w x (etaLD - x) (etaLD - μ) δ h0 hq
                (balancedIntervalSpace (canonicalWordTrimOperation N F power s xi U)
                  width hwidth 0 L) := by
  obtain ⟨A, K, hA100, hK, hout⟩ := exists_uniform_bandwidth_ld_canonical_tree_output
  refine ⟨A, K, hA100, hK, ?_⟩
  intro etaLD hLD L q m μ hL hq hqm hμ hμLD w Φ h0 h1
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hdepth2 : 3 * w * ((Nat.clog 2 L : ℝ) + 2) ≤ etaLD := by
    rw [show 3 * w * ((Nat.clog 2 L : ℝ) + 2) =
        μ * ((Nat.clog 2 L : ℝ) + 2) / Real.log L by dsimp only [w]; field_simp [hlogL.ne'],
      div_le_iff₀ hlogL]
    exact hμLD
  obtain ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, hbeta⟩ :=
    hout etaLD hLD L q m w hq hqm (by dsimp only [w]; positivity) hdepth2 Φ h0 h1
  have hb0 : 0 < 1 / (L : ℝ) ^ 2 := by positivity
  obtain ⟨hs, hfin, hMeas, hCompl, _, hOut⟩ :=
    hbeta (1 / (L : ℝ) ^ 2) hb0 (inv_sq_lt_one_of_two_le hL)
  obtain ⟨hComplLt, hSuccGe, hSuccLt, hRealLt⟩ :=
    one_sub_inv_lt_probMeasure_of_inv_sq_compl_le (intervalSamplingMeasure L q) hL hMeas hCompl
  refine ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref,
    hs, hfin, hMeas, hComplLt, hSuccGe, hSuccLt, hRealLt, fun δ hδ hδ1 U hU ↦ ?_⟩
  exact hasUniformLDRefinedRitzOutput_mono_energy ((hOut δ hδ hδ1).2.2 U hU).2 (by
    have hbuf := source_buffer_le_window_shortening hL hμ.le
    dsimp only [w]; linarith only [hbuf])

end UniformCanonicalTreeOutput

section UniformPrintedNodeTree

/-- Bandwidth-uniform single-base (`D = (4 m ℓ²)^{44 ℓ}`) canonical low-density merge tree with
additive-bandwidth scale `ell = ⌈A * v² / g + etaLD⌉₊`, explicit uniform tree reference bond
`Dref = rG² · ⌊exp Etree⌋`, unconditional printed node dimension bound `count = D^c s ≤ D s²`
(`c = ⌈log_D s⌉`) for every coordinate, Borel viability event `Good` (`μ(Goodᶜ) ≤ (L - 1) β`,
`μ(Good) ≥ 1 - (L - 1) β`), and a post-tree clause `P` receiving the printed node envelope
`M₀ = D s²`. ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
def HasUniformLDPrintedNodeTree {L q : ℕ} (A K : ℝ) (m : ℕ) (etaLD w : ℝ)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (hq : 2 ≤ q)
    (P : (Dref : ℕ) → (beta : ℝ) → 0 < beta → beta < 1 → (M0 : ℕ) →
      (Good : Set (IntervalSamplingChoices L q)) →
      (S0 : IntervalSamplingChoices L q →
        Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) → Prop) : Prop :=
  let mi := 4 * m
  let g := min w 1
  let v := 1 + Real.log (mi : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
  let ell : ℕ := ⌈A * v ^ 2 / g + etaLD⌉₊
  let D := (mi * ell ^ 2) ^ (44 * ell)
  let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  let hRaw : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
    hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
  let rG := Module.finrank ℂ (G etaLD)
  ∃ _hell : 21 ≤ ell,
    Real.log (D : ℝ) ≤
      44 * (6 + 2 * Real.log (A + 2)) * ((A + 1) * v ^ 3 / g + etaLD * v) ∧
    let width := 4 * ell
    let hwidth : 1 ≤ width := by omega
    let target := fun p r : ℕ ↦ G (etaLD - 3 * w * Nat.clog 2 (r - p))
    ∃ (N : LongIntervalIndex L width → ℕ)
      (F : ∀ J : LongIntervalIndex L width,
        Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
          EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)),
      (∀ J, N J ≤ D) ∧
      let Etree := uniformLDBasisLogBound K L q rG etaLD (3 * w) (1 / 10000)
      let Btree := ⌊Real.exp Etree⌋₊
      let Dref := rG ^ 2 * Btree
      1 ≤ Btree ∧ Real.log (Btree : ℝ) ≤ Etree ∧
      1 ≤ Dref ∧ Real.log (Dref : ℝ) ≤ 2 * Real.log (rG : ℝ) + Etree ∧
      let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
      ∀ beta : ℝ, (hbeta0 : 0 < beta) → (hbeta1 : beta < 1) →
      let A_s := 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)
      let s := Nat.ceil (4096 * (rG : ℝ) * A_s)
      let c := Nat.clog D s
      let count := D ^ c * s
      let M0 := D * s ^ 2
      let Good := canonicalWordTrimTreeGoodOfTargets hwidth N F c s xi target (3 / 200)
      (s : ℝ) ≤ 4097 * (rG : ℝ) * A_s ∧
      count ≤ M0 ∧
      (∀ (U : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
        Module.finrank ℂ (balancedIntervalSpace (canonicalWordTrimOperation N F c s xi U)
          width hwidth p r) ≤ count) ∧
      MeasurableSet Good ∧
      intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
      1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ≤
        intervalSamplingMeasure L q Good ∧
      P Dref beta hbeta0 hbeta1 M0 Good (fun U ↦
        balancedIntervalSpace (canonicalWordTrimOperation N F c s xi U) width hwidth 0 L)

/-- **Bandwidth-uniform `D s²`-bounded merge tree and Borel-event Ritz output.** One universal
pair `(A, K)` (`100 ≤ A`, `0 < K`), quantified before `etaLD > 0`, supplies both:
- the `D s²`-bounded canonical merge tree (`HasUniformLDPrintedNodeTree`) with explicit uniform
  reference bond under `3 w (⌈log₂ L⌉ + 1) ≤ etaLD` (for every `K' ≥ K`);
- under `3 w (⌈log₂ L⌉ + 2) ≤ etaLD`, deterministic refined bond bounds on `Bout` at the printed
  node envelope `M₀ = D s²` and, for every `U ∈ Good`, root closeness and
  `HasUniformLDRefinedRitzOutput` at `x = etaLD - 3 w (⌈log₂ L⌉ + 1)`.

Bandwidth-uniform lifting of `exists_physical_ld_canonical_printed_node_tree_failure_le` and
`exists_physical_ld_printed_node_tree_output` for ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`),
lines 1869–1878. -/
theorem exists_uniform_bandwidth_ld_printed_node_tree_output :
    ∃ A K : ℝ, 100 ≤ A ∧ 0 < K ∧
      (∀ (K' : ℝ), K ≤ K' →
        ∀ (etaLD : ℝ), 0 < etaLD →
        ∀ (L q m : ℕ) (w : ℝ) (hq : 2 ≤ q), q ≤ m → 0 < w →
        3 * w * ((Nat.clog 2 L : ℝ) + 1) ≤ etaLD →
        ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i),
          (∀ i, Φ.term i ≤ 1) →
        HasUniformLDPrintedNodeTree A K' m etaLD w Φ h0 hq (fun _ _ _ _ _ _ _ ↦ True)) ∧
      (∀ (etaLD : ℝ), 0 < etaLD →
        ∀ (L q m : ℕ) (w : ℝ) (hq : 2 ≤ q), q ≤ m → 0 < w →
        3 * w * ((Nat.clog 2 L : ℝ) + 2) ≤ etaLD →
        ∀ (Φ : ManyBody.BondInteraction L q)
          (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
        let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
        let hRaw : Φ.hamiltonian.IsHermitian :=
          (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
        let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
          hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
        let rG := Module.finrank ℂ (G etaLD)
        let eta := etaLD - 3 * w * Nat.clog 2 L
        let x := eta - 3 * w
        HasUniformLDPrintedNodeTree A K m etaLD w Φ h0 hq
          (fun _ _ _ _ M0 Good S0 ↦
            ∀ δ : ℝ, 0 < δ → δ < 1 →
            let rInner := Module.finrank ℂ (G x)
            let delta' := ldOutputAccuracy x ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
              (n := Fin L → Fin q) (Φ.hamiltonian - (minEigenvalue hRaw : ℂ) • 1)‖ δ
            let DrefR := rInner * rG *
              ⌊Real.exp (uniformLDBasisLogBound K L q rInner etaLD (etaLD - x) (delta' / 48))⌋₊
            let M := uniformLDRefinementGeneratorCount A q m M0 etaLD w delta'
            let Bout :=
              uniformLDRefinedOutputBond A K L q m M0 rInner rG etaLD w (etaLD - x) delta'
            (Bout : ℝ) ≤ 257 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (M : ℝ) ^ 2 / delta' ^ 2 ∧
            Real.log (Bout : ℝ) ≤ Real.log 257 + 2 * Real.log (DrefR : ℝ) +
              Real.log ((L : ℝ) + 1) + 2 * Real.log (M : ℝ) + 2 * Real.log (1 / delta') ∧
            ∀ U ∈ Good,
              Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q (S0 U)) (G eta) ∧
              HasUniformLDRefinedRitzOutput A K m M0 etaLD w x (etaLD - x) x δ h0 hq (S0 U))) := by
  classical
  obtain ⟨A, Kref, hA100, hKref, hlong, href⟩ :=
    exists_uniform_bandwidth_ld_word_family_and_refinement
  obtain ⟨Ktree, hKtree, htreeRef⟩ := exists_uniform_bandwidth_ld_tree_reference_bond_log_bound
  let K : ℝ := max Ktree Kref
  have hK : 0 < K := lt_of_lt_of_le hKtree (le_max_left _ _)
  have hfail :
      ∀ (K' : ℝ), K ≤ K' →
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q m : ℕ) (w : ℝ) (hq : 2 ≤ q), q ≤ m → 0 < w →
      3 * w * ((Nat.clog 2 L : ℝ) + 1) ≤ etaLD →
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i),
        (∀ i, Φ.term i ≤ 1) →
      HasUniformLDPrintedNodeTree A K' m etaLD w Φ h0 hq (fun _ _ _ _ _ _ _ ↦ True) := by
    intro K' hKK' etaLD hLD L q m w hq hqm hw hdepth Φ h0 h1
    unfold HasUniformLDPrintedNodeTree
    intro mi g v ell D config hRaw G rG
    let : Nonempty (Fin L → Fin q) := config
    let D' : ℕ := (mi * ell ^ 2) ^ (22 * ell)
    have hD_eq : D = D' ^ 2 := by
      dsimp only [D, D']; rw [← pow_mul, show 22 * ell * 2 = 44 * ell by ring]
    have hfamily (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) := by
      have hfam := hlong etaLD hLD L q m p r 2 w hq hqm hpr hrL hw Φ h0 h1
      rwa [show m * 2 ^ 2 = mi by dsimp only [mi]; ring,
        show (1 / 200 : ℝ) / 2 ^ (4 * 2) = 1 / 51200 by norm_num] at hfam
    obtain ⟨hell, hlogD', -⟩ := hfamily 0 0 le_rfl (Nat.zero_le L)
    have hlogD : Real.log (D : ℝ) ≤
        44 * (6 + 2 * Real.log (A + 2)) * ((A + 1) * v ^ 3 / g + etaLD * v) := by
      change Real.log (D' : ℝ) ≤
        22 * (6 + 2 * Real.log (A + 2)) * ((A + 1) * v ^ 3 / g + etaLD * v) at hlogD'
      rw [hD_eq, Nat.cast_pow, Real.log_pow]; push_cast
      exact (mul_le_mul_of_nonneg_left hlogD' (by norm_num)).trans_eq (by ring)
    refine ⟨hell, hlogD, ?_⟩
    intro width hwidth target
    have hell1 : 1 ≤ ell := (by decide : 1 ≤ 21).trans hell
    have hqmi : q ≤ mi := hqm.trans (by dsimp only [mi]; omega)
    have hmi2 : 2 ≤ mi := hq.trans hqmi
    have hD' : 2 ≤ D' := Nat.one_lt_pow (by omega : 22 * ell ≠ 0) (by
      have hbase : 2 ≤ mi * ell ^ 2 := hmi2.trans
        (by simpa only [mul_one] using Nat.mul_le_mul_left mi (Nat.one_le_pow 2 ell hell1))
      omega)
    have hD : 2 ≤ D := by
      rw [hD_eq, sq]; exact hD'.trans (Nat.le_mul_of_pos_right D' (by omega))
    choose N F hN' hwords using fun J : LongIntervalIndex L width ↦
      ((hfamily J.val.1 J.val.2 J.property.1 J.property.2.1).2.2 J.property.2.2)
    have hN : ∀ J, N J ≤ D := fun J ↦ hD_eq ▸ hN' J
    refine ⟨N, F, hN, ?_⟩
    intro Etree Btree Dref
    have hGmono {a b : ℝ} (hab : a ≤ b) : G a ≤ G b :=
      Submodule.spectralSpanLE_mono_cutoff hRaw.eigenvectorBasis hRaw.eigenvalues (by linarith)
    have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hLD.le)
    obtain ⟨hBtree, hlogBtree, hDref, hlogDref, hUref⟩ :=
      htreeRef K' ((le_max_left _ _).trans hKK') etaLD hLD L q w (by omega) hw Φ h0 h1
    refine ⟨hBtree, hlogBtree, hDref, hlogDref, ?_⟩
    intro xi beta hbeta hbeta1 A_s s c count M0 Good
    obtain ⟨hs, hscount, htail, hfailure⟩ :=
      Real.viable_node_uniform_sampling_size hD hrG hbeta hbeta1.le
    obtain ⟨hc1, hsc, hcountPrinted, hcountsq, hleaf⟩ :=
      ld_printed_node_round_bounds (by omega) hqmi hell hrG hbeta hbeta1 hD
    have hxi :=
      (Real.viable_node_trimming_radius_budget (L := L) (cuts := 0) (Nat.zero_le L) hDref).1
    have hxi1 : xi ≤ 1 := tree_xi_le_one hDref
    have hfinrank := finrank_balancedIntervalSpace_canonicalWordTrimOperation_le_of_bound hwidth
      (by omega) N F hN hxi.le hxi1 hleaf le_rfl
    have hGoodMeas : MeasurableSet Good :=
      measurableSet_canonicalWordTrimTreeGoodOfTargets hwidth N F c s xi target (3 / 200)
    have hGoodCompl : intervalSamplingMeasure L q Goodᶜ ≤
        ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta := by
      apply intervalSamplingMeasure_canonicalWordTrimTreeGoodOfTargets_compl_le_of_bound hwidth
        (by omega) N F hN hxi.le hxi1 hleaf le_rfl target (by norm_num)
      intro J; obtain ⟨⟨p, r⟩, hpr, hrL, hlongJ⟩ := J; dsimp only
      intro hpk hkr S1 S2 hS1 hS2 hd1 hd2
      obtain ⟨hleft, hright⟩ := clog_half_lt (n := r - p) (by omega)
      obtain ⟨Klev, hKlev⟩ : ∃ Klev, Nat.clog 2 (r - p) = Klev + 1 :=
        ⟨Nat.clog 2 (r - p) - 1, by omega⟩
      have hKL' : Klev + 1 ≤ Nat.clog 2 L := by
        have := Nat.clog_mono_right 2 (show r - p ≤ L by omega); omega
      let etaJ := etaLD - 3 * w * Klev
      obtain ⟨hbuffer, hetaLD⟩ := tree_level_window_bounds hw hdepth hKL'
      have hchild (a b : ℕ) (hab : Nat.clog 2 (b - a) + 1 ≤ Nat.clog 2 (r - p)) :
          G etaJ ≤ target a b := hGmono (by
        have hmul : 3 * w * (Nat.clog 2 (b - a) : ℝ) ≤ 3 * w * (Klev : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : _ ≤ Klev)) (by positivity)
        dsimp only [etaJ]; linarith only [hmul])
      have hS1' := hS1.of_target_le (Submodule.map_mono (hchild p (p + (r - p) / 2)
        (by simpa only [Nat.add_sub_cancel_left] using hleft)))
      have hS2' := hS2.of_target_le (Submodule.map_mono (hchild (p + (r - p) / 2) r
        (by simpa only [show r - (p + (r - p) / 2) = (r - p) - (r - p) / 2 by omega]
          using hright)))
      obtain ⟨Tlo, Thi, Delta, _, hupper, hlower, hDelta, htrade', himprove⟩ :=
        hwords ⟨(p, r), hpr, hrL, hlongJ⟩ etaJ hbuffer hetaLD
      have htrade : (D : ℝ) ^ 6 * Delta ≤ 1 / 100000 := by
        rw [hD_eq, Nat.cast_pow, ← pow_mul]; exact htrade'
      let RC := Entropy.regionTensorCoordinates q (interval L p r)
      have hbad := rankUnitaryHaar_canonical_interval_word_image_failure_le_of_nested_base
        hpk hkr hD hs hc1 hsc (G etaJ) (G (etaJ - 3 * w)) Thi Tlo
        (spectralSpanLE_ne_bot_nonneg hRaw (by linarith only [hbuffer, hw]))
        (by norm_num) hupper (by simpa only [G, add_sub_assoc] using hlower) hDelta.le htrade
        (F ⟨(p, r), hpr, hrL, hlongJ⟩) (fun a S delta hS hdelta ↦ by
          rw [Entropy.regionTensorCoordinates_eq_exteriorFirst] at hS ⊢
          exact (himprove a S delta hS hdelta).2) S1 S2 hS1' hS2' hd1 hd2
      have hdimThi : Module.finrank ℂ (Thi.map RC.toLinearEquiv.toLinearMap) ≤ rG := by
        rw [LinearEquiv.finrank_map_eq]
        exact (hupper.finrank_le (by norm_num)).trans (Submodule.finrank_mono (hGmono hetaLD))
      have hQ : Module.finrank ℂ (adjacentIntervalMerge L q p (p + (r - p) / 2) r hpk hkr S1 S2) ≤
          D ^ 12 * s ^ 6 :=
        ((finrank_adjacentIntervalMerge_le hpk hkr S1 S2).trans
          (Nat.mul_le_mul hd1 hd2)).trans hcountsq
      refine (measure_mono ?_).trans (hbad.trans (ENNReal.ofReal_le_ofReal
        (((sampling_failure_mono hdimThi).trans (hfailure _ hQ)).trans htail)))
      intro u hfail himage; apply hfail
      obtain ⟨Uref, hGU, hUG, hUMPS⟩ := hUref (Klev + 1) (by omega) hKL'
      rw [show etaLD - 3 * w * ((Klev + 1 : ℕ) : ℝ) = etaJ - 3 * w by
        dsimp only [etaJ]; push_cast; ring] at hGU hUG
      have hsmall : Submodule.IsViable (1 / 400 : ℝ)
          (⨆ i, (canonicalIntervalRangeSample L q p r s
            (adjacentIntervalMerge L q p (p + (r - p) / 2) r hpk hkr S1 S2) u).map
              (wordFamily (F ⟨(p, r), hpr, hrL, hlongJ⟩) c i).toLinearMap)
          ((G (etaJ - 3 * w)).map RC.toLinearEquiv.toLinearMap) := by
        rw [iSup_map_wordFamily]; exact Submodule.IsCloseTo.of_le himage (by norm_num)
      have hT : G (etaJ - 3 * w) = target p r :=
        congrArg G (by dsimp only [etaJ]; rw [hKlev]; push_cast; ring)
      unfold canonicalSampledIntervalWordTrim intervalFamilyTrimStep; dsimp only; rw [← hT]
      exact Submodule.IsCloseTo.of_le (isViable_intervalTrimSubspace_of_reference hDref
        (by norm_num : (0 : ℝ) ≤ 1 / 10000) (by norm_num : (0 : ℝ) ≤ 1 / 400) hxi hGU hUG
        hUMPS _ hsmall) (by linarith only [(Real.viable_node_trimming_radius_budget (L := L)
          (D := Dref) (show r - p - 1 ≤ L by omega) hDref).2])
    exact ⟨hscount, hcountPrinted, hfinrank, hGoodMeas, hGoodCompl,
      one_sub_le_probMeasure_of_compl_le (intervalSamplingMeasure L q) hGoodMeas hGoodCompl,
      trivial⟩
  refine ⟨A, K, hA100, hK, hfail, ?_⟩
  intro etaLD hLD L q m w hq hqm hw hdepth2 Φ h0 h1 config hRaw G rG eta x
  let : Nonempty (Fin L → Fin q) := config
  obtain ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, hbeta⟩ :=
    hfail K le_rfl etaLD hLD L q m w hq hqm hw (by linarith only [hdepth2, hw]) Φ h0 h1
  refine ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, fun beta h0b h1b ↦ ?_⟩
  obtain ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, _⟩ := hbeta beta h0b h1b
  refine ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, fun δ hδ hδ1 ↦ ?_⟩
  obtain ⟨hbufferEta, hetaLe⟩ := tree_root_window_bounds hw hdepth2
  have hx0 : 0 ≤ x := by dsimp only [x]; linarith only [hbufferEta, hw]
  have hv0 : 0 < etaLD - x := by dsimp only [x]; linarith only [hetaLe, hw]
  refine ⟨(uniform_ld_refined_bond_bounds (A := A) (m := m) (w := w)
      (x := x) (v := etaLD - x) hK hLD hq hx0 hv0 hδ h0).2.2.2.2.2.2.2.1,
    (uniform_ld_refined_bond_bounds (A := A) (m := m) (w := w)
      (x := x) (v := etaLD - x) hK hLD hq hx0 hv0 hδ h0).2.2.2.2.2.2.2.2, fun U hU ↦ ?_⟩
  have hS0close := (isViable_fullInterval_iff_isCloseTo _ (G eta)).mp
    (by simpa only [Nat.sub_zero] using hU.1)
  exact ⟨hS0close, href K (le_max_right _ _) etaLD hLD L q m w hq hqm hw Φ h0 h1 eta
    hbufferEta hetaLe _ δ hδ hδ1 _ hS0close ((hfin U 0 L (Nat.zero_le L) le_rfl).trans hcountLe)⟩

/-- **Bandwidth-uniform exact-margin `D s²`-bounded output (`dim G(etaLD - μ)` states).** One
universal pair `(A, K)` before `etaLD > 0` supplies, for `w = μ / (3 (⌈log₂ L⌉ + 1))` and every
`0 < β < 1`, `HasUniformLDPrintedNodeTree` whose Borel success event `Good`
(`μ(Good) ≥ 1 - (L - 1) β`) yields `dim G(etaLD - μ)` orthonormal open-MPS Ritz vectors of energy
`≤ E₀ + (etaLD - μ) + δ` with refined bond envelope `M₀ = D s²`. ALVV, arXiv:1602.08828v2,
Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
theorem exists_uniform_bandwidth_ld_printed_node_tree_output_exact_margin :
    ∃ A K : ℝ, 100 ≤ A ∧ 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q m : ℕ) (μ : ℝ) (hq : 2 ≤ q), q ≤ m → 0 < μ →
      μ * ((Nat.clog 2 L : ℝ) + 2) ≤ etaLD * ((Nat.clog 2 L : ℝ) + 1) →
      let w : ℝ := μ / (3 * ((Nat.clog 2 L : ℝ) + 1))
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i),
        (∀ i, Φ.term i ≤ 1) →
      HasUniformLDPrintedNodeTree A K m etaLD w Φ h0 hq
        (fun _ _ _ _ M0 Good S0 ↦
          ∀ δ : ℝ, 0 < δ → δ < 1 →
          ∀ U ∈ Good,
            HasUniformLDRefinedRitzOutput A K m M0 etaLD w (etaLD - μ) μ (etaLD - μ) δ h0 hq
              (S0 U)) := by
  obtain ⟨A, K, hA100, hK, _, hout⟩ := exists_uniform_bandwidth_ld_printed_node_tree_output
  refine ⟨A, K, hA100, hK, ?_⟩
  intro etaLD hLD L q m μ hq hqm hμ hμLD w Φ h0 h1
  have hK1 : (0 : ℝ) < (Nat.clog 2 L : ℝ) + 1 := by positivity
  have hwin : etaLD - 3 * w * (Nat.clog 2 L : ℝ) - 3 * w = etaLD - μ := by
    have : 3 * w * ((Nat.clog 2 L : ℝ) + 1) = μ := by dsimp only [w]; field_simp [hK1.ne']
    linarith only [this]
  have hv_eq : etaLD - (etaLD - μ) = μ := by ring
  have hdepth2 : 3 * w * ((Nat.clog 2 L : ℝ) + 2) ≤ etaLD := by
    rw [show 3 * w * ((Nat.clog 2 L : ℝ) + 2) =
        μ * ((Nat.clog 2 L : ℝ) + 2) / ((Nat.clog 2 L : ℝ) + 1) by
      dsimp only [w]; field_simp [hK1.ne'], div_le_iff₀ hK1]
    exact hμLD
  obtain ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, hbeta⟩ :=
    hout etaLD hLD L q m w hq hqm (by dsimp only [w]; positivity) hdepth2 Φ h0 h1
  refine ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, fun beta h0b h1b ↦ ?_⟩
  obtain ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, hOut⟩ := hbeta beta h0b h1b
  refine ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, fun δ hδ hδ1 U hU ↦ ?_⟩
  have h := ((hOut δ hδ hδ1).2.2 U hU).2
  rwa [hwin, hv_eq] at h

/-- **Bandwidth-uniform high-probability (`> 1 - 1 / L`) `D s²`-bounded output (exact margin).**
Instantiating `β = 1 / L²` (`L ≥ 2`) with `w = μ / (3 (⌈log₂ L⌉ + 1))` yields, with one universal
pair `(A, K)` before `etaLD > 0`, `HasUniformLDPrintedNodeTree` whose Borel success event `Good`
satisfies `μ.real Good > 1 - 1 / L`, deterministic refined bond bounds at `M₀ = D s²`, and
`dim G(etaLD - μ)` orthonormal open-MPS Ritz vectors of energy `≤ E₀ + (etaLD - μ) + δ`. ALVV,
arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
theorem exists_uniform_bandwidth_ld_printed_node_tree_output_high_prob :
    ∃ A K : ℝ, 100 ≤ A ∧ 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q m : ℕ) (μ : ℝ) (_hL : 2 ≤ L) (hq : 2 ≤ q), q ≤ m → 0 < μ →
      μ * ((Nat.clog 2 L : ℝ) + 2) ≤ etaLD * ((Nat.clog 2 L : ℝ) + 1) →
      let w : ℝ := μ / (3 * ((Nat.clog 2 L : ℝ) + 1))
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i),
        (∀ i, Φ.term i ≤ 1) →
      HasUniformLDPrintedNodeTree A K m etaLD w Φ h0 hq
        (fun _ beta _ _ M0 Good S0 ↦
          beta = 1 / (L : ℝ) ^ 2 →
            intervalSamplingMeasure L q Goodᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
            1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (L : ℝ) ^ 2) ≤
              intervalSamplingMeasure L q Good ∧
            1 - ENNReal.ofReal (1 / (L : ℝ)) < intervalSamplingMeasure L q Good ∧
            1 - 1 / (L : ℝ) < (intervalSamplingMeasure L q).real Good ∧
            ∀ δ : ℝ, 0 < δ → δ < 1 →
              ∀ U ∈ Good,
                HasUniformLDRefinedRitzOutput A K m M0 etaLD w (etaLD - μ) μ (etaLD - μ) δ h0 hq
                  (S0 U)) := by
  obtain ⟨A, K, hA100, hK, hexact⟩ :=
    exists_uniform_bandwidth_ld_printed_node_tree_output_exact_margin
  refine ⟨A, K, hA100, hK, ?_⟩
  intro etaLD hLD L q m μ hL hq hqm hμ hμLD w Φ h0 h1
  obtain ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, hbeta⟩ :=
    hexact etaLD hLD L q m μ hq hqm hμ hμLD Φ h0 h1
  refine ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, fun beta h0b h1b ↦ ?_⟩
  obtain ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, hOut⟩ := hbeta beta h0b h1b
  refine ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, fun hbeq ↦ ?_⟩
  subst hbeq
  obtain ⟨hComplLt, hSuccGe, hSuccLt, hRealLt⟩ :=
    one_sub_inv_lt_probMeasure_of_inv_sq_compl_le (intervalSamplingMeasure L q) hL hMeas hCompl
  exact ⟨hComplLt, hSuccGe, hSuccLt, hRealLt, hOut⟩

/-- **Bandwidth-uniform high-probability (`> 1 - 1 / L`) `D s²`-bounded output (source buffer).**
Instantiating `w = μ / (3 log L)` and `β = 1 / L²` (`L ≥ 2`) yields, with one universal pair
`(A, K)` before `etaLD > 0`, `HasUniformLDPrintedNodeTree` with `μ.real Good > 1 - 1 / L`,
refined bond envelope `M₀ = D s²`, and `dim G(x)` orthonormal open-MPS Ritz vectors of energy
`≤ E₀ + (etaLD - μ) + δ` via `source_buffer_le_window_shortening`. ALVV, arXiv:1602.08828v2,
Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
theorem exists_uniform_bandwidth_ld_printed_node_tree_output_source_buffer_high_prob :
    ∃ A K : ℝ, 100 ≤ A ∧ 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q m : ℕ) (μ : ℝ) (_hL : 2 ≤ L) (hq : 2 ≤ q), q ≤ m → 0 < μ →
      μ * ((Nat.clog 2 L : ℝ) + 2) ≤ etaLD * Real.log L →
      let w : ℝ := μ / (3 * Real.log L)
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i),
        (∀ i, Φ.term i ≤ 1) →
      let x := (etaLD - 3 * w * Nat.clog 2 L) - 3 * w
      HasUniformLDPrintedNodeTree A K m etaLD w Φ h0 hq
        (fun _ beta _ _ M0 Good S0 ↦
          beta = 1 / (L : ℝ) ^ 2 →
            intervalSamplingMeasure L q Goodᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
            1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (L : ℝ) ^ 2) ≤
              intervalSamplingMeasure L q Good ∧
            1 - ENNReal.ofReal (1 / (L : ℝ)) < intervalSamplingMeasure L q Good ∧
            1 - 1 / (L : ℝ) < (intervalSamplingMeasure L q).real Good ∧
            ∀ δ : ℝ, 0 < δ → δ < 1 →
              ∀ U ∈ Good,
                HasUniformLDRefinedRitzOutput A K m M0 etaLD w x (etaLD - x) (etaLD - μ) δ h0 hq
                  (S0 U)) := by
  obtain ⟨A, K, hA100, hK, _, hout⟩ := exists_uniform_bandwidth_ld_printed_node_tree_output
  refine ⟨A, K, hA100, hK, ?_⟩
  intro etaLD hLD L q m μ hL hq hqm hμ hμLD w Φ h0 h1 x
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hdepth2 : 3 * w * ((Nat.clog 2 L : ℝ) + 2) ≤ etaLD := by
    rw [show 3 * w * ((Nat.clog 2 L : ℝ) + 2) =
        μ * ((Nat.clog 2 L : ℝ) + 2) / Real.log L by dsimp only [w]; field_simp [hlogL.ne'],
      div_le_iff₀ hlogL]
    exact hμLD
  obtain ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, hbeta⟩ :=
    hout etaLD hLD L q m w hq hqm (by dsimp only [w]; positivity) hdepth2 Φ h0 h1
  refine ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, fun beta h0b h1b ↦ ?_⟩
  obtain ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, hOut⟩ := hbeta beta h0b h1b
  refine ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, fun hbeq ↦ ?_⟩
  subst hbeq
  obtain ⟨hComplLt, hSuccGe, hSuccLt, hRealLt⟩ :=
    one_sub_inv_lt_probMeasure_of_inv_sq_compl_le (intervalSamplingMeasure L q) hL hMeas hCompl
  refine ⟨hComplLt, hSuccGe, hSuccLt, hRealLt, fun δ hδ hδ1 U hU ↦ ?_⟩
  exact hasUniformLDRefinedRitzOutput_mono_energy ((hOut δ hδ hδ1).2.2 U hU).2 (by
    have hbuf := source_buffer_le_window_shortening hL hμ.le
    dsimp only [x, w]; linarith only [hbuf])

end UniformPrintedNodeTree

end TNLean.MPS.AreaLaw.ALVV
