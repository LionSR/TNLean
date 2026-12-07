/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.SoftLDPrintedNodeTree
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.RawChebyshevRootRefinement

/-!
# High-probability Ritz output for the soft-`Generate` `D s²`-bounded merge tree

Composing the fourth-order soft-truncated `Generate` MPO merge tree (`SoftLDPrintedNodeTree`,
`m = 4`, `t = 3 ℓ`, `k = ℓ²`, `N J ≤ D = Dc²`, node bound `count = D^c s ≤ M₀ = D s²`) with
single-operator whole-chain raw Chebyshev root refinement (`RawChebyshevRootRefinement`) yields:
- deterministic sample-independent refined bond bounds `Bout` at generator count `M₀ = D s²`
  (with zero clipping error and no `Dδ^(2 aδ)` generator blowup) under the sharp tree depth
  condition `3 w ⌈log₂ L⌉ ≤ η_LD` and any target cutoff `0 ≤ c₀ < η_LD - 3 w ⌈log₂ L⌉`;
- at `β = 1 / L²` (`L ≥ 2`), a Borel event `Good` of probability strictly greater than `1 - 1 / L`
  together with sharp fourth-order Theorem 5.9 asymptotics
  `D ≤ exp(C_D (log(L + 2) / μ) S³)`, `Msoft + xiSoft ≤ C_M (log(L + 2) / μ) S²`, and
  open-MPO node bond `(bond + 2)^k ≤ exp(C_B (log³(L + 2) / μ²) log q · S⁵)`, returning
  orthonormal open-MPS Ritz vectors of energy at most `E₀ + (η_LD - μ) + δ` for both the
  exact-margin buffer `w = μ / (3 (⌈log₂ L⌉ + 1))` (`0 < μ ≤ η_LD`, `dim G(η_LD - μ)` states) and
  the source buffer `w = μ / (3 log L)` (`μ (⌈log₂ L⌉ + 1) ≤ η_LD log L`, `dim G(x)` states).

This supports ALVV, arXiv:1602.08828v2, Theorem `t:aisgaplessefficient` (lines 1424–1437),
Theorem `thm:Cheby-AGSP` (lines 789–853), and Theorem 6.3 (`t:alg2`, lines 1869–1878).

**Local fix (state count, sampling, and lower-estimate convention):** exact-margin Ritz extraction
yields `dim G(etaLD - μ)` states (line 1880), rather than the false-source full-window count
`dim G(etaLD)` refuted by `exists_chain_no_orthonormal_full_window_energy_le`; `β` and `s`
parametrize sampling (`β = 1 / L²` gives `> 1 - 1 / L`); soft-truncation centers satisfy the
one-sided lower-estimate convention `e_j - 10 ≤ pc_j ≤ e_j`.

**Scope restriction (modified tree and running time):** the tree retains full leaves (`≤ 4 ℓ`),
one final collective trim per long node, `q ≥ 2`, and asserts no running-time or query-complexity
bound; every long node carries explicit open-boundary soft-truncated MPO families with sharp
`2^{Õ(log³ L / μ²)}` member bond certificates. See
`docs/paper-gaps/alvv16_low_energy_family_scope.tex`,
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`, and
`docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

open ManyBody (interval)
open MeasureTheory
open scoped MatrixOrder ENNReal

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw Matrix

section OutputHelpers

private theorem clog_add_one_le_four_log_add_two {L : ℕ} (hL : 2 ≤ L) :
    (Nat.clog 2 L : ℝ) + 1 ≤ 4 * Real.log ((L : ℝ) + 2) := by
  have hclog1 : 1 ≤ Nat.clog 2 L := by
    have h0 : 0 < Nat.clog 2 L := Nat.clog_pos (by decide) (by omega)
    omega
  have hpow_lt : 2 ^ (Nat.clog 2 L - 1) < L :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega)
  have hpow_le : ((2 : ℝ) ^ (Nat.clog 2 L - 1)) ≤ (L : ℝ) + 2 := by
    have : (2 ^ (Nat.clog 2 L - 1) : ℕ) ≤ L + 2 := by omega
    exact_mod_cast this
  have hlog_pow : ((Nat.clog 2 L - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((L : ℝ) + 2) := by
    have hlog := Real.log_le_log (by positivity) hpow_le
    rwa [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hpred : ((Nat.clog 2 L - 1 : ℕ) : ℝ) ≤ 2 * Real.log ((L : ℝ) + 2) := by
    nlinarith only [hlog_pow, hlog2, Nat.cast_nonneg (α := ℝ) (Nat.clog 2 L - 1)]
  have hLL1 : (1 : ℝ) ≤ Real.log ((L : ℝ) + 2) := by
    have h4 : (4 : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast (show 4 ≤ L + 2 by omega)
    have he4 : Real.exp 1 ≤ 4 := by linarith only [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((L : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) (he4.trans h4)
  have hcast : (Nat.clog 2 L : ℝ) = ((Nat.clog 2 L - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hclog1).symm
  linarith only [hcast, hpred, hLL1]

private theorem log_le_clog_add_one {L : ℕ} (hL : 2 ≤ L) :
    Real.log (L : ℝ) ≤ (Nat.clog 2 L : ℝ) + 1 := by
  have hle : (L : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 L := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) L
  have hlog := Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) hle
  rw [Real.log_pow] at hlog
  have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hnn : (0 : ℝ) ≤ (Nat.clog 2 L : ℝ) := Nat.cast_nonneg _
  nlinarith only [hlog, hlog2, hnn]

private theorem hasRawChebyshevRefinedRitzOutput_mono_energy {L q count : ℕ}
    {K etaLD c₀ c₁ v E1 E2 δ : ℝ} {Φ : ManyBody.BondInteraction L q}
    {h0 : ∀ i, 0 ≤ Φ.term i} {hq : 0 < q}
    {S0 : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))}
    (h : HasRawChebyshevRefinedRitzOutput K count etaLD c₀ c₁ v E1 δ h0 hq S0) (hE : E1 ≤ E2) :
    HasRawChebyshevRefinedRitzOutput K count etaLD c₀ c₁ v E2 δ h0 hq S0 := by
  obtain ⟨p, B, R, ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨p, B, R, ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    fun i ↦ (h12 i).trans (by linarith only [hE])⟩

end OutputHelpers

section SoftLDPrintedNodeTreeOutput

/-- **Soft-`Generate` `D s²`-bounded merge tree with single-operator raw Chebyshev root
refinement.** Under the sharp tree depth condition `3 w ⌈log₂ L⌉ ≤ etaLD` and ANY target cutoff
`0 ≤ c₀ < etaLD - 3 w ⌈log₂ L⌉`, one universal constant `K > 0` quantified before `etaLD > 0`
yields `HasSoftLDPrintedNodeTree` whose Borel event `Good` (`μ(Good) ≥ 1 - (L - 1) β`) supplies
sample-independent refined bond bounds at generator count `M₀ = D s²` and per-sample
`HasRawChebyshevRefinedRitzOutput` returning `dim G(c₀)` orthonormal open-MPS Ritz vectors of
energy `≤ E₀ + c₀ + δ`. ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` (lines
1424–1437), `thm:Cheby-AGSP` (lines 789–853), and `t:alg2` (lines 1869–1878). -/
theorem exists_soft_ld_printed_node_tree_raw_chebyshev_output :
    ∃ K : ℝ, 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q : ℕ) (w : ℝ) (hq : 2 ≤ q), 0 < w →
      3 * w * (Nat.clog 2 L : ℝ) ≤ etaLD →
      ∀ (c₀ : ℝ), 0 ≤ c₀ → c₀ < etaLD - 3 * w * (Nat.clog 2 L : ℝ) →
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let rG := Module.finrank ℂ (G etaLD)
      let eta := etaLD - 3 * w * Nat.clog 2 L
      HasSoftLDPrintedNodeTree K etaLD w Φ h0 hq
        (fun _ _ _ _ M0 Good S0 ↦
          ∀ δ : ℝ, 0 < δ → δ < 1 →
          let rInner := Module.finrank ℂ (G c₀)
          let delta' := ldOutputAccuracy c₀ ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (n := Fin L → Fin q) (Φ.hamiltonian - (minEigenvalue hRaw : ℂ) • 1)‖ δ
          let DrefR := rInner * rG *
            ⌊Real.exp (uniformLDBasisLogBound K L q rInner etaLD (etaLD - c₀) (delta' / 48))⌋₊
          let Bout :=
            rawChebyshevRefinedOutputBond K L q M0 rInner rG etaLD (etaLD - c₀) delta'
          (Bout : ℝ) ≤ 257 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (M0 : ℝ) ^ 2 / delta' ^ 2 ∧
          Real.log (Bout : ℝ) ≤ Real.log 257 + 2 * Real.log (DrefR : ℝ) +
            Real.log ((L : ℝ) + 1) + 2 * Real.log (M0 : ℝ) + 2 * Real.log (1 / delta') ∧
          ∀ U ∈ Good,
            Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q (S0 U)) (G eta) ∧
            HasRawChebyshevRefinedRitzOutput K M0 etaLD c₀ eta (etaLD - c₀) c₀ δ h0
              (by omega) (S0 U)) := by
  obtain ⟨Ktree, hKtree, htree⟩ := exists_soft_ld_printed_node_tree_failure_le
  obtain ⟨Kref, hKref, href⟩ :=
    exists_uniform_bandwidth_raw_chebyshev_root_refinement_orthonormal_ritz_output
  let K : ℝ := max Ktree Kref
  refine ⟨K, lt_of_lt_of_le hKtree (le_max_left _ _), ?_⟩
  intro etaLD hLD L q w hq hw hdepth c₀ hc₀ hc₀lt Φ h0 h1 config hRaw G rG eta
  have hetaLe : eta ≤ etaLD := by
    dsimp only [eta]; nlinarith only [hw, Nat.cast_nonneg (α := ℝ) (Nat.clog 2 L)]
  exact (htree K (le_max_left _ _) etaLD hLD L q w hq hw hdepth Φ h0 h1).mono hLD
    fun _ _ _ _ M0 Good S0 hM0 hfin _ _ hclose _ δ hδ hδ1 ↦
      let ⟨hBounds, hritz⟩ := href K (le_max_right _ _) etaLD hLD L q (by omega) Φ h0 h1
        c₀ eta hc₀ hc₀lt hetaLe M0 hM0 δ hδ hδ1
      ⟨hBounds.2.2.2.2.2.2.2.1, hBounds.2.2.2.2.2.2.2.2,
        fun U hU ↦ ⟨hclose U hU, hritz _ (hclose U hU) (hfin U)⟩⟩

/-- **High-probability (`> 1 - 1 / L`) soft-`Generate` `D s²`-bounded tree with raw Chebyshev root
refinement (exact margin `0 < μ ≤ etaLD`).** With `w = μ / (3 (⌈log₂ L⌉ + 1))` and `β = 1 / L²`
(`L ≥ 2`), constants `C_D, C_B, C_M > 0` depending only on `etaLD` give the sharp Theorem 5.9
asymptotics `D ≤ exp(C_D (log(L + 2) / μ) S³)`, `Msoft + xiSoft ≤ C_M (log(L + 2) / μ) S²`, and
open-MPO node bond `(bond + 2)^k ≤ exp(C_B (log³(L + 2) / μ²) log q · S⁵)`, while every sample in
`Good` (`μ.real Good > 1 - 1 / L`) produces `dim G(etaLD - μ)` orthonormal open-MPS Ritz vectors of
energy `≤ E₀ + (etaLD - μ) + δ` with generator count `M₀ = D s²`. ALVV, arXiv:1602.08828v2,
Theorems `t:aisgaplessefficient` (lines 1424–1437) and `t:alg2` (lines 1869–1878). -/
theorem exists_soft_ld_printed_node_tree_raw_chebyshev_high_prob :
    ∃ K : ℝ, 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∃ C_D C_B C_M : ℝ, 0 < C_D ∧ 0 < C_B ∧ 0 < C_M ∧
      ∀ (L q : ℕ) (μ : ℝ) (_hL : 2 ≤ L) (hq : 2 ≤ q), 0 < μ → μ ≤ etaLD →
      let w : ℝ := μ / (3 * ((Nat.clog 2 L : ℝ) + 1))
      let g := min w 1
      let S := softLDTreeLogScale q g etaLD
      let ell := softLDTreeEll q w etaLD
      let m : ℕ := 4
      let t := 3 * (ell : ℝ)
      let k := ell ^ 2
      let Dc := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
      let D := Dc ^ 2
      let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
      let xiSoft := min 1 (g ^ 4 / (4000000 * (Msoft + 8)))
      let heatWeight := t * (2 : ℝ) ^ (m + 1)
      let clusterBase := 2 * (Real.exp (1 / 3 : ℝ) - 1)
      let order := max 1 ⌈(Real.log (max 1 (((L - 1 : ℕ) : ℝ) ^ 2)) -
        Real.log (Real.log (1 + xiSoft / heatWeight))) / (-Real.log clusterBase)⌉₊
      let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
      let LL := Real.log ((L : ℝ) + 2)
      Real.log (D : ℝ) ≤ C_D * (LL / μ) * S ^ 3 ∧
      (D : ℝ) ≤ Real.exp (C_D * (LL / μ) * S ^ 3) ∧
      Msoft + xiSoft ≤ C_M * (LL / μ) * S ^ 2 ∧
      (((bond + 2) ^ k : ℕ) : ℝ) ≤
        Real.exp (C_B * (LL ^ 3 / μ ^ 2) * Real.log (q : ℝ) * S ^ 5) ∧
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i),
        (∀ i, Φ.term i ≤ 1) →
      let eta := etaLD - 3 * w * Nat.clog 2 L
      HasSoftLDPrintedNodeTree K etaLD w Φ h0 hq
        (fun _ beta _ _ M0 Good S0 ↦
          beta = 1 / (L : ℝ) ^ 2 →
            intervalSamplingMeasure L q Goodᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
            1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (L : ℝ) ^ 2) ≤
              intervalSamplingMeasure L q Good ∧
            1 - ENNReal.ofReal (1 / (L : ℝ)) < intervalSamplingMeasure L q Good ∧
            1 - 1 / (L : ℝ) < (intervalSamplingMeasure L q).real Good ∧
            ∀ δ : ℝ, 0 < δ → δ < 1 →
              ∀ U ∈ Good,
                HasRawChebyshevRefinedRitzOutput K M0 etaLD (etaLD - μ) eta μ (etaLD - μ) δ
                  h0 (by omega) (S0 U)) := by
  obtain ⟨K, hK, hout⟩ := exists_soft_ld_printed_node_tree_raw_chebyshev_output
  refine ⟨K, hK, fun etaLD hLD ↦ ?_⟩
  obtain ⟨C_D, C_B, C_M, hCD, hCB, hCM, hasymp⟩ := softLDTree_shrinking_asymptotics etaLD hLD.le
  refine ⟨C_D, C_B, C_M, hCD, hCB, hCM, ?_⟩
  intro L q μ hL hq hμ hμLD w g S ell m t k Dc D Msoft xiSoft heatWeight clusterBase order bond LL
  have hK1 : (0 : ℝ) < (Nat.clog 2 L : ℝ) + 1 := by positivity
  have hw : 0 < w := by dsimp only [w]; positivity
  have hwlo : μ / (12 * LL) ≤ w := by
    dsimp only [w, LL]
    exact div_le_div_of_nonneg_left hμ.le (by positivity)
      (by linarith only [clog_add_one_le_four_log_add_two hL])
  obtain ⟨hlogD, hDexp, hMxi, hbond⟩ := hasymp L q μ w hL hq hμ hμLD hw hwlo
  refine ⟨hlogD, hDexp, hMxi, hbond, ?_⟩
  intro Φ h0 h1 eta
  have hw_eq : 3 * w * ((Nat.clog 2 L : ℝ) + 1) = μ := by dsimp only [w]; field_simp [hK1.ne']
  have hdepth : 3 * w * (Nat.clog 2 L : ℝ) ≤ etaLD := by nlinarith only [hw_eq, hμLD, hw]
  have hc₀lt : etaLD - μ < eta := by dsimp only [eta]; linarith only [hw_eq, hw]
  have hv_eq : etaLD - (etaLD - μ) = μ := by ring
  exact (hout etaLD hLD L q w hq hw hdepth (etaLD - μ) (by linarith only [hμLD])
    hc₀lt Φ h0 h1).mono hLD fun _ beta _ _ _ Good _ _ _ hMeas hCompl _ hOut hbeq ↦ by
      subst hbeq
      obtain ⟨h1, h2, h3, h4⟩ :=
        one_sub_inv_lt_probMeasure_of_inv_sq_compl_le (intervalSamplingMeasure L q) hL hMeas hCompl
      refine ⟨h1, h2, h3, h4, fun δ hδ hδ1 U hU ↦ ?_⟩
      have h := ((hOut δ hδ hδ1).2.2 U hU).2
      rwa [hv_eq] at h

/-- **High-probability (`> 1 - 1 / L`) soft-`Generate` `D s²`-bounded tree with raw Chebyshev root
refinement (source buffer `w = μ / (3 log L)`).** Under `μ (⌈log₂ L⌉ + 1) ≤ etaLD · log L` and
`β = 1 / L²` (`L ≥ 2`), constants `C_D, C_B, C_M > 0` depending only on `etaLD` give the sharp
Theorem 5.9 asymptotics `D ≤ exp(C_D (log(L + 2) / μ) S³)`,
`Msoft + xiSoft ≤ C_M (log(L + 2) / μ) S²`, and open-MPO node bond
`(bond + 2)^k ≤ exp(C_B (log³(L + 2) / μ²) log q · S⁵)`, while every sample in `Good`
(`μ.real Good > 1 - 1 / L`) produces `dim G(x)` orthonormal open-MPS Ritz vectors of energy
`≤ E₀ + (etaLD - μ) + δ` with generator count `M₀ = D s²`. ALVV, arXiv:1602.08828v2, Theorems
`t:aisgaplessefficient` (lines 1424–1437) and `t:alg2` (lines 1869–1878). -/
theorem exists_soft_ld_printed_node_tree_raw_chebyshev_source_buffer_high_prob :
    ∃ K : ℝ, 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∃ C_D C_B C_M : ℝ, 0 < C_D ∧ 0 < C_B ∧ 0 < C_M ∧
      ∀ (L q : ℕ) (μ : ℝ) (_hL : 2 ≤ L) (hq : 2 ≤ q), 0 < μ →
      μ * ((Nat.clog 2 L : ℝ) + 1) ≤ etaLD * Real.log L →
      let w : ℝ := μ / (3 * Real.log L)
      let g := min w 1
      let S := softLDTreeLogScale q g etaLD
      let ell := softLDTreeEll q w etaLD
      let m : ℕ := 4
      let t := 3 * (ell : ℝ)
      let k := ell ^ 2
      let Dc := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
      let D := Dc ^ 2
      let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
      let xiSoft := min 1 (g ^ 4 / (4000000 * (Msoft + 8)))
      let heatWeight := t * (2 : ℝ) ^ (m + 1)
      let clusterBase := 2 * (Real.exp (1 / 3 : ℝ) - 1)
      let order := max 1 ⌈(Real.log (max 1 (((L - 1 : ℕ) : ℝ) ^ 2)) -
        Real.log (Real.log (1 + xiSoft / heatWeight))) / (-Real.log clusterBase)⌉₊
      let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
      let LL := Real.log ((L : ℝ) + 2)
      Real.log (D : ℝ) ≤ C_D * (LL / μ) * S ^ 3 ∧
      (D : ℝ) ≤ Real.exp (C_D * (LL / μ) * S ^ 3) ∧
      Msoft + xiSoft ≤ C_M * (LL / μ) * S ^ 2 ∧
      (((bond + 2) ^ k : ℕ) : ℝ) ≤
        Real.exp (C_B * (LL ^ 3 / μ ^ 2) * Real.log (q : ℝ) * S ^ 5) ∧
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i),
        (∀ i, Φ.term i ≤ 1) →
      let eta := etaLD - 3 * w * Nat.clog 2 L
      let x := eta - 3 * w
      HasSoftLDPrintedNodeTree K etaLD w Φ h0 hq
        (fun _ beta _ _ M0 Good S0 ↦
          beta = 1 / (L : ℝ) ^ 2 →
            intervalSamplingMeasure L q Goodᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
            1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (L : ℝ) ^ 2) ≤
              intervalSamplingMeasure L q Good ∧
            1 - ENNReal.ofReal (1 / (L : ℝ)) < intervalSamplingMeasure L q Good ∧
            1 - 1 / (L : ℝ) < (intervalSamplingMeasure L q).real Good ∧
            ∀ δ : ℝ, 0 < δ → δ < 1 →
              ∀ U ∈ Good,
                HasRawChebyshevRefinedRitzOutput K M0 etaLD x eta (etaLD - x) (etaLD - μ) δ
                  h0 (by omega) (S0 U)) := by
  obtain ⟨K, hK, hout⟩ := exists_soft_ld_printed_node_tree_raw_chebyshev_output
  refine ⟨K, hK, fun etaLD hLD ↦ ?_⟩
  obtain ⟨C_D, C_B, C_M, hCD, hCB, hCM, hasymp⟩ := softLDTree_shrinking_asymptotics etaLD hLD.le
  refine ⟨C_D, C_B, C_M, hCD, hCB, hCM, ?_⟩
  intro L q μ hL hq hμ hμLD w g S ell m t k Dc D Msoft xiSoft heatWeight clusterBase order bond LL
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hw : 0 < w := by dsimp only [w]; positivity
  have hμMax : μ ≤ etaLD := by
    have hmul : μ * Real.log L ≤ etaLD * Real.log L :=
      (mul_le_mul_of_nonneg_left (log_le_clog_add_one hL) hμ.le).trans hμLD
    exact le_of_mul_le_mul_right hmul hlogL
  have hwlo : μ / (12 * LL) ≤ w := by
    have hlogLL : Real.log (L : ℝ) ≤ LL :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) (by linarith)
    dsimp only [w, LL]
    exact div_le_div_of_nonneg_left hμ.le (by positivity) (by linarith only [hlogL, hlogLL])
  obtain ⟨hlogD, hDexp, hMxi, hbond⟩ := hasymp L q μ w hL hq hμ hμMax hw hwlo
  refine ⟨hlogD, hDexp, hMxi, hbond, ?_⟩
  intro Φ h0 h1 eta x
  have hdepth1 : 3 * w * ((Nat.clog 2 L : ℝ) + 1) ≤ etaLD := by
    rw [show 3 * w * ((Nat.clog 2 L : ℝ) + 1) =
        μ * ((Nat.clog 2 L : ℝ) + 1) / Real.log L by dsimp only [w]; field_simp [hlogL.ne'],
      div_le_iff₀ hlogL]
    exact hμLD
  have hdepth : 3 * w * (Nat.clog 2 L : ℝ) ≤ etaLD := by linarith only [hdepth1, hw]
  have hx0 : 0 ≤ x := by dsimp only [x, eta]; linarith only [hdepth1]
  have hxlt : x < eta := by dsimp only [x]; linarith only [hw]
  exact (hout etaLD hLD L q w hq hw hdepth x hx0 hxlt Φ h0 h1).mono hLD
    fun _ beta _ _ _ Good _ _ _ hMeas hCompl _ hOut hbeq ↦ by
      subst hbeq
      obtain ⟨h1, h2, h3, h4⟩ :=
        one_sub_inv_lt_probMeasure_of_inv_sq_compl_le (intervalSamplingMeasure L q) hL hMeas hCompl
      exact ⟨h1, h2, h3, h4, fun δ hδ hδ1 U hU ↦
        hasRawChebyshevRefinedRitzOutput_mono_energy ((hOut δ hδ hδ1).2.2 U hU).2 (by
          have hbuf := source_buffer_le_window_shortening hL hμ.le
          dsimp only [x, eta, w]; linarith only [hbuf])⟩

end SoftLDPrintedNodeTreeOutput

end TNLean.MPS.AreaLaw.ALVV
