/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDIntervalFamily
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLDTreeParameters
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.CanonicalWordTrimTree
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.FullIntervalViability
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IndependentIntervalProbability
import QICLean.Analysis.Parameter.ViableRefinementParameters
import QICLean.Probability.Sampling.ViableSubspaceMinimum
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.ShortRegionViableFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeAsymptotics
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.MergeRounds
import QICLean.Analysis.Parameter.ViableNodeSamplingParameters
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank
import TNLean.Algebra.MinEigenvalueOrder

/-!
# Low-density `D s²`-bounded merge tree with fourth-order soft-truncated `Generate` MPO families

This module builds the `D s²`-bounded low-density canonical merge tree directly from the literal
fourth-order soft-truncated `Generate` MPO family (`m = 4`, `t = 3 ℓ`, `k = ℓ²`) constructed in
`SoftLDTreeFamily`.

As in Figure `fig:algo1` (lines 1621–1643), the tree begins with single sites, each keeping its
whole space `ℂ^q`, and merges at every interval `[p, r)` of two or more sites. The merge at
`[p, r)` operates with a family of `N J ≤ D = Dc²` matrices `W J i` acting on `[p, r)` such that:
- every operator `W J i` carries an explicit open-boundary MPO bond certificate
  `IsOpenMPS (r - p) (q * q) ((bond + 2)^k)` with
  `(bond + 2)^k ≤ exp(11 ℓ² (10 log(L + 2) + 101 S) log q)`;
- the family satisfies `IsSoftLDIntervalWordFamily`: `1 / 10000`-accurate window bracketing,
  strict contraction `D⁶ Δ < 10⁻⁵`, and multi-round word-power viability improvement for every
  `0 ≤ η ≤ η_LD`;
- on an interval of more than `4 ℓ` sites it is the soft-truncated Chebyshev family and satisfies
  `IsSoftLDLongIntervalWordFamily`, chosen before every admissible regional energy estimate
  `pc : Fin 5 → ℝ` (`e_j - 10 ≤ pc_j ≤ e_j`); on a shorter interval it consists of matrix units;
- running `c = ⌈log_D s⌉` rounds of `canonicalWordTrimOperation` with uniform bandwidth-free
  reference bond `Dref = rG² ⌊exp Etree⌋` yields unconditional node dimension bound
  `count = D^c s ≤ M₀ = D s²` and a Borel event `Good` of failure at most `(L - 1) β`, for every
  trimming radius `0 ≤ ξ ≤ 1 / (1000 Dref √(L + 1))`. At `ξ = 0` nothing is trimmed
  (`canonicalSampledIntervalWordTrim_zero`), and each merge is the procedure Merge of lines
  739–743, which the source uses under low density (lines 1630 and 1873).

High-probability raw Chebyshev root refinement and orthonormal open-MPS Ritz extraction are
derived from `HasSoftLDPrintedNodeTree` in `SoftLDPrintedNodeTreeOutput.lean`.

This supports ALVV, arXiv:1602.08828v2, Theorem `t:aisgaplessefficient` (lines 1424–1437) and
Theorem 6.3 (`t:alg2`, lines 1869–1878).

**Local fix (sampling and lower-estimate convention):** `β` and `s` parametrize sampling
(`β = 1 / L²` gives `> 1 - 1 / L` in `SoftLDPrintedNodeTreeOutput`); soft-truncation centers
satisfy the one-sided lower-estimate convention `e_j - 10 ≤ pc_j ≤ e_j`. See
`docs/paper-gaps/alvv16_low_energy_family_scope.tex` and
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`.

**Scope restriction (local dimension and running time):** the statements assume `q ≥ 2` and assert
no running-time or query-complexity bound. See
`docs/paper-gaps/alvv16_low_energy_family_scope.tex`,
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`, and
`docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

@[expose] public section

open ManyBody (interval)
open MeasureTheory
open scoped MatrixOrder ComplexOrder ENNReal

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw Matrix

section SoftLDPrintedNodeTreeDefinition

/-- Canonical `D s²`-bounded low-density merge tree powered by literal fourth-order soft-truncated
`Generate` MPO families (`m = 4`, `t = 3 ℓ`, `k = ℓ²`, `D = Dc²`), with single sites as leaves.
Every interval `[p, r)` of two or more sites carries `N J ≤ D` matrices `W J i` with explicit
open-boundary MPO bond certificate `IsOpenMPS (r - p) (q * q) ((bond + 2)^k)` satisfying
`IsSoftLDIntervalWordFamily`, and `IsSoftLDLongIntervalWordFamily` if `4 ℓ < r - p`; uniform
tree reference bond `Dref = rG² ⌊exp Etree⌋`; and, for every trimming radius
`0 ≤ ξ ≤ 1 / (1000 Dref √(L + 1))`, unconditional node dimension bound
`count = D^c s ≤ M₀ = D s²`, Borel viability event `Good` (`μ(Goodᶜ) ≤ (L - 1) β`,
`μ(Good) ≥ 1 - (L - 1) β`), and post-tree clause `P`. ALVV, arXiv:1602.08828v2, Theorems
`t:aisgaplessefficient` (lines 1424–1437) and `t:alg2` (lines 1869–1878). -/
def HasSoftLDPrintedNodeTree {L q : ℕ} (K etaLD w : ℝ)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (hq : 2 ≤ q)
    (P : (Dref : ℕ) → (beta : ℝ) → 0 < beta → beta < 1 → (M0 : ℕ) →
      (Good : Set (IntervalSamplingChoices L q)) →
      (S0 : IntervalSamplingChoices L q →
        Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) → Prop) : Prop :=
  let g := min w 1
  let S := fourthOrderLogScale q g etaLD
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
  let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  let hRaw : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
    hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
  let rG := Module.finrank ℂ (G etaLD)
  100 ≤ ell ∧
    2 ≤ D ∧
    Real.log (D : ℝ) ≤ 1162 * (ell : ℝ) * S ∧
    (D : ℝ) ≤ Real.exp (1162 * (ell : ℝ) * S) ∧
    Msoft + xiSoft ≤ 31 * (ell : ℝ) ∧
    (((bond + 2) ^ k : ℕ) : ℝ) ≤
      Real.exp (11 * (ell : ℝ) ^ 2 * (10 * Real.log ((L : ℝ) + 2) + 101 * S) *
        Real.log (q : ℝ)) ∧
    let target := fun p r : ℕ ↦ G (etaLD - 3 * w * Nat.clog 2 (r - p))
    ∃ (N : LongIntervalIndex L 1 → ℕ)
      (W : ∀ J : LongIntervalIndex L 1,
        Fin (N J) → Matrix (interval L J.val.1 J.val.2 → Fin q)
          (interval L J.val.1 J.val.2 → Fin q) ℂ),
      (∀ J, N J ≤ D) ∧
      (∀ (J : LongIntervalIndex L 1) (i : Fin (N J)),
        let eJ := intervalShiftOrderIso J.property.1 J.property.2.1
        IsOpenMPS (J.val.2 - J.val.1) (q * q) ((bond + 2) ^ k) (fun z ↦ W J i
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (z (eJ.symm v))).1)
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (z (eJ.symm v))).2))) ∧
      (∀ J : LongIntervalIndex L 1,
        IsSoftLDIntervalWordFamily hq w etaLD J.val.1 J.val.2 Φ h0 (W J)) ∧
      (∀ J : LongIntervalIndex L 1, 4 * ell < J.val.2 - J.val.1 →
        IsSoftLDLongIntervalWordFamily hq w etaLD J.val.1 J.val.2 Φ h0 (W J)) ∧
      let F : ∀ J : LongIntervalIndex L 1,
          Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
            EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) :=
        fun J i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := interval L J.val.1 J.val.2 → Fin q) (W J i)
      let Etree := uniformLDBasisLogBound K L q rG etaLD (3 * w) (1 / 10000)
      let Btree := ⌊Real.exp Etree⌋₊
      let Dref := rG ^ 2 * Btree
      1 ≤ Btree ∧ Real.log (Btree : ℝ) ≤ Etree ∧
      1 ≤ Dref ∧ Real.log (Dref : ℝ) ≤ 2 * Real.log (rG : ℝ) + Etree ∧
      ∀ xi : ℝ, 0 ≤ xi → xi ≤ 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1)) →
      ∀ beta : ℝ, (hbeta0 : 0 < beta) → (hbeta1 : beta < 1) →
      let A_s := 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)
      let s := Nat.ceil (4096 * (rG : ℝ) * A_s)
      let c := Nat.clog D s
      let count := D ^ c * s
      let M0 := D * s ^ 2
      let Good := canonicalWordTrimTreeGoodOfTargets le_rfl N F c s xi target (3 / 200)
      (s : ℝ) ≤ 4097 * (rG : ℝ) * A_s ∧
      count ≤ M0 ∧
      (∀ (U : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
        Module.finrank ℂ (balancedIntervalSpace (canonicalWordTrimOperation N F c s xi U)
          1 le_rfl p r) ≤ count) ∧
      MeasurableSet Good ∧
      intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
      1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ≤
        intervalSamplingMeasure L q Good ∧
      P Dref beta hbeta0 hbeta1 M0 Good (fun U ↦
        balancedIntervalSpace (canonicalWordTrimOperation N F c s xi U) 1 le_rfl 0 L)

/-- Monotonicity of the post-tree conclusion in `HasSoftLDPrintedNodeTree`, exposing the positive
root generator envelope `1 ≤ M₀`, root dimension bound `dim (S0 U) ≤ M₀`, Borel measurability and
failure bound of `Good`, and root `3 / 200`-closeness on `Good`. Auxiliary to ALVV,
arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
theorem HasSoftLDPrintedNodeTree.mono {L q : ℕ} {K etaLD w : ℝ} (hLD : 0 < etaLD)
    {Φ : ManyBody.BondInteraction L q} {h0 : ∀ i, 0 ≤ Φ.term i} {hq : 2 ≤ q}
    {P Q} (h : HasSoftLDPrintedNodeTree K etaLD w Φ h0 hq P)
    (hPQ : ∀ Dref beta h0b h1b M0 Good S0,
      1 ≤ M0 →
      (∀ U, Module.finrank ℂ (S0 U) ≤ M0) →
      MeasurableSet Good →
      intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta →
      (∀ U ∈ Good,
        let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
        let hRaw : Φ.hamiltonian.IsHermitian :=
          (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
        Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q (S0 U))
          (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
            (minEigenvalue hRaw + (etaLD - 3 * w * Nat.clog 2 L)))) →
      P Dref beta h0b h1b M0 Good S0 →
      Q Dref beta h0b h1b M0 Good S0) :
    HasSoftLDPrintedNodeTree K etaLD w Φ h0 hq Q := by
  obtain ⟨hell, hD2, hlogD, hDexp, hMxi, hbond, N, W, hN, hWbond, hpre, hlong,
    hBtree, hlogBtree, hDref, hlogDref, hbeta⟩ := h
  refine ⟨hell, hD2, hlogD, hDexp, hMxi, hbond, N, W, hN, hWbond, hpre, hlong,
    hBtree, hlogBtree, hDref, hlogDref, fun xi hxi0 hxi1 beta h0b h1b ↦ ?_⟩
  obtain ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, hP⟩ := hbeta xi hxi0 hxi1 beta h0b h1b
  refine ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc,
    hPQ _ beta h0b h1b _ _ _ ?_ ?_ hMeas hCompl ?_ hP⟩
  · let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
    let hRaw : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let rG := Module.finrank ℂ (Submodule.spectralSpanLE
      hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + etaLD))
    let ell := softLDTreeEll q w etaLD
    let k := ell ^ 2
    let D := ((4 * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))) ^ 2
    have hD1 : 1 ≤ D := Nat.le_of_lt (lt_of_lt_of_le (by decide : 1 < 2) hD2)
    have hrG1 : 1 ≤ rG :=
      Submodule.one_le_finrank_iff.mpr (hRaw.spectralSpanLE_minEigenvalue_add_ne_bot hLD.le)
    have hs1 : 1 ≤ Nat.ceil (4096 * (rG : ℝ) *
        (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta))) := by
      have h1 : 0 ≤ Real.log (rG : ℝ) := Real.log_nonneg (by exact_mod_cast hrG1)
      have h2 : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
      have h3 : 0 ≤ Real.log (1 / beta) := Real.log_nonneg ((one_le_div h0b).2 h1b.le)
      have hrGR : (1 : ℝ) ≤ rG := by exact_mod_cast hrG1
      exact Nat.one_le_ceil_iff.mpr (by nlinarith only [h1, h2, h3, hrGR])
    have h := Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hD1 (pow_pos hs1 2)).ne'
    with_reducible exact h
  · exact fun U ↦ (hfin U 0 L (Nat.zero_le L) le_rfl).trans hcountLe
  · exact fun U hU ↦ (isViable_fullInterval_iff_isCloseTo _ _).mp
      (by simpa only [Nat.sub_zero] using hU.1)

end SoftLDPrintedNodeTreeDefinition

section SoftLDPrintedNodeTreeFailure

/-- **Failure probability of one merge under low density.** Let `S₁`, `S₂` be spaces on the two
halves of an interval of at least two sites, of dimension at most `D^c s` and viable up to
`3 / 200` for the targets of the halves. Sampling `s` vectors of their tensor product, applying all
words of length `c` in a family that improves viability, and trimming, gives a space that is viable
up to `3 / 200` for the target of the interval, except with probability `β`. Supporting ALVV,
arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
theorem rankUnitaryHaar_soft_ld_node_failure_le {L q : ℕ} {etaLD w beta xi : ℝ} {Dref : ℕ}
    (hLD : 0 < etaLD) (hq : 2 ≤ q) (hw : 0 < w)
    (hdepth : 3 * w * (Nat.clog 2 L : ℝ) ≤ etaLD)
    (hbeta : 0 < beta) (hbeta1 : beta < 1)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (hDref : 1 ≤ Dref)
    (hUref :
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      ∀ m : ℕ, 1 ≤ m → m ≤ Nat.clog 2 L →
        ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
          Submodule.IsCloseTo (1 / 10000 : ℝ) (G (etaLD - 3 * w * (m : ℝ))) U ∧
          Submodule.IsCloseTo (1 / 10000 : ℝ) U (G (etaLD - 3 * w * (m : ℝ))) ∧
          ∀ y ∈ U, IsOpenMPS L q Dref (fun z ↦ y z))
    (hxi0 : 0 ≤ xi) (hxi : xi ≤ 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1)))
    {p r : ℕ} (hrL : r ≤ L) (hlong : 1 < r - p) {n : ℕ}
    (W : Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ)
    (hF : IsSoftLDIntervalWordFamily hq w etaLD p r Φ h0 W)
    (hpk : p ≤ p + (r - p) / 2) (hkr : p + (r - p) / 2 ≤ r) :
    let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
    let hRaw : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
      hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
    ∀ rG : ℕ, Module.finrank ℂ (G etaLD) ≤ rG →
    let ell := softLDTreeEll q w etaLD
    let D : ℕ := ((4 * ell ^ 2 + 1) * (q * ell ^ 2) ^ (36 * ell + 4 * (ell ^ 2 / ell))) ^ 2
    let s := Nat.ceil (4096 * (rG : ℝ) *
      (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)))
    let power := Nat.clog D s
    let target := fun p r : ℕ ↦ G (etaLD - 3 * w * Nat.clog 2 (r - p))
    let F' := fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := interval L p r → Fin q) (W i)
    ∀ (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L p (p + (r - p) / 2) → Fin q)))
      (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L (p + (r - p) / 2) r → Fin q))),
      Submodule.IsViable (3 / 200) S1 ((target p (p + (r - p) / 2)).map
        (Entropy.regionTensorCoordinates q (interval L _ _)).toLinearEquiv.toLinearMap) →
      Submodule.IsViable (3 / 200) S2 ((target (p + (r - p) / 2) r).map
        (Entropy.regionTensorCoordinates q (interval L _ _)).toLinearEquiv.toLinearMap) →
      Module.finrank ℂ S1 ≤ D ^ power * s → Module.finrank ℂ S2 ≤ D ^ power * s →
      Matrix.rankUnitaryHaar (Fintype.card (interval L p r → Fin q))
        {v | ¬Submodule.IsViable (3 / 200)
          (canonicalSampledIntervalWordTrim L q p r F' power s xi
            (adjacentIntervalMerge L q p (p + (r - p) / 2) r hpk hkr S1 S2) v)
          ((target p r).map
            (Entropy.regionTensorCoordinates q (interval L _ _)).toLinearEquiv.toLinearMap)} ≤
        ENNReal.ofReal beta := by
  classical
  intro config hRaw G rG hrG_le ell D s power target F' S1 S2 hS1 hS2 hd1 hd2
  let : Nonempty (Fin L → Fin q) := config
  obtain ⟨-, -, hD2, -⟩ := softLDTree_parameter_summary (L := L) hq hw hLD.le
  change 2 ≤ D at hD2
  have hrG : 1 ≤ rG :=
    (Submodule.one_le_finrank_iff.mpr
      (hRaw.spectralSpanLE_minEigenvalue_add_ne_bot hLD.le)).trans hrG_le
  obtain ⟨hs, _, htail, hfailure⟩ := Real.viable_node_uniform_sampling_size hD2 hrG hbeta hbeta1.le
  have hs2 : 2 ≤ s := two_le_uniform_sample_size (by omega) hrG hbeta hbeta1.le
  obtain ⟨hc1, hsc, -, hcountsq⟩ := merge_single_base_printed_node_bounds hD2 hs2
  have hGmono {u v : ℝ} (huv : u ≤ v) : G u ≤ G v :=
    Submodule.spectralSpanLE_mono_cutoff hRaw.eigenvectorBasis hRaw.eigenvalues (by
        linarith only [config, hRaw, huv])
  obtain ⟨hleft, hright⟩ := clog_two_half_add_one_le (n := r - p) (by omega)
  obtain ⟨Klev, hKlev⟩ : ∃ Klev, Nat.clog 2 (r - p) = Klev + 1 :=
    ⟨Nat.clog 2 (r - p) - 1, by omega⟩
  have hKL' : Klev + 1 ≤ Nat.clog 2 L := by
    have := Nat.clog_mono_right 2 (show r - p ≤ L by omega); omega
  let etaJ := etaLD - 3 * w * Klev
  have hbuffer : 3 * w ≤ etaJ := by
    have hmul : 3 * w * ((Klev : ℝ) + 1) ≤ 3 * w * (Nat.clog 2 L : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hKL') (by positivity)
    dsimp only [etaJ]; linarith only [hdepth, hmul]
  have hetaLD : etaJ ≤ etaLD := by
    have h0K : 0 ≤ 3 * w * (Klev : ℝ) := by positivity
    dsimp only [etaJ]; linarith only [h0K]
  have hchild (u v : ℕ) (huv : Nat.clog 2 (v - u) + 1 ≤ Nat.clog 2 (r - p)) :
      G etaJ ≤ target u v := hGmono (by
    have hmul : 3 * w * (Nat.clog 2 (v - u) : ℝ) ≤ 3 * w * (Klev : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : _ ≤ Klev)) (by positivity)
    dsimp only [etaJ]; linarith only [hmul])
  have hS1' := hS1.of_target_le (Submodule.map_mono (hchild p (p + (r - p) / 2)
    (by simpa only [Nat.add_sub_cancel_left] using hleft)))
  have hS2' := hS2.of_target_le (Submodule.map_mono (hchild (p + (r - p) / 2) r
    (by simpa only [show r - (p + (r - p) / 2) = (r - p) - (r - p) / 2 by omega]
      using hright)))
  obtain ⟨Thi, Tlo, Delta, hDelta, _, hupper, hlower, htrade, himprove⟩ :=
    hF etaJ (by linarith only [hbuffer, hw]) hetaLD
  let RC := Entropy.regionTensorCoordinates q (interval L p r)
  have hbad := rankUnitaryHaar_canonical_interval_word_image_failure_le_of_nested_base
    hpk hkr hD2 hs hc1 hsc (G etaJ) (G (etaJ - 3 * w)) Thi Tlo
    (hRaw.spectralSpanLE_minEigenvalue_add_ne_bot (by linarith only [hbuffer, hw]))
    le_rfl hupper hlower hDelta htrade.le F'
    himprove S1 S2 hS1' hS2' hd1 hd2
  have hdimThi : Module.finrank ℂ (Thi.map RC.toLinearEquiv.toLinearMap) ≤ rG := by
    rw [LinearEquiv.finrank_map_eq]
    have hThi := hupper.finrank_le (by norm_num)
    replace hThi : Module.finrank ℂ Thi ≤ Module.finrank ℂ (G etaJ) := by
      with_reducible exact hThi
    exact (hThi.trans (Submodule.finrank_mono (hGmono hetaLD))).trans hrG_le
  have hQ : Module.finrank ℂ (adjacentIntervalMerge L q p (p + (r - p) / 2) r hpk hkr S1 S2) ≤
      D ^ 12 * s ^ 6 :=
    ((finrank_adjacentIntervalMerge_le hpk hkr S1 S2).trans
      (Nat.mul_le_mul hd1 hd2)).trans hcountsq
  refine (measure_mono ?_).trans (hbad.trans (ENNReal.ofReal_le_ofReal
    (((samplingFailureBound_mono_dim hdimThi).trans (hfailure _ hQ)).trans htail)))
  intro u hfail himage
  apply hfail
  with_reducible_and_instances obtain ⟨Uref, hGU, hUG, hUMPS⟩ := hUref (Klev + 1) (by omega) hKL'
  rw [show etaLD - 3 * w * ((Klev + 1 : ℕ) : ℝ) = etaJ - 3 * w by
    dsimp only [etaJ]; push_cast; ring] at hGU hUG
  have hsmall : Submodule.IsViable (1 / 400 : ℝ)
      (⨆ i, (canonicalIntervalRangeSample L q p r s
        (adjacentIntervalMerge L q p (p + (r - p) / 2) r hpk hkr S1 S2) u).map
          (wordFamily F' power i).toLinearMap)
      ((G (etaJ - 3 * w)).map RC.toLinearEquiv.toLinearMap) := by
    rw [iSup_map_wordFamily]
    exact Submodule.IsCloseTo.of_le himage (by norm_num)
  have hT : G (etaJ - 3 * w) = target p r :=
    congrArg G (by dsimp only [etaJ]; rw [hKlev]; push_cast; ring)
  rw [← hT]
  rcases hxi0.eq_or_lt with rfl | hxipos
  · rw [canonicalSampledIntervalWordTrim_zero]
    exact Submodule.IsCloseTo.of_le hsmall (by norm_num)
  unfold canonicalSampledIntervalWordTrim intervalFamilyTrimStep
  dsimp only
  refine Submodule.IsCloseTo.of_le (isViable_intervalTrimSubspace_of_reference hDref
    (by norm_num : (0 : ℝ) ≤ 1 / 10000) (by norm_num : (0 : ℝ) ≤ 1 / 400) hxipos hGU hUG
    hUMPS _ hsmall) ?_
  have hbudget := (Real.viable_node_trimming_radius_budget (L := L)
    (D := Dref) (show r - p - 1 ≤ L by omega) hDref).2
  have hscale := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxi (by norm_num :
    (0 : ℝ) ≤ 4)) (Real.sqrt_nonneg (((r - p - 1 : ℕ) : ℝ) * (Dref : ℝ) ^ 2))
  linarith only [hbudget, hscale]

/-- The number `D^c s` of operators applied to a sample in one merge, with `c = ⌈log_D s⌉`, is
at most `D s²` and at least the dimension of the spaces of the leaves. Supporting ALVV,
arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
theorem soft_ld_node_count_bounds {q width rG : ℕ} {etaLD w beta : ℝ} (hLD : 0 ≤ etaLD)
    (hq : 2 ≤ q) (hw : 0 < w) (hrG : 1 ≤ rG) (hbeta : 0 < beta) (hbeta1 : beta < 1)
    (hwidth4 : width ≤ 4 * softLDTreeEll q w etaLD) :
    let ell := softLDTreeEll q w etaLD
    let D : ℕ := ((4 * ell ^ 2 + 1) * (q * ell ^ 2) ^ (36 * ell + 4 * (ell ^ 2 / ell))) ^ 2
    let s := Nat.ceil (4096 * (rG : ℝ) *
      (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)))
    let count := D ^ Nat.clog D s * s
    1 ≤ count ∧ count ≤ D * s ^ 2 ∧ q ^ width ≤ count := by
  intro ell D s count
  obtain ⟨hell100, hDc2, hD2, _⟩ := softLDTree_parameter_summary (L := 0) hq hw hLD
  change 2 ≤ D at hD2
  have hs2 : 2 ≤ s := two_le_uniform_sample_size (by omega) hrG hbeta hbeta1.le
  obtain ⟨hc1, -, hcountPrinted, -⟩ := merge_single_base_printed_node_bounds hD2 hs2
  refine ⟨Nat.mul_pos (pow_pos (by omega) _) (by omega), hcountPrinted, ?_⟩
  have hk1 : 1 ≤ ell ^ 2 := Nat.one_le_pow 2 ell (by omega)
  have hq4 : q ^ width ≤ (4 * ell ^ 2 + 1) * (q * ell ^ 2) ^ (36 * ell + 4 * (ell ^ 2 / ell)) :=
    (Nat.pow_le_pow_right (by omega) (show width ≤ 8 * ell by dsimp only [ell]; omega)).trans
      (precenter_count_ge_collar_factor q 4 (ell ^ 2) ell (by omega) hk1)
  have hqD : q ^ width ≤ D :=
    hq4.trans (by dsimp only [D]; nlinarith only [hDc2])
  exact (hqD.trans (Nat.le_self_pow (by omega) D)).trans (Nat.le_mul_of_pos_right _ (by omega))

/-- The canonical merge tree of soft low-density word families, for any families with the count
bound and the improving property of the soft-truncated `Generate` procedure, any leaf width
`1 ≤ width ≤ 4 ℓ`, any reference bond `Dref` and any trimming radius
`0 ≤ ξ ≤ 1 / (1000 Dref √(L + 1))`: numerical node bounds, Borel measurability of the good
event, failure probability at most `(L - 1) β`, and the unconditional dimension
bound at every node. Supporting ALVV, arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
theorem soft_ld_tree_good_of_word_families {L q width : ℕ} {etaLD w beta xi : ℝ} {Dref : ℕ}
    (hLD : 0 < etaLD) (hq : 2 ≤ q) (hw : 0 < w)
    (hdepth : 3 * w * (Nat.clog 2 L : ℝ) ≤ etaLD)
    (hbeta : 0 < beta) (hbeta1 : beta < 1)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (hDref : 1 ≤ Dref)
    (hUref :
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      ∀ m : ℕ, 1 ≤ m → m ≤ Nat.clog 2 L →
        ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
          Submodule.IsCloseTo (1 / 10000 : ℝ) (G (etaLD - 3 * w * (m : ℝ))) U ∧
          Submodule.IsCloseTo (1 / 10000 : ℝ) U (G (etaLD - 3 * w * (m : ℝ))) ∧
          ∀ y ∈ U, IsOpenMPS L q Dref (fun z ↦ y z))
    (hxi0 : 0 ≤ xi) (hxi : xi ≤ 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1)))
    (hwidth : 1 ≤ width) (hwidth4 : width ≤ 4 * softLDTreeEll q w etaLD)
    {N : LongIntervalIndex L width → ℕ}
    (W : ∀ J : LongIntervalIndex L width,
      Fin (N J) → Matrix (interval L J.val.1 J.val.2 → Fin q)
        (interval L J.val.1 J.val.2 → Fin q) ℂ)
    (hN : ∀ J, N J ≤ ((4 * softLDTreeEll q w etaLD ^ 2 + 1) *
      (q * softLDTreeEll q w etaLD ^ 2) ^ (36 * softLDTreeEll q w etaLD +
        4 * (softLDTreeEll q w etaLD ^ 2 / softLDTreeEll q w etaLD))) ^ 2)
    (hpre : ∀ J, IsSoftLDIntervalWordFamily hq w etaLD J.val.1 J.val.2 Φ h0 (W J)) :
    let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
    let hRaw : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
      hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
    let rG := Module.finrank ℂ (G etaLD)
    let ell := softLDTreeEll q w etaLD
    let D : ℕ := ((4 * ell ^ 2 + 1) * (q * ell ^ 2) ^ (36 * ell + 4 * (ell ^ 2 / ell))) ^ 2
    let s := Nat.ceil (4096 * (rG : ℝ) *
      (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)))
    let power := Nat.clog D s
    let count := D ^ power * s
    let F : ∀ J : LongIntervalIndex L width,
        Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
          EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) :=
      fun J i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := interval L J.val.1 J.val.2 → Fin q) (W J i)
    let target := fun p r : ℕ ↦ G (etaLD - 3 * w * Nat.clog 2 (r - p))
    let Good := canonicalWordTrimTreeGoodOfTargets hwidth N F power s xi target (3 / 200)
    (1 ≤ count ∧ count ≤ D * s ^ 2 ∧ q ^ width ≤ count) ∧
      MeasurableSet Good ∧
      intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
      ∀ (U : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
        Module.finrank ℂ (balancedIntervalSpace (canonicalWordTrimOperation N F power s xi U)
          width hwidth p r) ≤ count := by
  classical
  intro config hRaw G rG ell D s power count F target Good
  let : Nonempty (Fin L → Fin q) := config
  have hrG : 1 ≤ rG :=
    Submodule.one_le_finrank_iff.mpr (hRaw.spectralSpanLE_minEigenvalue_add_ne_bot hLD.le)
  obtain ⟨hcount1, hcountPrinted, hleaf⟩ :=
    soft_ld_node_count_bounds hLD.le hq hw hrG hbeta hbeta1 hwidth4
  have hxi1 : xi ≤ 1 := hxi.trans (treeTrimRadius_le_one hDref)
  have hGoodMeas : MeasurableSet Good :=
    measurableSet_canonicalWordTrimTreeGoodOfTargets hwidth N F power s xi target (3 / 200)
  have hGoodCompl : intervalSamplingMeasure L q Goodᶜ ≤
      ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta := by
    with_reducible_and_instances
      apply intervalSamplingMeasure_canonicalWordTrimTreeGoodOfTargets_compl_le_of_bound hwidth
        (by omega) N F hN hxi0 hxi1 hleaf le_rfl target (by norm_num)
    intro J
    exact fun hpk hkr ↦ rankUnitaryHaar_soft_ld_node_failure_le hLD hq hw hdepth hbeta hbeta1 Φ h0
      hDref hUref hxi0 hxi J.property.2.1 (by have := J.property; omega) (W J) (hpre J) hpk hkr
      rG le_rfl
  exact ⟨⟨hcount1, hcountPrinted, hleaf⟩, hGoodMeas, hGoodCompl,
    finrank_balancedIntervalSpace_canonicalWordTrimOperation_le_of_bound hwidth (by omega)
      N F hN hxi0 hxi1 hleaf le_rfl⟩

/-- **Success probability of the soft-`Generate` `D s²`-bounded low-density merge tree.** One
universal constant `K > 0` quantified before `etaLD > 0` supplies, for every `K' ≥ K`, `etaLD > 0`,
`q ≥ 2`, `w > 0` with `3 w ⌈log₂ L⌉ ≤ etaLD`, `HasSoftLDPrintedNodeTree`, whose leaves are single
sites: explicit fourth-order open-MPO node families (`m = 4`, `t = 3 ℓ`, `k = ℓ²`,
`N J ≤ D = Dc²`, bond `(bond + 2)^k`) chosen before admissible regional energy
estimates `pc`, unconditional node bound `count = D^c s ≤ D s²`,
uniform reference bond `Dref = rG² ⌊exp Etree⌋`, and joint Borel failure probability at most
`(L - 1) β`. ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` (lines 1424–1437) and
`t:alg2` (lines 1869–1878). -/
theorem exists_soft_ld_printed_node_tree_failure_le :
    ∃ K : ℝ, 0 < K ∧
      ∀ (K' : ℝ), K ≤ K' →
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q : ℕ) (w : ℝ) (hq : 2 ≤ q), 0 < w →
      3 * w * (Nat.clog 2 L : ℝ) ≤ etaLD →
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i),
        (∀ i, Φ.term i ≤ 1) →
      HasSoftLDPrintedNodeTree K' etaLD w Φ h0 hq (fun _ _ _ _ _ _ _ ↦ True) := by
  classical
  obtain ⟨K, hK, htreeRef⟩ := exists_uniform_bandwidth_ld_tree_reference_bond_log_bound
  refine ⟨K, hK, ?_⟩
  intro K' hKK' etaLD hLD L q w hq hw hdepth Φ h0 h1
  unfold HasSoftLDPrintedNodeTree
  intro g S ell m t k Dc D Msoft xiSoft heatWeight clusterBase order bond config hRaw G rG
  have : Nonempty (Fin L → Fin q) := config
  obtain ⟨hell100, _, hD, _, hlogD, hDexp, hMxi, hbond_bound⟩ :=
    softLDTree_parameter_summary (L := L) hq hw hLD.le
  change 2 ≤ D at hD
  refine ⟨hell100, hD, hlogD, hDexp, hMxi, hbond_bound, ?_⟩
  intro target
  have hfam (J : LongIntervalIndex L 1) : ∃ (n : ℕ)
      (W : Fin n → Matrix (interval L J.val.1 J.val.2 → Fin q)
        (interval L J.val.1 J.val.2 → Fin q) ℂ), n ≤ D ∧
      (∀ i, IsOpenMPS (J.val.2 - J.val.1) (q * q) ((bond + 2) ^ k)
        (intervalOperatorVector J.property.1 J.property.2.1 (W i))) ∧
      IsSoftLDIntervalWordFamily hq w etaLD J.val.1 J.val.2 Φ h0 W ∧
      (4 * ell < J.val.2 - J.val.1 →
        IsSoftLDLongIntervalWordFamily hq w etaLD J.val.1 J.val.2 Φ h0 W) :=
    exists_softLDGenerate_interval_family hq hw hLD.le J.property.1 J.property.2.1 Φ h0 h1
  choose N W hN hWbond hpre hlong using hfam
  refine ⟨N, W, hN, hWbond, hpre, hlong, ?_⟩
  intro F Etree Btree Dref
  have hrG : 1 ≤ rG :=
    Submodule.one_le_finrank_iff.mpr (hRaw.spectralSpanLE_minEigenvalue_add_ne_bot hLD.le)
  obtain ⟨hBtree, hlogBtree, hDref, hlogDref, hUref⟩ :=
    htreeRef K' hKK' etaLD hLD L q w (by omega) hw Φ h0 h1
  with_reducible refine ⟨hBtree, hlogBtree, hDref, hlogDref, ?_⟩
  replace hDref : 1 ≤ Dref := by with_reducible exact hDref
  intro xi hxi0 hxi beta hbeta hbeta1 A_s s c count M0 Good
  obtain ⟨_, hscount, _, _⟩ := Real.viable_node_uniform_sampling_size hD hrG hbeta hbeta1.le
  obtain ⟨⟨_, hcountPrinted, -⟩, hGoodMeas, hGoodCompl, hfinrank⟩ :=
    soft_ld_tree_good_of_word_families hLD hq hw hdepth hbeta hbeta1 Φ h0 hDref hUref hxi0 hxi
      le_rfl (by omega) W hN hpre
  exact ⟨hscount, hcountPrinted, hfinrank, hGoodMeas, hGoodCompl,
    one_sub_le_probMeasure_of_compl_le (intervalSamplingMeasure L q) hGoodMeas hGoodCompl, trivial⟩

end SoftLDPrintedNodeTreeFailure

end TNLean.MPS.AreaLaw.ALVV
