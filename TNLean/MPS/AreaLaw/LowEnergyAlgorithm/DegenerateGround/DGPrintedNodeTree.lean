/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalDGFilterTrimming
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.DGConstantNodeParent
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.DGHalfScaleParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.CanonicalWordTrimTree
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IntervalSamplingTree

/-!
# Reaching the printed node bound `D s²` of the degenerate-gap tree via a half-scale family

ALVV, arXiv:1602.08828v2, Theorem `t:alg1`, lines 1777–1818, bounds every node of the merge tree
under Assumption (DG) by `D s²` using `k = ⌈log_D s⌉ / 2` rounds of a family of at most `D²`
operators. When `c = ⌈log_D s⌉` is odd (in particular `c = 1`, where `1 < s < D`), no integer
number of whole rounds of a `D²`-sized family attains both `s ≤ D^{2k}` and `D^{2k} s ≤ D s²`
(`merge_rounds_lt_of_odd`).

This file eliminates the odd-round and `c = 1` gap by introducing a second, half-scale improving
family on every long interval: choosing `A₀` from `Real.exists_dg_scalar_parameters 36 Maug` and
setting `C = 2 A₀ + 2`, `ℓ = ⌈C v² / g⌉₊`, `D = (m ℓ²)^{22 ℓ}` alongside the half-scale window
`ℓ' = ⌈A₀ v² / g⌉₊` and `D' = (m ℓ'²)^{22 ℓ'}` gives `2 ℓ' ≤ ℓ ≤ 3 ℓ'`, hence:

* `D'² ≤ D`, so the half-scale improving family has at most `D'² ≤ D` operators (and applies on
  every interval of length greater than `4 ℓ ≥ 4 ℓ'`), and
* `D⁶ ≤ D'³⁶`, so the stronger Chebyshev budget at `R' = 9 R ≤ 72 ℓ'` yields `D⁶ Δ' ≤ 10⁻⁵`.

Running `c = ⌈log_D s⌉` rounds of the half-scale family at every merge gives node dimension
`count = D^c s ≤ D s²` for **every** `c ≥ 1` (even and odd, including `c = 1`), matching the
printed node bound of Theorem `t:alg1`.

**Local fix (normalized gain and sampling parametrization):** the final raw-filter iteration count
is explicit in the projection target `ρ` (`docs/paper-gaps/alvv16_final_filter_gain.tex`), and the
probabilistic tree uses the union bound `(L - 1) β` with an explicit per-merge failure parameter
`β` (`docs/paper-gaps/alvv16_approximation_parameters.tex`).

**Scope restriction (block leaves, one final trim and capped gap):** leaves are full blocks of
length at most `4 ℓ`; each long node applies one collective trim after its `c` rounds; the
parameters use `g = min γ 1`; the output bond dimension grows with `L` through the trimming
threshold; and no running time is asserted. See
`docs/paper-gaps/alvv16_approximation_parameters.tex`.

## Main results

* `TNLean.MPS.AreaLaw.ALVV.exists_physical_dg_printed_node_tree`: deterministic merge tree with
  every node of dimension at most `D^c s ≤ D s²` for all `c = ⌈log_D s⌉ ≥ 1`.
* `TNLean.MPS.AreaLaw.ALVV.exists_physical_dg_printed_node_tree_ritz_approximation`: refined root
  and Ritz MPS output of the `D s²`-bounded merge tree.
* `TNLean.MPS.AreaLaw.ALVV.exists_physical_dg_canonical_printed_node_tree_failure_le`:
  probabilistic canonical tree with node dimension at most `D^c s ≤ D s²` and joint failure
  probability at most `(L - 1) β`.
-/

open ManyBody (interval)
open Matrix MeasureTheory
open scoped BigOperators TensorProduct ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

/-- **The degenerate-gap merge tree achieving the printed node bound `D s²` for every `c ≥ 1`.**
For a nearest-neighbour chain with `0 ≤ hᵢ ≤ 1` satisfying Assumption (DG), with ground energy `μ`,
ground space `G` of dimension `r` and gap `γ`, every long interval (length `> 4 ℓ`) carries a
half-scale improving family of at most `D'² ≤ D` operators (where `D = (m ℓ²)^{22 ℓ}`,
`m = max (q, 50)`, `ℓ = ⌈C v² / g⌉₊`). Running `c = ⌈log_D s⌉` rounds of this family at every
merge yields node dimension `count = D^c s ≤ D s²` for **all** `c ≥ 1` (even and odd, including
`c = 1`).

Existence form of ALVV, arXiv:1602.08828v2, Theorem `t:alg1`, lines 1777–1818, eliminating the
odd-round / `c = 1` factor-`D` overhead via the half-scale improving family. -/
theorem exists_physical_dg_printed_node_tree :
    ∃ C K : ℝ, 1 ≤ C ∧ 0 < K ∧ ∀ (L q : ℕ),
    ∀ (Φ : ManyBody.BondInteraction L q)
      (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
    0 < gamma →
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
    (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    let rG := Module.finrank ℂ G
    let g := min gamma 1
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
    let epsilonRef : ℝ := 1 / 10000
    let b := 16 + Real.log (1 / g) +
      Real.log (32 * (rG : ℝ) * ((L : ℝ) + 1) / epsilonRef)
    let m := max q 50
    let v := 1 + Real.log (m : ℝ) + Real.log (1 / g)
    let ell : ℕ := Nat.ceil (C * v ^ 2 / g)
    let D := (m * ell ^ 2) ^ (22 * ell)
    ∃ _hell : 21 ≤ ell,
    Real.log (D : ℝ) ≤ 22 * (C + 1) * (6 + 2 * Real.log (C + 1)) / g * v ^ 3 ∧
    ∃ B : ℕ, 1 ≤ B ∧
    Real.log (B : ℝ) ≤
      K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u) *
        (1 + Real.log b) ∧
    let Dref := rG ^ 2 * B
    let xiMax := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
    let width := 4 * ell
    let hwidth : 1 ≤ width := by omega
    ∃ (N : LongIntervalIndex L width → ℕ)
      (F : ∀ J : LongIntervalIndex L width,
        Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
          EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)),
      (∀ J, N J ≤ D) ∧
      ∀ xi : ℝ, 0 < xi → xi ≤ xiMax →
      ∀ (beta : ℝ), 0 < beta → beta < 1 →
      let A := 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)
      let s := Nat.ceil (4096 * (rG : ℝ) * A)
      let c := Nat.clog D s
      let count := D ^ c * s
      (s : ℝ) ≤ 4097 * (rG : ℝ) * A ∧ count ≤ D * s ^ 2 ∧
      ∃ operation : IntervalMergeOperation L q,
        (∀ (J : LongIntervalIndex L width) (j : ℕ) (hpj : J.val.1 ≤ j) (hjr : j ≤ J.val.2)
          (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 j → Fin q)))
          (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L j J.val.2 → Fin q))),
          Submodule.IsViable (3 / 200 : ℝ) S1
            (G.map (Entropy.regionTensorCoordinates q
              (interval L J.val.1 j)).toLinearEquiv.toLinearMap) →
          Submodule.IsViable (3 / 200 : ℝ) S2
            (G.map (Entropy.regionTensorCoordinates q
              (interval L j J.val.2)).toLinearEquiv.toLinearMap) →
          Module.finrank ℂ S1 ≤ count → Module.finrank ℂ S2 ≤ count →
          ∃ U : Matrix.unitaryGroup
            (Fin (Module.finrank ℂ (adjacentIntervalMerge L q
              J.val.1 j J.val.2 hpj hjr S1 S2))) ℂ,
            operation J.val.1 j J.val.2 hpj hjr S1 S2 =
              sampledIntervalTrim L q J.val.1 J.val.2 (F J) c s xi
                (adjacentIntervalMerge L q J.val.1 j J.val.2 hpj hjr S1 S2) U) ∧
        ∀ (p r : ℕ), p ≤ r → r ≤ L →
          let S := balancedIntervalSpace operation width hwidth p r
          Submodule.IsViable (3 / 200 : ℝ) S
            (G.map (Entropy.regionTensorCoordinates q
              (interval L p r)).toLinearEquiv.toLinearMap) ∧
          Module.finrank ℂ S ≤ count ∧
          IsIntervalSpanWithRankBound L q p r count xi S := by
  classical
  obtain ⟨C, hC, hparams⟩ := exists_dg_half_scale_scalar_parameters
  obtain ⟨K, hK, hphysical⟩ := exists_physical_dg_sampled_interval_node_event_of_base
  refine ⟨C, K, hC, hK, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap
    G rG g u epsilonRef b m v ell D
  have hqm : q ≤ m := Nat.le_max_left q 50
  have hm50 : 50 ≤ m := Nat.le_max_right q 50
  have hg : 0 < g := lt_min hgamma (by norm_num)
  have hg1 : g ≤ 1 := min_le_right gamma 1
  obtain ⟨ell', hell'21, hell21, h2ell', hD, hD'sq, hlogD, htrade, htail⟩ :=
    hparams m g hm50 hg hg1
  refine ⟨hell21, hlogD, ?_⟩
  obtain ⟨B, hB, hlogB, hNodes⟩ :=
    hphysical L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  with_reducible refine ⟨B, hB, hlogB, ?_⟩
  intro Dref xiMax width hwidth
  have hG : G ≠ ⊥ := hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl
  have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr hG
  have hq : 1 ≤ q := (by decide : 1 ≤ 2).trans
    (hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu))
  have hDref : 1 ≤ Dref := by
    dsimp only [Dref]
    simpa only [one_mul] using Nat.mul_le_mul (Nat.one_le_pow 2 rG hrG) hB
  let Delta : ℝ := (1 / 100000) / (D : ℝ) ^ 6
  obtain ⟨hbudget, hfilter, hxiMax1⟩ :=
    dg_half_scale_filter_and_xiMax (L := L) hD hDref htrade
  have hell'_le : ell' ≤ ell := by
    dsimp only [ell, v]
    omega
  have hfamilies := fun J : LongIntervalIndex L width ↦
    hNodes m ell' D (ell' : ℝ) Delta hqm hm50 (by omega) (by exact_mod_cast hell'21) hD
      htail hfilter hbudget.le J.val.1 J.val.2 J.property.1 J.property.2.1
      (lt_of_le_of_lt (Nat.mul_le_mul_left 4 hell'_le) J.property.2.2)
  choose N F hN' hEvents using hfamilies
  have hN : ∀ J, N J ≤ D := fun J ↦ (hN' J).trans hD'sq
  refine ⟨N, F, hN, ?_⟩
  intro xi hxi hxiMax beta hbeta hbeta1 A s c count
  have hxi1 : xi ≤ 1 := hxiMax.trans hxiMax1
  obtain ⟨hs, hscount, _htail, _hfailure⟩ :=
    Real.viable_node_uniform_sampling_size hD hrG hbeta hbeta1.le
  obtain ⟨hc1, hsc, hcountPrinted, hcountsq, hleaf⟩ :=
    dg_printed_node_round_bounds hq hqm hell21 hrG hbeta hbeta1 hD
  have htree := exists_balanced_sampled_interval_tree_of_power_bound hwidth hq hD hrG G hxi hxi1
    N F hN hbeta hbeta1 c count
  obtain ⟨operation, hliteral, hspaces⟩ := htree hcountsq le_rfl hleaf (by
    intro J j hpj hjr S1 S2 hS1 hS2 hd1 hd2
    obtain ⟨Good, -, hbad, hout⟩ :=
      hEvents J xi hxi (by with_reducible exact hxiMax) c s hc1 hs hsc j hpj hjr S1 S2 hS1 hS2
        hd1 hd2
    with_reducible exact ⟨Good, hbad, hout⟩)
  exact ⟨hscount, hcountPrinted, operation, hliteral, hspaces⟩

/-- **The refined root of the `D s²`-bounded degenerate-gap tree.** Combines
`exists_physical_dg_printed_node_tree` with the automatic raw-filter-and-trim refinement and Ritz
extraction to produce an `r`-dimensional space of matrix product states mutually `η/2`-close to
`G`, with every tree node bounded by `count = D^c s ≤ D s²` for all `c = ⌈log_D s⌉ ≥ 1`.

Existence form of ALVV, arXiv:1602.08828v2, Theorem `t:alg1`, lines 1777–1818, attaining the
printed node bound `D s²` for all `c ≥ 1` via the half-scale improving family. -/
theorem exists_physical_dg_printed_node_tree_ritz_approximation :
    ∃ C Ktree Kref : ℝ, 1 ≤ C ∧ 0 < Ktree ∧ 0 < Kref ∧ ∀ (L q : ℕ),
    ∀ (Φ : ManyBody.BondInteraction L q)
      (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
    0 < gamma →
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
    (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    let rG := Module.finrank ℂ G
    let g := min gamma 1
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
    let A := ‖H‖ - mu
    let cGap := gamma / A
    let Kraw := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) (1 - ‖H‖⁻¹ • H)
    let epsilonTree : ℝ := 1 / 10000
    let btree := 16 + Real.log (1 / g) +
      Real.log (32 * (rG : ℝ) * ((L : ℝ) + 1) / epsilonTree)
    let m := max q 50
    let v := 1 + Real.log (m : ℝ) + Real.log (1 / g)
    let ell : ℕ := Nat.ceil (C * v ^ 2 / g)
    let Dfilter := (m * ell ^ 2) ^ (22 * ell)
    ∃ _hell : 21 ≤ ell,
    Real.log (Dfilter : ℝ) ≤
      22 * (C + 1) * (6 + 2 * Real.log (C + 1)) / g * v ^ 3 ∧
    ∃ Btree : ℕ, 1 ≤ Btree ∧
    Real.log (Btree : ℝ) ≤
      Ktree * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * btree ^ (3 / 4 : ℝ) * u) *
        (1 + Real.log btree) ∧
    let Dtree := rG ^ 2 * Btree
    let width := 4 * ell
    let hwidth : 1 ≤ width := by omega
    ∃ (Nfam : LongIntervalIndex L width → ℕ)
      (F : ∀ J : LongIntervalIndex L width,
        Fin (Nfam J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
          EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)),
      (∀ J, Nfam J ≤ Dfilter) ∧
      ∀ eta : ℝ, 0 < eta →
      let rho := eta * gamma / (2 * A + eta * gamma)
      let n := Nat.ceil (4 / cGap * Real.log (1 / rho)) + 1
      let epsilonRef := cGap ^ 2 * rho / 32768
      let bref := 16 + Real.log (1 / g) +
        Real.log (32 * (rG : ℝ) * ((L : ℝ) + 1) / epsilonRef)
      ∃ B : ℕ, 1 ≤ B ∧
      Real.log (B : ℝ) ≤
        Kref * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * bref ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log bref) ∧
      let b := rG ^ 2 * B
      let Dcommon := max Dtree b
      let N := Nat.ceil (100 * (Dfilter : ℝ) ^ 12 / (cGap * rho))
      let xi := 1 / (1000 * ((Dcommon * N : ℕ) : ℝ) * Real.sqrt ((L : ℝ) + 1))
      ∃ Uref : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
        Module.finrank ℂ Uref = rG ∧
        Submodule.IsCloseTo epsilonRef Uref G ∧ Submodule.IsCloseTo epsilonRef G Uref ∧
        (∀ w ∈ Uref, IsOpenMPS L q b (fun x ↦ w x)) ∧
        0 < xi ∧
        xi ≤ 1 / (1000 * (Dtree : ℝ) * Real.sqrt ((L : ℝ) + 1)) ∧
        Real.sqrt ((L : ℝ) * (rG : ℝ) * (b : ℝ)) * xi <
          eta / (10000 * (Dfilter : ℝ) ^ 12) ∧
        ∀ beta : ℝ, 0 < beta → beta < 1 →
        let sampleLog := 1 + Real.log (rG : ℝ) + Real.log (Dfilter : ℝ) + Real.log (1 / beta)
        let s := Nat.ceil (4096 * (rG : ℝ) * sampleLog)
        let c := Nat.clog Dfilter s
        let count := Dfilter ^ c * s
        (s : ℝ) ≤ 4097 * (rG : ℝ) * sampleLog ∧ count ≤ Dfilter * s ^ 2 ∧
        ∃ operation : IntervalMergeOperation L q,
          (∀ (J : LongIntervalIndex L width) (j : ℕ) (hpj : J.val.1 ≤ j) (hjr : j ≤ J.val.2)
            (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 j → Fin q)))
            (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L j J.val.2 → Fin q))),
            Submodule.IsViable (3 / 200 : ℝ) S1
              (G.map (Entropy.regionTensorCoordinates q
                (interval L J.val.1 j)).toLinearEquiv.toLinearMap) →
            Submodule.IsViable (3 / 200 : ℝ) S2
              (G.map (Entropy.regionTensorCoordinates q
                (interval L j J.val.2)).toLinearEquiv.toLinearMap) →
            Module.finrank ℂ S1 ≤ count → Module.finrank ℂ S2 ≤ count →
            ∃ V : Matrix.unitaryGroup
              (Fin (Module.finrank ℂ (adjacentIntervalMerge L q
                J.val.1 j J.val.2 hpj hjr S1 S2))) ℂ,
              operation J.val.1 j J.val.2 hpj hjr S1 S2 =
                sampledIntervalTrim L q J.val.1 J.val.2 (F J) c s xi
                  (adjacentIntervalMerge L q J.val.1 j J.val.2 hpj hjr S1 S2) V) ∧
          (∀ p r : ℕ, p ≤ r → r ≤ L →
            let S := balancedIntervalSpace operation width hwidth p r
            Submodule.IsViable (3 / 200 : ℝ) S
              (G.map (Entropy.regionTensorCoordinates q
                (interval L p r)).toLinearEquiv.toLinearMap) ∧
            Module.finrank ℂ S ≤ count ∧ IsIntervalSpanWithRankBound L q p r count xi S) ∧
          let S0 := balancedIntervalSpace operation width hwidth 0 L
          let S := fullIntervalFilterTrimIterate L q Kraw xi S0 n
          let W := nativeFullIntervalSpace L q S
          let R := W.ritzSubspace (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) rG
          0 < n ∧ Submodule.IsCloseTo rho W G ∧ Module.finrank ℂ S ≤ count ∧
            R ≤ W ∧ Module.finrank ℂ R = rG ∧
            Submodule.IsCloseTo (eta / 2) G R ∧ Submodule.IsCloseTo (eta / 2) R G ∧
            ∀ w ∈ R, IsOpenMPS L q
              (1000000 * (Dcommon * N) ^ 2 * (L + 1) * count ^ 2) (fun x ↦ w x) := by
  classical
  obtain ⟨C, Ktree, hC, hKtree, htree⟩ := exists_physical_dg_printed_node_tree
  obtain ⟨Kref, hKref, hrefine⟩ := exists_physical_dg_automatic_same_candidate_refinement
  refine ⟨C, Ktree, Kref, hC, hKtree, hKref, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap
    G rG g u A cGap Kraw epsilonTree btree m v ell Dfilter
  obtain ⟨hell, hlogD, Btree, hBtree, hlogBtree, hfamilies⟩ :=
    htree L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  with_reducible refine ⟨hell, hlogD, Btree, hBtree, hlogBtree, ?_⟩
  intro Dtree width hwidth
  have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr
    (hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl)
  have hDtree : 1 ≤ Dtree := by
    dsimp only [Dtree]
    simpa only [one_mul] using Nat.mul_le_mul (Nat.one_le_pow 2 rG hrG) hBtree
  have hm : 1 ≤ m := (by decide : 1 ≤ 50).trans (Nat.le_max_right q 50)
  have hbase : 1 ≤ m * ell ^ 2 := by
    simpa only [one_mul] using Nat.mul_le_mul hm (Nat.one_le_pow 2 ell (by omega))
  have hDfilter : 1 ≤ Dfilter := Nat.one_le_pow (22 * ell) (m * ell ^ 2) hbase
  obtain ⟨Nfam, F, hNfam, hparents⟩ := hfamilies
  refine ⟨Nfam, F, hNfam, ?_⟩
  intro eta heta rho n epsilonRef bref
  obtain ⟨B, hB, hlogB, hfinal⟩ :=
    hrefine L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
      Dtree Dfilter hDtree hDfilter eta heta
  with_reducible refine ⟨B, hB, hlogB, ?_⟩
  intro b Dcommon N xi
  obtain ⟨Uref, hdimU, hUG, hGU, hUMPS, hxi, hxiTree, hxiSource, hterminal⟩ := hfinal
  with_reducible refine ⟨Uref, hdimU, hUG, hGU, hUMPS, hxi, hxiTree, hxiSource, ?_⟩
  intro beta hbeta hbeta1 sampleLog s c count
  obtain ⟨hscount, hcountPrinted, operation, hliteral, hspaces⟩ :=
    hparents xi (by with_reducible exact hxi) (by with_reducible exact hxiTree) beta hbeta
      hbeta1
  with_reducible refine ⟨hscount, hcountPrinted, operation, hliteral, hspaces, ?_⟩
  let S0 := balancedIntervalSpace operation width hwidth 0 L
  have hroot := hspaces 0 L (Nat.zero_le L) le_rfl
  have hcloseRoot : Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q S0) G :=
    (isViable_fullInterval_iff_isCloseTo S0 G).mp hroot.1
  with_reducible exact hterminal count S0 hroot.2.1 hcloseRoot

/-- **Success probability of the `D s²`-bounded degenerate-gap merge tree.** With one independent
rank-independent Haar coordinate per interval, the canonical tree running `c = ⌈log_D s⌉` rounds of
the half-scale improving family (`N J ≤ D`) has every node of dimension at most
`count = D^c s ≤ D s²` for every coordinate (covering all `c ≥ 1`, including `c = 1`), and its root
and internal nodes are all `3/200`-viable for `G` outside a measurable set of measure at most
`(L - 1) β`.

Probabilistic form of ALVV, arXiv:1602.08828v2, Theorem `t:alg1`, lines 1777–1818, attaining the
printed node bound `D s²` for all `c ≥ 1`. -/
theorem exists_physical_dg_canonical_printed_node_tree_failure_le :
    ∃ C K : ℝ, 1 ≤ C ∧ 0 < K ∧ ∀ (L q : ℕ),
    ∀ (Φ : ManyBody.BondInteraction L q)
      (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
    0 < gamma →
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
    (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    let rG := Module.finrank ℂ G
    let g := min gamma 1
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
    let epsilonRef : ℝ := 1 / 10000
    let b := 16 + Real.log (1 / g) +
      Real.log (32 * (rG : ℝ) * ((L : ℝ) + 1) / epsilonRef)
    let m := max q 50
    let v := 1 + Real.log (m : ℝ) + Real.log (1 / g)
    let ell : ℕ := Nat.ceil (C * v ^ 2 / g)
    let D := (m * ell ^ 2) ^ (22 * ell)
    ∃ _hell : 21 ≤ ell,
    Real.log (D : ℝ) ≤ 22 * (C + 1) * (6 + 2 * Real.log (C + 1)) / g * v ^ 3 ∧
    ∃ B : ℕ, 1 ≤ B ∧
    Real.log (B : ℝ) ≤
      K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u) *
        (1 + Real.log b) ∧
    let Dref := rG ^ 2 * B
    let xiMax := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
    let width := 4 * ell
    let hwidth : 1 ≤ width := by omega
    ∃ (N : LongIntervalIndex L width → ℕ)
      (F : ∀ J : LongIntervalIndex L width,
        Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
          EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)),
      (∀ J, N J ≤ D) ∧
      ∀ xi : ℝ, 0 < xi → xi ≤ xiMax →
      ∀ (beta : ℝ), 0 < beta → beta < 1 →
      let A := 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)
      let s := Nat.ceil (4096 * (rG : ℝ) * A)
      let c := Nat.clog D s
      let count := D ^ c * s
      (s : ℝ) ≤ 4097 * (rG : ℝ) * A ∧ count ≤ D * s ^ 2 ∧
      (∀ (U : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
        Module.finrank ℂ (balancedIntervalSpace (canonicalWordTrimOperation N F c s xi U)
          width hwidth p r) ≤ count) ∧
      MeasurableSet (canonicalWordTrimTreeGood hwidth N F c s xi G (3 / 200)) ∧
      intervalSamplingMeasure L q (canonicalWordTrimTreeGood hwidth N F c s xi G (3 / 200))ᶜ ≤
        ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta := by
  classical
  obtain ⟨C, hC, hparams⟩ := exists_dg_half_scale_scalar_parameters
  obtain ⟨K, hK, hphysical⟩ := exists_physical_dg_canonical_interval_node_failure_of_base
  refine ⟨C, K, hC, hK, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap
    G rG g u epsilonRef b m v ell D
  have hqm : q ≤ m := Nat.le_max_left q 50
  have hm50 : 50 ≤ m := Nat.le_max_right q 50
  have hg : 0 < g := lt_min hgamma (by norm_num)
  have hg1 : g ≤ 1 := min_le_right gamma 1
  obtain ⟨ell', hell'21, hell21, h2ell', hD, hD'sq, hlogD, htrade, htail⟩ :=
    hparams m g hm50 hg hg1
  refine ⟨hell21, hlogD, ?_⟩
  obtain ⟨B, hB, hlogB, hNodes⟩ :=
    hphysical L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  with_reducible refine ⟨B, hB, hlogB, ?_⟩
  intro Dref xiMax width hwidth
  have hG : G ≠ ⊥ := hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl
  have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr hG
  have hq : 1 ≤ q := (by decide : 1 ≤ 2).trans
    (hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu))
  have hDref : 1 ≤ Dref := by
    dsimp only [Dref]
    simpa only [one_mul] using Nat.mul_le_mul (Nat.one_le_pow 2 rG hrG) hB
  let Delta : ℝ := (1 / 100000) / (D : ℝ) ^ 6
  obtain ⟨hbudget, hfilter, hxiMax1⟩ :=
    dg_half_scale_filter_and_xiMax (L := L) hD hDref htrade
  have hell'_le : ell' ≤ ell := by
    dsimp only [ell, v]
    omega
  have hfamilies := fun J : LongIntervalIndex L width ↦
    hNodes m ell' D (ell' : ℝ) Delta hqm hm50 (by omega) (by exact_mod_cast hell'21) hD
      htail hfilter hbudget.le J.val.1 J.val.2 J.property.1 J.property.2.1
      (lt_of_le_of_lt (Nat.mul_le_mul_left 4 hell'_le) J.property.2.2)
  choose N F hN' hEvents using hfamilies
  have hN : ∀ J, N J ≤ D := fun J ↦ (hN' J).trans hD'sq
  refine ⟨N, F, hN, ?_⟩
  intro xi hxi hxiMax beta hbeta hbeta1 A s c count
  have hxi1 : xi ≤ 1 := hxiMax.trans hxiMax1
  obtain ⟨hs, hscount, hfail64, hfailure⟩ :=
    Real.viable_node_uniform_sampling_size hD hrG hbeta hbeta1.le
  obtain ⟨hc1, hsc, hcountPrinted, hcountsq, hleaf⟩ :=
    dg_printed_node_round_bounds hq hqm hell21 hrG hbeta hbeta1 hD
  with_reducible refine ⟨hscount, hcountPrinted,
    finrank_balancedIntervalSpace_canonicalWordTrimOperation_le_of_bound hwidth hq N F hN hxi.le
      hxi1 hleaf le_rfl,
    measurableSet_canonicalWordTrimTreeGood hwidth N F c s xi G _, ?_⟩
  apply intervalSamplingMeasure_canonicalWordTrimTreeGood_compl_le_of_bound hwidth hq N F hN
    hxi.le hxi1 hleaf le_rfl G (by norm_num)
  intro J j hpj hjr S1 S2 hS1 hS2 hd1 hd2
  refine (hEvents J xi hxi (by with_reducible exact hxiMax) c s hc1 hs hsc j hpj hjr S1 S2 hS1 hS2
    hd1 hd2).trans (ENNReal.ofReal_le_ofReal ?_)
  with_reducible refine (hfailure _ ?_).trans hfail64
  calc Module.finrank ℂ (adjacentIntervalMerge L q J.val.1 j J.val.2 hpj hjr S1 S2)
      ≤ Module.finrank ℂ S1 * Module.finrank ℂ S2 :=
        finrank_adjacentIntervalMerge_le hpj hjr S1 S2
    _ ≤ count * count := Nat.mul_le_mul hd1 hd2
    _ ≤ D ^ 12 * s ^ 6 := hcountsq

end TNLean.MPS.AreaLaw.ALVV
