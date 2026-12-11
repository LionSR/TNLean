/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Parameter.ViableNodeParameters
import QICLean.Analysis.Parameter.ViableRefinementParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.DGConstantNodeParent
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalDGFilterTrimming
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalDGIntervalTrimming
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.FrustrationFree.FFHalfScaleParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.FrustrationFree.FrustrationFreeTree
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.CanonicalWordTrimTree
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IntervalSamplingTree
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.FullIntervalViability

/-!
# Reaching the printed `D s²` node bound on the frustration-free unique-ground-state tree

ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855, runs the merge tree with the
frustration-free improving family of Theorem `t:aisff`, lines 1580–1609, with printed per-node
dimension bound `D s²`. Applying whole rounds of a `D²`-sized family incurs an odd-round factor-`D`
overhead (`count = D^{2k} s ≤ D² s²`, `merge_rounds_lt_of_odd`).

This module eliminates that odd-round and `c = 1` factor-`D` overhead via the half-scale
frustration-free improving family of `FFHalfScaleParameters`: on every long interval (length
greater than `4 ℓ ≥ 4 ℓ'`), the half-scale family has at most `D'² ≤ D` operators, each of cutwise
operator Schmidt rank at most `(d² + 4)^{ℓ'² + 1} ≤ (d² + 4)^{ℓ² + 1}`, with single-base Chebyshev
budget `D⁶ Δ' ≤ 10⁻⁵`. Running `c = ⌈log_D s⌉` rounds at every merge gives node dimension
`count = D^c s ≤ D s²` for **every** `c ≥ 1` (even and odd, including `c = 1`), in both the
deterministic and probabilistic canonical trees (including the explicit `β = 1 / L²` specialization
with overall failure probability at most `1 / L`).

**Local fix (norm of the replaced chain and bond dimension):** the half-scale improving family uses
the untruncated-window bound `4 ℓ' + 6` and cutwise operator Schmidt rank `(d² + 4)^{ℓ'² + 1} ≤
(d² + 4)^{ℓ² + 1}`; see `docs/paper-gaps/alvv16_ff_truncated_norm.tex`.

**Local fix (viability boundary):** the improvement `Δ'^k / (1 - δ)²` is stated for viability error
`δ < 1`; see https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf.

**Local fix (sampling parametrization):** the probabilistic canonical tree uses the union bound
`(L - 1) β` with explicit per-merge failure parameter `β` and `s = ⌈4096 (1 + log D + log (1/β))⌉`,
specializing to `β = 1 / L²` for `L ≥ 2` to recover overall failure probability at most `1 / L`;
see `docs/paper-gaps/alvv16_unique_ground_state_tree.tex`.

**Scope restriction (block leaves, one final trim, output bond growth, and no running time):**
leaves are full blocks of length at most `4 ℓ`; each long node applies one collective trim after
its `c` rounds; the output MPS bond dimension grows with `L` through the trimming threshold; the
chain satisfies `L ≥ 1` and `q ≥ 2`; and no running time is asserted. See
`docs/paper-gaps/alvv16_unique_ground_state_tree.tex`.

## Main results

* `exists_unique_ground_state_printed_node_tree_ritz_approximation`: deterministic frustration-free
  merge tree and refined Ritz line with node bound `count = D^c s ≤ D s²` for every
  `c = ⌈log_D s⌉ ≥ 1`.
* `exists_unique_ground_state_canonical_printed_node_tree_ritz_approximation`: probabilistic
  canonical frustration-free merge tree with node bound `count = D^c s ≤ D s²` and joint failure
  probability at most `(L - 1) β`.
* `exists_unique_ground_state_canonical_printed_node_tree_ritz_approximation_inv_length`:
  specialization at `β = 1 / L²` (`L ≥ 2`) with overall failure probability at most `1 / L`.
-/

open ManyBody (interval)
open Matrix MeasureTheory
open scoped BigOperators TensorProduct InnerProductSpace ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator ENNReal

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

open Classical in
/-- **The frustration-free merge tree achieving the printed node bound `D s²` for every `c ≥ 1`.**
Let `H = ∑ hᵢ` be a nearest-neighbour chain of `L ≥ 1` sites of local dimension `q ≥ 2` with
`0 ≤ hᵢ ≤ 1`, frustration free with unique ground state `Γ ≠ 0` (`H Γ = 0`) and spectral gap
`γ > 0`. With universal constant `A ≥ 1`, `g = min γ 1`, `d = max q 2`,
`u = 1 + log d + log (1 / g)`, `ℓ = ⌈A u² / g⌉₊`, `D = (d ℓ²)^{22 ℓ}`, and leaf width `4 ℓ`,
every long interval carries a half-scale frustration-free family of at most `D` operators of cutwise
operator Schmidt rank at most `(d² + 4)^{ℓ² + 1}`. For every `η > 0` and `0 < β < 1`, setting
`s = ⌈4096 (1 + log D + log (1 / β))⌉₊`, `c = ⌈log_D s⌉`, and `count = D^c s ≤ D s²`, there is a
merge tree whose long parents apply `c` rounds of these families and one collective trim, whose node
spaces are all `3/200`-viable for `ℂ Γ` of dimension at most `count ≤ D s²`, and whose refined root
yields a Ritz line mutually `η/2`-close to `ℂ Γ` of matrix product states.

Existence form of ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855, attaining the
printed node bound `D s²` for every `c ≥ 1` via the half-scale improving family. -/
theorem exists_unique_ground_state_printed_node_tree_ritz_approximation :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (L q : ℕ), 2 ≤ q → 1 ≤ L →
    ∀ (Φ : ManyBody.BondInteraction L q)
      (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (gamma : ℝ), 0 < gamma →
    ∀ Γ : EuclideanSpace ℂ (Fin L → Fin q),
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    Γ ≠ 0 → H *ᵥ Γ.ofLp = 0 →
    (∀ x : EuclideanSpace ℂ (Fin L → Fin q), H *ᵥ x.ofLp = 0 → x ∈ ℂ ∙ Γ) →
    (∀ z ∈ spectrum ℝ H, z = 0 ∨ gamma ≤ z) →
    let G := ℂ ∙ Γ
    let g := min gamma 1
    let Kraw := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) (1 - ‖H‖⁻¹ • H)
    let d := max q 2
    let u : ℝ := 1 + Real.log (d : ℝ) + Real.log (1 / g)
    let ℓ : ℕ := ⌈A * u ^ 2 / g⌉₊
    let D : ℕ := (d * ℓ ^ 2) ^ (22 * ℓ)
    let width := 4 * ℓ
    Real.log (D : ℝ) ≤ 22 * (A + 1) * (6 + 2 * Real.log (A + 1)) / g * u ^ 3 ∧
    Real.log (((d ^ 2 + 4) ^ (ℓ ^ 2 + 1) : ℕ) : ℝ) ≤ 4 * (A + 1) ^ 2 / g ^ 2 * u ^ 5 ∧
    ∃ hwidth : 1 ≤ width,
    ∃ (Nfam : LongIntervalIndex L width → ℕ)
      (W : ∀ J : LongIntervalIndex L width, Fin (Nfam J) →
        Matrix (interval L J.val.1 J.val.2 → Fin q) (interval L J.val.1 J.val.2 → Fin q) ℂ),
      (∀ J, Nfam J ≤ D) ∧
      (∀ J j c, operatorSchmidtRank ((W J j).reindex
        (ManyBody.cutEquiv (fun _ ↦ Fin q)
            (Finset.univ.filter fun v : ↥(interval L J.val.1 J.val.2) ↦
          (v : Fin L) ∈ interval L 0 c))
        (ManyBody.cutEquiv (fun _ ↦ Fin q)
            (Finset.univ.filter fun v : ↥(interval L J.val.1 J.val.2) ↦
          (v : Fin L) ∈ interval L 0 c))) ≤ (d ^ 2 + 4) ^ (ℓ ^ 2 + 1)) ∧
      let F := fun (J : LongIntervalIndex L width) (j : Fin (Nfam J)) ↦
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := interval L J.val.1 J.val.2 → Fin q) (W J j)
      ∀ eta : ℝ, 0 < eta → ∀ beta : ℝ, 0 < beta → beta < 1 →
      let s := Nat.ceil (4096 * (1 + Real.log (D : ℝ) + Real.log (1 / beta)))
      let c := Nat.clog D s
      let count := D ^ c * s
      count ≤ D * s ^ 2 ∧
      ∃ (xi : ℝ) (n Bout : ℕ) (operation : IntervalMergeOperation L q), 0 < xi ∧
        (∀ (J : LongIntervalIndex L width) (m : ℕ) (hpm : J.val.1 ≤ m) (hmr : m ≤ J.val.2)
          (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 m → Fin q)))
          (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L m J.val.2 → Fin q))),
          Submodule.IsViable (3 / 200 : ℝ) S1
            (G.map (Entropy.regionTensorCoordinates q
              (interval L J.val.1 m)).toLinearEquiv.toLinearMap) →
          Submodule.IsViable (3 / 200 : ℝ) S2
            (G.map (Entropy.regionTensorCoordinates q
              (interval L m J.val.2)).toLinearEquiv.toLinearMap) →
          Module.finrank ℂ S1 ≤ count → Module.finrank ℂ S2 ≤ count →
          ∃ V : Matrix.unitaryGroup
            (Fin (Module.finrank ℂ (adjacentIntervalMerge L q
              J.val.1 m J.val.2 hpm hmr S1 S2))) ℂ,
            operation J.val.1 m J.val.2 hpm hmr S1 S2 =
              sampledIntervalTrim L q J.val.1 J.val.2 (F J) c s xi
                (adjacentIntervalMerge L q J.val.1 m J.val.2 hpm hmr S1 S2) V) ∧
        (∀ p r : ℕ, p ≤ r → r ≤ L →
          let S := balancedIntervalSpace operation width hwidth p r
          Submodule.IsViable (3 / 200 : ℝ) S
            (G.map (Entropy.regionTensorCoordinates q
              (interval L p r)).toLinearEquiv.toLinearMap) ∧
          Module.finrank ℂ S ≤ count) ∧
        let S0 := balancedIntervalSpace operation width hwidth 0 L
        let S := fullIntervalFilterTrimIterate L q Kraw xi S0 n
        let W := nativeFullIntervalSpace L q S
        let R := W.ritzSubspace (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) 1
        Module.finrank ℂ S ≤ count ∧ R ≤ W ∧ Module.finrank ℂ R = 1 ∧
          Submodule.IsCloseTo (eta / 2) G R ∧ Submodule.IsCloseTo (eta / 2) R G ∧
          ∀ w ∈ R, IsOpenMPS L q Bout (fun x ↦ w x) := by
  classical
  obtain ⟨A, hA, hff⟩ := exists_ff_half_scale_improving_family_regionTensorCoordinates
  obtain ⟨Kt, -, htrimAll⟩ := exists_physical_dg_interval_collective_trimming_bound
  obtain ⟨Kref, -, hrefine⟩ := exists_physical_dg_automatic_same_candidate_refinement
  refine ⟨A, hA, ?_⟩
  intro L q hq hL Φ h0 h1 gamma hgamma Γ H hH hΓ0 hΓ huniq hgap
    G g Kraw d u ℓ D width
  obtain ⟨nu, hnu, hnu0⟩ :=
    exists_pos_mem_spectrum_of_unique_ground_state hq hL hH hgamma Γ huniq hgap
  have hGeq := hH.spectralSpanLE_zero_eq_span_singleton hgamma Γ hΓ huniq hgap
  have hmu := hH.zero_mem_spectrum_of_mulVec_eq_zero hgamma Γ hΓ0 hΓ hgap
  have hgap' : ∀ z ∈ spectrum ℝ H, z = 0 ∨ 0 + gamma ≤ z := by
    simpa only [zero_add] using hgap
  have hrank : Module.finrank ℂ (ℂ ∙ Γ) = 1 := finrank_span_singleton hΓ0
  obtain ⟨hℓ21, hD, hlogD, hlogBond, hfam⟩ :=
    hff L q hq Φ h0 h1 gamma hgamma Γ hΓ huniq hgap
  have hℓ21' : 21 ≤ ℓ := hℓ21
  have hD2 : 2 ≤ D := hD
  have hwidth : 1 ≤ width := by dsimp only [width]; omega
  refine ⟨hlogD, hlogBond, hwidth, ?_⟩
  choose Nfam W Δ hN hΔ hbudget hrankW himprove using hfam
  refine ⟨Nfam, W, hN, hrankW, ?_⟩
  intro F eta heta beta hbeta hbeta1 s c count
  have hrankG : Module.finrank ℂ G = 1 := hrank
  have hG : G ≠ ⊥ := (Submodule.span_singleton_eq_bot.not).mpr hΓ0
  -- Reference for collective trimming at error `1 / 10000`.
  obtain ⟨Btree, hBtree, -, htrim⟩ := htrimAll L q Φ h0 h1 0 nu gamma hgamma hmu hnu
    hnu0 hgap' (1 / 10000) (by norm_num) (by norm_num)
  dsimp only at htrim
  rw [hGeq, hrank] at htrim
  -- Final refinement threshold, chosen before the tree.
  have key := hrefine L q Φ h0 h1 0 nu gamma hgamma hmu hnu hnu0 hgap' Btree D hBtree
    (by omega : 1 ≤ D) eta heta
  dsimp only at key
  rw [hGeq, hrank] at key
  obtain ⟨B, -, -, -, -, -, -, -, hxi, hxiTree, -, hterminal⟩ := key
  set xi := 1 / (1000 * (((max Btree (1 ^ 2 * B)) * ⌈100 * (D : ℝ) ^ 12 /
    (gamma / (‖Φ.hamiltonian‖ - 0) * (eta * gamma / (2 * (‖Φ.hamiltonian‖ - 0) + eta * gamma)))⌉₊ :
      ℕ) : ℝ) * Real.sqrt ((L : ℝ) + 1))
  have hroot1 : 1 ≤ Real.sqrt ((L : ℝ) + 1) := Real.one_le_sqrt.mpr
    (by linarith only [(Nat.cast_nonneg L : (0 : ℝ) ≤ (L : ℝ))])
  have hxi1 : xi ≤ 1 := by
    refine hxiTree.trans ?_
    have hB1 : (1 : ℝ) ≤ Btree := by exact_mod_cast hBtree
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [one_le_mul_of_one_le_of_one_le hB1 hroot1]
  -- Sampling size and single-base rounds `c = ⌈log_D s⌉`.
  obtain ⟨hs1, -, -, -⟩ := Real.viable_node_uniform_sampling_size hD2 (le_refl 1) hbeta hbeta1.le
  simp only [Nat.cast_one, Real.log_one, add_zero, mul_one] at hs1
  obtain ⟨-, -, hc1, hsc, hcountPrinted, hcountsq, hleaf⟩ :=
    ff_printed_node_round_bounds hq (by omega : 1 ≤ ℓ) hbeta hbeta1
  refine ⟨hcountPrinted, ?_⟩
  have htree := exists_balanced_sampled_interval_tree_of_power_bound (B := D) (rG := 1) hwidth
    (by omega : 1 ≤ q) hD2 le_rfl G hxi hxi1 Nfam F hN hbeta hbeta1 c count
  simp only [Nat.cast_one, Real.log_one, add_zero, mul_one] at htree
  obtain ⟨operation, hliteral, hspaces⟩ := htree hcountsq le_rfl hleaf (by
    intro J m hpm hmr S1 S2 hS1 hS2 hd1 hd2'
    let C := Entropy.regionTensorCoordinates q (interval L J.val.1 J.val.2)
    let Wm := adjacentIntervalMerge L q J.val.1 m J.val.2 hpm hmr S1 S2
    have hmerged := isViable_adjacentIntervalMerge hpm hmr G S1 S2 hS1 hS2
    have hGmap : G.map C.toLinearEquiv.toLinearMap ≠ ⊥ :=
      (Submodule.map_ne_bot_iff (e := C.toLinearEquiv)).mpr hG
    have hW : Wm ≠ ⊥ :=
      Submodule.isViable_ne_bot_of_target_ne_bot hmerged (by norm_num) hGmap
    have hQ0 : 0 < Module.finrank ℂ Wm :=
      Nat.zero_lt_of_lt (Submodule.one_le_finrank_iff.mpr hW)
    have hQ : Module.finrank ℂ Wm ≤ (D ^ c * s) ^ 2 := by
      calc Module.finrank ℂ Wm ≤ Module.finrank ℂ S1 * Module.finrank ℂ S2 :=
            finrank_adjacentIntervalMerge_le hpm hmr S1 S2
        _ ≤ count * count := Nat.mul_le_mul hd1 hd2'
        _ = (D ^ c * s) ^ 2 := by ring
    have hWT : Submodule.IsViable (1 / 4 : ℝ) Wm (G.map C.toLinearEquiv.toLinearMap) :=
      hmerged.of_le (by norm_num)
    obtain ⟨Good, -, hbad, -, hout⟩ :=
      Submodule.exists_measurable_sampledWordImage_event (F J)
        (G.map C.toLinearEquiv.toLinearMap) (Δ J)
        (fun a S δ hS hδ ↦ himprove J a S δ hS hδ) c s hs1 Wm hW hWT (by norm_num)
    have e : 2 * Module.finrank ℂ (G.map C.toLinearEquiv.toLinearMap) = 2 := by
      rw [LinearEquiv.finrank_map_eq, hrankG]
    refine ⟨Good, ?_, ?_⟩
    · convert hbad using 6
      exact e.symm
    intro U hU
    obtain ⟨-, hfiltered⟩ := hout U hU
    obtain ⟨-, herror⟩ :=
      merge_single_base_power_error_le hD2 hc1 hsc hQ0 hQ (hΔ J).le (hbudget J)
    have hsmall : Submodule.IsViable (1 / 400 : ℝ)
        (Submodule.sampledWordImage (F J) c s Wm U)
        (G.map (Entropy.regionTensorCoordinates q
          (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap) :=
      hfiltered.of_le (herror.trans (by norm_num))
    have htrimmed := htrim J.val.1 J.val.2 J.property.1 J.property.2.1 _ (1 / 400)
      (by norm_num) xi hxi hsmall
    apply htrimmed.of_le
    have hradius := Real.viable_node_trimming_radius_budget (L := L) (D := Btree)
      (show J.val.2 - J.val.1 - 1 ≤ L by omega) hBtree
    have hbudgetMax := hradius.2
    have hstep : 4 * xi * Real.sqrt (((J.val.2 - J.val.1 - 1 : ℕ) : ℝ) * (Btree : ℝ) ^ 2) ≤
        1 / 250 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxiTree (by norm_num))
        (Real.sqrt_nonneg _)).trans hbudgetMax
    simp only [one_pow, one_mul, Nat.cast_one]
    linarith only [hstep])
  have hroot := hspaces 0 L (Nat.zero_le L) le_rfl
  have hcloseRoot := (isViable_fullInterval_iff_isCloseTo _ G).mp hroot.1
  obtain ⟨-, -, hdimS, hRW, hdimR, hGR, hRG, hmps⟩ := hterminal count _ hroot.2.1 hcloseRoot
  exact ⟨xi, _, _, operation, hxi, hliteral, fun p r hpr hrL ↦
    ⟨(hspaces p r hpr hrL).1, (hspaces p r hpr hrL).2.1⟩, hdimS, by with_reducible exact hRW,
    by with_reducible exact hdimR, by with_reducible exact hGR, by with_reducible exact hRG,
    by with_reducible exact hmps⟩

/-- **Success probability of the `D s²`-bounded frustration-free merge tree.** Under the hypotheses
and parameters of `exists_unique_ground_state_printed_node_tree_ritz_approximation`, for every
`η > 0` and `0 < β < 1`, running the canonical tree with `c = ⌈log_D s⌉` rounds of the half-scale
frustration-free family (`Nfam J ≤ D`) and one collective trim ensures every node has dimension at
most `count = D^c s ≤ D s²` for every coordinate (covering all `c ≥ 1`, even and odd, including
`c = 1`), and outside a measurable set of measure at most `(L - 1) β` its root and internal nodes
are `3/200`-viable for `ℂ Γ` and the refinement of its root yields a Ritz line mutually `η/2`-close
to `ℂ Γ` of matrix product states.

Probabilistic form of ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855, attaining the
printed node bound `D s²` for every `c ≥ 1`. -/
theorem exists_unique_ground_state_canonical_printed_node_tree_ritz_approximation :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (L q : ℕ), 2 ≤ q → 1 ≤ L →
    ∀ (Φ : ManyBody.BondInteraction L q)
      (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (gamma : ℝ), 0 < gamma →
    ∀ Γ : EuclideanSpace ℂ (Fin L → Fin q),
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    Γ ≠ 0 → H *ᵥ Γ.ofLp = 0 →
    (∀ x : EuclideanSpace ℂ (Fin L → Fin q), H *ᵥ x.ofLp = 0 → x ∈ ℂ ∙ Γ) →
    (∀ z ∈ spectrum ℝ H, z = 0 ∨ gamma ≤ z) →
    let G := ℂ ∙ Γ
    let g := min gamma 1
    let Kraw := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) (1 - ‖H‖⁻¹ • H)
    let d := max q 2
    let u : ℝ := 1 + Real.log (d : ℝ) + Real.log (1 / g)
    let ℓ : ℕ := ⌈A * u ^ 2 / g⌉₊
    let D : ℕ := (d * ℓ ^ 2) ^ (22 * ℓ)
    let width := 4 * ℓ
    Real.log (D : ℝ) ≤ 22 * (A + 1) * (6 + 2 * Real.log (A + 1)) / g * u ^ 3 ∧
    Real.log (((d ^ 2 + 4) ^ (ℓ ^ 2 + 1) : ℕ) : ℝ) ≤ 4 * (A + 1) ^ 2 / g ^ 2 * u ^ 5 ∧
    ∃ hwidth : 1 ≤ width,
    ∃ (Nfam : LongIntervalIndex L width → ℕ)
      (W : ∀ J : LongIntervalIndex L width, Fin (Nfam J) →
        Matrix (interval L J.val.1 J.val.2 → Fin q) (interval L J.val.1 J.val.2 → Fin q) ℂ),
      (∀ J, Nfam J ≤ D) ∧
      (∀ J j c, operatorSchmidtRank ((W J j).reindex
        (ManyBody.cutEquiv (fun _ ↦ Fin q)
            (Finset.univ.filter fun v : ↥(interval L J.val.1 J.val.2) ↦
          (v : Fin L) ∈ interval L 0 c))
        (ManyBody.cutEquiv (fun _ ↦ Fin q)
            (Finset.univ.filter fun v : ↥(interval L J.val.1 J.val.2) ↦
          (v : Fin L) ∈ interval L 0 c))) ≤ (d ^ 2 + 4) ^ (ℓ ^ 2 + 1)) ∧
      let F := fun (J : LongIntervalIndex L width) (j : Fin (Nfam J)) ↦
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := interval L J.val.1 J.val.2 → Fin q) (W J j)
      ∀ eta : ℝ, 0 < eta → ∀ beta : ℝ, 0 < beta → beta < 1 →
      let s := Nat.ceil (4096 * (1 + Real.log (D : ℝ) + Real.log (1 / beta)))
      let c := Nat.clog D s
      let count := D ^ c * s
      count ≤ D * s ^ 2 ∧
      ∃ (xi : ℝ) (n Bout : ℕ), 0 < xi ∧
        (∀ (U : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
          Module.finrank ℂ (balancedIntervalSpace (canonicalWordTrimOperation Nfam F c s xi U)
            width hwidth p r) ≤ count) ∧
        let Good := canonicalWordTrimTreeGood hwidth Nfam F c s xi G (3 / 200)
        MeasurableSet Good ∧
        intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
        ∀ U ∈ Good,
          let S0 := balancedIntervalSpace (canonicalWordTrimOperation Nfam F c s xi U)
            width hwidth 0 L
          let S := fullIntervalFilterTrimIterate L q Kraw xi S0 n
          let W := nativeFullIntervalSpace L q S
          let R := W.ritzSubspace (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) 1
          Module.finrank ℂ S ≤ count ∧ R ≤ W ∧ Module.finrank ℂ R = 1 ∧
            Submodule.IsCloseTo (eta / 2) G R ∧ Submodule.IsCloseTo (eta / 2) R G ∧
            ∀ w ∈ R, IsOpenMPS L q Bout (fun x ↦ w x) := by
  classical
  obtain ⟨A, hA, hff⟩ := exists_ff_half_scale_improving_family_regionTensorCoordinates
  obtain ⟨Kt, -, htrimAll⟩ := exists_physical_dg_interval_collective_trimming_bound
  obtain ⟨Kref, -, hrefine⟩ := exists_physical_dg_automatic_same_candidate_refinement
  refine ⟨A, hA, ?_⟩
  intro L q hq hL Φ h0 h1 gamma hgamma Γ H hH hΓ0 hΓ huniq hgap
    G g Kraw d u ℓ D width
  obtain ⟨nu, hnu, hnu0⟩ :=
    exists_pos_mem_spectrum_of_unique_ground_state hq hL hH hgamma Γ huniq hgap
  have hGeq := hH.spectralSpanLE_zero_eq_span_singleton hgamma Γ hΓ huniq hgap
  have hmu := hH.zero_mem_spectrum_of_mulVec_eq_zero hgamma Γ hΓ0 hΓ hgap
  have hgap' : ∀ z ∈ spectrum ℝ H, z = 0 ∨ 0 + gamma ≤ z := by
    simpa only [zero_add] using hgap
  have hrank : Module.finrank ℂ (ℂ ∙ Γ) = 1 := finrank_span_singleton hΓ0
  obtain ⟨hℓ21, hD, hlogD, hlogBond, hfam⟩ :=
    hff L q hq Φ h0 h1 gamma hgamma Γ hΓ huniq hgap
  have hℓ21' : 21 ≤ ℓ := hℓ21
  have hD2 : 2 ≤ D := hD
  have hwidth : 1 ≤ width := by dsimp only [width]; omega
  refine ⟨hlogD, hlogBond, hwidth, ?_⟩
  choose Nfam W Δ hN hΔ hbudget hrankW himprove using hfam
  refine ⟨Nfam, W, hN, hrankW, ?_⟩
  intro F eta heta beta hbeta hbeta1 s c count
  have hrankG : Module.finrank ℂ G = 1 := hrank
  have hG : G ≠ ⊥ := (Submodule.span_singleton_eq_bot.not).mpr hΓ0
  -- Reference for collective trimming at error `1 / 10000`.
  obtain ⟨Btree, hBtree, -, htrim⟩ := htrimAll L q Φ h0 h1 0 nu gamma hgamma hmu hnu
    hnu0 hgap' (1 / 10000) (by norm_num) (by norm_num)
  dsimp only at htrim
  rw [hGeq, hrank] at htrim
  -- Final refinement threshold, chosen before the tree.
  have key := hrefine L q Φ h0 h1 0 nu gamma hgamma hmu hnu hnu0 hgap' Btree D hBtree
    (by omega : 1 ≤ D) eta heta
  dsimp only at key
  rw [hGeq, hrank] at key
  obtain ⟨B, -, -, -, -, -, -, -, hxi, hxiTree, -, hterminal⟩ := key
  set xi := 1 / (1000 * (((max Btree (1 ^ 2 * B)) * ⌈100 * (D : ℝ) ^ 12 /
    (gamma / (‖Φ.hamiltonian‖ - 0) * (eta * gamma / (2 * (‖Φ.hamiltonian‖ - 0) + eta * gamma)))⌉₊ :
      ℕ) : ℝ) * Real.sqrt ((L : ℝ) + 1))
  have hroot1 : 1 ≤ Real.sqrt ((L : ℝ) + 1) := Real.one_le_sqrt.mpr
    (by linarith only [(Nat.cast_nonneg L : (0 : ℝ) ≤ (L : ℝ))])
  have hxi1 : xi ≤ 1 := by
    refine hxiTree.trans ?_
    have hB1 : (1 : ℝ) ≤ Btree := by exact_mod_cast hBtree
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [one_le_mul_of_one_le_of_one_le hB1 hroot1]
  -- Sampling size and single-base rounds `c = ⌈log_D s⌉`.
  obtain ⟨hs1, -, hfail64, hfailure⟩ :=
    Real.viable_node_uniform_sampling_size hD2 (le_refl 1) hbeta hbeta1.le
  simp only [Nat.cast_one, Real.log_one, add_zero, mul_one] at hs1 hfail64 hfailure
  obtain ⟨-, hs2, hc1, hsc, hcountPrinted, hcountsq, hleaf⟩ :=
    ff_printed_node_round_bounds hq (by omega : 1 ≤ ℓ) hbeta hbeta1
  refine ⟨hcountPrinted, ?_⟩
  have hprofile := finrank_balancedIntervalSpace_canonicalWordTrimOperation_le_of_bound (B := D)
    hwidth (by omega : 1 ≤ q) Nfam F hN hxi.le hxi1 hleaf le_rfl
  have hself : Submodule.IsCloseTo 0 G G := by
    rw [Submodule.isCloseTo_iff]
    intro t ht
    rw [Submodule.starProjection_eq_self_iff.mpr ht, sub_zero, one_mul]
  -- Fixed-child failure bound of one canonical parent with base `D`.
  have hnode : ∀ (J : LongIntervalIndex L width) (m : ℕ) (hpm : J.val.1 ≤ m)
      (hmr : m ≤ J.val.2)
      (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 m → Fin q)))
      (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L m J.val.2 → Fin q))),
      Submodule.IsViable (3 / 200 : ℝ) S1
        (G.map (Entropy.regionTensorCoordinates q
          (interval L J.val.1 m)).toLinearEquiv.toLinearMap) →
      Submodule.IsViable (3 / 200 : ℝ) S2
        (G.map (Entropy.regionTensorCoordinates q
          (interval L m J.val.2)).toLinearEquiv.toLinearMap) →
      Module.finrank ℂ S1 ≤ count → Module.finrank ℂ S2 ≤ count →
      Matrix.rankUnitaryHaar (Fintype.card (interval L J.val.1 J.val.2 → Fin q))
        {v | ¬Submodule.IsViable (3 / 200 : ℝ)
          (canonicalSampledIntervalWordTrim L q J.val.1 J.val.2 (F J) c s xi
            (adjacentIntervalMerge L q J.val.1 m J.val.2 hpm hmr S1 S2) v)
          (G.map (Entropy.regionTensorCoordinates q
            (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap)} ≤
        ENNReal.ofReal beta := by
    intro J m hpm hmr S1 S2 hS1 hS2 hd1 hd2'
    have hbad := rankUnitaryHaar_canonical_interval_word_image_failure_le_of_base (B := D)
      hpm hmr hD2 (by omega : 1 ≤ s) hc1 hsc G G hG (by norm_num : (0 : ℝ) ≤ 1 / 10000)
      hself hself (hΔ J).le (hbudget J) (F J) (fun a S δ hS hδ ↦ himprove J a S δ hS hδ)
      S1 S2 hS1 hS2 hd1 hd2'
    dsimp only at hbad
    simp only [LinearEquiv.finrank_map_eq, hrankG, mul_one, add_zero] at hbad
    have hQ : Module.finrank ℂ (adjacentIntervalMerge L q J.val.1 m J.val.2 hpm hmr S1 S2) ≤
        D ^ 12 * s ^ 6 :=
      calc _ ≤ Module.finrank ℂ S1 * Module.finrank ℂ S2 :=
            finrank_adjacentIntervalMerge_le hpm hmr S1 S2
        _ ≤ count * count := Nat.mul_le_mul hd1 hd2'
        _ ≤ D ^ 12 * s ^ 6 := hcountsq
    refine (measure_mono ?_).trans
      (hbad.trans (ENNReal.ofReal_le_ofReal ((hfailure _ hQ).trans hfail64)))
    intro v hfail himage
    apply hfail
    have hsmall : Submodule.IsViable (1 / 400 : ℝ)
      (⨆ i, (canonicalIntervalRangeSample L q J.val.1 J.val.2 s
          (adjacentIntervalMerge L q J.val.1 m J.val.2 hpm hmr S1 S2) v).map
          (wordFamily (F J) c i).toLinearMap)
        (G.map (Entropy.regionTensorCoordinates q
          (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap) := by
      rw [iSup_map_wordFamily]
      exact himage.of_le (by norm_num)
    have htrimmed := htrim J.val.1 J.val.2 J.property.1 J.property.2.1 _ (1 / 400)
      (by norm_num) xi hxi hsmall
    apply htrimmed.of_le
    have hradius := Real.viable_node_trimming_radius_budget (L := L) (D := Btree)
      (show J.val.2 - J.val.1 - 1 ≤ L by omega) hBtree
    have hbudgetMax := hradius.2
    have hstep : 4 * xi * Real.sqrt (((J.val.2 - J.val.1 - 1 : ℕ) : ℝ) * (Btree : ℝ) ^ 2) ≤
        1 / 250 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxiTree (by norm_num))
        (Real.sqrt_nonneg _)).trans hbudgetMax
    simp only [one_pow, one_mul, Nat.cast_one]
    linarith only [hstep]
  have hmeas := measurableSet_canonicalWordTrimTreeGood hwidth Nfam F c s xi G (3 / 200)
  have hprob := intervalSamplingMeasure_canonicalWordTrimTreeGood_compl_le_of_bound (B := D) hwidth
    (by omega : 1 ≤ q) Nfam F hN hxi.le hxi1 hleaf le_rfl G (by norm_num : (0 : ℝ) ≤ 3 / 200)
    (ENNReal.ofReal beta) hnode
  exact ⟨xi, _, _, hxi, hprofile, hmeas, hprob, fun U hU ↦
    have hroot := hterminal count _ (hprofile U 0 L (Nat.zero_le L) le_rfl)
      ((isViable_fullInterval_iff_isCloseTo _ G).mp hU.1)
    ⟨hroot.2.2.1, by with_reducible exact hroot.2.2.2.1, by with_reducible exact hroot.2.2.2.2.1,
      by with_reducible exact hroot.2.2.2.2.2.1, by with_reducible exact hroot.2.2.2.2.2.2.1,
      by with_reducible exact hroot.2.2.2.2.2.2.2⟩⟩

/-- **The `D s²`-bounded frustration-free tree at the source's `1 - 1 / L` success probability.**
Specializes `exists_unique_ground_state_canonical_printed_node_tree_ritz_approximation` to
`β = 1 / L²` for `L ≥ 2`, obtaining node bound `count = D^c s ≤ D s²` for every `c = ⌈log_D s⌉ ≥ 1`
and overall failure probability at most `(L - 1) / L² ≤ 1 / L`, matching the `1 - 1 / n` guarantee
of ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855. -/
theorem exists_unique_ground_state_canonical_printed_node_tree_ritz_approximation_inv_length :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (L q : ℕ), 2 ≤ q → 2 ≤ L →
    ∀ (Φ : ManyBody.BondInteraction L q)
      (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (gamma : ℝ), 0 < gamma →
    ∀ Γ : EuclideanSpace ℂ (Fin L → Fin q),
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    Γ ≠ 0 → H *ᵥ Γ.ofLp = 0 →
    (∀ x : EuclideanSpace ℂ (Fin L → Fin q), H *ᵥ x.ofLp = 0 → x ∈ ℂ ∙ Γ) →
    (∀ z ∈ spectrum ℝ H, z = 0 ∨ gamma ≤ z) →
    let G := ℂ ∙ Γ
    let g := min gamma 1
    let Kraw := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) (1 - ‖H‖⁻¹ • H)
    let d := max q 2
    let u : ℝ := 1 + Real.log (d : ℝ) + Real.log (1 / g)
    let ℓ : ℕ := ⌈A * u ^ 2 / g⌉₊
    let D : ℕ := (d * ℓ ^ 2) ^ (22 * ℓ)
    let width := 4 * ℓ
    Real.log (D : ℝ) ≤ 22 * (A + 1) * (6 + 2 * Real.log (A + 1)) / g * u ^ 3 ∧
    Real.log (((d ^ 2 + 4) ^ (ℓ ^ 2 + 1) : ℕ) : ℝ) ≤ 4 * (A + 1) ^ 2 / g ^ 2 * u ^ 5 ∧
    ∃ hwidth : 1 ≤ width,
    ∃ (Nfam : LongIntervalIndex L width → ℕ)
      (W : ∀ J : LongIntervalIndex L width, Fin (Nfam J) →
        Matrix (interval L J.val.1 J.val.2 → Fin q) (interval L J.val.1 J.val.2 → Fin q) ℂ),
      (∀ J, Nfam J ≤ D) ∧
      (∀ J j c, operatorSchmidtRank ((W J j).reindex
        (ManyBody.cutEquiv (fun _ ↦ Fin q)
            (Finset.univ.filter fun v : ↥(interval L J.val.1 J.val.2) ↦
          (v : Fin L) ∈ interval L 0 c))
        (ManyBody.cutEquiv (fun _ ↦ Fin q)
            (Finset.univ.filter fun v : ↥(interval L J.val.1 J.val.2) ↦
          (v : Fin L) ∈ interval L 0 c))) ≤ (d ^ 2 + 4) ^ (ℓ ^ 2 + 1)) ∧
      let F := fun (J : LongIntervalIndex L width) (j : Fin (Nfam J)) ↦
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := interval L J.val.1 J.val.2 → Fin q) (W J j)
      ∀ eta : ℝ, 0 < eta →
      let s := Nat.ceil (4096 * (1 + Real.log (D : ℝ) + Real.log ((L : ℝ) ^ 2)))
      let c := Nat.clog D s
      let count := D ^ c * s
      count ≤ D * s ^ 2 ∧
      ∃ (xi : ℝ) (n Bout : ℕ), 0 < xi ∧
        (∀ (U : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
          Module.finrank ℂ (balancedIntervalSpace (canonicalWordTrimOperation Nfam F c s xi U)
            width hwidth p r) ≤ count) ∧
        let Good := canonicalWordTrimTreeGood hwidth Nfam F c s xi G (3 / 200)
        MeasurableSet Good ∧
        intervalSamplingMeasure L q Goodᶜ ≤ ENNReal.ofReal (1 / (L : ℝ)) ∧
        ∀ U ∈ Good,
          let S0 := balancedIntervalSpace (canonicalWordTrimOperation Nfam F c s xi U)
            width hwidth 0 L
          let S := fullIntervalFilterTrimIterate L q Kraw xi S0 n
          let W := nativeFullIntervalSpace L q S
          let R := W.ritzSubspace (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) 1
          Module.finrank ℂ S ≤ count ∧ R ≤ W ∧ Module.finrank ℂ R = 1 ∧
            Submodule.IsCloseTo (eta / 2) G R ∧ Submodule.IsCloseTo (eta / 2) R G ∧
            ∀ w ∈ R, IsOpenMPS L q Bout (fun x ↦ w x) := by
  obtain ⟨A, hA, hall⟩ :=
    exists_unique_ground_state_canonical_printed_node_tree_ritz_approximation
  refine ⟨A, hA, fun L q hq hL Φ h0 h1 gamma hgamma Γ hΓ0 hΓ huniq hgap ↦ ?_⟩
  obtain ⟨hlogD, hlogBond, hwidth, Nfam, W, hN, hrank, htree⟩ :=
    hall L q hq (by omega) Φ h0 h1 gamma hgamma Γ hΓ0 hΓ huniq hgap
  refine ⟨hlogD, hlogBond, hwidth, Nfam, W, hN, hrank, fun eta heta ↦ ?_⟩
  have hLR : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hbeta0 : (0 : ℝ) < 1 / (L : ℝ) ^ 2 := by positivity
  have hbeta1 : (1 : ℝ) / (L : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith only [hLR]
  have hinv : 1 / (1 / (L : ℝ) ^ 2) = (L : ℝ) ^ 2 := by field_simp
  obtain ⟨hcount, xi, n, Bout, hxi, hprof, hmeas, hprob, hgood⟩ :=
    htree eta heta (1 / (L : ℝ) ^ 2) hbeta0 hbeta1
  dsimp only at hcount hprof hmeas hprob hgood ⊢
  rw [hinv] at hcount hprof hmeas hprob hgood
  refine ⟨hcount, xi, n, Bout, hxi, hprof, hmeas, hprob.trans ?_, hgood⟩
  have hL1 : 1 ≤ L := by omega
  have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by simpa using Nat.cast_sub hL1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hcast]
  apply ENNReal.ofReal_le_ofReal
  have hle : ((L : ℝ) - 1) * (1 / (L : ℝ) ^ 2) ≤ 1 / (L : ℝ) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hLR]
  exact hle

end TNLean.MPS.AreaLaw.ALVV
