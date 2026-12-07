/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.FrustrationFree.FrustrationFreeTreeFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.MergeRounds
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.EnergyEstimate.PhysicalSoftTreeRefinement
import QICLean.Spectral.LowEnergy.RitzGroundSpaceCloseness
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.FullIntervalViability
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IntervalSamplingTree
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalDGFilterTrimming
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalDGIntervalTrimming
import QICLean.Analysis.Parameter.ViableNodeParameters
import QICLean.Analysis.Parameter.ViableRefinementParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.DGConstantNodeParent
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.CanonicalWordTrimTree

/-!
# A merge tree of length-independent node dimension for a unique frustration-free ground state

ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855, treats a frustration-free
nearest-neighbour chain with a unique ground state `Γ` and spectral gap `γ`. Its improvement
over Theorem `t:alg1` is that the viable space at every node of the merge tree has dimension
independent of the chain length.

This file proves that dimension bound with the families of the source. On every long interval
the merge tree uses the frustration-free family of Theorem `t:aisff`, lines 1580–1609, in the
word form of the merge, lines 1662–1677, and in the coordinates of the tree. Each merge samples
`s` vectors and applies the products of `k = ⌈⌈log_D s⌉ / 2⌉` operators of the family, the least
`k` with `D^{2k} ≥ s`. At every node it has a `3/200`-viable space for `ℂ Γ` of dimension at
most `D^{2k} s ≤ D² s²`, where `D = (d ℓ²)^{22ℓ}` is the parameter of Theorem `t:aisff` and `s`
depends only on `D` and a sampling parameter `β`; neither depends on `L`. The literal
raw-filter-and-trim iterates of its root give a line mutually `η/2`-close to `ℂ Γ` of matrix
product states. The probabilistic canonical-tree version achieves failure probability at most
`(L - 1) β` for arbitrary `0 < β < 1`, and specializing `β = 1 / L²` for `L ≥ 2` yields the
explicit failure bound `≤ 1 / L`
(`exists_unique_ground_state_canonical_tree_ritz_approximation_inv_length`).

**Local fix (rounding of the number of rounds):** the source takes `k = ⌈log_D s⌉ / 2` rounds,
which need not be an integer, and obtains the node bound `D s²`. The formalization takes the least
integer `k = ⌈⌈log_D s⌉ / 2⌉` with `D^{2k} ≥ s` and proves `count = D^{2k} s ≤ D² s²`. When
`⌈log_D s⌉` is even this `k` is the source's and `count ≤ D s²`, the source's bound; otherwise the
bound is up to a factor `D` weaker than the source's, and no integer number of rounds attains the
source's bound there together with the condition `s ≤ D^{2k}` of the error estimate, unless `s` is
a power of `D` (`merge_rounds_lt_of_odd`). See
`docs/paper-gaps/alvv16_unique_ground_state_tree.tex`. Applies to
`exists_unique_ground_state_tree_ritz_approximation`,
`exists_unique_ground_state_canonical_tree_ritz_approximation`,
`exists_unique_ground_state_canonical_tree_ritz_approximation_inv_length`.

**Local fix (norm of the replaced chain and bond dimension):** the improving family is that of
Theorem `t:aisff`, whose proof (line 1599) states that the replaced chain has norm `O(1)`. Its
untruncated windows give norm up to `4ℓ + 6`, which is the bound used, with the printed choice of
`ℓ`. The proof (line 1606) states bond dimension `O(d^k)`; the argument gives `(d² + 4)^{k+1}`,
which still has the theorem's form. See `docs/paper-gaps/alvv16_ff_truncated_norm.tex`. Applies to
`exists_unique_ground_state_tree_ritz_approximation`,
`exists_unique_ground_state_canonical_tree_ritz_approximation`,
`exists_unique_ground_state_canonical_tree_ritz_approximation_inv_length`.

**Local fix (viability boundary):** the improvement `Δ^k / (1 - δ)²` is stated for viability
error `δ < 1`, where it is defined; see
https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf. Applies to
`exists_unique_ground_state_tree_ritz_approximation`,
`exists_unique_ground_state_canonical_tree_ritz_approximation`,
`exists_unique_ground_state_canonical_tree_ritz_approximation_inv_length`.

**Local fix (sampling parametrization):** in the maintainer's reading of the arXiv v2 text, §6.2,
Theorem 6.1 (`t:alg1`) and its proof state overall success probability at least `1 - 1/n`, derived
by a union bound from a per-merge failure probability at most `1/n²`; Theorem 6.2 (`t:unique`)
states success at least `1 - 1/n`. The bound `(L - 1) β` is that union bound for an arbitrary
per-merge failure `β`; the parameter `β` and the sampling envelope
`s = ⌈4096 (1 + log D + log (1/β))⌉` are a sufficient parametrization chosen by the formalization,
not the source's formula. For `L ≥ 2`, the choice `β = 1/L²` is the source's per-merge bound and
gives overall failure `(L - 1)/L² < 1/L`; for `L ≤ 1` the tree is a single short leaf and the bound
is `0`. The identification of this tree with the source's algorithm, its output and its running time
is not proved. See `docs/paper-gaps/alvv16_unique_ground_state_tree.tex`. Applies to
`exists_unique_ground_state_canonical_tree_ritz_approximation`,
`exists_unique_ground_state_canonical_tree_ritz_approximation_inv_length`.

**Scope restriction (block leaves, one final trim, and tree witness):** leaves are full blocks of
length at most `4 ℓ`; each long node applies one collective trim after its `k` rounds; the bond
dimension of the output grows with `L`, through the trimming threshold; and the chain has local
dimension at least two and at least one site (at least two sites in
`exists_unique_ground_state_canonical_tree_ritz_approximation_inv_length`). In
`exists_unique_ground_state_tree_ritz_approximation`, the tree is a recursive witness with no
sampling probability. See `docs/paper-gaps/alvv16_unique_ground_state_tree.tex`. Applies to
`exists_unique_ground_state_tree_ritz_approximation`,
`exists_unique_ground_state_canonical_tree_ritz_approximation`,
`exists_unique_ground_state_canonical_tree_ritz_approximation_inv_length`.

It also contains the following results.

* `TNLean.MPS.AreaLaw.ALVV.exists_unique_ground_state_canonical_tree_ritz_approximation`: success
  probability of the merge tree for a unique frustration-free ground state.
-/

open ManyBody (interval)
open Matrix

section FrustrationFreeTree

open scoped InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

/-- A nonempty chain of local dimension at least two whose kernel is a line has a positive
spectral value above a gap. Auxiliary to ALVV, arXiv:1602.08828v2, Theorem `t:unique`,
lines 1829–1855. -/
theorem exists_pos_mem_spectrum_of_unique_ground_state {L q : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L)
    {H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ} (hH : H.IsHermitian) {gamma : ℝ}
    (hgamma : 0 < gamma) (Γ : EuclideanSpace ℂ (Fin L → Fin q))
    (huniq : ∀ x : EuclideanSpace ℂ (Fin L → Fin q), H *ᵥ x.ofLp = 0 → x ∈ ℂ ∙ Γ)
    (hgap : ∀ z ∈ spectrum ℝ H, z = 0 ∨ gamma ≤ z) :
    ∃ nu ∈ spectrum ℝ H, 0 < nu := by
  by_contra hnot
  push Not at hnot
  have hzero : hH.eigenvalues = 0 := by
    funext j
    have hmem := hH.eigenvalues_mem_spectrum_real j
    rcases hgap _ hmem with h | h
    · exact h
    · exact absurd (hnot _ hmem) (not_le.mpr (hgamma.trans_le h))
  have hH0 : H = 0 := hH.eigenvalues_eq_zero_iff.mp hzero
  have htop : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) ≤ ℂ ∙ Γ := by
    intro x _
    exact huniq x (by simp [hH0])
  have hle := Submodule.finrank_mono htop
  rw [finrank_top, finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at hle
  have hspan : Module.finrank ℂ (ℂ ∙ Γ) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℂ) ({Γ} : Set (EuclideanSpace ℂ (Fin L → Fin q)))
  have hpow : q ≤ q ^ L := Nat.le_self_pow (by omega) q
  omega

open Classical in
/-- **The merge tree with the frustration-free family for a unique ground state.** Let
`H = ∑ hᵢ` be a nearest-neighbour chain of `L ≥ 1` sites of local dimension `q ≥ 2` with
`0 ≤ hᵢ ≤ 1`, frustration free with ground state `Γ ≠ 0` (`H Γ = 0`), unique (every vector of
the kernel is a multiple of `Γ`), and with spectral gap `γ > 0` (every other spectral value is
at least `γ`). With the universal constant `A ≥ 1` of Theorem `t:aisff`, put `g = min (γ, 1)`,
`d = max (q, 2)`, `u = 1 + log d + log (1/g)`, `ℓ = ⌈A u² / g⌉`, `D = (d ℓ²)^{22ℓ}` and leaf width
`4ℓ`. On every long interval the frustration-free family of Theorem `t:aisff` is fixed: at most
`D²` operators, each of operator Schmidt rank at most `(d² + 4)^{ℓ² + 1}` at every cut. For every
`η > 0` and `0 < β < 1`, put `s = ⌈4096 (1 + log D + log (1/β))⌉`, `k = ⌈⌈log_D s⌉ / 2⌉` and
`count = D^{2k} s ≤ D² s²`. There is a merge tree whose long parents are literal sampled merges,
with `k` rounds of these families and a collective trim, whose node spaces are all
`3/200`-viable for `ℂ Γ` of dimension at most `count`, and whose root, after its
raw-filter-and-trim iterates and Ritz extraction, gives a line mutually `η/2`-close to `ℂ Γ` of
matrix product states. Neither `D` nor `count` depends on `L`.

Existence form of ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855, under the
local fix and the scope restriction of this module; the running time is not formalized. -/
theorem exists_unique_ground_state_tree_ritz_approximation :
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
    ∃ hwidth : 1 ≤ width,
    ∃ (Nfam : LongIntervalIndex L width → ℕ)
      (W : ∀ J : LongIntervalIndex L width, Fin (Nfam J) →
        Matrix (interval L J.val.1 J.val.2 → Fin q) (interval L J.val.1 J.val.2 → Fin q) ℂ),
      (∀ J, Nfam J ≤ D ^ 2) ∧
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
      let k := (Nat.clog D s + 1) / 2
      let count := D ^ (2 * k) * s
      count ≤ D ^ 2 * s ^ 2 ∧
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
              sampledIntervalTrim L q J.val.1 J.val.2 (F J) k s xi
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
  obtain ⟨A, hA, hff⟩ := exists_frustrationFree_improving_family_words_regionTensorCoordinates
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
  have hdq : d = q := max_eq_left hq
  have hg : 0 < g := lt_min hgamma one_pos
  have hg1 : g ≤ 1 := min_le_right gamma 1
  have hu : 1 ≤ u := by
    have h2 : (1 : ℝ) ≤ d := by exact_mod_cast (le_max_right q 2).trans' (by norm_num)
    have := Real.log_nonneg h2
    have := Real.log_nonneg (one_le_one_div hg hg1)
    dsimp only [u]
    linarith
  have hℓ : 1 ≤ ℓ := by
    apply Nat.one_le_iff_ne_zero.mpr
    apply ne_of_gt
    apply Nat.ceil_pos.mpr
    have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu
    have : 0 < A * u ^ 2 := by positivity
    positivity
  have hd2 : 2 ≤ d := le_max_right q 2
  have hD : 2 ≤ D := by
    have hbase : 2 ≤ d * ℓ ^ 2 :=
      hd2.trans (by simpa only [mul_one] using Nat.mul_le_mul_left d (Nat.one_le_pow 2 ℓ hℓ))
    exact Nat.one_lt_pow (by omega) (by omega)
  have hwidth : 1 ≤ width := by simp only [width]; omega
  refine ⟨hwidth, ?_⟩
  have hfam : ∀ J : LongIntervalIndex L width, ∃ (N : ℕ)
      (W : Fin N → Matrix (interval L J.val.1 J.val.2 → Fin q)
        (interval L J.val.1 J.val.2 → Fin q) ℂ) (Δ : ℝ),
      N ≤ D ^ 2 ∧ 0 < Δ ∧ (D : ℝ) ^ 12 * Δ ≤ 1 / 100000 ∧
      (∀ j c, operatorSchmidtRank ((W j).reindex
        (ManyBody.cutEquiv (fun _ ↦ Fin q)
            (Finset.univ.filter fun v : ↥(interval L J.val.1 J.val.2) ↦
          (v : Fin L) ∈ interval L 0 c))
        (ManyBody.cutEquiv (fun _ ↦ Fin q)
            (Finset.univ.filter fun v : ↥(interval L J.val.1 J.val.2) ↦
          (v : Fin L) ∈ interval L 0 c))) ≤ (d ^ 2 + 4) ^ (ℓ ^ 2 + 1)) ∧
      ∀ (k : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)))
        (δ : ℝ),
        Submodule.IsViable δ S (G.map (Entropy.regionTensorCoordinates q
          (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap) → δ < 1 →
        Submodule.IsViable (Δ ^ k / (1 - δ) ^ 2)
          (⨆ w : Fin k → Fin N, S.map ((List.ofFn fun j ↦
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := interval L J.val.1 J.val.2 → Fin q)
              (W (w j))).prod :
              EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →ₗ[ℂ]
                EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)))
          (G.map (Entropy.regionTensorCoordinates q
            (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap) := fun J ↦
    (hff L q J.val.1 J.val.2 J.property.1 J.property.2.1 Φ h0 h1 gamma hgamma Γ
      hΓ huniq hgap).2.2
  choose Nfam W Δ hN hΔ hbudget hrankW himprove using hfam
  refine ⟨Nfam, W, hN, hrankW, ?_⟩
  intro F eta heta beta hbeta hbeta1 s k count
  have hrankG : Module.finrank ℂ G = 1 := hrank
  have hG : G ≠ ⊥ := (Submodule.span_singleton_eq_bot.not).mpr hΓ0
  -- the reference for collective trimming, at the error `1/10000`
  obtain ⟨Btree, hBtree, -, htrim⟩ := htrimAll L q Φ h0 h1 0 nu gamma hgamma hmu hnu
    hnu0 hgap' (1 / 10000) (by norm_num) (by norm_num)
  dsimp only at htrim
  rw [hGeq, hrank] at htrim
  -- the final refinement, before the tree
  have key := hrefine L q Φ h0 h1 0 nu gamma hgamma hmu hnu hnu0 hgap' Btree D hBtree
    (by omega) eta heta
  dsimp only at key
  rw [hGeq, hrank] at key
  obtain ⟨B, -, -, -, -, -, -, -, hxi, hxiTree, -, hterminal⟩ := key
  set xi := 1 / (1000 * (((max Btree (1 ^ 2 * B)) * ⌈100 * (D : ℝ) ^ 12 /
    (gamma / (‖∑ i, Φ.term i‖ - 0) * (eta * gamma / (2 * (‖∑ i, Φ.term i‖ - 0) + eta * gamma)))⌉₊ :
      ℕ) : ℝ) * Real.sqrt ((L : ℝ) + 1))
  have hroot1 : 1 ≤ Real.sqrt ((L : ℝ) + 1) := Real.one_le_sqrt.mpr
    (by linarith only [(Nat.cast_nonneg L : (0 : ℝ) ≤ (L : ℝ))])
  have hxi1 : xi ≤ 1 := by
    refine hxiTree.trans ?_
    have hB1 : (1 : ℝ) ≤ Btree := by exact_mod_cast hBtree
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [one_le_mul_of_one_le_of_one_le hB1 hroot1]
  -- sampling size and the number of rounds
  obtain ⟨hs1, -, -, -⟩ := Real.viable_node_uniform_sampling_size hD (le_refl 1) hbeta hbeta1.le
  simp only [Nat.cast_one, Real.log_one, add_zero, mul_one] at hs1
  have hs2 : 2 ≤ s := by
    have hlogD : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D))
    have hlogb : 0 ≤ Real.log (1 / beta) :=
      Real.log_nonneg (by rw [le_div_iff₀ hbeta]; linarith)
    have hceil := Nat.le_ceil (4096 * (1 + Real.log (D : ℝ) + Real.log (1 / beta)))
    have : (2 : ℝ) ≤ s := le_trans (by nlinarith) hceil
    exact_mod_cast this
  obtain ⟨hk1, hsk, hkD⟩ := merge_rounds_bounds hD hs2
  have hcount2 : count ≤ D ^ 2 * s ^ 2 := by
    calc count = D ^ (2 * k) * s := rfl
      _ ≤ (D ^ 2 * s) * s := Nat.mul_le_mul_right s hkD
      _ = D ^ 2 * s ^ 2 := by ring
  refine ⟨hcount2, ?_⟩
  have hcountsq : count * count ≤ D ^ 12 * s ^ 6 := by
    calc count * count ≤ (D ^ 2 * s ^ 2) * (D ^ 2 * s ^ 2) := Nat.mul_le_mul hcount2 hcount2
      _ = D ^ 4 * s ^ 4 := by ring
      _ ≤ D ^ 12 * s ^ 6 := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by norm_num))
          (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hleaf : q ^ width ≤ count := by
    have hqD : q ^ width ≤ D := by
      calc q ^ width = q ^ (4 * ℓ) := rfl
        _ ≤ q ^ (22 * ℓ) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (d * ℓ ^ 2) ^ (22 * ℓ) := Nat.pow_le_pow_left
          ((le_max_left q 2).trans (by
            simpa only [mul_one] using Nat.mul_le_mul_left d (Nat.one_le_pow 2 ℓ hℓ))) _
    calc q ^ width ≤ D := hqD
      _ ≤ D ^ (2 * k) := Nat.le_self_pow (by omega) D
      _ ≤ D ^ (2 * k) * s := Nat.le_mul_of_pos_right _ (by omega)
  have htree := exists_balanced_sampled_interval_tree_of_power (rG := 1) hwidth
    (by omega : 1 ≤ q) hD le_rfl G hxi hxi1 Nfam F hN hbeta hbeta1 k count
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
    have hQ : Module.finrank ℂ Wm ≤ (D ^ (2 * k) * s) ^ 2 := by
      calc Module.finrank ℂ Wm ≤ Module.finrank ℂ S1 * Module.finrank ℂ S2 :=
            finrank_adjacentIntervalMerge_le hpm hmr S1 S2
        _ ≤ count * count := Nat.mul_le_mul hd1 hd2'
        _ = (D ^ (2 * k) * s) ^ 2 := by ring
    have hWT : Submodule.IsViable (1 / 4 : ℝ) Wm (G.map C.toLinearEquiv.toLinearMap) :=
      hmerged.of_le (by norm_num)
    obtain ⟨Good, -, hbad, -, hout⟩ :=
      Submodule.exists_measurable_sampledWordImage_event (F J)
        (G.map C.toLinearEquiv.toLinearMap) (Δ J)
        (fun a S δ hS hδ ↦ himprove J a S δ hS hδ) k s hs1 Wm hW hWT (by norm_num)
    have e : 2 * Module.finrank ℂ (G.map C.toLinearEquiv.toLinearMap) = 2 := by
      rw [LinearEquiv.finrank_map_eq, hrankG]
    refine ⟨Good, ?_, ?_⟩
    · convert hbad using 6
      exact e.symm
    intro U hU
    obtain ⟨-, hfiltered⟩ := hout U hU
    obtain ⟨-, herror⟩ := merge_power_error_le hD hk1 hsk hQ0 hQ (hΔ J).le (hbudget J)
    have hsmall : Submodule.IsViable (1 / 400 : ℝ)
        (Submodule.sampledWordImage (F J) k s Wm U)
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
    ⟨(hspaces p r hpr hrL).1, (hspaces p r hpr hrL).2.1⟩, hdimS, hRW, hdimR, hGR, hRG, hmps⟩

end TNLean.MPS.AreaLaw.ALVV

end FrustrationFreeTree

section FrustrationFreeCanonicalTree

/-!
## Success probability of the merge tree for a unique frustration-free ground state

ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855, runs the merge tree of
Theorem `t:alg1` with the frustration-free family of Theorem `t:aisff`, lines 1580–1609, sampling
afresh at every merge. This file proves that the randomly sampled tree succeeds on a measurable
event: with one independent rank-independent Haar coordinate for every interval, every node has
dimension at most `count = D^{2k} s ≤ D² s²` for every coordinate, the root and all internal nodes
are `3/200`-viable for `ℂ Γ` outside a set of measure at most `(L - 1) β`, and on the success event
the raw-filter-and-trim iterates of the root with a Ritz extraction give a line of matrix product
states mutually `η/2`-close to `ℂ Γ`. Here `s = ⌈4096 (1 + log D + log (1/β))⌉`. For fixed `β`
neither `D` nor `count` depends on `L`; at a fixed whole-tree failure probability, such as
`β = 1/L²`, `s` and `count` grow like `log L`, so no uniform constant node dimension follows at that
confidence.
-/

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal
open MeasureTheory

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

/-- **Success probability of the merge tree for a unique frustration-free ground state.** Under
the hypotheses and with the parameters of `exists_unique_ground_state_tree_ritz_approximation`,
for every `η > 0` and `0 < β < 1` there are a trimming radius `ξ > 0`, a number of refinement
rounds and an output bond dimension, all fixed before the coordinates, such that the canonical
tree with `k` rounds and one collective trim has every node of dimension at most `count` for
every coordinate, and outside a measurable set of measure at most `(L - 1) β` its root and
internal nodes are `3/200`-viable for `ℂ Γ` and the refinement of its root gives a line of matrix
product states mutually `η/2`-close to `ℂ Γ`.

ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855, in its probabilistic form, under
the markers of this module; the running time is not formalized. -/
theorem exists_unique_ground_state_canonical_tree_ritz_approximation :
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
    ∃ hwidth : 1 ≤ width,
    ∃ (Nfam : LongIntervalIndex L width → ℕ)
      (W : ∀ J : LongIntervalIndex L width, Fin (Nfam J) →
        Matrix (interval L J.val.1 J.val.2 → Fin q) (interval L J.val.1 J.val.2 → Fin q) ℂ),
      (∀ J, Nfam J ≤ D ^ 2) ∧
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
      let k := (Nat.clog D s + 1) / 2
      let count := D ^ (2 * k) * s
      count ≤ D ^ 2 * s ^ 2 ∧
      ∃ (xi : ℝ) (n Bout : ℕ), 0 < xi ∧
        (∀ (U : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
          Module.finrank ℂ (balancedIntervalSpace (canonicalWordTrimOperation Nfam F k s xi U)
            width hwidth p r) ≤ count) ∧
        let Good := canonicalWordTrimTreeGood hwidth Nfam F k s xi G (3 / 200)
        MeasurableSet Good ∧
        intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
        ∀ U ∈ Good,
          let S0 := balancedIntervalSpace (canonicalWordTrimOperation Nfam F k s xi U)
            width hwidth 0 L
          let S := fullIntervalFilterTrimIterate L q Kraw xi S0 n
          let W := nativeFullIntervalSpace L q S
          let R := W.ritzSubspace (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) 1
          Module.finrank ℂ S ≤ count ∧ R ≤ W ∧ Module.finrank ℂ R = 1 ∧
            Submodule.IsCloseTo (eta / 2) G R ∧ Submodule.IsCloseTo (eta / 2) R G ∧
            ∀ w ∈ R, IsOpenMPS L q Bout (fun x ↦ w x) := by
  classical
  obtain ⟨A, hA, hff⟩ := exists_frustrationFree_improving_family_words_regionTensorCoordinates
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
  have hdq : d = q := max_eq_left hq
  have hg : 0 < g := lt_min hgamma one_pos
  have hg1 : g ≤ 1 := min_le_right gamma 1
  have hu : 1 ≤ u := by
    have h2 : (1 : ℝ) ≤ d := by exact_mod_cast (le_max_right q 2).trans' (by norm_num)
    have := Real.log_nonneg h2
    have := Real.log_nonneg (one_le_one_div hg hg1)
    dsimp only [u]
    linarith
  have hℓ : 1 ≤ ℓ := by
    apply Nat.one_le_iff_ne_zero.mpr
    apply ne_of_gt
    apply Nat.ceil_pos.mpr
    have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu
    have : 0 < A * u ^ 2 := by positivity
    positivity
  have hd2 : 2 ≤ d := le_max_right q 2
  have hD : 2 ≤ D := by
    have hbase : 2 ≤ d * ℓ ^ 2 :=
      hd2.trans (by simpa only [mul_one] using Nat.mul_le_mul_left d (Nat.one_le_pow 2 ℓ hℓ))
    exact Nat.one_lt_pow (by omega) (by omega)
  have hwidth : 1 ≤ width := by simp only [width]; omega
  refine ⟨hwidth, ?_⟩
  have hfam : ∀ J : LongIntervalIndex L width, ∃ (N : ℕ)
      (W : Fin N → Matrix (interval L J.val.1 J.val.2 → Fin q)
        (interval L J.val.1 J.val.2 → Fin q) ℂ) (Δ : ℝ),
      N ≤ D ^ 2 ∧ 0 < Δ ∧ (D : ℝ) ^ 12 * Δ ≤ 1 / 100000 ∧
      (∀ j c, operatorSchmidtRank ((W j).reindex
        (ManyBody.cutEquiv (fun _ ↦ Fin q)
            (Finset.univ.filter fun v : ↥(interval L J.val.1 J.val.2) ↦
          (v : Fin L) ∈ interval L 0 c))
        (ManyBody.cutEquiv (fun _ ↦ Fin q)
            (Finset.univ.filter fun v : ↥(interval L J.val.1 J.val.2) ↦
          (v : Fin L) ∈ interval L 0 c))) ≤ (d ^ 2 + 4) ^ (ℓ ^ 2 + 1)) ∧
      ∀ (k : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)))
        (δ : ℝ),
        Submodule.IsViable δ S (G.map (Entropy.regionTensorCoordinates q
          (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap) → δ < 1 →
        Submodule.IsViable (Δ ^ k / (1 - δ) ^ 2)
          (⨆ w : Fin k → Fin N, S.map ((List.ofFn fun j ↦
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := interval L J.val.1 J.val.2 → Fin q)
              (W (w j))).prod :
              EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →ₗ[ℂ]
                EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)))
          (G.map (Entropy.regionTensorCoordinates q
            (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap) := fun J ↦
    (hff L q J.val.1 J.val.2 J.property.1 J.property.2.1 Φ h0 h1 gamma hgamma Γ
      hΓ huniq hgap).2.2
  choose Nfam W Δ hN hΔ hbudget hrankW himprove using hfam
  refine ⟨Nfam, W, hN, hrankW, ?_⟩
  intro F eta heta beta hbeta hbeta1 s k count
  have hrankG : Module.finrank ℂ G = 1 := hrank
  have hG : G ≠ ⊥ := (Submodule.span_singleton_eq_bot.not).mpr hΓ0
  -- the reference for collective trimming, at the error `1/10000`
  obtain ⟨Btree, hBtree, -, htrim⟩ := htrimAll L q Φ h0 h1 0 nu gamma hgamma hmu hnu
    hnu0 hgap' (1 / 10000) (by norm_num) (by norm_num)
  dsimp only at htrim
  rw [hGeq, hrank] at htrim
  -- the final refinement, before the tree
  have key := hrefine L q Φ h0 h1 0 nu gamma hgamma hmu hnu hnu0 hgap' Btree D hBtree
    (by omega) eta heta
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
  -- sampling size and the number of rounds
  obtain ⟨hs1, -, hfail64, hfailure⟩ :=
    Real.viable_node_uniform_sampling_size hD (le_refl 1) hbeta hbeta1.le
  simp only [Nat.cast_one, Real.log_one, add_zero, mul_one] at hs1 hfail64 hfailure
  have hs2 : 2 ≤ s := by
    have hlogD : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D))
    have hlogb : 0 ≤ Real.log (1 / beta) :=
      Real.log_nonneg (by rw [le_div_iff₀ hbeta]; linarith)
    have hceil := Nat.le_ceil (4096 * (1 + Real.log (D : ℝ) + Real.log (1 / beta)))
    have : (2 : ℝ) ≤ s := le_trans (by nlinarith) hceil
    exact_mod_cast this
  obtain ⟨hk1, hsk, hkD⟩ := merge_rounds_bounds hD hs2
  have hcount2 : count ≤ D ^ 2 * s ^ 2 := by
    calc count = D ^ (2 * k) * s := rfl
      _ ≤ (D ^ 2 * s) * s := Nat.mul_le_mul_right s hkD
      _ = D ^ 2 * s ^ 2 := by ring
  refine ⟨hcount2, ?_⟩
  have hcountsq : count * count ≤ D ^ 12 * s ^ 6 := by
    calc count * count ≤ (D ^ 2 * s ^ 2) * (D ^ 2 * s ^ 2) := Nat.mul_le_mul hcount2 hcount2
      _ = D ^ 4 * s ^ 4 := by ring
      _ ≤ D ^ 12 * s ^ 6 := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by norm_num))
          (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hleaf : q ^ width ≤ count := by
    have hqD : q ^ width ≤ D := by
      calc q ^ width = q ^ (4 * ℓ) := rfl
        _ ≤ q ^ (22 * ℓ) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (d * ℓ ^ 2) ^ (22 * ℓ) := Nat.pow_le_pow_left
          ((le_max_left q 2).trans (by
            simpa only [mul_one] using Nat.mul_le_mul_left d (Nat.one_le_pow 2 ℓ hℓ))) _
    calc q ^ width ≤ D := hqD
      _ ≤ D ^ (2 * k) := Nat.le_self_pow (by omega) D
      _ ≤ D ^ (2 * k) * s := Nat.le_mul_of_pos_right _ (by omega)
  have hprofile := finrank_balancedIntervalSpace_canonicalWordTrimOperation_le hwidth
    (by omega : 1 ≤ q) Nfam F hN hxi.le hxi1 hleaf le_rfl
  have hself : Submodule.IsCloseTo 0 G G := by
    rw [Submodule.isCloseTo_iff]
    intro t ht
    rw [Submodule.starProjection_eq_self_iff.mpr ht, sub_zero, one_mul]
  -- the fixed-child failure bound of one canonical parent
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
          (canonicalSampledIntervalWordTrim L q J.val.1 J.val.2 (F J) k s xi
            (adjacentIntervalMerge L q J.val.1 m J.val.2 hpm hmr S1 S2) v)
          (G.map (Entropy.regionTensorCoordinates q
            (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap)} ≤
        ENNReal.ofReal beta := by
    intro J m hpm hmr S1 S2 hS1 hS2 hd1 hd2'
    have hbad := rankUnitaryHaar_canonical_interval_word_image_failure_le hpm hmr hD
      (by omega : 1 ≤ s) hk1 hsk G G hG (by norm_num : (0 : ℝ) ≤ 1 / 10000) hself hself
      (hΔ J).le (hbudget J) (F J) (fun a S δ hS hδ ↦ himprove J a S δ hS hδ)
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
          (wordFamily (F J) k i).toLinearMap)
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
  have hmeas := measurableSet_canonicalWordTrimTreeGood hwidth Nfam F k s xi G (3 / 200)
  have hprob := intervalSamplingMeasure_canonicalWordTrimTreeGood_compl_le hwidth
    (by omega : 1 ≤ q) Nfam F hN hxi.le hxi1 hleaf le_rfl G (by norm_num : (0 : ℝ) ≤ 3 / 200)
    (ENNReal.ofReal beta) hnode
  exact ⟨xi, _, _, hxi, hprofile, hmeas, hprob, fun U hU ↦
    have hroot := hterminal count _ (hprofile U 0 L (Nat.zero_le L) le_rfl)
      ((isViable_fullInterval_iff_isCloseTo _ G).mp hU.1)
    ⟨hroot.2.2.1, hroot.2.2.2.1, hroot.2.2.2.2.1, hroot.2.2.2.2.2.1, hroot.2.2.2.2.2.2.1,
      hroot.2.2.2.2.2.2.2⟩⟩

/-- **Theorem 6.2 (`t:unique`) at the source's `1 - 1/L` success probability.** Specializes
`exists_unique_ground_state_canonical_tree_ritz_approximation` to `β = 1 / L²` for `L ≥ 2`,
yielding overall failure probability at most `(L - 1) / L² < 1 / L` (matching the `1 - 1/n`
guarantee of ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855). -/
theorem exists_unique_ground_state_canonical_tree_ritz_approximation_inv_length :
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
    ∃ hwidth : 1 ≤ width,
    ∃ (Nfam : LongIntervalIndex L width → ℕ)
      (W : ∀ J : LongIntervalIndex L width, Fin (Nfam J) →
        Matrix (interval L J.val.1 J.val.2 → Fin q) (interval L J.val.1 J.val.2 → Fin q) ℂ),
      (∀ J, Nfam J ≤ D ^ 2) ∧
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
      let k := (Nat.clog D s + 1) / 2
      let count := D ^ (2 * k) * s
      count ≤ D ^ 2 * s ^ 2 ∧
      ∃ (xi : ℝ) (n Bout : ℕ), 0 < xi ∧
        (∀ (U : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
          Module.finrank ℂ (balancedIntervalSpace (canonicalWordTrimOperation Nfam F k s xi U)
            width hwidth p r) ≤ count) ∧
        let Good := canonicalWordTrimTreeGood hwidth Nfam F k s xi G (3 / 200)
        MeasurableSet Good ∧
        intervalSamplingMeasure L q Goodᶜ ≤ ENNReal.ofReal (1 / (L : ℝ)) ∧
        ∀ U ∈ Good,
          let S0 := balancedIntervalSpace (canonicalWordTrimOperation Nfam F k s xi U)
            width hwidth 0 L
          let S := fullIntervalFilterTrimIterate L q Kraw xi S0 n
          let W := nativeFullIntervalSpace L q S
          let R := W.ritzSubspace (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) 1
          Module.finrank ℂ S ≤ count ∧ R ≤ W ∧ Module.finrank ℂ R = 1 ∧
            Submodule.IsCloseTo (eta / 2) G R ∧ Submodule.IsCloseTo (eta / 2) R G ∧
            ∀ w ∈ R, IsOpenMPS L q Bout (fun x ↦ w x) := by
  obtain ⟨A, hA, hall⟩ := exists_unique_ground_state_canonical_tree_ritz_approximation
  refine ⟨A, hA, fun L q hq hL Φ h0 h1 gamma hgamma Γ hΓ0 hΓ huniq hgap ↦ ?_⟩
  obtain ⟨hwidth, Nfam, W, hN, hrank, htree⟩ :=
    hall L q hq (by omega) Φ h0 h1 gamma hgamma Γ hΓ0 hΓ huniq hgap
  refine ⟨hwidth, Nfam, W, hN, hrank, fun eta heta ↦ ?_⟩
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

end FrustrationFreeCanonicalTree

section UniqueGroundStateTree

open MeasureTheory Matrix
open scoped BigOperators ComplexOrder MatrixOrder ENNReal Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.ALVV

open Classical in
/-- **The refined output for a unique frustration-free ground state.** Let `H = ∑ hᵢ` be a
nearest-neighbour chain with `0 ≤ hᵢ ≤ 1`, frustration free with ground state `Γ ≠ 0`
(`H Γ = 0`), unique (every vector of the kernel is a multiple of `Γ`), and with spectral gap
`γ > 0` (every other spectral value is at least `γ`). The physical soft families on the actual
resampling tree have a measurable success event of failure probability at most `1/(L+1)²`.
For every `η > 0` the refinement of the actual root on that event, with its Ritz extraction,
gives a line mutually `η/2`-close to `ℂ Γ`, consisting of matrix product states of bond
dimension `Bscale · count²`, with `count ≤ Ccount (2(L+1))²` and
`Bscale ≤ C (2(L+1)(1+1/η))^k`.

Existence form of ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855; the running
time is not formalized.

**Scope restriction (degenerate-gap tree):** the per-node families are the families of
the degenerate-gap tree, not the frustration-free family of Theorem `t:aisff`; hence the
per-node dimension is the degenerate-gap count `max (q^width) (D² · K · 2 · (L+2)²)`
rather than the source's constant `D s²`, and no running time is asserted. See
`docs/paper-gaps/alvv16_unique_ground_state_tree.tex`. -/
theorem exists_unique_ground_state_refined_ritz_approximation
    (q : ℕ) (hq : 2 ≤ q) (gamma : ℝ) (hgamma : 0 < gamma) :
    ∃ u Ccount : ℕ, 2 ≤ u ∧ 1 ≤ Ccount ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℝ, 0 < C ∧ ∃ kexp : ℕ,
    let ell := u ^ 8
    let m := u ^ 10
    let k := u ^ 16
    let D := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
    let width := 4 * ell
    ∀ (L : ℕ)
      (Φ : ManyBody.BondInteraction L q)
      (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
      (Γ : EuclideanSpace ℂ (Fin L → Fin q)),
    let H := Φ.hamiltonian
    Γ ≠ 0 → H *ᵥ Γ.ofLp = 0 →
    (∀ x : EuclideanSpace ℂ (Fin L → Fin q), H *ᵥ x.ofLp = 0 → x ∈ ℂ ∙ Γ) →
    (∀ z ∈ spectrum ℝ H, z = 0 ∨ gamma ≤ z) →
    let G := ℂ ∙ Γ
    let threshold := K * (1 + 1) * (L + 2) ^ 2
    let rounds := q * L
    let count := max (q ^ width) (D ^ 2 * threshold)
    let Kraw := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) (1 - ‖H‖⁻¹ • H)
    ∃ xiInit : ℝ, 0 < xiInit ∧
    ∃ hwidth : 1 ≤ width,
    ∃ (N : LongIntervalIndex L width → ℕ)
      (F : ∀ J : LongIntervalIndex L width,
        Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
          EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)),
      let thresholdFamily := fun _ : LongIntervalIndex L width ↦ threshold
      let Good := canonicalIntervalResamplingGood D rounds hwidth thresholdFamily N F xiInit G 0 L
      MeasurableSet Good ∧
      intervalResamplingMeasure L q rounds Goodᶜ ≤ ENNReal.ofReal (1 / ((L : ℝ) + 1) ^ 2) ∧
      count ≤ Ccount * ((L + 1) * (1 + 1)) ^ 2 ∧
      ∀ eta : ℝ, 0 < eta →
      let Z := ((L : ℝ) + 1) * ((1 : ℝ) + 1) * (1 + 1 / eta)
      ∃ (roundsRef : ℕ) (xiRef : ℝ) (Bscale : ℕ), 0 < xiRef ∧ (Bscale : ℝ) ≤ C * Z ^ kexp ∧
        ∀ U ∈ Good,
          let S0 := balancedIntervalSpace (canonicalIntervalResamplingOperation
            D rounds thresholdFamily N F xiInit U) width hwidth 0 L
          let S := fullIntervalFilterTrimIterate L q Kraw xiRef S0 roundsRef
          let W := nativeFullIntervalSpace L q S
          let hH : H.IsHermitian :=
            (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
          let R := W.ritzSubspace (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) 1
          Module.finrank ℂ S ≤ count ∧ R ≤ W ∧ Module.finrank ℂ R = 1 ∧
            Submodule.IsCloseTo (eta / 2) G R ∧ Submodule.IsCloseTo (eta / 2) R G ∧
            ∀ v ∈ R, IsOpenMPS L q (Bscale * count ^ 2) (fun x ↦ v x) := by
  classical
  obtain ⟨u, Ccount, hu, hCcount, K, hK, C, hC, kexp, hall⟩ :=
    exists_physical_soft_tree_refined_ritz_approximation q hq gamma hgamma
  refine ⟨u, Ccount, hu, hCcount, K, hK, C, hC, kexp, ?_⟩
  intro ell m k D width L Φ h0 h1 Γ H hΓ0 hΓ huniq hgap
  let hH : H.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  have hGeq := hH.spectralSpanLE_zero_eq_span_singleton hgamma Γ hΓ huniq hgap
  have hmu := hH.zero_mem_spectrum_of_mulVec_eq_zero hgamma Γ hΓ0 hΓ hgap
  have hgap' : ∀ z ∈ spectrum ℝ H, z = 0 ∨ 0 + gamma ≤ z := by
    simpa only [zero_add] using hgap
  have key := hall L Φ h0 h1 0 hmu hgap'
  have hrank : Module.finrank ℂ (ℂ ∙ Γ) = 1 := finrank_span_singleton hΓ0
  dsimp only at key ⊢
  rw [hGeq, hrank] at key
  simpa only [Nat.cast_one] using key

end TNLean.MPS.AreaLaw.ALVV

end UniqueGroundStateTree
