/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.LDCanonicalTreeOutput
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.MergeRounds

/-!
# Reaching the printed node bound `D s²` of the low-density merge tree

ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`, lines 1869–1878), runs the merge tree of Theorem
6.1 (`t:alg1`, lines 1777–1818) with the low-density improving families of Theorem `t:aisgapless`
(lines 1027–1041) under Assumption (LD) (lines 281–284). In `LDCanonicalTree` and
`LDCanonicalTreeOutput`, running `⌈log_{D'} ((D')² s)⌉` rounds of a `(D')²`-sized family yields
node dimension `count = (D')⁶ s³`.

This file eliminates the cubic `(D')⁶ s³` node-dimension overhead without duplicating any
five-region physical construction. Taking the dyadic index `i = 2` (`m' = 4 m`, comparison loss
`ν = 1 / 51200`) of `exists_fixed_bandwidth_long_interval_dyadic_low_energy_word_family` and
setting the single-base count `D := (D')² = (m' ℓ²)^{44 ℓ}` (where `D' = (m' ℓ²)^{22 ℓ}`):
- every long interval (`4 ℓ < r - p`) carries a family of `N ≤ (D')² = D` operators;
- the suppression budget satisfies `D⁶ Δ = (D')¹² Δ ≤ 10⁻⁵`;
- `log D = 2 log D' ≤ 44 (C + 1) (6 + 2 log(C + 1)) u³ / g` retains the `O(u³ / g)` scaling.

Running `c = ⌈log_D s⌉` rounds of this single-base family at every long merge gives node dimension
`count = D^c s ≤ D s²` for every coordinate and all `c ≥ 1` (even and odd, including `c = 1`),
matching the printed ALVV node bound `D s²`, while keeping joint viability failure at most
`(L - 1) β`. Composing with `exists_ld_tree_reference_bond_log_bound`,
`exists_ld_root_refinement_orthonormal_ritz_output`, and
`one_sub_inv_lt_probMeasure_of_inv_sq_compl_le` yields, at `β = 1 / L²` (`L ≥ 2`), probability
strictly greater than `1 - 1 / L` of extracting `dim G(η_LD - μ)` orthonormal open-MPS Ritz
vectors of energy at most `E₀ + η_LD - μ + δ` with deterministic refinement bond envelope
`M₀ = D s²`.

**Local fix (state count and sampling):** `r = dim G(η_LD)` is false-source
(`exists_chain_no_orthonormal_full_window_energy_le`); exact-margin extraction gives
`dim G(η_LD - μ)` states (line 1880). `β` and `s` parametrize sampling; `β = 1 / L²` gives
`1 - 1 / L`.

**Scope restriction (modified tree, fixed bandwidth, running time):** full leaves (`≤ 4 ℓ`),
one final trim per long node, fixed-bandwidth constants, `q ≥ 2`,
`3 w (⌈log₂ L⌉ + 1) ≤ η_LD` (or `+ 2` with root refinement), and no running-time bound or
identification with the printed algorithm. See `docs/paper-gaps/alvv16_low_energy_family_scope.tex`
and `docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

open ManyBody (interval)
open MeasureTheory
open scoped MatrixOrder ENNReal

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw Matrix

section SingleBaseNestedNode

/-- **Joint failure of the canonical tree with per-interval targets for a single-base bound.**
If every family has at most `B` operators with `B^k s ≤ count`, leaves have dimension at most
`count`, and every canonical midpoint parent of `δ`-viable children of dimension at most `count`
fails to be `δ`-viable for its target on a set of measure at most `β`, then the root `[0, L)` and
all internal intervals are `δ`-viable for their own targets outside a set of measure at most
`(L - 1) β`. Auxiliary to ALVV, arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
theorem intervalSamplingMeasure_canonicalWordTrimTreeGoodOfTargets_compl_le_of_bound
    {L q width B power s count : ℕ} (hwidth : 1 ≤ width) (hq : 1 ≤ q)
    (N : LongIntervalIndex L width → ℕ)
    (F : ∀ J : LongIntervalIndex L width,
      Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))
    (hN : ∀ J, N J ≤ B) {xi : ℝ} (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (hleaf : q ^ width ≤ count) (hcount : B ^ power * s ≤ count)
    (T : ℕ → ℕ → Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) {delta : ℝ}
    (hdelta : 0 ≤ delta) (beta : ℝ≥0∞)
    (hnode : ∀ (J : LongIntervalIndex L width),
      let j := J.val.1 + (J.val.2 - J.val.1) / 2
      ∀ (hpj : J.val.1 ≤ j) (hjr : j ≤ J.val.2)
      (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 j → Fin q)))
      (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L j J.val.2 → Fin q))),
      Submodule.IsViable delta S1
        ((T J.val.1 j).map (Entropy.regionTensorCoordinates q
          (interval L J.val.1 j)).toLinearEquiv.toLinearMap) →
      Submodule.IsViable delta S2
        ((T j J.val.2).map (Entropy.regionTensorCoordinates q
          (interval L j J.val.2)).toLinearEquiv.toLinearMap) →
      Module.finrank ℂ S1 ≤ count → Module.finrank ℂ S2 ≤ count →
      Matrix.rankUnitaryHaar (Fintype.card (interval L J.val.1 J.val.2 → Fin q))
        {v | ¬Submodule.IsViable delta
          (canonicalSampledIntervalWordTrim L q J.val.1 J.val.2 (F J) power s xi
            (adjacentIntervalMerge L q J.val.1 j J.val.2 hpj hjr S1 S2) v)
          ((T J.val.1 J.val.2).map (Entropy.regionTensorCoordinates q
            (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap)} ≤ beta) :
    intervalSamplingMeasure L q
        (canonicalWordTrimTreeGoodOfTargets hwidth N F power s xi T delta)ᶜ ≤
      ((L - 1 : ℕ) : ℝ≥0∞) * beta := by
  have hprofile := finrank_balancedIntervalSpace_canonicalWordTrimOperation_le_of_bound hwidth hq
    N F hN hxi0 hxi1 hleaf hcount
  have hroot := pi_independentIntervalTree_joint_failure_le_of_targets
    (Ω := fun J ↦ Matrix.rankUnitaryProduct
      (Fintype.card (interval L J.1.val J.2.val → Fin q)))
    (fun J W v ↦ canonicalSampledIntervalWordTrim L q J.val.1 J.val.2 (F J) power s xi W v)
    (fun J W hW ↦ measurable_projectionMatrix_canonicalSampledIntervalWordTrim
      (F J) power s xi W hW) hwidth
    (fun J ↦ Matrix.rankUnitaryHaar (Fintype.card (interval L J.1.val J.2.val → Fin q)))
    T delta hdelta beta 0 L (Nat.zero_le L) le_rfl (by
      intro a b hab hbL hlong U j haj hjb J left right hleft hright
      exact hnode J haj hjb left right hleft hright
        (hprofile U a j haj (hjb.trans hbL)) (hprofile U j b hjb hbL))
  simpa only [canonicalWordTrimTreeGoodOfTargets, Set.compl_ofPred, Nat.sub_zero,
    intervalSamplingMeasure, canonicalWordTrimOperation] using hroot

/-- **Single-base canonical node failure for nested low-density windows.** For fixed children of
dimension at most `B^power * s` viable for an upper target `G` (`ε`-close to `Thi`), a single-base
family bound `B ≥ 2` with `B⁶ Δ ≤ 10⁻⁵`, `1 ≤ power`, `s ≤ B^power`, and `Tlo` `ε`-close to
`Gout`, the image of the canonical range sample of the merged space under all words of length
`power` fails to be viable for `Gout` with error `2 ((1024/9) · 10⁻⁵ + ε)` on a Haar set of
measure at most the failure probability of Lemma `l:rs`. Auxiliary to ALVV, arXiv:1602.08828v2,
Lemmas `l:rs` and `l:er` (lines 530–558 and 597–622) and Theorem `t:alg2` (lines 1869–1878). -/
theorem rankUnitaryHaar_canonical_interval_word_image_failure_le_of_nested_base
    {L q p k r B N s power : ℕ} (hpk : p ≤ k) (hkr : k ≤ r) (hB : 2 ≤ B) (hs : 1 ≤ s)
    (hpower : 1 ≤ power) (hspower : s ≤ B ^ power)
    (G Gout Thi Tlo : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (hG : G ≠ ⊥)
    {epsilon Delta : ℝ} (hepsilon1 : epsilon ≤ 1 / 10000)
    (hGT : Submodule.IsCloseTo epsilon G Thi) (hTG : Submodule.IsCloseTo epsilon Tlo Gout)
    (hDelta : 0 ≤ Delta) (htrade : (B : ℝ) ^ 6 * Delta ≤ 1 / 100000)
    (F : Fin N → EuclideanSpace ℂ (interval L p r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L p r → Fin q))
    (himprove : ∀ (a : ℕ)
      (S : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) (delta : ℝ),
      Submodule.IsViable delta S
        (Thi.map (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap) →
      delta < 1 →
      Submodule.IsViable (Delta ^ a / (1 - delta) ^ 2)
        (⨆ w : Fin a → Fin N, S.map (List.ofFn (fun j ↦ F (w j))).prod.toLinearMap)
        (Tlo.map (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap))
    (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L p k → Fin q)))
    (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L k r → Fin q)))
    (h1 : Submodule.IsViable (3 / 200 : ℝ) S1
      (G.map (Entropy.regionTensorCoordinates q (interval L p k)).toLinearEquiv.toLinearMap))
    (h2 : Submodule.IsViable (3 / 200 : ℝ) S2
      (G.map (Entropy.regionTensorCoordinates q (interval L k r)).toLinearEquiv.toLinearMap))
    (hd1 : Module.finrank ℂ S1 ≤ B ^ power * s)
    (hd2 : Module.finrank ℂ S2 ≤ B ^ power * s) :
    let C := Entropy.regionTensorCoordinates q (interval L p r)
    let W := adjacentIntervalMerge L q p k r hpk hkr S1 S2
    let Q := Module.finrank ℂ W
    let eta : ℝ := if Q ≤ s then 0 else
      (1 + 2 / Real.sqrt ((1 - (1 / 4 : ℝ)) * (s : ℝ) / (8 * Q))) ^
        (2 * Module.finrank ℂ (Thi.map C.toLinearEquiv.toLinearMap)) * Q *
          Real.exp (-(s / 16 : ℝ))
    Matrix.rankUnitaryHaar (Fintype.card (interval L p r → Fin q))
      {U | ¬Submodule.IsViable (2 * ((1024 / 9 : ℝ) * (1 / 100000) + epsilon))
        (⨆ w : Fin power → Fin N, (canonicalIntervalRangeSample L q p r s W U).map
          (List.ofFn (fun j ↦ F (w j))).prod.toLinearMap)
        (Gout.map C.toLinearEquiv.toLinearMap)} ≤ ENNReal.ofReal eta := by
  intro C W Q eta
  have hmerged := isViable_adjacentIntervalMerge hpk hkr G S1 S2 h1 h2
  have hGmap : G.map C.toLinearEquiv.toLinearMap ≠ ⊥ :=
    (Submodule.map_ne_bot_iff (e := C.toLinearEquiv)).mpr hG
  have hW : W ≠ ⊥ :=
    Submodule.isViable_ne_bot_of_target_ne_bot hmerged (by norm_num) hGmap
  have hQ0 : 0 < Q := Nat.zero_lt_of_lt (Submodule.one_le_finrank_iff.mpr hW)
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hQbound : Q ≤ (B ^ power * s) ^ 2 := by
    calc Q ≤ Module.finrank ℂ S1 * Module.finrank ℂ S2 :=
          finrank_adjacentIntervalMerge_le hpk hkr S1 S2
      _ ≤ (B ^ power * s) * (B ^ power * s) := Nat.mul_le_mul hd1 hd2
      _ = (B ^ power * s) ^ 2 := by ring
  have hGTmap := (Submodule.isCloseTo_map_iff C).mpr hGT
  have hTGmap := (Submodule.isCloseTo_map_iff C).mpr hTG
  have hWT : Submodule.IsViable (1 / 4 : ℝ) W (Thi.map C.toLinearEquiv.toLinearMap) :=
    (Submodule.IsCloseTo.trans hmerged hGTmap (by norm_num)).of_le (by linarith only [hepsilon1])
  obtain ⟨hc, herror⟩ :=
    merge_single_base_power_error_le hB hpower hspower hQ0 hQbound hDelta htrade
  set c := (1 - (1 / 4 : ℝ)) * ((min s Q : ℕ) : ℝ) / (8 * Q) with hcdef
  have hcle : c ≤ 3 / 32 := by
    have hmin : ((min s Q : ℕ) : ℝ) ≤ Q := by exact_mod_cast min_le_right s Q
    rw [hcdef, div_le_iff₀ (by positivity)]
    nlinarith only [hmin, hQR]
  have hsub : {U | ¬Submodule.IsViable (2 * ((1024 / 9 : ℝ) * (1 / 100000) + epsilon))
        (⨆ w : Fin power → Fin N, (canonicalIntervalRangeSample L q p r s W U).map
          (List.ofFn (fun j ↦ F (w j))).prod.toLinearMap)
        (Gout.map C.toLinearEquiv.toLinearMap)} ⊆
      {U | ¬Submodule.IsViable (1 - c) (canonicalIntervalRangeSample L q p r s W U)
        (Thi.map C.toLinearEquiv.toLinearMap)} := by
    intro U hbad hsample
    apply hbad
    have hfiltered := himprove power _ (1 - c) hsample (by linarith only [hc])
    rw [sub_sub_cancel] at hfiltered
    exact (Submodule.IsCloseTo.trans hfiltered hTGmap (by positivity)).of_le
      (by linarith only [herror])
  refine (measure_mono hsub).trans ?_
  by_cases hQs : Q ≤ s
  · have hempty : {U | ¬Submodule.IsViable (1 - c) (canonicalIntervalRangeSample L q p r s W U)
        (Thi.map C.toLinearEquiv.toLinearMap)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro U hU
      apply hU
      rw [canonicalIntervalRangeSample_eq_self_of_finrank_le W hQs U]
      exact hWT.of_le (by linarith only [hcle])
    rw [hempty, measure_empty]
    exact zero_le
  · have hmin : min s (Module.finrank ℂ W) = s := min_eq_left (le_of_lt (not_le.mp hQs))
    have hfailure := rankUnitaryHaar_not_isViable_canonicalIntervalRangeSample_le
      L q p r s W hWT
    refine hfailure.trans (le_of_eq ?_)
    simp only [eta, hQs, ↓reduceIte, hmin]
    rfl

/-- Single-base round-count and leaf-dimension bounds for the printed low-density node bound
`D^c s ≤ D s²`, with `D = (m' ℓ²)^{44 ℓ}` and `c = ⌈log_D s⌉`. Auxiliary to ALVV,
arXiv:1602.08828v2, Theorems `t:alg1` and `t:alg2`, lines 1777–1878. -/
theorem ld_printed_node_round_bounds {q mi ell rG : ℕ} {beta : ℝ}
    (hq : 1 ≤ q) (hqmi : q ≤ mi) (hell : 21 ≤ ell) (hrG : 1 ≤ rG)
    (hbeta : 0 < beta) (hbeta1 : beta < 1) :
    let D := (mi * ell ^ 2) ^ (44 * ell)
    let A := 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)
    let s := Nat.ceil (4096 * (rG : ℝ) * A)
    let c := Nat.clog D s
    let count := D ^ c * s
    2 ≤ D → 1 ≤ c ∧ s ≤ D ^ c ∧ count ≤ D * s ^ 2 ∧
      count * count ≤ D ^ 12 * s ^ 6 ∧ q ^ (4 * ell) ≤ count := by
  intro D A s c count hD
  have hs2 : 2 ≤ s := by
    have hlogr : 0 ≤ Real.log (rG : ℝ) := Real.log_nonneg (by exact_mod_cast hrG)
    have hlogD0 : 0 ≤ Real.log (D : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
    have hlogb : 0 ≤ Real.log (1 / beta) :=
      Real.log_nonneg ((one_le_div hbeta).2 hbeta1.le)
    have hrGR : (1 : ℝ) ≤ rG := by exact_mod_cast hrG
    have hA : 1 ≤ A := by dsimp only [A]; linarith only [hlogr, hlogD0, hlogb]
    have hceil : 4096 * (rG : ℝ) * A ≤ (s : ℝ) := Nat.le_ceil _
    exact_mod_cast (show (2 : ℝ) ≤ s by nlinarith only [hrGR, hA, hceil])
  obtain ⟨hc1, hsc, hcD⟩ := merge_single_base_rounds_bounds hD hs2
  have hcountPrinted : count ≤ D * s ^ 2 := by
    calc count = D ^ c * s := rfl
      _ ≤ (D * s) * s := Nat.mul_le_mul_right s hcD
      _ = D * s ^ 2 := by ring
  have hcountsq : count * count ≤ D ^ 12 * s ^ 6 := by
    calc count * count ≤ (D * s ^ 2) * (D * s ^ 2) := Nat.mul_le_mul hcountPrinted hcountPrinted
      _ = D ^ 2 * s ^ 4 := by ring
      _ ≤ D ^ 12 * s ^ 6 := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by omega) (by decide))
          (Nat.pow_le_pow_right (by omega) (by decide))
  have hleaf : q ^ (4 * ell) ≤ count := by
    have hell2 : 1 ≤ ell ^ 2 := Nat.one_le_pow 2 ell (by omega)
    have hqD : q ^ (4 * ell) ≤ D :=
      calc q ^ (4 * ell) ≤ q ^ (44 * ell) := Nat.pow_le_pow_right hq (by omega)
        _ ≤ (mi * ell ^ 2) ^ (44 * ell) := Nat.pow_le_pow_left
          (hqmi.trans (by simpa only [mul_one] using Nat.mul_le_mul_left mi hell2)) _
    calc q ^ (4 * ell) ≤ D := hqD
      _ ≤ D ^ c := Nat.le_self_pow (by omega) D
      _ ≤ D ^ c * s := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨hc1, hsc, hcountPrinted, hcountsq, hleaf⟩

end SingleBaseNestedNode

section PrintedNodeTreeFailure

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

/-- Canonical `D s²`-bounded low-density merge tree with single-base count
`D = (4 m ℓ²)^{44 ℓ} = (D')²`, explicit logarithmic reference-bond bound
`Dref = rG² · ⌊exp Etree⌋`, unconditional node dimension bound `count = D^c s ≤ D s²`
(`c = ⌈log_D s⌉`) for every coordinate, Borel viability event `Good` of failure at most
`(L - 1) β` and probability at least `1 - (L - 1) β`, and a post-tree conclusion `P` receiving the
printed node envelope `M₀ = D s²`. ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`),
lines 1869–1878. -/
def HasLDPrintedNodeTreeWithExplicitRef {L q : ℕ} (C K : ℝ) (m : ℕ) (etaLD w : ℝ)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (hq : 2 ≤ q)
    (P : (Dref : ℕ) → (beta : ℝ) → 0 < beta → beta < 1 → (M0 : ℕ) →
      (Good : Set (IntervalSamplingChoices L q)) →
      (S0 : IntervalSamplingChoices L q →
        Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) → Prop) : Prop :=
  let mi := 4 * m
  let g := min w 1
  let u := 1 + Real.log (mi : ℝ) + Real.log (1 / g)
  let ell : ℕ := ⌈C * u ^ 2 / g⌉₊
  let D := (mi * ell ^ 2) ^ (44 * ell)
  let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  let hRaw : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
    hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
  let rG := Module.finrank ℂ (G etaLD)
  ∃ _hell : 21 ≤ ell,
    Real.log (D : ℝ) ≤ 44 * (C + 1) * (6 + 2 * Real.log (C + 1)) / g * u ^ 3 ∧
    let width := 4 * ell
    let hwidth : 1 ≤ width := by omega
    let target := fun p r : ℕ ↦ G (etaLD - 3 * w * Nat.clog 2 (r - p))
    ∃ (N : LongIntervalIndex L width → ℕ)
      (F : ∀ J : LongIntervalIndex L width,
        Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
          EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)),
      (∀ J, N J ≤ D) ∧
      let Etree := ldBasisLogBound K L q rG etaLD (3 * w) (1 / 10000)
      let Btree := ⌊Real.exp Etree⌋₊
      let Dref := rG ^ 2 * Btree
      1 ≤ Btree ∧ Real.log (Btree : ℝ) ≤ Etree ∧
      1 ≤ Dref ∧ Real.log (Dref : ℝ) ≤ 2 * Real.log (rG : ℝ) + Etree ∧
      let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
      ∀ beta : ℝ, (hbeta0 : 0 < beta) → (hbeta1 : beta < 1) →
      let A := 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)
      let s := Nat.ceil (4096 * (rG : ℝ) * A)
      let c := Nat.clog D s
      let count := D ^ c * s
      let M0 := D * s ^ 2
      let Good := canonicalWordTrimTreeGoodOfTargets hwidth N F c s xi target (3 / 200)
      (s : ℝ) ≤ 4097 * (rG : ℝ) * A ∧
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

/-- **Success probability of the `D s²`-bounded low-density canonical merge tree.** Setting the
single-base count `D = (4 m ℓ²)^{44 ℓ} = (D')²` at dyadic index `i = 2` gives `N J ≤ D` and
`D⁶ Δ ≤ 10⁻⁵` on every long interval without duplicating the physical construction. Running
`c = ⌈log_D s⌉` rounds at every merge gives every node dimension at most `D^c s ≤ D s²` for every
coordinate (for all `c ≥ 1`), an explicit logarithmic reference-bond bound `Dref = rG² ⌊exp Etree⌋`,
and joint viability failure at most `(L - 1) β`. ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`),
lines 1869–1878. -/
theorem exists_physical_ld_canonical_printed_node_tree_failure_le
    (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ C K : ℝ, 100 ≤ C ∧ 19 + etaLD ≤ C ∧ 0 < K ∧
      ∀ (K' : ℝ), K ≤ K' →
      ∀ (L q m : ℕ) (w : ℝ) (hq : 2 ≤ q), q ≤ m → 0 < w →
      3 * w * ((Nat.clog 2 L : ℝ) + 1) ≤ etaLD →
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i),
        (∀ i, Φ.term i ≤ 1) →
      HasLDPrintedNodeTreeWithExplicitRef C K' m etaLD w Φ h0 hq
        (fun _ _ _ _ _ _ _ ↦ True) := by
  classical
  obtain ⟨C, hC, hCeta, hlong⟩ :=
    exists_fixed_bandwidth_long_interval_dyadic_low_energy_word_family etaLD hLD
  obtain ⟨K, hK, htreeRef⟩ := exists_ld_tree_reference_bond_log_bound etaLD hLD
  refine ⟨C, K, hC, hCeta, hK, ?_⟩
  intro K' hKK' L q m w hq hqm hw hdepth Φ h0 h1
  unfold HasLDPrintedNodeTreeWithExplicitRef
  intro mi g u ell D config hRaw G rG
  let : Nonempty (Fin L → Fin q) := config
  let D' : ℕ := (mi * ell ^ 2) ^ (22 * ell)
  have hD_eq : D = D' ^ 2 := by
    dsimp only [D, D']
    rw [← pow_mul, show 22 * ell * 2 = 44 * ell by ring]
  have hfamily (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) := by
    have hfam := hlong L q m p r 2 w hq hqm hpr hrL hw Φ h0 h1
    rwa [show m * 2 ^ 2 = mi by dsimp only [mi]; ring,
      show (1 / 200 : ℝ) / 2 ^ (4 * 2) = 1 / 51200 by norm_num] at hfam
  obtain ⟨hell, hlogD', -⟩ := hfamily 0 0 le_rfl (Nat.zero_le L)
  have hlogD : Real.log (D : ℝ) ≤ 44 * (C + 1) * (6 + 2 * Real.log (C + 1)) / g * u ^ 3 := by
    change Real.log (D' : ℝ) ≤ 22 * (C + 1) * (6 + 2 * Real.log (C + 1)) / g * u ^ 3 at hlogD'
    rw [hD_eq, Nat.cast_pow, Real.log_pow]
    push_cast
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
  have hD : 2 ≤ D := by rw [hD_eq]; nlinarith only [hD']
  choose N F hN' hwords using fun J : LongIntervalIndex L width ↦
    ((hfamily J.val.1 J.val.2 J.property.1 J.property.2.1).2.2 J.property.2.2)
  have hN : ∀ J, N J ≤ D := fun J ↦ hD_eq ▸ hN' J
  refine ⟨N, F, hN, ?_⟩
  intro Etree Btree Dref
  have hGmono {a b : ℝ} (hab : a ≤ b) : G a ≤ G b :=
    Submodule.spectralSpanLE_mono_cutoff hRaw.eigenvectorBasis hRaw.eigenvalues (by linarith)
  have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hLD.le)
  obtain ⟨hBtree, hlogBtree, hDref, hlogDref, hUref⟩ :=
    htreeRef K' hKK' L q w hq hw Φ h0 h1
  refine ⟨hBtree, hlogBtree, hDref, hlogDref, ?_⟩
  intro xi beta hbeta hbeta1 A s c count M0 Good
  obtain ⟨hs, hscount, htail, hfailure⟩ :=
    Real.viable_node_uniform_sampling_size hD hrG hbeta hbeta1.le
  obtain ⟨hc1, hsc, hcountPrinted, hcountsq, hleaf⟩ :=
    ld_printed_node_round_bounds (by omega) hqmi hell hrG hbeta hbeta1 hD
  have hxi :=
    (Real.viable_node_trimming_radius_budget (L := L) (cuts := 0) (Nat.zero_le L) hDref).1
  have hxi1 : xi ≤ 1 := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
    have hprod := one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hDref : (1 : ℝ) ≤ Dref) (Real.one_le_sqrt.mpr hL1)
    dsimp only [xi]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hprod])
  have hfinrank := finrank_balancedIntervalSpace_canonicalWordTrimOperation_le_of_bound hwidth
    (by omega) N F hN hxi.le hxi1 hleaf le_rfl
  have hGoodMeas : MeasurableSet Good :=
    measurableSet_canonicalWordTrimTreeGoodOfTargets hwidth N F c s xi target (3 / 200)
  have hGoodCompl : intervalSamplingMeasure L q Goodᶜ ≤
      ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta := by
    apply intervalSamplingMeasure_canonicalWordTrimTreeGoodOfTargets_compl_le_of_bound hwidth
      (by omega) N F hN hxi.le hxi1 hleaf le_rfl target (by norm_num)
    intro J
    obtain ⟨⟨p, r⟩, hpr, hrL, hlongJ⟩ := J
    dsimp only
    intro hpk hkr S1 S2 hS1 hS2 hd1 hd2
    obtain ⟨hleft, hright⟩ := clog_half_lt (n := r - p) (by omega)
    obtain ⟨Klev, hKlev⟩ : ∃ Klev, Nat.clog 2 (r - p) = Klev + 1 :=
      ⟨Nat.clog 2 (r - p) - 1, by omega⟩
    have hKL' : Klev + 1 ≤ Nat.clog 2 L := by
      have := Nat.clog_mono_right 2 (show r - p ≤ L by omega)
      omega
    let etaJ := etaLD - 3 * w * Klev
    have hbuffer : 6 * w ≤ etaJ := by
      have : ((Klev : ℝ) + 1) ≤ Nat.clog 2 L := by exact_mod_cast hKL'
      dsimp only [etaJ]
      nlinarith only [hdepth, this, hw]
    have hetaLD : etaJ ≤ etaLD := by
      dsimp only [etaJ]
      nlinarith only [hw, Nat.cast_nonneg (α := ℝ) Klev]
    have hchild (a b : ℕ) (hab : Nat.clog 2 (b - a) + 1 ≤ Nat.clog 2 (r - p)) :
        G etaJ ≤ target a b := hGmono (by
      have hle : (Nat.clog 2 (b - a) : ℝ) ≤ Klev := by exact_mod_cast (by omega : _ ≤ Klev)
      dsimp only [etaJ]
      nlinarith only [hle, hw])
    have hS1' := hS1.of_target_le (Submodule.map_mono (hchild p (p + (r - p) / 2)
      (by simpa only [Nat.add_sub_cancel_left] using hleft)))
    have hS2' := hS2.of_target_le (Submodule.map_mono (hchild (p + (r - p) / 2) r
      (by simpa only [show r - (p + (r - p) / 2) = (r - p) - (r - p) / 2 by omega]
        using hright)))
    obtain ⟨Tlo, Thi, Delta, _, hupper, hlower, hDelta, htrade', himprove⟩ :=
      hwords ⟨(p, r), hpr, hrL, hlongJ⟩ etaJ hbuffer hetaLD
    have htrade : (D : ℝ) ^ 6 * Delta ≤ 1 / 100000 := by
      rw [hD_eq, Nat.cast_pow, ← pow_mul]
      exact htrade'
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
    intro v hfail himage
    apply hfail
    obtain ⟨Uref, hGU, hUG, hUMPS⟩ := hUref (Klev + 1) (by omega) hKL'
    rw [show etaLD - 3 * w * ((Klev + 1 : ℕ) : ℝ) = etaJ - 3 * w by
      dsimp only [etaJ]; push_cast; ring] at hGU hUG
    have hsmall : Submodule.IsViable (1 / 400 : ℝ)
        (⨆ i, (canonicalIntervalRangeSample L q p r s
          (adjacentIntervalMerge L q p (p + (r - p) / 2) r hpk hkr S1 S2) v).map
            (wordFamily (F ⟨(p, r), hpr, hrL, hlongJ⟩) c i).toLinearMap)
        ((G (etaJ - 3 * w)).map RC.toLinearEquiv.toLinearMap) := by
      rw [iSup_map_wordFamily]
      exact Submodule.IsCloseTo.of_le himage (by norm_num)
    have hT : G (etaJ - 3 * w) = target p r :=
      congrArg G (by dsimp only [etaJ]; rw [hKlev]; push_cast; ring)
    unfold canonicalSampledIntervalWordTrim intervalFamilyTrimStep
    dsimp only
    rw [← hT]
    exact Submodule.IsCloseTo.of_le (isViable_intervalTrimSubspace_of_reference hDref
      (by norm_num : (0 : ℝ) ≤ 1 / 10000) (by norm_num : (0 : ℝ) ≤ 1 / 400) hxi hGU hUG
      hUMPS _ hsmall) (by linarith only [(Real.viable_node_trimming_radius_budget (L := L)
        (D := Dref) (show r - p - 1 ≤ L by omega) hDref).2])
  exact ⟨hscount, hcountPrinted, hfinrank, hGoodMeas, hGoodCompl,
    one_sub_le_probMeasure_of_compl_le (intervalSamplingMeasure L q) hGoodMeas hGoodCompl, trivial⟩

end PrintedNodeTreeFailure

section PrintedNodeTreeOutput

/-- High-probability (`> 1 - 1 / L`) Borel success event and Ritz output at `β = 1 / L²` for the
`D s²`-bounded low-density merge tree (`HasLDPrintedNodeTreeWithExplicitRef`), retaining the
printed deterministic refinement bond envelope `M₀ = D s²` and per-sample `HasLDRefinedRitzOutput`
at window top `x`, margin `v`, and energy offset `Eoff`. ALVV, arXiv:1602.08828v2, Theorem 6.3
(`t:alg2`), lines 1869–1878. -/
def HasLDPrintedNodeTreeHighProbOutput {L q : ℕ} (C Cr K : ℝ) (m : ℕ) (etaLD w x v Eoff : ℝ)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (hq : 2 ≤ q) : Prop :=
  HasLDPrintedNodeTreeWithExplicitRef C K m etaLD w Φ h0 hq
    (fun _ beta _ _ M0 Good S0 ↦
      beta = 1 / (L : ℝ) ^ 2 →
        intervalSamplingMeasure L q Goodᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
        1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (L : ℝ) ^ 2) ≤
          intervalSamplingMeasure L q Good ∧
        1 - ENNReal.ofReal (1 / (L : ℝ)) < intervalSamplingMeasure L q Good ∧
        1 - 1 / (L : ℝ) < (intervalSamplingMeasure L q).real Good ∧
        ∀ δ : ℝ, 0 < δ → δ < 1 →
          HasLDRefinedBondBounds Cr K m M0 etaLD w x v δ h0 hq ∧
          ∀ U ∈ Good, HasLDRefinedRitzOutput Cr K m M0 etaLD w x v Eoff δ h0 hq (S0 U))

private theorem hasLDRefinedRitzOutput_mono_energy {L q m count : ℕ}
    {Cr K etaLD w x v E1 E2 δ : ℝ} {Φ : ManyBody.BondInteraction L q}
    {h0 : ∀ i, 0 ≤ Φ.term i} {hq : 2 ≤ q}
    {S0 : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))}
    (h : HasLDRefinedRitzOutput Cr K m count etaLD w x v E1 δ h0 hq S0) (hE : E1 ≤ E2) :
    HasLDRefinedRitzOutput Cr K m count etaLD w x v E2 δ h0 hq S0 := by
  obtain ⟨R, ψ, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨R, ψ, h1, h2, h3, h4, h5, h6, fun i ↦ (h7 i).trans (by linarith only [hE])⟩

private theorem high_prob_of_printed_tree_output {L q m : ℕ} {C Cr K etaLD w x v Eoff : ℝ}
    {Φ : ManyBody.BondInteraction L q} {h0 : ∀ i, 0 ≤ Φ.term i} {hq : 2 ≤ q}
    (hL : 2 ≤ L) {P} (htree : HasLDPrintedNodeTreeWithExplicitRef C K m etaLD w Φ h0 hq P)
    (hP : ∀ Dref beta hbeta0 hbeta1 M0 Good S0, P Dref beta hbeta0 hbeta1 M0 Good S0 →
      ∀ δ, 0 < δ → δ < 1 → HasLDRefinedBondBounds Cr K m M0 etaLD w x v δ h0 hq ∧
        ∀ U ∈ Good, HasLDRefinedRitzOutput Cr K m M0 etaLD w x v Eoff δ h0 hq (S0 U)) :
    HasLDPrintedNodeTreeHighProbOutput C Cr K m etaLD w x v Eoff Φ h0 hq := by
  obtain ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, hbeta⟩ := htree
  refine ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, fun beta h0b h1b ↦ ?_⟩
  obtain ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, hOut⟩ := hbeta beta h0b h1b
  refine ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, fun hbeq ↦ ?_⟩
  subst hbeq
  obtain ⟨hComplLt, hSuccGe, hSuccLt, hRealLt⟩ :=
    one_sub_inv_lt_probMeasure_of_inv_sq_compl_le (intervalSamplingMeasure L q) hL hMeas hCompl
  exact ⟨hComplLt, hSuccGe, hSuccLt, hRealLt, hP _ _ _ _ _ _ _ hOut⟩

/-- **Probabilistic `D s²`-bounded low-density merge tree with Borel-event Ritz output.** Under
`3 w (⌈log₂ L⌉ + 2) ≤ etaLD`, the `D s²`-bounded canonical tree satisfies
`HasLDPrintedNodeTreeWithExplicitRef` with deterministic refinement bond envelope `M₀ = D s²`
(`HasLDRefinedBondBounds`) and, for every `U ∈ Good` and `0 < δ < 1`, root closeness to
`G(etaLD - 3 w ⌈log₂ L⌉)` and `HasLDRefinedRitzOutput` at `x = etaLD - 3 w (⌈log₂ L⌉ + 1)` with
energy cap `E₀ + x + δ`. ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
theorem exists_physical_ld_printed_node_tree_output (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ C Cr K : ℝ, 100 ≤ C ∧ 19 + etaLD ≤ C ∧ 100 ≤ Cr ∧ 0 < K ∧
      ∀ (L q m : ℕ) (w : ℝ) (hq : 2 ≤ q), q ≤ m → 0 < w →
      3 * w * ((Nat.clog 2 L : ℝ) + 2) ≤ etaLD →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let eta := etaLD - 3 * w * Nat.clog 2 L
      let x := eta - 3 * w
      HasLDPrintedNodeTreeWithExplicitRef C K m etaLD w Φ h0 hq
        (fun _ _ _ _ M0 Good S0 ↦
          ∀ δ : ℝ, 0 < δ → δ < 1 →
          HasLDRefinedBondBounds Cr K m M0 etaLD w x (etaLD - x) δ h0 hq ∧
          ∀ U ∈ Good,
            Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q (S0 U)) (G eta) ∧
            HasLDRefinedRitzOutput Cr K m M0 etaLD w x (etaLD - x) x δ h0 hq (S0 U)) := by
  obtain ⟨C, Ktree, hC, hCeta, hKtree, htree⟩ :=
    exists_physical_ld_canonical_printed_node_tree_failure_le etaLD hLD
  obtain ⟨Cr, Kref, hCr, _, hKref, hrefRitz⟩ :=
    exists_ld_root_refinement_orthonormal_ritz_output etaLD hLD
  let K : ℝ := max Ktree Kref
  refine ⟨C, Cr, K, hC, hCeta, hCr, lt_of_lt_of_le hKtree (le_max_left _ _), ?_⟩
  intro L q m w hq hqm hw hdepth2 Φ h0 h1 config hRaw G eta x
  let : Nonempty (Fin L → Fin q) := config
  obtain ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, hbeta⟩ :=
    htree K (le_max_left _ _) L q m w hq hqm hw (by linarith only [hdepth2, hw]) Φ h0 h1
  refine ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, fun beta h0b h1b ↦ ?_⟩
  obtain ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, _⟩ := hbeta beta h0b h1b
  refine ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, fun δ hδ hδ1 ↦ ?_⟩
  obtain ⟨hBounds, hritz⟩ := hrefRitz K (le_max_right _ _) L q m w hq hqm hw Φ h0 h1 eta
    (by dsimp only [eta]; nlinarith only [hdepth2, hw, Nat.cast_nonneg (α := ℝ) (Nat.clog 2 L)])
    (by dsimp only [eta]; nlinarith only [hw, Nat.cast_nonneg (α := ℝ) (Nat.clog 2 L)])
    _ δ hδ hδ1
  refine ⟨hBounds, fun U hU ↦ ?_⟩
  have hS0close := (isViable_fullInterval_iff_isCloseTo _ (G eta)).mp
    (by simpa only [Nat.sub_zero] using hU.1)
  exact ⟨hS0close, hritz _ hS0close ((hfin U 0 L (Nat.zero_le L) le_rfl).trans hcountLe)⟩

/-- **Exact-margin probabilistic output of the `D s²`-bounded tree (`dim G(etaLD - μ)` states).**
With `w = μ / (3 (⌈log₂ L⌉ + 1))`, every `U ∈ Good` (`μ(Good) ≥ 1 - (L - 1) β`) yields
`dim G(etaLD - μ)` orthonormal open-MPS Ritz vectors of bond `≤ Bout` (with `M₀ = D s²`) and
energy at most `E₀ + (etaLD - μ) + δ`. ALVV, arXiv:1602.08828v2, `t:alg2`, lines 1869–1878. -/
theorem exists_physical_ld_printed_node_tree_output_exact_margin
    (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ C Cr K : ℝ, 100 ≤ C ∧ 19 + etaLD ≤ C ∧ 100 ≤ Cr ∧ 0 < K ∧
      ∀ (L q m : ℕ) (μ : ℝ) (hq : 2 ≤ q), q ≤ m → 0 < μ →
      μ * ((Nat.clog 2 L : ℝ) + 2) ≤ etaLD * ((Nat.clog 2 L : ℝ) + 1) →
      let w : ℝ := μ / (3 * ((Nat.clog 2 L : ℝ) + 1))
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i),
        (∀ i, Φ.term i ≤ 1) →
      HasLDPrintedNodeTreeWithExplicitRef C K m etaLD w Φ h0 hq
        (fun _ _ _ _ M0 Good S0 ↦
          ∀ δ : ℝ, 0 < δ → δ < 1 →
          HasLDRefinedBondBounds Cr K m M0 etaLD w (etaLD - μ) μ δ h0 hq ∧
          ∀ U ∈ Good,
            HasLDRefinedRitzOutput Cr K m M0 etaLD w (etaLD - μ) μ (etaLD - μ) δ h0 hq
              (S0 U)) := by
  obtain ⟨C, Cr, K, hC, hCeta, hCr, hK, hout⟩ :=
    exists_physical_ld_printed_node_tree_output etaLD hLD
  refine ⟨C, Cr, K, hC, hCeta, hCr, hK, ?_⟩
  intro L q m μ hq hqm hμ hμLD w Φ h0 h1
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
    hout L q m w hq hqm (by dsimp only [w]; positivity) hdepth2 Φ h0 h1
  refine ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, fun beta h0b h1b ↦ ?_⟩
  obtain ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, hOut⟩ := hbeta beta h0b h1b
  refine ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, fun δ hδ hδ1 ↦ ?_⟩
  obtain ⟨hBounds, hGood⟩ := hOut δ hδ hδ1
  rw [hwin, hv_eq] at hBounds
  exact ⟨hBounds, fun U hU ↦ by have h := (hGood U hU).2; rwa [hwin, hv_eq] at h⟩

/-- **High-probability (`> 1 - 1 / L`) output of the `D s²`-bounded low-density merge tree.**
Instantiating `β = 1 / L²` (`L ≥ 2`) yields `HasLDPrintedNodeTreeHighProbOutput` with node bound
`D^c s ≤ D s²`, deterministic refinement bond envelope `M₀ = D s²`, and `dim G(etaLD - μ)`
orthonormal open-MPS Ritz vectors of energy `≤ E₀ + (etaLD - μ) + δ` with probability strictly
greater than `1 - 1 / L`. ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
theorem exists_physical_ld_printed_node_tree_output_high_prob
    (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ C Cr K : ℝ, 100 ≤ C ∧ 19 + etaLD ≤ C ∧ 100 ≤ Cr ∧ 0 < K ∧
      ∀ (L q m : ℕ) (μ : ℝ) (_hL : 2 ≤ L) (hq : 2 ≤ q), q ≤ m → 0 < μ →
      μ * ((Nat.clog 2 L : ℝ) + 2) ≤ etaLD * ((Nat.clog 2 L : ℝ) + 1) →
      let w : ℝ := μ / (3 * ((Nat.clog 2 L : ℝ) + 1))
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i),
        (∀ i, Φ.term i ≤ 1) →
      HasLDPrintedNodeTreeHighProbOutput C Cr K m etaLD w (etaLD - μ) μ (etaLD - μ) Φ h0 hq := by
  obtain ⟨C, Cr, K, hC, hCeta, hCr, hK, hexact⟩ :=
    exists_physical_ld_printed_node_tree_output_exact_margin etaLD hLD
  refine ⟨C, Cr, K, hC, hCeta, hCr, hK, ?_⟩
  intro L q m μ hL hq hqm hμ hμLD w Φ h0 h1
  exact high_prob_of_printed_tree_output hL (hexact L q m μ hq hqm hμ hμLD Φ h0 h1)
    (fun _ _ _ _ _ _ _ h ↦ h)

/-- **High-probability (`> 1 - 1 / L`) `D s²`-bounded output with source buffer.**
Instantiating `w = μ / (3 log L)` and `β = 1 / L²` (`L ≥ 2`) yields
`HasLDPrintedNodeTreeHighProbOutput` with deterministic refinement bond envelope `M₀ = D s²` and
energy `≤ E₀ + (etaLD - μ) + δ` via `source_buffer_le_window_shortening`. ALVV, arXiv:1602.08828v2,
Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
theorem exists_physical_ld_printed_node_tree_output_source_buffer_high_prob
    (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ C Cr K : ℝ, 100 ≤ C ∧ 19 + etaLD ≤ C ∧ 100 ≤ Cr ∧ 0 < K ∧
      ∀ (L q m : ℕ) (μ : ℝ) (_hL : 2 ≤ L) (hq : 2 ≤ q), q ≤ m → 0 < μ →
      μ * ((Nat.clog 2 L : ℝ) + 2) ≤ etaLD * Real.log L →
      let w : ℝ := μ / (3 * Real.log L)
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i),
        (∀ i, Φ.term i ≤ 1) →
      let x := (etaLD - 3 * w * Nat.clog 2 L) - 3 * w
      HasLDPrintedNodeTreeHighProbOutput C Cr K m etaLD w x (etaLD - x) (etaLD - μ) Φ h0 hq := by
  obtain ⟨C, Cr, K, hC, hCeta, hCr, hK, hout⟩ :=
    exists_physical_ld_printed_node_tree_output etaLD hLD
  refine ⟨C, Cr, K, hC, hCeta, hCr, hK, ?_⟩
  intro L q m μ hL hq hqm hμ hμLD w Φ h0 h1 x
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hdepth2 : 3 * w * ((Nat.clog 2 L : ℝ) + 2) ≤ etaLD := by
    rw [show 3 * w * ((Nat.clog 2 L : ℝ) + 2) =
        μ * ((Nat.clog 2 L : ℝ) + 2) / Real.log L by dsimp only [w]; field_simp [hlogL.ne'],
      div_le_iff₀ hlogL]
    exact hμLD
  exact high_prob_of_printed_tree_output hL (hout L q m w hq hqm (by dsimp only [w]; positivity)
    hdepth2 Φ h0 h1) (fun _ _ _ _ _ _ _ hOut δ hδ hδ1 ↦
      let ⟨hBounds, hGood⟩ := hOut δ hδ hδ1
      ⟨hBounds, fun U hU ↦ hasLDRefinedRitzOutput_mono_energy (hGood U hU).2 (by
        have hbuf := source_buffer_le_window_shortening hL hμ.le
        dsimp only [x, w]; linarith only [hbuf])⟩)

end PrintedNodeTreeOutput

end TNLean.MPS.AreaLaw.ALVV
