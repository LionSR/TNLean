/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.ManyBody.Hamiltonian.FrustrationFree
import QICLean.ManyBody.Hamiltonian.KroneckerSum
import QICLean.ManyBody.Hamiltonian.Models
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.FullIntervalFilterTrimming

/-!
# Exact refutation of the printed ALVV final-filter gain and corrected odds contraction

In the final stage of ALVV (arXiv:1602.08828v2, Figure `fig:algo1`, lines 1634–1640, and proof of
Theorem `t:alg1`, line 1813), the intermediate fidelity estimate asserts

  `f / (1 - γ * (1 - f) / B) ≥ f * (1 + γ / (2 * B))`,   `f = α²`,  `B = ‖H‖`,

for overlaps `α ≥ 0.9`. This module formalizes:

1. **Exact algebraic dichotomy and universal failure threshold:** for every `B > 0`, `0 < γ ≤ B`,
   and `f > 0`, the printed inequality holds if and only if `f ≤ (B + γ) / (2 * B + γ)`. Since
   `(B + γ) / (2 * B + γ) ≤ 2 / 3 < (9 / 10)²`, the printed inequality fails strictly for every
   `α ≥ 9 / 10` (in particular every `α ∈ [9 / 10, 1)`) and every `0 < γ ≤ B`.
2. **Exact nondegenerate two-qubit physical witness:** the frustration-free two-qubit
   nearest-neighbour interaction with Hamiltonian `H = diag(0, 1, 1, 1)`, unique ground state
   `ψ = |00⟩`, exact spectral gap `γ = 1`, operator norm `B = ‖H‖ = 1`, and normalized candidate
   `v = √(99 / 100) |00⟩ + (1 / 10) |01⟩` lies strictly in `(9 / 10, 1 - 1 / 1000)` in both
   amplitude and squared overlap, spans a line `1 / 100`-close (hence `3 / 200`-close) to the
   ground space, and is mapped by `K = I - H / ‖H‖` onto the ground line with normalized squared
   overlap `1`, whereas the printed lower bound gives `297 / 200 > 1`.
3. **Exact odds-ratio characterization of the corrected contraction law:** for `0 ≤ Δ` and
   `0 ≤ δ < 1`, the normalized error `δ' = Δ * δ / (1 - δ + Δ * δ)` of
   `Submodule.IsCloseTo.map_of_contract_sharp` stays in `[0, 1)`, contracts the error-to-success
   odds ratio by `δ' / (1 - δ') = Δ * (δ / (1 - δ))`, iterates in closed form to
   `Δ ^ n * δ / (1 - δ + Δ ^ n * δ)`, drives `1 - δ_n → 1` whenever `Δ < 1`, and transfers directly
   to `fullIntervalFilter` in native full-interval coordinates.

**Corrected (false-source):** The printed ALVV gain estimate `eq:printed-gain` is refuted by
`exists_twoQubit_counterexample_printedFilterGain` and permanently replaced by the corrected
odds-ratio contraction law (`contractedClosenessError_odds_eq`,
`isCloseTo_nativeFullIntervalSpace_map_fullIntervalFilter_sharp`); see
`docs/paper-gaps/alvv16_final_filter_gain.tex`. Specifically, Recorded in
`docs/paper-gaps/alvv16_final_filter_gain.tex`. The printed intermediate gain inequality is false;
the corrected normalized contraction law replaces it in `FullIntervalFilterTrimming.lean` and
downstream refinement theorems.

## References

* Arad, Landau, Vazirani and Vidick, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1634–1640, and
  proof of Theorem `t:alg1`, line 1813.
* `docs/paper-gaps/alvv16_final_filter_gain.tex`.
-/

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder Topology

namespace TNLean.MPS.AreaLaw

/-! ### Section 1: Exact algebraic dichotomy and universal failure threshold -/

/-- Exact factored difference between the two sides of the printed ALVV final-filter gain
inequality `f / (1 - γ * (1 - f) / B) ≥ f * (1 + γ / (2 * B))`.
Source: ALVV, arXiv:1602.08828v2, proof of Theorem `t:alg1`, line 1813. -/
theorem printedFilterGain_sub_eq {B γ f : ℝ} (hB : 0 < B) (hγ : 0 < γ) (hγB : γ ≤ B)
    (hf0 : 0 < f) :
    f / (1 - γ * (1 - f) / B) - f * (1 + γ / (2 * B)) =
      f * γ * ((B + γ) - (2 * B + γ) * f) / (2 * B * (B - γ * (1 - f))) := by
  have hden1 : 0 < B - γ * (1 - f) := by nlinarith
  have hden2 : 1 - γ * (1 - f) / B = (B - γ * (1 - f)) / B := by field_simp [hB.ne']
  rw [hden2]
  field_simp [hB.ne', hden1.ne']
  ring

/-- Exact threshold characterization of the printed ALVV final-filter gain inequality: for
`0 < γ ≤ B` and `f > 0`, the inequality holds if and only if `f ≤ (B + γ) / (2 * B + γ)`.
Source: ALVV, arXiv:1602.08828v2, proof of Theorem `t:alg1`, line 1813;
`docs/paper-gaps/alvv16_final_filter_gain.tex`. -/
theorem printedFilterGain_ge_iff {B γ f : ℝ} (hB : 0 < B) (hγ : 0 < γ) (hγB : γ ≤ B)
    (hf0 : 0 < f) :
    f * (1 + γ / (2 * B)) ≤ f / (1 - γ * (1 - f) / B) ↔
      f ≤ (B + γ) / (2 * B + γ) := by
  have hden : 0 < 2 * B * (B - γ * (1 - f)) := mul_pos (by positivity) (by nlinarith)
  have h2Bg : 0 < 2 * B + γ := by positivity
  rw [← sub_nonneg, printedFilterGain_sub_eq hB hγ hγB hf0, div_nonneg_iff]
  constructor
  · rintro (⟨hnum, _⟩ | ⟨_, hden'⟩)
    · have hlin : 0 ≤ (B + γ) - (2 * B + γ) * f :=
        nonneg_of_mul_nonneg_right hnum (mul_pos hf0 hγ)
      exact (le_div_iff₀ h2Bg).mpr (by linarith)
    · linarith
  · intro hf
    refine Or.inl ⟨mul_nonneg (mul_pos hf0 hγ).le ?_, hden.le⟩
    linarith [(le_div_iff₀ h2Bg).mp hf]

/-- Strict failure of the printed ALVV final-filter gain inequality above the sharp threshold
`(B + γ) / (2 * B + γ)`.
Source: ALVV, arXiv:1602.08828v2, proof of Theorem `t:alg1`, line 1813. -/
theorem printedFilterGain_lt_of_gt_threshold {B γ f : ℝ} (hB : 0 < B) (hγ : 0 < γ) (hγB : γ ≤ B)
    (hgt : (B + γ) / (2 * B + γ) < f) :
    f / (1 - γ * (1 - f) / B) < f * (1 + γ / (2 * B)) := by
  have hf0 : 0 < f := lt_trans (by positivity) hgt
  exact lt_of_not_ge fun hge => not_le_of_gt hgt ((printedFilterGain_ge_iff hB hγ hγB hf0).mp hge)

/-- The sharp validity threshold `(B + γ) / (2 * B + γ)` never exceeds `2 / 3` for `0 < γ ≤ B`. -/
theorem printedFilterGain_threshold_le_two_thirds {B γ : ℝ} (hB : 0 < B) (hγ : 0 < γ)
    (hγB : γ ≤ B) :
    (B + γ) / (2 * B + γ) ≤ 2 / 3 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Universal refutation of ALVV Theorem `t:alg1`, line 1813 on the entire stated range `α ≥ 9 / 10`
(in particular every `α ∈ [9 / 10, 1)`): for every `0 < γ ≤ B` and every `α ≥ 9 / 10`, putting
`f = α²` yields `f / (1 - γ * (1 - f) / B) < f * (1 + γ / (2 * B))`.
Source: ALVV, arXiv:1602.08828v2, proof of Theorem `t:alg1`, line 1813;
`docs/paper-gaps/alvv16_final_filter_gain.tex`. -/
theorem printedFilterGain_lt_of_nine_tenths_le {B γ α : ℝ} (hB : 0 < B) (hγ : 0 < γ)
    (hγB : γ ≤ B) (hα0 : 9 / 10 ≤ α) :
    α ^ 2 / (1 - γ * (1 - α ^ 2) / B) < α ^ 2 * (1 + γ / (2 * B)) := by
  have hthresh := printedFilterGain_threshold_le_two_thirds hB hγ hγB
  have hsq_gt : (2 / 3 : ℝ) < α ^ 2 := by nlinarith
  exact printedFilterGain_lt_of_gt_threshold hB hγ hγB (lt_of_le_of_lt hthresh hsq_gt)

/-! ### Section 2: Exact nondegenerate two-qubit physical witness -/

/-- The diagonal two-qubit Hamiltonian `H = diag(0, 1, 1, 1)` penalizing all configurations other
than `|00⟩`. Source: `docs/paper-gaps/alvv16_final_filter_gain.tex`, equation
`eq:alvv16_ffg_example_data`. -/
def twoQubitFilterGainMatrix : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  Matrix.diagonal fun σ => if σ = 0 then (0 : ℂ) else 1

/-- The nearest-neighbour two-qubit bond interaction whose unique bond carries
`twoQubitFilterGainMatrix`. Source: `docs/paper-gaps/alvv16_final_filter_gain.tex`, equation
`eq:alvv16_ffg_example_data`. -/
def twoQubitFilterGainInteraction : ManyBody.BondInteraction 2 2 where
  term _ := twoQubitFilterGainMatrix
  mem i := by
    have huniv : ManyBody.interval 2 i.val (i.val + 2) = Finset.univ := by
      fin_cases i
      ext x
      fin_cases x <;> simp [ManyBody.mem_interval]
    rw [huniv, ManyBody.supportedOperators_univ]
    trivial

/-- The two-qubit product ground state `ψ = |00⟩`.
Source: `docs/paper-gaps/alvv16_final_filter_gain.tex`, equation `eq:alvv16_ffg_example_data`. -/
noncomputable def twoQubitGroundState : EuclideanSpace ℂ (Fin 2 → Fin 2) :=
  WithLp.toLp 2 (Pi.single (0 : Fin 2 → Fin 2) 1)

/-- The two-qubit excited basis state `|01⟩`.
Source: `docs/paper-gaps/alvv16_final_filter_gain.tex`, equation `eq:alvv16_ffg_example_data`. -/
noncomputable def twoQubitExcitedState : EuclideanSpace ℂ (Fin 2 → Fin 2) :=
  WithLp.toLp 2 (Pi.single (![0, 1] : Fin 2 → Fin 2) 1)

/-- The normalized nondegenerate candidate vector `v = √(99 / 100) |00⟩ + (1 / 10) |01⟩`.
Source: `docs/paper-gaps/alvv16_final_filter_gain.tex`, equation `eq:alvv16_ffg_example_data`. -/
noncomputable def twoQubitCandidate : EuclideanSpace ℂ (Fin 2 → Fin 2) :=
  ((Real.sqrt (99 / 100 : ℝ) : ℝ) : ℂ) • twoQubitGroundState +
    ((1 / 10 : ℝ) : ℂ) • twoQubitExcitedState

private theorem cfg01_ne_zero : (![0, 1] : Fin 2 → Fin 2) ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp at h1

private theorem twoQubitFilterGainMatrix_eq_diagonal_real :
    twoQubitFilterGainMatrix =
      Matrix.diagonal fun σ : Fin 2 → Fin 2 => ((if σ = 0 then (0 : ℝ) else 1 : ℝ) : ℂ) := by
  unfold twoQubitFilterGainMatrix
  congr 1
  funext σ
  split_ifs <;> simp

/-- The Hamiltonian of `twoQubitFilterGainInteraction` is literally `diag(0, 1, 1, 1)`. -/
@[simp]
theorem hamiltonian_twoQubitFilterGainInteraction :
    twoQubitFilterGainInteraction.hamiltonian = twoQubitFilterGainMatrix := by
  simp [ManyBody.Interaction.hamiltonian, twoQubitFilterGainInteraction]

/-- Every bond term of `twoQubitFilterGainInteraction` is a positive orthogonal projection bounded
by the identity, with exact operator norm `1`. -/
theorem twoQubitFilterGainInteraction_term_spec (i : Fin (2 - 1)) :
    0 ≤ twoQubitFilterGainInteraction.term i ∧
      twoQubitFilterGainInteraction.term i ≤ 1 ∧
      IsStarProjection (twoQubitFilterGainInteraction.term i) ∧
      ‖twoQubitFilterGainInteraction.term i‖ = 1 := by
  change 0 ≤ twoQubitFilterGainMatrix ∧ twoQubitFilterGainMatrix ≤ 1 ∧
    IsStarProjection twoQubitFilterGainMatrix ∧ ‖twoQubitFilterGainMatrix‖ = 1
  have hpos : twoQubitFilterGainMatrix.PosSemidef := Matrix.PosSemidef.diagonal fun σ => by
    change (0 : ℂ) ≤ if σ = 0 then 0 else 1; split_ifs <;> norm_num
  have h1 : twoQubitFilterGainMatrix ≤ 1 := by
    rw [Matrix.le_iff]
    have hsub : (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) - twoQubitFilterGainMatrix =
        Matrix.diagonal fun σ => if σ = 0 then (1 : ℂ) else 0 := by
      rw [twoQubitFilterGainMatrix, ← Matrix.diagonal_one, Matrix.diagonal_sub]
      congr 1; funext σ; split_ifs <;> simp
    rw [hsub]
    exact Matrix.PosSemidef.diagonal fun σ => by
      change (0 : ℂ) ≤ if σ = 0 then 1 else 0; split_ifs <;> norm_num
  have hidem : IsIdempotentElem twoQubitFilterGainMatrix := by
    change twoQubitFilterGainMatrix * twoQubitFilterGainMatrix = twoQubitFilterGainMatrix
    rw [twoQubitFilterGainMatrix, Matrix.diagonal_mul_diagonal]
    congr 1; funext σ; split_ifs <;> simp
  have hproj : IsStarProjection twoQubitFilterGainMatrix :=
    ⟨hidem, hpos.isHermitian.isSelfAdjoint⟩
  have hne : twoQubitFilterGainMatrix ≠ 0 := fun h => by
    have h01 := congrFun (congrFun h ![0, 1]) ![0, 1]; simp [twoQubitFilterGainMatrix] at h01
  have hnorm : ‖twoQubitFilterGainMatrix‖ = 1 := by
    have hsq : ‖twoQubitFilterGainMatrix‖ * ‖twoQubitFilterGainMatrix‖ =
        ‖twoQubitFilterGainMatrix‖ := by
      rw [← CStarRing.norm_star_mul_self, hproj.isSelfAdjoint.star_eq, hidem.eq]
    have hgt : 0 < ‖twoQubitFilterGainMatrix‖ := norm_pos_iff.mpr hne
    nlinarith
  exact ⟨Matrix.nonneg_iff_posSemidef.mpr hpos, h1, hproj, hnorm⟩

private theorem norm_twoQubitGroundState : ‖twoQubitGroundState‖ = 1 := by
  simp [twoQubitGroundState]

private theorem norm_twoQubitExcitedState : ‖twoQubitExcitedState‖ = 1 := by
  simp [twoQubitExcitedState]

private theorem inner_twoQubitGroundState_excited :
    ⟪twoQubitGroundState, twoQubitExcitedState⟫_ℂ = 0 := by
  simp [twoQubitGroundState, twoQubitExcitedState, PiLp.inner_apply, RCLike.inner_apply,
    cfg01_ne_zero.symm]

/-- The two-qubit interaction is frustration free, with common zero-energy state `|00⟩`. -/
theorem isFrustrationFree_twoQubitFilterGainInteraction :
    twoQubitFilterGainInteraction.IsFrustrationFree := by
  refine ⟨fun _ => 0, twoQubitGroundState, fun h => (zero_ne_one (α := ℝ)) ?_, fun i => ⟨?_, ?_⟩⟩
  · have h1 := norm_twoQubitGroundState; rwa [h, norm_zero] at h1
  · rw [ManyBody.mem_groundSpace_iff_mulVec]
    change twoQubitFilterGainMatrix *ᵥ Pi.single (0 : Fin 2 → Fin 2) (1 : ℂ) = 0 • _
    ext σ; simp [twoQubitFilterGainMatrix, Matrix.mulVec_diagonal, Pi.single_apply]
  · simpa using (twoQubitFilterGainInteraction_term_spec i).1

/-- Complete spectral characterization of `twoQubitFilterGainInteraction.hamiltonian`: Hermitian,
operator norm `1`, real spectrum `{0, 1}`, unique ground space `ℂ ∙ |00⟩`, and exact spectral gap
`1` above ground energy `0`.
Source: `docs/paper-gaps/alvv16_final_filter_gain.tex`, lines 36–39. -/
theorem twoQubitFilterGainInteraction_spectral_spec :
    let H := twoQubitFilterGainInteraction.hamiltonian
    H.IsHermitian ∧
      ‖H‖ = 1 ∧
      ManyBody.groundSpace H 0 = Submodule.span ℂ {twoQubitGroundState} ∧
      Module.finrank ℂ (ManyBody.groundSpace H 0) = 1 ∧
      ManyBody.IsGapped H 0 1 ∧
      (∀ γ : ℝ, ManyBody.IsGapped H 0 γ → γ ≤ 1) ∧
      (0 : ℝ) ∈ spectrum ℝ H ∧
      (1 : ℝ) ∈ spectrum ℝ H ∧
      (∀ z ∈ spectrum ℝ H, z = 0 ∨ z = 1) := by
  intro H
  have hH_eq : H = twoQubitFilterGainMatrix := hamiltonian_twoQubitFilterGainInteraction
  have hterm := twoQubitFilterGainInteraction_term_spec ⟨0, by decide⟩
  have hHerm : H.IsHermitian := by rw [hH_eq]; exact hterm.2.2.1.isSelfAdjoint.isHermitian
  have hnorm : ‖H‖ = 1 := by rw [hH_eq]; exact hterm.2.2.2
  have hgs : ManyBody.groundSpace H 0 = Submodule.span ℂ {twoQubitGroundState} := by
    ext x
    rw [hH_eq, twoQubitFilterGainMatrix_eq_diagonal_real, ManyBody.mem_groundSpace_diagonal_iff,
      Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨x 0, ?_⟩
      ext σ
      by_cases hσ : σ = 0
      · subst hσ; simp [twoQubitGroundState]
      · have hne : (((if σ = 0 then (0 : ℝ) else 1 : ℝ) : ℂ)) ≠ (0 : ℂ) := by simp [hσ]
        rw [PiLp.smul_apply, smul_eq_mul, hx σ hne]
        simp [twoQubitGroundState, hσ]
    · rintro ⟨a, rfl⟩ σ hσ
      have hne : σ ≠ 0 := by intro h; subst h; simp at hσ
      simp [twoQubitGroundState, hne]
  have hdim : Module.finrank ℂ (ManyBody.groundSpace H 0) = 1 := by
    rw [hgs]
    refine finrank_span_singleton fun h => (zero_ne_one (α := ℝ)) ?_
    have h1 := norm_twoQubitGroundState
    rwa [h, norm_zero] at h1
  have hgap : ManyBody.IsGapped H 0 1 := by
    rw [hH_eq, twoQubitFilterGainMatrix_eq_diagonal_real, ManyBody.isGapped_diagonal_iff]
    refine ⟨⟨0, by simp⟩, fun σ => ?_⟩
    by_cases hσ : σ = 0 <;> simp [hσ]
  have hgap_le : ∀ γ : ℝ, ManyBody.IsGapped H 0 γ → γ ≤ 1 := by
    intro γ hg
    rw [hH_eq, twoQubitFilterGainMatrix_eq_diagonal_real, ManyBody.isGapped_diagonal_iff] at hg
    simpa using hg.2 ![0, 1]
  have hspec_iff : ∀ z : ℝ, z ∈ spectrum ℝ H ↔
      ∃ σ : Fin 2 → Fin 2, (if σ = 0 then (0 : ℝ) else 1) = z := by
    intro z
    rw [hH_eq, twoQubitFilterGainMatrix_eq_diagonal_real, ← spectrum.algebraMap_mem_iff (S := ℂ),
      Complex.coe_algebraMap, spectrum_diagonal]
    simp [Set.mem_range]
  refine ⟨hHerm, hnorm, hgs, hdim, hgap, hgap_le,
    (hspec_iff 0).mpr ⟨0, by simp⟩,
    (hspec_iff 1).mpr ⟨![0, 1], by simp⟩, fun z hz => ?_⟩
  obtain ⟨σ, rfl⟩ := (hspec_iff z).mp hz
  by_cases hσ : σ = 0 <;> simp [hσ]

/-- Normalization, nondegeneracy, exact overlap `α = √(99 / 100)`, and threshold bounds for
`twoQubitCandidate` at tolerance `η = 1 / 1000`.
Source: `docs/paper-gaps/alvv16_final_filter_gain.tex`, equations
`eq:alvv16_ffg_example_data`–`eq:alvv16_ffg_example_threshold`. -/
theorem twoQubitCandidate_spec :
    ‖twoQubitGroundState‖ = 1 ∧
      ‖twoQubitCandidate‖ = 1 ∧
      twoQubitCandidate 0 ≠ 0 ∧
      twoQubitCandidate ![0, 1] ≠ 0 ∧
      ⟪twoQubitGroundState, twoQubitCandidate⟫_ℂ = ((Real.sqrt (99 / 100 : ℝ) : ℝ) : ℂ) ∧
      ‖⟪twoQubitGroundState, twoQubitCandidate⟫_ℂ‖ = Real.sqrt (99 / 100 : ℝ) ∧
      ‖⟪twoQubitGroundState, twoQubitCandidate⟫_ℂ‖ ^ 2 = 99 / 100 ∧
      9 / 10 < ‖⟪twoQubitGroundState, twoQubitCandidate⟫_ℂ‖ ∧
      ‖⟪twoQubitGroundState, twoQubitCandidate⟫_ℂ‖ < 1 - 1 / 1000 ∧
      ‖⟪twoQubitGroundState, twoQubitCandidate⟫_ℂ‖ ^ 2 < 1 - 1 / 1000 := by
  have hsq99 : Real.sqrt (99 / 100 : ℝ) ^ 2 = 99 / 100 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt (99 / 100 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hnorm_v : ‖twoQubitCandidate‖ = 1 := by
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (((Real.sqrt (99 / 100 : ℝ) : ℝ) : ℂ) • twoQubitGroundState)
      (((1 / 10 : ℝ) : ℂ) • twoQubitExcitedState)
      (by rw [inner_smul_left, inner_smul_right, inner_twoQubitGroundState_excited, mul_zero,
        mul_zero])
    have hsq : ‖twoQubitCandidate‖ ^ 2 = 1 := by
      change ‖((Real.sqrt (99 / 100 : ℝ) : ℝ) : ℂ) • twoQubitGroundState +
        ((1 / 10 : ℝ) : ℂ) • twoQubitExcitedState‖ ^ 2 = 1
      rw [sq, hpy, norm_smul, norm_smul, norm_twoQubitGroundState, norm_twoQubitExcitedState,
        mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10), ← sq, hsq99]
      norm_num
    nlinarith [norm_nonneg twoQubitCandidate]
  have hv0 : twoQubitCandidate 0 ≠ 0 := by
    have hval : twoQubitCandidate 0 = ((Real.sqrt (99 / 100 : ℝ) : ℝ) : ℂ) := by
      simp [twoQubitCandidate, twoQubitGroundState, twoQubitExcitedState, cfg01_ne_zero.symm]
    rw [hval]
    exact Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  have hv01 : twoQubitCandidate ![0, 1] ≠ 0 := by
    have hval : twoQubitCandidate ![0, 1] = ((1 / 10 : ℝ) : ℂ) := by
      simp [twoQubitCandidate, twoQubitGroundState, twoQubitExcitedState]
    rw [hval]; norm_num
  have hinner : ⟪twoQubitGroundState, twoQubitCandidate⟫_ℂ =
      ((Real.sqrt (99 / 100 : ℝ) : ℝ) : ℂ) := by
    rw [twoQubitCandidate, inner_add_right, inner_smul_right, inner_smul_right,
      inner_twoQubitGroundState_excited, mul_zero, add_zero,
      inner_self_eq_norm_sq_to_K, norm_twoQubitGroundState]
    simp
  have hα : ‖⟪twoQubitGroundState, twoQubitCandidate⟫_ℂ‖ = Real.sqrt (99 / 100 : ℝ) := by
    rw [hinner, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
  have hα_gt : (9 / 10 : ℝ) < Real.sqrt (99 / 100 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hα_lt : Real.sqrt (99 / 100 : ℝ) < 1 - 1 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨norm_twoQubitGroundState, hnorm_v, hv0, hv01, hinner, hα, ?_, ?_, ?_, ?_⟩
  · rw [hα, hsq99]
  · rw [hα]; exact hα_gt
  · rw [hα]; exact hα_lt
  · rw [hα, hsq99]; norm_num

/-- The candidate line spanned by `twoQubitCandidate` is `1 / 100`-close (and hence `3 / 200`-close)
to the ground space of `twoQubitFilterGainInteraction.hamiltonian`.
Source: `docs/paper-gaps/alvv16_final_filter_gain.tex`, lines 38–40. -/
theorem isCloseTo_span_twoQubitCandidate :
    Submodule.IsCloseTo (1 / 100 : ℝ)
        (Submodule.span ℂ {twoQubitCandidate})
        (ManyBody.groundSpace twoQubitFilterGainInteraction.hamiltonian 0) ∧
      Submodule.IsCloseTo (3 / 200 : ℝ)
        (Submodule.span ℂ {twoQubitCandidate})
        (ManyBody.groundSpace twoQubitFilterGainInteraction.hamiltonian 0) := by
  have hgs := twoQubitFilterGainInteraction_spectral_spec.2.2.1
  have hcand := twoQubitCandidate_spec
  have h100 : Submodule.IsCloseTo (1 / 100 : ℝ)
      (Submodule.span ℂ {twoQubitCandidate})
      (ManyBody.groundSpace twoQubitFilterGainInteraction.hamiltonian 0) := by
    rw [Submodule.isCloseTo_iff, hgs]
    intro t ht
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ht
    let S := Submodule.span ℂ {twoQubitCandidate}
    have hproj : S.starProjection twoQubitGroundState =
        ⟪twoQubitCandidate, twoQubitGroundState⟫_ℂ • twoQubitCandidate := by
      refine S.eq_starProjection_of_mem_of_inner_eq_zero
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))) fun w hw => ?_
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hcand.2.1]
      simp [mul_comm]
    have hproj_t : S.starProjection (c • twoQubitGroundState) =
        (c * ⟪twoQubitCandidate, twoQubitGroundState⟫_ℂ) • twoQubitCandidate := by
      rw [map_smul, hproj, smul_smul]
    rw [hproj_t, norm_smul, norm_smul, hcand.1, hcand.2.1, mul_one, mul_one, norm_mul, mul_pow,
      norm_inner_symm, hcand.2.2.2.2.2.2.1]
    linarith
  exact ⟨h100, h100.of_le (by norm_num)⟩

/-- Exact evaluation of the raw ALVV filter `K = I - H / ‖H‖` on `twoQubitCandidate` and explicit
refutation of ALVV equation `eq:printed-gain`: the filtered state lands exactly on the ground line
with normalized squared overlap `1`, while the two sides of the printed gain inequality evaluate to
`1` and `297 / 200 > 1`.
Source: `docs/paper-gaps/alvv16_final_filter_gain.tex`, equations `eq:printed-gain` and
`eq:alvv16_ffg_example_sides`. -/
theorem twoQubitCandidate_rawFilter_and_printedGain_failure :
    let H := twoQubitFilterGainInteraction.hamiltonian
    let B := ‖H‖
    let K := Matrix.toEuclideanCLM (n := Fin 2 → Fin 2) (𝕜 := ℂ) (1 - B⁻¹ • H)
    let α := ‖⟪twoQubitGroundState, twoQubitCandidate⟫_ℂ‖
    let f := α ^ 2
    K twoQubitCandidate = ((Real.sqrt (99 / 100 : ℝ) : ℝ) : ℂ) • twoQubitGroundState ∧
      K twoQubitCandidate ≠ 0 ∧
      ((‖K twoQubitCandidate‖⁻¹ : ℝ) : ℂ) • K twoQubitCandidate = twoQubitGroundState ∧
      (Submodule.span ℂ {twoQubitCandidate}).map K.toLinearMap = ManyBody.groundSpace H 0 ∧
      ‖⟪twoQubitGroundState, ((‖K twoQubitCandidate‖⁻¹ : ℝ) : ℂ) • K twoQubitCandidate⟫_ℂ‖ ^ 2 = 1 ∧
      f / (1 - 1 * (1 - f) / B) = 1 ∧
      f * (1 + 1 / (2 * B)) = 297 / 200 ∧
      f / (1 - 1 * (1 - f) / B) < f * (1 + 1 / (2 * B)) := by
  intro H B K α f
  have hB : B = 1 := twoQubitFilterGainInteraction_spectral_spec.2.1
  have hgs : ManyBody.groundSpace H 0 = Submodule.span ℂ {twoQubitGroundState} :=
    twoQubitFilterGainInteraction_spectral_spec.2.2.1
  have hcand := twoQubitCandidate_spec
  have hsqrt_pos : 0 < Real.sqrt (99 / 100 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hKv : K twoQubitCandidate =
      ((Real.sqrt (99 / 100 : ℝ) : ℝ) : ℂ) • twoQubitGroundState := by
    ext σ
    change ((1 - B⁻¹ • H) *ᵥ WithLp.ofLp twoQubitCandidate) σ = _
    dsimp only [H]
    rw [hB, inv_one, one_smul, hamiltonian_twoQubitFilterGainInteraction, Matrix.sub_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, twoQubitFilterGainMatrix, Matrix.mulVec_diagonal]
    by_cases hσ : σ = 0
    · subst hσ
      simp [twoQubitCandidate, twoQubitGroundState, twoQubitExcitedState, cfg01_ne_zero.symm]
    · simp [twoQubitGroundState, hσ]
  have hnorm_Kv : ‖K twoQubitCandidate‖ = Real.sqrt (99 / 100 : ℝ) := by
    rw [hKv, norm_smul, hcand.1, mul_one, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
  have hKv_ne : K twoQubitCandidate ≠ 0 := by rw [← norm_pos_iff, hnorm_Kv]; exact hsqrt_pos
  have hunit : ((‖K twoQubitCandidate‖⁻¹ : ℝ) : ℂ) • K twoQubitCandidate = twoQubitGroundState := by
    rw [hnorm_Kv, hKv, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hsqrt_pos.ne',
      Complex.ofReal_one, one_smul]
  have hmap : (Submodule.span ℂ {twoQubitCandidate}).map K.toLinearMap =
      ManyBody.groundSpace H 0 := by
    rw [Submodule.map_span, Set.image_singleton, hgs]
    refine Submodule.span_singleton_eq_span_singleton.mpr
      ⟨Units.mk0 ((‖K twoQubitCandidate‖⁻¹ : ℝ) : ℂ)
        (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_pos_iff.mpr hKv_ne).ne')), ?_⟩
    exact hunit
  have hoverlap :
      ‖⟪twoQubitGroundState, ((‖K twoQubitCandidate‖⁻¹ : ℝ) : ℂ) • K twoQubitCandidate⟫_ℂ‖ ^ 2 =
        1 := by
    rw [hunit, inner_self_eq_norm_sq_to_K, hcand.1]; simp
  have hf : f = 99 / 100 := hcand.2.2.2.2.2.2.1
  have hlhs : f / (1 - 1 * (1 - f) / B) = 1 := by rw [hf, hB]; norm_num
  have hrhs : f * (1 + 1 / (2 * B)) = 297 / 200 := by rw [hf, hB]; norm_num
  exact ⟨hKv, hKv_ne, hunit, hmap, hoverlap, hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- Existential physical refutation of ALVV Theorem `t:alg1`, line 1813 (`eq:printed-gain`):
there exist a frustration-free two-qubit nearest-neighbour interaction with positive bond
projections bounded by `1`, unique ground state `ψ`, exact spectral gap `γ = 1`, operator norm
`B = ‖H‖ = 1`, and a normalized nondegenerate candidate `v` satisfying `9 / 10 < α < 1 - 1 / 1000`,
`f < 1 - 1 / 1000`, and `1 / 100`-closeness (hence `3 / 200`-closeness) to the ground space, such
that the raw filter `K = I - H / B` produces exact normalized squared overlap `1` while the two
sides of the printed gain inequality evaluate to `1 < 297 / 200`.
Source: ALVV, arXiv:1602.08828v2, proof of Theorem `t:alg1`, line 1813;
`docs/paper-gaps/alvv16_final_filter_gain.tex`, equations
`eq:printed-gain`–`eq:alvv16_ffg_example_sides`. -/
theorem exists_twoQubit_counterexample_printedFilterGain :
    ∃ (Φ : ManyBody.BondInteraction 2 2) (ψ v : EuclideanSpace ℂ (Fin 2 → Fin 2)),
      let H := Φ.hamiltonian
      let B := ‖H‖
      let K := Matrix.toEuclideanCLM (n := Fin 2 → Fin 2) (𝕜 := ℂ) (1 - B⁻¹ • H)
      let α := ‖⟪ψ, v⟫_ℂ‖
      let f := α ^ 2
      Φ.IsFrustrationFree ∧
        (∀ i, 0 ≤ Φ.term i ∧ Φ.term i ≤ 1 ∧ ‖Φ.term i‖ = 1) ∧
        ManyBody.groundSpace H 0 = Submodule.span ℂ {ψ} ∧ ‖ψ‖ = 1 ∧
        ManyBody.IsGapped H 0 1 ∧ (∀ γ : ℝ, ManyBody.IsGapped H 0 γ → γ ≤ 1) ∧ B = 1 ∧
        ‖v‖ = 1 ∧ v 0 ≠ 0 ∧ v ![0, 1] ≠ 0 ∧
        9 / 10 < α ∧ α < 1 - 1 / 1000 ∧ f < 1 - 1 / 1000 ∧
        Submodule.IsCloseTo (1 / 100 : ℝ) (Submodule.span ℂ {v}) (ManyBody.groundSpace H 0) ∧
        Submodule.IsCloseTo (3 / 200 : ℝ) (Submodule.span ℂ {v}) (ManyBody.groundSpace H 0) ∧
        K v ≠ 0 ∧ ‖⟪ψ, ((‖K v‖⁻¹ : ℝ) : ℂ) • K v⟫_ℂ‖ ^ 2 = 1 ∧
        f / (1 - 1 * (1 - f) / B) = 1 ∧ f * (1 + 1 / (2 * B)) = 297 / 200 ∧
        f / (1 - 1 * (1 - f) / B) < f * (1 + 1 / (2 * B)) := by
  have hspec := twoQubitFilterGainInteraction_spectral_spec
  have hcand := twoQubitCandidate_spec
  have hclose := isCloseTo_span_twoQubitCandidate
  have hfail := twoQubitCandidate_rawFilter_and_printedGain_failure
  refine ⟨twoQubitFilterGainInteraction, twoQubitGroundState, twoQubitCandidate,
    isFrustrationFree_twoQubitFilterGainInteraction,
    fun i => let ht := twoQubitFilterGainInteraction_term_spec i; ⟨ht.1, ht.2.1, ht.2.2.2⟩,
    hspec.2.2.1, hcand.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1, hspec.2.1,
    hcand.2.1, hcand.2.2.1, hcand.2.2.2.1,
    hcand.2.2.2.2.2.2.2.1, hcand.2.2.2.2.2.2.2.2.1, hcand.2.2.2.2.2.2.2.2.2,
    hclose.1, hclose.2,
    hfail.2.1, hfail.2.2.2.2.1, hfail.2.2.2.2.2.1, hfail.2.2.2.2.2.2.1, hfail.2.2.2.2.2.2.2⟩

/-! ### Section 3: Exact odds-ratio characterization of the corrected contraction law -/

/-- For `Δ ≥ 0` and `δ ∈ [0, 1)`, the corrected contracted closeness error
`δ' = Δ * δ / (1 - δ + Δ * δ)` remains in `[0, 1)`.
Source: `docs/paper-gaps/alvv16_final_filter_gain.tex`, equation
`eq:alvv16_ffg_contracted_error`. -/
theorem contractedClosenessError_mem_Ico {Δ δ : ℝ} (hΔ : 0 ≤ Δ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    0 ≤ Δ * δ / (1 - δ + Δ * δ) ∧ Δ * δ / (1 - δ + Δ * δ) < 1 := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hden : 0 < 1 - δ + Δ * δ := by positivity
  refine ⟨by positivity, (div_lt_one hden).mpr (by linarith)⟩

/-- Exact complementary fidelity formula `1 - δ' = (1 - δ) / (1 - δ + Δ * δ)` for the corrected
contraction law. -/
theorem one_sub_contractedClosenessError_eq {Δ δ : ℝ} (hΔ : 0 ≤ Δ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    1 - Δ * δ / (1 - δ + Δ * δ) = (1 - δ) / (1 - δ + Δ * δ) := by
  have hden : 0 < 1 - δ + Δ * δ := by nlinarith [mul_nonneg hΔ hδ0]
  field_simp [hden.ne']
  ring

/-- Exact odds-ratio contraction identity: with `δ' = Δ * δ / (1 - δ + Δ * δ)`, the
error-to-success odds ratio contracts by exactly `Δ`, i.e. `δ' / (1 - δ') = Δ * (δ / (1 - δ))`.
Source: `docs/paper-gaps/alvv16_final_filter_gain.tex`, lines 63–68. -/
theorem contractedClosenessError_odds_eq {Δ δ : ℝ} (hΔ : 0 ≤ Δ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    let δ' := Δ * δ / (1 - δ + Δ * δ)
    δ' / (1 - δ') = Δ * (δ / (1 - δ)) := by
  intro δ'
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hden : 0 < 1 - δ + Δ * δ := by positivity
  dsimp only [δ']
  rw [one_sub_contractedClosenessError_eq hΔ hδ0 hδ1]
  field_simp [h1δ.ne', hden.ne']

/-- Exact closed form for `n`-fold iteration of the corrected normalized contraction map
`δ ↦ Δ * δ / (1 - δ + Δ * δ)`, showing that the odds ratio scales by `Δ ^ n`.
Source: `docs/paper-gaps/alvv16_final_filter_gain.tex`, lines 63–71. -/
theorem iterated_contractedClosenessError_eq {Δ δ : ℝ} (hΔ : 0 ≤ Δ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (n : ℕ) :
    Nat.iterate (fun d => Δ * d / (1 - d + Δ * d)) n δ =
      Δ ^ n * δ / (1 - δ + Δ ^ n * δ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    have hΔn : 0 ≤ Δ ^ n := pow_nonneg hΔ n
    have hden1 : 0 < 1 - δ + Δ ^ n * δ := by positivity
    have hden2 : 0 < 1 - δ + Δ ^ (n + 1) * δ := by positivity
    rw [pow_succ'] at hden2 ⊢
    field_simp [hden1.ne', hden2.ne']
    ring

/-- Compatibility of the corrected normalized contraction law with fidelities tending to `1`:
for every `Δ ∈ [0, 1)` and every initial closeness error `δ ∈ [0, 1)`, the iterated fidelities
`1 - δ_n` converge to `1` as `n → ∞`.
Source: `docs/paper-gaps/alvv16_final_filter_gain.tex`, line 71. -/
theorem tendsto_one_sub_iterated_contractedClosenessError {Δ δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    Filter.Tendsto (fun n : ℕ => 1 - Nat.iterate (fun d => Δ * d / (1 - d + Δ * d)) n δ)
      Filter.atTop (𝓝 1) := by
  have hpow : Filter.Tendsto (fun n : ℕ => Δ ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hΔ0 hΔ1
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have heq : (fun n : ℕ => 1 - Nat.iterate (fun d => Δ * d / (1 - d + Δ * d)) n δ) =
      fun n : ℕ => (1 - δ) / (1 - δ + Δ ^ n * δ) := by
    funext n
    rw [iterated_contractedClosenessError_eq hΔ0 hδ0 hδ1 n]
    exact one_sub_contractedClosenessError_eq (pow_nonneg hΔ0 n) hδ0 hδ1
  rw [heq]
  have hden : Filter.Tendsto (fun n : ℕ => 1 - δ + Δ ^ n * δ) Filter.atTop (𝓝 (1 - δ)) := by
    simpa using tendsto_const_nhds.add (hpow.mul_const δ)
  have hlim : Filter.Tendsto (fun n : ℕ => (1 - δ) / (1 - δ + Δ ^ n * δ)) Filter.atTop
      (𝓝 ((1 - δ) / (1 - δ))) :=
    (tendsto_const_nhds (x := 1 - δ)).div hden h1δ.ne'
  rwa [div_self h1δ.ne'] at hlim

/-- Direct full-interval normalized contraction theorem linking `fullIntervalFilter` and
`nativeFullIntervalSpace` from `FullIntervalFilterTrimming.lean` to the exact odds-ratio contraction
law of `Submodule.IsCloseTo.map_of_contract_sharp`.
Source: ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1634–1640;
`docs/paper-gaps/alvv16_final_filter_gain.tex`, equation `eq:alvv16_ffg_contracted_error`. -/
theorem isCloseTo_nativeFullIntervalSpace_map_fullIntervalFilter_sharp {L q : ℕ}
    {G : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))}
    {δ Δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hΔ : 0 ≤ Δ)
    (K : EuclideanSpace ℂ (Fin L → Fin q) →L[ℂ] EuclideanSpace ℂ (Fin L → Fin q))
    (hKG : ∀ x ∈ G, K x ∈ G) (hKGo : ∀ x ∈ Gᗮ, K x ∈ Gᗮ)
    (hlow : ∀ x ∈ G, ‖x‖ ≤ ‖K x‖) (hhigh : ∀ x ∈ Gᗮ, ‖K x‖ ^ 2 ≤ Δ * ‖x‖ ^ 2)
    (S : Submodule ℂ (EuclideanSpace ℂ (ManyBody.interval L 0 L → Fin q)))
    (hS : Submodule.IsCloseTo δ (nativeFullIntervalSpace L q S) G) :
    let δ' := Δ * δ / (1 - δ + Δ * δ)
    0 ≤ δ' ∧ δ' < 1 ∧ δ' / (1 - δ') = Δ * (δ / (1 - δ)) ∧
      Submodule.IsCloseTo δ'
        (nativeFullIntervalSpace L q (S.map (fullIntervalFilter L q K).toLinearMap)) G := by
  intro δ'
  have himage :
      nativeFullIntervalSpace L q (S.map (fullIntervalFilter L q K).toLinearMap) =
        (nativeFullIntervalSpace L q S).map K.toLinearMap := by
    unfold nativeFullIntervalSpace
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
  obtain ⟨h0, h1⟩ := contractedClosenessError_mem_Ico hΔ hδ0 hδ1
  refine ⟨h0, h1, contractedClosenessError_odds_eq hΔ hδ0 hδ1, ?_⟩
  rw [himage]
  exact hS.map_of_contract_sharp K hδ0 hδ1 hΔ hKG hKGo hlow hhigh

end TNLean.MPS.AreaLaw
