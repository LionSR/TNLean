/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.AreaLaw
public import TNLean.MPS.Tensor.VaryingBond.SequentialTruncation
public import TNLean.MPS.AreaLaw.ProjectorFactorization.SchmidtTail.AdaptiveTail

/-!
# Matrix product approximation at every positive bond dimension

The half-mass construction in Hastings, arXiv:0705.2024v4, lines 505–557,
is available with squared-error coefficient `2 C₁² exp(2/ξ')`, by the
improved overlap estimate. A second proof selects a starting rank
separately for each spectrum, giving the scale `exp(S)/(τ log q)` at `q ≥ 2`, where `S` bounds
the entropy of the cuts. It uses the actual product of leading
projections at every cut, for every positive target rank.

The squared error here is for unnormalized truncations. Normalized
approximants and a sparse alternative are in `SourceConsequences`. See
`docs/paper-gaps/hastings07_mps_entropy_stage.tex` and
`docs/paper-gaps/hastings07_mps_error_measure.tex`.
-/

@[expose] public section

open ManyBody (interval)

section MPSFromEntropy

open Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace TNLean.MPS.AreaLaw.Hastings

variable {L q : ℕ}

/-- **Matrix product state from the entropy of the cuts (stage theorem).** Under the
approximate factorization of Lemma 1 at every internal cut, if the natural number `k₀`
satisfies `k₀ ≥ exp(2 S_j)/2` for the entropy `S_j` of the first `j` sites at every internal
cut `j`, then for every `k' ≥ k₀` the
truncation `Φ` onto the `k'` leading eigenvectors at every cut is an open-boundary matrix product
state of bond dimension at most `k'`. For `L ≥ 2`,
`‖Φ - Ω‖² ≤ (L - 1) 2 C₁² e^{2/ξ'} (k'/k₀)^{-1/(ξ' log q)}`.
For `L < 2` or `q = 1`, `Φ = Ω`. The approximant need not be normalized, and the error is the
squared Hilbert-space norm, not a trace norm.
Hastings, arXiv:0705.2024v4, lines 505–557, with the constant described in the module
docstring. -/
theorem isOpenMPS_norm_sub_sq_le_of_factorization_of_entropy [NeZero q]
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1) {ξ' C₁ : ℝ} (hξ' : 0 < ξ')
    (hfact : ∀ j ∈ Finset.Ico 1 L, ∀ m : ℕ, j + m ≤ L →
      ∃ (OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (SB SL SR : Finset (Fin L)),
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) OB SB ∧ SB ⊆ interval L 0 (j + m) ∧
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) OL SL ∧ SL ⊆ interval L 0 j ∧
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) OR SR ∧ Disjoint SR (interval L 0 j) ∧
      ‖OB * OL * OR - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))‖ ≤
        C₁ * Real.exp (-(m / ξ')))
    {k₀ : ℕ}
    (hk₀ : ∀ j ∈ Finset.Ico 1 L,
      Real.exp (2 * ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 j)) / 2 ≤
        k₀)
    {k' : ℕ} (hk' : k₀ ≤ k') :
    let P : ∀ k : ℕ, LeftBlockMatrix L q k := fun k ↦
      (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q) (interval L 0 k)
        Ω).leadingEigenprojection k'
    let Φ := sequentialTruncation P (L - 1) Ω
    IsOpenMPS L q k' (fun x ↦ Φ x) ∧
      ‖Φ - Ω‖ ^ 2 ≤ ((L - 1 : ℕ) : ℝ) *
        (2 * C₁ ^ 2 * exp (2 / ξ') * ((k' : ℝ) / k₀) ^ (-1 / (ξ' * log q))) := by
  intro P Φ
  rcases Nat.lt_or_ge L 2 with hL | hL
  · -- Without an internal cut there is nothing to truncate.
    refine ⟨(isOpenMPS_sequentialTruncation_leadingEigenprojection Ω hΩ k').1, ?_⟩
    have h := norm_sequentialTruncation_leadingEigenprojection_sub_sq_le Ω hΩ k'
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty] at h
    rw [show L - 1 = 0 by omega, Nat.cast_zero, zero_mul]
    exact h
  · have hk₀pos : (0 : ℝ) < k₀ :=
      lt_of_lt_of_le (by positivity) (hk₀ 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
    rcases (NeZero.one_le (n := q)).lt_or_eq with hq | hq
    · refine isOpenMPS_norm_sub_sq_le_of_schmidtTail_geometric Ω hΩ
        (by exact_mod_cast hq) hξ' (by positivity) hk₀pos ?_ (by exact_mod_cast hk')
      intro j hj m n hn
      exact one_sub_kyFanNorm_le_of_factorization_of_entropy hq.le hΩ j (hfact j hj)
        (hk₀ j hj) m n (by exact_mod_cast hn)
    · -- For `q = 1` every left marginal is a `1 × 1` matrix of trace one, so the truncation onto
      -- `k' ≥ 1` leading eigenvectors is exact and `Φ = Ω`.
      subst hq
      obtain ⟨hmps, hnorm⟩ := isOpenMPS_sequentialTruncation_leadingEigenprojection Ω hΩ k'
      refine ⟨hmps, ?_⟩
      have hk'1 : 1 ≤ k' := le_trans (by exact_mod_cast hk₀pos) hk'
      have hzero : ∀ j ∈ Finset.Ico 1 L, Real.sqrt (1 -
          (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin 1) (interval L 0 j)
            Ω).kyFanNorm k') = 0 := by
        intro j _
        refine Real.sqrt_eq_zero'.2 ?_
        have hpsd := ManyBody.regionState_posSemidef (X := fun _ ↦ Fin 1) (interval L 0 j) Ω
        have hcard := hpsd.isHermitian.kyFanNorm_card_eq_trace_re
        rw [ManyBody.trace_regionState, hΩ] at hcard
        have hc1 : Fintype.card (ManyBody.RegionConfig (fun _ ↦ Fin 1) (interval L 0 j)) ≤ k' :=
          (Fintype.card_le_one_iff_subsingleton.2 inferInstance).trans hk'1
        have := hpsd.kyFanNorm_mono hc1
        simp only [one_pow, Complex.ofReal_one, Complex.one_re] at hcard
        linarith
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero] at hnorm
      rw [le_antisymm hnorm (norm_nonneg _)]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity

/-- **Matrix product state from the entropy of the cuts, from Lemma 1 (stage theorem).** The
same bound as `isOpenMPS_norm_sub_sq_le_of_factorization_of_entropy`, with the approximate
factorization at every internal cut `j` and every length `m` in the form of the conclusion of
Lemma 1, `IsFactorizationAt Ω j m (C₁ e^{-m/ξ'})`. Hastings, arXiv:0705.2024v4, lines 246–267
and 505–557. -/
theorem isOpenMPS_norm_sub_sq_le_of_isFactorizationAt_of_entropy [NeZero q]
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1) {ξ' C₁ : ℝ} (hξ' : 0 < ξ')
    (hfact : ∀ j ∈ Finset.Ico 1 L, ∀ m : ℕ, j + m ≤ L →
      ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
        IsFactorizationAt Ω j m (C₁ * Real.exp (-(m / ξ'))) OB OL OR)
    {k₀ : ℕ}
    (hk₀ : ∀ j ∈ Finset.Ico 1 L,
      Real.exp (2 * ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 j)) / 2 ≤
        k₀)
    {k' : ℕ} (hk' : k₀ ≤ k') :
    let P : ∀ k : ℕ, LeftBlockMatrix L q k := fun k ↦
      (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q) (interval L 0 k)
        Ω).leadingEigenprojection k'
    let Φ := sequentialTruncation P (L - 1) Ω
    IsOpenMPS L q k' (fun x ↦ Φ x) ∧
      ‖Φ - Ω‖ ^ 2 ≤ ((L - 1 : ℕ) : ℝ) *
        (2 * C₁ ^ 2 * exp (2 / ξ') * ((k' : ℝ) / k₀) ^ (-1 / (ξ' * log q))) :=
  isOpenMPS_norm_sub_sq_le_of_factorization_of_entropy hΩ hξ'
    (fun j hj m hm ↦ by
      obtain ⟨OB, OL, OR, hF⟩ := hfact j hj m hm
      exact ⟨OB, OL, OR, exists_factorization_of_isFactorizationAt hF⟩)
    hk₀ hk'

end TNLean.MPS.AreaLaw.Hastings

end MPSFromEntropy

section MPSGroundState

open scoped Matrix.Norms.L2Operator

open Matrix Real

open ManyBody (IsGapped groundSpace ChainInteraction)

namespace TNLean.MPS.AreaLaw.Hastings

variable {L q R : ℕ} {J : ℝ}

/-- **Matrix product state approximation of the gapped ground state, from Lemma 1 (stage
theorem).** Let `Ω` be a unit vector on the chain
of `L` sites with local dimension `q ≥ 1`, around which Lemma 1 holds with constants `ξ' > 0`
and `C₁ ≥ 1`. With `k₀ = ⌈exp(2 S_max)/2⌉` for the area-law bound
`S_max = areaLawBound ξ' C₁ q`, for every `k' ≥ k₀` the truncation `Φ` onto the `k'` leading
eigenvectors at every cut is an open-boundary matrix product state of bond dimension at most
`k'` with
`‖Φ - Ω‖² ≤ (L - 1) 2 C₁² e^{2/ξ'} (k'/k₀)^{-1/(ξ' log q)}`.
Hastings, arXiv:0705.2024v4, lines 505–557, with the constants of the module docstring. -/
theorem isOpenMPS_norm_sub_sq_le_of_isFactorizationAt [NeZero q]
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    {ξ' C₁ : ℝ} (hξ' : 0 < ξ') (hC₁ : 1 ≤ C₁)
    (hfact : ∀ c l : ℕ, c + l ≤ L → ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      IsFactorizationAt Ω c l (C₁ * Real.exp (-(l / ξ'))) OB OL OR)
    {k' : ℕ} (hk' : ⌈Real.exp (2 * areaLawBound ξ' C₁ q) / 2⌉₊ ≤ k') :
    let k₀ := ⌈Real.exp (2 * areaLawBound ξ' C₁ q) / 2⌉₊
    let P : ∀ k : ℕ, LeftBlockMatrix L q k := fun k ↦
      (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q) (interval L 0 k)
        Ω).leadingEigenprojection k'
    let Φ := sequentialTruncation P (L - 1) Ω
    IsOpenMPS L q k' (fun x ↦ Φ x) ∧
      ‖Φ - Ω‖ ^ 2 ≤ ((L - 1 : ℕ) : ℝ) *
        (2 * C₁ ^ 2 * exp (2 / ξ') * ((k' : ℝ) / k₀) ^ (-1 / (ξ' * log q))) := by
  intro k₀ P Φ
  refine isOpenMPS_norm_sub_sq_le_of_isFactorizationAt_of_entropy hΩ hξ'
    (fun j _ m hm ↦ hfact j m hm) (fun j _ ↦ ?_) hk'
  -- The area law bounds the entropy of every initial segment by `S_max`.
  have hS := regionEntropy_prefix_le_of_factorization hΩ hξ' hC₁ hfact j
  calc Real.exp (2 * ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 j)) / 2
      ≤ Real.exp (2 * areaLawBound ξ' C₁ q) / 2 := by gcongr
    _ ≤ k₀ := Nat.le_ceil _

/-- **Adaptive MPS approximation from an entropy bound.** Each
internal cut uses its own starting rank. The final projections all
keep `n` states, and there is no threshold on `n` beyond positivity.
Project strengthening of Hastings, arXiv:0705.2024v4, lines 505–557. -/
theorem isOpenMPS_adaptive_of_entropy [NeZero q]
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1) {ξ C S : ℝ}
    (hξ : 0 < ξ) (hC : 1 ≤ C)
    (hfact : ∀ j ∈ Finset.Ico 1 L, ∀ m : ℕ, j + m ≤ L →
      ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
        IsFactorizationAt Ω j m (C * Real.exp (-(m / ξ))) OB OL OR)
    (hS : ∀ j ∈ Finset.Ico 1 L,
      ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 j) ≤ S)
    {n : ℕ} (hn : 0 < n) :
    let P : ∀ j : ℕ, LeftBlockMatrix L q j := fun j ↦
      (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q) (interval L 0 j)
        Ω).leadingEigenprojection n
    let Φ := sequentialTruncation P (L - 1) Ω
    IsOpenMPS L q n (fun x ↦ Φ x) ∧
      ‖Φ - Ω‖ ^ 2 ≤ ((L - 1 : ℕ) : ℝ) * schmidtTailBound ξ C q S n := by
  intro P Φ
  refine ⟨(isOpenMPS_sequentialTruncation_leadingEigenprojection Ω hΩ n).1, ?_⟩
  refine (norm_sequentialTruncation_leadingEigenprojection_sub_sq_le Ω hΩ n).trans ?_
  rw [← Nat.card_Ico, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun j hj ↦
    (one_sub_kyFanNorm_le_adaptive hΩ j hξ hC (hfact j hj) hn).trans
      (schmidtTailBound_mono hξ.le (hS j hj))

/-- **Gapped MPS approximation at any slower rate.** The length `κξ`
uses prefactor `C^(6/κ)`, including the endpoint `κ=6`. -/
theorem isOpenMPS_norm_sub_sq_le_of_isGapped {L q R : ℕ} [NeZero q] {J E₀ ΔE : ℝ}
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian)
    (hb : h.HasRangeBudget J) (hΔ : 0 < ΔE)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped h.hamiltonian E₀ ΔE)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω})
    {κ : ℝ} (hκ : 6 ≤ κ) {n : ℕ} (hn : 0 < n) :
    let τ := κ * lemmaOneLength R J ΔE
    let C := lemmaOneConst R J ΔE ^ (6 / κ)
    let P : ∀ j : ℕ, LeftBlockMatrix L q j := fun j ↦
      (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q) (interval L 0 j)
        Ω).leadingEigenprojection n
    let Φ := sequentialTruncation P (L - 1) Ω
    IsOpenMPS L q n (fun x ↦ Φ x) ∧
      ‖Φ - Ω‖ ^ 2 ≤ ((L - 1 : ℕ) : ℝ) *
        schmidtTailBound τ C q (areaLawBound τ C q) n := by
  intro τ C
  have hk : 0 < κ := by linarith
  have ht : 0 < τ := mul_pos hk (lemmaOneLength_pos _ _ _)
  have hc : 1 ≤ C := one_le_rpow (one_le_lemmaOneConst _ _ _) (by positivity)
  have hf := exists_projectorFactorization_pow h hh hb hΔ hΩ hgap hspan hκ
  exact isOpenMPS_adaptive_of_entropy hΩ ht hc (fun j _ m _ ↦ hf j m)
    (fun j _ ↦ regionEntropy_prefix_le_of_factorization hΩ ht hc (fun c l _ ↦ hf c l) j) hn

/-- **Gapped MPS approximation at the physical endpoint.** At every
positive bond dimension `n` the actual leading spectral truncation has
squared error at most `3(L−1)C² (exp(S)/(n τ log q))^(1/(τ log q))`.
Project strengthening of Hastings, arXiv:0705.2024v4, lines 505–557. -/
theorem isOpenMPS_norm_sub_sq_le_of_isGapped_endpoint {L q R : ℕ} [NeZero q] {J E₀ ΔE : ℝ}
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian)
    (hb : h.HasRangeBudget J) (hΔ : 0 < ΔE)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped h.hamiltonian E₀ ΔE)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω})
    {n : ℕ} (hn : 0 < n) :
    let τ := 6 * lemmaOneLength R J ΔE
    let C := lemmaOneConst R J ΔE
    let S := areaLawBound τ C q
    let P : ∀ j : ℕ, LeftBlockMatrix L q j := fun j ↦
      (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q) (interval L 0 j)
        Ω).leadingEigenprojection n
    let Φ := sequentialTruncation P (L - 1) Ω
    IsOpenMPS L q n (fun x ↦ Φ x) ∧
      ‖Φ - Ω‖ ^ 2 ≤ ((L - 1 : ℕ) : ℝ) *
        (3 * C ^ 2 * (exp (schmidtLogScale τ q S) / n) ^ schmidtExponent τ q) := by
  intro τ C S P Φ
  have ht : 21 ≤ τ := by unfold τ; linarith only [eight_le_lemmaOneLength R J ΔE]
  have hτ : 0 < τ := by linarith
  have ha := isOpenMPS_adaptive_of_entropy hΩ hτ (one_le_lemmaOneConst R J ΔE)
    (fun j _ m _ ↦ exists_projectorFactorization_endpoint h hh hb hΔ hΩ hgap hspan j m)
    (fun j _ ↦ regionEntropy_prefix_le_of_isGapped h hh hb hΔ hΩ hgap hspan j) hn
  exact ⟨ha.1, ha.2.trans (mul_le_mul_of_nonneg_left (schmidtTailBound_le_rpow ht q hn)
    (Nat.cast_nonneg _))⟩

end TNLean.MPS.AreaLaw.Hastings

end MPSGroundState
