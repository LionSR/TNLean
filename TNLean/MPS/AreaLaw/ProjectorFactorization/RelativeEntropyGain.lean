/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Entropy.Renyi.SchmidtRankMixture
public import TNLean.MPS.AreaLaw.ProjectorFactorization.CutProductState
public import TNLean.MPS.AreaLaw.ProjectorFactorization.LemmaOneConstant
import TNLean.MPS.AreaLaw.ProjectorFactorization.IntervalMutualInformation
import TNLean.MPS.AreaLaw.ProjectorFactorization.CutProductExpectation
public import TNLean.MPS.AreaLaw.ProjectorFactorization.LogarithmicGain
import TNLean.MPS.AreaLaw.ProjectorFactorization.SquaredExpectation
import QICLean.ManyBody.Entropy.RegionEntropyInequalities
import TNLean.MPS.AreaLaw.ProjectorFactorization.SchmidtTail.ChainBootstrap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Complex.ExponentialBounds
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Norm.ApproximateProjector
import QICLean.Analysis.Projection.MatrixStarProjection
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.ManyBody.Entropy.RegionEntropy

/-!
# Relative entropy from a quadratic test

We strengthen Hastings' eq. `relent` (arXiv:0705.2024v4, lines 234–242,
413–503). The product of the two marginals has a small expectation of
`O_Bᴴ O_B`. Keeping its dependence on the factorization error quadratic
gives a continuous family of gains. For `r ≤ 2l`, entropy at the cut at
least `r log q + F` gives a gain of `r/ξ' - 2 log C₁ - 4`. Taking `r = 2l`
doubles the coefficient in the entropy iteration.

The scalar implication from eq. `LU` is also retained, with a
smaller numerical constant. See `docs/paper-gaps/hastings07_relent_constants.tex`.
-/

@[expose] public section

open ManyBody (ChainInteraction IsGapped groundSpace interval mem_interval)
open Matrix Real
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace TNLean.MPS.AreaLaw.Hastings

/-- Numerical cost for the quadratic estimate and the scalar implication
in Hastings, arXiv:0705.2024v4, lines 201–204, 238–242, and 500. -/
noncomputable def relentConst : ℝ := 4

/-- `ln y ≤ 5` for `0 < y ≤ 136`, since `136 < e⁵`. -/
private theorem log_le_five_of_le {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 136) : Real.log y ≤ 5 := by
  rw [Real.log_le_iff_le_exp hy0]
  have h := Real.exp_one_gt_d9
  have : (136 : ℝ) ≤ Real.exp 5 := by
    have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7182818283) h.le 5]
  linarith

/-- **From eq. `LU` to eq. `relent`.** Hastings, arXiv:0705.2024v4, lines 470–503. Write
`ε = C₁ e^{-l/ξ'}` and let `Δ ≥ 0` be the mutual information
`S(ρ_{j-l+1,j}) + S(ρ_{j+1,j+l}) - S(ρ_{j-l+1,j+l})`. Suppose that whenever `ε ≤ 1/68` there is
`x > 0` with `x ≤ 36 ε` (the bound that eq. `xbd` gives) such that eq. `LU` holds:
`(1 - 2ε) ln ((1 - 2ε)/x) + 2ε ln (2ε/(1 - x)) ≤ Δ`. Then
`(1 - 2ε) l/ξ' - ln C₁ - C₂ ≤ Δ` with `C₂ = 5`, which is eq. `relent`.

For a small error use the binary entropy bound `log 2`. When the
error is large, the right-hand side follows from `Δ ≥ 0`. -/
theorem le_of_lindbladUhlmann {Δ l ξ' C₁ : ℝ} (hξ' : 0 < ξ') (hl : 0 ≤ l) (hC₁ : 1 < 2 * C₁)
    (hΔ : 0 ≤ Δ)
    (hLU : C₁ * Real.exp (-(l / ξ')) ≤ 1 / 68 → ∃ x : ℝ, 0 < x ∧
      x ≤ 36 * (C₁ * Real.exp (-(l / ξ'))) ∧
      (1 - 2 * (C₁ * Real.exp (-(l / ξ')))) *
          Real.log ((1 - 2 * (C₁ * Real.exp (-(l / ξ')))) / x) +
        2 * (C₁ * Real.exp (-(l / ξ'))) *
          Real.log (2 * (C₁ * Real.exp (-(l / ξ'))) / (1 - x)) ≤ Δ) :
    (1 - 2 * (C₁ * Real.exp (-(l / ξ')))) * (l / ξ') - Real.log C₁ - 5 ≤ Δ := by
  set ε := C₁ * Real.exp (-(l / ξ')) with hεdef
  have hC₀ : 0 < C₁ := by linarith only [hC₁]
  have hε0 : 0 < ε := mul_pos hC₀ (Real.exp_pos _)
  have hlogε : Real.log ε = Real.log C₁ - l / ξ' := by
    rw [hεdef, Real.log_mul hC₀.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hlogC : -1 < Real.log C₁ := by
    have h2 : Real.log (1 / 2) < Real.log C₁ := Real.log_lt_log (by norm_num) (by
        linarith only [hC₁])
    have : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    linarith only [Real.log_two_lt_d9, h2, this]
  have ht : 0 ≤ l / ξ' := div_nonneg hl hξ'.le
  rcases le_or_gt ε (1 / 68) with hsmall | hbig
  · obtain ⟨x, hx0, hx, hΔx⟩ := hLU hsmall
    have hx1 : x < 1 := by linarith only [hsmall, hx]
    have hbin := binaryRelativeEntropy_ge_log
      (by linarith : 1 / 2 ≤ 1 - 2 * ε) (by linarith) hx0 hx1
    rw [binaryRelativeEntropy, show 1 - (1 - 2 * ε) = 2 * ε by ring] at hbin
    have h₁ := log_le_log hx0 hx
    rw [log_mul (by norm_num) hε0.ne', hlogε] at h₁
    have h₂ := log_le_log (by norm_num : (0 : ℝ) < 36) (by norm_num : (36 : ℝ) ≤ 2 ^ 6)
    rw [log_pow] at h₂
    push_cast at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ 1 - 2 * ε)
    have h₄ := mul_nonneg hε0.le (log_nonneg (by norm_num : (1 : ℝ) ≤ 36))
    have h₅ := mul_le_mul_of_nonneg_left hlogC.le hε0.le
    linarith only [hbin, hΔx, h₂, h₃, h₄, h₅, Real.log_two_lt_d9, hsmall]
  · rcases lt_or_ge ε (1 / 2) with hmid | hlarge
    · have h₁ := log_le_five_of_le (by positivity : 0 < 1 / ε)
        (by rw [div_le_iff₀ hε0]; linarith)
      rw [one_div, log_inv, hlogε] at h₁
      linarith only [hΔ, mul_le_mul_of_nonneg_left h₁
        (by linarith : 0 ≤ 1 - 2 * ε), mul_le_mul_of_nonneg_left hlogC.le hε0.le, hε0]
    · nlinarith only [hΔ, hlogC, ht, hlarge]

variable {L q : ℕ}

/-- **A quadratic overlap test across a cut.** With error `t` and
overlap at most `t²`, mutual information is at least `-2 log t - 4`.
The boundary contraction need not be Hermitian.
Project strengthening of Hastings, arXiv:0705.2024v4, lines 427–503. -/
theorem relent_of_projectorFactorization
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1) {c l : ℕ}
    {t : ℝ} (ht : 0 < t) {OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hf : IsFactorizationAt Ω c l t OB OL OR)
    (hP : (cutProductState L q c Ω *
        vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))).trace.re ≤ t ^ 2) :
    -(2 * log t) - relentConst ≤
      ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L (c - l) c) +
      ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L c (c + l)) -
      ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L (c - l) (c + l)) := by
  obtain ⟨hOL, hOR, hcomm, hOB1, hSB, hSL, hSR, hprod⟩ := hf
  set A := interval L (c - l) c
  set B := interval L c (c + l)
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun i hi hj ↦ by
    simp only [A, B, mem_interval] at hi hj; omega
  have hU : A ∪ B = interval L (c - l) (c + l) := by
    ext i; simp only [A, B, Finset.mem_union, mem_interval]; omega
  have hΔ : 0 ≤ ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω A +
      ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω B -
      ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L (c - l) (c + l)) := by
    rw [← hU]
    linarith only [ManyBody.regionEntropy_union_le _ Ω hΩ _ _ hAB, hΩ, hAB]
  refine log_gain_of_quadratic_test ht hΔ fun hsmall ↦ ?_
  -- the projection `Z = O_L O_R` and the effect `E = O_Bᴴ O_B`
  have hZ : IsStarProjection (OL * OR) :=
    ⟨hOL.isIdempotentElem.mul_of_commute hcomm hOR.isIdempotentElem, by
      rw [IsSelfAdjoint, star_mul, hOL.isSelfAdjoint.star_eq, hOR.isSelfAdjoint.star_eq]
      exact hcomm.eq.symm⟩
  have hprodZ : ‖OB * (OL * OR) - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))‖ ≤ t := by
    rwa [← Matrix.mul_assoc]
  have hE : (OBᴴ * OB).PosSemidef := posSemidef_conjTranspose_mul_self OB
  have hEn : ‖OBᴴ * OB‖ ≤ 1 := by
    rw [← star_eq_conjTranspose, CStarRing.norm_star_mul_self]
    nlinarith only [norm_nonneg OB, hOB1]
  have hE1 : (1 - OBᴴ * OB).PosSemidef :=
    Matrix.le_iff.mp ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hE.nonneg).mp hEn)
  have hSBh : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) OBᴴ
      (interval L (c - l) (c + l)) :=
    star_mem (show OB ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
      (interval L (c - l) (c + l)) from hSB)
  have hEsupp : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (OBᴴ * OB) (A ∪ B) :=
    by rw [hU]; exact hSBh.mul hSB
  -- the expectation of `E` in `Ω`
  have ha : (1 - 2 * t) ^ 2 ≤ (⟪Ω, toEuclideanLin (OBᴴ * OB) Ω⟫_ℂ).re :=
    sq_one_sub_two_mul_le_re_inner_conjTranspose_mul hΩ hZ hOB1
        (by linarith only [hsmall, ht]) hprodZ
  have ha1 : (⟪Ω, toEuclideanLin (OBᴴ * OB) Ω⟫_ℂ).re ≤ 1 := by
    have h := re_inner_le_norm (𝕜 := ℂ) Ω
      (toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) (OBᴴ * OB) Ω)
    have h' := Matrix.norm_toEuclideanCLM_le_of_norm_le_one hEn Ω
    rw [hΩ] at h h'
    exact h.trans (by linarith only [h'])
  have ha₀ : 1 - 4 * t ≤ (⟪Ω, toEuclideanLin (OBᴴ * OB) Ω⟫_ℂ).re := by
    nlinarith only [ha, sq_nonneg t]
  have hx₀ : 0 < (cutProductState L q c Ω * (OBᴴ * OB)).trace.re :=
    re_trace_cutProductState_mul_pos hΩ hE hEsupp (by linarith only [hsmall, ha₀])
  have hy := one_sub_two_mul_sq_le_re_trace_cutProductState_mul hΩ hOL hOR hSL hSR hprod
  have he := (cutProductState_posSemidef c Ω).re_trace_boundary_effect_le
    (trace_cutProductState c hΩ) hOB1 hZ (isStarProjection_vecMulVec_of_norm_eq_one hΩ) hprodZ
  have hx : (cutProductState L q c Ω * (OBᴴ * OB)).trace.re ≤ 12 * t ^ 2 := by
    linarith only [he, hP, hy]
  exact (binaryRelativeEntropy_le_of_le_of_le hx₀ hx (by nlinarith only [ht, hsmall])
    (by nlinarith only [ht, hsmall]) ha ha1).trans
      (binaryRelativeEntropy_le_intervalMutualInformation c l hΩ hE hE1 hEsupp)

/-- High entropy at a cut bounds the overlap with the product of the
marginals. The parameter `r` is a real number of sites and can be chosen
independently of the width of the later test.
Hastings, arXiv:0705.2024v4, lines 480–488, with a variable threshold. -/
theorem cutProduct_overlap_le_of_le_entropy (hq : 2 ≤ q)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1) {c : ℕ}
    {ξ C : ℝ} (hξ : 0 < ξ) (hC : 1 ≤ C)
    (hfact : ∀ m : ℕ, c + m ≤ L → ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      IsFactorizationAt Ω c m (C * exp (-(m / ξ))) OB OL OR)
    {r : ℝ} (hS : r * log q + Entropy.tailEntropyRemainder ξ q ≤
      ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 c)) :
    (cutProductState L q c Ω * vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))).trace.re ≤
      (C * exp (-(r / 2 / ξ))) ^ 2 := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨n, w, ψ, hw, hrank, hnorm, htr⟩ := exists_cutProductState_decomposition c hΩ
  rw [trace_cutProductState_mul_vecMulVec_eq_sum htr, Complex.ofReal_re]
  set P := ∑ i, w i * ‖⟪ψ i, Ω⟫_ℂ‖ ^ 2 with hPdef
  by_contra! hlt
  have hP : 0 < P := lt_trans (by positivity) hlt
  have hboot := entropy_le_of_overlap_schmidtRank_mixture_of_isFactorizationAt hΩ c hξ hC
    hfact le_rfl w ψ hw hrank hnorm hP hPdef.symm
  simp only [Nat.cast_one, log_one, zero_add] at hboot
  have hlog : log (C ^ 2 / P) < r / ξ := by
    rw [log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hP]
    calc
      C ^ 2 = exp (r / ξ) * ((C * exp (-(r / 2 / ξ))) ^ 2) := by
        rw [mul_pow, ← exp_natCast_mul]
        push_cast
        rw [show 2 * -(r / 2 / ξ) = -(r / ξ) by ring, exp_neg]
        field_simp
      _ < _ := mul_lt_mul_of_pos_left hlt (exp_pos _)
  have hlt' := mul_lt_mul_of_pos_left hlog hξ
  rw [mul_div_cancel₀ _ hξ.ne'] at hlt'
  have hq' : 0 < log q := log_pos (by exact_mod_cast hq)
  linarith only [hS, hboot, mul_lt_mul_of_pos_right hlt' hq']

/-- **Entropy gain at all scales.** An entropy budget of `r log q + F`
gives gain `r/ξ - 2 log C - 4` for every `r ≤ 2l`, including the full
width of the two intervals. Project strengthening of Hastings,
arXiv:0705.2024v4, eq. `relent`, lines 234–242 and 478–503. -/
theorem relent_of_projectorFactorization_of_le_entropy (hq : 2 ≤ q)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1) {c l : ℕ} (hcl : c + l ≤ L)
    {ξ C : ℝ} (hξ : 0 < ξ) (hC : 1 ≤ C)
    (hfact : ∀ m : ℕ, c + m ≤ L → ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      IsFactorizationAt Ω c m (C * exp (-(m / ξ))) OB OL OR)
    {r : ℝ} (hr : r ≤ 2 * l)
    (hS : r * log q + Entropy.tailEntropyRemainder ξ q ≤
      ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 c)) :
    ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L (c - l) (c + l)) ≤
      ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L (c - l) c) +
        ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L c (c + l)) -
        r / ξ + (2 * log C + relentConst) := by
  obtain ⟨OB, OL, OR, hf⟩ := hfact l hcl
  have hP := cutProduct_overlap_le_of_le_entropy hq hΩ hξ hC hfact hS
  have he : C * exp (-(l / ξ)) ≤ C * exp (-(r / 2 / ξ)) := by
    have : r / 2 ≤ l := by linarith
    gcongr
  have h := relent_of_projectorFactorization hΩ (by positivity) (hf.mono he) hP
  rw [log_mul (by positivity) (by positivity), log_exp, show r / 2 / ξ = r / ξ / 2 by ring] at h
  linarith only [h]

/-- **Mutual information around an arbitrary cut in a gapped chain.**
The gain grows linearly in the combined interval width until it reaches
the entropy budget at the cut. No window assumption is needed.
Project strengthening of Hastings, arXiv:0705.2024v4, lines 234–242. -/
theorem relent_of_isGapped {L q R : ℕ} [NeZero q] {J E₀ ΔE : ℝ}
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian)
    (hb : h.HasRangeBudget J) (hΔ : 0 < ΔE)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped h.hamiltonian E₀ ΔE)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω}) (hq : 2 ≤ q)
    (c l : ℕ) (hcl : c + l ≤ L) :
    let ξ := 6 * lemmaOneLength R J ΔE
    let S := ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 c)
    let r := min (2 * (l : ℝ)) ((S - Entropy.tailEntropyRemainder ξ q) / log q)
    ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L (c - l) (c + l)) ≤
      ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L (c - l) c) +
        ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L c (c + l)) -
        r / ξ + (2 * log (lemmaOneConst R J ΔE) + relentConst) := by
  intro ξ S r
  have hξ : 0 < ξ := mul_pos (by norm_num) (lemmaOneLength_pos _ _ _)
  refine relent_of_projectorFactorization_of_le_entropy hq hΩ hcl hξ
    (one_le_lemmaOneConst R J ΔE)
    (fun m _ ↦ exists_projectorFactorization_endpoint h hh hb hΔ hΩ hgap hspan c m)
    (min_le_left _ _) ?_
  have hq' : 0 < log q := log_pos (by exact_mod_cast hq)
  exact le_sub_iff_add_le.mp ((le_div_iff₀ hq').mp (min_le_right _ _))

end TNLean.MPS.AreaLaw.Hastings
