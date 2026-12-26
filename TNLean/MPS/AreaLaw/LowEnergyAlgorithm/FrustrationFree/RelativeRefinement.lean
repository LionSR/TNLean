/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.FullIntervalFilterTrimming
import QICLean.Channel.Schmidt.ProductOverlapBootstrap
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.RelativeTrimming
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.FrustrationFree.DetectabilityRefinement

/-!
# Refining one vector with a trimming radius that follows the error

Let `Γ` be a unit vector, and let `K` fix `Γ`, preserve inner products with it, and satisfy
`‖K x‖² ≤ κ ‖x‖²` on its orthogonal complement. For a vector `y` with `⟪Γ, y⟫ ≠ 0` write
`‖y‖² = (1 + R) |⟪Γ, y⟫|²`. One application of `K` replaces `R` by `κ R`. A trimming whose radius is
proportional to `√(κ R)` multiplies the new value by at most `1 + 16 c`, where `c` is the constant
of proportionality, and the Schmidt ranks of the result are bounded independently of `R`. The
refinement of a line of vectors therefore reaches every accuracy at a fixed bond dimension, as long
as `Γ` itself has an approximation of small bond dimension at that accuracy.

In ALVV, arXiv:1602.08828v2, Theorem `t:unique` (lines 1829–1855), the trimming radius is fixed and
the bond dimension grows like the inverse square of the accuracy.

## Main results

* `TNLean.MPS.AreaLaw.IsLineWithExcitationRatio`: a line whose vectors have excitation ratio at
  most `R`.
* `TNLean.MPS.AreaLaw.IsLineWithExcitationRatio.fullIntervalFilterTrimStep`: one round.
* `TNLean.MPS.AreaLaw.IsLineWithExcitationRatio.one_sub_le_norm_inner`: the overlap of a unit vector
  of the line with `Γ`.

Source: ALVV, arXiv:1602.08828v2, Lemma `lem:trimming` (lines 660–697), Figure `fig:algo1`
(lines 1634–1643) and Theorem `t:unique` (lines 1829–1855).
-/

@[expose] public section

open ManyBody (interval)
open Matrix
open scoped InnerProductSpace

namespace TNLean.MPS.AreaLaw

variable {L q : ℕ}

/-- The space `S` is a line, and its vectors `y` satisfy `‖y‖² ≤ (1 + R) |⟪Γ, y⟫|²` with
`⟪Γ, y⟫ ≠ 0` for `y ≠ 0`. For a unit vector `Γ` the ratio `R` bounds the squared norm of the part of
`y` orthogonal to `Γ` relative to the squared norm of the part along `Γ`. -/
def IsLineWithExcitationRatio (Γ : EuclideanSpace ℂ (Fin L → Fin q)) (R : ℝ)
    (S : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) : Prop :=
  Module.finrank ℂ S = 1 ∧ ∃ y ∈ nativeFullIntervalSpace L q S,
    0 < ‖⟪Γ, y⟫_ℂ‖ ∧ ‖y‖ ^ 2 ≤ (1 + R) * ‖⟪Γ, y⟫_ℂ‖ ^ 2

variable {Γ : EuclideanSpace ℂ (Fin L → Fin q)} {R R' : ℝ}
  {S : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))}

theorem IsLineWithExcitationRatio.mono (h : IsLineWithExcitationRatio Γ R S) (hR : R ≤ R') :
    IsLineWithExcitationRatio Γ R' S := by
  obtain ⟨h1, y, hy, hy0, hyR⟩ := h
  exact ⟨h1, y, hy, hy0, hyR.trans (by gcongr)⟩

/-- The bound on one vector of a line holds for every vector of the line. -/
theorem IsLineWithExcitationRatio.norm_sq_le (h : IsLineWithExcitationRatio Γ R S)
    {x : EuclideanSpace ℂ (Fin L → Fin q)} (hx : x ∈ nativeFullIntervalSpace L q S) :
    ‖x‖ ^ 2 ≤ (1 + R) * ‖⟪Γ, x⟫_ℂ‖ ^ 2 := by
  obtain ⟨h1, y, hy, hy0, hyR⟩ := h
  have hdim : Module.finrank ℂ (nativeFullIntervalSpace L q S) = 1 := by
    rw [← h1]; exact LinearEquiv.finrank_map_eq (fullIntervalEquiv L q).toLinearEquiv S
  have hy1 : (⟨y, hy⟩ : nativeFullIntervalSpace L q S) ≠ 0 := by
    intro h0
    have h2 : y = 0 := congrArg Subtype.val h0
    rw [h2, inner_zero_right, norm_zero] at hy0
    exact lt_irrefl _ hy0
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hy1).mp hdim ⟨x, hx⟩
  have hc' : x = c • y := (congrArg Subtype.val hc).symm
  rw [hc', inner_smul_right, norm_smul, norm_mul, mul_pow, mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left hyR (sq_nonneg ‖c‖)]

/-- A unit vector of a line of excitation ratio `R` overlaps with `Γ` to at least `1 - R`. -/
theorem IsLineWithExcitationRatio.one_sub_le_norm_inner (h : IsLineWithExcitationRatio Γ R S)
    (hΓ : ‖Γ‖ = 1) (hR : 0 ≤ R) {z : EuclideanSpace ℂ (Fin L → Fin q)}
    (hz : z ∈ nativeFullIntervalSpace L q S) (hz1 : ‖z‖ = 1) : 1 - R ≤ ‖⟪z, Γ⟫_ℂ‖ := by
  have h1 := h.norm_sq_le hz
  rw [hz1, one_pow, norm_inner_symm] at h1
  have h2 : ‖⟪z, Γ⟫_ℂ‖ ≤ 1 := by simpa [hz1, hΓ] using norm_inner_le_norm (𝕜 := ℂ) z Γ
  have h3 : ‖⟪z, Γ⟫_ℂ‖ ^ 2 ≤ ‖⟪z, Γ⟫_ℂ‖ := pow_le_of_le_one (norm_nonneg _) h2 two_ne_zero
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith only [hR] : 0 ≤ 1 + R)
  nlinarith only [h1, h4, hR, sq_nonneg R]

/-- **Trimming a line at a radius proportional to its distance from `Γ`.** Let the line `V` have
excitation ratio at most `σ²`, let `t` lie within `τ` of `Γ` and have Schmidt rank at most `r`
across every cut, and let `c ≤ 1 / 64`. If `τ ≤ c σ` and `ξ √((L - 1) r) ≤ c σ`, then the line
trimmed at the radius `ξ` has excitation ratio at most `(1 + 16 c) σ²`. If moreover `2 σ² ≤ N ξ²`,
its vectors have Schmidt rank at most `r + N` across every cut. Auxiliary to ALVV,
arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855. -/
theorem IsLineWithExcitationRatio.intervalTrimSubspace (hΓ : ‖Γ‖ = 1) {σ τ ξ c N : ℝ} {r B : ℕ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hξ : 0 < ξ) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 64)
    {t : EuclideanSpace ℂ (interval L 0 L → Fin q)}
    (ht : ‖(fullIntervalEquiv L q).symm Γ - t‖ ≤ τ)
    (htr : ∀ j < L - 1, schmidtRank (WithLp.ofLp (ManyBody.cutVector (X := fun _ ↦ Fin q)
      (intervalTrimCut L 0 L j) t)) ≤ r)
    (hτ : τ ≤ c * σ) (hloss : ξ * √(((L - 1 : ℕ) : ℝ) * r) ≤ c * σ)
    (hN : 2 * σ ^ 2 ≤ ξ ^ 2 * N) (hB : r + N ≤ B)
    {s : ℕ} {V : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))}
    (hV : IsLineWithExcitationRatio Γ (σ ^ 2) V) (b : OrthonormalBasis (Fin s) ℂ V) :
    let V' := TNLean.MPS.AreaLaw.intervalTrimSubspace L q 0 L ξ (fun i ↦ (b i : _))
    IsLineWithExcitationRatio Γ ((1 + 16 * c) * σ ^ 2) V' ∧
      IsIntervalSpanWithRankBound L q 0 L 1 (1 / √B) V' := by
  obtain rfl : s = 1 := by
    rw [← hV.1, Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]
  intro V'
  set e := fullIntervalEquiv L q
  set Γ₀ := e.symm Γ
  set x : EuclideanSpace ℂ (interval L 0 L → Fin q) := Subtype.val (b 0)
  set P := Matrix.toEuclideanLin
    (Entropy.trimProj (n := fun _ : interval L 0 L ↦ q) (intervalTrimCut L 0 L) ξ
      (fun i ↦ (b i : EuclideanSpace ℂ (interval L 0 L → Fin q))) (L - 0 - 1))
  have hV' : V' = ℂ ∙ P x := by
    change Submodule.span ℂ (Set.range fun i : Fin 1 ↦ P (b i)) = _
    rw [Set.range_unique]; rfl
  have hinner (z : EuclideanSpace ℂ (interval L 0 L → Fin q)) : ⟪Γ, e z⟫_ℂ = ⟪Γ₀, z⟫_ℂ := by
    rw [← e.inner_map_map Γ₀ z, e.apply_symm_apply]
  have hΓ₀ : ‖Γ₀‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hΓ]
  have hx1 : ‖x‖ = 1 := (Submodule.norm_coe _).trans (b.norm_eq_one 0)
  set a := ⟪Γ₀, x⟫_ℂ
  have hxratio : ‖x‖ ^ 2 ≤ (1 + σ ^ 2) * ‖a‖ ^ 2 := by
    have h := hV.norm_sq_le (x := e x) ⟨x, (b 0).property, rfl⟩
    rwa [hinner, LinearIsometryEquiv.norm_map] at h
  have hA : 0 < ‖a‖ := by
    refine (norm_nonneg a).lt_of_ne' fun h ↦ ?_
    rw [h, hx1] at hxratio; norm_num at hxratio
  have hA1 : ‖a‖ ≤ 1 := by simpa [hx1, hΓ₀] using norm_inner_le_norm (𝕜 := ℂ) Γ₀ x
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans ht
  -- the projection `P` and its complement
  obtain ⟨hPh, hPi⟩ := Entropy.trimProj_isHermitian_and_idem
    (n := fun _ : interval L 0 L ↦ q) (intervalTrimCut_mono L 0 L) hξ
    (fun i ↦ (b i : EuclideanSpace ℂ (interval L 0 L → Fin q))) (L - 0 - 1)
  have hPsymm (y z : EuclideanSpace ℂ (interval L 0 L → Fin q)) : ⟪P y, z⟫_ℂ = ⟪y, P z⟫_ℂ :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hPh y z
  have hPP (z : EuclideanSpace ℂ (interval L 0 L → Fin q)) : P (P z) = P z := by
    change (P ∘ₗ P) z = P z
    rw [← Matrix.toLpLin_mul_same, hPi]
  have hpy (z : EuclideanSpace ℂ (interval L 0 L → Fin q)) :
      ‖z‖ ^ 2 = ‖P z‖ ^ 2 + ‖z - P z‖ ^ 2 := by
    have h : ⟪P z, z - P z⟫_ℂ = 0 := by
      rw [hPsymm, map_sub, hPP, sub_self, inner_zero_right]
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
    rw [add_sub_cancel] at h1
    simpa only [sq] using h1
  have hcontr (z : EuclideanSpace ℂ (interval L 0 L → Fin q)) : ‖z - P z‖ ≤ ‖z‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
      (by rw [hpy z]; exact le_add_of_nonneg_left (sq_nonneg _))
  -- the part `f` of `x` orthogonal to `Γ`
  set f := x - a • Γ₀
  have hf : ‖f‖ ≤ σ * ‖a‖ := by
    have hΓΓ : ⟪Γ₀, Γ₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΓ₀]; norm_num
    have h : ⟪a • Γ₀, f⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_sub_right, inner_smul_right, hΓΓ, mul_one, sub_self, mul_zero]
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
    rw [add_sub_cancel, norm_smul, hΓ₀, mul_one] at h1
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow]
    linarith only [h1, hxratio]
  have hxt : x - a • t = f + a • (Γ₀ - t) := by simp only [f, smul_sub]; abel
  have hT : ‖a‖ * ‖t - P t‖ ≤ ‖x - P x‖ + σ * ‖a‖ + τ * ‖a‖ := by
    have h1 : a • (t - P t) = (x - P x) - ((f + a • (Γ₀ - t)) - P (f + a • (Γ₀ - t))) := by
      rw [← hxt, map_sub, map_smul, smul_sub]; abel
    rw [← norm_smul, h1]
    refine (norm_sub_le _ _).trans ?_
    have h2 := (hcontr (f + a • (Γ₀ - t))).trans (norm_add_le _ _)
    rw [norm_smul] at h2
    have h3 := mul_le_mul_of_nonneg_left ht (norm_nonneg a)
    linarith only [h2, h3, hf]
  have hcut : L - 0 - 1 = L - 1 := by omega
  have hpair := Entropy.norm_inner_sub_trimmed_le (n := fun _ : interval L 0 L ↦ q)
    (intervalTrimCut_mono L 0 L) hξ b t (m := L - 0 - 1) (r := r)
    (fun j hj ↦ htr j (by omega))
  have hover : ‖a‖ - (ξ * √(((L - 1 : ℕ) : ℝ) * r) * ‖x‖ * ‖t - P t‖ + τ * ‖x - P x‖) ≤
      ‖⟪Γ₀, P x⟫_ℂ‖ := by
    have h1 : a = ⟪Γ₀, P x⟫_ℂ + (⟪t, x - P x⟫_ℂ + ⟪Γ₀ - t, x - P x⟫_ℂ) := by
      rw [← inner_add_left, add_sub_cancel, ← inner_add_right, add_sub_cancel]
    have h2 : ‖⟪t, x - P x⟫_ℂ‖ ≤ ξ * √(((L - 1 : ℕ) : ℝ) * r) * ‖t - P t‖ := by
      rw [norm_inner_symm]; rw [hcut] at hpair; simpa only [P, hcut] using hpair
    have h3 : ‖⟪Γ₀ - t, x - P x⟫_ℂ‖ ≤ τ * ‖x - P x‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    have h4 := (norm_add_le ⟪Γ₀, P x⟫_ℂ _).trans
      (add_le_add le_rfl (norm_add_le ⟪t, x - P x⟫_ℂ ⟪Γ₀ - t, x - P x⟫_ℂ))
    rw [← h1] at h4
    rw [hx1, mul_one]
    linarith only [h2, h3, h4]
  obtain ⟨hpos, hratio⟩ := excitation_ratio_le_of_relative_loss (X' := ‖P x‖) hA (norm_nonneg x)
    (norm_nonneg (x - P x)) (norm_nonneg (t - P t)) hσ0 hσ1 hc0 hc hloss hτ hxratio
    (by linarith only [hpy x]) hT hover
  have hPx : P x ≠ 0 := by
    intro h; rw [h, inner_zero_right, norm_zero] at hpos; exact lt_irrefl _ hpos
  refine ⟨⟨by rw [hV', finrank_span_singleton hPx], e (P x),
    ⟨P x, by rw [hV']; exact Submodule.mem_span_singleton_self _, rfl⟩, ?_, ?_⟩, ?_⟩
  · rwa [hinner]
  · rwa [hinner, LinearIsometryEquiv.norm_map]
  · refine ⟨1, le_rfl, fun _ ↦ P x, by rw [hV', Set.range_const], fun j hj _ ↦ ?_⟩
    have hrank := Entropy.schmidtRank_cutVector_trimmed_le_add (n := fun _ : interval L 0 L ↦ q)
      (intervalTrimCut_mono L 0 L) hξ b (a • t) hj (r := r)
      ((schmidtRank_smul_eq_of_ne_zero a (norm_pos_iff.mp hA) (WithLp.ofLp (ManyBody.cutVector
        (X := fun _ ↦ Fin q) (intervalTrimCut L 0 L j) t))).le.trans (htr j (by omega)))
    have hdist : ‖x - a • t‖ ^ 2 ≤ 2 * σ ^ 2 := by
      have h1 : ‖x - a • t‖ ≤ 65 / 64 * σ := by
        rw [hxt]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul]
        have h2 : ‖a‖ * ‖Γ₀ - t‖ ≤ 1 * (1 / 64 * σ) := by
          gcongr
          exact ht.trans (hτ.trans (mul_le_mul_of_nonneg_right hc hσ0))
        have h3 := mul_le_mul_of_nonneg_left hA1 hσ0
        linarith only [h2, h3, hf]
      calc ‖x - a • t‖ ^ 2 ≤ (65 / 64 * σ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ _ := by nlinarith only [sq_nonneg σ]
    have hξ2 : 0 < ξ ^ 2 := by positivity
    have hrB : (schmidtRank (WithLp.ofLp (ManyBody.cutVector (X := fun _ ↦ Fin q)
        (intervalTrimCut L 0 L j) (P x))) : ℝ) ≤ B := by
      refine le_trans (le_of_mul_le_mul_left ?_ hξ2) hB
      rw [mul_add]
      exact hrank.trans (add_le_add le_rfl (hdist.trans hN))
    rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_div, Nat.cast_one]
    exact (mul_le_mul_of_nonneg_left hrB (by positivity)).trans (inv_mul_le_one)

/-- **One round of the refinement.** A filter with contraction `κ` followed by a trimming at a
radius proportional to the square root of `κ R` maps a line of excitation ratio `R` to a line of
excitation ratio `(1 + 16 c) κ R`, of bond dimension independent of `R`. The form of one round of
ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1634–1640, with a relative trimming error. -/
theorem IsLineWithExcitationRatio.fullIntervalFilterTrimStep (hΓ : ‖Γ‖ = 1)
    {K : EuclideanSpace ℂ (Fin L → Fin q) →L[ℂ] EuclideanSpace ℂ (Fin L → Fin q)}
    {κ σ τ ξ c N : ℝ} {r B : ℕ}
    (hfix : K Γ = Γ) (hinner : ∀ x, ⟪Γ, K x⟫_ℂ = ⟪Γ, x⟫_ℂ)
    (hcontr : ∀ x, ⟪Γ, x⟫_ℂ = 0 → ‖K x‖ ^ 2 ≤ κ * ‖x‖ ^ 2) (hκ : 0 ≤ κ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hξ : 0 < ξ) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 64)
    {t : EuclideanSpace ℂ (interval L 0 L → Fin q)}
    (ht : ‖(fullIntervalEquiv L q).symm Γ - t‖ ≤ τ)
    (htr : ∀ j < L - 1, schmidtRank (WithLp.ofLp (ManyBody.cutVector (X := fun _ ↦ Fin q)
      (intervalTrimCut L 0 L j) t)) ≤ r)
    (hτ : τ ≤ c * σ) (hloss : ξ * √(((L - 1 : ℕ) : ℝ) * r) ≤ c * σ)
    (hN : 2 * σ ^ 2 ≤ ξ ^ 2 * N) (hB : r + N ≤ B) (hR : κ * R ≤ σ ^ 2)
    (hS : IsLineWithExcitationRatio Γ R S) :
    IsLineWithExcitationRatio Γ ((1 + 16 * c) * σ ^ 2)
        (TNLean.MPS.AreaLaw.fullIntervalFilterTrimStep L q K ξ S) ∧
      IsIntervalSpanWithRankBound L q 0 L 1 (1 / √B)
        (TNLean.MPS.AreaLaw.fullIntervalFilterTrimStep L q K ξ S) := by
  refine IsLineWithExcitationRatio.intervalTrimSubspace hΓ hσ0 hσ1 hξ hc0 hc ht htr hτ hloss hN hB
    ?_ (stdOrthonormalBasis ℂ _)
  obtain ⟨h1, y, hy, hy0, hyR⟩ := hS
  set V := S.map (fullIntervalFilter L q K).toLinearMap
  have hKy : K y ∈ nativeFullIntervalSpace L q V := by
    rw [nativeFullIntervalSpace_filter_image]; exact ⟨y, hy, rfl⟩
  have hpos : 0 < ‖⟪Γ, K y⟫_ℂ‖ := by rwa [hinner]
  have hdim : Module.finrank ℂ V = 1 := by
    refine le_antisymm ((Submodule.finrank_map_le _ S).trans h1.le) ?_
    rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro h0
    obtain ⟨z, hz, hzy⟩ := hKy
    have hz0 : z = 0 := by rw [h0] at hz; exact (Submodule.mem_bot ℂ).mp hz
    rw [← hzy, hz0, map_zero, inner_zero_right, norm_zero] at hpos
    exact lt_irrefl _ hpos
  refine ⟨hdim, K y, hKy, hpos, ?_⟩
  have h2 := norm_sq_apply_le_of_contraction hΓ hfix hinner hcontr y
  have h3 := mul_le_mul_of_nonneg_left hyR hκ
  have h4 := mul_le_mul_of_nonneg_right hR (sq_nonneg ‖⟪Γ, y⟫_ℂ‖)
  rw [hinner]
  linarith only [h2, h3, h4]

end TNLean.MPS.AreaLaw
