/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.FullIntervalFilterIteration
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.FrustrationFree.PhysicalDetectability
public import QICLean.Spectral.Eigenvalue.RitzCompression
import QICLean.ManyBody.Entropy.Filter.ChainEnergy
import QICLean.Algebra.OperatorSchmidt.Bounds
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.OperatorMPOFromCutRank
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.FrustrationFree.FrustrationFreeRank
import QICLean.Spectral.LowEnergy.RitzGroundSpaceCloseness
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.AffineFilterTrimCore
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Refining the root subspace with a constant contraction

The last step of the algorithm of ALVV, arXiv:1602.08828v2, Figure `fig:algo1` (lines 1634–1643),
alternates the filter `1 - H / ‖H‖` with collective trimming. That filter shrinks the excited
space by `1 - γ / ‖H‖` only, so it needs a number of rounds linear in the length of the chain. For
a frustration-free chain the detectability operator, the product of the complements of the range
projections over the even and then the odd bonds, does the same work with a factor that depends on
the gap alone. This module replaces the filter by any operator `K` that fixes the ground vector `Γ`,
preserves inner products with it, and satisfies `‖K x‖² ≤ κ ‖x‖²` on its orthogonal complement.

The mechanism is one inequality. Write `1 + R` for the ratio `‖y‖² / |⟪Γ, y⟫|²` of a vector of the
current subspace. Filtering replaces `R` by `κ R`, and trimming with overlap loss `η` adds at most
`8 η`. The losses therefore sum to a geometric series, and the trimming budget does not have to be
divided by the number of rounds.

The output vector is selected with the bounded observable `1 - Kᴴ K` in place of the Hamiltonian.
Its norm is at most one and its gap is `1 - κ`, so no factor `‖H‖` is lost in the selection.

## Main results

* `TNLean.MPS.AreaLaw.isCloseTo_fullIntervalFilterTrimIterate_of_contraction`: the refinement.
* `TNLean.MPS.AreaLaw.ritzSubspace_one_sub_conjTranspose_mul_isCloseTo`: the selection.
* `TNLean.MPS.AreaLaw.detectabilityMatrix`: the detectability operator of the range projections as
  a matrix, with its fixed vector, contraction and cut rank.

Source: ALVV, arXiv:1602.08828v2, Figure `fig:algo1` (lines 1634–1643), Lemma `lem:dl`
(lines 1508–1519) and Theorem `t:unique` (lines 1829–1855).
-/

@[expose] public section

open ManyBody (interval)
open Matrix
open scoped InnerProductSpace MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

section Refinement

/-- One round on scalars: a filter with excitation ratio `r ≤ 1` followed by an overlap loss of
`η` times the norm leaves the excitation ratio at most `r + 8 η`. Auxiliary to ALVV,
arXiv:1602.08828v2, Figure `fig:algo1`, lines 1634–1640. -/
private theorem sq_le_add_mul_sq_of_loss {V A A' r η : ℝ} (hA : 0 < A)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 16)
    (hVA : V ^ 2 ≤ (1 + r) * A ^ 2) (hA' : A - η * V ≤ A') :
    0 < A' ∧ V ^ 2 ≤ (1 + (r + 8 * η)) * A' ^ 2 := by
  have hV2 : V ≤ 3 / 2 * A := by nlinarith only [hVA, hr1, hA, sq_nonneg A]
  have hlow : A * (1 - 3 / 2 * η) ≤ A' := by nlinarith only [hA', hV2, hη0]
  have hpos : 0 < A * (1 - 3 / 2 * η) := mul_pos hA (by linarith only [hη])
  refine ⟨hpos.trans_le hlow, hVA.trans ?_⟩
  have h1 : (A * (1 - 3 / 2 * η)) ^ 2 ≤ A' ^ 2 := pow_le_pow_left₀ hpos.le hlow 2
  have h2 : 1 + r ≤ (1 + (r + 8 * η)) * (1 - 3 / 2 * η) ^ 2 := by
    have h3 : 1 - 3 * η ≤ (1 - 3 / 2 * η) ^ 2 := by nlinarith only [sq_nonneg η]
    have h4 : (1 + (r + 8 * η)) * (1 - 3 * η) ≤ (1 + (r + 8 * η)) * (1 - 3 / 2 * η) ^ 2 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    refine le_trans ?_ h4
    nlinarith only [mul_nonneg hη0 (sub_nonneg.mpr hr1), mul_nonneg hη0 (sub_nonneg.mpr hη)]
  calc (1 + r) * A ^ 2 ≤ ((1 + (r + 8 * η)) * (1 - 3 / 2 * η) ^ 2) * A ^ 2 := by gcongr
    _ = (1 + (r + 8 * η)) * (A * (1 - 3 / 2 * η)) ^ 2 := by ring
    _ ≤ _ := by gcongr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An operator that fixes the unit vector `Γ`, preserves inner products with it, and contracts its
orthogonal complement reduces the excited part of the squared norm by the contraction factor. -/
theorem norm_sq_apply_le_of_contraction {K : E →L[ℂ] E} {Γ : E} {κ : ℝ} (hΓ : ‖Γ‖ = 1)
    (hfix : K Γ = Γ) (hinner : ∀ x, ⟪Γ, K x⟫_ℂ = ⟪Γ, x⟫_ℂ)
    (hcontr : ∀ x, ⟪Γ, x⟫_ℂ = 0 → ‖K x‖ ^ 2 ≤ κ * ‖x‖ ^ 2) (x : E) :
    ‖K x‖ ^ 2 ≤ ‖⟪Γ, x⟫_ℂ‖ ^ 2 + κ * (‖x‖ ^ 2 - ‖⟪Γ, x⟫_ℂ‖ ^ 2) := by
  set a := ⟪Γ, x⟫_ℂ
  set e := x - a • Γ
  have hΓΓ : ⟪Γ, Γ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΓ]; norm_num
  have he : ⟪Γ, e⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, hΓΓ, mul_one, sub_self]
  have hpy : ∀ z : E, ⟪Γ, z⟫_ℂ = 0 → ‖a • Γ + z‖ ^ 2 = ‖a‖ ^ 2 + ‖z‖ ^ 2 := fun z hz ↦ by
    have h : ⟪a • Γ, z⟫_ℂ = 0 := by rw [inner_smul_left, hz, mul_zero]
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (a • Γ) z h
    rw [norm_smul, hΓ, mul_one] at h1
    simpa only [sq] using h1
  have hx : x = a • Γ + e := by simp [e]
  have hKx : K x = a • Γ + K e := by
    conv_lhs => rw [hx]
    rw [map_add, map_smul, hfix]
  have h1 := hpy e he
  rw [← hx] at h1
  have h2 := hpy (K e) ((hinner e).trans he)
  rw [← hKx] at h2
  have h3 := hcontr e he
  rw [h2, h1]
  linarith only [h3]

/-- A subspace containing a vector whose squared norm is at most `1 + R` times its squared overlap
with the unit vector `Γ` is `R`-close to the line of `Γ`. -/
private theorem isCloseTo_span_singleton_of_overlap [FiniteDimensional ℂ E] {S : Submodule ℂ E}
    {Γ y : E} {R : ℝ} (hR : 0 ≤ R) (hΓ : ‖Γ‖ = 1) (hy : y ∈ S) (hy0 : 0 < ‖⟪Γ, y⟫_ℂ‖)
    (hbound : ‖y‖ ^ 2 ≤ (1 + R) * ‖⟪Γ, y⟫_ℂ‖ ^ 2) : Submodule.IsCloseTo R S (ℂ ∙ Γ) := by
  rw [Submodule.isCloseTo_iff]
  intro t ht
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ht
  have hov : ‖⟪Γ, y⟫_ℂ‖ ≤ ‖S.starProjection Γ‖ * ‖y‖ := by
    have h : ⟪Γ, y⟫_ℂ = ⟪S.starProjection Γ, y⟫_ℂ := by
      rw [S.inner_starProjection_left_eq_right, S.starProjection_eq_self_iff.mpr hy]
    rw [h]; exact norm_inner_le_norm _ _
  have hkey : 1 - R ≤ ‖S.starProjection Γ‖ ^ 2 := by
    set A := ‖⟪Γ, y⟫_ℂ‖
    set P := ‖S.starProjection Γ‖
    have h1 : A ^ 2 ≤ P ^ 2 * ((1 + R) * A ^ 2) := by
      calc A ^ 2 ≤ (P * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hov 2
        _ = P ^ 2 * ‖y‖ ^ 2 := mul_pow _ _ _
        _ ≤ _ := by gcongr
    have h2 : 1 ≤ P ^ 2 * (1 + R) := by
      have h3 : 1 * A ^ 2 ≤ (P ^ 2 * (1 + R)) * A ^ 2 := by linarith only [h1]
      exact le_of_mul_le_mul_right h3 (by positivity)
    nlinarith only [h2, hR, sq_nonneg P]
  rw [map_smul, norm_smul, norm_smul, hΓ, mul_one, mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left hkey (sq_nonneg ‖c‖)]

/-- **Filter-and-trim refinement with a constant contraction.** Let `K` fix the unit vector `Γ`,
preserve inner products with it, and satisfy `‖K x‖² ≤ κ ‖x‖²` on its orthogonal complement, with
`0 ≤ κ < 1`. If the overlap loss of one trimming is at most `(1 - κ)² ρ / 16` and
`κ ^ t ≤ ρ / 2`, then `t` rounds starting from a subspace that is `1 / 2`-close to the line of `Γ`
give a subspace that is `ρ`-close to it. The loss allowed per round does not depend on `t`.
A form of the last step of ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1634–1640, for a
general contraction. -/
theorem isCloseTo_fullIntervalFilterTrimIterate_of_contraction {L q Dref : ℕ} (hDref : 1 ≤ Dref)
    {K : EuclideanSpace ℂ (Fin L → Fin q) →L[ℂ] EuclideanSpace ℂ (Fin L → Fin q)}
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} {κ xi eps ρ : ℝ} (hΓ : ‖Γ‖ = 1)
    (hfix : K Γ = Γ) (hinner : ∀ x, ⟪Γ, K x⟫_ℂ = ⟪Γ, x⟫_ℂ)
    (hcontr : ∀ x, ⟪Γ, x⟫_ℂ = 0 → ‖K x‖ ^ 2 ≤ κ * ‖x‖ ^ 2)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hxi : 0 < xi) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {Uref : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))}
    (hUG : Submodule.IsCloseTo eps Uref (ℂ ∙ Γ))
    (hU : ∀ y ∈ Uref, IsOpenMPS L q Dref (fun z ↦ y z))
    (hloss : 16 * (xi * Real.sqrt (((L - 1 : ℕ) : ℝ) * (Dref ^ 2 : ℕ)) + Real.sqrt eps) ≤
      (1 - κ) ^ 2 * ρ)
    {S : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))}
    (hS : Submodule.IsCloseTo (1 / 2) (nativeFullIntervalSpace L q S) (ℂ ∙ Γ))
    {t : ℕ} (ht : κ ^ t ≤ ρ / 2) :
    Submodule.IsCloseTo ρ
      (nativeFullIntervalSpace L q (fullIntervalFilterTrimIterate L q K xi S t)) (ℂ ∙ Γ) := by
  set η := xi * Real.sqrt (((L - 1 : ℕ) : ℝ) * (Dref ^ 2 : ℕ)) + Real.sqrt eps
  have hη0 : 0 ≤ η := by positivity
  have hg0 : 0 < 1 - κ := sub_pos.mpr hκ1
  have hsum : 8 * η ≤ (1 - κ) * ((1 - κ) * ρ / 2) := by linarith only [hloss]
  have hη1 : η ≤ 1 / 16 := by
    have h1 : (1 - κ) ^ 2 * ρ ≤ 1 :=
      (mul_le_of_le_one_right (sq_nonneg _) hρ1).trans (pow_le_one₀ hg0.le (by linarith only [hκ0]))
    linarith only [hloss, h1]
  have hfloor : (1 - κ) * ρ / 2 ≤ ρ / 2 := by nlinarith only [mul_nonneg hκ0 hρ0]
  have hinv : ∀ n : ℕ,
      ∃ y ∈ nativeFullIntervalSpace L q (fullIntervalFilterTrimIterate L q K xi S n),
        0 < ‖⟪Γ, y⟫_ℂ‖ ∧
          ‖y‖ ^ 2 ≤ (1 + (κ ^ n + (1 - κ) * ρ / 2)) * ‖⟪Γ, y⟫_ℂ‖ ^ 2 := by
    intro n
    induction n with
    | zero =>
      set W := nativeFullIntervalSpace L q S
      have hlow := Submodule.isCloseTo_iff.mp hS Γ (Submodule.mem_span_singleton_self Γ)
      rw [hΓ, one_pow, mul_one] at hlow
      have hself : ‖⟪Γ, W.starProjection Γ⟫_ℂ‖ = ‖W.starProjection Γ‖ ^ 2 := by
        have h : ⟪Γ, W.starProjection Γ⟫_ℂ = ⟪W.starProjection Γ, W.starProjection Γ⟫_ℂ := by
          rw [W.inner_starProjection_left_eq_right,
            W.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem Γ)]
        rw [h, inner_self_eq_norm_sq_to_K]
        simp
      refine ⟨W.starProjection Γ, W.starProjection_apply_mem Γ, ?_, ?_⟩
      · rw [hself]; linarith only [hlow]
      · rw [hself, pow_zero]
        have h1 : 0 ≤ (1 - κ) * ρ / 2 := by positivity
        nlinarith only [hlow, h1, mul_nonneg h1 (sq_nonneg (‖W.starProjection Γ‖ ^ 2))]
    | succ n ih =>
      obtain ⟨y, hy, hy0, hybound⟩ := ih
      have hKy : K y ∈ nativeFullIntervalSpace L q
          ((fullIntervalFilterTrimIterate L q K xi S n).map
            (fullIntervalFilter L q K).toLinearMap) := by
        rw [nativeFullIntervalSpace_filter_image]
        exact ⟨y, hy, rfl⟩
      obtain ⟨u, hu, hunorm, huloss⟩ :=
        ALVV.norm_starProjection_sub_trimProj_le hDref hxi _ hUG hU hKy
      have hproj : ‖⟪Γ, K y - u⟫_ℂ‖ ≤ η * ‖K y‖ := by
        refine le_trans (le_of_eq ?_) huloss
        rw [Submodule.starProjection_unit_singleton ℂ hΓ, norm_smul, hΓ, mul_one]
      have hr1 : κ * (κ ^ n + (1 - κ) * ρ / 2) ≤ 1 := by
        have h1 : κ ^ n ≤ 1 := pow_le_one₀ hκ0 hκ1.le
        have h2 : (1 - κ) * ρ ≤ 1 - κ := mul_le_of_le_one_right hg0.le hρ1
        have h3 : κ * (κ ^ n + (1 - κ) * ρ / 2) ≤ κ * (1 + (1 - κ) / 2) := by gcongr
        nlinarith only [h3, hκ0, hκ1]
      have hfilter := norm_sq_apply_le_of_contraction hΓ hfix hinner hcontr y
      obtain ⟨hpos, hstep⟩ := sq_le_add_mul_sq_of_loss (V := ‖K y‖) (A := ‖⟪Γ, y⟫_ℂ‖)
        (A' := ‖⟪Γ, u⟫_ℂ‖) (r := κ * (κ ^ n + (1 - κ) * ρ / 2)) hy0
        (by positivity) hr1 hη0 hη1
        (by nlinarith only [hfilter, mul_le_mul_of_nonneg_left hybound hκ0])
        (by
          have h1 := norm_sub_norm_le ⟪Γ, K y⟫_ℂ ⟪Γ, u⟫_ℂ
          rw [← inner_sub_right, hinner y] at h1
          linarith only [h1, hproj])
      refine ⟨u, hu, hpos, (pow_le_pow_left₀ (norm_nonneg u) hunorm 2).trans (hstep.trans ?_)⟩
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [pow_succ]
      nlinarith only [hsum]
  obtain ⟨y, hy, hy0, hbound⟩ := hinv t
  exact isCloseTo_span_singleton_of_overlap hρ0 hΓ hy hy0
    (hbound.trans (by gcongr; linarith only [ht, hfloor]))

end Refinement

section Selection

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

local notation "T" => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ)

/-- The energy of the observable `1 - Kᴴ K` is the squared norm lost under `K`. -/
private theorem re_inner_one_sub_conjTranspose_mul (K : Matrix σ σ ℂ) (x : EuclideanSpace ℂ σ) :
    (⟪x, T (1 - Kᴴ * K) x⟫_ℂ).re = ‖x‖ ^ 2 - ‖T K x‖ ^ 2 := by
  have hstar : T Kᴴ = ContinuousLinearMap.adjoint (T K) := (T).map_star' K
  rw [map_sub, map_one, map_mul, hstar, _root_.sub_apply, one_apply_eq_self,
    mul_apply_eq_comp, inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- **Selection by a bounded observable.** Let `K` fix the unit vector `Γ`, preserve inner products
with it, and satisfy `‖K x‖² ≤ κ ‖x‖²` on its orthogonal complement, with `0 ≤ κ < 1`. In every
subspace that is `ρ`-close to the line of `Γ`, the lowest Ritz vector of `1 - Kᴴ K` spans a line
that is `ρ / ((1 - ρ) (1 - κ))`-close to it, in both directions. The analogous bound for the
Hamiltonian carries the additional factor `‖H‖ / γ`. A form of the last step of ALVV,
arXiv:1602.08828v2, Figure `fig:algo1`, lines 1641–1643. -/
theorem ritzSubspace_one_sub_conjTranspose_mul_isCloseTo {K : Matrix σ σ ℂ}
    {Γ : EuclideanSpace ℂ σ} {κ ρ : ℝ} (hΓ : ‖Γ‖ = 1)
    (hfix : T K Γ = Γ) (hinner : ∀ x, ⟪Γ, T K x⟫_ℂ = ⟪Γ, x⟫_ℂ)
    (hcontr : ∀ x, ⟪Γ, x⟫_ℂ = 0 → ‖T K x‖ ^ 2 ≤ κ * ‖x‖ ^ 2)
    (hκ1 : κ < 1) (hF : (1 - Kᴴ * K).IsHermitian) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {W : Submodule ℂ (EuclideanSpace ℂ σ)} (hW : Submodule.IsCloseTo ρ W (ℂ ∙ Γ)) :
    let R := W.ritzSubspace (Matrix.isSymmetric_toEuclideanLin_iff.mpr hF) 1
    R ≤ W ∧ Module.finrank ℂ R = 1 ∧
      Submodule.IsCloseTo (ρ / ((1 - ρ) * (1 - κ))) (ℂ ∙ Γ) R ∧
      Submodule.IsCloseTo (ρ / ((1 - ρ) * (1 - κ))) R (ℂ ∙ Γ) := by
  set F := 1 - Kᴴ * K
  have hg : 0 < 1 - κ := sub_pos.mpr hκ1
  have hΓ0 : Γ ≠ 0 := by rintro rfl; simp at hΓ
  have hstar : T Kᴴ = ContinuousLinearMap.adjoint (T K) := (T).map_star' K
  have hadj : T Kᴴ Γ = Γ := by
    refine ext_inner_right ℂ fun x ↦ ?_
    rw [hstar, ContinuousLinearMap.adjoint_inner_left, hinner]
  have hFΓ : T F Γ = 0 := by
    rw [map_sub, map_one, map_mul, _root_.sub_apply, one_apply_eq_self,
      mul_apply_eq_comp, hfix, hadj, sub_self]
  have hFsymm : ∀ x y, ⟪T F x, y⟫_ℂ = ⟪x, T F y⟫_ℂ :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hF
  have hlow : ∀ x, ⟪Γ, x⟫_ℂ = 0 → (1 - κ) * ‖x‖ ^ 2 ≤ (⟪x, T F x⟫_ℂ).re := fun x hx ↦ by
    rw [re_inner_one_sub_conjTranspose_mul]
    linarith only [hcontr x hx]
  have hΓΓ : ⟪Γ, Γ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΓ]; norm_num
  have huniq : ∀ x : EuclideanSpace ℂ σ, F *ᵥ x.ofLp = 0 → x ∈ ℂ ∙ Γ := by
    intro x hx
    have hx' : T F x = 0 := by
      rw [← WithLp.ofLp_eq_zero 2, Matrix.ofLp_toEuclideanCLM]; exact hx
    set e := x - ⟪Γ, x⟫_ℂ • Γ
    have he : ⟪Γ, e⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, hΓΓ, mul_one, sub_self]
    have hFe : T F e = 0 := by rw [map_sub, map_smul, hx', hFΓ, smul_zero, sub_zero]
    have h1 := hlow e he
    rw [hFe, inner_zero_right, Complex.zero_re] at h1
    have h2 : ‖e‖ ^ 2 = 0 := le_antisymm (by nlinarith only [h1, hg]) (sq_nonneg _)
    have h3 : e = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
    exact Submodule.mem_span_singleton.mpr ⟨_, (sub_eq_zero.mp h3).symm⟩
  have hgap : ∀ z ∈ spectrum ℝ F, z = 0 ∨ (1 - κ) ≤ z := by
    intro z hz
    rw [hF.spectrum_real_eq_range_eigenvalues] at hz
    obtain ⟨i, rfl⟩ := hz
    set x := hF.eigenvectorBasis i
    have hxn : ‖x‖ = 1 := hF.eigenvectorBasis.norm_eq_one i
    have hFx : T F x = ((hF.eigenvalues i : ℝ) : ℂ) • x := by
      apply (WithLp.ofLp_injective 2)
      rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul]
      simpa only [Complex.coe_smul] using hF.mulVec_eigenvectorBasis i
    by_cases hx : ⟪Γ, x⟫_ℂ = 0
    · right
      have h1 := hlow x hx
      rw [hFx, inner_smul_right, inner_self_eq_norm_sq_to_K, hxn] at h1
      simpa using h1
    · left
      have h1 := hFsymm Γ x
      rw [hFΓ, inner_zero_left, hFx, inner_smul_right, zero_eq_mul] at h1
      exact_mod_cast h1.resolve_right hx
  have hGeq := hF.spectralSpanLE_zero_eq_span_singleton
    (fun z hz ↦ (hgap z hz).elim (fun h ↦ h.symm.le) (fun h ↦ hg.le.trans h)) Γ
    (by simpa only [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_zero] using congrArg WithLp.ofLp hFΓ)
    huniq
  have h0 : (0 : ℝ) ∈ spectrum ℝ F := Matrix.zero_mem_spectrum_of_mulVec_eq_zero Γ hΓ0 (by
    simpa only [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_zero] using congrArg WithLp.ofLp hFΓ)
  have hnorm : ‖F‖ ≤ 1 := by
    have hpos : 0 ≤ F := by
      rw [Matrix.nonneg_iff_posSemidef, ← Matrix.isPositive_toEuclideanLin_iff]
      refine ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr hF, fun x ↦ ?_⟩
      have h1 := re_inner_one_sub_conjTranspose_mul K x
      have h2 := norm_sq_apply_le_of_contraction hΓ hfix hinner hcontr x
      have h3 : ‖⟪Γ, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simpa only [hΓ, one_mul] using norm_inner_le_norm (𝕜 := ℂ) Γ x
      rw [← hFsymm] at h1
      change 0 ≤ (⟪T F x, x⟫_ℂ).re
      rw [h1]
      nlinarith only [h2, mul_nonneg hg.le (sub_nonneg.mpr h3)]
    refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ hpos).mpr (sub_le_self _ ?_)
    exact Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self K)
  have hmain := hF.ritzSubspace_isCloseTo_ground_of_isCloseTo W hg h0
    (by simpa only [zero_add] using hgap) hρ0 hρ1 (by rwa [hGeq])
  dsimp only at hmain
  rw [hGeq, finrank_span_singleton hΓ0, sub_zero] at hmain
  obtain ⟨hle, hdim, hc1, hc2⟩ := hmain
  have heps : ‖F‖ * ρ / (1 - ρ) / (1 - κ) ≤ ρ / ((1 - ρ) * (1 - κ)) := by
    rw [div_div]
    have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
    gcongr
    exact mul_le_of_le_one_left hρ0 hnorm
  exact ⟨hle, hdim, hc1.of_le heps, hc2.of_le heps⟩

end Selection

section DetectabilityMatrix

variable {L q : ℕ}

local notation "T" => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)

/-- The detectability operator of the range projections of the interaction terms, as a matrix: the
product of the complements of these projections over the even and then the odd bonds. ALVV,
arXiv:1602.08828v2, `def:DLO`, lines 1496–1501. -/
noncomputable def detectabilityMatrix (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
  (T).symm (physicalDetectability (Φ.supportProj fun i ↦ Matrix.nonneg_iff_posSemidef.mp (h0 i)))

private theorem symm_physicalParityProduct_eq_regionalProjectionMatrix
    (Φ : ManyBody.BondInteraction L q) (p : ℕ) :
    (T).symm (physicalParityProduct Φ p) =
      ALVV.regionalProjectionMatrix
        (fun i ↦ if hk : i < L - 1 then Φ.term ⟨i, hk⟩ else 0)
        ((Finset.range (L - 1)).filter fun i ↦ i % 2 = p) (L - 1) := by
  apply (T).injective
  rw [show (T).toAlgEquiv ((T).symm (physicalParityProduct Φ p)) = physicalParityProduct Φ p from
      (T).apply_symm_apply _,
    show (T).toAlgEquiv (ALVV.regionalProjectionMatrix _ _ _) =
      T (ALVV.regionalProjectionMatrix _ _ _) from rfl,
    ALVV.toEuclideanCLM_regionalProjectionMatrix,
    physicalParityProduct, ContinuousLinearMap.regionalProjection]
  suffices ∀ m ≤ L - 1,
      ContinuousLinearMap.complementProd (parityTerm Φ p) m =
        ContinuousLinearMap.complementProd
          (ContinuousLinearMap.restrictedTerm
            (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
              (if hk : i < L - 1 then Φ.term ⟨i, hk⟩ else 0))
            ((Finset.range (L - 1)).filter fun i ↦ i % 2 = p)) m from this (L - 1) le_rfl
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [ContinuousLinearMap.complementProd_succ, ih (by omega)]
    congr 2
    have hm' : m < L - 1 := by omega
    simp only [parityTerm, ContinuousLinearMap.restrictedTerm, Finset.mem_filter, Finset.mem_range,
      hm', true_and, dite_true]

/-- The detectability matrix has cut rank at most `q²` across every cut of the chain, since at most
one bond crosses the cut. Supporting ALVV, arXiv:1602.08828v2, Figure `fig:algo1`. -/
theorem operatorSchmidtRank_detectabilityMatrix_le (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (k : ℕ) :
    operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 k)
      (detectabilityMatrix Φ h0)) ≤ q ^ 2 := by
  set PΦ := Φ.supportProj fun i ↦ Matrix.nonneg_iff_posSemidef.mp (h0 i)
  have hh : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
      (if hk : i < L - 1 then PΦ.term ⟨i, hk⟩ else 0) (interval L i (i + 2)) := fun i ↦ by
    split_ifs with hk
    · exact PΦ.mem ⟨i, hk⟩
    · exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ ↦ rfl⟩
  have hmul : detectabilityMatrix Φ h0 =
      (T).symm (physicalParityProduct PΦ 1) * (T).symm (physicalParityProduct PΦ 0) :=
    map_mul (T).symm _ _
  rw [hmul, symm_physicalParityProduct_eq_regionalProjectionMatrix,
    symm_physicalParityProduct_eq_regionalProjectionMatrix, Entropy.cutOperator_mul]
  refine (operatorSchmidtRank_mul_le _ _).trans ?_
  by_cases hp : (k - 1) % 2 = 0
  · refine (Nat.mul_le_mul
      (ALVV.rank_regionalProjectionMatrix_le_one hh _ (L - 1) k fun i _ hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hi; omega)
      (ALVV.rank_regionalProjectionMatrix_le_sq hq hh _ (L - 1) k)).trans_eq (one_mul _)
  · refine (Nat.mul_le_mul
      (ALVV.rank_regionalProjectionMatrix_le_sq hq hh _ (L - 1) k)
      (ALVV.rank_regionalProjectionMatrix_le_one hh _ (L - 1) k fun i _ hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hi; omega)).trans_eq (mul_one _)

/-- The detectability matrix is an open-boundary matrix product operator of bond `q²`. -/
theorem isOpenMPS_detectabilityMatrix (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) :
    IsOpenMPS L (q * q) (q ^ 2) (fun w ↦ detectabilityMatrix Φ h0
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) :=
  (MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le _).mpr fun k _ _ ↦
    operatorSchmidtRank_detectabilityMatrix_le hq Φ h0 k

/-- The observable `1 - Kᴴ K` of the detectability matrix `K` is an open-boundary matrix product
operator of bond `q⁴ + 1`. -/
theorem isOpenMPS_one_sub_conjTranspose_mul_detectabilityMatrix (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) :
    IsOpenMPS L (q * q) (q ^ 4 + 1) (fun w ↦
      (1 - (detectabilityMatrix Φ h0)ᴴ * detectabilityMatrix Φ h0)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) := by
  refine (MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le _).mpr fun k _ _ ↦ ?_
  set K := detectabilityMatrix Φ h0
  set C := fun M : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ ↦
    ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 k) M
  have hK : operatorSchmidtRank (C K) ≤ q ^ 2 :=
    operatorSchmidtRank_detectabilityMatrix_le hq Φ h0 k
  have hKstar : operatorSchmidtRank (C Kᴴ) ≤ q ^ 2 := by
    obtain ⟨A, B, hX⟩ := hasOperatorSchmidtDecomposition_operatorSchmidtRank (C K)
    refine (operatorSchmidtRank_le_of_hasOperatorSchmidtDecomposition
      ⟨fun t ↦ (A t)ᴴ, fun t ↦ (B t)ᴴ, ?_⟩).trans hK
    have hct : C Kᴴ = (C K)ᴴ := by ext ⟨i, j⟩ ⟨l, m⟩; rfl
    rw [hct]
    conv_lhs => rw [hX]
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun t _ ↦ conjTranspose_kronecker (A t) (B t)
  have hsplit : C (1 - Kᴴ * K) = (-1 : ℂ) • (C Kᴴ * C K) + 1 := by
    rw [← Entropy.cutOperator_mul]
    ext a b
    simp [C, ManyBody.cutOperator, Matrix.one_apply, sub_eq_neg_add]
  change operatorSchmidtRank (C (1 - Kᴴ * K)) ≤ q ^ 4 + 1
  rw [hsplit]
  refine (operatorSchmidtRank_add_le _ _).trans (Nat.add_le_add ?_ operatorSchmidtRank_one_le)
  refine (operatorSchmidtRank_smul_le _ _).trans ((operatorSchmidtRank_mul_le _ _).trans ?_)
  exact (Nat.mul_le_mul hKstar hK).trans_eq (by ring)

/-- Under the hypotheses of the unique frustration-free ground state, the detectability matrix
fixes `Γ`, preserves inner products with it, and contracts squared norms on its orthogonal
complement by `4 / (4 + γ)`. ALVV, arXiv:1602.08828v2, Lemma `lem:dl` (lines 1508–1519). -/
theorem detectabilityMatrix_contraction (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) {γ : ℝ} (hγ : 0 < γ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΓ : Φ.hamiltonian *ᵥ Γ.ofLp = 0)
    (huniq : ∀ x : EuclideanSpace ℂ (Fin L → Fin q), Φ.hamiltonian *ᵥ x.ofLp = 0 → x ∈ ℂ ∙ Γ)
    (hgap : ∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z) :
    T (detectabilityMatrix Φ h0) Γ = Γ ∧
      (∀ x, ⟪Γ, T (detectabilityMatrix Φ h0) x⟫_ℂ = ⟪Γ, x⟫_ℂ) ∧
      ∀ x, ⟪Γ, x⟫_ℂ = 0 →
        ‖T (detectabilityMatrix Φ h0) x‖ ^ 2 ≤ 4 / (4 + γ) * ‖x‖ ^ 2 := by
  have hh : ∀ i, (Φ.term i).PosSemidef := fun i ↦ Matrix.nonneg_iff_posSemidef.mp (h0 i)
  have hp := ManyBody.Interaction.isStarProjection_supportProj_term Φ hh
  have hT : T (detectabilityMatrix Φ h0) = physicalDetectability (Φ.supportProj hh) :=
    (T).apply_symm_apply _
  have hker : T (Φ.supportProj hh).hamiltonian Γ = 0 := by
    have hk := (ManyBody.Interaction.hamiltonian_supportProj_mulVec_eq_zero_iff Φ hh Γ.ofLp).mpr hΓ
    simpa only [← Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_eq_zero] using hk
  rw [hT]
  refine ⟨physicalDetectability_fixes_kernel _ hp hker,
    inner_physicalDetectability_eq _ hp hker, fun x hx ↦ ?_⟩
  refine norm_sq_physicalDetectability_supportProj_le Φ hh
    (fun i ↦ CStarAlgebra.norm_le_one_iff_of_nonneg _ (h0 i) |>.mpr (h1 i)) hγ hgap fun z hz ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (huniq z (by
    simpa only [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_zero] using congrArg WithLp.ofLp hz))
  rw [inner_smul_left, hx, mul_zero]

end DetectabilityMatrix

end TNLean.MPS.AreaLaw
