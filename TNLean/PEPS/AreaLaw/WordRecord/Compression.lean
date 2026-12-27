/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.WordRecord.AreaLaw

/-!
# Rank-one fibres of the coefficient matrix

Proportional rows with the same label can be replaced by one row with
the same total Gram matrix. The entropy is therefore at most the Shannon
entropy of the labels even when there is no preferred basis in a fibre.
-/

@[expose] public section

open Matrix Finset Entropy ManyBody
open scoped ComplexOrder InnerProductSpace

namespace WordRecord

variable {X Y U : Type*} [Fintype X] [Fintype Y] [Fintype U] [DecidableEq U]
  {Ω : EuclideanSpace ℂ (X × Y)}

omit [Fintype U] [Fintype Y] in
private theorem compress (g : X → U) (u : U)
    (h : ∀ x x', g x = g x' → ∀ y y', Ω (x, y) * Ω (x', y') = Ω (x, y') * Ω (x', y)) :
    ∃ r : Y → ℂ, ∀ y z, star (r y) * r z =
      ∑ x with g x = u, star (Ω (x, y)) * Ω (x, z) := by
  by_cases he : ∃ x y, g x = u ∧ Ω (x, y) ≠ 0
  · obtain ⟨a, b, ha, hb⟩ := he
    let c (x : X) := Ω (x, b) / Ω (a, b)
    let p := ∑ x with g x = u, Complex.normSq (c x)
    have hp : 0 ≤ p := sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    have hc (x) (hx : g x = u) (y) : Ω (x, y) = c x * Ω (a, y) := by
      unfold c
      rw [div_mul_eq_mul_div, eq_div_iff hb, h x a (hx.trans ha.symm)]
    refine ⟨fun y ↦ Real.sqrt p * Ω (a, y), fun y z ↦ ?_⟩
    calc
      _ = (p : ℂ) * (star (Ω (a, y)) * Ω (a, z)) := by
        rw [star_mul, Complex.star_def, Complex.conj_ofReal,
          ← Real.mul_self_sqrt hp, Complex.ofReal_mul, Real.sqrt_mul_self (Real.sqrt_nonneg _)]
        ring
      _ = _ := by
        unfold p
        rw [Complex.ofReal_sum, sum_mul]
        refine sum_congr rfl fun x hx ↦ ?_
        rw [hc x (mem_filter.mp hx).2, hc x (mem_filter.mp hx).2,
          star_mul, ← Complex.mul_conj, Complex.star_def]
        ring
  · push Not at he
    refine ⟨0, fun y z ↦ ?_⟩
    rw [sum_eq_zero (fun x hx ↦ by rw [he x y (mem_filter.mp hx).2, star_zero, zero_mul])]
    simp

variable [DecidableEq X]

/-- A label measurement bounds the entropy when the coefficient matrix
within each label has rank at most one. -/
theorem entropy_le_of_minors (g : X → U)
    (h : ∀ x x', g x = g x' → ∀ y y', Ω (x, y) * Ω (x', y') = Ω (x, y') * Ω (x', y)) :
    vonNeumannEntropy (partialTraceRight (vecMulVec Ω.ofLp (star Ω.ofLp)))
      (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian ≤
      probabilityEntropy (fun u ↦ ‖component Ω g u‖ ^ 2) := by
  classical
  choose r hr using fun u ↦ compress g u h
  let A : Matrix X Y ℂ := Matrix.of fun x y ↦ Ω (x, y)
  let B : Matrix U Y ℂ := Matrix.of r
  have hA : partialTraceRight (vecMulVec Ω.ofLp (star Ω.ofLp)) = A * Aᴴ := by
    ext x y
    rfl
  have he : Aᴴ * A = Bᴴ * B := by
    ext y z
    simp only [A, B, Matrix.mul_apply, conjTranspose_apply, of_apply, hr, sum_fiberwise]
  have hdiag (u : U) : ((B * Bᴴ) u u).re = ‖component Ω g u‖ ^ 2 := by
    rw [Matrix.mul_apply, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sum_comm]
    simp only [B, of_apply, conjTranspose_apply, mul_comm (r u _), hr, Complex.re_sum,
      sum_filter]
    refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ ?_
    by_cases hx : g x = u <;>
      simp only [component, WithLp.ofLp_toLp, hx, ↓reduceIte, Complex.star_def,
        mul_comm _ (Ω (x, y)), Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
        Complex.zero_re, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hAA := (posSemidef_self_mul_conjTranspose A).isHermitian
  have hBB := (posSemidef_self_mul_conjTranspose B).isHermitian
  rw [vonNeumannEntropy_congr hA _ hAA, vonNeumannEntropy_mul_comm A _ _
    (posSemidef_conjTranspose_mul_self A).isHermitian,
    vonNeumannEntropy_congr he _ (posSemidef_conjTranspose_mul_self B).isHermitian,
    ← vonNeumannEntropy_mul_comm B _ hBB]
  exact (entropy_le_diagonal (posSemidef_self_mul_conjTranspose B)).trans_eq
    (congrArg probabilityEntropy (funext hdiag))


open scoped Matrix.Norms.L2Operator

variable {I J α : Type*} [Fintype I] [Fintype J] [Fintype α] [DecidableEq α] [DecidableEq Y]
  {H : Matrix (X × Y) (X × Y) ℂ} {E Δ : ℝ} {F : ℕ}

omit [DecidableEq U] in
/-- The word estimate directly in the site basis. The minors replace the
choice of a basis of the regional kernel. Include the bulk in the sum
of terms with zero edit radius on every record. -/
theorem entropy_le_of_compression (hH : H.IsHermitian) (hΩ : ‖Ω‖ = 1)
    (hg : IsGapped H E Δ) (hl : groundSpace H E = Submodule.span ℂ {Ω}) (hΔ : 0 < Δ)
    (g : X → U)
    (hm : ∀ x x', g x = g x' → ∀ y y', Ω (x, y) * Ω (x', y') = Ω (x, y') * Ω (x', y))
    (w : U → I → List α) (hF : 0 < F) (hf : ∀ v, (univ.filter fun u ↦ w u = v).card ≤ F)
    (A : J → Matrix (X × Y) (X × Y) ℂ) (hs : H = ∑ j, A j)
    (r : I → J → ℕ)
    (ha : ∀ i j x y, A j x y ≠ 0 → dist (w (g x.1) i) (w (g y.1) i) ≤ r i j) :
    vonNeumannEntropy (partialTraceRight (vecMulVec Ω.ofLp (star Ω.ofLp)))
      (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian ≤
      Real.log F + Fintype.card I * Real.log 2 +
        Real.log (4 * (Fintype.card α + 1 : ℝ)) * (9 *
          ((∑ j, ‖A j‖ * ∑ i, (r i j : ℝ) * (2 * (Fintype.card α + 1 : ℝ)) ^ r i j) /
            (2 * Δ))) := by
  classical
  choose c hc using fun i ↦ exists_center_of_gap hH hΩ hg hl hΔ (fun x ↦ w (g x) i)
  refine (entropy_le_of_minors g hm).trans
    ((probabilityEntropy_le_of_dist (fun u ↦ ‖component Ω g u‖ ^ 2) (fun _ ↦ sq_nonneg _)
      (component_norm_sum hΩ g) w hF (fun v ↦ le_trans
        (card_le_card (fun _ h ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.2⟩))
        (hf v)) c).trans ?_)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)])))
  refine le_trans (b := 9 * ∑ i, editCost H Δ Ω (fun x ↦ w (g x) i)) ?_
    (mul_le_mul_of_nonneg_left (sum_editCost_le (A := A) hΩ hΔ (w ∘ g) ?_ r ?_) (by norm_num))
  · rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [component_expectation Ω g (fun u ↦ (dist (c i) (w u i) : ℝ))]
    exact hc i
  · simp [hs]
  · intro i j x y hd
    suffices ⟪component Ω id x, toEuclideanLin (A j) (component Ω id y)⟫_ℂ = 0 by rw [this]; rfl
    rw [PiLp.inner_apply]
    refine sum_eq_zero fun p _ ↦ ?_
    by_cases hp : p.1 = x
    · suffices (A j *ᵥ (component Ω id y).ofLp) p = 0 by
        change ⟪_, (A j *ᵥ (component Ω id y).ofLp) p⟫_ℂ = 0
        rw [this, inner_zero_right]
      refine sum_eq_zero fun q _ ↦ ?_
      by_cases hq : q.1 = y
      · have he : A j p q = 0 := by
          by_contra hn
          apply hd.not_ge
          simpa [hp, hq] using ha i j p q hn
        simp only [he, zero_mul]
      · simp [component, hq]
    · simp [component, hp]

end WordRecord
