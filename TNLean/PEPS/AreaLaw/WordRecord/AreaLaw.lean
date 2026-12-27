/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.WordRecord.Contact
public import TNLean.PEPS.AreaLaw.WordRecord.Concentration
public import TNLean.PEPS.AreaLaw.WordRecord.Gap
public import TNLean.PEPS.AreaLaw.WordRecord.Measurement

/-!
# Entanglement bound for records of words

Take an arbitrary orthonormal basis of the region. Label each basis vector
by a tuple of words. Theorem `entropy_le` only charges the multiplicity on
the support of the ground state, the number of words and the weighted cost
of end edits. Theorem `entropy_le_of_contacts` bounds this last contribution
when the contacts have bounded range in each word. See §§1–3 of
`docs/new-results/word-record-area-law.md`.
-/

@[expose] public section

open Finset Matrix ManyBody
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace WordRecord

variable {X Y α I J : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [DecidableEq α] {Ω : EuclideanSpace ℂ (X × Y)} {H : Matrix (X × Y) (X × Y) ℂ}
  {E Δ : ℝ} {F : ℕ}

/-- Half the first moment of changes of a single word, divided by the full gap.
Group by that word before taking absolute values. -/
def editCost (H : Matrix (X × Y) (X × Y) ℂ) (Δ : ℝ) (Ω : EuclideanSpace ℂ (X × Y))
    (g : X → List α) : ℝ :=
  (∑ u, ∑ v, transfer H Δ (component Ω (Set.rangeFactorization g)) u v *
    (dist u.val v.val : ℝ)) / 2

omit [DecidableEq X] [DecidableEq Y] in
/-- Orthogonal grouping preserves the total probability. -/
theorem component_norm_sum {U : Type*} [Fintype U] [DecidableEq U]
    (hΩ : ‖Ω‖ = 1) (g : X → U) :
    ∑ u, ‖component Ω g u‖ ^ 2 = 1 := by
  simpa only [mul_one, mass_sum hΩ] using component_expectation Ω g (fun _ ↦ 1)

/-- Each word concentrates near one centre, with a bound independent of its length. -/
theorem exists_center_of_gap (hH : H.IsHermitian) (hΩ : ‖Ω‖ = 1) (hg : IsGapped H E Δ)
    (hl : groundSpace H E = Submodule.span ℂ {Ω}) (hΔ : 0 < Δ) (g : X → List α) :
    ∃ c : List α, ∑ x, mass Ω x * (dist c (g x) : ℝ) ≤ 9 * editCost H Δ Ω g := by
  let l := Set.rangeFactorization g
  obtain ⟨c, hc⟩ := exists_center (fun u : Set.range g ↦ u.val)
    (fun u ↦ ‖component Ω l u‖ ^ 2) (transfer H Δ (component Ω l))
    (fun _ ↦ sq_nonneg _) (component_norm_sum hΩ l)
    (fun _ _ ↦ div_nonneg (abs_nonneg _) hΔ.le)
    (variation_le hH hΩ hg hl hΔ (component_sum Ω l) (component_orthogonal Ω l))
  refine ⟨c, ?_⟩
  rw [component_expectation Ω l (fun u ↦ (dist c u.val : ℝ))] at hc
  exact hc

section

variable [Fintype I] [Fintype α]

/-- Entanglement entropy in nats, with no bound on individual jumps. -/
theorem entropy_le (hH : H.IsHermitian) (hΩ : ‖Ω‖ = 1) (hg : IsGapped H E Δ)
    (hl : groundSpace H E = Submodule.span ℂ {Ω}) (hΔ : 0 < Δ)
    (w : X → I → List α) (hF : 0 < F)
    (hf : ∀ v, (univ.filter fun x ↦ 0 < mass Ω x ∧ w x = v).card ≤ F) :
    vonNeumannEntropy (partialTraceRight (vecMulVec Ω.ofLp (star Ω.ofLp)))
      (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian ≤
      Real.log F + Fintype.card I * Real.log 2 +
        Real.log (4 * (Fintype.card α + 1 : ℝ)) *
          (9 * ∑ i, editCost H Δ Ω (fun x ↦ w x i)) := by
  choose c hc using fun i ↦ exists_center_of_gap hH hΩ hg hl hΔ (fun x ↦ w x i)
  refine (entropy_le_mass Ω).trans ((probabilityEntropy_le_of_dist _ (mass_nonneg Ω)
    (mass_sum hΩ) w hF hf c).trans ?_)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)])))
  rw [mul_sum]
  exact sum_le_sum fun i _ ↦ hc i

end

section

variable {U : Type*} [DecidableEq U]

omit [Fintype Y] [DecidableEq Y] in
private theorem component_eq_sum (Ω : EuclideanSpace ℂ (X × Y)) (g : X → U) (u : U) :
    component Ω g u = ∑ x with g x = u, component Ω id x := by
  ext z
  simp [component]

/-- A forbidden transition remains forbidden after grouping basis vectors. -/
theorem component_zero (A : Matrix (X × Y) (X × Y) ℂ) (g : X → U) (u v : U)
    (hz : ∀ x y, g x = u → g y = v →
      (⟪component Ω id x, toEuclideanLin A (component Ω id y)⟫_ℂ).re = 0) :
    (⟪component Ω g u, toEuclideanLin A (component Ω g v)⟫_ℂ).re = 0 := by
  rw [component_eq_sum Ω g u, component_eq_sum Ω g v, map_sum, sum_inner, Complex.re_sum]
  refine sum_eq_zero fun x hx ↦ ?_
  rw [inner_sum, Complex.re_sum]
  exact sum_eq_zero fun y hy ↦ hz x y (mem_filter.mp hx).2 (mem_filter.mp hy).2

variable [Fintype J] {A : J → Matrix (X × Y) (X × Y) ℂ}

/-- For a frustration-free state in a regional kernel basis only the contacts
contribute to the action of the Hamiltonian on each group of outcomes. -/
theorem component_contacts
    (hbulk : ∀ x, toEuclideanLin (H - ∑ j, A j) (component Ω id x) = 0)
    (g : X → U) (u v : U) :
    (⟪component Ω g u, toEuclideanLin H (component Ω g v)⟫_ℂ).re =
      ∑ j, (⟪component Ω g u, toEuclideanLin (A j) (component Ω g v)⟫_ℂ).re := by
  have he : toEuclideanLin (H - ∑ j, A j) (component Ω g v) = 0 := by
    rw [component_eq_sum, map_sum]
    exact sum_eq_zero fun x _ ↦ hbulk x
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at he
  rw [he, map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]

end

variable [Fintype α] [Fintype J] {A : J → Matrix (X × Y) (X × Y) ℂ}

/-- Charge an individual word only for contacts capable of moving it. -/
theorem editCost_le (hΩ : ‖Ω‖ = 1) (hΔ : 0 < Δ)
    (hbulk : ∀ x, toEuclideanLin (H - ∑ j, A j) (component Ω id x) = 0)
    (g : X → List α) (r : J → ℕ)
    (hm : ∀ j x y, r j < dist (g x) (g y) →
      (⟪component Ω id x, toEuclideanLin (A j) (component Ω id y)⟫_ℂ).re = 0) :
    editCost H Δ Ω g ≤
      (∑ j, ‖A j‖ * r j * (2 * (Fintype.card α + 1 : ℝ)) ^ r j) / (2 * Δ) := by
  let l := Set.rangeFactorization g
  let ψ := component Ω l
  let a (j : J) (u v : Set.range g) := (⟪ψ u, toEuclideanLin (A j) (ψ v)⟫_ℂ).re
  have ha (j : J) (u v : Set.range g) (h : r j < dist u.val v.val) : a j u v = 0 := by
    refine component_zero _ _ _ _ fun x y hx hy ↦ hm j x y ?_
    change r j < dist (l x).val (l y).val
    rwa [hx, hy]
  have hb (j : J) := contact_le Subtype.val Subtype.val_injective ψ
    (component_norm_sum hΩ l) (A j) (r j) (ha j)
  unfold editCost
  simp only [transfer, div_mul_eq_mul_div, ← sum_div, div_div,
    component_contacts hbulk]
  rw [mul_comm Δ]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine le_trans ?_ (sum_le_sum (s := univ) (fun j _ ↦ hb j))
  rw [sum_comm (f := fun j u ↦ ∑ v, |a j u v| * (dist u.val v.val : ℝ))]
  refine sum_le_sum fun u _ ↦ ?_
  rw [sum_comm (f := fun j v ↦ |a j u v| * (dist u.val v.val : ℝ))]
  refine sum_le_sum fun v _ ↦ ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

/-- Sum the edit costs over the words, charging zero for unaffected records. -/
theorem sum_editCost_le [Fintype I] (hΩ : ‖Ω‖ = 1) (hΔ : 0 < Δ)
    (w : X → I → List α)
    (hbulk : ∀ x, toEuclideanLin (H - ∑ j, A j) (component Ω id x) = 0)
    (r : I → J → ℕ)
    (hm : ∀ i j x y, r i j < dist (w x i) (w y i) →
      (⟪component Ω id x, toEuclideanLin (A j) (component Ω id y)⟫_ℂ).re = 0) :
    (∑ i, editCost H Δ Ω (fun x ↦ w x i)) ≤
      (∑ j, ‖A j‖ * ∑ i, (r i j : ℝ) * (2 * (Fintype.card α + 1 : ℝ)) ^ r i j) /
        (2 * Δ) := by
  refine (sum_le_sum fun i _ ↦ editCost_le hΩ hΔ hbulk (fun x ↦ w x i) (r i) (hm i)).trans_eq ?_
  rw [← sum_div, sum_comm]
  simp_rw [mul_sum, mul_assoc]

/-- The area estimate in terms of the multiplicity, the number of records and the
sum of the contact costs. The radii may be zero on all unaffected records. -/
theorem entropy_le_of_contacts [Fintype I] (hH : H.IsHermitian) (hΩ : ‖Ω‖ = 1)
    (hg : IsGapped H E Δ) (hl : groundSpace H E = Submodule.span ℂ {Ω}) (hΔ : 0 < Δ)
    (w : X → I → List α) (hF : 0 < F)
    (hf : ∀ v, (univ.filter fun x ↦ 0 < mass Ω x ∧ w x = v).card ≤ F)
    (hbulk : ∀ x, toEuclideanLin (H - ∑ j, A j) (component Ω id x) = 0)
    (r : I → J → ℕ)
    (hm : ∀ i j x y, r i j < dist (w x i) (w y i) →
      (⟪component Ω id x, toEuclideanLin (A j) (component Ω id y)⟫_ℂ).re = 0) :
    vonNeumannEntropy (partialTraceRight (vecMulVec Ω.ofLp (star Ω.ofLp)))
      (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian ≤
      Real.log F + Fintype.card I * Real.log 2 +
        Real.log (4 * (Fintype.card α + 1 : ℝ)) * (9 *
          ((∑ j, ‖A j‖ * ∑ i, (r i j : ℝ) * (2 * (Fintype.card α + 1 : ℝ)) ^ r i j) /
            (2 * Δ))) := by
  refine (entropy_le hH hΩ hg hl hΔ w hF hf).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (by norm_num)) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)])))
  exact sum_editCost_le hΩ hΔ w hbulk r hm

end WordRecord
