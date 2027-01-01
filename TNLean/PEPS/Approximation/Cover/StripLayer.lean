/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.SpectralComparison
public import TNLean.PEPS.Approximation.Cover.PositiveEvolution
import QICLean.Analysis.Order.PosSemidefCommute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# A layer of independent Gaussian filters

Disjoint strips suffice for commutation within a layer. Each filter
controls its own generator in operator norm. Commuting it past the
other generators bounds the *total* energy of the output at cost
one energy resolution per strip.
-/

@[expose] public section

open Matrix Complex SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder NNReal

namespace TNLean.PEPS.TorusCover

variable {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    {p v : EuclideanSpace ℂ n} {s : ℝ≥0} {T δ : ℝ}

variable {L : List (Matrix n n ℂ)}

/-- No commutation between different layers is required. -/
structure IsLayer (L : List (Matrix n n ℂ)) : Prop where
  positive : ∀ A ∈ L, 0 ≤ A
  commute : L.Pairwise Commute

/-- Product of strip filters, each with time variance s. -/
noncomputable def layerFilter (L : List (Matrix n n ℂ)) (s : ℝ≥0) :=
  (L.map fun A ↦ window A s).prod

theorem layerFilter_cons (A : Matrix n n ℂ) (L : List (Matrix n n ℂ)) (s : ℝ≥0) :
    layerFilter (A :: L) s = window A s * layerFilter L s := by
  rw [layerFilter, List.map_cons, List.prod_cons]
  rfl

private theorem scalar_filter (hδ : 0 < δ) (hs : 1 ≤ (s : ℝ) * δ ^ 2) (x : ℝ) :
    |x| * response s x ≤ δ := by
  rw [response, neg_mul, neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  apply le_of_mul_le_mul_left _ hδ
  rw [← mul_assoc δ δ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  nlinarith only [sq_nonneg (δ - |x|), sq_abs x, sq_nonneg δ,
    mul_le_mul_of_nonneg_right hs (sq_nonneg x)]

theorem generator_filter_bound (hA : A.IsHermitian)
    (hδ : 0 < δ) (hs : 1 ≤ (s : ℝ) * δ ^ 2) : ‖A * window A s‖ ≤ δ := by
  rw [window_eq_cfc hA]
  nth_rw 1 [← cfc_id' ℝ A hA.isSelfAdjoint]
  rw [← cfc_mul (fun x ↦ x) (response s) A (continuousOn_id' _)
    (A.finite_real_spectrum.continuousOn _)]
  apply norm_cfc_le hδ.le
  intro x _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (response_pos _ _)]
  exact scalar_filter hδ hs x

omit [DecidableEq n] in
theorem IsLayer.hermitian (h : IsLayer L) (A : Matrix n n ℂ) (ha : A ∈ L) : A.IsHermitian :=
  (nonneg_iff_posSemidef.mp (h.positive A ha)).isHermitian

theorem IsLayer.filter_nonneg (h : IsLayer L) (s : ℝ≥0) : 0 ≤ layerFilter L s := by
  apply nonneg_iff_posSemidef.mpr
  unfold layerFilter
  apply posSemidef_list_prod
  · intro W hW
    obtain ⟨A, ha, rfl⟩ := List.mem_map.mp hW
    rw [window_eq_cfc (h.hermitian A ha)]
    exact nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ ↦ (response_pos s x).le)
  · apply List.pairwise_map.mpr
    apply h.commute.imp_of_mem
    intro A B ha hb hab
    rw [window_eq_cfc (h.hermitian A ha), window_eq_cfc (h.hermitian B hb)]
    exact (((hab.cfc_real _).symm.cfc_real _).symm).eq

omit [DecidableEq n] in
private theorem IsLayer.tail (h : IsLayer (A :: L)) : IsLayer L :=
  ⟨fun M hm ↦ h.positive M (List.mem_cons_of_mem _ hm), (List.pairwise_cons.mp h.commute).2⟩

theorem IsLayer.filter_norm (h : IsLayer L) (s : ℝ≥0) : ‖layerFilter L s‖ ≤ 1 := by
  induction L with
  | nil =>
    simp only [layerFilter, List.map_nil, List.prod_nil]
    exact CStarRing.norm_le_one_of_mem_unitary (one_mem _)
  | cons A L ih =>
    rw [layerFilter_cons]
    exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _)
        (norm_window_le (h.hermitian A List.mem_cons_self) s)).trans
        (ih h.tail))

theorem IsLayer.generator_norm (h : IsLayer L)
    (hδ : 0 < δ) (hs : 1 ≤ (s : ℝ) * δ ^ 2) :
    ‖L.sum * layerFilter L s‖ ≤ L.length * δ := by
  induction L with
  | nil => simp
  | cons A L ih =>
    have ha := h.hermitian A List.mem_cons_self
    have hc : Commute L.sum (window A s) := by
      rw [window_eq_cfc ha]
      exact ((Commute.list_sum_right _ _ (List.pairwise_cons.mp h.commute).1).cfc_real _).symm
    rw [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [layerFilter_cons]
    rw [add_mul, ← Matrix.mul_assoc A, ← Matrix.mul_assoc L.sum, hc.eq,
      Matrix.mul_assoc (window A s) L.sum]
    have h₁ := (norm_mul_le (A * window A s) (layerFilter L s)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (h.tail.filter_norm s)).trans
        (generator_filter_bound ha hδ hs))
    have h₂ := (norm_mul_le (window A s) (L.sum * layerFilter L s)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_window_le ha s)).trans (ih h.tail))
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- Arbitrarily small energy in one layer on every subunit input. -/
theorem IsLayer.output_energy (h : IsLayer L) (hδ : 0 < δ)
    (hs : 1 ≤ (s : ℝ) * δ ^ 2) (hv : ‖v‖ ≤ 1) :
    energy L.sum (toEuclideanLin (layerFilter L s) v) ≤ L.length * δ := by
  have ho := (norm_toEuclideanLin_apply_le_of_norm_le_one (h.filter_norm s) v).trans hv
  rw [energy, amplitude_apply, ← toEuclideanLin_mul_apply]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) ho).trans ((norm_toEuclideanLin_apply_le _ v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (h.generator_norm hδ hs)))))

end TNLean.PEPS.TorusCover
