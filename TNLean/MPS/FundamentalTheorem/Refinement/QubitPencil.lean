/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.RankTwoObstruction
import TNLean.MPS.FundamentalTheorem.Refinement.FaithfulBlockDecomp
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticRootRank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# A traceless qubit pencil has anticommuting letters

A regular two-by-two pencil is quadratic by Cayley--Hamilton. One may
therefore choose a Kraus pair \(X,JX\) with \(J^2\) scalar. If the
one-site ring vanishes then \(X,J,JX\) are all traceless. Polarizing
Cayley--Hamilton gives the anticommutation relation.
-/

@[expose] public section

open Matrix Channel Module

namespace MPSTensor.LayerCut

variable {α : Type*} [Fintype α]

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation:max "space " K:max => Submodule.span ℂ (Set.range K)

theorem square_two (X : Mat) : X ^ 2 = X.trace • X - X.det • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, Fin.zero_eta, Fin.mk_one] <;>
      (try rw [Matrix.one_apply_ne (by decide)]) <;> ring

private theorem trace_zero_of_scalar_square {J : Mat} {μ : ℂ}
    (hj : ∀ c : ℂ, J ≠ c • (1 : Mat)) (hj₂ : J ^ 2 = μ • (1 : Mat)) : J.trace = 0 := by
  have he := (square_two J).symm.trans hj₂
  rw [sub_eq_iff_eq_add, ← add_smul] at he
  by_contra hn
  apply hj (J.trace⁻¹ * (μ + J.det))
  rw [← smul_smul, ← he, inv_smul_smul₀ hn]

private theorem trace_zero_anticommute {X J : Mat} (hx : X.trace = 0)
    (hj : J.trace = 0) (hy : (J * X).trace = 0) : X * J = -(J * X) := by
  have h : X * J + J * X = X.trace • J + J.trace • X +
      ((J * X).trace - X.trace * J.trace) • (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, Fin.zero_eta, Fin.mk_one] <;>
        (try rw [Matrix.one_apply_ne (by decide)]) <;> ring
  exact eq_neg_of_add_eq_zero_left (by simpa [hx, hj, hy] using h)

omit [Fintype α] in
/-- Trace vanishing on the letters is intrinsic to the Kraus space. -/
theorem trace_zero_span {D : ℕ} {K : α → Matrix (Fin D) (Fin D) ℂ}
    (ht : ∀ i, (K i).trace = 0) {X} (hx : X ∈ space K) : X.trace = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ht i
  | zero => exact Matrix.trace_zero _ _
  | add x y _ _ hx hy => rw [Matrix.trace_add, hx, hy, add_zero]
  | smul a x _ hx => rw [Matrix.trace_smul, hx, smul_zero]

/-- A qubit channel of rank two with irreducible Kraus family
admits a nonscalar left multiplier. -/
theorem hasLeftMultiplier_qubit {K : α → Mat} (hi : Kraus.IsIrreducibleFamily K)
    (hr : choiRank (Kraus.mapLM K) = 2) : HasLeftMultiplier K := by
  rw [choiRank_mapLM_eq_finrank_span] at hr
  have hn : space K ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at hr
    exact absurd hr (by decide)
  have hi' := Channel.isIrreducible_wordSpan_one K hi
  rw [Kraus.wordSpan_one] at hi'
  obtain ⟨X, hx, hu⟩ := Matrix.exists_isUnit_mem_of_irreducible_le_two
    (by decide) le_rfl _ hn hi'
  have hlt : ℂ ∙ X < space K := by
    refine lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr hx) fun he ↦ ?_
    rw [← he, finrank_span_singleton hu.ne_zero] at hr
    exact absurd hr (by decide)
  obtain ⟨Y, hy, hy'⟩ := exists_mem_notMem_of_lt hlt
  let A := Y * X⁻¹
  have hA : A * X = Y := by
    unfold A
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.mul_one]
  have ha (c : ℂ) : A ≠ c • (1 : Mat) := by
    intro he
    apply hy'
    exact Submodule.mem_span_singleton.mpr ⟨c, by rw [← hA, he, Matrix.smul_mul, Matrix.one_mul]⟩
  have hs : space K = Submodule.span ℂ {X, A * X} := by
    rw [hA]
    symm
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
    · intro Z hz
      rcases Set.mem_insert_iff.mp hz with rfl | h
      · exact hx
      · rw [Set.mem_singleton_iff.mp h]
        exact hy
    · have he : Set.range ![X, Y] = {X, Y} := by simp [Matrix.range_cons, Set.pair_comm]
      have hl : LinearIndependent ℂ ![X, Y] :=
        (LinearIndependent.pair_iff' hu.ne_zero).mpr fun c hc ↦
          hy' (Submodule.mem_span_singleton.mpr ⟨c, hc⟩)
      rw [← he, finrank_span_eq_card hl, Fintype.card_fin, hr]
  apply (hasLeftMultiplier_iff_quadratic hu ha hs).mpr
  rw [square_two]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- An irreducible traceless rank-two qubit channel has two
anticommuting traceless Kraus letters. -/
theorem exists_anticommuting_letters {K : α → Mat} (hK : IsChannel (Kraus.mapLM K))
    (hi : Kraus.IsIrreducibleFamily K) (hr : choiRank (Kraus.mapLM K) = 2)
    (ht : ∀ i, (K i).trace = 0) :
    ∃ X Y : Mat, IsUnit X ∧ X.trace = 0 ∧ Y.trace = 0 ∧ X * Y = -(Y * X) ∧
      Kraus.mapLM ![X, Y] = Kraus.mapLM K := by
  have hu := isUnit_output_of_irreducible hi (by rw [hr]; decide)
  obtain ⟨X, J, μ, hx, hj, hj₂, _, he⟩ := ((rank_two_normal_form hK hr).mp
    (hasLeftMultiplier_qubit hi hr)).resolve_left (not_not.mpr hu)
  have ht' (i : Fin 2) : (![X, J * X] i).trace = 0 := by
    apply trace_zero_span ht
    rw [← span_eq_of_mapLM_eq he]
    exact Submodule.subset_span (Set.mem_range_self i)
  refine ⟨X, J * X, hx, ht' 0, ht' 1, ?_, he⟩
  have ha := trace_zero_anticommute (X := X) (ht' 0) (trace_zero_of_scalar_square hj hj₂)
    (ht' 1)
  rw [← Matrix.mul_assoc, ha, Matrix.neg_mul]

end MPSTensor.LayerCut
