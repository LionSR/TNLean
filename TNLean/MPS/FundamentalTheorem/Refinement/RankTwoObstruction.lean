/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.PencilOrbit
public import TNLean.MPS.FundamentalTheorem.Refinement.Defs
import TNLean.MPS.FundamentalTheorem.Refinement.RootIrreducibility
import QICLean.Channel.Irreducible.InvariantProjection
import QICLean.Kraus.Transfer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Obstruction to refining an irreducible rank-two channel

A proper power with irreducible rank-two output must have bond
dimension two. Its root letters anticommute with an invertible
matrix. Even blocks would commute with this matrix, contradicting
irreducibility. Odd blocks inherit the anticommutation.

## References

* G. De las Cuevas, J. I. Cirac, N. Schuch, D. Pérez-García,
  *Irreducible forms of Matrix Product States: Theory and Applications*,
  arXiv:1708.00029, Section 4.1.
-/

@[expose] public section

open Matrix Channel Module

namespace MPSTensor.LayerCut

variable {α : Type*} [Fintype α] {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "End" => Module.End ℂ Mat
local notation:max "space " K:max => Submodule.span ℂ (Set.range K)

/-- A nonzero irreducible Kraus family has full output support. -/
theorem isUnit_output_of_irreducible {K : α → Mat}
    (hK : Kraus.IsIrreducibleFamily K) (hr : 0 < choiRank (Kraus.mapLM K)) :
    IsUnit (Kraus.mapLM K 1) := by
  apply (isUnit_output_iff K).mpr
  intro A ha
  have hinv : Matrix.IsInvariantSubmodule K A.mulVecLin.ker := by
    intro i v _
    change A *ᵥ K i *ᵥ v = 0
    rw [Matrix.mulVec_mulVec, ha _ (Submodule.subset_span (Set.mem_range_self i)),
      Matrix.zero_mulVec]
  rcases Kraus.isIrreducibleAction_of_isIrreducibleFamily K hK _ hinv with he | he
  · have hu : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp he)
    have hz : space K = ⊥ := by
      apply eq_bot_iff.mpr
      intro X hx
      change X = 0
      apply hu.mul_right_inj.mp
      rw [ha X hx, Matrix.mul_zero]
    rw [choiRank_mapLM_eq_finrank_span, hz, finrank_bot] at hr
    exact (lt_irrefl _ hr).elim
  · exact Matrix.mulVecLin_injective ((LinearMap.ker_eq_top.mp he).trans Matrix.mulVecLin_zero.symm)

/-- Choi rank two requires at least bond dimension two. -/
theorem two_le_bond_of_rank_two {K : α → Mat} (hr : choiRank (Kraus.mapLM K) = 2) : 2 ≤ D := by
  have hh := Submodule.finrank_le (space K)
  rw [← choiRank_mapLM_eq_finrank_span, hr, finrank_matrix, finrank_self, Fintype.card_fin] at hh
  by_contra! h
  interval_cases D <;> simp at hh

omit [Fintype α] in
/-- An anticommuting symmetry gives a sign per letter on every word. -/
theorem anticommute_word {K : α → Mat} {J : Mat} (h : ∀ i, K i * J = -(J * K i))
    (w : List α) :
    Kraus.evalWord K w * J = ((-1 : ℂ) ^ w.length) • (J * Kraus.evalWord K w) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [Kraus.evalWord_cons, List.length_cons, Matrix.mul_assoc, ih, Matrix.mul_smul,
      ← Matrix.mul_assoc, h, Matrix.neg_mul, Matrix.mul_assoc, pow_succ, mul_smul, neg_one_smul]

theorem trace_zero_of_anticommute {X J : Mat} (hu : IsUnit J) (h : X * J = -(J * X)) :
    X.trace = 0 := by
  have hh := Matrix.trace_conj hu X
  have he : J * X = -(X * J) := by rw [h, neg_neg]
  rw [he, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.mul_one, Matrix.trace_neg] at hh
  linear_combination -hh / 2

/-- **Odd-order obstruction.** Every irreducible rank-two target of
a nontrivial power admits a grading on a two-dimensional bond. -/
theorem rank_two_grading {K : α → Mat} (hK : Kraus.IsIrreducibleFamily K)
    (hr : choiRank (Kraus.mapLM K) = 2) {p : ℕ} (hp : 1 < p)
    (hdiv : IsPDivisibleChannel (Kraus.mapLM K) p) :
    D = 2 ∧ Odd p ∧ ∃ J : Mat, IsUnit J ∧ ∀ i, K i * J = -(J * K i) := by
  have hD := two_le_bond_of_rank_two hr
  let : NeZero D := ⟨by omega⟩
  obtain ⟨F, hF, he⟩ := hdiv
  have hu := isUnit_output_of_irreducible hK (by rw [hr]; decide)
  obtain ⟨hr₂, X, J, μ, hx, hj, hj₂, _, hpair⟩ :=
    rank_two_root_pair hF hp (he ▸ hr) (he ▸ hu)
  let L := ![X, J * X]
  have hblock : Kraus.mapLM (Kraus.block L p) = Kraus.mapLM K := by
    rw [Kraus.transferMap_block, show Kraus.mapLM L = F from hpair, he]
  have hi := Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM (Kraus.block L p)
    (hblock.symm ▸ Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily K hK)
  have hl := isIrreducibleFamily_of_block L p hi
  obtain ⟨hd, hj', he'⟩ := pencil_orbit hl hx hj hj₂ (by rwa [hpair])
  have ha (i : Fin 2) : L i * J = -(J * L i) := by
    fin_cases i
    · exact he'
    · change J * X * J = -(J * (J * X))
      rw [Matrix.mul_assoc, he', Matrix.mul_neg]
  have hw (i : Fin p → Fin 2) :
      Kraus.block L p i * J = ((-1 : ℂ) ^ p) • (J * Kraus.block L p i) := by
    simpa only [Kraus.block_apply, List.length_ofFn] using anticommute_word ha (List.ofFn i)
  have ho : Odd p := by
    apply Nat.not_even_iff_odd.mp
    intro hev
    exact no_commuting_matrix hi hj fun i ↦ by rw [hw, hev.neg_one_pow, one_smul]
  refine ⟨hd.antisymm hD, ho, J, hj', fun i ↦ ?_⟩
  have hm : K i ∈ space (Kraus.block L p) := by
    rw [span_eq_of_mapLM_eq hblock]
    exact Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  rw [← hc]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hw,
    ho.neg_one_pow, neg_one_smul, smul_neg, Finset.sum_neg_distrib]

end MPSTensor.LayerCut
