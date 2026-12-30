/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.BondGap
public import QICLean.Channel.KrausMap.KrausRank
import QICLean.Algebra.Matrix.RankOneFactorization
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-!
# Diagonal tensors containing a product grid

In independent bases on the two virtual legs, each diagonal entry is a
product probe on a physical qubit register. It is enough that these probes
include a grid of three distinct rays per qubit. Extra probes, repeated
entries and arbitrary invertible transformations of the virtual legs are
allowed. In particular there is no normalization or unitality requirement.

## References

* M. M. Wolf, J. I. Cirac, *Dividing quantum channels*,
  arXiv:math-ph/0611057, Section IV.
-/

@[expose] public section

open Matrix Finset

namespace MPSTensor.LayerCut

variable {ι α β ν : Type*} {D : ℕ}

/-- The list of settings contains every point of a grid with at least
three distinct entries along each axis. -/
def CoversGrid (z : ν → ι → ℂ) : Prop :=
  ∃ S : ι → Finset ℂ, (∀ i, 3 ≤ (S i).card) ∧
    ∀ y : ι → ℂ, (∀ i, y i ∈ S i) → ∃ x, z x = y

theorem CoversGrid.restrict {z : ν → ι → ℂ} (h : CoversGrid z) (A : Finset ι) :
    CoversGrid (fun x (i : A) ↦ z x i.val) := by
  classical
  obtain ⟨S, hS, hs⟩ := h
  refine ⟨fun i ↦ S i.val, fun i ↦ hS i.val, fun y hy ↦ ?_⟩
  choose w hw using fun i ↦ card_pos.mp ((by decide : 0 < 3).trans_le (hS i))
  let v (i : ι) := if h : i ∈ A then y ⟨i, h⟩ else w i
  have hv (i) : v i ∈ S i := by
    unfold v
    split
    · exact hy _
    · exact hw _
  obtain ⟨x, hx⟩ := hs v hv
  exact ⟨x, funext fun i ↦ by simp [hx, v, i.property]⟩

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "End" => Module.End ℂ Mat
local notation "Bits" => (ι → Fin 2)

variable [Fintype ι]

/-- Diagonal probe slices in arbitrary virtual bases. -/
noncomputable def gridTensor (P Q : Mat) (z : Fin D → ι → ℂ) (c : Bits) : Mat :=
  P * diagonal (fun x ↦ probe (z x) c) * Q

variable [DecidableEq ι]

/-- A CP map admitting a diagonal tensor representation on a register of
qubits whose probes contain a product grid. -/
def HasProductGrid (ι : Type*) [Fintype ι] [DecidableEq ι] (E : End) : Prop :=
  ∃ (P Q : Matˣ) (z : Fin D → ι → ℂ), CoversGrid z ∧
    E = Kraus.mapLM (gridTensor (P : Mat) (Q : Mat) z)

theorem sum_gridTensor (P Q : Mat) (z : Fin D → ι → ℂ) :
    ∑ c, gridTensor P Q z c = P * Q := by
  have he : ∑ c, diagonal (fun x ↦ probe (z x) c) = (1 : Mat) := by
    ext x y
    by_cases h : x = y
    · subst y
      rw [Matrix.sum_apply, Matrix.one_apply_eq]
      simp only [diagonal_apply_eq, probe]
      rw [← Fintype.prod_sum (fun i (c : Fin 2) ↦ if c = 0 then 1 - z x i else z x i)]
      simp [Fin.sum_univ_two]
    · simp [Matrix.sum_apply, h]
  simp only [gridTensor, ← Matrix.sum_mul, ← Matrix.mul_sum, he, Matrix.mul_one]

theorem gridTensor_split (P Q : Mat) (z : Fin D → ι → ℂ) (A : Finset ι) (c : Bits) :
    gridTensor P Q z c =
      gridTensor P 1 (fun x (i : A) ↦ z x i.val) (registers A c).1 *
      gridTensor 1 Q (fun x (i : ↥Aᶜ) ↦ z x i.val) (registers A c).2 := by
  simp only [gridTensor, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc]
  rw [Matrix.mul_assoc P (diagonal _) (diagonal _), diagonal_mul_diagonal]
  simp only [probe_restrict]

omit [DecidableEq ι] in
theorem linearIndependent_gridTensor (P Q : Matˣ) {z : Fin D → ι → ℂ}
    (hz : CoversGrid z) : LinearIndependent ℂ (gridTensor (P : Mat) (Q : Mat) z) := by
  classical
  obtain ⟨S, hs, h⟩ := hz
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply eq_zero_of_probe_sum S (fun i ↦ (by decide : 2 ≤ 3).trans (hs i)) c
  intro y hy
  obtain ⟨x, rfl⟩ := h y hy
  have he := congrArg (fun M ↦ (↑P⁻¹ : Mat) * M * (↑Q⁻¹ : Mat)) hc
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, gridTensor,
    Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Units.inv_mul_cancel_left,
    Matrix.mul_zero, Matrix.zero_mul] at he
  simpa [Matrix.sum_apply] using congrArg (fun M ↦ M x x) he

/-- Every qubit contributes a factor two to the Choi rank. -/
theorem HasProductGrid.choiRank {E : End} (h : HasProductGrid ι E) :
    Channel.choiRank E = 2 ^ Fintype.card ι := by
  obtain ⟨P, Q, z, hz, rfl⟩ := h
  rw [Channel.choiRank_mapLM_eq_finrank_span, finrank_span_eq_card
    (linearIndependent_gridTensor P Q hz)]
  simp

/-- For arbitrary virtual dimension, the minimum cut size equals the sum of
the ranks of the probe outputs, including all repetitions. -/
theorem fitsBond_gridTensor_iff [Finite β] (P Q : Matˣ) (z : Fin D → ι → ℂ)
    (W : Matrix (α × β) Bits ℂ) (r : ℕ) :
    FitsBond (fun a b ↦ ∑ c, W (a, b) c • gridTensor (P : Mat) (Q : Mat) z c) r ↔
      ∑ x, (output W (z x)).rank ≤ r := by
  refine fitsBond_iff_sum_rank (P⁻¹).isUnit (Q⁻¹).isUnit (fun x ↦ output W (z x))
    (fun a b ↦ ?_) _
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, gridTensor,
    Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Units.inv_mul_cancel_left]
  ext x y
  by_cases h : x = y
  · subst y
    simp [Matrix.sum_apply, output]
  · simp [Matrix.sum_apply, h]

theorem exists_splits_of_fitsBond [Fintype α] [Fintype β] (P Q : Matˣ)
    {z : Fin D → ι → ℂ} (hz : CoversGrid z) {W : Matrix (α × β) Bits ℂ} (hW : Wᴴ * W = 1)
    (h : FitsBond (fun a b ↦ ∑ c, W (a, b) c • gridTensor (P : Mat) (Q : Mat) z c) D) :
    ∃ A, Splits W A := by
  have hr := (fitsBond_gridTensor_iff P Q z W D).mp h
  have hlo (x) (_ : x ∈ univ) : 1 ≤ (output W (z x)).rank := rank_output_pos hW _
  have he := (sum_eq_sum_iff_of_le hlo).mp ((sum_le_sum hlo).antisymm (by simpa using hr))
  obtain ⟨S, hs, hh⟩ := hz
  apply exists_splits_of_grid S hs
  intro y hy
  obtain ⟨x, rfl⟩ := hh y hy
  exact Matrix.cross_mul_eq_of_rank_le_one _ (he x (mem_univ _)).ge

end MPSTensor.LayerCut
