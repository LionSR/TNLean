/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.Stack
import QICLean.Channel.KrausMap.KrausRank
import Mathlib.Tactic.FinCases

/-!
# Transfer matrix entries in the configuration basis

The matrix entry between two configurations factors across the independent
layers. Keeping both indices of a matrix unit records the action on coherences.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of matrix product
  states: theory and applications*, arXiv:1708.00029, Section 4.1.
-/

@[expose] public section

open Matrix Finset

namespace MPSTensor.ReflectionShift

open Refinement

variable {ι : Type*} [Fintype ι]

local notation "Cfg" => (ι → Fin 4)
local notation "Bond" => Fin (4 ^ Fintype.card ι)
local notation "Mat" => Matrix Bond Bond ℂ
local notation "End" => Module.End ℂ Mat
local notation "code" => layerEquiv ι 4

/-- Transfer matrix element from the unit indexed by \(y,y'\) to the entry at \(x,x'\). -/
noncomputable def entry (F : End) (x x' y y' : Cfg) : ℂ :=
  F (single (code y) (code y') 1) (code x) (code x')

theorem apply_eq_sum_entry [DecidableEq ι] (F : End) (X : Mat) (x x' : Cfg) :
    F X (code x) (code x') =
      ∑ y : Cfg, ∑ y' : Cfg, entry F x x' y y' * X (code y) (code y') := by
  classical
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, Matrix.sum_apply]
  refine Fintype.sum_equiv (code).symm _ _ fun i ↦ ?_
  refine Fintype.sum_equiv (code).symm _ _ fun j ↦ ?_
  simp only [entry, Equiv.apply_symm_apply]
  rw [mul_comm, ← smul_eq_mul, ← Matrix.smul_apply, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem entry_mapLM {κ : Type*} [Fintype κ] (K : κ → Mat) (x x' y y' : Cfg) :
    entry (Kraus.mapLM K) x x' y y' =
      ∑ l, K l (code x) (code y) * star (K l (code x') (code y')) := by
  rw [entry, Kraus.transferMap_apply, Matrix.sum_apply]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_apply, sum_eq_single (code y')]
  · simp [mul_single_apply_same]
  · intro j _ hj
    rw [mul_single_apply_of_ne _ _ _ _ _ hj, zero_mul]
  · simp

theorem ext_of_entry {F G : End} (h : ∀ x x' y y', entry F x x' y y' = entry G x x' y y') :
    F = G := by
  classical
  ext X i j
  obtain ⟨x, rfl⟩ := (code).surjective i
  obtain ⟨x', rfl⟩ := (code).surjective j
  simp only [apply_eq_sum_entry, h]

/-- A single layer either reflects both indices or shifts both by one. -/
noncomputable def localEntry (t : ℝ) (x x' y y' : Fin 4) : ℂ :=
  (1 - t) * (sign x * sign x') * (if y = x ∧ y' = x' then 1 else 0) +
    t * (if y = x + 1 ∧ y' = x' + 1 then 1 else 0)

theorem localEntry_stay (t : ℝ) (x x' : Fin 4) :
    localEntry t x x' x x' = (1 - t) * (sign x * sign x') := by simp [localEntry]

theorem localEntry_shift (t : ℝ) (x x' : Fin 4) :
    localEntry t x x' (x + 1) (x' + 1) = t := by simp [localEntry]

theorem localEntry_stay_ne_zero {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (x x' : Fin 4) :
    localEntry t x x' x x' ≠ 0 := by
  have hs (j : Fin 4) : sign j ≠ 0 := by fin_cases j <;> simp [sign]
  rw [localEntry_stay]
  exact mul_ne_zero (by exact_mod_cast (sub_pos.mpr ht.2).ne') (mul_ne_zero (hs _) (hs _))

theorem localEntry_diff {t : ℝ} {x x' y y' : Fin 4}
    (he : localEntry t x x' y y' ≠ 0) : y - y' = x - x' := by
  by_cases h : y = x ∧ y' = x'
  · rw [h.1, h.2]
  by_cases h' : y = x + 1 ∧ y' = x' + 1
  · rw [h'.1, h'.2, add_sub_add_right_eq_sub]
  simp [localEntry, h, h'] at he

theorem layerMatrix_single (y y' : Cfg) :
    layerMatrix (fun i ↦ single (y i) (y' i) 1) = single (code y) (code y') 1 := by
  classical
  ext i j
  obtain ⟨x, rfl⟩ := (code).surjective i
  obtain ⟨x', rfl⟩ := (code).surjective j
  simp only [layerMatrix_apply, Equiv.symm_apply_apply, single_apply, Fintype.prod_ite_zero,
    prod_const_one, forall_and, ← funext_iff, EmbeddingLike.apply_eq_iff_eq]

theorem entry_stack {t : ι → ℝ} (ht : ∀ i, t i ∈ Set.Ioo 0 1) (x x' y y' : Cfg) :
    entry (Kraus.mapLM (stack t)) x x' y y' =
      ∏ i, localEntry (t i) (x i) (x' i) (y i) (y' i) := by
  rw [entry, ← layerMatrix_single, stack, transferMap_layerProduct, layerMatrix_apply]
  simp only [Equiv.symm_apply_apply, transfer_apply (ht _), single_apply, localEntry]

variable [DecidableEq ι] {t : ι → ℝ}

/-- Transfer matrix of a single parallel step on the layers in \(A\). -/
noncomputable def partialEntry (t : ι → ℝ) (A : Finset ι) (x x' y y' : Cfg) : ℂ :=
  ∏ i, if i ∈ A then localEntry (t i) (x i) (x' i) (y i) (y' i)
    else if y i = x i ∧ y' i = x' i then 1 else 0

theorem partialEntry_stay_ne (ht : ∀ i, t i ∈ Set.Ioo 0 1) (A : Finset ι) (x x' : Cfg) :
    partialEntry t A x x' x x' ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ ↦ ?_
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi]
    exact localEntry_stay_ne_zero (ht i) _ _
  · simp [hi]

theorem entry_stack_shift_ne (ht : ∀ i, t i ∈ Set.Ioo 0 1) (x x' : Cfg) (j : ι) :
    entry (Kraus.mapLM (stack t)) x x' (x + Pi.single j 1) (x' + Pi.single j 1) ≠ 0 := by
  rw [entry_stack ht]
  refine prod_ne_zero_iff.mpr fun i _ ↦ ?_
  by_cases hi : i = j
  · subst j
    simp only [Pi.add_apply, Pi.single_eq_same, localEntry_shift]
    exact Complex.ofReal_ne_zero.mpr (ht i).1.ne'
  · simpa [hi] using localEntry_stay_ne_zero (ht i) (x i) (x' i)

end MPSTensor.ReflectionShift
