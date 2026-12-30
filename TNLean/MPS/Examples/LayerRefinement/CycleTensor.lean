/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.Symmetry
import QICLean.Channel.KrausMap.KrausMap
import Mathlib.Tactic.Ring

/-!
# Tensors realizing the cyclic form of the roots

In one step, apply the local transfer on the marked layers and permute the
coordinates. A diagonal character supplies the phase. Inactive layers are
padded by a zero letter, so the physical alphabet has its original size.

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

local notation "Site" => Matrix (Fin 4) (Fin 4) ℂ

variable [DecidableEq ι] {t : ι → ℝ}

/-- The fine tensor for a permutation, a set of marked layers and a phase. -/
noncomputable def cycleTensor (t : ι → ℝ) (σ : Equiv.Perm ι) (A : Finset ι)
    (χ : AddChar Cfg ℂ) : MPSTensor (2 ^ Fintype.card ι) (4 ^ Fintype.card ι) :=
  fun l ↦ Matrix.of fun i j ↦ χ ((code).symm i) *
    layerProduct (marked t A) l i (code ((reorder σ).symm ((code).symm j)))

omit [Fintype ι] [DecidableEq ι] in
theorem character_pow_four (χ : AddChar Cfg ℂ) (x : Cfg) : χ x ^ 4 = 1 := by
  have h : 4 • x = (0 : Cfg) := by
    funext i
    exact (show ∀ k : Fin 4, (4 : ℕ) • k = 0 by decide) _
  rw [← AddChar.map_nsmul_eq_pow, h, AddChar.map_zero_eq_one]

omit [Fintype ι] [DecidableEq ι] in
theorem character_sub (χ : AddChar Cfg ℂ) (x y : Cfg) :
    χ (x - y) = χ x * star (χ y) := by
  have h := Complex.norm_eq_one_of_pow_eq_one (character_pow_four χ y) (by decide)
  rw [AddChar.map_sub_eq_div, div_eq_mul_inv, Complex.star_def,
    Complex.inv_eq_conj h]

theorem entry_cycleTensor (ht : ∀ i, t i ∈ Set.Ioo 0 1) (σ : Equiv.Perm ι) (A : Finset ι)
    (χ : AddChar Cfg ℂ) (x x' y y' : Cfg) :
    entry (Kraus.mapLM (cycleTensor t σ A χ)) x x' (reorder σ y) (reorder σ y') =
      χ (x - x') * partialEntry t A x x' y y' := by
  rw [← entry_marked ht, entry_mapLM, entry_mapLM, character_sub, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  simp only [cycleTensor, Matrix.of_apply, Equiv.symm_apply_apply, star_mul]
  ring

/-- Each nonzero transition preserves the difference of the two configurations. -/
theorem partialEntry_sub {A : Finset ι} {x x' y y' : Cfg}
    (h : partialEntry t A x x' y y' ≠ 0) : y - y' = x - x' := by
  funext i
  have hi := prod_ne_zero_iff.mp h i (mem_univ i)
  change y i - y' i = x i - x' i
  by_cases ha : i ∈ A
  · rw [ite_eq_left ha] at hi
    exact localEntry_diff hi
  · have hj : y i = x i ∧ y' i = x' i := by
      by_contra hh
      simp [ha, hh] at hi
    rw [hj.1, hj.2]

/-- Transport a matrix given in permuted coordinates, carrying a phase
depending only on the difference of its indices. -/
theorem cycleTensor_transform (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    (σ : Equiv.Perm ι) (A : Finset ι) (χ : AddChar Cfg ℂ) (ψ : Cfg → ℂ) (M N : Mat)
    (h : ∀ y y', N (code (reorder σ y)) (code (reorder σ y')) =
      ψ (y - y') * M (code y) (code y')) (x x' : Cfg) :
    Kraus.mapLM (cycleTensor t σ A χ) N (code x) (code x') =
      χ (x - x') * ψ (x - x') * onLayers t A M (code x) (code x') := by
  rw [apply_eq_sum_entry, apply_eq_sum_entry (onLayers _ _), mul_sum]
  refine Fintype.sum_equiv (reorder σ).symm _ _ fun j ↦ ?_
  obtain ⟨y, rfl⟩ := (reorder σ).surjective j
  rw [Equiv.symm_apply_apply, mul_sum]
  refine Fintype.sum_equiv (reorder σ).symm _ _ fun j' ↦ ?_
  obtain ⟨y', rfl⟩ := (reorder σ).surjective j'
  rw [Equiv.symm_apply_apply, entry_cycleTensor ht, h, onLayers, entry_marked ht]
  by_cases he : partialEntry t A x x' y y' = 0
  · simp [he]
  · rw [partialEntry_sub he]
    ring

/-- Every choice of permutation, active set and character fixes the identity. -/
theorem cycleTensor_one (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    (σ : Equiv.Perm ι) (A : Finset ι) (χ : AddChar Cfg ℂ) :
    Kraus.mapLM (cycleTensor t σ A χ) 1 = 1 := by
  ext i j
  obtain ⟨x, rfl⟩ := (code).surjective i
  obtain ⟨y, rfl⟩ := (code).surjective j
  rw [cycleTensor_transform ht σ A χ (fun _ ↦ 1) 1 1
    (fun z w ↦ by simp [Matrix.one_apply]), onLayers_one ht]
  by_cases hx : x = y <;> simp [Matrix.one_apply, hx]

/-- The cyclic tensor is a channel without imposing a power condition. -/
theorem isChannel_cycleTensor (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    (σ : Equiv.Perm ι) (A : Finset ι) (χ : AddChar Cfg ℂ) :
    IsChannel (Kraus.mapLM (cycleTensor t σ A χ)) := by
  refine ⟨Kraus.isCPMap_mapLM _, fun X ↦ ?_⟩
  let T := (code).symm.trans ((reorder σ).trans (code))
  let Y := X.submatrix T T
  have hy (x y : Cfg) : X (code (reorder σ x)) (code (reorder σ y)) =
      1 * Y (code x) (code y) := by simp [T, Y]
  have he : trace (Kraus.mapLM (cycleTensor t σ A χ) X) = trace (onLayers t A Y) := by
    refine sum_congr rfl fun i _ ↦ ?_
    obtain ⟨x, rfl⟩ := (code).surjective i
    simp only [Matrix.diag_apply, cycleTensor_transform ht σ A χ (fun _ ↦ 1) Y X hy,
      sub_self, AddChar.map_zero_eq_one, one_mul]
  rw [he, (isChannel_onLayers ht A).tp]
  exact Fintype.sum_equiv T _ _ fun _ ↦ rfl

/-- Action on a product matrix carrying an arbitrary function of the difference
of its indices. This function is transported by the permutation. -/
theorem cycleTensor_apply (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    (σ : Equiv.Perm ι) (A : Finset ι) (χ : AddChar Cfg ℂ) (ψ : Cfg → ℂ)
    (X : ι → Site) (M : Mat)
    (hM : ∀ y y', M (code y) (code y') = ψ (y - y') * ∏ i, X i (y i) (y' i))
    (x x' : Cfg) :
    Kraus.mapLM (cycleTensor t σ A χ) M (code x) (code x') =
      χ (x - x') * ψ (reorder σ (x - x')) *
        ∏ i, Kraus.mapLM (marked t A i) (X (σ.symm i)) (x i) (x' i) := by
  let Y := layerMatrix (fun i ↦ X (σ.symm i))
  have hY (y y' : Cfg) :
      Y (code y) (code y') = ∏ i, X i (reorder σ y i) (reorder σ y' i) := by
    unfold Y
    rw [layerMatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact Fintype.prod_equiv σ.symm _ _ fun i ↦ by simp [reorder_apply]
  have hval : Kraus.mapLM (layerProduct (marked t A)) Y (code x) (code x') =
      ∏ i, Kraus.mapLM (marked t A i) (X (σ.symm i)) (x i) (x' i) := by
    unfold Y
    rw [transferMap_layerProduct, layerMatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [← hval]
  exact cycleTensor_transform ht σ A χ (ψ ∘ reorder σ) Y M
    (fun y y' ↦ by rw [hM, hY]; rfl) x x'

end MPSTensor.ReflectionShift
