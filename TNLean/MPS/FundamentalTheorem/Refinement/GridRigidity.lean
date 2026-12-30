/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.GridFactors
import QICLean.Channel.KrausMap.KrausFreedom
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Recovering the cut from a single factor

The left factor of a product grid determines the partition and the
intermediate change of basis up to one overall phase. Comparing two
minimal Kraus representations identifies the register by the fibers
of its product probes. A linear operator fixing every probe ray is a
scalar, even if the transfer map is singular.

## References

* M. M. Wolf, J. I. Cirac, *Dividing quantum channels*,
  arXiv:math-ph/0611057, Section IV.
-/

@[expose] public section

open Matrix Finset

namespace MPSTensor.LayerCut

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "End" => Module.End ℂ Mat

omit [Fintype ι] [DecidableEq ι] in
private theorem CoversGrid.subset_of_fibers {z : Fin D → ι → ℂ} (hz : CoversGrid z)
    {A B : Finset ι} (h : ∀ x y, (∀ i ∈ B, z x i = z y i) → ∀ i ∈ A, z x i = z y i) :
    A ⊆ B := by
  classical
  obtain ⟨S, hs, hS⟩ := hz
  choose w hw using fun i ↦ card_pos.mp ((by decide : 0 < 3).trans_le (hs i))
  intro i hi
  by_contra hn
  obtain ⟨a, ha, hne⟩ := exists_mem_ne ((by decide : 1 < 3).trans_le (hs i)) (w i)
  let u (j : ι) := if j = i then a else w j
  obtain ⟨x, hx⟩ := hS u fun j ↦ by by_cases hj : j = i <;> simp [hj, u, ha, hw]
  obtain ⟨y, hy⟩ := hS w hw
  have he := h x y (fun j hj ↦ by
    have hj' : j ≠ i := fun he ↦ hn (he ▸ hj)
    simp [hx, hy, u, hj']) i hi
  exact hne (by simpa [hx, hy, u] using he)

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

private theorem probe_transport (P U V : Matˣ)
    {f : Fin D → α → ℂ} {g : Fin D → β → ℂ} (hf : CoversGrid f) (hg : CoversGrid g)
    (he : Kraus.mapLM (gridTensor (P : Mat) (U : Mat) f) =
      Kraus.mapLM (gridTensor (P : Mat) (V : Mat) g)) :
    Fintype.card α = Fintype.card β ∧
      ∃ (W : Matrix (α → Fin 2) (β → Fin 2) ℂ) (w : Fin D → ℂ), Wᴴ * W = 1 ∧
        (∀ a, gridTensor (P : Mat) (U : Mat) f a =
          ∑ b, W a b • gridTensor (P : Mat) (V : Mat) g b) ∧
        (∀ x, w x ≠ 0) ∧
        ∀ x a, ∑ b, W a b * probe (g x) b = w x * probe (f x) a := by
  have hr := congrArg Channel.choiRank he
  rw [Channel.choiRank_mapLM_eq_finrank_span, Channel.choiRank_mapLM_eq_finrank_span,
    finrank_span_eq_card (linearIndependent_gridTensor P U hf),
    finrank_span_eq_card (linearIndependent_gridTensor P V hg)] at hr
  obtain ⟨W, hW, hw⟩ := kraus_rectangular_freedom' _ _ (fun X ↦ LinearMap.congr_fun he X) hr.ge
  let w (x : Fin D) := ((U : Mat) * (↑V⁻¹ : Mat)) x x
  have hm (x : Fin D) (a : α → Fin 2) :
      ∑ b, W a b * probe (g x) b = w x * probe (f x) a := by
    have h := congrArg (fun M ↦ ((↑P⁻¹ : Mat) * M * (↑V⁻¹ : Mat)) x x) (hw a)
    simp only [gridTensor, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, Matrix.mul_one, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, diagonal_mul, diagonal_apply_eq] at h
    rw [mul_comm]
    exact h.symm
  refine ⟨?_, W, w, hW, hw, fun x hx ↦ ?_, hm⟩
  · apply (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective
    simpa using hr
  · have h : W *ᵥ probe (g x) = 0 := by
      funext a
      simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, hx, zero_mul] using hm x a
    apply probe_ne_zero (g x)
    have h' := congrArg (Wᴴ *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec, Matrix.mulVec_zero] at h'

omit [Fintype ι] in
/-- **A single left factor identifies the cut.** With the outer basis
fixed, its active set is unique and the intermediate basis is determined
up to multiplication by a scalar phase. -/
theorem gridTensor_left_unique (P U V : Matˣ) {z : Fin D → ι → ℂ}
    (hz : CoversGrid z) {A B : Finset ι}
    (he : Kraus.mapLM (gridTensor (P : Mat) (U : Mat) fun x (i : A) ↦ z x i.val) =
      Kraus.mapLM (gridTensor (P : Mat) (V : Mat) fun x (i : B) ↦ z x i.val)) :
    A = B ∧ ∃ c : ℂ, star c * c = 1 ∧ (U : Mat) = c • (V : Mat) := by
  obtain ⟨hc, W, w, hW, hw, hn, ht⟩ := probe_transport P U V (hz.restrict A) (hz.restrict B) he
  have hab : A = B := by
    apply eq_of_subset_of_card_le _ (by simpa using hc.ge)
    apply hz.subset_of_fibers
    intro x y h
    have hxy : (fun i : B ↦ z x i.val) = (fun i : B ↦ z y i.val) :=
      funext fun i ↦ h _ i.property
    have hp (a : A → Fin 2) :
        w x * probe (fun i : A ↦ z x i.val) a = w y * probe (fun i : A ↦ z y i.val) a := by
      rw [← ht x a, ← ht y a, hxy]
    have heq : w x = w y := by
      simpa only [← mul_sum, sum_probe, mul_one] using sum_congr (s₁ := univ) rfl (fun a _ ↦ hp a)
    intro i hi
    exact congrFun (probe_injective <| funext fun a ↦ mul_left_cancel₀ (hn x)
      ((hp a).trans (by rw [heq]))) (⟨i, hi⟩ : A)
  subst B
  obtain ⟨S, hs, hS⟩ := hz.restrict A
  obtain ⟨c, rfl⟩ := scalar_of_probe_modes S hs W (by
    intro y hy
    obtain ⟨x, rfl⟩ := hS y hy
    exact ⟨w x, ht x⟩)
  refine ⟨rfl, c, ?_, ?_⟩
  · simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M ↦ M 0 0) hW
  · have h := sum_congr (s₁ := univ) rfl fun a _ ↦ hw a
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_smul, zero_smul, sum_ite_eq, mem_univ, ite_true, sum_gridTensor, ← Finset.smul_sum] at h
    exact P.isUnit.mul_right_inj.mp (by rw [Matrix.mul_smul]; exact h)

end MPSTensor.LayerCut
