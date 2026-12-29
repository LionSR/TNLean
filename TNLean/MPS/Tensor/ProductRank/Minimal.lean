/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.MPS.Tensor.ProductRank.Tests
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Minimal sums of product states

No term in a minimal sum vanishes. A single covector can therefore normalize
every factor. The products are independent, so each term can be selected by
a test. No nontrivial subsum is itself a product.
-/

@[expose] public section

noncomputable section

namespace MPSTensor.ProductRank

variable {d N K : ℕ} {I : Type}

open Module Submodule

variable [Fintype I] {ψ : (Fin N → Fin d) → ℂ} {v : I → Factors N d} {c : I → ℂ}

/-- A product decomposition with as few terms as possible. -/
structure Shortest (ψ : (Fin N → Fin d) → ℂ) (c : I → ℂ) (v : I → Factors N d) : Prop where
  coeff : ∀ σ, ψ σ = ∑ i, c i * ∏ t, v i t (σ t)
  minimal : ∀ k, HasTensorRankLE ψ k → Fintype.card I ≤ k

/-- A common normalization for all terms and sites. -/
def Normalized (v : I → Factors N d) (l : Fin d → ℂ) : Prop :=
  ∀ i t, ∑ a, l a * v i t a = 1

private theorem Shortest.term_ne_zero (h : Shortest ψ c v) (i : I) :
    ∃ σ : Fin N → Fin d, c i * ∏ t, v i t (σ t) ≠ 0 := by
  classical
  by_contra! hz
  let J := Finset.univ.erase i
  have hh : HasTensorRankLE ψ (Fintype.card J) := by
    refine ⟨J, inferInstance, fun j ↦ c j, fun j ↦ v j, le_rfl, fun σ ↦ ?_⟩
    rw [h.coeff, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hz, zero_add]
    exact (Finset.sum_coe_sort J (fun j ↦ c j * ∏ t, v j t (σ t))).symm
  have hj : Fintype.card J + 1 = Fintype.card I := by
    rw [Fintype.card_coe, Finset.card_erase_add_one (Finset.mem_univ i), Finset.card_univ]
  have := h.minimal _ hh
  omega

theorem Shortest.coeff_ne_zero (h : Shortest ψ c v) (i : I) : c i ≠ 0 := by
  obtain ⟨σ, hσ⟩ := h.term_ne_zero i
  exact left_ne_zero_of_mul hσ

/-- Absorb the product of the normalization factors into the coefficient. -/
theorem Shortest.normalize (h : Shortest ψ c v) :
    ∃ (w : I → Factors N d) (b : I → ℂ) (l : Fin d → ℂ),
      Shortest ψ b w ∧ Normalized w l := by
  let F (j : I × Fin N) : Dual ℂ (Fin d → ℂ) :=
    ∑ a, v j.1 j.2 a • LinearMap.proj a
  have hF (j : I × Fin N) (x : Fin d → ℂ) : F j x = ∑ a, x a * v j.1 j.2 a := by
    simp [F, LinearMap.sum_apply, mul_comm]
  have hne (j : I × Fin N) : ∃ x, F j x ≠ 0 := by
    obtain ⟨σ, hσ⟩ := h.term_ne_zero j.1
    have ha := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) j.2 (Finset.mem_univ _)
    refine ⟨Pi.single (σ j.2) 1, ?_⟩
    simpa [hF, Pi.single_apply] using ha
  obtain ⟨l, hl⟩ := Dual.exists_forall_ne_zero_of_forall_exists F hne
  let a (i : I) (t : Fin N) := F (i, t) l
  let w (i : I) (t : Fin N) (s : Fin d) := (a i t)⁻¹ * v i t s
  refine ⟨w, fun i ↦ c i * ∏ t, a i t, l, ⟨fun σ ↦ ?_, h.minimal⟩, fun i t ↦ ?_⟩
  · rw [h.coeff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg (c i * ·) (Finset.prod_congr rfl fun t _ ↦
      (mul_inv_cancel_left₀ (hl (i, t)) (v i t (σ t))).symm)
  · simp only [w, mul_left_comm (l _) (a i t)⁻¹, ← Finset.mul_sum]
    exact (congrArg ((a i t)⁻¹ * ·) (hF (i, t) l).symm).trans (inv_mul_cancel₀ (hl _))

/-- A nontrivial sum in a shortest decomposition cannot itself be a product. -/
theorem Shortest.subsum (h : Shortest ψ c v) (S : Finset I) (b : ℂ) (z : Factors N d)
    (he : ∀ σ : Fin N → Fin d, ∑ i ∈ S, c i * ∏ t, v i t (σ t) =
      b * ∏ t, z t (σ t)) : S.card ≤ 1 := by
  classical
  let J := Finset.univ \ S
  have hs := Finset.subset_univ S
  have hm := h.minimal (Fintype.card (Option J)) (by
    refine ⟨Option J, inferInstance, fun i ↦ i.elim b (fun j ↦ c j),
      fun i ↦ i.elim z (fun j ↦ v j), le_rfl, fun σ ↦ ?_⟩
    rw [h.coeff, ← Finset.sum_sdiff hs, he, Fintype.sum_option, add_comm]
    exact congrArg (b * _ + ·) (Finset.sum_coe_sort J (fun j ↦ c j * ∏ t, v j t (σ t))).symm)
  rw [Fintype.card_option, Fintype.card_coe] at hm
  have hj : J.card + S.card = Fintype.card I := Finset.card_sdiff_add_card_eq_card hs
  omega

/-- A test on the full ring can isolate any specified term. -/
theorem Shortest.selector [DecidableEq I] (h : Shortest ψ c v) (i : I) :
    Pi.single i 1 ∈ readings v Finset.univ := by
  by_contra hn
  obtain ⟨l, hne, hl⟩ := Submodule.exists_le_ker_of_notMem hn
  let a (j : I) := l (Pi.single j 1)
  have hzero (σ : Fin N → Fin d) : ∑ j, a j * ∏ t, v j t (σ t) = 0 := by
    let x := restrict v (monomial Finset.univ σ)
    have hx : x = ∑ j, x j • Pi.single j (1 : ℂ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have h0 : l x = 0 := hl (mem_map_of_mem (monomial_mem _ _))
    rw [hx, map_sum] at h0
    simp only [map_smul, smul_eq_mul, mul_comm] at h0
    exact h0
  let b (j : I) := c j - c i / a i * a j
  have hb : Shortest ψ b v := by
    refine ⟨fun σ ↦ ?_, h.minimal⟩
    simp only [h.coeff, b, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
      hzero, mul_zero, sub_zero]
  exact hb.coeff_ne_zero i (by unfold b; rw [div_mul_cancel₀ _ hne, sub_self])

/-- Select a normalized shortest decomposition, including the empty sum. -/
theorem exists_shortest (h : HasTensorRankLE ψ K) :
    ∃ (J : Type) (_ : Fintype J) (b : J → ℂ) (w : J → Factors N d) (l : Fin d → ℂ),
      Fintype.card J ≤ K ∧ Shortest ψ b w ∧ Normalized w l := by
  classical
  have hne : ∃ k, HasTensorRankLE ψ k := ⟨K, h⟩
  obtain ⟨J, inst, a, u, hJ, he⟩ := Nat.find_spec hne
  have hm : Shortest ψ a u :=
    ⟨he, fun k hk ↦ hJ.trans (Nat.find_min' hne hk)⟩
  obtain ⟨w, b, l, hb, hl⟩ := hm.normalize
  exact ⟨J, inst, b, w, l, hb.minimal K h, hb, hl⟩

end MPSTensor.ProductRank
