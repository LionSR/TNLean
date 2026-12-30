/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.BondGap
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring

/-!
# Isometric factors of a split physical map

The two column Gram matrices multiply to the identity on the joint
register. Their scalar normalizations cancel and each register can
therefore be encoded isometrically.
-/

@[expose] public section

open Matrix Finset

namespace MPSTensor.LayerCut

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]

variable {W : Matrix (α × β) (ι → Fin 2) ℂ} {A : Finset ι}

private theorem gram_product (hW : Wᴴ * W = 1)
    {L : Matrix α (A → Fin 2) ℂ} {R : Matrix β (↥Aᶜ → Fin 2) ℂ}
    (h : ∀ a b x, W (a, b) x = L a (registers A x).1 * R b (registers A x).2)
    (i j : A → Fin 2) (k l : ↥Aᶜ → Fin 2) :
    (Lᴴ * L) i j * (Rᴴ * R) k l = (1 : Matrix _ _ ℂ) i j * (1 : Matrix _ _ ℂ) k l := by
  let x := (registers A).symm (i, k)
  let y := (registers A).symm (j, l)
  have hxy : (1 : Matrix _ _ ℂ) x y =
      (1 : Matrix _ _ ℂ) i j * (1 : Matrix _ _ ℂ) k l := by
    simp [Matrix.one_apply, x, y, ← ite_and, and_comm]
  rw [← hxy, ← hW]
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, h, star_mul, x, y,
    Equiv.apply_symm_apply, sum_mul_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  ring

/-- A split isometry is a product of two isometries after regrouping the
input qubits. The input to either factor may consist of zero qubits. -/
theorem Splits.isometries (h : Splits W A) (hW : Wᴴ * W = 1) :
    ∃ (L : Matrix α (A → Fin 2) ℂ) (R : Matrix β (↥Aᶜ → Fin 2) ℂ),
      Lᴴ * L = 1 ∧ Rᴴ * R = 1 ∧
      ∀ a b x, W (a, b) x = L a (registers A x).1 * R b (registers A x).2 := by
  obtain ⟨L, R, h⟩ := h
  have hg := gram_product (A := A) (L := L) (R := R) hW h
  let c := (Real.sqrt (∑ b, Complex.normSq (R b 0)) : ℂ)
  have hc : star c * c = (Rᴴ * R) 0 0 := by
    simp only [c, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sum_nonneg fun b _ ↦ Complex.normSq_nonneg _), Complex.ofReal_sum,
      Complex.normSq_eq_conj_mul_self, Matrix.mul_apply, conjTranspose_apply]
  have hn : c ≠ 0 := by
    intro h0
    have := hg 0 0 0 0
    simp [← hc, h0] at this
  have hL : (c • L)ᴴ * (c • L) = 1 := by
    ext i j
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, Matrix.smul_apply,
      smul_eq_mul, mul_comm, hg, one_apply_eq, mul_one]
  have h' (a b x) :
      W (a, b) x = (c • L) a (registers A x).1 * (c⁻¹ • R) b (registers A x).2 := by
    change W (a, b) x =
      c * L a (fun i ↦ x i.val) * (c⁻¹ * R b (fun i ↦ x i.val))
    rw [h, mul_mul_mul_comm, mul_inv_cancel₀ hn, one_mul]
  refine ⟨c • L, c⁻¹ • R, hL, ?_, h'⟩
  ext k l
  simpa only [hL, one_apply_eq, one_mul] using gram_product hW h' 0 0 k l

end MPSTensor.LayerCut
