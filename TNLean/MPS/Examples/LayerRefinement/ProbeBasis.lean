/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.Stack
public import TNLean.MPS.FundamentalTheorem.Refinement.ProbeGrid
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# The four product probes on a layer

The relative unitary of the two physical letters has the four roots of
\(-1\) as its spectrum. Independent changes of basis on the two virtual
legs put the slices into diagonal form. Both bases stay nonsingular
through the singular transfer parameter \(t=1/2\).

## References

* M. M. Wolf, J. I. Cirac, *Dividing quantum channels*,
  arXiv:math-ph/0611057, Section IV.
-/

@[expose] public section

open Matrix Finset

namespace MPSTensor.ReflectionShift

open Refinement LayerCut

local notation "Site" => Matrix (Fin 4) (Fin 4) ℂ

private theorem eigenvalues :
    ∃ w : Fin 4 → ℂ, Function.Injective w ∧ ∀ i, w i ^ 4 = -1 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (by decide : 0 < 4)
  have hn : a ≠ 0 := by intro h; simp [h] at ha
  refine ⟨fun i ↦ a * clock i, fun i j h ↦ ?_, fun i ↦ ?_⟩
  · have he := mul_left_cancel₀ hn h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [clock, Complex.ext_iff] at he
  · rw [mul_pow, ha]
    fin_cases i <;> norm_num [clock, pow_succ, Complex.I_mul_I]

private theorem denominators {a b : ℝ} (ha : a ≠ 0) {z : ℂ} (hz : z ^ 4 = -1) :
    (a : ℂ) + b * z ≠ 0 := by
  intro he
  have h := congrArg (· ^ 4) (eq_neg_of_add_eq_zero_right he)
  rw [mul_pow, hz, show (-(a : ℂ)) ^ 4 = (a : ℂ) ^ 4 by ring] at h
  rw [mul_neg_one] at h
  norm_cast at h
  nlinarith [pow_pos (sq_pos_of_ne_zero ha) 2, sq_nonneg (b ^ 2)]

/-- Independent changes of virtual basis expose four distinct qubit rays. -/
theorem probe_basis {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ∃ (U V : Site) (z : Fin 4 → ℂ), IsUnit U ∧ IsUnit V ∧ Function.Injective z ∧
      ∀ c : Fin 2, U * tensor t c * V = diagonal fun x ↦ if c = 0 then 1 - z x else z x := by
  obtain ⟨w, hw, hroot⟩ := eigenvalues
  let a := Real.sqrt (1 - t)
  let b := Real.sqrt t
  have ha : a ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)).ne'
  have hb : b ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
  let d (x : Fin 4) := (a : ℂ) + b * w x
  let z (x : Fin 4) := (b : ℂ) * w x / d x
  have hd (x) : d x ≠ 0 := denominators ha (hroot x)
  let H := (vandermonde w)ᵀ
  have hH : IsUnit H := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_transpose]
    exact det_vandermonde_ne_zero_iff.mpr hw
  let V := diagonal sign * H
  have hv : IsUnit V := by
    refine IsUnit.mul (isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ ?_)) hH
    fin_cases i <;> norm_num [sign]
  obtain ⟨M, hM⟩ := hH.mul (isUnit_diagonal.mpr (Pi.isUnit_iff.mpr
    fun i ↦ isUnit_iff_ne_zero.mpr (hd i)))
  refine ⟨↑M⁻¹, V, z, Units.isUnit _, hv, ?_, fun c ↦ ?_⟩
  · intro i j he
    have he' := (div_eq_div_iff (hd i) (hd j)).mp he
    apply hw
    apply mul_left_cancel₀ (show (a : ℂ) * b ≠ 0 by exact_mod_cast mul_ne_zero ha hb)
    unfold d at he'
    linear_combination he'
  · rw [Matrix.mul_assoc]
    apply (Units.mul_right_inj M).mp
    rw [Units.mul_inv_cancel_left, hM]
    ext i j
    have hs : sign i * sign i = 1 := by fin_cases i <;> norm_num [sign]
    fin_cases c
    · change (((a : ℂ) • diagonal sign) * V) i j =
        ((H * diagonal d) * diagonal (fun x ↦ 1 - z x)) i j
      simp only [V, Matrix.smul_mul, diagonal_mul, Matrix.smul_apply, smul_eq_mul, mul_diagonal]
      rw [← mul_assoc (sign i), hs, one_mul]
      change (a : ℂ) * H i j = H i j * d j * (1 - z j)
      unfold z
      field_simp [hd]
      unfold d
      ring
    · have hv' : V (i + 1) j = H i j * w j := by
        fin_cases i <;>
          norm_num [V, diagonal_mul, H, vandermonde_apply, sign,
            show (3 : Fin 4) + 1 = 0 by decide, ← pow_succ, hroot]
        ring
      change (((b : ℂ) • (1 : Site).submatrix (Equiv.addRight 1) id) * V) i j =
        ((H * diagonal d) * diagonal z) i j
      simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_diagonal]
      have hrow : ((1 : Site).submatrix (Equiv.addRight 1) id * V) i j = V (i + 1) j := by
        simp [Matrix.mul_apply, Matrix.one_apply]
      rw [hrow, hv']
      change (b : ℂ) * (H i j * w j) = H i j * d j * z j
      unfold z
      field_simp [hd]

variable {ι α β : Type*} [Fintype ι]

local notation "Bits" => (ι → Fin 2)
local notation "Bond" => Fin (4 ^ Fintype.card ι)
local notation "Mat" => Matrix Bond Bond ℂ
local notation "code" => layerEquiv ι 4

/-- Letter of the stack with the qubits separately labelled. -/
noncomputable def bitTensor (t : ι → ℝ) (c : Bits) : Mat :=
  stack t (layerEquiv ι 2 c)

theorem bitTensor_eq (t : ι → ℝ) (c : Bits) :
    bitTensor t c = layerMatrix fun i ↦ tensor (t i) (c i) := by
  simp [bitTensor, stack, layerProduct]

variable {t : ι → ℝ}

private theorem stack_probe_basis (ht : ∀ i, t i ∈ Set.Ioo 0 1) :
    ∃ (U V : Mat) (z : ι → Fin 4 → ℂ),
      IsUnit U ∧ IsUnit V ∧ (∀ i, Function.Injective (z i)) ∧
        ∀ c, U * bitTensor t c * V =
          diagonal fun x ↦ probe (fun i ↦ z i ((code).symm x i)) c := by
  choose P Q z hp hq hz he using fun i ↦ probe_basis (ht i)
  refine ⟨_, _, z, isUnit_layerMatrix hp, isUnit_layerMatrix hq, hz, fun c ↦ ?_⟩
  simp only [bitTensor_eq, layerMatrix_mul, he, layerMatrix_diagonal, probe]

/-- Diagonal product coordinates for the individually labelled qubits. -/
theorem bitTensor_grid (ht : ∀ i, t i ∈ Set.Ioo 0 1) :
    ∃ (P Q : Matˣ) (z : Bond → ι → ℂ),
      CoversGrid z ∧ bitTensor t = gridTensor (P : Mat) (Q : Mat) z := by
  obtain ⟨U, V, z, ⟨P, hP⟩, ⟨Q, hQ⟩, hz, he⟩ := stack_probe_basis ht
  subst U V
  refine ⟨P⁻¹, Q⁻¹, fun x i ↦ z i ((code).symm x i), ?_, ?_⟩
  · refine ⟨fun i ↦ univ.image (z i), fun i ↦ ?_, fun y hy ↦ ?_⟩
    · rw [card_image_of_injective _ (hz i), card_univ, Fintype.card_fin]
      decide
    · choose x hx using fun i ↦ (mem_image.mp (hy i)).imp fun _ h ↦ h.2
      exact ⟨code x, funext fun i ↦ by simp [hx]⟩
  · funext c
    rw [gridTensor, ← he]
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Units.inv_mul_cancel_left]

variable [DecidableEq ι]

/-- The diagonal representation realizes the full grid of four rays per layer. -/
theorem hasProductGrid_stack (ht : ∀ i, t i ∈ Set.Ioo 0 1) :
    HasProductGrid ι (Kraus.mapLM (stack t)) := by
  obtain ⟨P, Q, z, hz, he⟩ := bitTensor_grid ht
  refine ⟨P, Q, z, hz, ?_⟩
  rw [← he, ← Kraus.mapLM_equiv (layerEquiv ι 2).symm]
  rfl

/-- One stack site encoded in two arbitrary physical registers. -/
noncomputable def encoded (t : ι → ℝ) (W : Matrix (α × β) Bits ℂ) (a : α) (b : β) : Mat :=
  ∑ c, W (a, b) c • bitTensor t c

/-- The minimum intermediate bond is exactly the sum of the output ranks
on a grid of distinct local rays determined by the tensor. -/
theorem exists_probe_cost [Finite β] (ht : ∀ i, t i ∈ Set.Ioo 0 1) :
    ∃ z : ι → Fin 4 → ℂ, (∀ i, Function.Injective (z i)) ∧
      ∀ (W : Matrix (α × β) Bits ℂ) r, FitsBond (encoded t W) r ↔ cost W z ≤ r := by
  obtain ⟨U, V, z, hu, hv, hz, he⟩ := stack_probe_basis ht
  exact ⟨z, hz, fitsBond_iff_cost hu hv (code) z he⟩

/-- **Two-site rigidity and a gap in bond dimension.** An arbitrary physical
isometry on a stack fits a cut of size below \(4^k+2^k\) exactly when it
assigns whole qubits to the two sides and the bond has size at least \(4^k\).
The tensors on the two sides need not agree or have the same alphabet. -/
theorem fitsBond_encoded_iff [Fintype α] [Fintype β] (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    {W : Matrix (α × β) Bits ℂ} (hW : Wᴴ * W = 1) {r : ℕ}
    (hr : r < 4 ^ Fintype.card ι + 2 ^ Fintype.card ι) :
    FitsBond (encoded t W) r ↔ 4 ^ Fintype.card ι ≤ r ∧ ∃ A, Splits W A := by
  obtain ⟨z, hz, he⟩ := exists_probe_cost (α := α) (β := β) ht
  rw [he]
  by_cases h : ∃ A, Splits W A
  · obtain ⟨A, hA⟩ := h
    rw [cost_eq_of_splits hW z hA, and_iff_left (show ∃ A, Splits W A from ⟨A, hA⟩)]
  · exact iff_of_false ((hr.trans_le (cost_gap hW hz h)).not_ge) (fun hc ↦ h hc.2)

end MPSTensor.ReflectionShift
