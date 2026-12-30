/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WStateRadial

/-!
# Exact quantization for the interacting two-particle minimum

A cosine centred at half the circumference solves the free radial
equation. The contact value imposes one scalar boundary equation.
For every coupling in `[-2,2]` its unique physical root gives the
least energy, from the attractive ferromagnetic point through the
free case to a repulsive endpoint. A continuous coupling depending
on the wave number will also be useful for gap optimization.
-/

@[expose] public section

noncomputable section

open Matrix Real ManyBody ManyBody.Fermion Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

variable {N : ℕ} {δ θ φ : ℝ}

/-- Boundary residual at twice the adjacent-pair potential `δ`.
Physical solutions have `0 ≤ θ ≤ π/(N-1)`. -/
def quantization (N : ℕ) (δ θ : ℝ) : ℝ :=
  cos (N / 2 * θ) + δ / 2 * cos ((N / 2 - 1) * θ)

/-- Reflection-symmetric relative wave, with the value at zero
retained for the boundary equation. -/
def relativeWave (N : ℕ) (θ : ℝ) (i : Fin N) : ℝ :=
  cos (((N : ℝ) / 2 - i.val) * θ)

theorem relativeWave_pos (hθ : θ ∈ Set.Icc 0 (π / (N - 1 : ℝ)))
    (i : Fin N) (hi : i.val ≠ 0) : 0 < relativeWave N θ i := by
  have hn : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have ha : (1 : ℝ) ≤ i.val := by exact_mod_cast (show 1 ≤ i.val by omega)
  have hb : (i.val : ℝ) ≤ N - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast i.isLt
  have hc := (le_div_iff₀ (by linarith : 0 < (N : ℝ) - 1)).mp hθ.2
  apply cos_pos_of_mem_Ioo
  rcases hθ.1.eq_or_lt with he | hp
  · simp [← he, pi_pos]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right ha hp.le,
    mul_le_mul_of_nonneg_right hb hp.le]

theorem endpoint_le_pi (hN : 2 ≤ N) : π / (N - 1 : ℝ) ≤ π :=
  div_le_self pi_pos.le (by linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN])

theorem quantization_endpoint (hN : 2 ≤ N) (hδ : δ ≤ 2) :
    quantization N δ (π / (N - 1 : ℝ)) ≤ 0 := by
  have hn : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N from hN)
  let x := π / (N - 1 : ℝ)
  have hx : 0 < x := div_pos pi_pos (by linarith)
  have ht : (N / 2 : ℝ) * x = π - (N / 2 - 1 : ℝ) * x := by
    linarith [mul_div_cancel₀ π (by linarith : (N : ℝ) - 1 ≠ 0)]
  have hc : 0 < cos ((N / 2 - 1 : ℝ) * x) := by
    apply cos_pos_of_mem_Ioo
    constructor <;> linarith [endpoint_le_pi hN, pi_pos, show x ≤ π from endpoint_le_pi hN]
  change cos ((N / 2 : ℝ) * x) + δ / 2 * cos ((N / 2 - 1 : ℝ) * x) ≤ 0
  rw [ht, cos_pi_sub]
  nlinarith

theorem quantization_free (hN : 2 ≤ N) (δ : ℝ) :
    quantization N δ (π / N) = δ / 2 * sin (π / N) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have he : (N / 2 : ℝ) * (π / N) = π / 2 := by field_simp
  rw [quantization, sub_mul, one_mul, he, cos_pi_div_two, zero_add, cos_pi_div_two_sub]

/-- Existence for a continuous, possibly energy-dependent coupling.
A nonnegative coupling at the free wave number selects the repulsive
branch starting at `π/N`. -/
theorem exists_quantization_of_continuous (hN : 2 ≤ N) {g : ℝ → ℝ} (hg : Continuous g)
    (h₀ : 0 ≤ g (π / N)) (h₁ : g (π / (N - 1 : ℝ)) ≤ 2) :
    ∃ θ ∈ Set.Icc (π / N) (π / (N - 1 : ℝ)), quantization N (g θ) θ = 0 := by
  have hn : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N from hN)
  have hl : π / N ≤ π / (N - 1 : ℝ) :=
    div_le_div_of_nonneg_left pi_pos.le (by linarith) (by linarith)
  have hc : Continuous (fun θ ↦ quantization N (g θ) θ) := by unfold quantization; fun_prop
  refine intermediate_value_Icc' hl hc.continuousOn (b := π / (N - 1 : ℝ))
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨quantization_endpoint hN h₁, ?_⟩)
  rw [quantization_free hN]
  exact mul_nonneg (by positivity) (sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (div_le_self pi_pos.le hn.le))

variable [NeZero N]

theorem relativeWave_neg (θ : ℝ) (i : Fin N) :
    relativeWave N θ (-i) = relativeWave N θ i := by
  by_cases h : i = 0
  · simp [h]
  rw [relativeWave, relativeWave, Fin.val_neg, ite_eq_right h, Nat.cast_sub i.isLt.le,
    ← cos_neg (((N : ℝ) / 2 - i.val) * θ)]
  congr 1
  ring

theorem relativeWave_step (hN : 2 ≤ N) (θ : ℝ) (i : Fin N) (hi : i ≠ 0) :
    2 * relativeWave N θ i - relativeWave N θ (i - 1) - relativeWave N θ (i + 1) =
      2 * (1 - cos θ) * relativeWave N θ i := by
  have hd (j : Fin N) (hj : j ≠ 0) :
      relativeWave N θ (j - 1) = cos (((N : ℝ) / 2 - j.val) * θ + θ) := by
    have hx : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h ↦ hj (Fin.ext h))
    have hw : (1 : Fin N).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt hN]
    have hy : (1 : Fin N) ≤ j := Fin.le_def.mpr (hw.trans_le hx)
    rw [relativeWave, Fin.sub_val_of_le hy, hw, Nat.cast_sub hx, Nat.cast_one]
    congr 1
    ring
  have hu : relativeWave N θ (i + 1) = cos (((N : ℝ) / 2 - i.val) * θ - θ) := by
    rw [← relativeWave_neg θ (i + 1), show -(i + 1) = -i - 1 by abel,
      hd _ (neg_ne_zero.mpr hi), Fin.val_neg, ite_eq_right hi, Nat.cast_sub i.isLt.le,
      ← cos_neg (((N : ℝ) / 2 - i.val) * θ - θ)]
    congr 1
    ring
  rw [hu, hd i hi, cos_add, cos_sub, relativeWave]
  ring

/-- **Interacting two-particle energy.** A physical root gives the
bottom of the actual spin sector for the stated coupling. -/
theorem isLeast_kinetic (hN : 2 ≤ N) (hθ : θ ∈ Set.Icc 0 (π / (N - 1 : ℝ)))
    (he : quantization N δ θ = 0) :
    IsLeast {r : ℝ | Module.End.HasEigenvalue (toEuclideanLin
      (numberSector (kinetic N δ) 2)) (r : ℂ)} (2 * (1 - cos θ)) := by
  refine isLeast_of_radial hN (relativeWave_neg θ) (fun i hi ↦
    relativeWave_pos hθ i (fun h ↦ hi (Fin.ext h))) ?_ (relativeWave_step hN θ)
  simp only [relativeWave, Fin.val_zero, Nat.cast_zero, sub_zero,
    Fin.val_one', Nat.mod_eq_of_lt hN, Nat.cast_one]
  exact he

/-- Uniqueness follows from the variational principle and strict
monotonicity of the energy on the physical interval. -/
theorem existsUnique_quantization (hN : 2 ≤ N) (hδ : δ ∈ Set.Icc (-2 : ℝ) 2) :
    ∃! θ, θ ∈ Set.Icc 0 (π / (N - 1 : ℝ)) ∧ quantization N δ θ = 0 := by
  have hn : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N from hN)
  have hx : 0 ≤ π / (N - 1 : ℝ) := div_nonneg pi_pos.le (by linarith)
  have hc : Continuous (quantization N δ) := by unfold quantization; fun_prop
  obtain ⟨x, h, he⟩ := intermediate_value_Icc' hx hc.continuousOn
    (show 0 ∈ Set.Icc _ _ from ⟨quantization_endpoint hN hδ.2, by
      simp [quantization]; linarith [hδ.1]⟩)
  refine ⟨x, ⟨h, he⟩, fun y ⟨hy, hy'⟩ ↦ ?_⟩
  have ht := (isLeast_kinetic hN h he).unique (isLeast_kinetic hN hy hy')
  rcases lt_trichotomy y x with hlt | heq | hgt
  · linarith [cos_lt_cos_of_nonneg_of_le_pi hy.1 (h.2.trans (endpoint_le_pi hN)) hlt]
  · exact heq
  linarith [cos_lt_cos_of_nonneg_of_le_pi h.1 (hy.2.trans (endpoint_le_pi hN)) hgt]

end MPSTensor.WState
