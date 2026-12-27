/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.ColouredCurrent.Anisotropic.SecondOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Nonzero Fourier modes in the periodic anisotropic Ising product

Hobrecht and Hucht, arXiv:1803.10155v3, Eqs. (4.2) and (4.8).
Write x for the half-angle sine and k for the anisotropy. Using
sinh²(γ/2) avoids differentiating arcosh at the zero mode.
-/

@[expose] public section

noncomputable section

open Filter Topology Real

namespace TNLean.PEPS.ColouredCurrent.Anisotropic

namespace TorusIsing

/-- Half the Onsager dispersion along the opposite logarithmic shifts. -/
def half (k x t : ℝ) := arsinh √((k*x)^2 + (1-x^2) * sinh t ^ 2)

/-- The plus and minus factors use cosh and sinh respectively. -/
def mode (L : ℕ) (k x : ℝ) (plus : Bool) (t : ℝ) :=
  2 * (if plus then cosh else sinh) (L * half k x t)

/-- The logarithmic second derivative at criticality. -/
def curvature (L : ℕ) (k x : ℝ) (plus : Bool) :=
  let u := L * arsinh (k*x)
  L * (1-x^2) / (k*x * √(1+(k*x)^2)) *
    (if plus then sinh u / cosh u else cosh u / sinh u)

variable {k x : ℝ} {L : ℕ}

private theorem half_jet (hk : 0 < k) (hx : 0 < x) :
    Jet (half k x) (arsinh (k*x)) 0 ((1-x^2) / (k*x * √(1+(k*x)^2))) := by
  have hs : Jet sinh 0 1 0 := by simpa using Jet.id.sinh
  have ht : Jet (fun t ↦ (k*x)^2 + (1-x^2) * sinh t ^ 2)
      ((k*x)^2) 0 ((1-x^2)*2) := by
    simpa [← sq] using (Jet.const ((k*x)^2)).add ((hs.mul hs).scale (1-x^2))
  have h : 0 < k*x := by positivity
  have hh : 0 < (k*x)^2 := by positivity
  have he := ht.stationary (g := Real.sqrt) (d := fun y ↦ 1 / (2 * √y))
    (by filter_upwards [lt_mem_nhds hh] with y hy using hasDerivAt_sqrt hy.ne')
    ((differentiableAt_const _).div
      ((hasDerivAt_sqrt hh.ne').differentiableAt.const_mul _) (by positivity))
  have hd (u : ℝ) : DifferentiableAt ℝ (fun y ↦ (√(1 + y^2))⁻¹) u := by
    have hv : DifferentiableAt ℝ (fun y ↦ 1 + y^2) u :=
      (differentiableAt_const _).add ((hasDerivAt_id' u).differentiableAt.pow 2)
    exact (hv.sqrt (by dsimp; positivity)).inv (by dsimp; positivity)
  have hf := he.stationary (g := arsinh) (d := fun y ↦ (√(1 + y^2))⁻¹)
    (Eventually.of_forall hasDerivAt_arsinh) (hd _)
  rw [Real.sqrt_sq h.le] at hf
  convert! hf using 1
  field_simp

theorem mode_pos (hL : 0 < L) (hk : 0 < k) (hx : 0 < x) (b : Bool) :
    0 < mode L k x b 0 := by
  have h := (half_jet hk hx).1
  have ha := arsinh_pos_iff.mpr (mul_pos hk hx)
  rw [mode, h]
  cases b
  · exact mul_pos (by norm_num) (sinh_pos_iff.mpr (by positivity))
  · exact mul_pos (by norm_num) (cosh_pos _)

theorem mode_jet (hL : 0 < L) (hk : 0 < k) (hx : 0 < x) (b : Bool) :
    Jet (mode L k x b) (mode L k x b 0) 0 (mode L k x b 0 * curvature L k x b) := by
  have h := half_jet hk hx
  have ha := arsinh_pos_iff.mpr (mul_pos hk hx)
  have ht : 0 < sinh (L * arsinh (k*x)) := sinh_pos_iff.mpr (by positivity)
  have hc := cosh_pos (L * arsinh (k*x))
  cases b
  · convert! ((h.scale L).sinh.scale 2) using 1
    · rw [mode, h.1]; rfl
    · ring
    · simp [mode, curvature, h.1]
      field_simp
  · convert! ((h.scale L).cosh.scale 2) using 1
    · rw [mode, h.1]; rfl
    · ring
    · simp [mode, curvature, h.1]
      field_simp

end TorusIsing

end TNLean.PEPS.ColouredCurrent.Anisotropic
