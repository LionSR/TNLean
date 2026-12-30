/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Long.Trajectory
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Algebra.CharZero.Infinite

/-!
# A nonzero reference coefficient at the first return

If the reference term were missing, only the two endpoints of the
expansion could survive on any nonzero eigenspace. The right endpoint
either forces a deterministic orbit, or vanishes and makes the
entire return a multiple of its left endpoint.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Long

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

open Regular Pencil

variable {B : (End F V)ˣ} {D i j k m : ℕ}

namespace First

variable {b : ℕ → F} (h : First S B X D N m)
include h

omit [Module.Finite F V] in
/-- The first `m` terms of the expansion reduce to the right endpoint
on any nonzero relative eigenspace. -/
theorem endpoint {v : V} {t : F} (hv : X v = t • v) (ht : t ≠ 0) (b : ℕ → F) :
    (∑ i ∈ Finset.range m, b i • atPos B X i) v = (b 0 * t) • v := by
  rw [LinearMap.sum_apply, Finset.sum_eq_single 0]
  · rw [LinearMap.smul_apply, atPos_zero, hv, smul_smul]
  · intro i hi hn
    rw [LinearMap.smul_apply, h.gap hv ht (Nat.pos_of_ne_zero hn)
      (Finset.mem_range.mp hi), smul_zero]
  · exact fun hh ↦ (hh (Finset.mem_range.mpr h.pos_m)).elim

/-- A zero reference coefficient forces the right endpoint to vanish. -/
theorem endpoint_zero [IsAlgClosed F]
    (he : atPos B X m * X = ∑ i ∈ Finset.range (m + 1), b i • atPos B X i) : b 0 = 0 := by
  by_contra hb
  apply h.no_cycle
  intro v t hv ht hx
  rw [Finset.sum_range_succ] at he
  have hh := LinearMap.congr_fun he v
  rw [mul_apply_eq_comp, hx, map_smul, LinearMap.add_apply, h.endpoint hx ht,
    LinearMap.smul_apply, ← sub_eq_iff_eq_add, ← sub_smul] at hh
  have hn : t - b m ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hh
    exact (mul_ne_zero hb ht) ((smul_eq_zero.mp hh.symm).resolve_right hv)
  exact ⟨(t - b m)⁻¹ * (b 0 * t), mul_ne_zero (inv_ne_zero hn) (mul_ne_zero hb ht),
    by rw [mul_smul, ← hh, inv_smul_smul₀ hn]⟩

/-- The first return cannot be a sum of single insertions alone. -/
theorem reference [IsAlgClosed F] [CharZero F]
    (he : atPos B X m * X = ∑ i ∈ Finset.range (m + 1), b i • atPos B X i) : False := by
  have hb := h.endpoint_zero he
  rw [Finset.sum_range_succ, ← sub_eq_iff_eq_add] at he
  apply h.no_tail (b := b m)
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro v
  apply Submodule.disjoint_def.mp (h.transverse m)
  · exact ⟨X v - b m • v, by rw [map_sub, map_smul, LinearMap.sub_apply,
      mul_apply_eq_comp, LinearMap.smul_apply]⟩
  rw [he, mem_ker, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  by_cases hn : i = 0
  · rw [hn, hb, zero_smul, LinearMap.zero_apply, map_zero]
  have hi' := Finset.mem_range.mp hi
  rw [LinearMap.smul_apply, map_smul, ← mul_apply_eq_comp, vanish_between h.before hi'
    (by omega), LinearMap.zero_apply, smul_zero]

/-- A first return expansion with nonzero identity term. -/
theorem coefficients [IsAlgClosed F] [CharZero F] :
    ∃ (a : F) (b : ℕ → F), a ≠ 0 ∧
      atPos B X m * X = a • 1 + ∑ i ∈ Finset.range (m + 1), b i • atPos B X i := by
  obtain ⟨a, b, he⟩ := h.expansion
  refine ⟨a, b, fun hz ↦ h.reference (b := b) ?_, he⟩
  rwa [hz, zero_smul, zero_add] at he

end First

end MPSTensor.WordGrowth.Long
