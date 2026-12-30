/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.Windows
public import TNLean.Algebra.PinnedSine
import QICLean.Circuit.Gate.ExactSubspaceAmplification

/-!
# A local reward for the W state

A window receives partial reward for the vacuum and unit reward
for one coherent excitation with a quadratic profile. All orthogonal
directions have reward zero. The physical local interaction is the
complement of this positive contraction.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing IntervalDispersion
open scoped ComplexOrder MatrixOrder Real

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

omit [NeZero N]
/-- A weight on the vacuum and an orthogonal one-particle projection. -/
def windowReward (N L : ℕ) : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  let x := oneMagnon fun i : Fin L ↦ (profile i : ℂ)
  vacuumWeight N L • stateProjection (Fin L) 0 + vecMulVec x (star x)

theorem windowReward_bounds (hL : 2 ≤ L) (hN : L ≤ N) :
    0 ≤ windowReward N L ∧ windowReward N L ≤ 1 := by
  let g := fun i : Fin L ↦ (profile i : ℂ)
  have hD := (isStarProjection_stateProjection
    (V := Fin L) (k := 0) (Nat.zero_le _)).nonneg
  have hu := magnonColumns_isIsometry (a := g) (by
    simpa only [g, Complex.norm_real, Real.norm_eq_abs, sq_abs] using sum_sq_profile hL)
  have he : stateProjection (Fin L) 0 + vecMulVec (oneMagnon g) (star (oneMagnon g)) =
      magnonColumns g * (magnonColumns g)ᴴ := by
    ext σ τ
    simp only [Matrix.add_apply, stateProjection_apply, weight_eq_zero_iff, Nat.choose_zero_right,
      Nat.cast_one, inv_one, vecMulVec, Pi.star_apply, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply, magnonColumns, Matrix.of_apply, ↓reduceIte, one_ne_zero]
    split_ifs <;> simp_all only [star_zero, star_one, mul_zero, mul_one] <;> tauto
  have hv := vacuumWeight_mem hL hN
  constructor
  · exact add_nonneg (smul_nonneg hv.1 hD)
      (nonneg_iff_posSemidef.mpr (posSemidef_vecMulVec_self_star _))
  exact (add_le_add_left (smul_le_of_le_one_left hD hv.2) _).trans
    (he.trans_le (sub_nonneg.mp
      (isStarProjection_mul_conjTranspose_of_isometry _ hu).one_sub.nonneg))

theorem windowReward_vacuum (N L : ℕ) : windowReward N L 0 0 = (vacuumWeight N L : ℂ) := by
  simp [windowReward, vecMulVec, stateProjection_apply, weight_eq_zero_iff, oneMagnon_zero_config,
    Complex.real_smul]

theorem windowReward_singleDown (N : ℕ) (i j : Fin L) :
    windowReward N L (singleDown i) (singleDown j) = (profile i * profile j : ℝ) := by
  simp [windowReward, vecMulVec, stateProjection_apply, weight_singleDown, oneMagnon_singleDown]

private theorem profile_vanishes {σ : Fin L → Fin 2} (h : weight σ ≠ 1) :
    oneMagnon (fun i ↦ (profile i : ℂ)) σ = 0 :=
  oneMagnon_eq_zero_of_not_singleDown _ (not_exists.mp (mt (weight_eq_one_iff _).mpr h))

theorem windowReward_weight (N L : ℕ) (σ τ : Fin L → Fin 2) (h : weight σ ≠ weight τ) :
    windowReward N L σ τ = 0 := by
  have hv : ¬(weight σ = 0 ∧ weight τ = 0) := by omega
  rcases (show weight σ ≠ 1 ∨ weight τ ≠ 1 by omega) with hs | hs <;>
    simp [windowReward, vecMulVec, stateProjection_apply, hv, profile_vanishes hs]

theorem windowReward_vanishes (N : ℕ) {σ : Fin L → Fin 2} (h : 2 ≤ weight σ)
    (τ : Fin L → Fin 2) : windowReward N L σ τ = 0 := by
  simp [windowReward, vecMulVec, stateProjection_apply, show weight σ ≠ 0 by omega,
    profile_vanishes (show weight σ ≠ 1 by omega)]

theorem windowReward_entry_nonneg (hL : 2 ≤ L) (hN : L ≤ N) (σ τ : Fin L → Fin 2) :
    0 ≤ windowReward N L σ τ := by
  by_cases h : weight σ = weight τ
  · rcases (show weight σ = 0 ∨ weight σ = 1 ∨ 2 ≤ weight σ by omega) with he | he | he
    · rw [(weight_eq_zero_iff _).mp he, (weight_eq_zero_iff _).mp (h.symm.trans he),
        windowReward_vacuum]
      exact_mod_cast (vacuumWeight_mem hL hN).1
    · obtain ⟨i, rfl⟩ := (weight_eq_one_iff _).mp he
      obtain ⟨j, rfl⟩ := (weight_eq_one_iff _).mp (h.symm.trans he)
      rw [windowReward_singleDown]
      exact_mod_cast (mul_pos (profile_pos hL i) (profile_pos hL j)).le
    rw [windowReward_vanishes N he]
  rw [windowReward_weight N L σ τ h]

end MPSTensor.WState
