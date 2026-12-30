/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.CenteredGram
public import TNLean.MPS.Examples.PVBS.DickeFluctuations
public import TNLean.MPS.Examples.PVBS.DickeSymmetrization

/-!
# Projection onto density fluctuations at fixed particle number

The centered site occupations span an `N-1` dimensional subspace
orthogonal to the uniform vector of the same weight. This file
constructs its orthogonal projection explicitly, including the
normalization needed in the spectrum of long-range interactions.
These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody
open scoped ComplexOrder MatrixOrder InnerProductSpace

namespace MPSTensor.Dicke

variable {V : Type*} [Fintype V] {k : ℕ}

/-- The occupation vector at a site with its component along the
uniform state removed. -/
def centeredOccupation (k : ℕ) (i : V) : EuclideanSpace ℂ (V → Fin 2) :=
  occupiedAt k i - ((k : ℂ) / Fintype.card V) • state V k

/-- The columns are fluctuations at the individual sites. -/
def occupationColumns (V : Type*) [Fintype V] (k : ℕ) : Matrix (V → Fin 2) V ℂ :=
  .of fun σ i ↦ centeredOccupation k i σ

theorem occupationColumns_apply (i : V) {σ : V → Fin 2} (hσ : weight σ = k) :
    occupationColumns V k σ i = ((σ i).val : ℂ) - k / (Fintype.card V : ℂ) := by
  rcases show σ i = 0 ∨ σ i = 1 by omega with hi | hi <;>
    simp [occupationColumns, centeredOccupation, occupiedAt, state, amplitude, hσ, hi]

theorem sum_centeredOccupation [Nonempty V] (k : ℕ) :
    ∑ i : V, centeredOccupation k i = 0 := by
  have hn : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [centeredOccupation, sum_sub_distrib, sum_occupiedAt, sum_const, card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_div_cancel₀ _ hn, sub_self]

theorem sum_occupationColumns [Nonempty V] (k : ℕ) (σ : V → Fin 2) :
    ∑ i, occupationColumns V k σ i = 0 := by
  have h := congrArg (fun v : EuclideanSpace ℂ (V → Fin 2) ↦ v σ)
    (sum_centeredOccupation (V := V) k)
  simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply,
    occupationColumns, Matrix.of_apply] using h

variable [DecidableEq V]

private theorem state_inner_fixed (k : ℕ) (i j : V) :
    ⟪state V k, occupiedAt k i⟫_ℂ = ⟪state V k, occupiedAt k j⟫_ℂ := by
  apply inner_occupiedAt_eq
  exact fun x y h ↦ by simp only [state, WithLp.ofLp_toLp, amplitude, h]

theorem state_inner_centeredOccupation (k : ℕ) (i : V) :
    ⟪state V k, centeredOccupation k i⟫_ℂ = 0 := by
  have : Nonempty V := ⟨i⟩
  have hc : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have he (j : V) : ⟪state V k, centeredOccupation k j⟫_ℂ =
      ⟪state V k, centeredOccupation k i⟫_ℂ := by
    simp only [centeredOccupation, inner_sub_right, state_inner_fixed k _ i]
  have h := inner_sum (𝕜 := ℂ) univ (centeredOccupation k) (state V k)
  rw [sum_centeredOccupation, inner_zero_right, sum_congr rfl (fun j _ ↦ he j), sum_const,
    card_univ, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hc

theorem occupationColumns_gram (hk : 0 < k) (i j : V) (h : i ≠ j) :
    ((occupationColumns V k)ᴴ * occupationColumns V k) i j =
      ((occupationColumns V k)ᴴ * occupationColumns V k) i i -
        (pairCount (Fintype.card V) k : ℂ) := by
  have he (l) : ((occupationColumns V k)ᴴ * occupationColumns V k) i l =
      ⟪centeredOccupation k i, centeredOccupation k l⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [he, he]
  simp only [centeredOccupation, inner_sub_right, inner_sub_left, inner_smul_left,
    inner_occupiedAt_of_ne h hk, state_inner_fixed k j i]
  ring

/-- Orthogonal projection onto the space of single density fluctuations. -/
def fluctuationProjection (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  columnProjection (occupationColumns V k) (pairCount (Fintype.card V) k)

theorem isStarProjection_fluctuationProjection (hk : 0 < k) (hN : k < Fintype.card V) :
    IsStarProjection (fluctuationProjection V k) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (hk.trans hN)
  exact isStarProjection_columnProjection (sum_occupationColumns k)
    (occupationColumns_gram hk) (pairCount_pos hk hN)

theorem trace_fluctuationProjection (hk : 0 < k) (hN : k < Fintype.card V) :
    (fluctuationProjection V k).trace = (Fintype.card V : ℂ) - 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (hk.trans hN)
  exact trace_columnProjection (sum_occupationColumns k)
    (occupationColumns_gram hk) (pairCount_pos hk hN)

theorem stateProjection_mul_fluctuationProjection (k : ℕ) :
    stateProjection V k * fluctuationProjection V k = 0 := by
  have he : star (normalizedState V k).ofLp ᵥ* occupationColumns V k = 0 := by
    funext i
    rw [vecMul, dotProduct_comm]
    change (centeredOccupation k i).ofLp ⬝ᵥ star (normalizedState V k).ofLp = (0 : ℂ)
    rw [← EuclideanSpace.inner_eq_star_dotProduct, normalizedState, inner_smul_left,
      state_inner_centeredOccupation, mul_zero]
  rw [stateProjection, fluctuationProjection, columnProjection, Matrix.mul_smul,
    ← Matrix.mul_assoc, vecMulVec_mul, he, vecMulVec_zero, Matrix.zero_mul, smul_zero]

end MPSTensor.Dicke
