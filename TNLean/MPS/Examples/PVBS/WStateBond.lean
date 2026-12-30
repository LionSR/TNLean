/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeSymmetrization
public import TNLean.MPS.Examples.PVBS.WStateFieldGap
import QICLean.Algebra.Combinatorics.TupleEquiv

/-!
# The extremal bond for a prescribed W ground state

The two-site unit-parameter PVBS projection has kernel spanned by the
vacuum and the two-site W vector. The bond considered here raises the
vacuum by a tunable amount, keeping both other local levels at one.
A reflection-symmetric, number-preserving positive contraction is
bounded above and below using just its two eigenvalues on the kernel.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke

local notation "P" => LinearMap.toMatrix' (parentInteraction (pvbsTensor 1) 2)
local notation "D" => stateProjection (Fin 2)

private theorem projection (k : ℕ) (hk : k ≤ 2) : IsStarProjection (D k) :=
  isStarProjection_stateProjection (by simpa using hk)

/-- The local kernel at unit hopping consists of the vacuum and the
symmetric one-particle state. -/
theorem parent_eq : P = 1 - (D 0 + D 1) := by
  have hswap (a b : Fin 2) : (![a, b] : Cfg 2 2) ∘ Equiv.swap 0 1 = ![b, a] := by
    ext k
    fin_cases k <;> simp
  apply Matrix.mulVec_injective
  funext v σ
  rw [LinearMap.toMatrix'_mulVec, parentInteraction_pvbs_two_apply, sub_mulVec, one_mulVec,
    add_mulVec, Pi.sub_apply, Pi.add_apply]
  obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, σ = ![a, b] := ⟨σ 0, σ 1, Matrix.eq_vecCons_fin_two σ⟩
  simp only [mulVec, dotProduct, sum_cfg_two, Fin.sum_univ_two, stateProjection_apply,
    weight_eq_sum]
  fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_two, hswap] <;> ring

/-- A nearest-neighbour positive contraction for gaps up to two. The
parameter is twice the energy assigned to the local vacuum. -/
def bond (δ : ℝ) : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  P + (δ / 2) • D 0

/-- The vacuum penalty fits in the complement of the original projection. -/
theorem bond_bounds {δ : ℝ} (hδ : 0 ≤ δ) (hδ₂ : δ ≤ 2) :
    0 ≤ bond δ ∧ bond δ ≤ 1 := by
  have hp := (isStarProjection_toMatrix'_parentInteraction (pvbsTensor 1) 2).nonneg
  have hv := (projection 0 (by decide)).nonneg
  have hs := (projection 1 (by decide)).nonneg
  refine ⟨add_nonneg hp (smul_nonneg (by positivity) hv), ?_⟩
  rw [bond, parent_eq, sub_add_eq_add_sub, sub_le_iff_le_add, add_le_add_iff_left]
  exact (smul_le_of_le_one_left hv (by linarith : δ / 2 ≤ 1)).trans (le_add_of_nonneg_right hs)

/-- The double-occupation penalty is one of the two excited summands. -/
theorem pair_le_parent : D 2 ≤ P := by
  have hb := projection 2 (by decide)
  have hp := (isStarProjection_toMatrix'_parentInteraction (pvbsTensor 1) 2).nonneg
  have hx : P * D 2 = D 2 := by
    rw [parent_eq, sub_mul, Matrix.one_mul, add_mul,
      stateProjection_mul_ne (by decide : 0 ≠ 2), stateProjection_mul_ne (by decide : 1 ≠ 2),
      zero_add, sub_zero]
  exact hx ▸ Matrix.mul_projection_le hp hb (by rw [hx]; exact hb.isSelfAdjoint.isHermitian)

private theorem perm_two (e : Equiv.Perm (Fin 2)) : e = Equiv.refl _ ∨ e = Fin.revPerm := by
  have h := e.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  rcases (show e 0 = 0 ∨ e 0 = 1 by omega) with h₀ | h₀
  · left
    have h₁ : e 1 = 1 := by omega
    ext i
    fin_cases i <;> simp [h₀, h₁]
  right
  have h₁ : e 1 = 0 := by omega
  ext i
  fin_cases i <;> simp [h₀, h₁]

/-- **Two-sided local comparison.** The lower operator agrees with the
given bond on the vacuum and W lines. The upper operator increases it by
at most the unit-parameter parent projection. -/
theorem exists_comparison {A : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ}
    (h₀ : 0 ≤ A) (h₁ : A ≤ 1) (hr : permuteSites Fin.revPerm A = A)
    (hc : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0) :
    ∃ v s : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧
      v • D 0 + s • D 1 ≤ A ∧ A ≤ v • D 0 + s • D 1 + P := by
  have he (k : ℕ) (hk : k ≤ 2) : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ A * D k = x • D k := by
    have hk' : k ≤ Fintype.card (Fin 2) := by simpa using hk
    have hperm (e : Equiv.Perm (Fin 2)) : permuteSites e A = A := by
      rcases perm_two e with rfl | rfl
      · rfl
      exact hr
    obtain ⟨x, hx, ha⟩ := exists_mul_stateProjection_of_symmetric hk' h₀ hperm hc
    exact ⟨x, hx, le_of_mul_stateProjection hk' h₁ ha (by simp), ha⟩
  obtain ⟨v, hv, hv', he₀⟩ := he 0 (by decide)
  obtain ⟨s, hs, hs', he₁⟩ := he 1 (by decide)
  have hm : A * (D 0 + D 1) = v • D 0 + s • D 1 := by rw [mul_add, he₀, he₁]
  have hh : (A * (D 0 + D 1)).IsHermitian := by
    rw [hm]
    exact (nonneg_iff_posSemidef.mp (add_nonneg
      (smul_nonneg hv (projection 0 (by decide)).nonneg)
      (smul_nonneg hs (projection 1 (by decide)).nonneg))).isHermitian
  have hp : IsStarProjection (D 0 + D 1) := by
    simpa only [parent_eq, sub_sub_cancel] using
      (isStarProjection_toMatrix'_parentInteraction (pvbsTensor 1) 2).one_sub
  refine ⟨v, s, hv, hv', hs, hs', hm.ge.trans (Matrix.mul_projection_le h₀ hp hh), ?_⟩
  rw [← hm, parent_eq, add_comm, ← sub_le_iff_le_add]
  exact Matrix.sub_mul_projection_le (nonneg_iff_posSemidef.mp h₀).isHermitian h₁ hp hh

end MPSTensor.WState
