/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WStatePairTest
public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.TwoParticle
import TNLean.MPS.Examples.PVBS.PVBSHamiltonian

/-!
# Two-body coordinates for a ring of hard-core particles

For the unit-parameter PVBS parent, an occupied site can hop in
either direction at amplitude `-1/2`, except when its destination is
already occupied. The nearest-neighbour repulsion contributes a
diagonal potential. We keep both moves when the ring has length two.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke

variable {N : ℕ} [NeZero N] {a b : Fin N}

local notation "H₀" => LocalInteraction.hamiltonian (parentRingInteraction (pvbsTensor 1) 2 N)

/-- Spin-basis action of the unit-parameter periodic parent. -/
theorem parent_mulVec (hN : 2 ≤ N) (x : (Fin N → Fin 2) → ℂ) (σ : Fin N → Fin 2) :
    (H₀ *ᵥ x) σ = (weight σ : ℂ) * x σ -
      (∑ i, if σ i = σ (i + 1) then 0 else x (σ ∘ Equiv.swap i (i + 1))) / 2 := by
  have ht (i : Fin N) :
      ((parentRingInteraction (pvbsTensor 1) 2 N).term i *ᵥ x) σ =
        (((σ i).val + ((σ (i + 1)).val : ℂ)) * x σ -
          (if σ i = σ (i + 1) then 0 else x (σ ∘ Equiv.swap i (i + 1)))) / 2 := by
    have h := toEuclideanLin_parentRingInteraction_term_pvbs_apply 1 hN i
      (WithLp.toLp 2 x) σ
    norm_num [-pvbsTensor_one, cyclicForwardSite_one_eq_finRotate, finRotate_apply] at h
    exact h
  have he : ∑ i, ((σ (i + 1)).val : ℂ) = ∑ i, ((σ i).val : ℂ) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin N)) (fun i ↦ ((σ i).val : ℂ))
  simp only [LocalInteraction.hamiltonian, sum_mulVec, Finset.sum_apply, ht, ← sum_div,
    sum_sub_distrib, ← sum_mul, sum_add_distrib, he, weight_eq_sum_val, Nat.cast_sum]
  ring

theorem kinetic_isHermitian (N : ℕ) [NeZero N] (δ : ℝ) : (kinetic N δ).IsHermitian :=
  (posSemidef_hamiltonian_parentRingInteraction (pvbsTensor 1) 2 N).isHermitian.add
    ((nonneg_iff_posSemidef.mp (repulsion_nonneg N)).isHermitian.smul (IsSelfAdjoint.all _))

theorem kinetic_nonpos_off_diagonal (hN : 2 ≤ N) (δ : ℝ)
    (σ τ : Fin N → Fin 2) (h : σ ≠ τ) : kinetic N δ σ τ ≤ 0 := by
  rw [kinetic, Matrix.add_apply, Matrix.smul_apply, repulsion, diagonal_apply_ne _ h,
    smul_zero, add_zero]
  change Matrix.col H₀ τ σ ≤ 0
  rw [← Matrix.mulVec_single_one, parent_mulVec hN, Pi.single_eq_of_ne h, mul_zero,
    zero_sub, neg_nonpos]
  refine div_nonneg (sum_nonneg fun i _ ↦ ?_) (by norm_num)
  rw [Pi.single_apply]
  split_ifs <;> norm_num

private def move (x : (Fin N → Fin 2) → ℂ) (σ : Fin N → Fin 2) (a c : Fin N) : ℂ :=
  if σ c = 0 then x (σ ∘ Equiv.swap a c) else 0

private theorem hopping_sum (x : (Fin N → Fin 2) → ℂ) (σ : Fin N → Fin 2) :
    (∑ i, if σ i = σ (i + 1) then 0 else x (σ ∘ Equiv.swap i (i + 1))) =
      ∑ i ∈ occupied σ, (move x σ i (i + 1) + move x σ i (i - 1)) := by
  rw [sum_add_distrib, occupied, sum_filter, sum_filter,
    ← Equiv.sum_comp (Equiv.addRight (1 : Fin N))
      (fun i ↦ if σ i = 1 then move x σ i (i - 1) else 0), ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, move, Equiv.swap_comm (i + 1) i]
  generalize σ i = a
  generalize σ (i + 1) = b
  fin_cases a <;> fin_cases b <;> simp

private theorem ne_add_one (hN : 2 ≤ N) (a : Fin N) : a ≠ a + 1 := by
  have ho : (1 : Fin N) ≠ 0 := Fin.ne_of_val_ne (by simp; omega)
  simp [ho]

private theorem ne_sub_one (hN : 2 ≤ N) (a : Fin N) : a ≠ a - 1 := by
  intro h
  exact ne_add_one hN a (by rw [eq_comm, ← eq_sub_iff_add_eq]; exact h)

theorem adjacentCount_pairConfig (hN : 2 ≤ N) (hab : a ≠ b) :
    adjacentCount (pairConfig a b) =
      (if a + 1 = b then 1 else 0) + (if b + 1 = a then 1 else 0) := by
  have h (σ : Fin N → Fin 2) :
      adjacentCount σ = ∑ i ∈ occupied σ, (σ (i + 1)).val := by
    rw [adjacentCount, occupied, sum_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    generalize σ i = u
    fin_cases u <;> simp
  rw [h, occupied_pairConfig, sum_pair hab]
  simp only [pairConfig_apply, (ne_add_one hN a).symm, false_or, (ne_add_one hN b).symm,
    or_false]
  split_ifs <;> rfl

/-- The pair equation has four proposed moves, each automatically
zero when both particles would occupy the same site. -/
theorem kinetic_pairAmplitude (hN : 2 ≤ N) (δ : ℝ) (F : Fin N → Fin N → ℝ)
    (hab : a ≠ b) :
    let x := fun σ ↦ (pairAmplitude F σ : ℂ)
    (kinetic N δ *ᵥ x) (pairConfig a b) =
      (2 + (δ : ℂ) / 2 * adjacentCount (pairConfig a b)) * x (pairConfig a b) -
        (x (pairConfig (a + 1) b) + x (pairConfig (a - 1) b) +
          (x (pairConfig (b + 1) a) + x (pairConfig (b - 1) a))) / 2 := by
  intro x
  have he (i j c : Fin N) (hij : i ≠ j) (hic : i ≠ c) :
      move x (pairConfig i j) i c = x (pairConfig c j) := by
    unfold move x
    rw [← pairAmplitude_swap F hij hic]
    split <;> simp
  have hσ : weight (pairConfig a b) = 2 := by
    change (occupied (pairConfig a b)).card = 2
    rw [occupied_pairConfig, card_pair hab]
  rw [kinetic, add_mulVec, Pi.add_apply, parent_mulVec hN, hσ, hopping_sum,
    occupied_pairConfig, sum_pair hab, he a b _ hab (ne_add_one hN a),
    he a b _ hab (ne_sub_one hN a)]
  have hb (c : Fin N) (hc : b ≠ c) : move x (pairConfig a b) b c = x (pairConfig c a) := by
    rw [pairConfig_comm a b, he _ _ _ hab.symm hc]
  rw [hb _ (ne_add_one hN b), hb _ (ne_sub_one hN b), smul_mulVec, Pi.smul_apply,
    repulsion, mulVec_diagonal, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Nat.cast_ofNat]
  ring

end MPSTensor.WState
