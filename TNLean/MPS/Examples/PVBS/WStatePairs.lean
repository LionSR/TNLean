/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WStateBond
import TNLean.MPS.Examples.PVBS.PVBSPeriodicGroundSpace
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.ManyBody.Hamiltonian.SymmetricRepresentative
import TNLean.MPS.ParentHamiltonian.ParentInteraction.KernelChainGroundSpace

/-!
# Counting adjacent pairs

On a ring, the number of empty bonds is the number of sites minus twice
the number of particles plus the number of doubly occupied bonds. This
turns the local vacuum penalty into a chemical potential and a repulsive
nearest-neighbour interaction. The latter vanishes in the zero- and
one-particle sectors. Both orientations count on the two-site ring.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor

namespace Dicke

variable {V : Type*} [Fintype V]

theorem weight_eq_sum_val (σ : V → Fin 2) : weight σ = ∑ i, (σ i).val := by
  rw [weight_eq_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  generalize σ i = a
  fin_cases a <;> simp

theorem weight_eq_zero_iff (σ : V → Fin 2) : weight σ = 0 ↔ σ = 0 := by
  rw [weight_eq_sum_val, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  simp only [mem_univ, forall_const]
  exact ⟨fun h ↦ funext fun i ↦ Fin.ext (h i), by rintro rfl i; rfl⟩

theorem stateProjection_zero :
    stateProjection V 0 = diagonal fun σ ↦ if weight σ = 0 then 1 else 0 := by
  ext σ τ
  rw [stateProjection_apply, Matrix.diagonal_apply]
  simp only [weight_eq_zero_iff]
  by_cases hs : σ = 0
  · simp [hs, eq_comm]
  simp [hs]

end Dicke

namespace WState

open Dicke

variable {N : ℕ} [NeZero N]

local notation "D" => stateProjection (Fin 2)
local notation "H₀" => LocalInteraction.hamiltonian (parentRingInteraction (pvbsTensor 1) 2 N)

/-- Number of oriented nearest-neighbour bonds with both ends occupied. -/
def adjacentCount (σ : Fin N → Fin 2) : ℕ :=
  ∑ i, (σ i).val * (σ (i + 1)).val

theorem adjacentCount_le (σ : Fin N → Fin 2) : adjacentCount σ ≤ weight σ := by
  rw [adjacentCount, weight_eq_sum_val]
  exact sum_le_sum fun i _ ↦ mul_le_of_le_one_right (Nat.zero_le _) (by omega)

theorem adjacentCount_eq_zero (hN : 2 ≤ N) {σ : Fin N → Fin 2}
    (h : weight σ ≤ 1) : adjacentCount σ = 0 := by
  rcases h.eq_or_lt with h | h
  · obtain ⟨a, rfl⟩ := (weight_eq_one_iff σ).mp h
    refine sum_eq_zero fun i _ ↦ ?_
    have ho : (1 : Fin N) ≠ 0 := Fin.ne_of_val_ne (by simp; omega)
    by_cases hi : i = a
    · subst i
      simp [SpinChain.singleDown, ho]
    simp [SpinChain.singleDown, hi]
  exact Nat.eq_zero_of_le_zero ((adjacentCount_le σ).trans (by omega))

/-- Diagonal repulsion counting doubly occupied bonds. -/
def repulsion (N : ℕ) [NeZero N] : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  diagonal fun σ ↦ (adjacentCount σ : ℂ)

/-- Diagonal potential counting empty bonds. -/
def emptyBonds (N : ℕ) [NeZero N] : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  diagonal fun σ ↦ (N : ℂ) - 2 * weight σ + adjacentCount σ

private theorem stateProjection_two :
    D 2 = diagonal fun σ ↦ ((σ 0).val : ℂ) * (σ 1).val := by
  have ht (σ : Fin 2 → Fin 2) : weight σ = 2 ↔ σ 0 = 1 ∧ σ 1 = 1 := by
    rw [weight_eq_sum_val, Fin.sum_univ_two]
    omega
  ext σ τ
  simp only [stateProjection_apply, Matrix.diagonal_apply, ht]
  by_cases h : σ = τ
  · subst τ
    generalize σ 0 = a; generalize σ 1 = b
    fin_cases a <;> fin_cases b <;> norm_num
  rw [ite_eq_right h, ite_eq_right]
  rintro ⟨⟨ha, hb⟩, hc, hd⟩
  apply h
  ext i
  fin_cases i <;> simp [ha, hb, hc, hd]

private theorem sum_diagonal_bond (hN : 2 ≤ N) (f : Fin 2 → Fin 2 → ℂ) :
    (Interaction.translationInvariant N
      (diagonal fun σ : Fin 2 → Fin 2 ↦ f (σ 0) (σ 1))).hamiltonian =
      diagonal fun σ ↦ ∑ i, f (σ i) (σ (i + 1)) := by
  have h₀ : Fin.castLE hN (0 : Fin 2) = 0 := Fin.ext (by simp)
  have h₁ : Fin.castLE hN (1 : Fin 2) = 1 := Fin.ext (by
    simp [Nat.mod_eq_of_lt hN])
  ext σ τ
  simp only [LocalInteraction.hamiltonian, Matrix.sum_apply,
    Interaction.translationInvariant_term_diagonal hN, Matrix.diagonal_apply, h₀, h₁, add_zero]
  by_cases h : σ = τ <;> simp [h]

theorem hamiltonian_pair (hN : 2 ≤ N) :
    (Interaction.translationInvariant N (D 2)).hamiltonian = repulsion N := by
  rw [stateProjection_two, sum_diagonal_bond hN (fun a b ↦ (a.val : ℂ) * b.val)]
  simp [repulsion, adjacentCount]

theorem hamiltonian_vacuum (hN : 2 ≤ N) :
    (Interaction.translationInvariant N (D 0)).hamiltonian = emptyBonds N := by
  let f (a b : Fin 2) := (1 : ℂ) - a.val - b.val + a.val * (b.val : ℂ)
  have hv : D 0 = diagonal fun σ ↦ f (σ 0) (σ 1) := by
    rw [stateProjection_zero]
    congr 1
    funext σ
    simp only [weight_eq_sum_val, Fin.sum_univ_two, f]
    generalize σ 0 = a; generalize σ 1 = b
    fin_cases a <;> fin_cases b <;> norm_num
  rw [hv, sum_diagonal_bond hN, emptyBonds]
  congr 1
  funext σ
  have he : ∑ i, ((σ (i + 1)).val : ℂ) = ∑ i, ((σ i).val : ℂ) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin N)) (fun i ↦ ((σ i).val : ℂ))
  simp only [f, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, he, weight_eq_sum_val, adjacentCount, Nat.cast_sum, Nat.cast_mul]
  ring

theorem repulsion_nonneg (N : ℕ) [NeZero N] : 0 ≤ repulsion N := by
  rw [repulsion, nonneg_iff_posSemidef, posSemidef_diagonal_iff]
  exact fun _ ↦ Nat.cast_nonneg _

theorem repulsion_le_parent (hN : 2 ≤ N) : repulsion N ≤ H₀ := by
  rw [← hamiltonian_pair hN]
  exact Interaction.hamiltonian_translationInvariant_mono pair_le_parent

/-- Every nonempty configuration touches at least two bonds. The
vacuum is the only exception, and its excess equals exactly two. -/
theorem emptyBonds_le (hN : 2 ≤ N) :
    emptyBonds N ≤ ((N : ℝ) - 2) • 1 + (2 : ℝ) • stateProjection (Fin N) 0 := by
  rw [← Complex.coe_smul, smul_one_eq_diagonal, stateProjection_zero,
    ← diagonal_smul, diagonal_add, Matrix.le_iff, emptyBonds, diagonal_sub, posSemidef_diagonal_iff]
  intro σ
  have ha := adjacentCount_le σ
  have hb := adjacentCount_eq_zero hN (σ := σ)
  simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_ofNat, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.nonneg_iff]
  by_cases hz : weight σ = 0
  · simp [hz, hb (by omega)]
  have ht : 2 + adjacentCount σ ≤ 2 * weight σ := by
    by_cases h : weight σ ≤ 1
    · rw [hb h]
      omega
    omega
  have ht' : (2 : ℝ) + adjacentCount σ ≤ 2 * weight σ := by exact_mod_cast ht
  simp [hz]
  linarith

/-- Local bond translates in terms of the PVBS parent. -/
theorem hamiltonian_bond (hN : 2 ≤ N) (δ : ℝ) :
    (Interaction.translationInvariant N (bond δ)).hamiltonian = H₀ + (δ / 2) • emptyBonds N := by
  rw [bond, Interaction.hamiltonian_translationInvariant_add,
    Interaction.hamiltonian_translationInvariant_real_smul, hamiltonian_vacuum hN]

theorem parent_mul_zero (hN : 2 ≤ N) :
    H₀ * stateProjection (Fin N) 0 = 0 := by
  have h : state (Fin N) 0 ∈ ManyBody.groundSpace H₀ 0 := by
    rw [groundSpace_hamiltonian_parentRingInteraction_eq_map_chainGroundSpace _ hN]
    refine ⟨pvbsVacuum N, pvbsVacuum_mem_chainGroundSpace _ hN, ?_⟩
    change WithLp.toLp 2 (pvbsVacuum N) = state (Fin N) 0
    ext σ
    simp [state, amplitude, weight_eq_zero_iff, pvbsVacuum, Pi.single_apply]
  simpa using mul_stateProjection_of_mem_groundSpace h

theorem parent_mul_one (hN : 2 ≤ N) :
    H₀ * stateProjection (Fin N) 1 = 0 := by
  simpa using mul_stateProjection_of_mem_groundSpace
    (state_one_mem_groundSpace_parentRingInteraction_pvbs hN)

theorem emptyBonds_mul_stateProjection (hN : 2 ≤ N) {k : ℕ} (hk : k ≤ 1) :
    emptyBonds N * stateProjection (Fin N) k =
      ((N : ℝ) - 2 * k) • stateProjection (Fin N) k := by
  ext σ τ
  rw [emptyBonds, diagonal_mul, Matrix.smul_apply, stateProjection_apply]
  by_cases h : weight σ = k
  · simp [adjacentCount_eq_zero hN (h.trans_le hk), h, Complex.real_smul]
  simp [h]

end WState

end MPSTensor
