/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.OrbitLength
public import TNLean.MPS.Transfer.Primitivity.Growth.StableRank
import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Copies
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.CharZero.Infinite

/-!
# The short-orbit alternative forces a scalar power

An eigenvector in a flag space gives a self-transition in the very
next word space. Its rank must be large enough to prevent a nonzero
trace at the complementary length. The orbit estimate then forces
periodicity for each relative letter.
-/

@[expose] public section

noncomputable section

open Module LinearMap Wielandt

namespace MPSTensor.WordGrowth.Regular

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

variable {B : (End F V)ˣ} {i t D : ℕ}

/-- Commutation with a letter space having a full power implies
scalarity. -/
theorem scalar_of_commute [IsAlgClosed F] (he : S ^ N = ⊤)
    (hx : ∀ Y ∈ S, Commute X Y) : ∃ c : F, X = c • 1 := by
  cases subsingleton_or_nontrivial V
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨c, hc⟩ := End.exists_eigenvalue X
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have ht : ker (X - c • 1) = ⊤ := by
    apply eq_top_of_invariant he (fun h ↦ hv.2 (show v ∈ (⊥ : Submodule F V) by
      rw [← h]
      exact mem_ker.mpr (sub_eq_zero.mpr hv.apply_eq_smul)))
    intro Y hy w hw
    have heq : X w = c • w := sub_eq_zero.mp (mem_ker.mp hw)
    apply mem_ker.mpr
    change X (Y w) - c • Y w = 0
    rw [← mul_apply_eq_comp, (hx Y hy).eq, mul_apply_eq_comp, heq, map_smul, sub_self]
  exact ⟨c, sub_eq_zero.mp (ker_eq_top.mp ht)⟩

/-- An observation intertwining a unit with a scalar multiple of it
has a self-transition. -/
theorem follows_of_mode {μ : F} (he : turn B X = μ • X) : Follows X B.val X := by
  refine ⟨?_, ?_⟩
  · rw [range_comp, (isUnit_iff_range_eq_top _).mp B.isUnit, Submodule.map_top]
  intro v hv
  change (X * B.val) v = 0
  rw [(turn_eq_smul B).mp he, LinearMap.smul_apply, mul_apply_eq_comp,
    mem_ker.mp hv, map_zero, smul_zero]

/-- Every nonzero self-transition detects a nonzero trace after
at most the observation cost, and at every larger length. -/
theorem exists_trace_of_follows (hd : 2 ≤ finrank F V) (hn : 0 < N)
    (he : S ^ N = ⊤) (hx : X ≠ 0) (hy : Y ∈ S) (hf : Follows X Y X)
    (hi : finrank F V * finrank F (range X) ≤ i + 1) :
    ∃ A ∈ S ^ i, trace F V (X * A) ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, X v ≠ 0 := by
    by_contra! h
    exact hx (LinearMap.ext h)
  obtain ⟨f, hf'⟩ := Module.Projective.exists_dual_eq_one F hv
  have hm : X * f.smulRight v ∈ (S ^ i).map (postcomp V X) := by
    rw [hf.self_full hy hx hd hn he hi]
    exact ⟨_, rfl⟩
  obtain ⟨A, ha, heq⟩ := hm
  refine ⟨A, ha, ?_⟩
  change X * A = _ at heq
  rw [heq, show X * f.smulRight v = f.smulRight (X v) from
    LinearMap.ext fun _ ↦ map_smul X _ _, trace_smulRight, hf']
  exact one_ne_zero

namespace Separated

variable (h : Separated S B D N)

include h

/-- A mode of rank `r` in the `t`th flag space costs more than the
remaining `D(D−1)+1−t` dimensions of observation growth. -/
theorem cost {μ : F} (ht : t ≤ D * (D - 1)) (hy : Y ∈ flag S B t)
    (hn : Y ≠ 0) (he : turn B Y = μ • Y) :
    D * (D - 1) + 1 < D * finrank F (range Y) + t := by
  let A := B.val ^ (t + 1) * Y
  have hm : A ∈ S ^ (t + 1) := mem_layer.mp (flag_le h.letter t hy)
  have ha : A ≠ 0 := fun hA ↦ hn ((B.isUnit.pow (t + 1)).mul_left_cancel
    (show B.val ^ (t + 1) * Y = B.val ^ (t + 1) * 0 by rw [mul_zero]; exact hA))
  have hf : Follows A B.val A := by
    apply follows_of_mode (μ := μ)
    unfold A
    rw [turn_mul_pow, he, mul_smul_comm]
  have hd := h.pos
  by_contra! hc
  obtain ⟨Z, hz, hne⟩ := exists_trace_of_follows (by rw [← h.dim]; omega) h.active h.full
    ha h.letter hf (i := D * (D - 1) - t) (by
      unfold A
      rw [rank_mul_unit (B.isUnit.pow _), ← h.dim]
      omega)
  apply hne
  apply mem_ker.mp
  apply h.vanish
  rw [show D * (D - 1) + 1 = (t + 1) + (D * (D - 1) - t) by omega, pow_add]
  exact Submodule.mul_mem_mul hm hz

/-- If no relative letter fills the commutator space, the reference
power commutes with every letter and is scalar. -/
theorem power_scalar [CharZero F] [IsAlgClosed F]
    (hs : ∀ X ∈ layer S B 1, finrank F (orbit (turn B) (diff B X)) ≠ D * (D - 1)) :
    ∃ c : F, B.val ^ D = c • 1 := by
  apply scalar_of_commute h.full
  intro Y hy
  let Z := (B⁻¹).val * Y
  have hz : Z ∈ layer S B 1 := mem_one.mpr (by unfold Z; rwa [Units.mul_inv_cancel_left])
  have ht := (h.dichotomy hz rfl).resolve_right (hs Z hz)
  have hp := periodic_of_short h.pos h.dim h.regular h.zero rfl ht (by
    intro μ X hx hn he
    apply h.cost (h.orbit_le_max Z) _ hn he
    rwa [h.flag_eq_orbit hz rfl])
  have hh := slide B D Z
  rw [hp] at hh
  have hc : Commute (B.val ^ D) Z := hh
  have hu : B.val * Z = Y := Units.mul_inv_cancel_left _ _
  rw [← hu]
  exact ((Commute.refl _).pow_left D).mul_right hc

end Separated

end MPSTensor.WordGrowth.Regular
