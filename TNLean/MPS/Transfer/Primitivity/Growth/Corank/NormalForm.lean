/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corank.Chain
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# A single occurrence modulo the centralizer

For `j < D` the `j` placements of `Y` among `j−1` copies of `X`
give independent commutators with `X`. Under the small-commutator
hypothesis they exhaust the image, so every product of that length
is a linear combination of them modulo an operator commuting with `X`.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Corank.Chain

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}
variable {D : ℕ} (c : Chain S X Y D) {A H : End F V}

/-- Each vector before the end of the chain is nonzero. -/
theorem e_ne_zero {i : ℕ} (hi : i < D) : c.e i ≠ 0 := by
  have := c.coord hi i
  intro h
  simp [h] at this

/-- A positive shift kills the last basis vector. -/
theorem shift_last {a : ℕ} (ha : 0 < a) : (X ^ a) (c.e (D - 1)) = 0 :=
  (c.shift _ _).trans (c.vanish (by omega))

/-- The left endpoint functional reads zero after a positive shift. -/
theorem first_shift {a : ℕ} (ha : 0 < a) (z : V) : c.p 0 ((X ^ a) z) = 0 := by
  have hd := c.hd
  have he : (c.p 0).comp (X ^ a) = 0 := by
    apply c.ext_maps
    intro i _
    rw [comp_apply, c.shift, c.coord (by omega : 0 < D), ite_eq_right (by omega)]
    rfl
  exact LinearMap.congr_fun he z

/-- The last nonzero power is a rank-one matrix unit. -/
theorem last_power : X ^ (D - 1) = (c.p 0).smulRight (c.e (D - 1)) := by
  have hd := c.hd
  apply c.ext_maps
  intro i hi
  rw [c.shift, smulRight_apply, c.coord (by omega : 0 < D)]
  by_cases h : i = 0
  · simp [h]
  rw [c.vanish (by omega : D ≤ i + (D - 1)), ite_eq_right (Ne.symm h), zero_smul]

/-- The rank-one endpoints of any commuting operator are scaled by
the same scalar. -/
theorem endpoints (hh : Commute X H) :
    ∃ b : F, H (c.e (D - 1)) = b • c.e (D - 1) ∧
      ∀ z, c.p 0 (H z) = b * c.p 0 z := by
  have hd := c.hd
  have hr := (hh.pow_left (D - 1)).eq
  rw [c.last_power] at hr
  have hz (z : V) : c.p 0 (H z) • c.e (D - 1) = c.p 0 z • H (c.e (D - 1)) := by
    simpa only [mul_apply_eq_comp, smulRight_apply, map_smul] using LinearMap.congr_fun hr z
  have hv := hz (c.e 0)
  rw [c.coord (by omega : 0 < D), ite_eq_left rfl, one_smul] at hv
  refine ⟨_, hv.symm, fun z ↦ ?_⟩
  have hu := hz z
  rw [← hv, smul_smul, mul_comm] at hu
  exact smul_left_injective F (c.e_ne_zero (by omega : D - 1 < D)) hu

/-- One placement of the closing letter in a word of length `n`. -/
def singleWord (X Y : End F V) (i : Fin n) : End F V :=
  X ^ i.val * Y * X ^ (n - 1 - i.val)

include c in
/-- The placement is a word of the indicated length. -/
theorem singleWord_mem (i : Fin n) : singleWord X Y i ∈ S ^ n := by
  have hm : X ^ i.val * Y ∈ S ^ (i.val + 1) := by
    rw [pow_succ]
    exact Submodule.mul_mem_mul (S.pow_mem_pow c.hx _) c.hy
  have h := Submodule.mul_mem_mul hm (S.pow_mem_pow c.hx (n - 1 - i.val))
  rwa [← pow_add, show i.val + 1 + (n - 1 - i.val) = n by omega] at h

include c in
/-- Distinct placements of one closing letter have linearly independent
commutators, at all lengths below the dimension. -/
theorem independent_commutators (hn : n < D) :
    LinearIndependent F (fun i : Fin n ↦ sylvester (F := F) X X (singleWord X Y i)) := by
  classical
  let L := sylvester (F := F) X X
  refine Fintype.linearIndependent_iff.mpr fun a ha i ↦ ?_
  by_contra hi
  let s := Finset.univ.filter fun j ↦ a j ≠ 0
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let m := s.max' hs
  have hm : a m ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  let v := c.e (D - n + m.val)
  have htri (j : Fin n) (hj : j < m) : L (singleWord X Y j) v = 0 := by
    simp only [L, v, sylvester_apply, LinearMap.sub_apply, singleWord, mul_apply_eq_comp,
      c.step, c.shift]
    rw [c.vanish (by omega : D ≤ D - n + m.val + (n - 1 - j.val)),
      c.vanish (by omega : D ≤ D - n + m.val + 1 + (n - 1 - j.val))]
    simp
  have hdiag : L (singleWord X Y m) v = c.e (m.val + 1) := by
    simp only [L, v, sylvester_apply, LinearMap.sub_apply, singleWord, mul_apply_eq_comp,
      c.step, c.shift]
    rw [show D - n + m.val + (n - 1 - m.val) = D - 1 by omega,
      c.vanish (by omega : D ≤ D - n + m.val + 1 + (n - 1 - m.val)), c.reset, c.shift, c.step]
    simp
  have hzero : ∑ j, a j • L (singleWord X Y j) v = 0 := by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun ha v
  rw [Fintype.sum_eq_single m, hdiag] at hzero
  · exact smul_ne_zero hm (c.e_ne_zero (by omega)) hzero
  · intro j hj
    by_cases ha : a j = 0
    · simp [ha]
    have hle : j ≤ m := Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    rw [htri j (lt_of_le_of_ne hle hj), smul_zero]

include c in
/-- Below the dimension, any word combination differs from a linear
combination of single placements by an operator commuting with `X`. -/
theorem decompose (hn : n < D) (ha : A ∈ S ^ n) :
    ∃ (H : End F V) (a : Fin n → F), Commute X H ∧
      A = H + ∑ i, a i • singleWord X Y i := by
  let L := sylvester (F := F) X X
  have : Module.Finite F V := Module.Finite.of_basis c.b
  let U := Submodule.span F (Set.range fun i : Fin n ↦ L (singleWord X Y i))
  have hl : U ≤ (S ^ n).map L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_map_of_mem (c.singleWord_mem i)
  have he : U = (S ^ n).map L := by
    refine Submodule.eq_of_le_of_finrank_le hl ?_
    have hr : finrank F U = n := (finrank_span_eq_card (c.independent_commutators hn)).trans
      (Fintype.card_fin n)
    rw [hr]
    exact c.small n
  have hu : L A ∈ U := by rw [he]; exact Submodule.mem_map_of_mem ha
  obtain ⟨a, heq⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hu
  refine ⟨A - ∑ i, a i • singleWord X Y i, a, ?_, (sub_add_cancel _ _).symm⟩
  apply sub_eq_zero.mp
  change L (A - ∑ i, a i • singleWord X Y i) = 0
  simp only [map_sub, map_sum, map_smul, heq, sub_self]

end MPSTensor.WordGrowth.Corank.Chain
