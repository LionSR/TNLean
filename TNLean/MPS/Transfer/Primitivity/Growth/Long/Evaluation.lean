/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Flag
public import TNLean.Algebra.SubspaceRank
import TNLean.MPS.Transfer.Primitivity.Growth.Columns
import TNLean.MPS.Transfer.Primitivity.Growth.Corank.SmallCommutators
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Evaluation on a reference eigenvector

A nonzero eigenvector of an invertible letter sees at least one new
dimension per step until saturation. Under separation and the trace
obstruction, this already uses the entire commutator budget through
length `D−1`. Thus a word combination killing the eigenvector must
commute with the reference letter.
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

open Regular

variable {B : (End F V)ˣ} {v : V} {μ : F} {D : ℕ}

section

variable (hb : B.val ∈ S) (hv : B.val v = μ • v) (hn : v ≠ 0)
include hb hv hn

omit [Module.Finite F V] in
/-- The images of a reference eigenvector are nested. -/
theorem eval_step (j : ℕ) :
    (S ^ j).map (applyₗ v) ≤ (S ^ (j + 1)).map (applyₗ v) := by
  have hm : μ ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hv
    apply hn
    calc
      v = (B⁻¹).val (B.val v) := by rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
      _ = 0 := by rw [hv, map_zero]
  rintro _ ⟨Z, hz, rfl⟩
  refine ⟨μ⁻¹ • (Z * B.val), ?_, ?_⟩
  · rw [pow_succ]
    exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul hz hb)
  change (μ⁻¹ • (Z * B.val)) v = Z v
  rw [LinearMap.smul_apply, mul_apply_eq_comp, hv, map_smul, inv_smul_smul₀ hm]

omit [Module.Finite F V] in
/-- The original eigenvector remains available. -/
theorem eval_mem (j : ℕ) : v ∈ (S ^ j).map (applyₗ v) := by
  induction j with
  | zero => exact ⟨1, by rw [pow_zero]; exact Submodule.one_le.mp le_rfl, rfl⟩
  | succ j ih => exact eval_step hb hv hn j ih

/-- The reachable space from an eigenvector grows at least linearly. -/
theorem eval_lower (he : S ^ N = ⊤) (hj : n < finrank F V) :
    n + 1 ≤ finrank F ((S ^ n).map (applyₗ v)) := by
  induction n with
  | zero =>
    have hl := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (eval_mem hb hv hn 0))
    rwa [finrank_span_singleton hn] at hl
  | succ j ih =>
    by_cases ht : (S ^ (j + 1)).map (applyₗ v) = ⊤
    · rwa [ht, finrank_top]
    have hl : (S ^ j).map (applyₗ v) < (S ^ (j + 1)).map (applyₗ v) := by
      refine lt_of_le_of_ne (eval_step hb hv hn j) fun heq ↦ ht ?_
      rw [← heq]
      apply eq_top_of_invariant he (fun hh ↦ hn (show v ∈ (⊥ : Submodule F V) by
        rw [← hh]
        exact eval_mem hb hv hn j))
      rintro X hx _ ⟨Y, hy, rfl⟩
      rw [heq]
      exact ⟨X * Y, by rw [pow_succ']; exact Submodule.mul_mem_mul hx hy, rfl⟩
    exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt hl))

end

/-- Equality in the dimension inequality for a restricted map implies
injectivity on that subspace. -/
theorem zero_of_eval (f : V →ₗ[F] W) {U : Submodule F V}
    (hd : finrank F U ≤ finrank F (U.map f)) (hu : v ∈ U) (hf : f v = 0) : v = 0 := by
  have hk : U ⊓ ker f = ⊥ := Submodule.finrank_eq_zero.mp (by
    have := Submodule.finrank_map_add_finrank_inf_ker f U
    omega)
  exact (show v ∈ (⊥ : Submodule F V) from hk ▸
    (show v ∈ U ⊓ ker f from ⟨hu, mem_ker.mpr hf⟩))

variable [Infinite F] (h : Separated S B D N) (hv : B.val v = μ • v) (hn : v ≠ 0)
include h hv hn

/-- Each commutator dimension at an early length is detected on any
reference eigenvector. -/
theorem eval_bound (hj : n < D) :
    finrank F ((S ^ n).map (applyₗ v)) ≤ n + 1 ∧
    finrank F ((S ^ n).map (sylvester (F := F) B.val B.val)) ≤
      finrank F (((S ^ n).map (sylvester (F := F) B.val B.val)).map (applyₗ v)) := by
  let U := (S ^ n).map (applyₗ v)
  let W := (S ^ n).map (sylvester (F := F) B.val B.val)
  let A := B.val - μ • (1 : End F V)
  have hp : U.map A ≤ W.map (applyₗ v) := by
    rintro _ ⟨_, ⟨X, hx, rfl⟩, rfl⟩
    refine ⟨_, Submodule.mem_map_of_mem hx, ?_⟩
    change (sylvester B.val B.val X) v = A (X v)
    simp only [A, sylvester_apply, LinearMap.sub_apply, mul_apply_eq_comp, hv, map_smul,
      LinearMap.smul_apply, one_apply_eq_self]
  have hr := Submodule.finrank_map_add_finrank_inf_ker A U
  have hk := (Submodule.finrank_mono (inf_le_right (a := U) (b := ker A))).trans
    (h.regular.geometric μ)
  have h₁ : n + 1 ≤ finrank F U := eval_lower h.letter hv hn h.full (h.dim ▸ hj)
  have h₂ : finrank F W ≤ n := Corank.small_commutators_of_trace h.letter h.letter B.isUnit
    (by rw [h.dim]) h.vanish (fun i hi hi' ↦ ⟨_, h.letter, B.isUnit,
      h.shift i hi (Nat.le_of_lt_succ hi')⟩) n
  have h₃ := Submodule.finrank_mono hp
  have h₄ := Submodule.finrank_map_le (applyₗ v) W
  change finrank F U ≤ n + 1 ∧ finrank F W ≤ finrank F (W.map (applyₗ v))
  have hm : finrank F U ≤ finrank F (W.map (applyₗ v)) + 1 :=
    hr.ge.trans (Nat.add_le_add h₃ hk)
  exact ⟨hm.trans (Nat.add_le_add_right (h₄.trans h₂) 1),
    h₂.trans (Nat.le_of_succ_le_succ (h₁.trans hm))⟩

/-- A word combination of length at most `D−1` killing a reference
eigenvector commutes with the reference operator. -/
theorem commute_of_kill (hj : n < D) (hx : X ∈ S ^ n) (hz : X v = 0) :
    Commute B.val X := by
  have hc := zero_of_eval (applyₗ v) (eval_bound h hv hn hj).2 (Submodule.mem_map_of_mem hx)
    (show (sylvester B.val B.val X) v = 0 by
      simp [sylvester_apply, mul_apply_eq_comp, hv, hz])
  exact sub_eq_zero.mp hc

end MPSTensor.WordGrowth.Long
