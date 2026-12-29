/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Long.Evaluation
import TNLean.MPS.Transfer.Primitivity.Growth.Columns
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Minimal growth before the dimension

If a combination of words kills a reference eigenvector at length
`j ≤ D−2`, both it and every extension on the left commute with the
reference. Any eigenvector in its image would then have invariant
eigenspace for all the letters. This would contradict a full power.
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

variable [IsAlgClosed F]

/-- A nonzero invariant subspace contains an eigenvector. -/
theorem eigen_in {U : Submodule F V} (hu : U ≠ ⊥) (hs : ∀ w ∈ U, X w ∈ U) :
    ∃ μ : F, ∃ w ∈ U, w ≠ 0 ∧ X w = μ • w := by
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (R := F)
    (Nat.pos_of_ne_zero fun h ↦ hu (Submodule.finrank_eq_zero.mp h))
  obtain ⟨a, ha⟩ := End.exists_eigenvalue (X.restrict hs)
  obtain ⟨u, hv⟩ := ha.exists_hasEigenvector
  exact ⟨a, u, u.property, fun h ↦ hv.2 (Subtype.ext h),
    congrArg Subtype.val hv.apply_eq_smul⟩

variable (h : Separated S B D N)

include h

/-- No nonzero operator has both itself and all its left extensions
in the commutant of a separating reference. -/
theorem zero_of_commute (hc : Commute B.val X) (hs : ∀ Y ∈ S, Commute B.val (Y * X)) :
    X = 0 := by
  by_contra hz
  obtain ⟨a, w, hw, hn, he⟩ := eigen_in (X := B.val)
    (show range X ≠ ⊥ from fun hh ↦ hz (range_eq_bot.mp hh)) (by
      rintro _ ⟨u, rfl⟩
      exact ⟨B.val u, LinearMap.congr_fun hc.eq.symm u⟩)
  let U := ker (B.val - a • 1)
  have hw' : w ∈ U := mem_ker.mpr (sub_eq_zero.mpr he)
  have hl := (Submodule.span_singleton_le_iff_mem _ _).mpr hw'
  have ht : Submodule.span F {w} = U :=
    Submodule.eq_of_le_of_finrank_le hl (by
      rw [finrank_span_singleton hn]
      exact h.regular.geometric a)
  have hf : U = ⊤ := by
    apply eq_top_of_invariant h.full (fun h0 ↦ hn (show w ∈ (⊥ : Submodule F V) from
      h0 ▸ hw'))
    intro Y hy z hz'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (ht.ge hz')
    rw [map_smul]
    apply U.smul_mem
    obtain ⟨u, rfl⟩ := hw
    apply mem_ker.mpr
    apply sub_eq_zero.mpr
    calc
      B.val (Y (X u)) = Y (X (B.val u)) := LinearMap.congr_fun (hs Y hy).eq u
      _ = a • Y (X u) := by
        rw [← mul_apply_eq_comp X, ← hc.eq, mul_apply_eq_comp, he, map_smul]
  have hr : finrank F U ≤ 1 := h.regular.geometric a
  rw [hf, finrank_top, ← h.dim] at hr
  have := h.pos
  omega

/-- Through length `D−2`, evaluation at a reference eigenvector is
injective on every word span. -/
theorem kill (hv : B.val v = μ • v) (hn : v ≠ 0) (hj : n + 1 < D) (hx : X ∈ S ^ n)
    (hz : X v = 0) : X = 0 := by
  refine zero_of_commute h (commute_of_kill h hv hn (by omega) hx hz) fun Y hy ↦
    commute_of_kill h hv hn hj ?_ ?_
  · rw [pow_succ']
    exact Submodule.mul_mem_mul hy hx
  rw [mul_apply_eq_comp, hz, map_zero]

/-- Every early word space attains the smallest possible dimension. -/
theorem early (hj : n + 1 < D) : finrank F (S ^ n : Submodule F (End F V)) = n + 1 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by rw [← h.dim]; omega)
  obtain ⟨μ, hm⟩ := End.exists_eigenvalue B.val
  obtain ⟨v, hv⟩ := hm.exists_hasEigenvector
  have he := hv.apply_eq_smul
  have hk : (S ^ n) ⊓ ker (applyₗ v) = (⊥ : Submodule F (End F V)) := by
    exact bot_unique fun X hx ↦ kill h he hv.2 hj hx.1 (mem_ker.mp hx.2)
  have hr := Submodule.finrank_map_add_finrank_inf_ker (applyₗ v) (S ^ n)
  rw [hk, finrank_bot, add_zero] at hr
  rw [← hr]
  exact le_antisymm (eval_bound h he hv.2 (by omega)).1
    (eval_lower h.letter he hv.2 h.full (by rw [← h.dim]; omega))

end

end MPSTensor.WordGrowth.Long
