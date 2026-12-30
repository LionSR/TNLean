/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Periodic.CyclicProjection
public import TNLean.MPS.Transfer.Primitivity.Growth.Graded.Transport
public import TNLean.MPS.Transfer.Primitivity.Growth.Blocking
import QICLean.Kraus.Wielandt.Inequality.Shitov
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A period-sensitive threshold for cyclic matrix spans

At period one use the sharp companion bound for normal tuples. At
higher periods apply the dimension count across an entire period via
the block projections. The result never exceeds the period-one bound.

Project result.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators

namespace MPSTensor

variable {D m : ℕ} [NeZero m]
variable (Q : ZMod m → Matrix (Fin D) (Fin D) ℂ)

/-- For period one take the optimal positive normal bound. Otherwise
`max (2D, ⌊D²/m⌋) - 1` suffices, linear for periods proportional to `D`. -/
def cyclicWordSpanBound (D m : ℕ) : ℕ :=
  if m = 1 then blockInjectivityBound D else WordGrowth.Graded.bound D m

/-- A known period can only reduce the universal threshold. -/
theorem cyclicWordSpanBound_le (D m : ℕ) [NeZero m] :
    cyclicWordSpanBound D m ≤ blockInjectivityBound D := by
  unfold cyclicWordSpanBound
  split
  · exact le_rfl
  rename_i hm
  have h₂ : 2 ≤ m := by have := NeZero.pos m; omega
  have h := blockInjectivityBound_add D
  have ha : 2 * D ≤ blockInjectivityBound D + 1 := by
    have : 3 * D ≤ D ^ 2 + 2 := by
      by_cases he : D = 0
      · simp [he]
      by_cases ht : D = 1
      · simp [ht]
      nlinarith [Nat.mul_le_mul_left (D - 1) (show 2 ≤ D by omega),
        Nat.sub_add_cancel (show 1 ≤ D by omega)]
    omega
  have hb : D ^ 2 / m < blockInjectivityBound D + 2 := by
    apply (Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr
    exact lt_of_lt_of_le (by nlinarith) (Nat.mul_le_mul_left _ h₂)
  unfold WordGrowth.Graded.bound
  omega

variable {α : Type*} [Finite α] (A : MPTensor α (Fin D))
variable (ho : ∀ u v, Q u * Q v = if u = v then Q u else 0)
variable (he : ∑ u, Q u = 1)
variable (hshift : ∀ u i, Q u * A i = A i * Q (u + 1))

include ho he hshift in
/-- Exact saturation from an arbitrary eventual cyclic span witness. The
witness supplies no quantitative information to the resulting bound. -/
theorem wordSpan_eq_cyclicMatrixSubspace_of_bound (hd : 0 < D)
    (h : ∃ N, ∀ j ≥ N, Kraus.wordSpan A j = cyclicMatrixSubspace Q j)
    {n : ℕ} (hn : cyclicWordSpanBound D m ≤ n) :
    Kraus.wordSpan A n = cyclicMatrixSubspace Q n := by
  unfold cyclicWordSpanBound at hn
  split at hn
  · rename_i hm
    have : Subsingleton (ZMod m) := ZMod.subsingleton_iff.mpr hm
    have hq (u : ZMod m) : Q u = 1 := by
      have hs : ∑ v, Q v = Q u := Fintype.sum_eq_single u
        (fun v hv ↦ False.elim (hv (Subsingleton.elim _ _)))
      exact hs.symm.trans he
    have ht (j : ℕ) : cyclicMatrixSubspace Q j = ⊤ := by
      refine top_unique fun X _ u ↦ ?_
      rw [hq, hq, Matrix.one_mul, Matrix.mul_one]
    obtain ⟨N, hN⟩ := h
    have hA : Kraus.IsNormal A :=
      ⟨N + 1, Nat.succ_pos _, (hN _ (Nat.le_succ _)).trans (ht _)⟩
    rw [ht]
    exact isNBlkInjective_of_blockInjectivityBound_le A hA le_rfl hn
  let T := Submodule.span ℂ (Set.range A)
  have hle (i : ℕ) : T ^ i ≤ cyclicMatrixSubspace Q i := by
    rw [show T ^ i = Kraus.wordSpan A i from (Kraus.wordSpan_eq_span_range_pow A i).symm]
    exact wordSpan_le_cyclicMatrixSubspace A Q hshift i
  have hunit : cyclicProjection Q 0 1 = 1 := cyclicProjection_fixed Q ho he
    (fun u ↦ by simp)
  rw [Kraus.wordSpan_eq_span_range_pow, ← range_cyclicProjection Q ho he]
  apply WordGrowth.Graded.pow_eq_range_of_equiv Matrix.toLinAlgEquiv' T (cyclicProjection Q)
    (NeZero.pos m) (cyclicProjection_periodic Q) hunit
    (fun hx ↦ cyclicProjection_mul Q (hle _ hx))
    (fun {_ _} hij hj {_} hx ↦ cyclicProjection_zero Q ho hij hj (hle _ hx))
    _ (by simpa using hd) (by simpa using hn)
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun j hj ↦ ?_⟩
  rw [range_cyclicProjection Q ho he, ← hN j hj, Kraus.wordSpan_eq_span_range_pow]

end MPSTensor
