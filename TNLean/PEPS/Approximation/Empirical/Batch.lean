/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Attenuation

/-!
# Testing a whole list of noncommuting averages

Split the filter product at any chosen test. Only the filters
applied after it can move its spectral mass back to the tail.
Their shifts add. The tail estimate is uniform over the list and
does not require any lower bound on the intermediate norms.
-/

@[expose] public section

open Matrix Adiabatic
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.Approximation.Empirical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
  {L : List (Matrix ι ι ℂ)} {b r : ℝ} {d : ℕ}

/-- A list of centered contractions with bounded pairwise shifts. -/
structure Tests (L : List (Matrix ι ι ℂ)) (b : ℝ) : Prop where
  nonneg : 0 ≤ b
  hermitian : ∀ A ∈ L, A.IsHermitian
  norm : ∀ A ∈ L, ‖A‖ ≤ 1
  shift : ∀ A ∈ L, ∀ B ∈ L, Shift A B b

/-- Apply the rightmost filter first. -/
noncomputable def batch (L : List (Matrix ι ι ℂ)) (d : ℕ) : Matrix ι ι ℂ :=
  (L.map fun A ↦ attenuate A d).prod

theorem batch_cons (A : Matrix ι ι ℂ) (L : List (Matrix ι ι ℂ)) (d : ℕ) :
    batch (A :: L) d = attenuate A d * batch L d := rfl

theorem Tests.subset (h : Tests L b) {M} (hm : M ⊆ L) : Tests M b :=
  ⟨h.nonneg, fun A ha ↦ h.hermitian A (hm ha), fun A ha ↦ h.norm A (hm ha),
    fun A ha B hb ↦ h.shift A (hm ha) B (hm hb)⟩

theorem Tests.contract (h : Tests L b) (d : ℕ) : ‖batch L d‖ ≤ 1 := by
  induction L with
  | nil => exact CStarRing.norm_le_one_of_mem_unitary (one_mem _)
  | cons A L ih =>
    rw [batch_cons]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_attenuate (h.hermitian A List.mem_cons_self)
        (h.norm A List.mem_cons_self) d)).trans ?_)
    exact ih (h.subset (List.subset_cons_of_subset _ (List.Subset.refl _)))

theorem shift_batch (hA : A.IsHermitian) (hb : 0 ≤ b)
    (h : ∀ X ∈ L, Shift A X b) (d : ℕ) :
    Shift A (batch L d) (L.length * (d * (2 * b))) := by
  induction L with
  | nil => exact shift_of_commute hA (Commute.one_right _) (by simp)
  | cons X L ih =>
    rw [batch_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact ((h X List.mem_cons_self).attenuate hA hb d).mul
      (ih fun Y hy ↦ h Y (List.mem_cons_of_mem _ hy)) hA

theorem Tests.tail_bound (h : Tests L b) (hA : A ∈ L)
    (hs : L.length * (d * (2 * b)) ≤ r) :
    ‖tail A (r + r) * batch L d‖ ≤ Real.exp (d * -(r ^ 2)) := by
  have hr : 0 ≤ r := le_trans (by have := h.nonneg; positivity) hs
  have ha := h.hermitian A hA
  have hn := h.norm A hA
  obtain ⟨U, V, rfl⟩ := List.append_of_mem hA
  have hU : U ⊆ U ++ A :: V := fun _ he ↦ List.mem_append_left _ he
  have hV : V ⊆ U ++ A :: V := fun _ he ↦ List.mem_append_right _ (List.mem_cons_of_mem _ he)
  have hw : U.length * (d * (2 * b)) ≤ r :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simp))
      (by have := h.nonneg; positivity)).trans hs
  have hu := shift_batch ha h.nonneg (fun B hB ↦ h.shift A hA B (hU hB)) d
  have he : batch (U ++ A :: V) d = batch U d * (attenuate A d * batch V d) := by
    simp only [batch, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  rw [he, ← Matrix.mul_assoc, hu.tail_eq ha (add_le_add le_rfl hw),
    Matrix.mul_assoc, ← Matrix.mul_assoc (tail A r)]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_)
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_tail _ _)).trans ((h.subset hU).contract d))
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      ((h.subset hV).contract d)).trans (tail_decay ha hn hr d))

end TNLean.PEPS.Approximation.Empirical
