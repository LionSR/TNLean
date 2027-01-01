/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Sheet

/-!
# Placement commutes with keeping a sheet

Check the matrix elements on and off a translated block.
The single-letter encoding is common to all vertices.
-/

@[expose] public section

open Matrix ManyBody

namespace TNLean.PEPS.Approximation.Empirical.Sheet

variable {W Z : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]
  {d q : ℕ} (e : Fin q × Z ≃ Fin d)

omit [DecidableEq W] [Fintype Z] in
theorem extend_place {V : Type} [Fintype V] [DecidableEq V]
    (w : W ↪ V) (A : Matrix (W → Fin q) (W → Fin q) ℂ) :
    extend e (placeAlong (X := Qudits V q) w A) =
      placeAlong (X := Qudits V d) w (extend e A) := by
  ext u v
  obtain ⟨⟨x,z⟩, rfl⟩ := (words e V).surjective u
  obtain ⟨⟨y,t⟩, rfl⟩ := (words e V).surjective v
  rw [extend_apply, placeAlong_apply, placeAlong_apply]
  have hx : (fun i ↦ words e V (x,z) (w i)) = words e W (x ∘ w, z ∘ w) := rfl
  have hy : (fun i ↦ words e V (y,t) (w i)) = words e W (y ∘ w, t ∘ w) := rfl
  rw [hx, hy, extend_apply]
  by_cases h : z = t
  · subst t
    have hh (i : V) : words e V (x,z) i = words e V (y,z) i ↔ x i = y i := by
      change e (x i, z i) = e (y i, z i) ↔ _
      simp
    simp only [hh, ite_true, Function.comp_def]
  rw [ite_eq_right h]
  split_ifs with hh hi
  · exfalso
    apply h
    funext i
    by_cases hw : ∃ j, w j = i
    · obtain ⟨j,rfl⟩ := hw
      exact congrFun hi j
    · exact (Prod.mk.inj (e.injective (hh i (not_exists.mp hw)))).2
  all_goals rfl

omit [DecidableEq W] [Fintype Z] in
theorem extend_sum {I : Type*} [Fintype I] (A : I → Matrix (W → Fin q) (W → Fin q) ℂ) :
    extend e (∑ i, A i) = ∑ i, extend e (A i) := by
  ext u v
  obtain ⟨⟨x,z⟩, rfl⟩ := (words e W).surjective u
  obtain ⟨⟨y,t⟩, rfl⟩ := (words e W).surjective v
  by_cases h : z = t <;> simp [extend_apply, Matrix.sum_apply, h]

omit [DecidableEq W] [Fintype Z] in
theorem extend_centered (A : Matrix (W → Fin q) (W → Fin q) ℂ) (s a : ℝ) :
    extend e (s • A - a • 1) = s • extend e A - a • 1 := by
  conv_rhs => rw [← extend_one (W := W) e]
  ext u v
  obtain ⟨⟨x,z⟩, rfl⟩ := (words e W).surjective u
  obtain ⟨⟨y,t⟩, rfl⟩ := (words e W).surjective v
  by_cases h : z = t <;> simp [extend_apply, h]

end TNLean.PEPS.Approximation.Empirical.Sheet
