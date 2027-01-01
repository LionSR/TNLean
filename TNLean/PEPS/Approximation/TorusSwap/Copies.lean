/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusConstraints.Sector
public import TNLean.PEPS.Approximation.TorusPreparation.Join

/-!
# The joint physical projection

The product of the two single-copy tests projects onto both
physical copies of a ket. This is still a physical projection
when each copy includes an arbitrary spectator.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSwap

open Approximation.Periodic (Ket Density)
open TorusPreparation TorusExtension TorusCover TorusSeams
open Function ManyBody.GlobalMarkov

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {q : ℕ} {u : Ket V q} {z : Ket W q} {f : V ↪ W} {A B C S T : Finset V}

/-- Keep both replica labels and embed the spins in each copy. -/
def both (f : V ↪ W) : Fin 2 × V ↪ Fin 2 × W :=
  (Embedding.refl _).prodMap f

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
@[simp] theorem both_apply (f : V ↪ W) (j : Fin 2) (x : V) : both f (j, x) = (j, f x) :=
  rfl

private theorem bare_projections (u : Ket V q) :
    test (slot (1 : Fin 2)) u * test (slot (0 : Fin 2)) u =
      vecMulVec (copies (Fin 2) u).ofLp (star (copies (Fin 2) u).ofLp) := by
  classical
  ext a b
  have hs (i : Fin 2) (x : V) : slot i x = (i, x) := rfl
  let c : Fin 2 × V → Fin q := fun p ↦ if p.1 = 0 then a p else b p
  have hl : ∀ p, (∀ x : V, slot (1 : Fin 2) x ≠ p) → a p = c p := by
    rintro ⟨j, x⟩ hj
    fin_cases j
    · simp [c]
    · exact absurd rfl (hj x)
  have hr : ∀ p, (∀ x : V, slot (0 : Fin 2) x ≠ p) → c p = b p := by
    rintro ⟨j, x⟩ hj
    fin_cases j
    · exact absurd rfl (hj x)
    · simp [c]
  rw [Matrix.mul_apply, Finset.sum_eq_single c, test, test, placeAlong_apply, placeAlong_apply,
    ite_eq_left hl, ite_eq_left hr]
  · simp only [Fin.isValue, hs, one_ne_zero, ↓reduceIte, vecMulVec_apply, Pi.star_apply,
      RCLike.star_def, copies_apply, Fin.prod_univ_two, star_mul', c]
    change u (fun v ↦ a (1, v)) * star (u (fun v ↦ b (1, v))) *
      (u (fun v ↦ a (0, v)) * star (u (fun v ↦ b (0, v)))) = _
    simp only [Complex.star_def]
    ring
  · intro y _ hy
    rw [test, test, placeAlong_apply, placeAlong_apply]
    split_ifs with h₁ h₂ <;> simp only [zero_mul, mul_zero]
    exfalso
    apply hy
    funext p
    obtain ⟨j, x⟩ := p
    fin_cases j
    · exact (h₁ _ (by simp [hs])).symm.trans (hl _ (by simp [hs]))
    · exact (h₂ _ (by simp [hs])).trans (hr _ (by simp [hs])).symm
  · simp

omit [DecidableEq V] in
/-- Physical projections in the two slots multiply to the joint test. -/
theorem joint (f : V ↪ W) (u : Ket V q) :
    test (f.trans (slot (1 : Fin 2))) u * test (f.trans (slot (0 : Fin 2))) u =
      test (both f) (copies (Fin 2) u) := by
  classical
  change test ((slot (1 : Fin 2)).trans (both f)) u *
    test ((slot (0 : Fin 2)).trans (both f)) u = _
  rw [test, test, test, ← placeAlong_placeAlong, ← placeAlong_placeAlong,
    ← placeAlong_mul]
  exact congrArg (placeAlong (X := Qudits (Fin 2 × W) q) (both f)) (bare_projections u)

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem map_both (f : V ↪ W) (S : Finset V) :
    (across (Fin 2) S).map (both f) = across (Fin 2) (S.map f) := by
  ext ⟨i, x⟩
  fin_cases i <;> simp [Finset.mem_map, Prod.exists, mem_across]

omit [DecidableEq V] in
theorem slot_fix (i : Fin 2) (hz : toEuclideanLin (test f u) z = z) :
    toEuclideanLin (test (f.trans (slot i)) u) (copies (Fin 2) z) = copies (Fin 2) z := by
  rw [test, ← placeAlong_placeAlong]
  change toEuclideanLin (placeAlong (X := Qudits (Fin 2 × W) q) (slot i) (test f u))
    (factors (fun _ ↦ z)) = factors (fun _ ↦ z)
  rw [slot_action, hz, update_eq_self]

end TNLean.PEPS.TorusSwap
