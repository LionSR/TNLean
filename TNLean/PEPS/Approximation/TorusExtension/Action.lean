/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusExtension.Copies

/-!
# Testing one copy in a labelled product

A matrix on a single copy acts on its own factor. In particular a
test restricted to one copy has exactly its original expectation.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusExtension

open Approximation TorusInformation TorusSeams
open scoped InnerProductSpace

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {q : ℕ} {x : EuclideanSpace ℂ (V → Fin q)} {A B : Finset V}

/-- Embed one copy by its index. -/
def slot (i : I) : V ↪ I × V := ⟨Prod.mk i, fun _ _ h ↦ (Prod.mk.inj h).2⟩

/-- A product of possibly different input vectors. -/
noncomputable def factors (v : I → EuclideanSpace ℂ (V → Fin q)) :
    EuclideanSpace ℂ (I × V → Fin q) :=
  WithLp.toLp 2 fun c ↦ EuclideanSpace.piTensor v (Function.curry c)

theorem factors_inner (v w : I → EuclideanSpace ℂ (V → Fin q)) :
    ⟪factors v, factors w⟫_ℂ = ∏ i, ⟪v i, w i⟫_ℂ :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.curry I V (Fin q)).symm).inner_map_map
    (EuclideanSpace.piTensor v) (EuclideanSpace.piTensor w)).trans
      (EuclideanSpace.inner_piTensor v w)

theorem slot_action (i : I) (v : I → EuclideanSpace ℂ (V → Fin q))
    (M : Matrix (V → Fin q) (V → Fin q) ℂ) :
    toEuclideanLin (placeAlong (X := Qudits (I × V) q) (slot i) M) (factors v) =
      factors (Function.update v i (toEuclideanLin M (v i))) := by
  ext c
  let g (a : V → Fin q) (j : I × V) := if j.1 = i then a j.2 else c j
  have hg : ∀ a u, g a (slot i u) = a u := fun a u ↦ ite_eq_left rfl
  have hg' : ∀ a u, (∀ t, slot i t ≠ u) → g a u = c u := by
    rintro a ⟨j, t⟩ h
    exact ite_eq_right (fun he ↦ h t (congrArg (fun k ↦ (k, t)) he.symm))
  refine (placeAlong_mulVec_apply_of (X := Qudits (I × V) q) (slot i) M (factors v).ofLp
    c g hg hg').trans ?_
  let x := Function.update v i (toEuclideanLin M (v i))
  change (∑ a, M (fun u ↦ c (i, u)) a * ∏ j, v j (fun u ↦ g a (j, u))) =
    ∏ j, x j (fun u ↦ c (j, u))
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : x i = toEuclideanLin M (v i) := Function.update_self _ _ _
  have he : x i (fun u ↦ c (i, u)) = ∑ a, M (fun u ↦ c (i, u)) a * v i a := by
    rw [hi]
    rfl
  rw [he, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ v j (fun u ↦ g a (j, u)))
    (Finset.mem_univ i), mul_assoc]
  refine congrArg (_ * ·) (congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j hj ↦ ?_))
  · simp [g]
  · have hji := (Finset.mem_erase.mp hj).1
    simp [x, g, hji]

theorem slot_inner (i : I) (hx : ‖x‖ = 1) (M : Matrix (V → Fin q) (V → Fin q) ℂ) :
    ⟪copies I x, toEuclideanLin (placeAlong (X := Qudits (I × V) q) (slot i) M)
      (copies I x)⟫_ℂ = ⟪x, toEuclideanLin M x⟫_ℂ := by
  change ⟪factors (fun _ : I ↦ x), toEuclideanLin _ (factors (fun _ : I ↦ x))⟫_ℂ = _
  rw [slot_action, factors_inner, Finset.prod_eq_single i, Function.update_self]
  · intro j _ hj
    rw [Function.update_of_ne hj, inner_self_eq_norm_sq_to_K]
    simp [hx]
  · simp

theorem slot_matches (i : I) (hx : ‖x‖ = 1) :
    Matches (Function.Embedding.refl V) (slot i) x (copies I x) 0 := by
  intro M _
  rw [placeAlong_refl, slot_inner i hx, sub_self, norm_zero]

end TNLean.PEPS.TorusExtension
