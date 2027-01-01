/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Rectangle
public import QICLean.Analysis.TensorProduct.CyclicInsertion

/-!
# Independent copies with individual spin labels

Use the tensor power in QICLean, with configurations uncurried
so that each site has both a copy label and a spin location.
Permuting complete copies fixes the vector exactly.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusExtension

open Approximation TorusInformation TorusSeams
open scoped InnerProductSpace

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {q : ℕ} {x : EuclideanSpace ℂ (V → Fin q)} {A B : Finset V}

/-- The tensor power on individually addressable sites. -/
noncomputable def copies (I : Type) [Fintype I] [DecidableEq I]
    (x : EuclideanSpace ℂ (V → Fin q)) : EuclideanSpace ℂ (I × V → Fin q) :=
  WithLp.toLp 2 fun c ↦ EuclideanSpace.tensorPower I x (Function.curry c)

omit [Fintype V] [DecidableEq V] in
theorem copies_apply (x : EuclideanSpace ℂ (V → Fin q)) (c : I × V → Fin q) :
    copies I x c = ∏ i, x (fun v ↦ c (i, v)) := rfl

theorem copies_norm (I : Type) [Fintype I] [DecidableEq I] (hx : ‖x‖ = 1) :
    ‖copies I x‖ = 1 :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.curry I V (Fin q)).symm).norm_map
    (EuclideanSpace.tensorPower I x)).trans (EuclideanSpace.norm_tensorPower hx)

theorem copies_permute (π : Equiv.Perm I) (x : EuclideanSpace ℂ (V → Fin q)) :
    move (π.prodCongr (Equiv.refl V)) (copies I x) = copies I x := by
  ext c
  change (sitePermOp _ *ᵥ (copies I x).ofLp) c = _
  rw [sitePermOp_mulVec]
  exact Fintype.prod_equiv π (fun i ↦ x (fun v ↦ c (π i, v)))
    (fun i ↦ x (fun v ↦ c (i, v))) (fun _ ↦ rfl)

/-- The same region in every copy. -/
def across (I : Type) [Fintype I] (A : Finset V) : Finset (I × V) :=
  Finset.univ ×ˢ A

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
@[simp] theorem mem_across {i : I × V} : i ∈ across I A ↔ i.2 ∈ A := by
  simp [across]

omit [Fintype V] in
theorem across_union (I : Type) [Fintype I] [DecidableEq I] (A B : Finset V) :
    across I (A ∪ B) = across I A ∪ across I B := by ext; simp

theorem across_compl (I : Type) [Fintype I] [DecidableEq I] (A : Finset V) :
    across I Aᶜ = (across I A)ᶜ := by ext; simp

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem across_disjoint (I : Type) [Fintype I] (h : Disjoint A B) :
    Disjoint (across I A) (across I B) := by
  rw [Finset.disjoint_left]
  exact fun _ ha hb ↦ Finset.disjoint_left.mp h (mem_across.mp ha) (mem_across.mp hb)

end TNLean.PEPS.TorusExtension
