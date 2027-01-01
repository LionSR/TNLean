/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.GroupTheory.Divisible
public import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Tactic.Abel

/-!
# Rephasing a reflection junction

A reflection line inverts the shifts. After fixing the shift associators,
the remaining junction phases form a multiplier in which reflections
negate the phase coefficients. If all the reflection squares are
unobstructed then the entire multiplier can be removed. The argument
works for arbitrary divisible coefficients and without a finiteness
assumption. For the application to the MPO associator see
`ShiftReflection` and the finite shift notes for TNLean #11725.
-/

@[expose] public section

namespace MPOTensor.GroupFamily

variable {G U : Type} [Group G] [AddCommGroup U] {A : Subgroup G}

/-- Outside the shift subgroup every line squares to the identity
and the product of two such lines is a shift. -/
structure IsReflectionCoset (A : Subgroup G) : Prop where
  product : ∀ ⦃x y : G⦄, x ∉ A → y ∉ A → x * y ∈ A
  square : ∀ ⦃x : G⦄, x ∉ A → x * x = 1

namespace IsReflectionCoset

open Classical in
/-- The residual junction equation, in additive phase coordinates. -/
structure Junction (A : Subgroup G) (c : G → G → U) : Prop extends IsReflectionCoset A where
  unit_left : ∀ y, c 1 y = 0
  unit_right : ∀ x, c x 1 = 0
  assoc : ∀ x y z, c x y + c (x * y) z = (if x ∈ A then c y z else -c y z) + c x (y * z)
  trivial : ∀ x, x ∉ A → c x x = 0

namespace Junction

variable {c : G → G → U} (d : Junction A c)

@[ext] private structure Lift (d : Junction A c) where
  line : G
  phase : U

open Classical in
private noncomputable instance : Group (Lift d) where
  mul x y := ⟨x.line * y.line, x.phase + (if x.line ∈ A then y.phase else -y.phase) +
    c x.line y.line⟩
  one := ⟨1, 0⟩
  inv x := ⟨x.line⁻¹, -(if x.line⁻¹ ∈ A then x.phase else -x.phase) - c x.line⁻¹ x.line⟩
  mul_assoc x y z := by
    refine Lift.ext (mul_assoc _ _ _) ?_
    let val := y.phase + (if y.line ∈ A then z.phase else -z.phase) + c y.line z.line
    change x.phase + (if x.line ∈ A then y.phase else -y.phase) + c x.line y.line +
      (if x.line * y.line ∈ A then z.phase else -z.phase) + c (x.line * y.line) z.line =
      x.phase + (if x.line ∈ A then val else -val) + c x.line (y.line * z.line)
    unfold val
    have h := d.assoc x.line y.line z.line
    rw [eq_sub_of_add_eq h]
    by_cases hx : x.line ∈ A <;> by_cases hy : y.line ∈ A
    · simp only [hx, hy, A.mul_mem hx hy, ite_true]
      abel
    · simp only [hx, hy, A.mul_mem_cancel_left hx, ite_true, ite_false]
      abel
    · simp only [hx, hy, A.mul_mem_cancel_right hy, ite_true, ite_false]
      abel
    · simp only [hx, hy, d.product hx hy, ite_true, ite_false]
      abel
  one_mul x := by
    refine Lift.ext (one_mul _) ?_
    change 0 + (if (1 : G) ∈ A then x.phase else -x.phase) + c 1 x.line = x.phase
    simp [d.unit_left]
  mul_one x := by
    refine Lift.ext (mul_one _) ?_
    change x.phase + (if x.line ∈ A then 0 else -0) + c x.line 1 = x.phase
    simp [d.unit_right]
  inv_mul_cancel x := by
    refine Lift.ext (inv_mul_cancel _) ?_
    change -(if x.line⁻¹ ∈ A then x.phase else -x.phase) - _ + _ + _ = 0
    abel

open Classical in
private theorem outside (s : Lift d) (hs : s.line ∉ A) : s * s = 1 := by
  refine Lift.ext (d.square hs) ?_
  change s.phase + (if s.line ∈ A then s.phase else -s.phase) + c s.line s.line = 0
  rw [ite_eq_right hs, d.trivial _ hs, add_neg_cancel, add_zero]

private def inside : Subgroup (Lift d) where
  carrier := {x | x.line ∈ A}
  mul_mem' := fun hx hy ↦ A.mul_mem hx hy
  one_mem' := A.one_mem
  inv_mem' := fun hx ↦ A.inv_mem hx

private theorem reverse (s : Lift d) (hs : s.line ∉ A) (x : inside d) :
    s * x.val * s = x.val⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_assoc]
  exact outside d (s * x.val) ((A.mul_mem_cancel_right x.property).not.mpr hs)

private theorem commute (s : Lift d) (hs : s.line ∉ A) (x y : inside d) : x * y = y * x := by
  apply Subtype.ext
  apply inv_injective
  change ((x * y).val)⁻¹ = (y.val * x.val)⁻¹
  rw [← reverse d s hs, mul_inv_rev, ← reverse d s hs x, ← reverse d s hs y,
    Subgroup.coe_mul]
  simp only [mul_assoc]
  rw [← mul_assoc s s, outside d s hs, one_mul]

open Classical in
private noncomputable def fold (s : Lift d) (hs : s.line ∉ A) (x : Lift d) : inside d :=
  if h : x.line ∈ A then ⟨x, h⟩ else ⟨x * s, d.product h hs⟩

open Classical in
private theorem fold_mul (s : Lift d) (hs : s.line ∉ A) (x y : Lift d) :
    fold d s hs (x * y) =
    if x.line ∈ A then fold d s hs x * fold d s hs y else fold d s hs x * (fold d s hs y)⁻¹ := by
  apply Subtype.ext
  have line : (x * y).line = x.line * y.line := rfl
  by_cases hx : x.line ∈ A
  · rw [ite_eq_left hx, Subgroup.coe_mul]
    by_cases hy : y.line ∈ A
    · simp only [fold, line, dite_eq_left (A.mul_mem hx hy), dite_eq_left hx, dite_eq_left hy]
    · simp only [fold, line, dite_eq_right ((A.mul_mem_cancel_left hx).not.mpr hy),
        dite_eq_left hx, dite_eq_right hy, mul_assoc]
  rw [ite_eq_right hx, Subgroup.coe_mul, Subgroup.coe_inv, ← reverse d s hs]
  by_cases hy : y.line ∈ A
  · simp only [fold, line, dite_eq_right ((A.mul_mem_cancel_right hy).not.mpr hx),
      dite_eq_right hx, dite_eq_left hy, mul_assoc]
    rw [← mul_assoc s s, outside d s hs, one_mul]
  simp only [fold, line, dite_eq_left (d.product hx hy), dite_eq_right hx, dite_eq_right hy,
    mul_assoc]
  rw [outside d s hs, mul_one, ← mul_assoc s s, outside d s hs, one_mul]

private noncomputable def scalar (v : U) : inside d := ⟨⟨1, v⟩, A.one_mem⟩

open Classical in
private theorem split_inside [IsDivisibleBy U ℕ] (s : Lift d) (hs : s.line ∉ A) :
    ∃ f : inside d → U, (∀ x y, f (x * y) = f x + f y) ∧ ∀ v, f (scalar d v) = v := by
  let : CommGroup (inside d) :=
    { (inferInstance : Group (inside d)) with mul_comm := commute d s hs }
  let i : U →+ Additive (inside d) :=
    { toFun := fun v ↦ .ofMul (scalar d v)
      map_zero' := rfl
      map_add' := fun u v ↦ by
        apply Additive.toMul.injective
        refine Subtype.ext (Lift.ext (one_mul 1).symm ?_)
        change u + v = u + (if (1 : G) ∈ A then v else -v) + c 1 1
        rw [ite_eq_left A.one_mem, d.unit_left, add_zero] }
  have hi : Function.Injective i := by
    intro u v h
    exact congrArg (fun x : Additive (inside d) ↦ x.toMul.val.phase) h
  obtain ⟨f, hf⟩ := (Module.Baer.of_isDivisibleBy U).extension_property_addMonoidHom i hi
    (AddMonoidHom.id U)
  exact ⟨fun x ↦ f (.ofMul x), fun x y ↦ map_add f (.ofMul x) (.ofMul y),
    fun v ↦ DFunLike.congr_fun hf v⟩

include d in
open Classical in
/-- A multiplier with trivial reflection squares can be removed by
a single rephasing of the lines. -/
theorem exists_rephasing [IsDivisibleBy U ℕ] {r : G} (hr : r ∉ A) :
    ∃ k : G → U, ∀ x y, c x y = k x + (if x ∈ A then k y else -k y) - k (x * y) := by
  let s : Lift d := ⟨r, 0⟩
  obtain ⟨f, mul, scalar_f⟩ := split_inside d s hr
  have inv (x : inside d) : f x⁻¹ = -f x := by
    apply eq_neg_of_add_eq_zero_left
    rw [← mul, inv_mul_cancel]
    exact scalar_f 0
  let φ (x : Lift d) := f (fold d s hr x)
  have rule (x y : Lift d) :
      φ (x * y) = φ x + (if x.line ∈ A then φ y else -φ y) := by
    unfold φ
    rw [fold_mul]
    split <;> simp only [mul, inv]
  let v (x : G) : Lift d := ⟨x, 0⟩
  refine ⟨fun x ↦ φ (v x), fun x y ↦ ?_⟩
  have pr : v x * v y = (scalar d (c x y)).val * v (x * y) := by
    refine Lift.ext (one_mul _).symm ?_
    change 0 + (if x ∈ A then 0 else -0) + c x y =
      c x y + (if (1 : G) ∈ A then 0 else -0) + c 1 (x * y)
    simp [d.unit_left]
  have h (u : U) : φ (scalar d u).val = u := by
    unfold φ fold
    rw [dite_eq_left (show (scalar d u).val.line ∈ A from A.one_mem)]
    exact scalar_f u
  rw [← show φ (v x * v y) = _ from rule (v x) (v y), pr, rule, h,
    ite_eq_left (show (scalar d (c x y)).val.line ∈ A from A.one_mem), add_sub_cancel_right]

end Junction

end IsReflectionCoset

end MPOTensor.GroupFamily
