/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corners.Paths

/-!
# A normalized algebra from three-block paths

The span of paths through the three distinct blocks is closed under
products and under commutators with the Lie normalizer. Adjoining the
identity preserves the latter property. Every off-diagonal block of
the resulting algebra lies in the original Lie normalizer.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Corners

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

namespace Split

variable {s : Split (lieNormalizer T)} {i j : Fin 3} {Z : End F V}

omit [Module.Finite F V]

private theorem on_paths {U : Submodule F (End F V)} (f : End F (End F V))
    (hf : ∀ X, s.Path X → f X ∈ U) (hy : Y ∈ s.paths) : f Y ∈ U :=
  (show s.paths ≤ U.comap f from Submodule.span_le.mpr fun _ h ↦ hf _ h) hy

/-- The path span absorbs a single edge on the left. -/
theorem Edge.prepend (hx : s.Edge i j X) (hy : Y ∈ s.paths) : X * Y ∈ s.paths :=
  on_paths (mulLeft F X) (fun _ h ↦ h.prepend hx) hy

/-- The path span absorbs a single edge on the right. -/
theorem Edge.append (hx : s.Edge i j X) (hy : Y ∈ s.paths) : Y * X ∈ s.paths :=
  on_paths (mulRight F X) (fun _ h ↦ h.append hx) hy

/-- The path span is multiplicatively closed. -/
theorem mul_paths (s : Split (lieNormalizer T)) : s.paths * s.paths ≤ s.paths := by
  refine Submodule.mul_le.mpr fun X hx Y hy ↦ on_paths (mulRight F Y) (fun Z hz ↦ ?_) hx
  rw [mulRight_apply]
  cases hz with
  | pair hu hv _ =>
    rw [mul_assoc]
    exact hu.prepend (hv.prepend hy)
  | cycle hu hv hw =>
    rw [mul_assoc, mul_assoc]
    exact hu.prepend (hv.prepend (hw.prepend hy))

private theorem product_rule (Z X Y : End F V) :
    Z * (X * Y) - X * Y * Z = (Z * X - X * Z) * Y + X * (Z * Y - Y * Z) := by
  rw [sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc, sub_add_sub_cancel]

private theorem bracket_mem (hx : s.Path X) (hz : Z ∈ lieNormalizer T)
    (hc : ∀ a, s.p a * Z = Z * s.p a) : Z * X - X * Z ∈ s.paths := by
  cases hx with
  | pair hu hv hn =>
    rw [product_rule]
    exact s.paths.add_mem (Path.pair (hu.bracket hz hc) hv hn).mem
      (Path.pair hu (hv.bracket hz hc) hn).mem
  | cycle hu hv hw =>
    rw [product_rule, product_rule, add_mul]
    exact s.paths.add_mem (s.paths.add_mem (Path.cycle (hu.bracket hz hc) hv hw).mem
      (Path.cycle hu (hv.bracket hz hc) hw).mem) (Path.cycle hu hv (hw.bracket hz hc)).mem

variable (s)

/-- Diagonal derivations and off-diagonal multiplications together
give invariance under the full Lie normalizer. -/
theorem normalizes_paths [CharZero F] : lieNormalizer T ≤ lieNormalizer s.paths := by
  refine s.induction (fun Z hz hc Y hy ↦ ?_) (fun _ _ _ hx Y hy ↦
    s.paths.sub_mem (hx.prepend hy) (hx.append hy))
  exact on_paths (sylvester Z Z) (fun _ h ↦ bracket_mem h hz hc) hy

/-- The unital algebra spanned by scalars and the three-block paths. -/
def algebra : Subalgebra F (End F V) where
  carrier := ↑(1 ⊔ s.paths : Submodule F (End F V))
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  one_mem' := Submodule.one_le.mp le_sup_left
  algebraMap_mem' a := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.one_le.mp le_sup_left)
  mul_mem' := by
    have h : (1 ⊔ s.paths) * (1 ⊔ s.paths) ≤ 1 ⊔ s.paths := by
      rw [Submodule.sup_mul, one_mul, Submodule.mul_sup, mul_one]
      exact sup_le le_rfl (sup_le le_sup_right (s.mul_paths.trans le_sup_right))
    intro X Y hx hy
    exact h (Submodule.mul_mem_mul hx hy)

/-- The algebra is invariant under commutators with the Lie normalizer. -/
theorem normalizes_algebra [CharZero F] :
    lieNormalizer T ≤ lieNormalizer s.algebra.toSubmodule := by
  intro X hx Y hy
  obtain ⟨Z, hz, W, hw, rfl⟩ := Submodule.mem_sup.mp
    (show Y ∈ (1 ⊔ s.paths : Submodule F (End F V)) from hy)
  rw [Submodule.one_eq_span] at hz
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, add_sub_add_left_eq_sub]
  exact (show X * W - W * X ∈ (1 ⊔ s.paths : Submodule F (End F V)) from
    Submodule.mem_sup_right (s.normalizes_paths hx W hw))

/-- Only diagonal blocks can leave the Lie normalizer. -/
theorem off_diagonal (hx : X ∈ s.algebra) (h : i ≠ j) :
    s.p i * X * s.p j ∈ lieNormalizer T := by
  obtain ⟨Z, hz, W, hw, rfl⟩ := Submodule.mem_sup.mp
    (show X ∈ (1 ⊔ s.paths : Submodule F (End F V)) from hx)
  rw [Submodule.one_eq_span] at hz
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc, s.orth i j h, smul_zero, zero_add]
  exact on_paths ((mulRight F (s.p j)).comp (mulLeft F (s.p i))) (fun _ hp ↦ hp.block h) hw

end Split

end MPSTensor.WordGrowth.Corners
