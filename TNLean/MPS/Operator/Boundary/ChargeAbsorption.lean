/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.ChargeTwist
public import TNLean.Algebra.ChargeAxes

/-!
# An unoriented absorption test at an open cut

For commuting shifts U, V and a line X, a single matrix equation
X + XUV = XU + XV tests whether one of the two shifts fixes X.
The converse uses a linear vacuum overlap that separates distinct
translates of X and is nonnegative on their products. A rank plateau
of the open rectangle reduces this to bounded positive lengths.

Applied to the two order-pq shifts along the momentum and winding
axes, this determines whether two primes belong on the same side
of the reduced squared radius. See TNLean #11725 for the sewing
and stabilization inputs.
-/

@[expose] public section

open Module ChargeSpectrum.Circle
open scoped TensorProduct

namespace MPOTensor.Rectangle

variable {d D r t : ℕ} {M : MPOTensor d D}
  {δ : imageAlgebra M →ₗ[ℂ] imageAlgebra M ⊗[ℂ] imageAlgebra M}

/-- One finite physical test, symmetric in the two commuting shifts.
It uses no designated momentum axis. -/
def ReadsAbsorption (M : MPOTensor d D) (r : ℕ) (X U V : Dual ℂ (imageAlgebra M)) : Prop :=
  ∀ i, i < r →
    readout (mark M) i X +
        readout (mark M) i X * readout (mark M) i U * readout (mark M) i V =
      readout (mark M) i X * readout (mark M) i U +
        readout (mark M) i X * readout (mark M) i V

/-- The vacuum coefficient of X in its orbit. The normalization is
irrelevant, so this applies also to a multiple of a sum over a subgroup
detected by the coefficient of the identity. -/
def HasVacuumTest
    (δ : imageAlgebra M →ₗ[ℂ] imageAlgebra M ⊗[ℂ] imageAlgebra M)
    (X U V : Dual ℂ (imageAlgebra M)) : Prop :=
  ∃ W : Dual ℂ (imageAlgebra M) →ₗ[ℂ] ℂ, 0 < (W X).re ∧
    (stack δ X U ≠ X → W (stack δ X U) = 0) ∧
    (stack δ X V ≠ X → W (stack δ X V) = 0) ∧
    0 ≤ (W (stack δ (stack δ X U) V)).re

/-- The short test detects a fixed translate without assigning either axis. -/
theorem readsAbsorption_iff (h : rank M r t = rank M (r + 1) (t + 1))
    (hδ : IsStackCoproduct (mark M) δ)
    {X U V : Dual ℂ (imageAlgebra M)} (comm : stack δ U V = stack δ V U)
    (hv : HasVacuumTest δ X U V) :
    ReadsAbsorption M r X U V ↔ stack δ X U = X ∨ stack δ X V = X := by
  constructor
  · intro test
    by_contra! bad
    have eq : X + stack δ (stack δ X U) V = stack δ X U + stack δ X V := by
      apply LinearMap.ext_on_range (span_mark_of_rank_eq_succ h)
      rintro ⟨i, σ, τ⟩
      have e := test i i.isLt
      rw [← hδ.readout_stack, ← hδ.readout_stack, ← hδ.readout_stack] at e
      exact congrArg (fun A ↦ A σ τ) e
    obtain ⟨W, pos, hU, hV, nonneg⟩ := hv
    have f := congrArg W eq
    rw [map_add, map_add, hU bad.1, hV bad.2, zero_add] at f
    have zero := congrArg Complex.re f
    rw [Complex.add_re, Complex.zero_re] at zero
    exact (add_pos_of_pos_of_nonneg pos nonneg).ne zero.symm
  · rintro (hu | hv) i _
    · rw [← hδ.readout_stack, hu]
    · have eq := congrArg (readout (mark M) i) comm
      rw [hδ.readout_stack, hδ.readout_stack] at eq
      rw [mul_assoc, eq, ← mul_assoc, ← hδ.readout_stack, hv]
      exact add_comm _ _

/-- If the two axis stabilizer orders divide the respective factors and
contain their prime supports by squaring, the binary answer detects
precisely the placement of the two primes. -/
theorem readsAbsorption_iff_onOneAxis (h : rank M r t = rank M (r + 1) (t + 1))
    (hδ : IsStackCoproduct (mark M) δ)
    {X U V : Dual ℂ (imageAlgebra M)} (comm : stack δ U V = stack δ V U)
    (hv : HasVacuumTest δ X U V)
    {p q a b m n : ℕ} (hp : p.Prime) (hq : q.Prime) (diff : p ≠ q)
    (ma : m ∣ a) (am : a ∣ m ^ 2) (nb : n ∣ b) (bn : b ∣ n ^ 2)
    (hU : stack δ X U = X ↔ p * q ∣ m) (hV : stack δ X V = X ↔ p * q ∣ n) :
    ReadsAbsorption M r X U V ↔ OnOneAxis a b p q :=
  (readsAbsorption_iff h hδ comm hv).trans
    ((or_congr hU hV).trans (OnOneAxis.of_stabilizers hp hq diff ma am nb bn))

end MPOTensor.Rectangle
