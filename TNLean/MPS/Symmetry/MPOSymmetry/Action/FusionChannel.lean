/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Action.SeparatedFields

/-!
# The weight of a separated fusion channel

Fix a unit vector for one of two charges. Vary the local preparation
of the other charge, translate it away and project the pair to a fixed
fusion channel. The projected vector need not depend just on the
initial Hilbert space vector at any finite separation.

In the limit its inner products are determined by the following data.
An upper estimate lets the limiting form descend to the Hilbert space.
The observable action makes this form scalar by irreducibility. A single
finite sum of squared norms then determines the scalar. The categorical
calculation in the note uses coordinates of the cup for the moving charge.
Only one-sided locality is required there.
-/

@[expose] public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

namespace MPOTensor

/-- Tests for one fusion channel. The space `X` consists of local
preparations. The raw output maps are indexed by separation. -/
structure FusionChannel (τ X G H : Type*) [AddCommGroup X] [Module ℂ X]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- Prepare the moving charge. -/
  input : X →ₗ[ℂ] G
  /-- Local preparations suffice. -/
  dense : DenseRange input
  /-- Fuse to the indicated output after translation. -/
  output : ℕ → X →ₗ[ℂ] H
  /-- Self-adjoint observable tests. -/
  action : τ → G →L[ℂ] G
  /-- Taking adjoints fixes these tests. -/
  selfAdjoint : ∀ i, (action i).adjoint = action i
  /-- The moving charge is simple. -/
  irreducible : ∀ T : G →L[ℂ] G, (∀ i, action i * T = T * action i) → ∃ c : ℂ, T = c • 1
  /-- The same tests on local preparations. -/
  localAction : τ → X → X
  /-- The actions agree on the input. -/
  prepare : ∀ i x, input (localAction i x) = action i (input x)
  /-- A translated test can act on either side of the output inner product. -/
  move : ∀ i x y n,
    ⟪output n (localAction i x), output n y⟫_ℂ = ⟪output n x, output n (localAction i y)⟫_ℂ
  /-- A norm bound is only required in the limit. -/
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∃ b : ℕ → ℝ,
    (∀ n, ‖output n x‖ ≤ b n) ∧ Tendsto b atTop (𝓝 (C * ‖input x‖))
  /-- Size of the finite test family. -/
  count : ℕ
  /-- The test preparations. -/
  test : Fin count → X
  /-- Their total input weight, after normalization. -/
  total : ∑ i, ⟪input (test i), input (test i)⟫_ℂ = 1
  /-- Their total output weight, including the chosen channel normalization. -/
  weight : ℝ
  /-- Closing the channel projection gives the same weight at every separation. -/
  trace_eq : ∀ n, ∑ i, ⟪output n (test i), output n (test i)⟫_ℂ = (weight : ℂ)

namespace FusionChannel

variable {τ X G H : Type*} [AddCommGroup X] [Module ℂ X]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (D : FusionChannel τ X G H)

/-- Every local matrix element acquires precisely the weight measured on the test family. -/
theorem inner_tendsto (x y : X) :
    Tendsto (fun n ↦ ⟪D.output n x, D.output n y⟫_ℂ) atTop
      (𝓝 ((D.weight : ℂ) * ⟪D.input x, D.input y⟫_ℂ)) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun l hl ↦ ?_
  obtain ⟨C, _, hc⟩ := D.bound
  have hbound (u v : X) : ∃ b : ℕ → ℝ,
      (∀ n, ‖⟪D.output n u, D.output n v⟫_ℂ‖ ≤ b n) ∧
      Tendsto b atTop (𝓝 (C ^ 2 * ‖D.input u‖ * ‖D.input v‖)) := by
    obtain ⟨a, ha, ht⟩ := hc u
    obtain ⟨b, hb, hs⟩ := hc v
    refine ⟨fun n ↦ a n * b n, fun n ↦ ?_, ?_⟩
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul (ha n) (hb n)
        (norm_nonneg _) ((norm_nonneg _).trans (ha n)))
    · rw [show C ^ 2 * ‖D.input u‖ * ‖D.input v‖ = C * ‖D.input u‖ * (C * ‖D.input v‖)
        by ring]
      exact ht.mul hs
  obtain ⟨T, ht⟩ := exists_weak_form l hl D.input D.dense D.output D.output (sq_nonneg C) hbound
  have comm (i) : D.action i * T = T * D.action i := by
    apply ContinuousLinearMap.ext
    intro u
    refine D.dense.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) fun a ↦ ?_
    apply ext_inner_right ℂ
    intro v
    refine D.dense.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun b ↦ ?_
    change ⟪D.action i (T (D.input a)), D.input b⟫_ℂ =
      ⟪T (D.action i (D.input a)), D.input b⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, D.selfAdjoint, ← D.prepare, ← D.prepare]
    exact tendsto_nhds_unique_of_eventuallyEq (ht _ _) (ht _ _)
      (Eventually.of_forall fun n ↦ (D.move i a b n).symm)
  obtain ⟨c, rfl⟩ := D.irreducible T comm
  have h (u v) : Tendsto (fun n ↦ ⟪D.output n u, D.output n v⟫_ℂ) l
      (𝓝 (conj c * ⟪D.input u, D.input v⟫_ℂ)) := by
    rw [← inner_smul_left]
    exact ht u v
  have hs := tendsto_finsetSum Finset.univ fun i _ ↦ h (D.test i) (D.test i)
  rw [← Finset.mul_sum, D.total, mul_one] at hs
  have he : conj c = (D.weight : ℂ) := tendsto_nhds_unique_of_eventuallyEq hs
    tendsto_const_nhds (Eventually.of_forall D.trace_eq)
  rw [← he]
  exact h x y

end FusionChannel

end MPOTensor
