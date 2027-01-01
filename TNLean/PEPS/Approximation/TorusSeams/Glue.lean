/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Move
public import TNLean.PEPS.Approximation.TorusSeams.Shoulder
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Two seams from one decoupling estimate

A swap moves the correction for the first gap to the second copy.
The shoulder correction commutes with the resulting unitary. Pulling
it through leaves two vectors close in norm with complementary
exact descriptions on the first copy.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {x y : EuclideanSpace ℂ (V → Fin q)} {A B D E S : Finset V} {δ μ : ℝ}

private theorem commute_error {ι : Type} [Fintype ι] [DecidableEq ι]
    {U R L : Matrix ι ι ℂ} {p v : EuclideanSpace ℂ ι}
    (hu : U ∈ unitaryGroup ι ℂ) (hr : R ∈ unitaryGroup ι ℂ) (hc : Commute U R)
    (h₁ : ‖toEuclideanLin U v - toEuclideanLin L v‖ ≤ μ)
    (h₂ : ‖toEuclideanLin R (toEuclideanLin L v) - toEuclideanLin L p‖ ≤ δ) :
    ‖toEuclideanLin (Uᴴ * L) p - toEuclideanLin R v‖ ≤ δ + μ := by
  have h : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  rw [← unitary_norm hu, map_sub, ← toEuclideanLin_mul_apply,
    ← Matrix.mul_assoc, h, Matrix.one_mul, ← toEuclideanLin_mul_apply, hc.eq,
    toEuclideanLin_mul_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (toEuclideanLin R (toEuclideanLin L v)) _).trans (add_le_add ?_ ?_)
  · rwa [norm_sub_rev]
  · rwa [norm_sub_rev, ← map_sub, unitary_norm hr]

private theorem combined_support
    {U : Matrix (V ⊕ V → Fin q) (V ⊕ V → Fin q) ℂ}
    (hu : U ∈ supportedOperators (Qudits (V ⊕ V) q) (S.disjSum S)) (B : Finset V) :
    Uᴴ * exchange q B ∈ supportedOperators (Qudits (V ⊕ V) q) ((B ∪ S).disjSum (B ∪ S)) := by
  rw [← union_both]
  exact mul_mem (supportedOperators_mono Finset.subset_union_right
    (IsSupportedOn.conjTranspose hu))
    (supportedOperators_mono Finset.subset_union_left (exchange_support q B))

/-- Choose the gate at the first gap once, before the trial state,
the location of the second gap, and the accuracy of the comparison.
It can therefore handle many different windows simultaneously. -/
theorem uniform_gate [NeZero q] (hy : ‖y‖ = 1) (hbs : Disjoint B S)
    (hi : regionMutualInformation y B (B ∪ S)ᶜ ≤ μ) :
    ∃ P ∈ unitaryGroup (V ⊕ V → Fin q) ℂ,
      P ∈ supportedOperators (Qudits (V ⊕ V) q) ((B ∪ S).disjSum (B ∪ S)) ∧
      ∀ {x : EuclideanSpace ℂ (V → Fin q)} {D : Finset V} {δ : ℝ},
        Disjoint B D → Disjoint S D →
        traceNorm (regionState x (B ∪ D)ᶜ - regionState y (B ∪ D)ᶜ) ≤ δ →
        ∃ R ∈ unitaryGroup (V ⊕ V → Fin q) ℂ,
          R ∈ supportedOperators (Qudits (V ⊕ V) q) (D.disjSum B) ∧
          ‖toEuclideanLin P (pairState x y) - toEuclideanLin R (pairState y y)‖ ≤
            √δ + 2 * √(√μ) := by
  obtain ⟨U, hu, hs, he⟩ := shoulder_unitary hy hbs hi
  refine ⟨Uᴴ * exchange q B, mul_mem (Unitary.star_mem hu) (exchange_unitary _ _),
    combined_support hs B, ?_⟩
  intro x D δ hbd hsd h
  obtain ⟨R, hr, hd, hf⟩ := moved_unitary hy hbd h
  have hc := commute_of_mem_supportedOperators_of_disjoint hs hd
    (disjoint_sum hsd hbs.symm)
  exact ⟨R, hr, hd, commute_error hu hr hc he hf⟩

/-- **One-sided gluing.** The input `x` need only match `y` away
from the two gaps. Only `y` needs to decouple the first gap from
the exterior of its shoulder. All operations on the right copy
can subsequently be ignored for physical tests. -/
theorem glue [NeZero q] (hy : ‖y‖ = 1)
    (hbd : Disjoint B D) (hbs : Disjoint B S) (hsd : Disjoint S D)
    (h : traceNorm (regionState x (B ∪ D)ᶜ - regionState y (B ∪ D)ᶜ) ≤ δ)
    (hi : regionMutualInformation y B (B ∪ S)ᶜ ≤ μ) :
    ∃ P ∈ unitaryGroup (V ⊕ V → Fin q) ℂ,
      ∃ R ∈ unitaryGroup (V ⊕ V → Fin q) ℂ,
        P ∈ supportedOperators (Qudits (V ⊕ V) q) ((B ∪ S).disjSum (B ∪ S)) ∧
        R ∈ supportedOperators (Qudits (V ⊕ V) q) (D.disjSum B) ∧
        ‖toEuclideanLin P (pairState x y) - toEuclideanLin R (pairState y y)‖ ≤
          √δ + 2 * √(√μ) := by
  obtain ⟨P, hp, hs, hall⟩ := uniform_gate hy hbs hi
  obtain ⟨R, hr, hd, he⟩ := hall hbd hsd h
  exact ⟨P, hp, R, hr, hs, hd, he⟩

end TNLean.PEPS.TorusSeams
