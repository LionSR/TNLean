/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Fixed

/-!
# One preparation valid in every admissible chart

Choose a second copy and a gate once. For each window, the retained
spins and even their labelling can then be chosen separately. The
permutation must fix the gate sites pointwise.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {x y : EuclideanSpace ℂ (V → Fin q)} {A B D E S : Finset V} {δ μ : ℝ}

open Function

theorem outside_gaps (h : Disjoint B E) :
    (B ∪ (B ∪ E)ᶜ)ᶜ = E := by
  ext i
  simp only [Finset.mem_union, Finset.mem_compl]
  have hn : i ∈ B → i ∉ E := fun hi ↦ Finset.disjoint_left.mp h hi
  tauto

/-- **One preparation for all charts.** Outside the gate the
marginal is exactly the one in `x`. Across the gate it agrees with
`y` if the retained sites `E` can be matched in some chart. -/
theorem glue_charts [NeZero q] (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hbs : Disjoint B S) (hi : regionMutualInformation y B (B ∪ S)ᶜ ≤ μ) :
    ∃ p : EuclideanSpace ℂ (V ⊕ V → Fin q), ‖p‖ = 1 ∧
      ∀ {T : Type} [Fintype T] [DecidableEq T] (g : T ↪ V),
        ((∀ i, g i ∉ B ∪ S) → Matches g (g.trans Embedding.inl) x p 0) ∧
        ∀ (f : T ↪ V) (π : Equiv.Perm V) (E : Finset V) (δ : ℝ),
          (∀ i ∈ B ∪ S, π i = i) → (∀ i, π (g i) = f i) →
          Disjoint B E → S ⊆ E → (∀ i, f i ∈ B ∪ E) →
          traceNorm (regionState (move π x) E - regionState y E) ≤ δ →
          Matches f (g.trans Embedding.inl) y p (2 * (√δ + 2 * √(√μ))) := by
  obtain ⟨P, hp, hs, hall⟩ := uniform_gate hy hbs hi
  refine ⟨_, (unitary_norm hp _).trans (pair_norm hx hy), ?_⟩
  intro T _ _ g
  refine ⟨fun hg ↦ first_away hy hp hs hg x, ?_⟩
  intro f π E δ hπ hf hd he hT h
  let D := (B ∪ E)ᶜ
  have hbd : Disjoint B D := disjoint_compl_right.mono_left Finset.subset_union_left
  have hsd : Disjoint S D :=
    disjoint_compl_right.mono_left (he.trans Finset.subset_union_right)
  have hh : traceNorm (regionState (move π x) (B ∪ D)ᶜ -
      regionState y (B ∪ D)ᶜ) ≤ δ := by rwa [show (B ∪ D)ᶜ = E from outside_gaps hd]
  obtain ⟨R, hr, hR, hn⟩ := hall hbd hsd hh
  have h₁ := first_away hy hr hR (f := f) (fun i h ↦ Finset.mem_compl.mp h (hT i)) y
  have h₂ := matches_of_close (f.trans Embedding.inl) ((unitary_norm hr _).trans
    (pair_norm hy hy)) ((unitary_norm hp _).trans (pair_norm ((norm_move π x).trans hx) hy))
    ((norm_sub_rev _ _).trans_le hn)
  have h₃ := gate_matches hπ hs hf x y
  simpa only [zero_add, add_zero] using (h₁.trans h₂).trans h₃

end TNLean.PEPS.TorusSeams
