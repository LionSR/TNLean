/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusExtension.Factor

/-!
# Additivity on repeated regions

Repeating a band or a pair of bands in `k` independent systems
multiplies its entropy or mutual information by `k`. This gives
one information estimate for all the joins together.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusExtension

open Approximation TorusInformation TorusSeams
open scoped InnerProductSpace

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {q : ℕ} {x : EuclideanSpace ℂ (V → Fin q)} {A B : Finset V}

theorem copies_entropy (I : Type) [Fintype I] [DecidableEq I]
    (hx : ‖x‖ = 1) (A : Finset V) :
    regionEntropy (copies I x) (across I A) = Fintype.card I * regionEntropy x A := by
  rcases isEmpty_or_nonempty I with h | hi
  · have he : across I A = ∅ := by ext v; exact isEmptyElim v.1
    rw [he, regionEntropy_empty _ _ (copies_norm I hx), Fintype.card_eq_zero_iff.mpr h]
    simp
  · obtain ⟨i⟩ := hi
    let J := {j // j ≠ i}
    have hc : Fintype.card J + 1 = Fintype.card I := by
      have hn : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
      have he := Fintype.card_subtype_compl (fun j ↦ j = i)
      rw [Fintype.card_subtype_eq] at he
      exact (congrArg (· + 1) he).trans (Nat.sub_add_cancel hn)
    have he := regionEntropy_relabel (X := Qudits (I × V) q)
      (X' := Qudits (V ⊕ J × V) q) _ _ (separate i V) (separate_across i A)
      (fun _ ↦ Equiv.refl _) (copies I x)
    rw [copies_separate, regionEntropy_sumSitesProduct
      (X := Qudits (V ⊕ J × V) q) hx (copies_norm J hx) A (across J A)] at he
    rw [← he, copies_entropy J hx A, ← hc, Nat.cast_add, Nat.cast_one]
    ring
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)

theorem copies_information (I : Type) [Fintype I] [DecidableEq I]
    (hx : ‖x‖ = 1) (A B : Finset V) :
    regionMutualInformation (copies I x) (across I A) (across I B) =
      Fintype.card I * regionMutualInformation x A B := by
  unfold regionMutualInformation
  rw [← across_union, copies_entropy I hx, copies_entropy I hx, copies_entropy I hx]
  ring

end TNLean.PEPS.TorusExtension
