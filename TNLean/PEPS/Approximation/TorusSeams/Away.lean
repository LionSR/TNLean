/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.First

/-!
# Exact agreement away from a local operation

A change of state supported away from an embedded window leaves
every labelled test unchanged. This applies to gates with unrestricted
support on a spectator system.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {x y : EuclideanSpace ℂ (V → Fin q)} {A B D E S : Finset V} {δ μ : ℝ}

open Function

variable {T : Type} [Fintype T] [DecidableEq T]

theorem away {U : Matrix (V → Fin q) (V → Fin q) ℂ}
    (hu : U ∈ unitaryGroup (V → Fin q) ℂ)
    (hs : U ∈ supportedOperators (Qudits V q) B) {f : T ↪ V}
    (hf : ∀ i, f i ∉ B) (x : EuclideanSpace ℂ (V → Fin q)) :
    Matches f f x (toEuclideanLin U x) 0 := by
  have hd : Disjoint B (Finset.univ.map f) := by
    refine Finset.disjoint_left.mpr fun i hi h ↦ ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp h
    exact hf j hi
  have hr := regionState_toEuclideanLin_of_mem_supportedOperators hd hs
    (mem_unitaryGroup_iff'.mp hu) x
  intro K _
  unfold placeAlong
  rw [inner_place, inner_place, hr, sub_self, norm_zero]

theorem first_away {U : Matrix (V ⊕ V → Fin q) (V ⊕ V → Fin q) ℂ}
    (hy : ‖y‖ = 1) (hu : U ∈ unitaryGroup (V ⊕ V → Fin q) ℂ)
    (hs : U ∈ supportedOperators (Qudits (V ⊕ V) q) (B.disjSum E))
    {f : T ↪ V} (hf : ∀ i, f i ∉ B) (x : EuclideanSpace ℂ (V → Fin q)) :
    Matches f (f.trans Embedding.inl) x (toEuclideanLin U (pairState x y)) 0 := by
  have hd : ∀ i, (f.trans (Embedding.inl : V ↪ V ⊕ V)) i ∉ B.disjSum E :=
    fun i h ↦ hf i (Finset.inl_mem_disjSum.mp h)
  simpa using ((first_matches x hy).restrict f).trans (away hu hs hd (pairState x y))

end TNLean.PEPS.TorusSeams
