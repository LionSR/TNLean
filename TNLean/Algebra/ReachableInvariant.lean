/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Invariants of reachability

A function that agrees at the two ends of every edge of a graph agrees at any two vertices
joined by a walk.
-/

@[expose] public section

namespace SimpleGraph

/-- A function preserved by every edge is preserved by reachability. -/
theorem Reachable.apply_eq {V W : Type*} {G : SimpleGraph V} {f : V → W} {v w : V}
    (h : G.Reachable v w) (hf : ∀ ⦃v w⦄, G.Adj v w → f v = f w) : f v = f w :=
  Relation.reflTransGen_le_of_equivalence_of_le (Setoid.ker f).iseqv
    (fun _ _ h => hf h) v w ((SimpleGraph.reachable_iff_reflTransGen v w).mp h)

end SimpleGraph
