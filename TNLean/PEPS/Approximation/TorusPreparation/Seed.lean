/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Registers
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# A product input prepared from two copies of the target

The two retained regions lie in separate copies. The missing sites
remain halves of Bell pairs and can therefore be filled independently.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {A B C : Finset V} {u : EuclideanSpace ℂ (V → Fin q)} {l : List (Piece V)}

/-- Initial pure state, in the same register order at every site. -/
noncomputable def seed (u : EuclideanSpace ℂ (V → Fin q)) :=
  pairState (pairState u u) (pairs V q)

theorem seed_norm [NeZero q] (hu : ‖u‖ = 1) : ‖seed u‖ = 1 :=
  pair_norm (pair_norm hu hu) norm_pairs

theorem seed_pairs (hB : B ⊆ (A ∪ C)ᶜ) :
    BellOn (physical A C) (partner V) B (seed u) := by
  intro M
  rw [place_agree (physical_third hB)]
  exact (pairs_BellOn (q := q) B).second (z := pairState u u) M

theorem copy_action (M N : Matrix (V → Fin q) (V → Fin q) ℂ) :
    toEuclideanLin
      (placeAlong (X := Qudits (Registers V) q) (first V) M *
        placeAlong (X := Qudits (Registers V) q) (second V) N) (seed u) =
      pairState (pairState (toEuclideanLin M u) (toEuclideanLin N u)) (pairs V q) := by
  rw [first, second, seed, ← placeAlong_placeAlong, ← placeAlong_placeAlong,
    toEuclideanLin_mul_apply, first_action, first_action, second_action, first_action]

theorem seed_independent [NeZero q] (hd : Disjoint A C) :
    IndependentInputs (physical A C) A C (seed u) u := by
  intro M N
  rw [placeAlong_mul, place_agree (physical_first C), place_agree (physical_second hd),
    copy_action, seed, pair_inner, pair_inner, inner_place, inner_place,
    inner_self_eq_norm_sq_to_K, norm_pairs]
  simp

/-- The entropy overlap is attained from two target copies and
Bell pairs, with an on-site choice of the physical labels. -/
theorem prepare [NeZero q] (hs : Split A C l) (hu : ‖u‖ = 1) :
    ∃ G : Piece V → Matrix (Registers V → Fin q) (Registers V → Fin q) ℂ,
      Gates (physical A C) (partner V) l G ∧
      Real.exp (-informationCost u A C l) ≤
        (⟪u, toEuclideanLin (readout (physical A C)
          (toEuclideanLin (l.map G).prod (seed u))) u⟫_ℂ).re :=
  recovered_overlap hs hu (register_disjoint A C) (fun _ ↦ seed_pairs) (seed_independent hs.kept)

end TNLean.PEPS.TorusPreparation
