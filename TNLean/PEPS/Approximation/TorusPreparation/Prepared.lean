/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Zones
public import TNLean.PEPS.Approximation.TorusPreparation.Projection

/-!
# A single preparation for every replica count

The same unitary layer works at every cycle length. Retain the
projection identity for later tests against a different physical
vector with exactly the same spectators.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {A B C : Finset V} {u : EuclideanSpace ℂ (V → Fin q)} {l : List (Piece V)}

open TorusExtension

variable {G : Piece V → Matrix (Registers V → Fin q) (Registers V → Fin q) ℂ}
  {z : EuclideanSpace ℂ (Registers V → Fin q)} {D : ℝ}

/-- Local gates prepare the given physical target and a fixed pure
extension with squared overlap at least `exp(-D)`. -/
structure Prepared (u : EuclideanSpace ℂ (V → Fin q)) (A C : Finset V)
    (l : List (Piece V)) (D : ℝ)
    (G : Piece V → Matrix (Registers V → Fin q) (Registers V → Fin q) ℂ)
    (z : EuclideanSpace ℂ (Registers V → Fin q)) : Prop where
  normalized : ‖u‖ = 1
  gates : Gates (physical A C) (partner V) l G
  norm : ‖z‖ = 1
  target : readout (physical A C) z = vecMulVec u.ofLp (star u.ofLp)
  overlap : Real.exp (-D) ≤ ‖⟪z, toEuclideanLin (l.map G).prod (seed u)⟫_ℂ‖ ^ 2
  projection :
    let x := toEuclideanLin (l.map G).prod (seed u)
    toEuclideanLin (test (physical A C) u) x = (‖⟪z, x⟫_ℂ‖ : ℂ) • z

theorem exists_prepared [NeZero q] (hs : Split A C l) (hu : ‖u‖ = 1)
    (hd : informationCost u A C l ≤ D) : ∃ G z, Prepared u A C l D G z := by
  obtain ⟨G, hg, he⟩ := prepare hs hu
  obtain ⟨z, hz, ht, ho, hp⟩ := select_target hu (Real.exp_pos _) he
  exact ⟨G, z, hu, hg, hz, ht, (Real.exp_le_exp.mpr (neg_le_neg hd)).trans ho, hp⟩

/-- Cycle the first input register, conjugating by the actual circuit. -/
noncomputable def dressed (k : ℕ) [NeZero k] (l : List (Piece V))
    (G : Piece V → Matrix (Registers V → Fin q) (Registers V → Fin q) ℂ) :=
  layer (Fin k) l G * rotate q k (firstRegister V) * (layer (Fin k) l G)ᴴ

theorem Prepared.unitary (h : Prepared u A C l D G z) (k : ℕ) [NeZero k] :
    dressed k l G ∈ unitaryGroup (Fin k × Registers V → Fin q) ℂ := by
  have hg := layer_unitary (Fin k) (G := G) (l := l) (fun j hj ↦ (h.gates j hj).1)
  exact mul_mem (mul_mem hg (rotate_unitary _ _ _)) (Unitary.star_mem hg)

/-- Lower bound for the cyclic overlap with the exact target
including its fixed spectators. -/
theorem Prepared.cycle [NeZero q] (h : Prepared u A C l D G z) (k : ℕ) [NeZero k] :
    Real.exp (-(k : ℝ) * D) ≤
      (⟪toEuclideanLin (dressed k l G) (copies (Fin k) z), copies (Fin k) z⟫_ℂ).re :=
  cycle_of_layer k (G := G) (l := l) (fun j hj ↦ (h.gates j hj).1)
    (seed_norm h.normalized) (seed_rank u) h.overlap

end TNLean.PEPS.TorusPreparation
