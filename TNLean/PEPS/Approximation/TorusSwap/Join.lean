/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSwap.Horizontal
public import TNLean.PEPS.Approximation.TorusSwap.SpinTests

/-!
# The exchange supplied by a weak horizontal join

A preparation on the two collars includes a large environment.
Its projection, overlap and gate locations imply every exchange
condition on the original rows outside those collars.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSwap

open Approximation.Periodic (Ket Density)
open TorusPreparation TorusExtension TorusCover TorusSeams TorusHorizontal
open Function ManyBody.GlobalMarkov TorusInformation TorusSweep

variable {m n h q b d k t : ℕ} [NeZero m] [NeZero n]

variable {I : Type} [Fintype I] {σ : Cells m h I} {Y : Rows n h}
  {u : Ket (TorusVertex m n) q} {D : ℝ}

/-- The physical labelling for a horizontal preparation. -/
noncomputable def labels (σ : Cells m h I) (Y : Rows n h) :=
  physical (inside σ Y) (outside σ Y)

theorem exchange_of_join (hj : Joins σ Y D u) :
    ∃ G z, Prepared u (inside σ Y) (outside σ Y) (TorusPreparation.both σ Y) D G z ∧
      Exchange (labels σ Y) (rows m Y) (away m Y (2 * h)) u z
        (dressed 2 (TorusPreparation.both σ Y) G) (Real.exp (-2 * D)) := by
  obtain ⟨G, z, hp, hc⟩ := hj
  obtain ⟨P, Q, hP, hQ, he, hz⟩ := hc 2
  refine ⟨G, z, hp, hp.normalized, hp.norm, readout_fix hp.normalized hp.norm hp.target,
    hp.unitary _, dressed_two _, ?_, Real.exp_pos _, ?_⟩
  · apply flat_of_seams hP hQ _ _ he
    · refine Finset.disjoint_right.mpr fun p hp' hF ↦ ?_
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hp'
      exact Finset.disjoint_left.mp (away_collars Y m false)
        ((front_physical (register_disjoint _ _) v).mp hF) hv
    · refine Finset.disjoint_right.mpr fun p hp' hB ↦ ?_
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hp'
      exact Finset.disjoint_left.mp (away_collars Y m true)
        ((back_physical (register_disjoint _ _) v).mp hB) hv
  · rw [he]
    simpa only [Nat.cast_ofNat] using hz

end TNLean.PEPS.TorusSwap
