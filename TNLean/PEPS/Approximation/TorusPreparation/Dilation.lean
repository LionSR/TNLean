/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Input

/-!
# Equality with the independently recovered state

The recovered density is obtained as the physical marginal of a
pure state with one local unitary per piece. This equality retains
the exact overlap given by the entropy interpolation theorem.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {q : ℕ} {A B S T C : Finset V} {x : EuclideanSpace ℂ (W → Fin q)} {f g : V ↪ W}

variable {l : List (Piece V)} {K : Insertions (Qudits V q)}
  {G : Piece V → Matrix (W → Fin q) (W → Fin q) ℂ}

variable {u : EuclideanSpace ℂ (V → Fin q)}

/-- The two tests act on independent copies of the target. -/
def IndependentInputs (f : V ↪ W) (A C : Finset V) (x : EuclideanSpace ℂ (W → Fin q))
    (u : EuclideanSpace ℂ (V → Fin q)) : Prop :=
  ∀ M N, ⟪x, toEuclideanLin (placeAlong (X := Qudits W q) f (place A M * place C N)) x⟫_ℂ =
    trace (regionState u A * M) * trace (regionState u C * N)

theorem dilate (hs : Split A C l) (hk : ∀ i, IsInsertion i.separate (K i))
    (hfg : Disjoint (Finset.univ.map f) (Finset.univ.map g))
    (hp : ∀ B ⊆ (A ∪ C)ᶜ, BellOn f g B x) (he : IndependentInputs f A C x u) :
    ∃ G : Piece V → Matrix (W → Fin q) (W → Fin q) ℂ, Gates f g l G ∧
      readout f (toEuclideanLin (l.map G).prod x) =
        preparation K A C l (regionState u A) (regionState u C) := by
  have hm (i : Piece V) (hi : i ∈ l) : BellOn f g i.B x := by
    apply hp
    rw [← hs.partition]
    exact fun _ hz ↦ mem_missing.mpr ⟨i, hi, hz⟩
  obtain ⟨G, hg, hG⟩ := simultaneous_dilation hfg hm hk hs.independent
  have hr := product_readout (hp _ hs.partition.le) hfg hs.kept hs.partition he
  refine ⟨G, hg, ?_⟩
  rw [hG, readout_action, factor_sq, hr]
  rfl

/-- One independent layer attains the entropy lower bound on the
physical overlap, using the two independent inputs and Bell register. -/
theorem recovered_overlap [NeZero q] (hs : Split A C l) (hu : ‖u‖ = 1)
    (hfg : Disjoint (Finset.univ.map f) (Finset.univ.map g))
    (hp : ∀ B ⊆ (A ∪ C)ᶜ, BellOn f g B x) (he : IndependentInputs f A C x u) :
    ∃ G : Piece V → Matrix (W → Fin q) (W → Fin q) ℂ, Gates f g l G ∧
      Real.exp (-informationCost u A C l) ≤
        (⟪u, toEuclideanLin (readout f (toEuclideanLin (l.map G).prod x)) u⟫_ℂ).re := by
  obtain ⟨K, hk, hK⟩ := hs.exists_preparation (X := Qudits V q) hu
  obtain ⟨G, hg, hG⟩ := dilate hs hk hfg hp he
  refine ⟨G, hg, ?_⟩
  rw [hG]
  exact (Real.exp_le_exp.mpr (neg_le_neg (hs.recoveryCost_le hu))).trans hK

end TNLean.PEPS.TorusPreparation
