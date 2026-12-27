/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.GateEvents
public import TNLean.MPS.AreaLaw.FilteredWires.Tiling

/-!
# Verifying the local cell rule from gate supports

For a block built from the tagged matrix units and one private defect, it
suffices to check a single interval inclusion. The support and contraction
conditions for all gate subsets follow at once, including conflicts.
-/

@[expose] public section

noncomputable section

open Finset Matrix ManyBody
open scoped Matrix Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.FilteredWires.Gate

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {L q : ℕ}
  {l : List (Gate W L q)} {a : V → ℂ} {w : W → Wire V (WireSpace L q)}
  {s : List (Finset V)} {F : V → Factors L q} {H A : Finset V} {I : Finset (Fin L)}

private theorem collect_local {z : V} (hz : z ∉ A) :
    along (collect s F (insert z H) A I) =
      Block.localOp H (fun B ↦ along (collect s F H B I)) A := by
  have he (S : Finset V) : A ∩ S ∩ insert z H = A ∩ H ∩ S ∩ H := by
    ext x
    by_cases h : x = z <;> simp [h, hz]
    tauto
  rw [Block.localOp]
  split
  · rename_i h
    have h1 : collect s F (insert z H) A I = fun _ ↦ 1 := by
      funext i
      simp [collect, he, h, choice]
    simp [h1, along]
  · congr 1
    funext i
    simp only [collect, he]

variable [Fintype W] [Fintype V] {D : Finset (W × Fin L)} {Φ : BondInteraction L q}
  {M t b c : ℕ} {j : W} {x : Block V (WireSpace L q)} {Y : WireOp L q}

/-- Build the ordinary branch from single-site factors. -/
theorem Presentation.cell (f : Presentation w a l) (hx : x ∈ (w j).blocks)
    (hbc : b ≤ c) (hH : H ⊆ events f.groups)
    (ha : a (f.key j x) = budget M) (hi : f.support j x ⊆ interval L b c)
    (hy : ((f.expand D).plan j Φ M t).Raw b c Y)
    (he : x = Block.withDefect (w j).Ω Y (budget M) (f.key j x) H
      (fun A ↦ along (collect f.groups (fun z i ↦ f.X z (j, i)) H A (f.support j x)))) :
    ((f.expand D).plan j Φ M t).Cell b c x := by
  have hz := f.privateCells.cell j x hx
  refine ⟨hbc, hz, ha, H, hH, Y, hy, _, he, ?_, ?_⟩
  · intro A hA
    have he' : x.incident = insert (f.key j x) H := congrArg Block.incident he
    change f.physical A j x = _
    rw [Presentation.physical, he']
    exact collect_local (fun h ↦ hz (hA h))
  · intro S _ _
    have hl : f.support j x ⊆ interval L 0 c := fun _ h ↦
      mem_interval.mpr ⟨Nat.zero_le _, (mem_interval.mp (hi h)).2⟩
    have hr : f.support j x ⊆ interval L b L := fun i h ↦
      mem_interval.mpr ⟨(mem_interval.mp (hi h)).1, i.isLt⟩
    exact ⟨sites_mono hl collect_mem, sites_mono hr collect_mem,
      norm_collect_le (fun T hT z hz i ↦ event_norm f.alternatives T hT z hz (j, i))⟩

end TNLean.MPS.AreaLaw.FilteredWires.Gate

end
