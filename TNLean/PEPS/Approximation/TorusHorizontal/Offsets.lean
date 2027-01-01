/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Strips

/-!
# A rectangle inside a labelled strip

Place a rectangle at the origin of the square. The two offsets
within it are ordinary natural numbers, even for a rectangle that
wraps around either circle. The transfer keeps these offsets.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusHorizontal

open Approximation TorusInformation TorusSeams Function

variable {m n b h H k q R : ℕ} [NeZero m] [NeZero n]

variable {D ε J Δ C : ℝ} {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)}
  {u : EuclideanSpace ℂ (TorusVertex m n → Fin q)}


variable (V : Box m n) (hw : V.width ≤ n)

/-- Rectangle at the origin of the source square. -/
def origin : Box n n :=
  ⟨0, V.width, V.height, hw, V.height_le⟩

/-- Read the same offsets in the source square. -/
def offset : ↥V.sites ↪ TorusVertex n n where
  toFun x := (↑(x.val.1 - V.start.1).val, x.val.2 - V.start.2)
  inj' := by
    intro x y h
    have hx := (Box.mem_sites.mp x.property).1.trans_le hw
    have hy := (Box.mem_sites.mp y.property).1.trans_le hw
    have h₁ := congrArg (fun z : TorusVertex n n ↦ z.1.val) h
    dsimp at h₁
    rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at h₁
    exact Subtype.ext (Prod.ext (sub_left_inj.mp (ZMod.val_injective _ h₁))
      (sub_left_inj.mp (congrArg Prod.snd h)))

theorem offset_apply (x : ↥V.sites) :
    (offset V hw x).1.val = (x.val.1 - V.start.1).val ∧
    (offset V hw x).2 = x.val.2 - V.start.2 := by
  exact ⟨ZMod.val_natCast_of_lt ((Box.mem_sites.mp x.property).1.trans_le hw), rfl⟩

omit [NeZero m] in
theorem mem_origin {z : TorusVertex n n} :
    z ∈ (origin V hw).sites ↔ z.1.val < V.width ∧ z.2.val < V.height := by
  simp [origin]

theorem offset_image : Finset.univ.map (offset V hw) = (origin V hw).sites := by
  ext z
  rw [Finset.mem_map, mem_origin]
  constructor
  · rintro ⟨x, -, rfl⟩
    rw [(offset_apply V hw x).1, (offset_apply V hw x).2]
    exact Box.mem_sites.mp x.property
  · intro hz
    let x : TorusVertex m n := (z.1.val + V.start.1, z.2 + V.start.2)
    have hx : x ∈ V.sites := by
      rw [Box.mem_sites]
      simpa only [x, add_sub_cancel_right, ZMod.val_natCast_of_lt (hz.1.trans_le V.width_le)]
        using hz
    refine ⟨⟨x, hx⟩, Finset.mem_univ _, Prod.ext (ZMod.val_injective n ?_) ?_⟩
    · rw [(offset_apply V hw _).1]
      exact (congrArg ZMod.val (add_sub_cancel_right _ _)).trans
        (ZMod.val_natCast_of_lt (hz.1.trans_le V.width_le))
    · exact add_sub_cancel_right _ _

theorem offset_matches (hs : Strips n m b (Embedding.refl _) Ω u ε)
    (hv : V.width + 8 * b ≤ min m n) :
    Matches (offset V hw) (Embedding.subtype (· ∈ V.sites)) Ω u ε := by
  refine hs hv V.start.1 0 (-V.start.2) (Embedding.subtype (· ∈ V.sites)) (offset V hw) ?_
  intro x
  refine ⟨(x.val.1 - V.start.1).val, (Box.mem_sites.mp x.property).1, ?_, ?_, ?_⟩
  · simp
  · exact (zero_add _).symm
  · exact sub_eq_neg_add _ _

end TNLean.PEPS.TorusHorizontal
