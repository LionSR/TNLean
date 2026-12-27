/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Sites

/-!
# Sweep insertion from physical supports

While passing a pin, an observable on either exterior ray acquires the
Schmidt projector on that same ray on both sides. Thus the commutations
needed for a later sweep remain local even after earlier pins and sweeps.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap

namespace TNLean.MPS.AreaLaw.FilteredWires

variable {L q : ℕ} {Ω : WireSpace L q} {b c d : ℕ} {X Y : WireOp L q}
  {l r l' r' : List (WireOp L q)}

/-- Both representations of the same selected Schmidt value at a cut. -/
def Pin.At (p : Pin Ω) (b : ℕ) : Prop :=
  p.near ∈ pre L q b ∧ p.far ∈ post L q b

/-- View the upper pin from the opposite end of the wire. -/
def Pin.swap (p : Pin Ω) : Pin Ω :=
  ⟨p.far, p.near, p.far_proj, p.near_proj, p.commute.symm, p.agree.symm⟩

theorem Pin.select_swap (p : Pin Ω) : p.swap.select = p.select := p.commute.symm.eq

/-- The two words on a segment of the wire. The first is recombined, the
second physical. Identity insertions do not have to commute with one another. -/
inductive Path (Ω : WireSpace L q) : ℕ → ℕ → List (WireOp L q) → List (WireOp L q) → Prop
  | nil (b : ℕ) : Path Ω b b [] []
  | gate {b c d : ℕ} {l r : List (WireOp L q)} {X : WireOp L q}
      (h : b ≤ c) (hl : X ∈ pre L q c) (hr : X ∈ post L q b) (tail : Path Ω c d l r) :
      Path Ω b d (X :: l) (X :: r)
  | pin {b d : ℕ} {l r : List (WireOp L q)} (p : Pin Ω) (hp : p.At b)
      (tail : Path Ω b d l r) : Path Ω b d (p.select :: l) (p.select :: r)
  | clean {b c d : ℕ} {l r : List (WireOp L q)} {D : WireOp L q}
      (h : b ≤ c) (hs : Split Ω b c D) (tail : Path Ω c d l r) :
      Path Ω b d (D :: l) (1 :: r)

namespace Path

theorem append (h : Path Ω b c l r) (h' : Path Ω c d l' r') :
    Path Ω b d (l ++ l') (r ++ r') := by
  induction h with
  | nil => exact h'
  | gate h hl hr _ ih => exact .gate h hl hr (ih h')
  | pin p hp _ ih => exact .pin p hp (ih h')
  | clean h hs _ ih => exact .clean h hs (ih h')

private theorem suffix (h : Path Ω b c l r) :
    ∃ B ∈ post L q b, B Ω = r.prod Ω := by
  induction h with
  | nil => exact ⟨1, one_mem _, rfl⟩
  | gate h _ hr _ ih =>
    obtain ⟨B, hB, he⟩ := ih
    exact ⟨_, mul_mem hr (post_anti h hB), by rw [List.prod_cons, mul_apply_eq_comp,
      mul_apply_eq_comp, he]⟩
  | pin p hp _ ih =>
    obtain ⟨B, hB, he⟩ := ih
    refine ⟨p.far * (B * p.far), mul_mem hp.2 (mul_mem hB hp.2), ?_⟩
    rw [List.prod_cons, mul_apply_eq_comp p.select, ← he, ← p.select_swap,
      Pin.select_apply _ (pre_post hp.1 hB).symm]
    rfl
  | clean h _ _ ih =>
    obtain ⟨B, hB, he⟩ := ih
    exact ⟨B, post_anti h hB, by rw [List.prod_cons, one_mul, he]⟩

private theorem from_pre (h : Path Ω b c l r) (hX : X ∈ pre L q b) :
    Sweeps Ω (X Ω) l r := by
  induction h generalizing X with
  | nil => exact .nil _
  | gate h hl _ _ ih =>
    exact .keep (ih (mul_mem (star_mem hl) (pre_mono h hX)))
  | pin p hp _ ih =>
    refine .keep ?_
    rw [p.isStarProjection_select.isSelfAdjoint.adjoint_eq, p.select_apply (pre_post hX hp.2)]
    exact ih (mul_mem hp.1 (mul_mem hX hp.1))
  | clean h hs tail ih =>
    obtain ⟨U, V, rfl, hu, hv, hl, hr, _, _⟩ := hs.parts
    obtain ⟨B, hb, he⟩ := tail.suffix
    have hc : Commute (adjoint U) X := (pre_post hX (star_mem hu)).symm
    refine .of_commute hl hr rfl he hc (pre_post hv hb) ?_
    have he' : adjoint (U * V) (X Ω) = (star V * X) Ω := by
      change star (U * V) (X Ω) = _
      rw [star_mul, mul_apply_eq_comp, ← mul_apply_eq_comp (star U), star_eq_adjoint U,
        hc.eq, mul_apply_eq_comp X, hl]
      rfl
    rw [he']
    exact ih (mul_mem (star_mem hv) (pre_mono h hX))

theorem sweeps (h : Path Ω b c l r) : Sweeps Ω Ω l r :=
  h.from_pre (one_mem _)

end Path

end TNLean.MPS.AreaLaw.FilteredWires

end
