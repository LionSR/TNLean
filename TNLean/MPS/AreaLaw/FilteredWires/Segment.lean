/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Defect

/-!
# Consecutive cells on a physical segment

The data checked here are the interval length, the support and norm of the
selected local gate products, the incident events, and the formula for the
private branch. They imply the transfer bounds and the clean insertions
simultaneously for all selections.
-/

@[expose] public section

noncomputable section

open Finset ContinuousLinearMap ManyBody

namespace TNLean.MPS.AreaLaw.FilteredWires

/-- Data common to all the cells of one physical wire. -/
structure Plan (V : Type*) (L q : ℕ) where
  Ω : WireSpace L q
  G : Finset V
  a : V → ℂ
  key : Block V (WireSpace L q) → V
  physical : Finset V → Block V (WireSpace L q) → WireOp L q
  Φ : BondInteraction L q
  t : ℕ
  δ : ℝ

namespace Plan

variable {V : Type*} [DecidableEq V] {L q : ℕ} {p : Plan V L q}
  {b c d : ℕ} {x : Block V (WireSpace L q)} {l : List (Block V (WireSpace L q))}
  {A : Finset V}

/-- The length and activity are chosen using the full gap. -/
structure Ready (p : Plan V L q) (g : ℝ) : Prop where
  unit : ‖p.Ω‖ = 1
  chain : Chain g p.Ω (L - 1) (bondOps p.Φ)
  positive : 0 < p.δ
  small : p.δ ≤ 2
  rate : (√(1 + g / ((2 : ℝ) + 1) ^ 2))⁻¹ ^ p.t ≤ p.δ ^ 2 / 2

/-- The private branch uses the full sweep or, at an endpoint, the vacuum. -/
def Raw (p : Plan V L q) (b c : ℕ) (D : WireOp L q) : Prop :=
  (b + p.t + 1 ≤ c ∧ D = sqrtComplementProd (bondOps p.Φ) (L - 1) ^ p.t) ∨
    ((b = 0 ∨ c = L) ∧ D = vacuum p.Ω)

/-- A physical cell. The contraction `f S` is the ordered local product for
the nonempty selection `S`. It can be zero in case of conflict. -/
def Cell (p : Plan V L q) (b c : ℕ) (x : Block V (WireSpace L q)) : Prop :=
  b ≤ c ∧ p.key x ∉ p.G ∧ p.a (p.key x) = p.δ ∧
    ∃ H ⊆ p.G, ∃ D, p.Raw b c D ∧ ∃ f : Finset V → WireOp L q,
      x = Block.withDefect p.Ω D p.δ (p.key x) H f ∧
      (∀ A ⊆ p.G, p.physical A x = Block.localOp H f A) ∧
      ∀ S ⊆ H, S ≠ ∅ → f S ∈ pre L q c ∧ f S ∈ post L q b ∧ ‖f S‖ ≤ 1

/-- A consecutive list of cells, with endpoints shared by adjacent cells. -/
inductive Placed (p : Plan V L q) : ℕ → ℕ → List (Block V (WireSpace L q)) → Prop
  | nil (b : ℕ) : Placed p b b []
  | cons {b c d : ℕ} {x : Block V (WireSpace L q)} {l : List (Block V (WireSpace L q))}
      (hx : p.Cell b c x) (tail : Placed p c d l) : Placed p b d (x :: l)

/-- Local recombination in a single wire. -/
def filled [Fintype V] (p : Plan V L q) (A : Finset V) (x : Block V (WireSpace L q)) :=
  if p.key x ∈ p.Gᶜ then
    x.eval p.Ω A + p.a (p.key x) • x.eval p.Ω (insert (p.key x) A)
  else x.eval p.Ω A

variable {g : ℝ}

omit [DecidableEq V] in
theorem Raw.bounds {X : WireOp L q} (h : p.Raw b c X) (hp : p.Ready g) (hg : 0 ≤ g) :
    Split p.Ω b c X ∧ ‖X - vacuum p.Ω‖ ≤ p.δ ^ 2 / 2 := by
  rcases h with ⟨hl, rfl⟩ | ⟨he, rfl⟩
  · exact ⟨hp.chain.split hl, (hp.chain.clean hp.unit hg _).trans hp.rate⟩
  · exact ⟨Split.endpoint hp.unit he, by rw [sub_self, norm_zero]; positivity⟩

theorem Cell.both (h : p.Cell b c x) (hp : p.Ready g) (hg : 0 ≤ g) (A : Finset V) :
    Both p.Ω b c (x.eval p.Ω A) := by
  obtain ⟨hbc, hz, _, H, hH, D, hd, f, he, _, hf⟩ := h
  obtain ⟨hs, hn⟩ := hd.bounds hp hg
  rw [he]
  exact Block.both_eval hbc hs hp.positive hp.small hn (fun h ↦ hz (hH h)) hf A

theorem Cell.path [Fintype V] (h : p.Cell b c x) (hp : p.Ready g) (hg : 0 ≤ g)
    (ha : A ⊆ p.G) :
    Path p.Ω b c [p.filled A x] [p.physical A x] := by
  obtain ⟨hbc, hz, hδ, H, hH, D, hd, f, he, hphys, hf⟩ := h
  rw [filled, ite_eq_left (mem_compl.mpr hz), hδ, hphys A ha]
  have hh := Block.path_eval hbc (hd.bounds hp hg).1 hp.positive (fun h ↦ hz (hH h))
    hf (show p.key x ∉ A from fun h ↦ hz (ha h))
  dsimp only at hh
  rwa [← he] at hh

theorem Cell.support (h : p.Cell b c x) (ha : A ⊆ p.G) :
    p.physical A x ∈ pre L q c ∧ p.physical A x ∈ post L q b := by
  obtain ⟨_, _, _, H, _, _, _, f, _, he, hf⟩ := h
  rw [he A ha, Block.localOp]
  split
  · exact ⟨one_mem _, one_mem _⟩
  · rename_i hn
    obtain ⟨hl, hr, _⟩ := hf _ inter_subset_right hn
    exact ⟨hl, hr⟩

namespace Placed

theorem le (h : p.Placed b c l) : b ≤ c := by
  induction h with
  | nil => exact le_rfl
  | cons hx _ ih => exact hx.1.trans ih

theorem path [Fintype V] (h : p.Placed b c l) (hp : p.Ready g) (hg : 0 ≤ g) (ha : A ⊆ p.G) :
    Path p.Ω b c (l.map (p.filled A)) (l.map (p.physical A)) := by
  induction h with
  | nil => exact .nil _
  | cons hx _ ih => exact (hx.path hp hg ha).append ih

theorem support (h : p.Placed b c l) (ha : A ⊆ p.G) :
    (l.map (p.physical A)).prod ∈ pre L q c ∧ (l.map (p.physical A)).prod ∈ post L q b := by
  induction h with
  | nil => exact ⟨one_mem _, one_mem _⟩
  | cons hx tail ih =>
    obtain ⟨hl, hr⟩ := hx.support ha
    exact ⟨mul_mem (pre_mono tail.le hl) ih.1, mul_mem hr (post_anti hx.1 ih.2)⟩

theorem right (h : p.Placed b c l) (hp : p.Ready g) (hg : 0 ≤ g) (A : Finset V) :
    Exterior p.Ω (pre L q b) (Block.transfers p.Ω A l) := by
  induction h with
  | nil => exact .nil _
  | cons hx _ ih => exact .cons (hx.both hp hg A).1 ih

theorem left (h : p.Placed b c l) (hp : p.Ready g) (hg : 0 ≤ g) (A : Finset V)
    {r : List (WireOp L q)} (hr : Exterior p.Ω (post L q b) r) :
    Exterior p.Ω (post L q c)
      (((Block.transfers p.Ω A l).map fun X ↦ adjoint X).reverse ++ r) := by
  induction h generalizing r with
  | nil => exact hr
  | cons hx _ ih =>
    simp only [Block.transfers, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact ih (.cons (hx.both hp hg A).2 hr)

theorem middle (h : p.Placed b c l) (hp : p.Ready g) (hg : 0 ≤ g) (A : Finset V) :
    ∀ X ∈ Block.transfers p.Ω A l, ‖X‖ ≤ 1 := by
  induction h with
  | nil => simp [Block.transfers]
  | cons hx _ ih =>
    exact List.forall_mem_cons.mpr ⟨(hx.both hp hg A).1.norm_le hp.unit, ih⟩

end Placed
end Plan

end TNLean.MPS.AreaLaw.FilteredWires

end
