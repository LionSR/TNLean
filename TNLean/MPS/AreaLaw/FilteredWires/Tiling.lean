/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Segment
public import TNLean.MPS.AreaLaw.FilteredWires.Scale

/-!
# Tiling the wires at the two cuts

Use a single full-wire interaction on each column. The placement data for
the three portions of a wire imply all the ordered word and insertion
conditions of the finite entropy bound.
-/

@[expose] public section

noncomputable section

open Finset ContinuousLinearMap Matrix ManyBody
open scoped Matrix ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw.FilteredWires

variable {V W m n : Type*} [Fintype W] [Fintype m] [Fintype n]
  [DecidableEq V] {L q : ℕ}
  {w : W → Wire V (WireSpace L q)} {e : m × n ≃ (W → Fin L → Fin q)}
  {K : Matrix (m × n) (m × n) ℂ} {a : V → ℂ}
  {p : GateExpansion w a e K} {g : ℝ} {M t : ℕ}

/-- The physical data for a wire, with private activity fixed by the
maximum number of neighbouring defects. -/
def GateExpansion.plan (p : GateExpansion w a e K) (j : W) (Φ : BondInteraction L q)
    (M t : ℕ) : Plan V L q :=
  ⟨(w j).Ω, p.G, a, p.key j, fun A ↦ p.physical A j, Φ, t, budget M⟩

/-- A tiling by consecutive physical cells. Short cells are allowed at
physical endpoints. The only gap is on the full wire. -/
structure Tiling (p : GateExpansion w a e K) (g : ℝ) (M t : ℕ) (j : W) where
  Φ : BondInteraction L q
  nonneg : ∀ i, 0 ≤ Φ.term i
  le : ∀ i, Φ.term i ≤ 1
  ff : (w j).Ω ∈ Φ.zeroSpace
  gap : (Φ.hamiltonian - (g : ℂ) •
    (1 - vecMulVec (w j).Ω.ofLp (star (w j).Ω.ofLp))).PosSemidef
  b : ℕ
  c : ℕ
  before : (p.plan j Φ M t).Placed 0 b ((w j).before ++ [(w j).lower])
  middle : (p.plan j Φ M t).Placed b c (w j).middle
  after : (p.plan j Φ M t).Placed c L ((w j).upper :: (w j).after)

private theorem Plan.Placed.key_value {p : Plan V L q}
    {b c : ℕ} {l : List (Block V (WireSpace L q))} (h : p.Placed b c l) :
    ∀ x ∈ l, p.a (p.key x) = p.δ := by
  induction h with
  | nil => simp
  | cons hx _ ih => exact List.forall_mem_cons.mpr ⟨hx.2.2.1, ih⟩

namespace Tiling

variable {j : W} (u : Tiling p g M t j)

include u in
theorem gapped : Gapped g (w j).Ω := ⟨u.Φ, u.nonneg, u.le, u.ff, u.gap⟩

include u in
theorem private_value {x : Block V (WireSpace L q)} (hx : x ∈ (w j).blocks) :
    a (p.key j x) = budget M := by
  rw [Wire.blocks, List.append_assoc ((w j).before ++ [(w j).lower] ++ (w j).middle),
    List.singleton_append] at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact u.before.key_value _ hx
    · exact u.middle.key_value _ hx
  · exact u.after.key_value _ hx

theorem ready (hr : (√(1 + g / ((2 : ℝ) + 1) ^ 2))⁻¹ ^ t ≤ (budget M) ^ 2 / 2) :
    (p.plan j u.Φ M t).Ready g :=
  ⟨(w j).unit, chain_of_bonds u.Φ u.nonneg u.le u.ff u.gap, budget_pos M, budget_le M, hr⟩

theorem admissible {i : (w j).Labels} (hl : i.left.At u.b) (hu : i.right.swap.At u.c)
    (hp : (p.plan j u.Φ M t).Ready g) (hg : 0 ≤ g) (A : Finset V) :
    Wire.Admissible i A := by
  refine ⟨⟨_, ?_, hl.2⟩, ⟨_, u.after.right hp hg A, hu.1⟩, u.middle.middle hp hg A⟩
  have he := u.before.left hp hg A (.nil _)
  rw [List.append_nil] at he
  exact he

theorem supports [Fintype V] {i : (w j).Labels} (hl : i.left.At u.b) (hu : i.right.swap.At u.c)
    (hp : (p.plan j u.Φ M t).Ready g) (hg : 0 ≤ g) {A : Finset V} (ha : A ⊆ p.G) :
    Wire.Supports i (recombine w p.key a p.Gᶜ A j) (p.physical A j) := by
  have hx := (u.before.support ha).1
  have hy := (u.after.support ha).2
  have hm := u.middle.support ha
  have hn := pre_mono u.middle.le hl.1
  refine ⟨?_, pre_post (star_mem hx) hl.2, (pre_post hu.1 hy).symm, pre_post
    (pre_mono u.middle.le hx) hu.2, (pre_post hn hy).symm, (pre_post hl.1 hm.2).symm,
    pre_post hm.1 hu.2, pre_post hn hu.2⟩
  have h₁ := (u.before.path hp hg ha).append (.pin i.left hl (u.middle.path hp hg ha))
  have h₂ := Path.pin i.right.swap hu (u.after.path hp hg ha)
  rw [Pin.select_swap] at h₂
  have h := (h₁.append h₂).sweeps
  simp only [Wire.slots, List.map_append, List.map_map, List.map_cons, List.map_nil,
    List.singleton_append, Function.comp_def, Sum.elim_inl, Sum.elim_inr, id_eq,
    List.append_assoc] at h ⊢
  exact h

end Tiling

end TNLean.MPS.AreaLaw.FilteredWires

end
