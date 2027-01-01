/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.RepeatedTensor
public import TNLean.PEPS.Approximation.Periodic.PatchGeometry

/-!
# Inserting an open patch

A patch is specified by a site rule on an open square. At the
bottom and left boundaries a fixed symbol replaces the incoming
index. Outside a patch, both outgoing indices are fixed, so the
filler gives no multiplicity in the contraction.
-/

@[expose] public section

namespace TNLean.PEPS.Approximation.Periodic

variable {m r n q : ℕ} {α : Type}

/-- The state in the branch with a given pair of clocks. -/
noncomputable def branch (hq : 2 ≤ q) (g : Grid (period r m) n) [NeZero n]
    (ψ : (Point m → Fin q) → ℂ) (σ : Site n → Fin q) : ℂ :=
  (∏ a : g.Tile, ψ (g.layout.atTile a σ)) *
    ∏ v : g.layout.Filler, if σ v.val = record hq r (g.read v.val) then (1 : ℂ) else 0

/-- Local weights of an open patch and a distinguished boundary index. -/
structure Patch (m q : ℕ) (α : Type) where
  boundary : α
  entry : Point m → α × α → α → α → Fin q → ℂ

namespace Patch

def prior (i : Fin m) : Fin m := ⟨i.val - 1, by omega⟩

/-- Discard incoming indices across patch boundaries. -/
def vertex (A : Patch m q α) (p : Point m) (u : α × α) (d l : α) (s : Fin q) : ℂ :=
  A.entry p u (if p.2.val = 0 then A.boundary else d) (if p.1.val = 0 then A.boundary else l) s

def term (A : Patch m q α) (σ : Point m → Fin q) (u : Point m → α × α)
    (p : Point m) : ℂ :=
  A.vertex p (u p) (u (p.1, prior p.2)).1 (u (prior p.1, p.2)).2 (σ p)

noncomputable def value [Fintype α] (A : Patch m q α) (σ : Point m → Fin q) : ℂ :=
  ∑ u : Point m → α × α, ∏ p, A.term σ u p

open Classical in
noncomputable def blank (A : Patch m q α) (z : α × α) (t s : Fin q) : ℂ :=
  if z = (A.boundary, A.boundary) then (if s = t then 1 else 0) else 0

@[simp]
theorem sum_blank [Fintype α] (A : Patch m q α) (s t : Fin q) :
    (∑ z, A.blank z t s) = if s = t then 1 else 0 := by
  simp [blank]

open Classical in
/-- A phase selects either its unique patch coordinate or a physical record. -/
noncomputable def rule (A : Patch m q α) (hq : 2 ≤ q) (r : ℕ) : Rule (period r m) q α :=
  fun z u d l s ↦
    if h : z ∈ Set.range (patchPhase (m := m) r) then A.vertex h.choose u d l s
    else A.blank u (record hq r z) s

theorem rule_patch (A : Patch m q α) (hq : 2 ≤ q) (r : ℕ) (p : Point m) :
    A.rule hq r (patchPhase r p) = A.vertex p := by
  have h : patchPhase r p ∈ Set.range (patchPhase (m := m) r) := ⟨_, rfl⟩
  funext u d l s
  rw [rule, dite_eq_left h, patchPhase_injective h.choose_spec]

theorem rule_filler (A : Patch m q α) (hq : 2 ≤ q) (g : Grid (period r m) n)
    (v : g.layout.Filler) (u : α × α) (d l : α) (s : Fin q) :
    A.rule hq r (g.read v.val) u d l s =
      A.blank u (record hq r (g.read v.val)) s := by
  rw [rule, dite_eq_right ((g.filler_iff v.val).mp v.property)]

end Patch

end TNLean.PEPS.Approximation.Periodic
