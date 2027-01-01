/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Subregister

/-!
# Four registers at each site

The first two hold independent copies of the target. The other two
hold Bell pairs. Read a physical site in the first register on `A`,
the second on `C`, and the third on the missing sites. Passing to
these labels is an on-site permutation.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {A B C : Finset V} {u : EuclideanSpace ℂ (V → Fin q)} {l : List (Piece V)}

/-- Two target copies and the two ends of Bell pairs. -/
abbrev Registers (V : Type) := (V ⊕ V) ⊕ (V ⊕ V)

/-- The underlying site, forgetting which register it belongs to. -/
def site : Registers V → V := Sum.elim (Sum.elim id id) (Sum.elim id id)

def first (V : Type) : V ↪ Registers V := Embedding.inl.trans Embedding.inl
def second (V : Type) : V ↪ Registers V := Embedding.inr.trans Embedding.inl
def third (V : Type) : V ↪ Registers V := Embedding.inl.trans Embedding.inr
def partner (V : Type) : V ↪ Registers V := Embedding.inr.trans Embedding.inr

/-- Read the listed physical sites, choosing an existing register
at every site. -/
def physical (A C : Finset V) : V ↪ Registers V where
  toFun v := if v ∈ A then first V v else if v ∈ C then second V v else third V v
  inj' := by
    apply Function.LeftInverse.injective (g := site)
    intro v
    dsimp only
    split_ifs <;> rfl

omit [Fintype V] in
theorem site_physical (v : V) : site (physical A C v) = v := by
  simp only [physical, Embedding.coeFn_mk]
  split_ifs <;> rfl

omit [Fintype V] in
theorem physical_first (C : Finset V) : ∀ v ∈ A, physical A C v = first V v := by
  intro v hv
  simp [physical, hv]

omit [Fintype V] in
theorem physical_second (h : Disjoint A C) : ∀ v ∈ C, physical A C v = second V v := by
  intro v hv
  simp [physical, hv, Finset.disjoint_right.mp h hv]

theorem physical_third (h : B ⊆ (A ∪ C)ᶜ) : ∀ v ∈ B, physical A C v = third V v := by
  intro v hv
  have := Finset.mem_compl.mp (h hv)
  rw [Finset.mem_union, not_or] at this
  simp [physical, this.1, this.2]

theorem register_disjoint (A C : Finset V) :
    Disjoint (Finset.univ.map (physical A C)) (Finset.univ.map (partner V)) := by
  apply Finset.disjoint_left.mpr
  intro x h₁ h₂
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp h₁
  obtain ⟨b, -, he⟩ := Finset.mem_map.mp h₂
  simp only [physical, Embedding.coeFn_mk] at he
  split_ifs at he <;> simp [first, second, third, partner] at he

end TNLean.PEPS.TorusPreparation
