/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.PatchRule

/-!
# Exact contraction in a fixed grid

Internal neighbours are in the same copy. Boundary factors do not
read incoming data. Separating the sums over copies and the trivial
filler sums therefore gives a product of actual patch vectors.
-/

@[expose] public section

namespace TNLean.PEPS.Approximation.Periodic

namespace Patch

variable {m r n q : ℕ} {α : Type}

private theorem predecessor (c : Clock (period r m) n) (a : c.Start) (i : Fin m)
    (h : i.val ≠ 0) :
    c.atOffset a (slot r i) - 1 = c.atOffset a (slot r (prior i)) := by
  have e : (slot r i).val = (slot r (prior i)).val + 1 := by
    simp only [slot, prior]
    omega
  rw [Clock.atOffset, Clock.atOffset, e, Nat.cast_succ, ← add_assoc, add_sub_cancel_right]

private theorem inside (A : Patch m q α) (hq : 2 ≤ q) (g : Grid (period r m) n)
    (u : Data n α) (σ : Site n → Fin q) (a : g.Tile) (p : Point m) :
    let v := g.layout (a, p)
    A.rule hq r (g.read v) (u v) (u (v.1, v.2 - 1)).1 (u (v.1 - 1, v.2)).2 (σ v) =
      A.term (g.layout.atTile a σ) (g.layout.atTile a u) p := by
  dsimp only
  rw [Grid.read_layout, rule_patch, term, vertex, vertex]
  congr 1
  · by_cases h : p.2.val = 0
    · rw [ite_eq_left h, ite_eq_left h]
    rw [ite_eq_right h, ite_eq_right h]
    exact congrArg (fun y ↦ (u ((g.layout (a,p)).1, y)).1) (predecessor _ _ _ h)
  · by_cases h : p.1.val = 0
    · rw [ite_eq_left h, ite_eq_left h]
    rw [ite_eq_right h, ite_eq_right h]
    exact congrArg (fun x ↦ (u (x, (g.layout (a,p)).2)).2) (predecessor _ _ _ h)

variable [Fintype α] [NeZero n]

/-- A branch consists of independent copies and physical basis spins. -/
theorem contraction (A : Patch m q α) (hq : 2 ≤ q) (g : Grid (period r m) n)
    (σ : Site n → Fin q) :
    (A.rule hq r).contract g σ = branch hq g A.value σ := by
  classical
  let f (a : g.Tile) (w : Point m → α × α) := ∏ p, A.term (g.layout.atTile a σ) w p
  let h (v : g.layout.Filler) (z : α × α) :=
    A.blank z (record hq r (g.read v.val)) (σ v.val)
  refine Eq.trans ?_ ((g.layout.sum_products f h).trans ?_)
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [g.layout.product]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact Fintype.prod_congr _ _ fun a ↦ Fintype.prod_congr _ _ fun p ↦ A.inside hq g u σ a p
    · exact Fintype.prod_congr _ _ fun v ↦ A.rule_filler hq g v _ _ _ _
  · simp only [f, h, value, branch, sum_blank]

/-- The same virtual alphabet and tensor work at every size. -/
theorem coefficient [Fact (2 < n)] (A : Patch m q α) (hq : 2 ≤ q)
    (r : ℕ) (σ : Site n → Fin q) :
    stateCoeff (torusSiteTensor (A.rule hq r).tensor) σ =
      ∑ g : Grid (period r m) n, (g.amplitude : ℂ) * branch hq g A.value σ := by
  rw [Rule.coefficient]
  simp only [contraction]

end Patch

end TNLean.PEPS.Approximation.Periodic
