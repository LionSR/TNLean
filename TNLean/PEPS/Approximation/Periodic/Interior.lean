/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.PhaseAverage
public import TNLean.PEPS.Approximation.Periodic.AverageBound

/-!
# Good starting phases and the average patch marginal

Exactly one phase in the chosen interior occurs for each possible
anchor of a full window inside the patch. A partial test can have
additional good phases. Only this guaranteed subset is used.
-/

@[expose] public section

open ManyBody Matrix
open scoped BigOperators

namespace TNLean.PEPS.Approximation.Periodic

namespace Window

variable {W : Type} {r m q : ℕ}

/-- Anchors of the whole bounding square inside the open patch. -/
abbrev Offset (r m : ℕ) := Point (m - r + 1)

/-- The shift by an interior offset is a genuine open-square injection. -/
def inside (hm : r ≤ m) (a : Offset r m) : Point r ↪ Point m where
  toFun p := (⟨a.1.val + p.1.val, by omega⟩, ⟨a.2.val + p.2.val, by omega⟩)
  inj' := by
    intro p v he
    obtain ⟨hx, hy⟩ := Prod.mk.inj he
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · exact Nat.add_left_cancel (congrArg Fin.val hx)
    · exact Nat.add_left_cancel (congrArg Fin.val hy)

def good (hr : 0 < r) (hm : r ≤ m) : Offset r m ↪ Point (period r m) where
  toFun a := (slot r ⟨a.1.val, by omega⟩, slot r ⟨a.2.val, by omega⟩)
  inj' := by
    intro a b he
    obtain ⟨hx, hy⟩ := Prod.mk.inj he
    exact Prod.ext (Fin.ext (congrArg (@Fin.val m) (slot_injective hx)))
      (Fin.ext (congrArg (@Fin.val m) (slot_injective hy)))

variable (hq : 2 ≤ q) (w : W ↪ Point r) (ψ : Ket (Point m) q)

noncomputable def regular (z : Point (period r m)) : Density W q :=
  state hq w ψ (z.1.castSucc, z.2.castSucc)

theorem limit_eq : limit hq w ψ = 𝔼 z, regular hq w ψ z := by
  rw [Finset.expect_univ, ← NNRat.cast_smul_eq_nnqsmul ℝ, NNRat.cast_inv,
    NNRat.cast_natCast, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    mul_inv, Fintype.sum_prod_type]
  simp only [limit, regular, one_div, Finset.smul_sum, mul_smul]

variable [Fintype W]

/-- The full average over all placements of the labelled test whose bounding
square fits into the patch. -/
noncomputable def interior (hm : r ≤ m) : Density W q :=
  𝔼 a : Offset r m, marginal (w.trans (inside hm a)) ψ

theorem regular_good (hr : 0 < r) (hm : r ≤ m) (a : Offset r m) :
    regular hq w ψ (good hr hm a) = marginal (w.trans (inside hm a)) ψ := by
  have he : hit w ((good hr hm a).1.castSucc, (good hr hm a).2.castSucc) =
      fun i p ↦ (w.trans (inside hm a)) i = p := by
    funext i p
    apply propext
    rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
    change (r + 2 + a.1.val + (w i).1.val = r + 2 + p.1.val ∧
      r + 2 + a.2.val + (w i).2.val = r + 2 + p.2.val) ↔
      (a.1.val + (w i).1.val = p.1.val ∧ a.2.val + (w i).2.val = p.2.val)
    omega
  rw [regular, state, he, Test.padded_full]

private theorem see_all {b n : ℕ} [NeZero n] (c : Clock b n) (hc : 0 < c.extra) :
    Function.Surjective c.phase := by
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · obtain ⟨x, h⟩ := Fintype.card_pos_iff.mp hc
    exact ⟨x, h⟩
  · exact ⟨_, Fin.ext (c.phase_atOffset (c.base 0) j)⟩

/-- Every pair, including two extra phases, is witnessed on the torus
of side b²+1. Its matrix is an actual marginal of a normalized vector. -/
theorem traceNorm_state [DecidableEq W] (hψ : ‖ψ‖ = 1) (z : Phase (period r m)) :
    traceNorm (state hq w ψ z) = 1 := by
  let b := period r m
  have hb : 1 < b := by unfold b period; omega
  obtain ⟨c, hc⟩ := Clock.exists_minimal (show 0 < b by omega) (Nat.le_succ (b * b))
  have hpos : 0 < c.extra := by
    rw [hc, Nat.succ_eq_add_one, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    exact Nat.one_pos
  obtain ⟨x, hx⟩ := see_all c hpos z.1
  obtain ⟨y, hy⟩ := see_all c hpos z.2
  have he : Grid.read (c,c) (x,y) = z := Prod.ext hx hy
  have hn : r ≤ b * b + 1 := le_trans (show r ≤ b by unfold b period; omega)
    (le_trans (Nat.le_mul_of_pos_left b (by omega)) (Nat.le_succ _))
  rw [← he, ← marginal_branch w hn (x,y) (c, c) hq ψ hψ]
  exact traceNorm_marginal _ (norm_branchKet hq _ ψ hψ)

theorem traceNorm_regular [DecidableEq W] (hψ : ‖ψ‖ = 1) (z : Point (period r m)) :
    traceNorm (regular hq w ψ z) = 1 :=
  traceNorm_state hq w ψ hψ _

end Window

end TNLean.PEPS.Approximation.Periodic
