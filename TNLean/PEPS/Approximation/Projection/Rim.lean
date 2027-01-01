/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.Physical
public import TNLean.PEPS.Approximation.Periodic.Synthesis

/-!
# The cost of an in-lattice measurement record

Keep the initial square of side `m-1` in a patch of side `m`. The
last row alone can hold any of `q^m` records. Restrict the average
to the test translates inside the initial square before paying for
the discarded phases.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection

open scoped BigOperators

variable {q r m : ℕ} {W : Type}

/-- Raise the side of a square without moving its points. -/
def data (m : ℕ) : Point (m - 1) ↪ Point m where
  toFun u := (⟨u.1.val, by omega⟩, ⟨u.2.val, by omega⟩)
  inj' := fun _ _ h ↦
    Prod.ext (Fin.ext (congrArg (@Fin.val m) (Prod.mk.inj h).1))
      (Fin.ext (congrArg (@Fin.val m) (Prod.mk.inj h).2))

theorem room (hm : 0 < m) : q ^ m ≤ Fintype.card (Outcome (data m) q) := by
  let place (u : Fin m → Fin q) : Outcome (data m) q := fun v ↦ u v.val.1
  have hi : Function.Injective place := by
    intro u t h
    funext x
    let v : Point m := (x, ⟨m - 1, by omega⟩)
    have hv : v ∉ Finset.univ.map (data m) := by
      intro h
      obtain ⟨b, -, hb⟩ := Finset.mem_map.mp h
      exact b.2.isLt.ne (congrArg Fin.val (Prod.mk.inj hb).2)
    exact congrFun h ⟨v, hv⟩
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective place hi

/-- The regular phases whose whole window is inside the retained square. -/
def kept (hr : 0 < r) (hm : r < m) :
    Window.Offset r (m - 1) ↪ Point (period r m) :=
  let i : Fin (m - 1 - r + 1) ↪ Fin (m - r + 1) :=
    ⟨fun x ↦ ⟨x.val, by omega⟩, fun _ _ h ↦ Fin.ext (congrArg (@Fin.val (m - r + 1)) h)⟩
  (i.prodMap i).trans (Window.good hr hm.le)

theorem kept_cost (hm : r < m) :
    2 * (1 - (Fintype.card (Window.Offset r (m - 1)) : ℝ) /
      Fintype.card (Point (period r m))) ≤ (8 * (r : ℝ) + 12) / m := by
  have h := Window.boundary_cost (Nat.succ_pos r) hm
  have hc : Fintype.card (Window.Offset r (m - 1)) = Fintype.card (Window.Offset (r + 1) m) := by
    simp only [Window.Offset, Point, SquareLatticeVertex, Fintype.card_prod, Fintype.card_fin]
    rw [show m - 1 - r = m - (r + 1) by omega]
  rw [hc]
  have hp : 0 < (Fintype.card (Point (period r m)) : ℝ) := by
    simp only [Point, SquareLatticeVertex, Fintype.card_prod, Fintype.card_fin]
    exact_mod_cast Nat.mul_pos (period_pos _ _) (period_pos _ _)
  have hle : (Fintype.card (Point (period r m)) : ℝ) ≤
      Fintype.card (Point (period (r + 1) m)) := by
    simp only [Point, SquareLatticeVertex, Fintype.card_prod, Fintype.card_fin]
    exact Nat.cast_le.mpr (Nat.mul_le_mul (by unfold period; omega) (by unfold period; omega))
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp hle) 1)
    (by norm_num)) (h.trans ?_)
  push_cast
  rw [show 8 * ((r : ℝ) + 1) + 4 = 8 * r + 12 by ring]

variable [Fintype W] [DecidableEq W]

/-- A direct comparison to the average taken strictly inside the data square. -/
theorem rim_error (hq : 2 ≤ q) (w : W ↪ Point r) (hr : 0 < r) (hm : r < m)
    {ψ : Ket (Point m) q} (hψ : ‖ψ‖ = 1) {ρ : Density W q} (hρ : traceNorm ρ = 1) :
    traceNorm (Window.limit hq w ψ - ρ) ≤ traceNorm
      ((𝔼 t, marginal ((w.trans (Window.inside (by omega : r ≤ m - 1) t)).trans (data m)) ψ)
        - ρ) + (8 * (r : ℝ) + 12) / m := by
  let : NeZero (period r m) := ⟨(period_pos _ _).ne'⟩
  rw [Window.limit_eq]
  refine (traceNorm_expect_subset (kept hr hm) _ (Window.traceNorm_regular hq w ψ hψ)
    ρ hρ).trans (add_le_add ?_ (kept_cost hm))
  apply le_of_eq
  simp only [kept, Function.Embedding.trans_apply, Window.regular_good]
  rfl

end TNLean.PEPS.Approximation.Projection
