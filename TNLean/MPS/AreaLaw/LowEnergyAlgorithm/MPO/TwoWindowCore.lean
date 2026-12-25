/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.Chain.TwoCutEdgeSupports
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalIntervalTransport

/-!
# Two windows and the operator between them

The data that a polynomial in a two-window Hamiltonian fixes before its exterior operators and its
coefficients: the nearest-neighbour terms of the two windows and an open-boundary matrix product
operator between them. The file also states when an operator on an interval of a chain is an
open-boundary matrix product operator of a given bond in the increasing coordinates of the interval.

## Main definitions

* `TNLean.MPS.AreaLaw.IsOpenMPO`, `TNLean.MPS.AreaLaw.IsIntervalMPO`: open-boundary matrix product
  operators on `N` sites and on an interval of a chain.
* `TNLean.MPS.AreaLaw.TwoWindowCore`: the two windows and the operator between them.

## References

Supporting algebra for ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333.
-/

@[expose] public section

open ManyBody (interval)
open Matrix
open scoped BigOperators

noncomputable section

namespace TNLean.MPS.AreaLaw

/-- The selected and prescribed middle intervals satisfy the bounds for the
increasing-coordinate interval transport, with a nonempty overlap. All
inequalities follow from the original two-window assumptions. Supporting
ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333. -/
theorem selected_middle_fixed_interval_bounds
    {L a b ell : ℕ}
    (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ L - 1)
    (p s : Fin (2 * ell)) :
    a + p.val + 1 ≤ b + s.val + 1 ∧
      b + s.val + 1 ≤ L ∧
      a + ell ≤ b + ell + 1 ∧
      b + ell + 1 ≤ L ∧
      max (a + p.val + 1) (a + ell) <
        min (b + s.val + 1) (b + ell + 1) := by
  have hp := p.isLt
  have hs := s.isLt
  omega

/-- An operator on `N` sites whose paired representation, in increasing site order, has an
open-boundary matrix product representation with bond dimensions at most `D`.
ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333. -/
abbrev IsOpenMPO (N q D : ℕ) (M : Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ) : Prop :=
  IsOpenMPS N (q * q) D (fun w ↦ M
    (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
    (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2))

/-- An operator on the interval `[c, d)` of a chain that is an open-boundary matrix product
operator with bond dimensions at most `D` in the increasing coordinates of the interval.
ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333. -/
abbrev IsIntervalMPO {L c d : ℕ} (hcd : c ≤ d) (hd : d ≤ L) (q D : ℕ)
    (W : Matrix (interval L c d → Fin q) (interval L c d → Fin q) ℂ) : Prop :=
  IsOpenMPO (d - c) q D (W.submatrix (fun σ v ↦ σ ((intervalShiftOrderIso hcd hd).symm v))
    (fun σ v ↦ σ ((intervalShiftOrderIso hcd hd).symm v)))

/-- The data of ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333, that are fixed before
the exterior operators and the polynomial: two windows of `2 * ell` nearest-neighbour terms on the
bonds from `a` and from `b`, and an operator on the interval `[a + 2 * ell, b + 1)` between them,
in its increasing coordinates, with open-boundary bond at most `B`. -/
structure TwoWindowCore (L q ell a b B : ℕ) where
  /-- The terms of the left window. -/
  leftWindow : Fin (2 * ell) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ
  /-- The terms of the right window. -/
  rightWindow : Fin (2 * ell) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ
  /-- The operator between the windows. -/
  core : Matrix (Fin ((b + 1) - (a + 2 * ell)) → Fin q)
    (Fin ((b + 1) - (a + 2 * ell)) → Fin q) ℂ
  /-- The left window acts on the bonds from `a`. -/
  left_supported : ∀ r, ManyBody.IsSupportedOn (leftWindow r)
    (interval L (a + r.val) (a + r.val + 2))
  /-- The right window acts on the bonds from `b`. -/
  right_supported : ∀ r, ManyBody.IsSupportedOn (rightWindow r)
    (interval L (b + r.val) (b + r.val + 2))
  /-- The windows do not overlap. -/
  windows_le : a + 2 * ell ≤ b
  /-- The right window ends inside the chain. -/
  right_le : b + 2 * ell ≤ L - 1
  /-- The windows are nonempty. -/
  one_le : 1 ≤ ell
  /-- The operator between the windows has open-boundary bond at most `B`. -/
  core_open : IsOpenMPO ((b + 1) - (a + 2 * ell)) q B core

namespace TwoWindowCore

variable {L q ell a b B : ℕ} (S : TwoWindowCore L q ell a b B)

/-- The operator between the windows, placed on the chain. -/
abbrev middle : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
  ManyBody.place (X := fun _ ↦ Fin q) (interval L (a + 2 * ell) (b + 1))
    (ManyBody.placeAlong (X := fun _ ↦ Fin q)
      (intervalShiftOrderIso (show a + 2 * ell ≤ b + 1 from S.windows_le.trans (Nat.le_succ b))
        (show b + 1 ≤ L by have h := S.right_le; have h' := S.one_le; omega)).toEquiv.toEmbedding
      S.core)

/-- The two-window family with exterior operators `PL` and `PR`.
ALVV, arXiv:1602.08828v2, `eq:H-mid-cut`, lines 810–821. -/
abbrev family (PL PR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) :
    TwoWindowLabel ell → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
  Sum.elim (Sum.elim S.leftWindow S.rightWindow) ![PL, S.middle, PR]

/-- The sum of the family over all labels but the two selected window terms, with weights `z`. -/
abbrev ordinarySum (p s : Fin (2 * ell)) (z : TwoWindowLabel ell → ℂ)
    (PL PR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) :
    Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
  ∑ t ∈ (Finset.univ.erase (Sum.inl (Sum.inl p))).erase (Sum.inl (Sum.inr s)),
    z t • S.family PL PR t

include S in
/-- The interval `[a + ell, b + ell + 1)` on which the middle operators act lies in the chain. -/
theorem target_bounds : a + ell ≤ b + ell + 1 ∧ b + ell + 1 ≤ L := by
  have h₁ := S.windows_le
  have h₂ := S.right_le
  have h₃ := S.one_le
  omega

end TwoWindowCore

end TNLean.MPS.AreaLaw

end
