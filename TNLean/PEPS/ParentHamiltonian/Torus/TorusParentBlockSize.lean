/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Torus.TorusRectangleRegion
public import TNLean.PEPS.ParentHamiltonian.Region.RegionParentInteraction
import TNLean.PEPS.Graph.Torus.TorusRectangleBoundaryCard

/-!
# A block with a nonzero parent Hamiltonian

The local states of a PEPS on a region `R` span a space of dimension at most `D^{|∂R|}`, inside a
space of dimension `d^{|R|}`. On the square lattice the boundary of a square of side `L` has at most
`4L` edges and its volume is `L²`. For `d ≥ 2` and `L = 4D + 1` therefore `D^{|∂R|} < d^{|R|}`, on
every torus that contains the square. The parent interaction of this square is not zero, and its
size does not depend on the size of the torus.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, line 539 of `Papers/2011.12127/TN-Review-main.tex`]
  (https://arxiv.org/abs/2011.12127)
-/

public section

open ManyBody (Edge)

namespace TNLean.PEPS

variable {width height d : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]

/-- **A block size independent of the lattice.** If the bond dimensions are at most `D` and
`d ≥ 2`, the local states on a square of side `L > 4D` do not span the physical space of the
square. Source: arXiv:2011.12127, line 539. -/
theorem regionGroundSpace_torusSquare_ne_top (A : Tensor (torusGraph width height) d) {D L : ℕ}
    (hd : 2 ≤ d) (hD : ∀ e, A.bondDim e ≤ D) (hL : 4 * D < L) (hw : L ≤ width) (hh : L ≤ height) :
    regionGroundSpace A (torusContiguousRectangle 0 0 L L) ≠ ⊤ := by
  classical
  intro htop
  have h := finrank_regionGroundSpace_le A (torusContiguousRectangle 0 0 L L)
  rw [htop, finrank_top] at h
  have hvol : L * L ≤
      (torusContiguousRectangle (width := width) (height := height) 0 0 L L).card := by
    have hcard := Finset.card_le_card_of_injOn (s := Finset.range L ×ˢ Finset.range L)
      (t := torusContiguousRectangle 0 0 L L)
      (fun p => ((p.1 : ZMod width), (p.2 : ZMod height))) (fun p hp => ?_) fun p hp q hq hpq => ?_
    · simpa using hcard
    · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp
      simp [ZMod.val_natCast_of_lt (hp.1.trans_le hw), ZMod.val_natCast_of_lt (hp.2.trans_le hh),
        hp]
    · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
      have h1 := congrArg (fun v => v.1.val) hpq
      have h2 := congrArg (fun v => v.2.val) hpq
      simp only [ZMod.val_natCast_of_lt (hp.1.trans_le hw),
        ZMod.val_natCast_of_lt (hq.1.trans_le hw)] at h1
      simp only [ZMod.val_natCast_of_lt (hp.2.trans_le hh),
        ZMod.val_natCast_of_lt (hq.2.trans_le hh)] at h2
      exact Prod.ext h1 h2
  have hbd := card_regionBoundaryEdge_torusRectangle_le (width := width) (height := height)
    0 0 L L (by omega) (by omega)
  have hlt : (2 ^ D) ^ (2 * L + 2 * L) < 2 ^ (L * L) := by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
  refine absurd h (not_le.mpr ?_)
  calc
    _ ≤ (2 ^ D) ^ Fintype.card _ := by
      rw [← Finset.card_univ]
      exact Finset.prod_le_pow_card _ _ _ fun e _ => (hD e.val).trans Nat.lt_two_pow_self.le
    _ ≤ (2 ^ D) ^ (2 * L + 2 * L) := Nat.pow_le_pow_right (by positivity) hbd
    _ < 2 ^ (L * L) := hlt
    _ ≤ d ^ (L * L) := Nat.pow_le_pow_left hd _
    _ ≤ d ^ (torusContiguousRectangle (width := width) (height := height) 0 0 L L).card :=
      Nat.pow_le_pow_right (by omega) hvol
    _ = _ := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

/-- The parent interaction on a square of side `L > 4D` is not zero.
Source: arXiv:2011.12127, line 539. -/
theorem canonicalRegionParentInteraction_torusSquare_ne_zero
    (A : Tensor (torusGraph width height) d) {D L : ℕ}
    (hd : 2 ≤ d) (hD : ∀ e, A.bondDim e ≤ D) (hL : 4 * D < L) (hw : L ≤ width) (hh : L ≤ height) :
    canonicalRegionParentInteraction A (torusContiguousRectangle 0 0 L L) ≠ 0 := fun h => by
  refine regionGroundSpace_torusSquare_ne_top A hd hD hL hw hh ?_
  rw [← ker_canonicalRegionParentInteraction, h, Matrix.mulVecLin_zero, LinearMap.ker_zero]

end TNLean.PEPS
