/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Commuting.CylinderMomentum
public import TNLean.PEPS.Approximation.Commuting.CommutingSquares

/-!
# Translation fixes the ground vector on the torus

A unique ground line gives invariance of the density matrix. In the commuting
case the cylinder transfer calculation gives the stronger identity on vectors.
We apply it along each axis, using uniqueness on rectangles derived solely from
the square hypotheses.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.CommutingTorus

variable {B r m n : ℕ} [NeZero m] [NeZero n] {α : Type*} [Fintype α] [DecidableEq α]
    {P H : Matrix (Fin r × Fin r → α) (Fin r × Fin r → α) ℂ}

omit [NeZero n] in
theorem SimpleTori.fits (h : SimpleTori B P) (hn : B ≤ n) : r ≤ n := by
  have := h.large
  omega

theorem SimpleTori.horizontal (h : SimpleTori B P) (hm : B ≤ m) (hn : B ≤ n)
    (hm' : 2 ≤ m) (x : ZMod m) :
    sitePermOp (shift x (ZMod n)) * joint (translates (h.fits hm) (h.fits hn) P) =
      joint (translates (h.fits hm) (h.fits hn) P) := by
  rw [translates_eq_ring]
  apply shift_joint_left h.large _ _ hm hm' x
  · intro k _ hk
    rw [← translates_eq_ring]
    exact h.compatible _ _ hk hn
  · intro k _ hk
    rw [← translates_eq_ring]
    exact h.rank _ _ hk hn

theorem SimpleTori.vertical (h : SimpleTori B P) (hm : B ≤ m) (hn : B ≤ n)
    (hn' : 2 ≤ n) (y : ZMod n) :
    sitePermOp ((shift y (ZMod m)).viaEmbedding (Equiv.prodComm (ZMod n) (ZMod m)).toEmbedding) *
        joint (translates (h.fits hm) (h.fits hn) P) =
      joint (translates (h.fits hm) (h.fits hn) P) := by
  have he := h.swapAxes.horizontal hn hm hn' y
  rw [← swapAxes_joint (h.compatible _ _ hm hn)] at he
  have hf := congrArg CommutingTorus.swapAxes he
  rw [swapAxes_swapAxes, CommutingTorus.swapAxes, placeAlong_mul, placeAlong_sitePermOp,
    ← CommutingTorus.swapAxes, swapAxes_swapAxes] at hf
  exact hf

/-- Every lattice translation is the identity on the joint line, on the ket side alone. -/
theorem SimpleTori.translate_left (h : SimpleTori B P) (hm : B ≤ m) (hn : B ≤ n)
    (hm' : 2 ≤ m) (hn' : 2 ≤ n) (x : TorusVertex m n) :
    sitePermOp (Equiv.addLeft x) * joint (translates (h.fits hm) (h.fits hn) P) =
      joint (translates (h.fits hm) (h.fits hn) P) := by
  have he : Equiv.addLeft x = shift x.1 (ZMod n) *
      ((shift x.2 (ZMod m)).viaEmbedding (Equiv.prodComm (ZMod n) (ZMod m)).toEmbedding) := by
    ext1 ⟨a, b⟩
    rw [Equiv.Perm.mul_apply]
    have hv := Equiv.Perm.viaEmbedding_apply (shift x.2 (ZMod m))
      (Equiv.prodComm (ZMod n) (ZMod m)).toEmbedding (b, a)
    change ((shift x.2 (ZMod m)).viaEmbedding (Equiv.prodComm (ZMod n) (ZMod m)).toEmbedding)
      (a, b) = (a, x.2 + b) at hv
    rw [hv]
    rfl
  rw [he, ← sitePermOp_mul, Matrix.mul_assoc, h.vertical hm hn hn', h.horizontal hm hn hm']

variable [Nonempty α]

/-- **Zero momentum.** Every ground vector of the given square Hamiltonian is
fixed exactly, without any choice of normalization or phase. -/
theorem UniqueSquares.translate_ground (h : UniqueSquares B H) (hn : B ≤ n) (hn' : 2 ≤ n)
    (x : TorusVertex n n) {u : EuclideanSpace ℂ (TorusVertex n n → α)}
    (hg : u ∈ groundSpace (torusInteraction (h.fits hn) (h.fits hn) H).hamiltonian
      (minEigenvalue (hermitian_torus (h.fits hn) (h.fits hn) h.hermitian))) :
    sitePermOp (Equiv.addLeft x) *ᵥ u.ofLp = u.ofLp := by
  by_cases hz : u.ofLp = 0
  · rw [hz, mulVec_zero]
  obtain ⟨a, hs, ha⟩ := h.select_level
  have hc := hs.compatible n n hn hn
  have hj : joint (translates (h.fits hn) (h.fits hn) (levelProjection a H)) *ᵥ u.ofLp =
      u.ofLp := by
    apply joint_mulVec_of_forall
    apply hc.mem_range.mp
    rw [joint_level_iff h.hermitian (h.commutes n hn), ← ha n hn]
    exact common_level_of_unique (h.commutes n hn) (mem_groundSpace_iff_mulVec.mp hg)
      hz (h.unique n hn)
  conv_lhs => rhs; rw [← hj]
  rw [mulVec_mulVec, hs.translate_left hn hn hn' hn', hj]

end TNLean.PEPS.CommutingTorus
