/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Projection.CommutingProjectionProduct
public import QICLean.Analysis.Projection.DetectabilityLemma

/-!
# From aligned rectangle supports to commuting projections

The projection for a rectangle crossing two adjacent bands need not commute with
one for a diagonally offset rectangle. First compress each one by the short
in-band constraints touching it. In a pair of such compressions the common
constraint factors in either of two directions. This lets us remove the middle
projection and prove commutation. The projections onto the fixed spaces then
commute and enforce exactly the original constraints.

See the proof note in `docs/new-results` for the regions realizing the two
factorizations and the entropy argument. The results here are the operator
steps, independent of the shape of the underlying finite lattice.
-/

public section

namespace TNLean.PEPS

section

variable {M : Type*} [Monoid M]

/-- Remove the middle constraint by moving each factor towards an outside copy. -/
theorem compressed_product_eq {Q X Y L R : M}
    (hl : Q * L = Q) (hr : R * Q = Q) (hf : Q = L * R)
    (hx : Commute X L) (hy : Commute Y R) :
    Q * X * Q * Y * Q = Q * (X * Y) * Q := by
  calc
    _ = Q * X * (L * R) * Y * Q := by conv_lhs => arg 1; arg 1; arg 2; rw [hf]
    _ = Q * L * X * Y * (R * Q) := by
      rw [← mul_assoc (Q * X), mul_assoc Q X, hx.eq, ← mul_assoc,
        mul_assoc _ R Y, ← hy.eq]
      simp only [mul_assoc]
    _ = _ := by rw [hl, hr, mul_assoc Q X]

/-- A constraint that acts as the identity on the compression space, or commutes
with the uncompressed operator, commutes with the compression. -/
theorem commute_compression_of_absorb_or_commute {E A P : M}
    (hep : Commute E P) (h : E * P = E ∨ Commute A P) :
    Commute (E * A * E) P := by
  rcases h with h | h
  · change E * A * E * P = P * (E * A * E)
    rw [mul_assoc _ E P, h, ← mul_assoc P, ← mul_assoc P, ← hep.eq, h]
  · exact (hep.mul_left h).mul_left hep

private theorem mul_compressions {Q : M} (hQ : IsIdempotentElem Q) (U V : M) :
    (Q * U * Q) * (Q * V * Q) = Q * U * Q * V * Q := by
  rw [← mul_assoc _ (Q * V) Q, ← mul_assoc _ Q V,
    mul_assoc (Q * U) Q Q, hQ.eq]

private theorem product_on_intersection {E F U V X Y : M}
    (hu : E * U = U) (hu' : U * E = U) (hv : F * V = V) (hv' : V * F = V)
    (he : Commute E V) (hf : Commute F U)
    (hx : (E * F) * U * (E * F) = (E * F) * X * (E * F))
    (hy : (E * F) * V * (E * F) = (E * F) * Y * (E * F))
    (hQ : IsIdempotentElem (E * F)) :
    U * V = (E * F) * X * (E * F) * Y * (E * F) := by
  let Q := E * F
  have hqu : Commute Q U :=
    (show Commute E U from hu.trans hu'.symm).mul_left hf
  have hqv : Commute Q V :=
    he.mul_left (show Commute F V from hv.trans hv'.symm)
  have hfix : Q * (U * V) = U * V := by
    unfold Q
    rw [mul_assoc, ← mul_assoc F, hf.eq, mul_assoc U F, hv, ← mul_assoc, hu]
  have hs : Q * U * Q * V * Q = U * V := by
    have hq : Q * Q = Q := hQ.eq
    rw [mul_assoc Q U Q, ← hqu.eq, ← mul_assoc Q Q U, hq, mul_assoc Q U V,
      mul_assoc Q (U * V) Q, ← (hqu.mul_right hqv).eq, ← mul_assoc Q Q, hq, hfix]
  have heq : U * V = (Q * U * Q) * (Q * V * Q) := ((mul_compressions hQ U V).trans hs).symm
  unfold Q at heq
  rw [heq, hx, hy, mul_compressions hQ]

end

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A crossing rectangle and its neighboring in-band constraints. -/
structure BandCompression (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  band : H →L[ℂ] H
  crossing : H →L[ℂ] H
  band_proj : IsStarProjection band
  crossing_proj : IsStarProjection crossing

namespace BandCompression

variable (a b : BandCompression H)

/-- The compression of the crossing projection. -/
def op := a.band * a.crossing * a.band

/-- The local orthogonal check for this compression. -/
def check [FiniteDimensional ℂ H] := (LinearMap.ker (1 - a.op.toLinearMap)).starProjection

/-- Factorization on the common in-band space. On one seam, split the band
constraints horizontally and use full-height crossing rectangles. On adjacent seams,
split the shared band vertically and use just the facing edges of the rectangles. -/
structure Split where
  X : H →L[ℂ] H
  Y : H →L[ℂ] H
  L : H →L[ℂ] H
  R : H →L[ℂ] H
  common : a.band * b.band = L * R
  left_absorb : a.band * b.band * L = a.band * b.band
  right_absorb : R * (a.band * b.band) = a.band * b.band
  commute : Commute L R
  left : Commute X L
  right : Commute Y R
  separated : Commute X Y
  first : (a.band * b.band) * a.op * (a.band * b.band) =
    (a.band * b.band) * X * (a.band * b.band)
  second : (a.band * b.band) * b.op * (a.band * b.band) =
    (a.band * b.band) * Y * (a.band * b.band)

private theorem band_op : a.band * a.op = a.op := by
  rw [op, ← mul_assoc, ← mul_assoc, a.band_proj.isIdempotentElem.eq]

private theorem op_band : a.op * a.band = a.op := by
  rw [op, mul_assoc, a.band_proj.isIdempotentElem.eq]

/-- The two compressed operators commute, including outside the common band space. -/
theorem commute_op (h : Commute a.band b.band) (ha : Commute a.band b.op)
    (hb : Commute b.band a.op) (s : a.Split b) : Commute a.op b.op := by
  have hQ := (a.band_proj.mul b.band_proj h).isIdempotentElem
  have h₁ := product_on_intersection a.band_op a.op_band b.band_op b.op_band ha hb
    s.first s.second hQ
  have h₂ := product_on_intersection b.band_op b.op_band a.band_op a.op_band hb ha
    (X := s.Y) (Y := s.X) (by rw [← h.eq]; exact s.second)
    (by rw [← h.eq]; exact s.first) (by rw [← h.eq]; exact hQ)
  have hl : a.band * b.band * s.R = a.band * b.band := by
    rw [s.common, s.commute.eq, mul_assoc, ← s.commute.eq, ← s.common, s.right_absorb]
  have hr : s.L * (a.band * b.band) = a.band * b.band := by
    rw [s.common, s.commute.eq, ← mul_assoc, ← s.commute.eq, ← s.common, s.left_absorb]
  change a.op * b.op = b.op * a.op
  rw [h₁, h₂, ← h.eq, compressed_product_eq s.left_absorb s.right_absorb s.common s.left s.right,
    compressed_product_eq hl hr (s.common.trans s.commute.eq) s.right s.left, s.separated.eq]

open scoped InnerProductSpace in
private theorem symmetric : (1 - a.op.toLinearMap).IsSymmetric := by
  intro x y
  change ⟪x - a.band (a.crossing (a.band x)), y⟫_ℂ =
    ⟪x, y - a.band (a.crossing (a.band y))⟫_ℂ
  rw [inner_sub_left, inner_sub_right,
    ContinuousLinearMap.IsStarProjection.inner_apply_left a.band_proj,
    ContinuousLinearMap.IsStarProjection.inner_apply_left a.crossing_proj,
    ContinuousLinearMap.IsStarProjection.inner_apply_left a.band_proj]

/-- Taking the projection onto the eigenvalue one preserves the commutation. -/
theorem commute_check [FiniteDimensional ℂ H] (h : Commute a.band b.band) (ha : Commute a.band b.op)
    (hb : Commute b.band a.op) (s : a.Split b) : Commute a.check b.check := by
  have hc := ((Commute.one_left a.op).sub_left (a.commute_op b h ha hb s).symm).symm
  have hcomm := (Commute.one_left (1 - b.op)).sub_left hc
  have he := b.symmetric.kernelProjection_commute_of_commute
    (S := 1 - a.op.toLinearMap) (by exact congrArg ContinuousLinearMap.toLinearMap hcomm.eq)
  exact ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun he x

/-- The single orthogonal check enforces both the crossing and its in-band constraints. -/
theorem check_eq_self_iff [FiniteDimensional ℂ H] (x : H) :
    a.check x = x ↔ a.band x = x ∧ a.crossing x = x := by
  rw [check, Submodule.starProjection_eq_self_iff, LinearMap.mem_ker]
  change x - a.op x = 0 ↔ _
  rw [sub_eq_zero, eq_comm]
  constructor
  · intro h
    have hb : a.band x = x := by
      calc
        _ = a.band (a.op x) := by rw [h]
        _ = x := (DFunLike.congr_fun a.band_op x).trans h
    change a.band (a.crossing (a.band x)) = x at h
    rw [hb] at h
    have hn := ContinuousLinearMap.IsStarProjection.norm_apply_le a.band_proj (a.crossing x)
    rw [h] at hn
    have hpy := ContinuousLinearMap.IsStarProjection.norm_sq_eq a.crossing_proj x
    have hzero : ‖x - a.crossing x‖ ^ 2 = 0 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) hn 2, sq_nonneg ‖x - a.crossing x‖]
    exact ⟨hb, (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).symm⟩
  · rintro ⟨h, k⟩
    change a.band (a.crossing (a.band x)) = x
    rw [h, k, h]

end BandCompression

end

end TNLean.PEPS
