/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import QICLean.ManyBody.Hamiltonian.SquareGap
import TNLean.PEPS.ParentHamiltonian.Gap.AnticommutatorBound
import QICLean.Analysis.Norm.ContractionChain
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Analysis.Projection.Geometry
import QICLean.Analysis.Projection.MatrixStarProjection

/-!
# Gap of a sum of projections with small pairwise products

For projections that commute off a graph of degree at most `D`, the product norm
bound `ε` along the edges gives a gap of at least `1 - D * ε` above the kernel.
If each projection is within `q` of a source projection and adjacent sources have
orthogonal ranges, one may take `ε = 2 * q`. See §7 of
`docs/new-results/word-record-area-law.md`.
-/

@[expose] public section

open Finset Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder

namespace WordRecord

variable {N ι : Type*} [Fintype N] [DecidableEq N] {ε : ℝ}

private theorem anticommutator_nonneg {P Q : Matrix N N ℂ} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (h : ‖P * Q‖ ≤ ε) :
    0 ≤ P * Q + Q * P + ε • (P + Q) := by
  have hp := isSymmetricProjection_toEuclideanLin_iff.mpr hP
  have hq := isSymmetricProjection_toEuclideanLin_iff.mpr hQ
  rw [← Complex.coe_smul, nonneg_iff_posSemidef, ← isPositive_toEuclideanLin_iff]
  refine ⟨isSymmetric_toEuclideanLin_iff.mpr ?_, fun v ↦ ?_⟩
  · have h₁ := hP.isSelfAdjoint.isHermitian
    have h₂ := hQ.isSelfAdjoint.isHermitian
    refine IsHermitian.add ?_ ((h₁.add h₂).smul (Complex.conj_ofReal ε))
    rw [IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, h₁.eq, h₂.eq,
      add_comm]
  let x := toEuclideanLin P v
  let y := toEuclideanLin Q v
  have hi : ⟪x, toEuclideanLin (P * Q) y⟫_ℂ = ⟪x, y⟫_ℂ := by
    unfold x y
    rw [toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply Q Q, hQ.isIdempotentElem.eq,
      ← hp.isSymmetric, ← toEuclideanLin_mul_apply P P, hP.isIdempotentElem.eq]
  have hb : -(⟪x, y⟫_ℂ).re ≤ ‖x‖ * (ε * ‖y‖) := by
    rw [← hi]
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))))
    exact (norm_toEuclideanLin_apply_le _ _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hs := mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖x‖ ‖y‖) ((norm_nonneg _).trans h)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, toEuclideanLin_mul_apply,
    inner_add_left, inner_smul_left, Complex.conj_ofReal, hp.isSymmetric _ v, hq.isSymmetric _ v,
    RCLike.re_to_complex, Complex.add_re, Complex.re_ofReal_mul]
  have hd (A : Matrix N N ℂ) (ha : (toEuclideanLin A).IsSymmetricProjection) :
      (⟪v, toEuclideanLin A v⟫_ℂ).re = ‖toEuclideanLin A v‖ ^ 2 := by
    rw [← ha.isSymmetric]
    exact ha.re_inner_apply_apply_self v |>.symm.trans (inner_self_eq_norm_sq _)
  rw [hd P hp, hd Q hq, ← inner_conj_symm y x, Complex.conj_re]
  linarith only [hb, hs]

variable [Fintype ι] {P : ι → Matrix N N ℂ} {G : SimpleGraph ι} [DecidableRel G.Adj] {D : ℕ}

private theorem projector_sum_square (hP : ∀ i, IsStarProjection (P i))
    (hdeg : ∀ i, G.degree i ≤ D) (hc : ∀ i j, ¬ G.Adj i j → Commute (P i) (P j))
    (hε : 0 ≤ ε) (hov : ∀ i j, G.Adj i j → ‖P i * P j‖ ≤ ε) :
    (1 - D * ε : ℝ) • (∑ i, P i) ≤ (∑ i, P i) * ∑ i, P i := by
  classical
  let c (i j) := if G.Adj i j then ε else 0
  refine TNLean.PEPS.smul_sum_le_sum_mul_sum (fun i ↦ (hP i).nonneg)
    (fun i ↦ (hP i).isIdempotentElem.eq.ge) (c := c) ?_ ?_ ?_
  · intro i j
    simp only [c, G.adj_comm]
  · intro i j _
    by_cases h : G.Adj i j
    · simpa only [c, ite_eq_left h] using anticommutator_nonneg (hP i) (hP j) (hov i j h)
    · have hp (k) : (P k).PosSemidef := nonneg_iff_posSemidef.mp (hP k).nonneg
      have hpq := ((hp i).mul_of_commute (hp j) (hc i j h).eq).nonneg
      simpa [c, h, ← (hc i j h).eq] using add_nonneg hpq hpq
  · intro i
    unfold c
    rw [← sum_filter, sum_const, nsmul_eq_mul, sub_sub_cancel]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hε
    refine (card_le_card ?_).trans (show (G.neighborFinset i).card ≤ D from hdeg i)
    exact fun j hj ↦ (G.mem_neighborFinset i j).mpr (mem_filter.mp hj).2

/-- The gap estimate for a sum of projections. Only pairs joined by an edge
need an overlap bound. All other pairs commute. -/
theorem projector_sum_gap (hP : ∀ i, IsStarProjection (P i))
    (hdeg : ∀ i, G.degree i ≤ D) (hc : ∀ i j, ¬ G.Adj i j → Commute (P i) (P j))
    (hε : 0 ≤ ε) (hov : ∀ i j, G.Adj i j → ‖P i * P j‖ ≤ ε) :
    let K := toEuclideanLin (∑ i, P i)
    ∀ v, (1 - D * ε) * (⟪v, K v⟫_ℂ).re ≤ ‖K v‖ ^ 2 := by
  intro K v
  have h := projector_sum_square hP hdeg hc hε hov
  rw [← Complex.coe_smul] at h
  have hp := (isPositive_toEuclideanLin_iff.mpr (Matrix.le_iff.mp h)).re_inner_nonneg_right v
  have hs := (posSemidef_sum univ fun i _ ↦ nonneg_iff_posSemidef.mp (hP i).nonneg).isHermitian
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
    toEuclideanLin_mul_apply, ← isSymmetric_toEuclideanLin_iff.mpr hs, inner_smul_right,
    RCLike.re_to_complex, Complex.sub_re, Complex.re_ofReal_mul, sub_nonneg] at hp
  exact hp.trans_eq (inner_self_eq_norm_sq (𝕜 := ℂ) (K v))

/-- If adjacent source projections are orthogonal, moving each projection by at most
`q` leaves a gap of at least `1 - 2 D q` whenever the perturbed sum has nonzero kernel. -/
theorem isGapped_of_orthogonal_sources (hP : ∀ i, IsStarProjection (P i))
    (hdeg : ∀ i, G.degree i ≤ D) (hc : ∀ i j, ¬ G.Adj i j → Commute (P i) (P j))
    {Q : ι → Matrix N N ℂ} (hQ : ∀ i, IsStarProjection (Q i))
    (ho : ∀ i j, G.Adj i j → Q i * Q j = 0)
    {q : ℝ} (hq : 0 ≤ q) (hclose : ∀ i, ‖P i - Q i‖ ≤ q)
    (h0 : groundSpace (∑ i, P i) 0 ≠ ⊥) :
    IsGapped (∑ i, P i) 0 (1 - D * (2 * q)) := by
  apply isGapped_zero_of_smul_le_mul_self
    (posSemidef_sum univ fun i _ ↦ nonneg_iff_posSemidef.mp (hP i).nonneg) h0
  rw [Complex.coe_smul]
  refine projector_sum_square hP hdeg hc (by positivity) fun i j hij ↦ ?_
  have h := norm_mul_sub_mul_le (P j) (Q j) (P i) (Q i) (hP i).norm_le (hQ j).norm_le
  rw [ho i j hij, sub_zero] at h
  rw [two_mul]
  exact h.trans (add_le_add (hclose j) (hclose i))

end WordRecord
