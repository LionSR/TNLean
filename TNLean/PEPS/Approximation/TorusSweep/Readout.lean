/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSweep.Conditioning
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Reading a local test from a surviving sector

Compare unnormalized expectations before dividing by the squared
norm of the surviving vector. Spectators introduce no dimension
factor.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.TorusSweep

variable {V ι : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {A : ι → Matrix (Config X) (Config X) ℂ} {J U : Finset V}
  {x y z u : EuclideanSpace ℂ (Config X)}
  {P O M : Matrix (Config X) (Config X) ℂ} {l : List ι}
  {S T : Finset ι} {d t : ℕ} {η ε δ γ β r μ : ℝ}

open TorusCover ManyBody.GlobalMarkov

theorem expectation_error (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (M : Matrix (Config X) (Config X) ℂ) :
    ‖amplitude x x M - amplitude y y M‖ ≤ 2 * ‖M‖ * ‖x - y‖ := by
  have h₁ : ‖amplitude x x M - amplitude y x M‖ ≤ ‖M‖ * ‖x - y‖ := by
    rw [amplitude_apply, amplitude_apply, ← inner_sub_left, mul_comm]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_toEuclideanLin_apply_le M x).trans
        (mul_le_of_le_one_right (norm_nonneg _) hx)) (norm_nonneg _))
  have h₂ : ‖amplitude y x M - amplitude y y M‖ ≤ ‖M‖ * ‖x - y‖ := by
    rw [amplitude_apply, amplitude_apply, ← inner_sub_right, ← map_sub]
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hy).trans (norm_toEuclideanLin_apply_le _ _))
  rw [mul_assoc, two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (amplitude y x M) _).trans (add_le_add h₁ h₂)

/-- Compression to the sector turns a centered observable into the
difference of the two test values times the surviving weight. -/
theorem sector_test (hp : IsStarProjection P) (hu : RepresentsOn J P u 0)
    (y z : EuclideanSpace ℂ (Config X)) (ho : O ∈ supportedOperators X J) (hn : ‖O‖ ≤ 1) :
    let v := toEuclideanLin P z
    ‖amplitude v v (centered y O)‖ = ‖amplitude u u O - amplitude y y O‖ * ‖v‖ ^ 2 := by
  intro v
  have hs : Pᴴ = P := hp.isSelfAdjoint.star_eq
  have he (M : Matrix (Config X) (Config X) ℂ) :
      amplitude v v M = amplitude z z (P * M * P) := by
    unfold v
    rw [amplitude_apply, amplitude_apply, ← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint, hs, ← toEuclideanLin_mul_apply,
      ← toEuclideanLin_mul_apply]
  have h₁ := he 1
  rw [Matrix.mul_one, hp.isIdempotentElem.eq, amplitude_one] at h₁
  rw [he, hu.centered hp _ ho hn, map_smul, smul_eq_mul, ← h₁, norm_mul,
    ← inner_self_re_eq_norm, inner_self_eq_norm_sq]

/-- Local data in the surviving sector agree with the original
ket up to the conditioning error and the vector transfer error. -/
theorem sector_agrees (hp : IsStarProjection P) (hu : RepresentsOn J P u 0)
    (hy : ‖y‖ = 1) (hz : ‖z‖ ≤ 1)
    (hr : 0 < r) (hw : r ≤ ‖toEuclideanLin P z‖)
    (hd : Disjoint J U) (hm : M ∈ supportedOperators X U) (hn : ‖M‖ ≤ 1)
    (he : ‖toEuclideanLin P z - toEuclideanLin M y‖ ≤ δ) :
    AgreesOn J u y ((4 * δ + Real.sqrt (2 * regionMutualInformation y J U)) / r ^ 2) := by
  intro O ho h₁
  have hv := (norm_toEuclideanLin_apply_le_of_norm_le_one hp.norm_le z).trans hz
  have hw' := (norm_toEuclideanLin_apply_le_of_norm_le_one hn y).trans hy.le
  have ht := expectation_error hv hw' (centered y O)
  have ht' := condition hy hd ho hm h₁ hn
  rw [le_div_iff₀ (sq_pos_of_pos hr)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hw 2) (norm_nonneg _)).trans ?_
  rw [← sector_test hp hu y z ho h₁]
  refine (norm_le_norm_add_norm_sub (amplitude (toEuclideanLin M y) (toEuclideanLin M y)
    (centered y O)) _).trans ?_
  rw [norm_sub_rev, add_comm]
  refine add_le_add (ht.trans ?_) ht'
  have hc := norm_centered hy.le h₁
  rw [show (4 : ℝ) = 2 * 2 by norm_num]
  gcongr

end TNLean.PEPS.TorusSweep
