/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Subspace.Trimming

/-!
# Trimming one vector with an error relative to a nearby vector

The trimming lemma of ALVV, arXiv:1602.08828v2, Lemma `lem:trimming` (lines 660–697), bounds the
overlap lost with a reference vector by the trimming radius `ξ` times the norm of the reference, and
the Schmidt ranks of the trimmed vectors by `1 / ξ²`. For a single unit vector `x` whose distance
from a vector `t` of Schmidt rank at most `r` is small, both bounds improve.

* The overlap loss at one cut is at most `ξ √r` times the norm of the part of `t` removed there.
  The removed parts are orthogonal, so the loss at `m` cuts is at most `ξ √(m r) ‖(1 - P) t‖`, where
  `P` is the trimming projection. This is a second-order quantity: `(1 - P) t` is small whenever
  `x` is close to a multiple of `t` and little of `x` is removed.
* At most `r + ‖x - λ t‖² / ξ²` Schmidt coefficients exceed `ξ`, by the variational principle.

If the distance from `t` is of order `η`, the radius `ξ` may therefore be of order `η / √(m r)`. The
trimming then changes the squared distance by a small multiple of `η²`, and the ranks stay of order
`m r`, independently of `η`.

## Main results

* `Matrix.mul_rank_spectralProjectionGE_leftMarginal_le_add`: the number of Schmidt coefficients
  above a threshold near a vector of small Schmidt rank.
* `Entropy.norm_inner_sub_trimmed_le`: the overlap loss of trimming one vector.
* `Entropy.schmidtRank_cutVector_trimmed_le_add`: the Schmidt ranks of the trimmed vector.
* `TNLean.MPS.AreaLaw.excitation_ratio_le_of_relative_loss`: the effect on the excitation ratio.

Source: ALVV, arXiv:1602.08828v2, Lemma `lem:trimming` (lines 660–697) and Theorem `t:unique`
(lines 1829–1855).
-/

@[expose] public section

open Matrix Module
open scoped InnerProductSpace ComplexOrder MatrixOrder

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

omit [Fintype n] [DecidableEq m] in
/-- An operator on the first factor is additive in the vector. -/
theorem leftApply_sub_right (A : Matrix m m ℂ) (x y : EuclideanSpace ℂ (m × n)) :
    leftApply A (x - y) = leftApply A x - leftApply A y := by
  ext ⟨i, j⟩
  simp [leftApply, toEuclid, Matrix.mul_apply, mul_sub]

/-- **Few coefficients above the threshold, relative to a vector of small Schmidt rank.** The
projection onto the left Schmidt vectors of `ψ` with squared Schmidt coefficient at least `b` has
rank at most `r + ‖ψ - φ‖² / b` for every `φ` of Schmidt rank at most `r`. For `φ = 0` this is the
bound of ALVV, arXiv:1602.08828v2, Lemma `lem:trimming`, line 690. -/
theorem mul_rank_spectralProjectionGE_leftMarginal_le_add (ψ φ : EuclideanSpace ℂ (m × n))
    {b : ℝ} (hb : 0 ≤ b) {r : ℕ} (hφ : schmidtRank (WithLp.ofLp φ) ≤ r) :
    b * (spectralProjectionGE (leftMarginal ψ) b).rank ≤ b * r + ‖ψ - φ‖ ^ 2 := by
  set ρ := leftMarginal ψ
  have hρ : ρ.PosSemidef := posSemidef_leftMarginal ψ
  set P := spectralProjectionGE ρ b
  have hp := hρ.isHermitian.isStarProjection_spectralProjectionGE b
  have hPh : P.IsHermitian := hp.isSelfAdjoint.isHermitian
  have hPi : P * P = P := hp.isIdempotentElem.eq
  set C := schmidtCoeffMatrix (WithLp.ofLp φ)
  -- the projection `S` onto the range of `P C` lies below `P`
  set hB := isHermitian_mul_conjTranspose_self (P * C)
  set S := hB.supportProj
  have hSh : S.IsHermitian := hB.supportProj_isHermitian
  have hSi : S * S = S := hB.supportProj_idem
  have hSB : S * (P * C) = P * C := supportProj_mul_conjTranspose_mul_self (P * C)
  obtain ⟨Y, hY⟩ : ∃ Y, S = P * C * Y := by
    obtain ⟨Y, hY⟩ := hB.exists_supportProj_eq_mul
    exact ⟨(P * C)ᴴ * Y, by rw [← Matrix.mul_assoc]; exact hY⟩
  have hPS : P * S = S := by rw [hY, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPi]
  have hSP : S * P = S := by
    have h := congrArg conjTranspose hPS
    rwa [conjTranspose_mul, hSh.eq, hPh.eq] at h
  set R := P - S
  have hRh : R.IsHermitian := hPh.sub hSh
  have hRi : R * R = R := by
    simp only [R, Matrix.sub_mul, Matrix.mul_sub, hPi, hPS, hSP, hSi]; abel
  have hRP : R * P = R := by simp only [R, Matrix.sub_mul, hPi, hSP]
  have hRC : R * C = 0 := by
    rw [← hRP, Matrix.mul_assoc]
    simp only [R, Matrix.sub_mul]
    rw [hSB, ← Matrix.mul_assoc, hPi, sub_self]
  have hbP : (ρ - (b : ℂ) • P).PosSemidef := by
    have hc := ρ.finite_real_spectrum.continuousOn (fun x : ℝ ↦ if b ≤ x then (1 : ℝ) else 0)
    have hPc : P = cfc (fun x : ℝ ↦ if b ≤ x then (1 : ℝ) else 0) ρ := rfl
    rw [← Matrix.le_iff, Complex.coe_smul, hPc, ← cfc_const_mul b _ ρ hc]
    conv_rhs => rw [← cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint]
    refine cfc_mono (fun x hx ↦ ?_) (ρ.finite_real_spectrum.continuousOn _)
      (ρ.finite_real_spectrum.continuousOn _)
    split_ifs with h
    · rwa [mul_one]
    · rw [mul_zero]; exact spectrum_nonneg_of_nonneg hρ.nonneg hx
  -- `b tr R ≤ tr (R ρ R) = ‖(R ⊗ 1) (ψ - φ)‖²`
  have h1 : b * R.trace.re ≤ ‖leftApply R ψ‖ ^ 2 := by
    rw [sq_norm_eq_trace_leftMarginal_re, leftMarginal_leftApply]
    have htr := (hbP.mul_mul_conjTranspose_same R).trace_nonneg
    have hR : R * ((b : ℂ) • P) * Rᴴ = (b : ℂ) • R := by
      rw [Matrix.mul_smul, hRP, Matrix.smul_mul, hRh.eq, hRi]
    rw [Matrix.mul_sub, Matrix.sub_mul, hR, trace_sub, trace_smul] at htr
    have hre := (Complex.nonneg_iff.mp htr).1
    simp only [Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hre
    linarith only [hre]
  have h2 : leftApply R ψ = leftApply R (ψ - φ) := by
    have h3 : leftApply R φ = 0 := by
      change toEuclid (R * C) = 0
      rw [hRC]; ext; rfl
    rw [leftApply_sub_right, h3, sub_zero]
  have h5 : ‖leftApply R ψ‖ ^ 2 ≤ ‖ψ - φ‖ ^ 2 := by
    rw [h2]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_leftApply_le_of_isHermitian_idem hRh hRi _) 2
  have h6 : R.trace.re = P.rank - S.rank := by
    rw [hPh.rank_eq_trace_re_of_idem hPi, hSh.rank_eq_trace_re_of_idem hSi]
    simp only [R, trace_sub, Complex.sub_re]
  have h7 : (S.rank : ℝ) ≤ r := by
    have h8 : S.rank ≤ r := by
      rw [hY]
      exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hφ)
    exact_mod_cast h8
  have h9 := mul_le_mul_of_nonneg_left h7 hb
  rw [h6, mul_sub] at h1
  linarith only [h1, h5, h9]

end Matrix

namespace Entropy

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ}

/-- The one-vector stack `z ⊗ |0⟩` has the same inner products as `z`. -/
private theorem inner_stackVector_one (y z : EuclideanSpace ℂ (∀ v, Fin (n v))) :
    ⟪stackVector (fun _ : Fin 1 ↦ y), stackVector (fun _ : Fin 1 ↦ z)⟫_ℂ = ⟪y, z⟫_ℂ := by
  simp [PiLp.inner_apply, stackVector, Fintype.sum_prod_type]

private theorem norm_stackVector_one (z : EuclideanSpace ℂ (∀ v, Fin (n v))) :
    ‖stackVector (fun _ : Fin 1 ↦ z)‖ = ‖z‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, inner_stackVector_one]

private theorem leftApply_stackVector_one (Q : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ)
    (z : EuclideanSpace ℂ (∀ v, Fin (n v))) :
    leftApply Q (stackVector (fun _ : Fin 1 ↦ z)) =
      stackVector (fun _ : Fin 1 ↦ toEuclideanLin Q z) := by
  ext ⟨a, i⟩
  simp [stackVector, leftApply, toEuclid, Matrix.mul_apply, Matrix.ofLp_toLpLin, mulVec,
    dotProduct]

/-- Adding a one-dimensional environment does not change the Schmidt rank across a cut. -/
private theorem schmidtRank_cutEnvVector_stackVector_one_le (D : Finset V)
    (z : EuclideanSpace ℂ (∀ v, Fin (n v))) :
    schmidtRank (WithLp.ofLp (cutEnvVector D (stackVector (fun _ : Fin 1 ↦ z)))) ≤
      schmidtRank (WithLp.ofLp (ManyBody.cutVector D z)) := by
  have h : schmidtCoeffMatrix (WithLp.ofLp (cutEnvVector D (stackVector (fun _ : Fin 1 ↦ z)))) =
      (schmidtCoeffMatrix (WithLp.ofLp (ManyBody.cutVector D z))).submatrix id Prod.fst := by
    ext x ⟨y, i⟩; rfl
  rw [schmidtRank, schmidtRank, h]
  exact rank_submatrix_le _ _ _

variable {D : ℕ → Finset V} {ξ : ℝ}

/-- The trimming projections of an orthonormal family are orthogonal projections, also on an empty
configuration space. -/
theorem trimProj_isHermitian_and_idem {s : ℕ} (hD : Monotone D) (hξ : 0 < ξ)
    (u : Fin s → EuclideanSpace ℂ (∀ v, Fin (n v))) (m : ℕ) :
    (trimProj D ξ u m).IsHermitian ∧ trimProj D ξ u m * trimProj D ξ u m = trimProj D ξ u m := by
  rcases isEmpty_or_nonempty (∀ v, Fin (n v)) with hσ | ⟨⟨σ₀⟩⟩
  · exact ⟨by ext i; exact isEmptyElim i, by ext i; exact isEmptyElim i⟩
  · exact ⟨(trimProj_props hD hξ σ₀ m).1, (trimProj_props hD hξ σ₀ m).2.1⟩

/-- **The overlap loss of trimming one vector.** Let `x` be the unit vector of an orthonormal basis
of a line, let `P` be the trimming projection of radius `ξ` after `m` cuts, and let `t` have Schmidt
rank at most `r` across each cut. Then `|⟪x - P x, t⟫| ≤ ξ √(m r) ‖t - P t‖`. The bound
`ξ √(m r) ‖t‖` of ALVV, arXiv:1602.08828v2, Lemma `lem:trimming`, lines 666–688, follows from it. -/
theorem norm_inner_sub_trimmed_le (hD : Monotone D) (hξ : 0 < ξ)
    {S : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v)))} (bS : OrthonormalBasis (Fin 1) ℂ S)
    (t : EuclideanSpace ℂ (∀ v, Fin (n v))) {m r : ℕ}
    (ht : ∀ j < m, schmidtRank (WithLp.ofLp (ManyBody.cutVector (D j) t)) ≤ r) :
    let P := toEuclideanLin (trimProj D ξ (fun i ↦ (bS i : EuclideanSpace ℂ (∀ v, Fin (n v)))) m)
    ‖⟪(bS 0 : EuclideanSpace ℂ (∀ v, Fin (n v))) - P (bS 0), t⟫_ℂ‖ ≤
      ξ * √(m * r) * ‖t - P t‖ := by
  intro P
  rcases isEmpty_or_nonempty (∀ v, Fin (n v)) with hσ | ⟨⟨σ₀⟩⟩
  · have h0 (z : EuclideanSpace ℂ (∀ v, Fin (n v))) : z = 0 := by ext a; exact isEmptyElim a
    rw [h0 t]; simp
  set u : Fin 1 → EuclideanSpace ℂ (∀ v, Fin (n v)) := fun i ↦ (bS i : _) with hu
  have hu0 : u = fun _ ↦ u 0 := by funext i; rw [Subsingleton.elim i 0]
  set w := stackVector u
  set τ := stackVector (fun _ : Fin 1 ↦ t)
  have hw1 : ‖w‖ = 1 := by
    change ‖stackVector u‖ = 1
    rw [hu0, norm_stackVector_one]
    exact (Submodule.norm_coe _).trans (bS.norm_eq_one 0)
  have hwS : w ∈ Submodule.prodExt S (Fin 1) := fun i ↦ (bS i).property
  have htel (a : EuclideanSpace ℂ ((∀ v, Fin (n v)) × Fin 1)) : ∀ m,
      a - leftApply (trimProj D ξ u m) a =
        ∑ j ∈ Finset.range m, leftApply (trimDiff D ξ u j) a := by
    intro m
    induction m with
    | zero => simp [trimProj_zero, leftApply_one]
    | succ m ih => rw [Finset.sum_range_succ, ← ih, trimDiff, leftApply_sub]; abel
  have hstack (z : EuclideanSpace ℂ (∀ v, Fin (n v))) :
      stackVector (fun _ : Fin 1 ↦ z) - leftApply (trimProj D ξ u m)
        (stackVector (fun _ : Fin 1 ↦ z)) = stackVector (fun _ : Fin 1 ↦ z - P z) := by
    rw [leftApply_stackVector_one]; rfl
  have hsq : ∑ j ∈ Finset.range m, ‖leftApply (trimDiff D ξ u j) τ‖ ^ 2 ≤ ‖t - P t‖ ^ 2 := by
    -- the removed parts of `t` are those of `(1 - P) t`
    have h1 : ∀ j ∈ Finset.range m, leftApply (trimDiff D ξ u j) τ =
        leftApply (trimDiff D ξ u j) (stackVector (fun _ : Fin 1 ↦ t - P t)) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [← hstack, leftApply_sub_right, leftApply_leftApply, trimDiff, Matrix.sub_mul,
        (trimProj_mul_trimProj_of_le hD hξ σ₀ hj'.le).1,
        (trimProj_mul_trimProj_of_le hD hξ σ₀ (Nat.succ_le_of_lt hj')).1, sub_self,
        leftApply_zero, sub_zero]
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [h1 j hj],
      ← norm_stackVector_one (t - P t)]
    exact sum_norm_leftApply_trimDiff_sq_le hD hξ σ₀ m _
  have hinner : ⟪(bS 0 : EuclideanSpace ℂ (∀ v, Fin (n v))) - P (bS 0), t⟫_ℂ =
      ∑ j ∈ Finset.range m, ⟪leftApply (trimDiff D ξ u j) w, τ⟫_ℂ := by
    rw [← sum_inner, ← htel w m, ← inner_stackVector_one, ← hstack]
    change _ = ⟪stackVector u - leftApply (trimProj D ξ u m) (stackVector u), τ⟫_ℂ
    rw [show stackVector u = stackVector (fun _ : Fin 1 ↦ u 0) from congrArg stackVector hu0]
  rw [hinner]
  calc ‖∑ j ∈ Finset.range m, ⟪leftApply (trimDiff D ξ u j) w, τ⟫_ℂ‖
      ≤ ∑ j ∈ Finset.range m, ξ * √r * ‖w‖ * ‖leftApply (trimDiff D ξ u j) τ‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        exact norm_inner_leftApply_trimDiff_le hD hξ σ₀ bS hwS j
          ((schmidtRank_cutEnvVector_stackVector_one_le (D j) t).trans
            (ht j (Finset.mem_range.mp hj)))
    _ = ξ * √r * ∑ j ∈ Finset.range m, ‖leftApply (trimDiff D ξ u j) τ‖ := by
        rw [Finset.mul_sum, hw1, mul_one]
    _ ≤ ξ * √r * (√m * ‖t - P t‖) := by
        gcongr
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun _ ↦ (1 : ℝ))
          (fun j ↦ ‖leftApply (trimDiff D ξ u j) τ‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one] at hcs
        refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (by positivity) two_ne_zero).mp ?_
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact hcs.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
    _ = ξ * √(m * r) * ‖t - P t‖ := by rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring

/-- **The Schmidt ranks of one trimmed vector.** Let `x` be the unit vector of an orthonormal basis
of a line and let `t` have Schmidt rank at most `r` across the cut `D k`, `k < m`. The vector `P x`
trimmed at the radius `ξ` after `m` cuts has Schmidt rank at most `r + ‖x - t‖² / ξ²` across this
cut. This refines the bound `1 / ξ²` of ALVV, arXiv:1602.08828v2, Lemma `lem:trimming`,
lines 662–663 and 690–692. -/
theorem schmidtRank_cutVector_trimmed_le_add (hD : Monotone D) (hξ : 0 < ξ)
    {S : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v)))} (bS : OrthonormalBasis (Fin 1) ℂ S)
    (t : EuclideanSpace ℂ (∀ v, Fin (n v))) {m k r : ℕ} (hk : k < m)
    (ht : schmidtRank (WithLp.ofLp (ManyBody.cutVector (D k) t)) ≤ r) :
    ξ ^ 2 * schmidtRank (WithLp.ofLp (ManyBody.cutVector (D k)
      (toEuclideanLin (trimProj D ξ (fun i ↦ (bS i : EuclideanSpace ℂ (∀ v, Fin (n v)))) m)
        (bS 0 : EuclideanSpace ℂ (∀ v, Fin (n v)))))) ≤
      ξ ^ 2 * r + ‖(bS 0 : EuclideanSpace ℂ (∀ v, Fin (n v))) - t‖ ^ 2 := by
  rcases isEmpty_or_nonempty (∀ v, Fin (n v)) with hσ | ⟨⟨σ₀⟩⟩
  · have h0 : schmidtRank (WithLp.ofLp (ManyBody.cutVector (D k)
        (toEuclideanLin (trimProj D ξ (fun i ↦ (bS i : EuclideanSpace ℂ (∀ v, Fin (n v)))) m)
          (bS 0 : EuclideanSpace ℂ (∀ v, Fin (n v)))))) = 0 := by
      rw [schmidtRank, show schmidtCoeffMatrix _ = 0 from by
        ext x y; exact isEmptyElim ((ManyBody.cutEquiv (fun v ↦ Fin (n v)) (D k)).symm (x, y))]
      exact Matrix.rank_zero
    rw [h0, Nat.cast_zero, mul_zero]; positivity
  set u : Fin 1 → EuclideanSpace ℂ (∀ v, Fin (n v)) := fun i ↦ (bS i : _)
  have hu0 : u = fun _ ↦ u 0 := by funext i; rw [Subsingleton.elim i 0]
  set Q := trimProj D ξ u m
  set ψ := leftApply (trimProj D ξ u k) (stackVector u)
  set φ := leftApply (trimProj D ξ u k) (stackVector (fun _ : Fin 1 ↦ t))
  have hrank : schmidtRank (WithLp.ofLp (ManyBody.cutVector (D k) (toEuclideanLin Q (u 0)))) ≤
      (trimStep D ξ u k).rank := by
    have h1 := schmidtRank_cutVector_slice_le (D k) (stackVector (fun _ : Fin 1 ↦
      toEuclideanLin Q (u 0))) 0
    refine h1.trans ?_
    have hQ : Q = ManyBody.place (D k) (trimStep D ξ u k) * Q := by
      rw [← (trimProj_props (u := u) hD hξ σ₀ k).2.2.2]
      exact ((trimProj_mul_trimProj_of_le (u := u) hD hξ σ₀ (Nat.succ_le_of_lt hk)).1).symm
    rw [← leftApply_stackVector_one, hQ, ← leftApply_leftApply, cutEnvVector_leftApply_localLift,
      schmidtRank, schmidtCoeffMatrix_ofLp_leftApply]
    exact rank_mul_le_left _ _
  have hφ : schmidtRank (WithLp.ofLp (cutEnvVector (D k) φ)) ≤ r := by
    obtain ⟨K, hK⟩ := ManyBody.exists_eq_place_of_mem_supportedOperators
      ((trimProj_props (u := u) hD hξ σ₀ k).2.2.1)
    change schmidtRank (WithLp.ofLp (cutEnvVector (D k) (leftApply (trimProj D ξ u k) _))) ≤ r
    rw [hK, cutEnvVector_leftApply_localLift]
    exact (schmidtRank_leftApply_le _ _).trans
      ((schmidtRank_cutEnvVector_stackVector_one_le (D k) t).trans ht)
  have hdist : ‖cutEnvVector (D k) ψ - cutEnvVector (D k) φ‖ ≤ ‖u 0 - t‖ := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    change ‖leftApply _ (stackVector u) - leftApply _ _‖ ≤ _
    rw [← leftApply_sub_right, hu0]
    obtain ⟨hh, hi⟩ := trimProj_isHermitian_and_idem hD hξ u k
    refine (norm_leftApply_le_of_isHermitian_idem (hu0 ▸ hh) (hu0 ▸ hi) _).trans_eq ?_
    exact norm_stackVector_one (u 0 - t)
  have hmain := mul_rank_spectralProjectionGE_leftMarginal_le_add (cutEnvVector (D k) ψ)
    (cutEnvVector (D k) φ) (sq_nonneg ξ) hφ
  calc _ ≤ ξ ^ 2 * ((trimStep D ξ u k).rank : ℝ) := by gcongr
    _ ≤ ξ ^ 2 * r + ‖cutEnvVector (D k) ψ - cutEnvVector (D k) φ‖ ^ 2 := hmain
    _ ≤ _ := by gcongr

end Entropy

namespace TNLean.MPS.AreaLaw

/-- **The effect of a relative trimming loss on the excitation ratio.** Let `A` be the overlap of
`x` with the unit vector `Γ` and `‖x‖² ≤ (1 + σ²) A²`. Trimming removes a part of norm `W`,
orthogonal to what remains, and changes the overlap by at most
`s ‖x‖ T + τ W`, where `T` is the norm of the removed part of an approximant within `τ` of `Γ`, and
`A T ≤ W + σ A + τ A`. If `s` and `τ` are at most `c σ` with `c ≤ 1 / 64`, the ratio `σ²` grows by a
factor of at most `1 + 16 c`. Auxiliary to ALVV, arXiv:1602.08828v2, Theorem `t:unique`. -/
theorem excitation_ratio_le_of_relative_loss {A A' X X' W T s τ σ c : ℝ} (hA : 0 < A)
    (hX : 0 ≤ X) (hW : 0 ≤ W) (hT0 : 0 ≤ T) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 64) (hs : s ≤ c * σ) (hτ : τ ≤ c * σ)
    (hratio : X ^ 2 ≤ (1 + σ ^ 2) * A ^ 2) (hX' : X' ^ 2 = X ^ 2 - W ^ 2)
    (hT : A * T ≤ W + σ * A + τ * A) (hA' : A - (s * X * T + τ * W) ≤ A') :
    0 < A' ∧ X' ^ 2 ≤ (1 + (1 + 16 * c) * σ ^ 2) * A' ^ 2 := by
  have hu : 0 ≤ c * σ := mul_nonneg hc0 hσ0
  have hσ2 : σ ^ 2 ≤ 1 := pow_le_one₀ hσ0 hσ1
  have hX1 : X ≤ 3 / 2 * A := by
    refine (pow_le_pow_iff_left₀ hX (by positivity) two_ne_zero).mp (hratio.trans ?_)
    nlinarith only [sq_nonneg A, hσ2]
  have hW1 : W ≤ X := by
    refine (pow_le_pow_iff_left₀ hW hX two_ne_zero).mp ?_
    linarith only [hX', sq_nonneg X']
  have hu1 : c * σ ≤ σ / 64 := by nlinarith only [hc, hσ0]
  -- the loss `Ω` of overlap
  have hΩ : s * X * T + τ * W ≤ c * σ * (5 / 2 * W + 2 * (σ * A)) := by
    have h1 : s * X * T ≤ c * σ * (3 / 2 * (A * T)) := by
      calc s * X * T ≤ c * σ * (3 / 2 * A) * T := by gcongr
        _ = _ := by ring
    have h2 : 3 / 2 * (A * T) ≤ 3 / 2 * W + 2 * (σ * A) := by
      have h3 : τ * A ≤ σ / 64 * A := mul_le_mul_of_nonneg_right (hτ.trans hu1) hA.le
      nlinarith only [hT, h3, mul_nonneg hσ0 hA.le]
    have h4 := mul_le_mul_of_nonneg_left h2 hu
    have h5 := mul_le_mul_of_nonneg_right hτ hW
    linarith only [h1, h4, h5]
  set Ω := c * σ * (5 / 2 * W + 2 * (σ * A))
  have hΩA : Ω ≤ A / 2 := by
    have h1 : 5 / 2 * W + 2 * (σ * A) ≤ 6 * A := by
      linarith only [hW1, hX1, hA, mul_le_mul_of_nonneg_right hσ1 hA.le]
    have h2 : c * σ ≤ 1 / 64 := hu1.trans (by linarith only [hσ1])
    calc Ω ≤ 1 / 64 * (6 * A) := by dsimp only [Ω]; gcongr
      _ ≤ _ := by linarith only [hA]
  have hlow : A - Ω ≤ A' := by linarith only [hA', hΩ]
  refine ⟨by linarith only [hlow, hΩA, hA], ?_⟩
  have h1 : A ^ 2 - 2 * A * Ω ≤ A' ^ 2 := by
    have h2 := pow_le_pow_left₀ (by linarith only [hΩA, hA] : 0 ≤ A - Ω) hlow 2
    linarith only [h2, sq_nonneg Ω, (by ring : (A - Ω) ^ 2 = A ^ 2 - 2 * A * Ω + Ω ^ 2)]
  set ρ' := (1 + 16 * c) * σ ^ 2
  have hρ'0 : 0 ≤ ρ' := by positivity
  have hρ' : ρ' ≤ 5 / 4 := by
    calc ρ' ≤ (1 + 16 * (1 / 64)) * 1 := by dsimp only [ρ']; gcongr
      _ = _ := by norm_num
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hρ'0] : 0 ≤ 1 + ρ')
  refine le_trans ?_ h2
  -- the loss is absorbed by the removed norm and the factor `1 + 16 c`
  have h3 : (1 + ρ') * (2 * A * Ω) ≤ 9 / 2 * (A * Ω) := by
    have h4 : 0 ≤ A * Ω := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right hρ' h4]
  have h5 : 9 / 2 * (A * Ω) ≤ W ^ 2 + 16 * c * σ ^ 2 * A ^ 2 := by
    have h6 : 9 / 2 * (A * Ω) = 2 * (45 / 8 * (c * σ * A)) * W + 9 * (c * σ ^ 2 * A ^ 2) := by
      dsimp only [Ω]; ring
    have h7 := two_mul_le_add_sq (45 / 8 * (c * σ * A)) W
    have h8 : (45 / 8 * (c * σ * A)) ^ 2 ≤ 1 * (c * σ ^ 2 * A ^ 2) := by
      have h9 : (45 / 8 * (c * σ * A)) ^ 2 = 2025 / 64 * c * (c * σ ^ 2 * A ^ 2) := by ring
      rw [h9]
      exact mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity)
    have h10 : 0 ≤ c * σ ^ 2 * A ^ 2 := by positivity
    linarith only [h6, h7, h8, h10]
  rw [hX']
  linarith only [hratio, h3, h5, (by dsimp only [ρ']; ring :
    (1 + ρ') * (A ^ 2 - 2 * A * Ω) =
      (1 + σ ^ 2) * A ^ 2 + 16 * c * σ ^ 2 * A ^ 2 - (1 + ρ') * (2 * A * Ω))]

end TNLean.MPS.AreaLaw
