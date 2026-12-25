/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TNLean.MPS.Symmetry.QuasiLocalFlow.ApproximateProductVectors

/-!
# Families of approximate edge operators and their factor systems

Consider a sequence of unit vectors `φ n`, with small correlations between two commuting algebras
`S₁ n` and `S₂ n`, and unitaries `u g n`, one for each element `g` of a group: in the application
`φ n` is a state on a ring, `u g n` is the symmetry applied on an arc, and the two algebras
consist of the operators near the two ends of the arc. A family of approximate edge operators
consists of uniformly bounded `L g n ∈ S₁ n` and `R g n ∈ S₂ n` with `u g φ ≈ L g R g φ` and
`(u g L h (u g)⁻¹) L g φ ≈ ω g h • L (g * h) φ`, where `≈` means that the distance tends to zero.

The function `ω` is determined up to a coboundary: two families of edge operators for the same
vectors and the same unitaries have cohomologous factor systems. The coefficients relating the
two families for finite `n` depend on `n`; limits along an ultrafilter make them independent of
`n` for all elements of the group at once, without a restriction on the group.

The construction of a class from operators at the end of a half-line is that of Ogata,
arXiv:1810.01045, for split states of the infinite chain. The formulation for sequences of finite
systems with errors is this library's own.

## Main definitions

* `ApproxEq`: two sequences of vectors whose distance tends to zero.
* `IsClusteringFamily`: unit vectors with small correlations between two commuting algebras.
* `IsApproxEdgeFamily`: families of approximate edge operators.

## Main results

* `IsClusteringFamily.exists_approxEq_smul`: approximate edge operators at one end are unique up
  to a nonzero scalar.
* `IsApproxEdgeFamily.factor_mul_eq`: the factor system is a 2-cocycle.
* `IsApproxEdgeFamily.exists_factor_eq`: two families have cohomologous factor systems.

## References

* Ogata, arXiv:1810.01045, Section "On-site group symmetry".
-/

@[expose] public section

open scoped InnerProductSpace Topology
open Filter

variable {ι : Type*} {H : ι → Type*} [∀ n, NormedAddCommGroup (H n)]

/-- Two sequences of vectors whose distance tends to zero along the filter `l`. -/
def ApproxEq (l : Filter ι) (v w : ∀ n, H n) : Prop :=
  Tendsto (fun n ↦ ‖v n - w n‖) l (𝓝 0)

namespace ApproxEq

variable {l : Filter ι} {v w x : ∀ n, H n}

theorem refl (v : ∀ n, H n) : ApproxEq l v v := by
  simp [ApproxEq, tendsto_const_nhds]

theorem of_eq (h : ∀ n, v n = w n) : ApproxEq l v w :=
  funext h ▸ refl v

theorem symm (h : ApproxEq l v w) : ApproxEq l w v := by
  simpa only [ApproxEq, norm_sub_rev] using h

theorem trans (h : ApproxEq l v w) (h' : ApproxEq l w x) : ApproxEq l v x := by
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using h.add h')
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem mono {l' : Filter ι} (hl : l' ≤ l) (h : ApproxEq l v w) : ApproxEq l' v w :=
  Tendsto.mono_left h hl

/-- The norms of approximately equal vectors differ by a sequence tending to zero. -/
theorem eventually_lt_norm (h : ApproxEq l v w) {m m' : ℝ} (hm : m' < m)
    (hv : ∀ᶠ n in l, m ≤ ‖v n‖) : ∀ᶠ n in l, m' < ‖w n‖ := by
  filter_upwards [hv, h.eventually (gt_mem_nhds (sub_pos.mpr hm))] with n h1 h2
  linarith [norm_sub_norm_le (v n) (w n)]

variable [∀ n, InnerProductSpace ℂ (H n)]

theorem smul (c : ℂ) (h : ApproxEq l v w) :
    ApproxEq l (fun n ↦ c • v n) (fun n ↦ c • w n) := by
  simpa [ApproxEq, ← smul_sub, norm_smul] using Tendsto.const_mul ‖c‖ h

/-- Uniformly bounded operators preserve approximate equality. -/
theorem map {T : ∀ n, H n →L[ℂ] H n} {C : ℝ} (hT : ∀ n, ‖T n‖ ≤ C) (h : ApproxEq l v w) :
    ApproxEq l (fun n ↦ T n (v n)) (fun n ↦ T n (w n)) := by
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using Tendsto.const_mul C h)
  rw [← map_sub]
  exact (T n).le_of_opNorm_le (hT n) _

end ApproxEq

variable [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]

/-- A sequence of unit vectors `φ n` whose correlations between two commuting algebras of operators
tend to zero, uniformly for operators of bounded norm. -/
structure IsClusteringFamily (l : Filter ι) (φ : ∀ n, H n)
    (S₁ S₂ : ∀ n, StarSubalgebra ℂ (H n →L[ℂ] H n)) : Prop where
  norm_eq_one : ∀ n, ‖φ n‖ = 1
  commute : ∀ n, ∀ P ∈ S₁ n, ∀ Q ∈ S₂ n, Commute P Q
  clustering : ∃ δ : ι → ℝ, Tendsto δ l (𝓝 0) ∧ (∀ n, 0 ≤ δ n) ∧
    ∀ n, ∀ P ∈ S₁ n, ∀ Q ∈ S₂ n,
      ‖⟪φ n, (P * Q) (φ n)⟫_ℂ - ⟪φ n, P (φ n)⟫_ℂ * ⟪φ n, Q (φ n)⟫_ℂ‖ ≤ δ n * ‖P‖ * ‖Q‖

namespace IsClusteringFamily

variable {l : Filter ι} {φ : ∀ n, H n} {S₁ S₂ : ∀ n, StarSubalgebra ℂ (H n →L[ℂ] H n)}

theorem mono {l' : Filter ι} (hl : l' ≤ l) (h : IsClusteringFamily l φ S₁ S₂) :
    IsClusteringFamily l' φ S₁ S₂ :=
  ⟨h.norm_eq_one, h.commute, let ⟨δ, h1, h2⟩ := h.clustering; ⟨δ, h1.mono_left hl, h2⟩⟩

/-- If bounded edge operators produce approximately a unit vector, neither of the two vectors
obtained from `φ` by one of the edge operators is small. -/
theorem exists_eventually_lt_norm (h : IsClusteringFamily l φ S₁ S₂) {w : ∀ n, H n}
    (hw : ∀ n, ‖w n‖ = 1) {L R : ∀ n, H n →L[ℂ] H n} (hL : ∀ n, L n ∈ S₁ n)
    (hR : ∀ n, R n ∈ S₂ n) {C : ℝ} (hC : 0 < C) (nL : ∀ n, ‖L n‖ ≤ C) (nR : ∀ n, ‖R n‖ ≤ C)
    (hLR : ApproxEq l w fun n ↦ L n (R n (φ n))) :
    ∃ m : ℝ, 0 < m ∧ (∀ᶠ n in l, m < ‖L n (φ n)‖) ∧ ∀ᶠ n in l, m < ‖R n (φ n)‖ := by
  have hhalf := hLR.eventually_lt_norm (by norm_num : (1 / 2 : ℝ) < 1)
    (Eventually.of_forall fun n ↦ (hw n).ge)
  refine ⟨1 / 2 / C, by positivity, ?_, ?_⟩
  · filter_upwards [hhalf] with n hn
    rw [div_lt_iff₀' hC]
    have e : L n (R n (φ n)) = R n (L n (φ n)) :=
      congrArg (· (φ n)) (h.commute n _ (hL n) _ (hR n)).eq
    rw [e] at hn
    exact hn.trans_le ((R n).le_of_opNorm_le (nR n) _)
  · filter_upwards [hhalf] with n hn
    rw [div_lt_iff₀' hC]
    exact hn.trans_le ((L n).le_of_opNorm_le (nL n) _)

/-- The vectors `Q P φ` are not small when neither `P φ` nor `Q φ` is. -/
theorem exists_eventually_lt_norm_mul (h : IsClusteringFamily l φ S₁ S₂)
    {P Q : ∀ n, H n →L[ℂ] H n} (hP : ∀ n, P n ∈ S₁ n) (hQ : ∀ n, Q n ∈ S₂ n) {C : ℝ}
    (nP : ∀ n, ‖P n‖ ≤ C) (nQ : ∀ n, ‖Q n‖ ≤ C) {m m' : ℝ} (hm : 0 < m) (hm' : 0 < m')
    (h₁ : ∀ᶠ n in l, m < ‖P n (φ n)‖) (h₂ : ∀ᶠ n in l, m' < ‖Q n (φ n)‖) :
    ∃ m'' : ℝ, 0 < m'' ∧ ∀ᶠ n in l, m'' < ‖Q n (P n (φ n))‖ := by
  obtain ⟨δ, hδ, hδ0, hcl⟩ := h.clustering
  have hsmall : ∀ᶠ n in l, δ n * C ^ 4 < (m * m') ^ 2 / 2 := by
    have : Tendsto (fun n ↦ δ n * C ^ 4) l (𝓝 0) := by simpa using hδ.mul_const (C ^ 4)
    exact this.eventually (gt_mem_nhds (by positivity))
  refine ⟨m * m' / 2, by positivity, ?_⟩
  filter_upwards [h₁, h₂, hsmall] with n h1 h2 h3
  have hC : 0 ≤ C := (norm_nonneg _).trans (nP n)
  have key := norm_inner_mul_apply_sub_le_of_clustering (h.commute n) (hcl n) (hδ0 n)
    (hP n) (hP n) (hQ n) (hQ n)
  have key' : δ n * (‖P n‖ * ‖P n‖) * (‖Q n‖ * ‖Q n‖) ≤ δ n * C ^ 4 := by
    calc _ ≤ δ n * (C * C) * (C * C) := by
          have := hδ0 n
          gcongr <;> first | exact nP n | exact nQ n
      _ = δ n * C ^ 4 := by ring
  have e : P n (Q n (φ n)) = Q n (P n (φ n)) :=
    congrArg (· (φ n)) (h.commute n _ (hP n) _ (hQ n)).eq
  simp only [e, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at key
  have key2 : ‖((‖Q n (P n (φ n))‖ ^ 2 - ‖P n (φ n)‖ ^ 2 * ‖Q n (φ n)‖ ^ 2 : ℝ) : ℂ)‖ ≤
      δ n * C ^ 4 := by push_cast; exact key.trans key'
  rw [Complex.norm_real, Real.norm_eq_abs] at key2
  have h4 : (m * m') ^ 2 ≤ ‖P n (φ n)‖ ^ 2 * ‖Q n (φ n)‖ ^ 2 := by
    rw [mul_pow]; gcongr
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  nlinarith [neg_le_of_abs_le key2, sq_nonneg (m * m'), mul_pos hm hm']

/-- **Uniqueness of approximate edge operators.** If `L R φ` and `L' R' φ` are both approximately
equal to the same unit vectors, then `L' φ` is approximately a nonzero multiple of `L φ`. The
multiple does not depend on `n`, since the limits are taken along an ultrafilter. -/
theorem exists_approxEq_smul {𝒰 : Ultrafilter ι} (h : IsClusteringFamily (𝒰 : Filter ι) φ S₁ S₂)
    {w : ∀ n, H n} (hw : ∀ n, ‖w n‖ = 1) {L R L' R' : ∀ n, H n →L[ℂ] H n}
    (hL : ∀ n, L n ∈ S₁ n) (hR : ∀ n, R n ∈ S₂ n) (hL' : ∀ n, L' n ∈ S₁ n)
    (hR' : ∀ n, R' n ∈ S₂ n) {C : ℝ} (hC : 1 ≤ C) (nL : ∀ n, ‖L n‖ ≤ C) (nR : ∀ n, ‖R n‖ ≤ C)
    (nL' : ∀ n, ‖L' n‖ ≤ C) (nR' : ∀ n, ‖R' n‖ ≤ C)
    (hLR : ApproxEq (𝒰 : Filter ι) w fun n ↦ L n (R n (φ n)))
    (hLR' : ApproxEq (𝒰 : Filter ι) w fun n ↦ L' n (R' n (φ n))) :
    ∃ c : ℂ, c ≠ 0 ∧
      ApproxEq (𝒰 : Filter ι) (fun n ↦ L' n (φ n)) (fun n ↦ c • L n (φ n)) := by
  have hC0 : 0 < C := one_pos.trans_le hC
  obtain ⟨m, hm, hmL, hmR⟩ := h.exists_eventually_lt_norm hw hL hR hC0 nL nR hLR
  obtain ⟨m', hm', hmL', hmR'⟩ := h.exists_eventually_lt_norm hw hL' hR' hC0 nL' nR' hLR'
  obtain ⟨δ, hδ, hδ0, hcl⟩ := h.clustering
  have hφ : ∀ {T : ∀ n, H n →L[ℂ] H n}, (∀ n, ‖T n‖ ≤ C) → ∀ n, ‖T n (φ n)‖ ≤ C :=
    fun hT n ↦ ((_ : H n →L[ℂ] H n).le_of_opNorm_le (hT n) _).trans_eq
      (by rw [h.norm_eq_one, mul_one])
  set c : ι → ℂ := fun n ↦ ⟪L n (φ n), L' n (φ n)⟫_ℂ / (‖L n (φ n)‖ : ℂ) ^ 2 with hc
  -- the error of the clustering together with the distance of the two vectors
  set η : ι → ℝ := fun n ↦ δ n + ‖L n (R n (φ n)) - L' n (R' n (φ n))‖ with hη
  have hη0 : ∀ n, 0 ≤ η n := fun n ↦ add_nonneg (hδ0 n) (norm_nonneg _)
  have hηt : Tendsto η 𝒰 (𝓝 0) := by simpa using hδ.add (hLR.symm.trans hLR')
  have hbound : ∀ n, ‖L n (φ n)‖ ^ 2 * ‖R n (φ n)‖ ^ 2 * ‖R' n (φ n)‖ ^ 2 *
      ‖L' n (φ n) - c n • L n (φ n)‖ ^ 2 ≤
        4 * C ^ 8 * η n + (C ^ 4 + 1) * C ^ 8 * η n ^ 2 := fun n ↦ by
    refine norm_sub_smul_apply_sq_mul_le_of_clustering (h.norm_eq_one n) (h.commute n) (hη0 n)
      (fun P hP Q hQ ↦ (hcl n P hP Q hQ).trans ?_) (hL n) (hL' n) (hR n) (hR' n) (nL n) (nL' n)
      (nR n) (nR' n) ?_
    · gcongr
      exact le_add_of_nonneg_right (norm_nonneg _)
    · exact (le_add_of_nonneg_left (hδ0 n)).trans
        (le_mul_of_one_le_right (hη0 n) (one_le_pow₀ hC))
  have happrox : Tendsto (fun n ↦ ‖L' n (φ n) - c n • L n (φ n)‖) 𝒰 (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ (4 * C ^ 8 * η n + (C ^ 4 + 1) * C ^ 8 * η n ^ 2) /
        (m ^ 2 * m ^ 2 * m' ^ 2)) 𝒰 (𝓝 0) := by
      simpa using ((hηt.const_mul (4 * C ^ 8)).add
        ((hηt.pow 2).const_mul ((C ^ 4 + 1) * C ^ 8))).div_const (m ^ 2 * m ^ 2 * m' ^ 2)
    have h1 : Tendsto (fun n ↦ ‖L' n (φ n) - c n • L n (φ n)‖ ^ 2) 𝒰 (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h0
      filter_upwards [hmL, hmR, hmR'] with n a1 a2 a3
      rw [le_div_iff₀ (by positivity), mul_comm]
      refine le_trans ?_ (hbound n)
      gcongr
    simpa using h1.sqrt
  -- the coefficients are bounded, so they converge along the ultrafilter
  have hcb : ∀ᶠ n in (𝒰 : Filter ι), c n ∈ Metric.closedBall (0 : ℂ) (C * C / m ^ 2) := by
    filter_upwards [hmL] with n hn
    rw [mem_closedBall_zero_iff, hc, norm_div, norm_pow, Complex.norm_real, norm_norm]
    gcongr
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hφ nL n) (hφ nL' n) (norm_nonneg _) hC0.le)
  obtain ⟨c₀, -, hc₀⟩ := (isCompact_closedBall (0 : ℂ) (C * C / m ^ 2)).ultrafilter_le_nhds
    (𝒰.map c) (le_principal_iff.mpr hcb)
  have hlim : Tendsto c 𝒰 (𝓝 c₀) := hc₀
  have hfin : ApproxEq (𝒰 : Filter ι) (fun n ↦ L' n (φ n)) (fun n ↦ c₀ • L n (φ n)) := by
    refine ApproxEq.trans happrox ?_
    have h2 : Tendsto (fun n ↦ ‖c n - c₀‖ * C) 𝒰 (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hlim).mul_const C
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h2
    rw [← sub_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hφ nL n) (norm_nonneg _)
  refine ⟨c₀, ?_, hfin⟩
  rintro rfl
  have h3 := hfin.eventually_lt_norm (half_lt_self hm') (hmL'.mono fun _ ↦ le_of_lt)
  obtain ⟨n, hn⟩ := h3.exists
  simp only [zero_smul, norm_zero] at hn
  linarith

end IsClusteringFamily

variable {G : Type*}

/-- **Approximate edge operators.** The sequences `L g` and `R g` are uniformly bounded, belong to
the algebras `S₁` and `S₂`, reproduce the action of `u g` on the vectors `φ`, and multiply with the
factor system `ω`, all up to errors tending to zero. -/
structure IsApproxEdgeFamily [Mul G] (l : Filter ι) (φ : ∀ n, H n)
    (S₁ S₂ : ∀ n, StarSubalgebra ℂ (H n →L[ℂ] H n)) (u : G → ∀ n, H n →L[ℂ] H n)
    (ω : G → G → ℂ) (L R : G → ∀ n, H n →L[ℂ] H n) : Prop where
  left_mem : ∀ g n, L g n ∈ S₁ n
  right_mem : ∀ g n, R g n ∈ S₂ n
  norm_left_le : ∀ g, ∃ C, ∀ n, ‖L g n‖ ≤ C
  norm_right_le : ∀ g, ∃ C, ∀ n, ‖R g n‖ ≤ C
  apply_approxEq : ∀ g, ApproxEq l (fun n ↦ u g n (φ n)) fun n ↦ L g n (R g n (φ n))
  mul_approxEq : ∀ g h, ApproxEq l (fun n ↦ (u g n * L h n * star (u g n)) (L g n (φ n)))
    fun n ↦ ω g h • L (g * h) n (φ n)

namespace IsApproxEdgeFamily

variable [Mul G] {l : Filter ι} {φ : ∀ n, H n} {S₁ S₂ : ∀ n, StarSubalgebra ℂ (H n →L[ℂ] H n)}
  {u : G → ∀ n, H n →L[ℂ] H n} {ω ω' : G → G → ℂ} {L R L' R' : G → ∀ n, H n →L[ℂ] H n}

theorem mono {l' : Filter ι} (hl : l' ≤ l) (h : IsApproxEdgeFamily l φ S₁ S₂ u ω L R) :
    IsApproxEdgeFamily l' φ S₁ S₂ u ω L R where
  __ := h
  apply_approxEq g := (h.apply_approxEq g).mono hl
  mul_approxEq g g' := (h.mul_approxEq g g').mono hl

/-- Conjugation by the symmetry of an operator `T` of the first algebra, applied to `L g R g φ`. -/
private theorem apply_conj_approxEq (hφ : IsClusteringFamily l φ S₁ S₂)
    (hu : ∀ g n, u g n ∈ unitary (H n →L[ℂ] H n))
    (huS : ∀ g n, ∀ P ∈ S₁ n, u g n * P * star (u g n) ∈ S₁ n)
    (h : IsApproxEdgeFamily l φ S₁ S₂ u ω L R) {T : ∀ n, H n →L[ℂ] H n} (hT : ∀ n, T n ∈ S₁ n)
    {C : ℝ} (nT : ∀ n, ‖T n‖ ≤ C) (g : G) :
    ApproxEq l (fun n ↦ u g n (T n (φ n)))
      fun n ↦ R g n ((u g n * T n * star (u g n)) (L g n (φ n))) := by
  have hnu : ∀ {v : ∀ n, H n →L[ℂ] H n}, (∀ n, v n ∈ unitary (H n →L[ℂ] H n)) → ∀ n, ‖v n‖ ≤ 1 :=
    fun hv n ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [ContinuousLinearMap.norm_map_of_mem_unitary (hv n), one_mul]
  have nconj : ∀ n, ‖u g n * T n * star (u g n)‖ ≤ C := fun n ↦ by
    have hC : 0 ≤ C := (norm_nonneg _).trans (nT n)
    calc _ ≤ ‖u g n‖ * ‖T n‖ * ‖star (u g n)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * C * 1 := mul_le_mul (mul_le_mul (hnu (hu g) n) (nT n) (norm_nonneg _) zero_le_one)
          (hnu (fun n ↦ Unitary.star_mem (hu g n)) n) (norm_nonneg _) (by linarith)
      _ = C := by ring
  refine ((ApproxEq.of_eq fun n ↦ ?_).trans ((h.apply_approxEq g).map nconj)).trans
    (ApproxEq.of_eq fun n ↦ ?_)
  · have := congrArg (fun S : H n →L[ℂ] H n ↦ u g n (T n (S (φ n))))
      (Unitary.mem_iff.mp (hu g n)).1
    simpa using this.symm
  · have := hφ.commute n _ (mul_mem (huS g n _ (hT n)) (h.left_mem g n)) _ (h.right_mem g n)
    simpa only [mul_apply_eq_comp] using congrArg (· (φ n)) this.eq

/-- The vectors `R g L k φ` do not tend to zero. -/
private theorem eq_of_smul_approxEq [l.NeBot] (hφ : IsClusteringFamily l φ S₁ S₂)
    (hu : ∀ g n, u g n ∈ unitary (H n →L[ℂ] H n)) (h : IsApproxEdgeFamily l φ S₁ S₂ u ω L R)
    (g k : G) {x y : ℂ} (hxy : ApproxEq l (fun n ↦ x • R g n (L k n (φ n)))
      fun n ↦ y • R g n (L k n (φ n))) : x = y := by
  have bound : ∀ g, ∃ C : ℝ, 0 < C ∧ (∀ n, ‖L g n‖ ≤ C) ∧ ∀ n, ‖R g n‖ ≤ C := fun g ↦ by
    obtain ⟨C, hC⟩ := h.norm_left_le g
    obtain ⟨C', hC'⟩ := h.norm_right_le g
    refine ⟨max 1 (max C C'), lt_max_of_lt_left one_pos, fun n ↦ (hC n).trans ?_,
      fun n ↦ (hC' n).trans ?_⟩ <;> simp
  have hw : ∀ g n, ‖u g n (φ n)‖ = 1 := fun g n ↦
    (ContinuousLinearMap.norm_map_of_mem_unitary (hu g n) _).trans (hφ.norm_eq_one n)
  obtain ⟨C, hC, hL, hR⟩ := bound g
  obtain ⟨C', hC', hL', hR'⟩ := bound k
  obtain ⟨m, hm, -, hmR⟩ := hφ.exists_eventually_lt_norm (hw g) (h.left_mem g) (h.right_mem g)
    hC hL hR (h.apply_approxEq g)
  obtain ⟨m', hm', hmL, -⟩ := hφ.exists_eventually_lt_norm (hw k) (h.left_mem k) (h.right_mem k)
    hC' hL' hR' (h.apply_approxEq k)
  obtain ⟨m'', hm'', hlow⟩ := hφ.exists_eventually_lt_norm_mul (h.left_mem k)
    (h.right_mem g) (C := max C' C) (fun n ↦ (hL' n).trans (le_max_left _ _))
    (fun n ↦ (hR n).trans (le_max_right _ _)) hm' hm hmL hmR
  by_contra hne
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, h1, h2⟩ := (hlow.and (hxy.eventually (gt_mem_nhds (mul_pos hpos hm'')))).exists
  rw [← sub_smul, norm_smul] at h2
  exact absurd h2 (not_lt.mpr (mul_le_mul_of_nonneg_left h1.le (norm_nonneg _)))

/-- **The factor system of approximate edge operators is unique up to a coboundary.** -/
theorem exists_factor_eq [l.NeBot] (hφ : IsClusteringFamily l φ S₁ S₂)
    (hu : ∀ g n, u g n ∈ unitary (H n →L[ℂ] H n))
    (huS : ∀ g n, ∀ P ∈ S₁ n, u g n * P * star (u g n) ∈ S₁ n)
    (h : IsApproxEdgeFamily l φ S₁ S₂ u ω L R)
    (h' : IsApproxEdgeFamily l φ S₁ S₂ u ω' L' R') :
    ∃ c : G → ℂ, (∀ g, c g ≠ 0) ∧ ∀ g g', c g * c g' * ω g g' = ω' g g' * c (g * g') := by
  set 𝒰 := Ultrafilter.of l
  have hl : (𝒰 : Filter ι) ≤ l := Ultrafilter.of_le l
  replace hφ := hφ.mono hl
  replace h := h.mono hl
  replace h' := h'.mono hl
  choose CL hCL using h.norm_left_le
  choose CR hCR using h.norm_right_le
  choose CL' hCL' using h'.norm_left_le
  choose CR' hCR' using h'.norm_right_le
  have hiso : ∀ g n (v : H n), ‖u g n v‖ = ‖v‖ := fun g n v ↦
    ContinuousLinearMap.norm_map_of_mem_unitary (hu g n) v
  have hnu : ∀ g n, ‖u g n‖ ≤ 1 := fun g n ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by rw [hiso, one_mul]
  have hw : ∀ g n, ‖u g n (φ n)‖ = 1 := fun g n ↦ (hiso g n _).trans (hφ.norm_eq_one n)
  -- the edge operators of the two families are proportional on `φ`
  choose c hc0 hc using fun g ↦ hφ.exists_approxEq_smul (hw g) (h.left_mem g) (h.right_mem g)
    (h'.left_mem g) (h'.right_mem g)
    (C := max 1 (max (max (CL g) (CR g)) (max (CL' g) (CR' g)))) (le_max_left _ _)
    (fun n ↦ (hCL g n).trans (by simp)) (fun n ↦ (hCR g n).trans (by simp))
    (fun n ↦ (hCL' g n).trans (by simp)) (fun n ↦ (hCR' g n).trans (by simp))
    (h.apply_approxEq g) (h'.apply_approxEq g)
  refine ⟨c, hc0, fun g k ↦ h.eq_of_smul_approxEq hφ hu g (g * k) ?_⟩
  -- the vectors `P' L R φ` and `c k • P L R φ`, for the conjugates `P`, `P'` by the symmetry `g`
  have s1 := (h.apply_conj_approxEq hφ hu huS (h'.left_mem k) (hCL' k) g).symm.trans
    ((hc k).map (hnu g))
  have s2 := (h.apply_conj_approxEq hφ hu huS (h.left_mem k) (hCL k) g).trans
    ((h.mul_approxEq g k).map (hCR g))
  have nconj : ∀ n, ‖u g n * L' k n * star (u g n)‖ ≤ CL' k := fun n ↦ by
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (hu g n)),
      CStarRing.norm_mem_unitary_mul _ (hu g n)]
    exact hCL' k n
  have s3 := (((hc g).map nconj).symm.trans
    ((h'.mul_approxEq g k).trans ((hc (g * k)).smul (ω' g k)))).map (hCR g)
  simp only [map_smul, smul_smul] at s1 s2 s3
  refine ApproxEq.trans ?_ s3
  have s4 := (s1.trans (s2.smul (c k))).smul (c g)
  simp only [smul_smul, ← mul_assoc] at s4
  exact s4.symm

end IsApproxEdgeFamily

/-- **The factor system of approximate edge operators is a 2-cocycle.** -/
theorem IsApproxEdgeFamily.factor_mul_eq [Semigroup G] {l : Filter ι} [l.NeBot] {φ : ∀ n, H n}
    {S₁ S₂ : ∀ n, StarSubalgebra ℂ (H n →L[ℂ] H n)} {u : G → ∀ n, H n →L[ℂ] H n} {ω : G → G → ℂ}
    {L R : G → ∀ n, H n →L[ℂ] H n} (hφ : IsClusteringFamily l φ S₁ S₂)
    (hu : ∀ g n, u g n ∈ unitary (H n →L[ℂ] H n)) (hmul : ∀ g h n, u (g * h) n = u g n * u h n)
    (huS : ∀ g n, ∀ P ∈ S₁ n, u g n * P * star (u g n) ∈ S₁ n)
    (h : IsApproxEdgeFamily l φ S₁ S₂ u ω L R) (g k j : G) :
    ω (g * k) j * ω g k = ω k j * ω g (k * j) := by
  obtain ⟨Cg, hCg⟩ := h.norm_right_le g
  obtain ⟨Ck, hCk⟩ := h.norm_left_le k
  obtain ⟨Cj, hCj⟩ := h.norm_left_le j
  obtain ⟨Ckj, hCkj⟩ := h.norm_left_le (k * j)
  have hnu : ∀ g n, ‖u g n‖ ≤ 1 := fun g n ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [ContinuousLinearMap.norm_map_of_mem_unitary (hu g n), one_mul]
  have nconj : ∀ i n, ‖u i n * L j n * star (u i n)‖ ≤ Cj := fun i n ↦ by
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (hu i n)),
      CStarRing.norm_mem_unitary_mul _ (hu i n)]
    exact hCj n
  -- the operator `T = (u k) L j (u k)⁻¹ L k` acts on `φ` as `ω k j L (k j)`
  set T : ∀ n, H n →L[ℂ] H n := fun n ↦ u k n * L j n * star (u k n) * L k n
  have hT : ∀ n, T n ∈ S₁ n := fun n ↦ mul_mem (huS k n _ (h.left_mem j n)) (h.left_mem k n)
  have nT : ∀ n, ‖T n‖ ≤ Cj * Ck := fun n ↦ (norm_mul_le _ _).trans
    (mul_le_mul (nconj k n) (hCk n) (norm_nonneg _) ((norm_nonneg _).trans (nconj k n)))
  refine h.eq_of_smul_approxEq hφ hu g (g * k * j) ?_
  have s1 := (h.apply_conj_approxEq hφ hu huS hT nT g).symm.trans ((h.mul_approxEq k j).map (hnu g))
  have s2 := (h.apply_conj_approxEq hφ hu huS (h.left_mem (k * j)) hCkj g).trans
    ((h.mul_approxEq g (k * j)).map (hCg))
  have s3 := (((h.mul_approxEq g k).map (nconj (g * k))).trans
    (by simpa only [map_smul] using (h.mul_approxEq (g * k) j).smul (ω g k))).map hCg
  have e : ∀ n, (u g n * T n * star (u g n)) (L g n (φ n)) =
      (u (g * k) n * L j n * star (u (g * k) n))
        ((u g n * L k n * star (u g n)) (L g n (φ n))) := fun n ↦ by
    have e1 : u g n * T n * star (u g n) = u (g * k) n * L j n * star (u (g * k) n) *
        (u g n * L k n * star (u g n)) := by
      have := (Unitary.mem_iff.mp (hu g n)).1
      calc _ = u g n * u k n * L j n * star (u k n) * 1 * L k n * star (u g n) := by
            simp only [T]; noncomm_ring
        _ = _ := by rw [← this, hmul, star_mul]; noncomm_ring
    rw [e1]
    rfl
  simp only [map_smul, smul_smul, e] at s1 s2 s3
  rw [mul_assoc g k j] at s3 ⊢
  have s4 := s1.trans (s2.smul (ω k j))
  simp only [smul_smul] at s4
  rw [mul_comm (ω (g * k) j)]
  exact s3.symm.trans s4
