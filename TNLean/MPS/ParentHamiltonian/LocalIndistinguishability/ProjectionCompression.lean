/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Projection.MatrixStarProjection
public import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
public import QICLean.ManyBody.Hamiltonian.KernelGap
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
public import QICLean.Spectral.Projection.KernelCompletion

/-!
# Compressions to a projection and kernel projections of placed matrices

Two facts of finite-dimensional linear algebra used for the ground spaces of regions.

* If the compression \(P O P\) of an operator to an orthogonal projection \(P\) is within
  \(ε\) of some multiple of \(P\), it is within \(2ε\) of the multiple with coefficient
  \(\operatorname{Tr}(PO)/\operatorname{Tr}P\).
* The kernel projection of a Hermitian matrix is the matrix of the orthogonal projection onto its
  kernel. It commutes with the placement of a matrix on a set of sites, and a spectral gap above
  the kernel is an operator inequality.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Definitions `defn:local_gs`, `def:local_tqo` and
  `def:local_gap`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Submodule

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Equal subspaces have equal projection matrices. -/
theorem starProjectionMatrix_congr {W W' : Submodule ℂ (EuclideanSpace ℂ n)} (h : W = W') :
    W.starProjectionMatrix = W'.starProjectionMatrix := by
  subst h
  rfl

/-- The continuous operator of the matrix of an orthogonal projection is that projection. -/
theorem toEuclideanCLM_starProjectionMatrix (W : Submodule ℂ (EuclideanSpace ℂ n)) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) W.starProjectionMatrix = W.starProjection :=
  ContinuousLinearMap.coe_injective (toEuclideanLin_starProjectionMatrix W)

end Submodule

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace of a compression is at most its norm times the trace of the projection. -/
theorem norm_trace_compression_le {P : Matrix n n ℂ} (hP : IsStarProjection P)
    {X : Matrix n n ℂ} (hX : P * X = X) : ‖X.trace‖ ≤ ‖X‖ * P.trace.re := by
  have h := norm_trace_mul_le_l2_opNorm_mul_traceNorm P X
  rwa [hX, traceNorm_eq_re_trace_of_posSemidef (nonneg_iff_posSemidef.mp hP.nonneg)] at h

/-- **The trace coefficient of a compression.** If \(\|POP-cP\|\leε\) for an orthogonal
projection \(P\) and some scalar \(c\), then
\(\|POP-(\operatorname{Tr}(PO)/\operatorname{Tr}P)P\|\le2ε\). This is the normalization of
arXiv:1109.1588, Definition `def:local_tqo`. -/
theorem norm_compression_sub_trace_div_smul_le {P : Matrix n n ℂ} (hP : IsStarProjection P)
    (O : Matrix n n ℂ) {c : ℂ} {ε : ℝ} (h : ‖P * O * P - c • P‖ ≤ ε) :
    ‖P * O * P - ((P * O).trace / P.trace) • P‖ ≤ 2 * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans h
  rcases eq_or_ne P 0 with rfl | hP0
  · simpa using hε
  have hpos : P.PosSemidef := nonneg_iff_posSemidef.mp hP.nonneg
  have htr : P.trace ≠ 0 := fun h0 ↦ hP0 (hpos.trace_eq_zero_iff.mp h0)
  have hre : (P.trace.re : ℂ) = P.trace :=
    (Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.mp hpos.trace_nonneg).2))
  have hre0 : 0 < P.trace.re := lt_of_le_of_ne (Complex.nonneg_iff.mp hpos.trace_nonneg).1
    fun h0 ↦ htr (by rw [← hre, ← h0, Complex.ofReal_zero])
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hX : P * (P * O * P - c • P) = P * O * P - c • P := by
    rw [Matrix.mul_sub, Matrix.mul_smul, hPP, Matrix.mul_assoc P O P, ← Matrix.mul_assoc P P, hPP]
  have hbound := (norm_trace_compression_le hP hX).trans
    (mul_le_mul_of_nonneg_right h hre0.le)
  have htrace : (P * O * P - c • P).trace = ((P * O).trace / P.trace - c) * P.trace := by
    rw [trace_sub, trace_smul, trace_mul_comm (P * O) P, ← Matrix.mul_assoc, hPP, smul_eq_mul]
    field_simp
  rw [htrace, norm_mul, ← hre, Complex.norm_real, Real.norm_of_nonneg hre0.le, hre] at hbound
  have hc := le_of_mul_le_mul_right hbound hre0
  calc ‖P * O * P - ((P * O).trace / P.trace) • P‖
      = ‖(P * O * P - c • P) - ((P * O).trace / P.trace - c) • P‖ := by
        congr 1
        rw [sub_smul]
        abel
    _ ≤ ‖P * O * P - c • P‖ + ‖((P * O).trace / P.trace - c) • P‖ := norm_sub_le _ _
    _ ≤ ε + ε * 1 := by
        rw [norm_smul]
        exact add_le_add h (mul_le_mul hc hP.norm_le (norm_nonneg _) hε)
    _ = 2 * ε := by ring

/-- The compression of any operator is within twice its norm of its normalized trace part. -/
theorem norm_compression_sub_trace_div_smul_le_two_mul_norm {P : Matrix n n ℂ}
    (hP : IsStarProjection P) (O : Matrix n n ℂ) :
    ‖P * O * P - ((P * O).trace / P.trace) • P‖ ≤ 2 * ‖O‖ := by
  refine norm_compression_sub_trace_div_smul_le hP O (c := 0) ?_
  rw [zero_smul, sub_zero]
  calc ‖P * O * P‖ ≤ ‖P‖ * ‖O‖ * ‖P‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖O‖ * 1 := by
        have := hP.norm_le
        gcongr
    _ = ‖O‖ := by ring

/-! ### Kernel projections -/

/-- The kernel projection vanishes on the right under a Hermitian matrix. -/
theorem mul_kernelProjection_eq_zero {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H * kernelProjection H = 0 := by
  have h := congrArg conjTranspose (kernelProjection_mul_self hH)
  rwa [conjTranspose_mul, hH.eq, (kernelProjection_isHermitian H).eq, conjTranspose_zero] at h

/-- The complement of the kernel projection factors through the matrix. -/
theorem exists_one_sub_kernelProjection_eq_mul {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∃ G : Matrix n n ℂ, 1 - kernelProjection H = G * H := by
  have hfin : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ H) := fun f ↦
    (finite_real_spectrum (A := H)).continuousOn f
  refine ⟨cfc (fun t : ℝ ↦ t⁻¹) H, ?_⟩
  conv_rhs => arg 2; rw [← cfc_id' ℝ H (ha := hH.isSelfAdjoint)]
  rw [← cfc_mul (fun t : ℝ ↦ t⁻¹) (fun t : ℝ ↦ t) H (hfin _) (hfin _), kernelProjection,
    ← cfc_one ℝ H (ha := hH.isSelfAdjoint), ← cfc_sub _ _ H (hfin _) (hfin _)]
  refine cfc_congr fun t _ ↦ ?_
  by_cases ht : t = 0 <;> simp [ht]

/-- A Hermitian matrix \(K\) with \(HK=0\) and \(1-K=GH\) for some \(G\) is the kernel projection
of the Hermitian matrix \(H\). -/
theorem eq_kernelProjection_of_mul_eq_zero {H K : Matrix n n ℂ} (hH : H.IsHermitian)
    (hK : K.IsHermitian) (hHK : H * K = 0) {G : Matrix n n ℂ} (hG : 1 - K = G * H) :
    K = kernelProjection H := by
  obtain ⟨G', hG'⟩ := exists_one_sub_kernelProjection_eq_mul hH
  have h1 : K * kernelProjection H = kernelProjection H := by
    have h : (1 - K) * kernelProjection H = 0 := by
      rw [hG, Matrix.mul_assoc, mul_kernelProjection_eq_zero hH, Matrix.mul_zero]
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h.symm
  have h2 : kernelProjection H * K = K := by
    have h : (1 - kernelProjection H) * K = 0 := by
      rw [hG', Matrix.mul_assoc, hHK, Matrix.mul_zero]
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h.symm
  have h3 := congrArg conjTranspose h2
  rw [conjTranspose_mul, hK.eq, (kernelProjection_isHermitian H).eq] at h3
  exact h3.symm.trans h1

/-- The kernel projection is an orthogonal projection. -/
theorem isStarProjection_kernelProjection_self (H : Matrix n n ℂ) :
    IsStarProjection (kernelProjection H) :=
  ⟨kernelProjection_mul_kernelProjection H, (kernelProjection_isHermitian H).isSelfAdjoint⟩

/-- The kernel projection fixes every vector of the kernel. -/
theorem kernelProjection_mulVec_eq_self_of_mulVec_eq_zero {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {v : n → ℂ} (hv : H *ᵥ v = 0) : kernelProjection H *ᵥ v = v := by
  obtain ⟨G, hG⟩ := exists_one_sub_kernelProjection_eq_mul hH
  have h := congrArg (· *ᵥ v) hG
  simp only [sub_mulVec, one_mulVec, ← mulVec_mulVec, hv, mulVec_zero, sub_eq_zero] at h
  exact h.symm

/-- **The kernel projection as an orthogonal projection of vectors.** For a Hermitian matrix it is
the matrix of the orthogonal projection onto the kernel. -/
theorem kernelProjection_eq_starProjectionMatrix_ker {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    kernelProjection H = (LinearMap.ker (toEuclideanLin H)).starProjectionMatrix := by
  apply toEuclideanLin.injective
  rw [Submodule.toEuclideanLin_starProjectionMatrix]
  ext1 v
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := LinearMap.ker
    (toEuclideanLin H)) ?_ fun w hw ↦ ?_).symm
  · rw [LinearMap.mem_ker, toLpLin_apply, toLpLin_apply, WithLp.ofLp_toLp, mulVec_mulVec,
      mul_kernelProjection_eq_zero hH, zero_mulVec, WithLp.toLp_zero]
  · have hw' : H *ᵥ WithLp.ofLp w = 0 := by
      rwa [LinearMap.mem_ker, toLpLin_apply, WithLp.toLp_eq_zero] at hw
    have hfix : toEuclideanLin (kernelProjection H) w = w := by
      rw [toLpLin_apply, kernelProjection_mulVec_eq_self_of_mulVec_eq_zero hH hw']
    have hsymm := (isSymmetric_toEuclideanLin_iff.mpr (kernelProjection_isHermitian H)) v w
    rw [inner_sub_left, hsymm, hfix, sub_self]

/-- The kernel projection of the zero matrix is the identity. -/
theorem kernelProjection_zero : kernelProjection (0 : Matrix n n ℂ) = 1 :=
  (eq_kernelProjection_of_mul_eq_zero isHermitian_zero isHermitian_one (zero_mul _)
    (G := 0) (by simp)).symm

/-- **A gap above the kernel as an operator inequality.** If every eigenvalue of a positive
semidefinite matrix \(H\) is \(0\) or at least \(γ\), then \(γ(1-P)\le H\), where \(P\) is the
kernel projection. arXiv:1109.1588, Definition `def:local_gap`. -/
theorem PosSemidef.smul_one_sub_kernelProjection_le {H : Matrix n n ℂ} (hH : H.PosSemidef) {γ : ℝ}
    (h : ∀ z : ℂ, Module.End.HasEigenvalue (toEuclideanLin H) z → z = 0 ∨ (γ : ℂ) ≤ z) :
    (γ : ℂ) • (1 - kernelProjection H) ≤ H := by
  have hquad := (ManyBody.forall_hasEigenvalue_iff_re_inner hH).mp h
  set K := LinearMap.ker (toEuclideanLin H)
  have hK : kernelProjection H = K.starProjectionMatrix :=
    kernelProjection_eq_starProjectionMatrix_ker hH.isHermitian
  have hPsa := kernelProjection_isHermitian H
  have hherm : (H - (γ : ℂ) • (1 - kernelProjection H)).IsHermitian :=
    hH.isHermitian.sub (IsHermitian.smul (isHermitian_one.sub hPsa)
      (by simp [IsSelfAdjoint, Complex.conj_ofReal]))
  rw [Matrix.le_iff, ← isPositive_toEuclideanLin_iff]
  refine ⟨isSymmetric_toEuclideanLin_iff.mpr hherm, fun v ↦ ?_⟩
  set w := v - K.starProjection v with hw
  have hwK : w ∈ Kᗮ := K.sub_starProjection_mem_orthogonal v
  have hsub : toEuclideanLin (1 - kernelProjection H) v = w := by
    rw [map_sub, LinearMap.sub_apply, hK, Submodule.toEuclideanLin_starProjectionMatrix]
    simp [hw]
  have hHv : toEuclideanLin H v = toEuclideanLin H w := by
    rw [hw, map_sub, LinearMap.mem_ker.mp (K.starProjection_apply_mem v), sub_zero]
  have hinner : inner ℂ (toEuclideanLin H v) v = inner ℂ (toEuclideanLin H w) w := by
    rw [hHv, isSymmetric_toEuclideanLin_iff.mpr hH.isHermitian w v, hHv,
      ← isSymmetric_toEuclideanLin_iff.mpr hH.isHermitian w w]
  have hww : inner ℂ w v = inner ℂ w w := by
    conv_lhs => rw [show v = w + K.starProjection v by rw [hw]; abel]
    rw [inner_add_right, Submodule.inner_left_of_mem_orthogonal
      (K.starProjection_apply_mem v) hwK, add_zero]
  have hq := hquad w hwK
  rw [← isSymmetric_toEuclideanLin_iff.mpr hH.isHermitian w w] at hq
  rw [map_sub, LinearMap.sub_apply, inner_sub_left, hinner,
    map_smul, LinearMap.smul_apply, hsub, inner_smul_left, hww, Complex.conj_ofReal, map_sub]
  rw [inner_self_eq_norm_sq_to_K]
  have hcast : RCLike.re ((γ : ℂ) * ((‖w‖ : ℂ)) ^ 2) = γ * ‖w‖ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  exact sub_nonneg.mpr (hcast.trans_le hq)

end Matrix

namespace ManyBody

open Matrix

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- **Kernel projections of placed matrices.** The kernel projection of a Hermitian matrix placed
on a set of sites is the placement of its kernel projection. arXiv:1109.1588, Definition
`defn:local_gs`: the ground projection of a region acts on that region. -/
theorem kernelProjection_placeAlong (w : W ↪ V)
    {H : Matrix (Config fun u ↦ X (w u)) (Config fun u ↦ X (w u)) ℂ} (hH : H.IsHermitian) :
    kernelProjection (placeAlong w H) = placeAlong w (kernelProjection H) := by
  obtain ⟨G, hG⟩ := exists_one_sub_kernelProjection_eq_mul hH
  refine (eq_kernelProjection_of_mul_eq_zero (isHermitian_placeAlong w hH)
    (isHermitian_placeAlong w (kernelProjection_isHermitian H)) ?_ (G := placeAlong w G) ?_).symm
  · rw [← placeAlong_mul, mul_kernelProjection_eq_zero hH, placeAlong_zero]
  · rw [← placeAlong_mul, ← hG, placeAlong_sub, placeAlong_one]

/-- **Compressions of placed matrices.** The defect of the compression of an operator from its
normalized trace part does not change when the projection and the operator are placed on a set of
sites of a larger system. -/
theorem norm_compression_placeAlong (w : W ↪ V) [∀ v, Nonempty (X v)]
    (P O : Matrix (Config fun u ↦ X (w u)) (Config fun u ↦ X (w u)) ℂ) :
    ‖placeAlong w P * placeAlong w O * placeAlong w P -
        ((placeAlong w P * placeAlong w O).trace / (placeAlong w P).trace) • placeAlong w P‖ =
      ‖P * O * P - ((P * O).trace / P.trace) • P‖ := by
  have hcard : (Fintype.card (ComplConfig X (Finset.univ.map w)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← placeAlong_mul, ← placeAlong_mul, trace_placeAlong, trace_placeAlong,
    mul_div_mul_left _ _ hcard, ← placeAlong_smul, ← placeAlong_sub]
  exact norm_placeAlong w _

end ManyBody
