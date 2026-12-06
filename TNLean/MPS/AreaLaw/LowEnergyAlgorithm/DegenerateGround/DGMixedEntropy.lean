/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Spectral.Eigenvalue.KyFanNorm
import QICLean.Analysis.Projection.MatrixStarProjection
import QICLean.Entropy.VonNeumann.Entropy
import QICLean.Entropy.VonNeumann.Bipartite
import QICLean.Entropy.StrongSubadditivity.Basic
import QICLean.Entropy.Classical.ProbabilityEntropyRankTails
import QICLean.ManyBody.Sites.RegionMatrix
import QICLean.ManyBody.Sites.Lattice.Chain
import QICLean.Analysis.Subspace.ViableSubspace
import QICLean.Analysis.Subspace.ViableSubspaceCoordinates
import QICLean.Analysis.Parameter.LowDensityCountParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalDGViability
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.FrustrationFreeLargeGap
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.LowDensityEntropy
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLowDensity
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLowDensityParameters

/-!
# Mixed-state regional entropy and mutual-information area laws

Every density matrix supported on `G` diagonalizes into a convex combination of pure states in `G`.
Any `δ`-viable regional subspace `S` of dimension at most `R` captures at least `1 - δ` of the
reduced trace mass, whence Ky Fan's principle bounds the spectral tail beyond `R` by `δ`.
We establish the general spectral-tail theorem (`mixed_cut_spectral_probability`), maximally mixed
subspace entropy (`vonNeumannEntropy_maximallyMixed_subspace`), regional subadditivity and cut
mutual-information identity (`regionMatrix_vonNeumannEntropy_union_le`,
`mutualInformation_cutEquiv_eq`), degenerate ground-space mixed-state regional entropy and sharp
maximally-mixed mutual-information area laws (capped and frustration-free uncapped), and
bandwidth-uniform low-density mixed-state entropy and mutual-information area laws with one
universal constant `K > 0` quantified before `etaLD > 0`.

Supporting ALVV, arXiv:1602.08828v2, Theorems 4.9 (`thm:al-dg`, lines 1048–1099) and 4.10
(`thm:al-ld`, lines 1096–1105).

**Local fix (ground-space cutoff):** Closed spectral cutoffs are retained; see
`https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf`.

**Scope restriction (gap dependence):** General gapped statements use `min gamma 1`;
frustration-free statements eliminate the cap via `gamma ≤ 2`.
See `docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

open ManyBody (interval)
open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace Matrix Kronecker

namespace TNLean.MPS.AreaLaw

section MixedViableSpectralTail

private lemma trace_re_starProjectionMatrix
    {α : Type*} [Fintype α] [DecidableEq α] (S : Submodule ℂ (EuclideanSpace ℂ α)) :
    S.starProjectionMatrix.trace.re = (Module.finrank ℂ S : ℝ) := by
  have hP := S.isStarProjection_starProjectionMatrix
  rw [← Matrix.IsHermitian.rank_eq_trace_re_of_idem hP.isSelfAdjoint hP.isIdempotentElem.eq,
    Matrix.rank_eq_finrank_range_toLin _ (EuclideanSpace.basisFun α ℂ).toBasis
      (EuclideanSpace.basisFun α ℂ).toBasis, ← Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Submodule.toEuclideanLin_starProjectionMatrix, Submodule.range_starProjection]

private lemma ne_bot_of_trace_one_range_le {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} {G : Submodule ℂ (EuclideanSpace ℂ α)} (hρ1 : ρ.trace = 1)
    (hsupp : LinearMap.range (Matrix.toEuclideanLin ρ) ≤ G) : G ≠ ⊥ := fun hbot ↦ by
  have hρ0 : ρ = 0 := Matrix.toEuclideanLin.injective (by
    rw [map_zero]; exact LinearMap.ext fun x ↦ (Submodule.mem_bot ℂ).mp (hbot ▸ hsupp ⟨x, rfl⟩))
  rw [hρ0, Matrix.trace_zero] at hρ1; exact zero_ne_one hρ1

private theorem toEuclideanLin_starProjectionMatrix_kronecker_one
    {σ β : Type*} [Fintype σ] [Fintype β] [DecidableEq σ] [DecidableEq β]
    (S : Submodule ℂ (EuclideanSpace ℂ σ)) :
    Matrix.toEuclideanLin (S.starProjectionMatrix ⊗ₖ (1 : Matrix β β ℂ)) =
      (Submodule.prodExt S β).starProjection.toLinearMap := by
  refine LinearMap.ext fun w ↦ ?_
  set u := Matrix.toEuclideanLin (S.starProjectionMatrix ⊗ₖ (1 : Matrix β β ℂ)) w
  have hslice (b : β) : (WithLp.toLp 2 fun a ↦ u (a, b) : EuclideanSpace ℂ σ) =
      S.starProjection (WithLp.toLp 2 fun a ↦ w (a, b)) := by
    ext a
    calc ((S.starProjectionMatrix ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ WithLp.ofLp w) (a, b)
        = (S.starProjectionMatrix *ᵥ (fun a' ↦ w (a', b))) a := by
          simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
            Matrix.one_apply]
      _ = (S.starProjection (WithLp.toLp 2 fun a' ↦ w (a', b))) a :=
          congrArg (fun x : EuclideanSpace ℂ σ ↦ x a) (LinearMap.congr_fun
            (Submodule.toEuclideanLin_starProjectionMatrix S) (WithLp.toLp 2 fun a' ↦ w (a', b)))
  refine ((Submodule.prodExt S β).eq_starProjection_of_mem_of_inner_eq_zero
    (fun b ↦ by rw [hslice b]; exact S.starProjection_apply_mem _) fun z hz ↦ ?_).symm
  rw [PiLp.inner_apply, Fintype.sum_prod_type_right]; refine Finset.sum_eq_zero fun b _ ↦ ?_
  calc ∑ a : σ, ⟪(w - u) (a, b), z (a, b)⟫_ℂ
      = ⟪(WithLp.toLp 2 fun a ↦ w (a, b)) - S.starProjection (WithLp.toLp 2 fun a ↦ w (a, b)),
          (WithLp.toLp 2 fun a ↦ z (a, b) : EuclideanSpace ℂ σ)⟫_ℂ := by
        rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp [← congrArg (fun x : EuclideanSpace ℂ σ ↦ x a) (hslice b)]
    _ = 0 := S.starProjection_inner_eq_zero _ _ (hz b)

private theorem trace_mul_re_eq_sum_eigenbasis_inner
    {α : Type*} [Fintype α] [DecidableEq α] {ρ Q : Matrix α α ℂ} (hρ : ρ.IsHermitian) :
    (Q * ρ).trace.re = ∑ k : α,
      (⟪hρ.eigenvectorBasis k, Matrix.toEuclideanLin Q (hρ.eigenvectorBasis k)⟫_ℂ).re *
        hρ.eigenvalues k := by
  rw [hρ.trace_mul_re_eq_sum_eigenbasis Q]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 2; rw [PiLp.inner_apply]
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hρ.eigenvectorUnitary_apply,
    Finset.sum_mul, RCLike.inner_apply]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp [mul_comm, mul_left_comm, mul_assoc]

private noncomputable abbrev actualRegionSplit
    {V : Type*} [Fintype V] [DecidableEq V]
    (β : V → Type*) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)] (J : Finset V) :
    EuclideanSpace ℂ ((v : V) → β v) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (ManyBody.RegionConfig β J) ⊗[ℂ]
        EuclideanSpace ℂ (ManyBody.ComplConfig β J)) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      ((ManyBody.cutEquiv β J).trans (Equiv.prodComm _ _))).trans
    ((EuclideanSpace.basisFun (ManyBody.ComplConfig β J) ℂ).tensorProduct
      (EuclideanSpace.basisFun (ManyBody.RegionConfig β J) ℂ)).repr.symm).trans
    (TensorProduct.commIsometry ℂ (EuclideanSpace ℂ (ManyBody.ComplConfig β J))
      (EuclideanSpace ℂ (ManyBody.RegionConfig β J)))

private theorem actualRegionSplit_symm_eq
    {V : Type*} [Fintype V] [DecidableEq V]
    (β : V → Type*) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
    (J : Finset V) (ψ : EuclideanSpace ℂ ((v : V) → β v)) :
    (Submodule.euclideanTensorEquiv (ManyBody.RegionConfig β J) (ManyBody.ComplConfig β J)).symm
      (actualRegionSplit β J ψ) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ManyBody.cutEquiv β J) ψ := by
  let σ := ManyBody.RegionConfig β J; let γ := ManyBody.ComplConfig β J
  change (Submodule.euclideanTensorEquiv σ γ).symm (TensorProduct.commIsometry ℂ
    (EuclideanSpace ℂ γ) (EuclideanSpace ℂ σ) (Submodule.euclideanTensorEquiv γ σ _)) = _
  rw [Submodule.euclideanTensorEquiv_symm_comm]; ext ⟨a, b⟩; rfl

/-- **Mixed-state viable-subspace Ky Fan and spectral-tail bound.**
For any density matrix `ρ` supported on `G`, every `δ`-viable regional subspace `S` of dimension
at most `R` captures at least `1 - δ` of the reduced trace mass, bounding the leading
`R`-eigenvalue sum below by `1 - δ` and the tail beyond `R` above by `δ`.
Supporting ALVV, arXiv:1602.08828v2, proof of `thm:al-dg`, lines 1080–1099, and Wolf Lemma 3.1. -/
theorem mixed_cut_spectral_probability
    {α σ β : Type*} [Fintype α] [Fintype σ] [Fintype β]
    [DecidableEq α] [DecidableEq σ] [DecidableEq β]
    (c : α ≃ σ × β)
    (Tm : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] (EuclideanSpace ℂ σ ⊗[ℂ] EuclideanSpace ℂ β))
    (hTm : ∀ ψ, (Submodule.euclideanTensorEquiv σ β).symm (Tm ψ) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ c ψ)
    (G : Submodule ℂ (EuclideanSpace ℂ α))
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hsupp : LinearMap.range (Matrix.toEuclideanLin ρ) ≤ G) :
    let ρσ := Matrix.partialTraceRight (ρ.submatrix c.symm c.symm)
    let hρσ : ρσ.PosSemidef := (hρ.submatrix c.symm).partialTraceRight
    let p := hρσ.isHermitian.eigenvalues₀
    (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1) ∧
      vonNeumannEntropy ρσ hρσ.isHermitian = Entropy.probabilityEntropy p ∧
      ∀ (δ : ℝ) (S : Submodule ℂ (EuclideanSpace ℂ σ)) (R : ℕ),
        Module.finrank ℂ S ≤ R →
        Submodule.IsViable δ S (G.map Tm.toLinearEquiv.toLinearMap) →
        1 - δ ≤ hρσ.isHermitian.kyFanNorm R ∧
        (∑ a ∈ Finset.univ.filter
          (fun a : Fin (Fintype.card σ) ↦ R ≤ a.val), p a) ≤ δ := by
  intro ρσ hρσ p
  have hρσ1 : ρσ.trace = 1 := by
    dsimp only [ρσ]; rw [Matrix.trace_partialTraceRight, Matrix.trace_submatrix_equiv, hρ1]
  have hdesc (a : Fin (Fintype.card σ)) : hρσ.isHermitian.descEigenvalue a.val = p a := by
    simp only [Matrix.IsHermitian.descEigenvalue, dite_eq_left a.isLt, p]
  refine ⟨fun a ↦ by rw [← hdesc a]; exact hρσ.descEigenvalue_nonneg a.val, ?_,
    vonNeumannEntropy_eq_probabilityEntropy_eigenvalues₀ hρσ.isHermitian, ?_⟩
  · simp_rw [← hdesc]; rw [Fin.sum_univ_eq_sum_range, hρσ.isHermitian.sum_descEigenvalue_card]
    exact posSemidef_trace_one_eigenvalues_sum_one hρσ hρσ1
  intro δ S R hSR hV
  let eCut : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ (σ × β) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ c
  have hTmEq : Tm = eCut.trans (Submodule.euclideanTensorEquiv σ β) := by
    ext ψ; simpa only [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.trans_apply]
      using congrArg (Submodule.euclideanTensorEquiv σ β) (hTm ψ)
  have hClose : Submodule.IsCloseTo δ (Submodule.prodExt S β)
      (G.map eCut.toLinearEquiv.toLinearMap) :=
    (Submodule.isCloseTo_prodExt_iff_isViable S _).mpr
      (by rwa [show (G.map eCut.toLinearEquiv.toLinearMap).map
        (Submodule.euclideanTensorEquiv σ β).toLinearEquiv.toLinearMap =
        G.map Tm.toLinearEquiv.toLinearMap by ext z; simp [hTmEq]])
  let P : Matrix σ σ ℂ := S.starProjectionMatrix
  let Q : Matrix α α ℂ := (P ⊗ₖ (1 : Matrix β β ℂ)).submatrix c c
  have htraceEq : (P * ρσ).trace = (Q * ρ).trace := by
    rw [Matrix.trace_mul_comm P ρσ]; dsimp only [ρσ]; rw [Matrix.trace_partialTraceRight_mul]
    rw [← (show Q.submatrix c.symm c.symm = P ⊗ₖ (1 : Matrix β β ℂ) by simp [Q]),
      Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv, Matrix.trace_mul_comm]
  have hinnerRe (v : EuclideanSpace ℂ α) :
      (⟪v, Matrix.toEuclideanLin Q v⟫_ℂ).re =
        ‖(Submodule.prodExt S β).starProjection (eCut v)‖ ^ 2 := by
    have hQapply : eCut (Matrix.toEuclideanLin Q v) =
        (Submodule.prodExt S β).starProjection (eCut v) := by
      rw [← show Matrix.toEuclideanLin (P ⊗ₖ (1 : Matrix β β ℂ)) (eCut v) =
        (Submodule.prodExt S β).starProjection (eCut v) from
        LinearMap.congr_fun (toEuclideanLin_starProjectionMatrix_kronecker_one S) (eCut v)]
      ext ⟨a, b⟩; change (Q *ᵥ WithLp.ofLp v) (c.symm (a, b)) =
        ((P ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ WithLp.ofLp (eCut v)) (a, b)
      simp only [Q, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply]
      exact (Equiv.sum_comp c.symm fun x ↦ (P ⊗ₖ (1 : Matrix β β ℂ)) (a, b) (c x) * v x).symm.trans
        (Finset.sum_congr rfl fun x _ ↦ by simp [eCut])
    rw [← eCut.inner_map_map, hQapply, ← Complex.conj_re, inner_conj_symm]
    simpa only [RCLike.re_to_complex, Submodule.norm_coe, Submodule.starProjection_apply] using
      (Submodule.prodExt S β).re_inner_starProjection_eq_normSq (eCut v)
  have htraceLower : 1 - δ ≤ (P * ρσ).trace.re := by
    rw [htraceEq, trace_mul_re_eq_sum_eigenbasis_inner hρ.isHermitian]
    calc 1 - δ = ∑ k : α, (1 - δ) * hρ.isHermitian.eigenvalues k := by
          rw [← Finset.mul_sum, posSemidef_trace_one_eigenvalues_sum_one hρ hρ1, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ by
        rw [hinnerRe]; by_cases hk0 : hρ.isHermitian.eigenvalues k = 0
        · simp [hk0]
        · have hvG : hρ.isHermitian.eigenvectorBasis k ∈ G := by
            have heig : Matrix.toEuclideanLin ρ (hρ.isHermitian.eigenvectorBasis k) =
                (hρ.isHermitian.eigenvalues k : ℂ) • hρ.isHermitian.eigenvectorBasis k := by
              ext i; simpa [Matrix.toLpLin_apply, Complex.real_smul] using
                congrFun (hρ.isHermitian.mulVec_eigenvectorBasis k) i
            simpa only [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hk0 :
              (hρ.isHermitian.eigenvalues k : ℂ) ≠ 0), one_smul] using
              G.smul_mem ((hρ.isHermitian.eigenvalues k : ℂ)⁻¹)
                (hsupp ⟨hρ.isHermitian.eigenvectorBasis k, heig⟩)
          have hproj := Submodule.isCloseTo_iff.mp hClose
            (eCut (hρ.isHermitian.eigenvectorBasis k)) ⟨_, hvG, rfl⟩
          rw [eCut.norm_map, hρ.isHermitian.eigenvectorBasis.orthonormal.1 k, one_pow,
            mul_one] at hproj
          exact mul_le_mul_of_nonneg_right hproj (hρ.eigenvalues_nonneg k)
  have hmass : 1 - δ ≤ hρσ.isHermitian.kyFanNorm R := htraceLower.trans (by
    by_cases hlt : Module.finrank ℂ S < Fintype.card σ
    · have hPstar := S.isStarProjection_starProjectionMatrix
      exact (hρσ.isHermitian.trace_mul_re_le_kyFanNorm hlt hPstar.isSelfAdjoint
        hPstar.isIdempotentElem.eq (trace_re_starProjectionMatrix S)).trans
        (hρσ.kyFanNorm_mono hSR)
    · have hcardLe : Fintype.card σ ≤ Module.finrank ℂ S := le_of_not_gt hlt
      have hStop : S = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm
        (by simpa [finrank_euclideanSpace] using Submodule.finrank_le S)
        (by simpa [finrank_euclideanSpace] using hcardLe))
      have hP1 : P = 1 := Matrix.toEuclideanLin.injective (by
        rw [Submodule.toEuclideanLin_starProjectionMatrix, hStop, Submodule.starProjection_top,
          Matrix.toLpLin_one]; rfl)
      rw [hP1, Matrix.one_mul,
        hρσ.isHermitian.kyFanNorm_eq_trace_re_of_card_le (hcardLe.trans hSR)])
  refine ⟨hmass, ?_⟩
  change (∑ a ∈ Finset.univ.filter (fun a : Fin (Fintype.card σ) ↦ R ≤ a.val),
    hρσ.isHermitian.eigenvalues₀ a) ≤ δ
  rw [hρσ.isHermitian.sum_eigenvalues₀_filter_le, hρσ1]
  simpa only [Complex.one_re] using (sub_le_comm.mp hmass)

/-- **Maximally mixed state on a nonzero subspace.**
For any nonzero subspace `G ⊆ ℂ^α`, the normalized projector `ρ_G = (dim G)⁻¹ • P_G` is positive
semidefinite with trace `1`, range in `G`, and exact von Neumann entropy `log (dim G)`. -/
theorem vonNeumannEntropy_maximallyMixed_subspace
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : Submodule ℂ (EuclideanSpace ℂ α)) (hG : G ≠ ⊥) :
    let r := Module.finrank ℂ G
    let ρG : Matrix α α ℂ := ((r : ℂ)⁻¹) • G.starProjectionMatrix
    ∃ hρG : ρG.PosSemidef, ρG.trace = 1 ∧
      LinearMap.range (Matrix.toEuclideanLin ρG) ≤ G ∧
      vonNeumannEntropy ρG hρG.isHermitian = Real.log (r : ℝ) := by
  intro r ρG
  have hr : 0 < r := Nat.lt_of_lt_of_le Nat.zero_lt_one (Submodule.one_le_finrank_iff.mpr hG)
  have hPstar := G.isStarProjection_starProjectionMatrix
  have hPh : G.starProjectionMatrix.IsHermitian := hPstar.isSelfAdjoint
  have hPi : G.starProjectionMatrix * G.starProjectionMatrix = G.starProjectionMatrix :=
    hPstar.isIdempotentElem.eq
  have hρGpos : ρG.PosSemidef := (show G.starProjectionMatrix.PosSemidef by
    rw [← (show G.starProjectionMatrix * G.starProjectionMatrixᴴ = G.starProjectionMatrix by
      rw [hPh.eq, hPi])]; exact Matrix.posSemidef_self_mul_conjTranspose _).smul (by positivity)
  have hρG1 : ρG.trace = 1 := by
    have hPtr : G.starProjectionMatrix.trace = (r : ℂ) := Complex.ext
      (by simpa [r] using trace_re_starProjectionMatrix G) (by
        have him : star G.starProjectionMatrix.trace = G.starProjectionMatrix.trace := by
          rw [← Matrix.trace_conjTranspose, hPh.eq]
        simp only [Complex.star_def, Complex.conj_eq_iff_im] at him; simpa using him)
    dsimp only [ρG]
    rw [Matrix.trace_smul, smul_eq_mul, hPtr, inv_mul_cancel₀ (by exact_mod_cast hr.ne')]
  have hsupp : LinearMap.range (Matrix.toEuclideanLin ρG) ≤ G := by
    rintro _ ⟨x, rfl⟩; change Matrix.toEuclideanLin (((r : ℂ)⁻¹) • G.starProjectionMatrix) x ∈ G
    rw [map_smul, LinearMap.smul_apply, Submodule.toEuclideanLin_starProjectionMatrix]
    exact G.smul_mem _ (G.starProjection_apply_mem x)
  have heig (k : α) :
      hρGpos.isHermitian.eigenvalues k = 0 ∨ hρGpos.isHermitian.eigenvalues k = (r : ℝ)⁻¹ := by
    let v := (hρGpos.isHermitian.eigenvectorBasis k).ofLp; let μ := hρGpos.isHermitian.eigenvalues k
    have hv : ρG *ᵥ v = (μ : ℂ) • v := by
      simpa [v, μ, Complex.real_smul] using hρGpos.isHermitian.mulVec_eigenvectorBasis k
    have hsq : ρG * ρG = ((r : ℂ)⁻¹) • ρG := by
      dsimp only [ρG]; rw [Matrix.smul_mul, Matrix.mul_smul, hPi]
    have heq : ((μ * μ : ℝ) : ℂ) • v = (((r : ℝ)⁻¹ * μ : ℝ) : ℂ) • v := by
      calc ((μ * μ : ℝ) : ℂ) • v = (ρG * ρG) *ᵥ v := by
            rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, Complex.ofReal_mul]
        _ = (((r : ℂ)⁻¹) • ρG) *ᵥ v := by rw [hsq]
        _ = (((r : ℝ)⁻¹ * μ : ℝ) : ℂ) • v := by
            rw [Matrix.smul_mulVec, hv, smul_smul]; congr 1; push_cast; rfl
    have hreal : μ * μ = (r : ℝ)⁻¹ * μ := Complex.ofReal_inj.mp (smul_left_injective ℂ (fun h0 ↦
      hρGpos.isHermitian.eigenvectorBasis.orthonormal.ne_zero k (WithLp.ofLp_injective 2 h0)) heq)
    exact (mul_eq_zero.mp (show μ * (μ - (r : ℝ)⁻¹) = 0 by linarith only [hreal])).imp_right
      sub_eq_zero.mp
  refine ⟨hρGpos, hρG1, hsupp, ?_⟩; rw [vonNeumannEntropy]
  simp_rw [fun k ↦ (heig k).elim (fun h0 ↦ by simp [h0] :
      _ → Real.negMulLog (hρGpos.isHermitian.eigenvalues k) =
        -(hρGpos.isHermitian.eigenvalues k) * Real.log ((r : ℝ)⁻¹))
    (fun h1 ↦ by rw [h1, Real.negMulLog]), ← Finset.sum_mul, Finset.sum_neg_distrib]
  rw [posSemidef_trace_one_eigenvalues_sum_one hρGpos hρG1, Real.log_inv]; ring

/-- **Mixed-state regional subadditivity.**
For any density matrix `ρ` and any two disjoint regions `R, T`, `S(ρ_{R ∪ T}) ≤ S(ρ_R) + S(ρ_T)`. -/
theorem regionMatrix_vonNeumannEntropy_union_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (β : V → Type*) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
    {ρ : Matrix ((v : V) → β v) ((v : V) → β v) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (R T : Finset V) (hRT : Disjoint R T) :
    vonNeumannEntropy (ManyBody.regionMatrix ρ (R ∪ T))
        (ManyBody.regionMatrix_posSemidef β hρ (R ∪ T)).isHermitian ≤
      vonNeumannEntropy (ManyBody.regionMatrix ρ R)
          (ManyBody.regionMatrix_posSemidef β hρ R).isHermitian +
        vonNeumannEntropy (ManyBody.regionMatrix ρ T)
          (ManyBody.regionMatrix_posSemidef β hρ T).isHermitian := by
  let e := (ManyBody.regionUnionEquiv (β := β) hRT).symm
  have hsub := Entropy.subadditivity _ ((ManyBody.regionMatrix_posSemidef β hρ (R ∪ T)).submatrix e)
    (by rw [Matrix.trace_submatrix_equiv, ManyBody.trace_regionMatrix, hρ1])
  rw [vonNeumannEntropy_congr (ManyBody.partialTraceRight_regionMatrix_union β ρ R T hRT) _
      (ManyBody.regionMatrix_posSemidef β hρ R).isHermitian,
    vonNeumannEntropy_congr (ManyBody.partialTraceLeft_regionMatrix_union β ρ R T hRT) _
      (ManyBody.regionMatrix_posSemidef β hρ T).isHermitian] at hsub
  rwa [vonNeumannEntropy_submatrix_equiv e _
    (ManyBody.regionMatrix_posSemidef β hρ (R ∪ T)).isHermitian] at hsub

/-- **Cut-bipartition mutual information identity.**
For any Hermitian matrix `ρ` and any region `A`, the bipartite quantum mutual information of `ρ`
reindexed across `(A, Aᶜ)` equals `S(ρ_A) + S(ρ_{Aᶜ}) - S(ρ)`. -/
theorem mutualInformation_cutEquiv_eq
    {V : Type*} [Fintype V] [DecidableEq V]
    (β : V → Type*) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
    (ρ : Matrix ((v : V) → β v) ((v : V) → β v) ℂ) (hρ : ρ.IsHermitian) (A : Finset V) :
    let eA := (Fintype.equivFin (ManyBody.RegionConfig β A)).symm
    let eB := (Fintype.equivFin (ManyBody.ComplConfig β A)).symm
    let e := (eA.prodCongr eB).trans (ManyBody.cutEquiv β A).symm
    _root_.mutualInformation (ρ.submatrix e e) (hρ.submatrix e) =
      vonNeumannEntropy (ManyBody.regionMatrix ρ A)
          (Matrix.partialTraceRight_isHermitian (hρ.submatrix (ManyBody.cutEquiv β A).symm)) +
        vonNeumannEntropy (ManyBody.regionMatrix ρ Aᶜ)
          (Matrix.partialTraceRight_isHermitian (hρ.submatrix (ManyBody.cutEquiv β Aᶜ).symm)) -
        vonNeumannEntropy ρ hρ := by
  intro eA eB e
  let ω := ρ.submatrix (ManyBody.cutEquiv β A).symm (ManyBody.cutEquiv β A).symm
  have hω : ω.IsHermitian := hρ.submatrix (ManyBody.cutEquiv β A).symm
  have hmi := Entropy.mutualInformation_submatrix_prod_equiv eA eB ω hω
  rw [vonNeumannEntropy_submatrix_equiv (ManyBody.cutEquiv β A).symm ρ hρ] at hmi
  have hcomplMat : ManyBody.regionMatrix ρ Aᶜ = (Matrix.partialTraceLeft ω).reindex
      (ManyBody.complementEquiv β A) (ManyBody.complementEquiv β A) := by
    let f := (ManyBody.complementEquiv β Aᶜ).trans (ManyBody.configurationCongr β (compl_compl A))
    have hcut (x : ManyBody.RegionConfig β Aᶜ) (c : ManyBody.ComplConfig β Aᶜ) :
        (ManyBody.cutEquiv β Aᶜ).symm (x, c) =
          (ManyBody.cutEquiv β A).symm (f c, (ManyBody.complementEquiv β A).symm x) := by
      funext v; by_cases hv : v ∈ A
      · rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ (Finset.notMem_compl.mpr hv),
          ManyBody.cutEquiv_symm_apply_mem _ _ hv]
        simp [f, ManyBody.configurationCongr_apply, ManyBody.complementEquiv]
      · rw [ManyBody.cutEquiv_symm_apply_mem _ _ (Finset.mem_compl.mpr hv),
          ManyBody.cutEquiv_symm_apply_not_mem _ _ hv]; rfl
    ext a b; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, ManyBody.regionMatrix_apply,
      Matrix.partialTraceLeft_apply, ω, hcut]
    exact f.sum_comp fun c ↦ ρ ((ManyBody.cutEquiv β A).symm (c, _))
      ((ManyBody.cutEquiv β A).symm (c, _))
  rwa [← (vonNeumannEntropy_congr (hcomplMat.trans (Matrix.reindex_apply _ _ _)) _
      ((Matrix.isHermitian_submatrix_equiv _).mpr (Matrix.partialTraceLeft_isHermitian hω))).trans
      (vonNeumannEntropy_submatrix_equiv _ _ _)] at hmi

private theorem maximallyMixed_mutualInformation_of_interval_bound {L q : ℕ}
    (G : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (hG : G ≠ ⊥) (M : ℝ)
    (hInt : ∀ (ρ : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (hρ : ρ.PosSemidef), ρ.trace = 1 →
      LinearMap.range (Matrix.toEuclideanLin ρ) ≤ G → ∀ p r' : ℕ, p ≤ r' → r' ≤ L →
        vonNeumannEntropy (ManyBody.regionMatrix ρ (interval L p r'))
          (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin q) hρ (interval L p r')).isHermitian ≤
            M) :
    let r := Module.finrank ℂ G
    let ρG : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := ((r : ℂ)⁻¹) • G.starProjectionMatrix
    ∃ hρG : ρG.PosSemidef, ρG.trace = 1 ∧ vonNeumannEntropy ρG hρG.isHermitian = Real.log (r : ℝ) ∧
      let S := fun R ↦ vonNeumannEntropy (ManyBody.regionMatrix ρG R)
        (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin q) hρG R).isHermitian
      (∀ k : ℕ, k ≤ L → S (interval L 0 k) + S (interval L k L) -
          vonNeumannEntropy ρG hρG.isHermitian ≤ 2 * M - Real.log (r : ℝ)) ∧
      (∀ p r' : ℕ, p ≤ r' → r' ≤ L → S (interval L p r') + S (interval L p r')ᶜ -
          vonNeumannEntropy ρG hρG.isHermitian ≤ 3 * M - Real.log (r : ℝ)) := by
  intro r ρG; obtain ⟨hρG, hρG1, hsupp, hentG⟩ := vonNeumannEntropy_maximallyMixed_subspace G hG
  refine ⟨hρG, hρG1, hentG, ?_, ?_⟩
  · intro k hkL; rw [hentG]
    linarith only [hInt ρG hρG hρG1 hsupp 0 k (Nat.zero_le k) hkL,
      hInt ρG hρG hρG1 hsupp k L hkL le_rfl]
  · intro p r' hpr hrL
    have hcomplEq : (interval L p r')ᶜ = interval L 0 p ∪ interval L r' L := by
      ext i; simp only [Finset.mem_compl, Finset.mem_union, ManyBody.mem_interval]
      have := i.isLt; omega
    have hcongr := (vonNeumannEntropy_congr
      (ManyBody.regionMatrix_congr_region (fun _ : Fin L ↦ Fin q) ρG hcomplEq).symm
      (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin q) hρG (interval L p r')ᶜ).isHermitian
      ((ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin q) hρG _).isHermitian.submatrix _)).trans
      (vonNeumannEntropy_submatrix_equiv _ _
        (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin q) hρG _).isHermitian)
    dsimp only; rw [hcongr, hentG]
    linarith only [hInt ρG hρG hρG1 hsupp p r' hpr hrL,
      hInt ρG hρG hρG1 hsupp 0 p (Nat.zero_le p) (hpr.trans hrL),
      hInt ρG hρG hρG1 hsupp r' L hrL le_rfl,
      regionMatrix_vonNeumannEntropy_union_le (fun _ : Fin L ↦ Fin q) hρG hρG1
        (interval L 0 p) (interval L r' L)
        (Finset.disjoint_left.mpr fun i hp hr ↦ by rw [ManyBody.mem_interval] at hp hr; omega)]
end MixedViableSpectralTail
section DGMixedStateEntropy

/-- **Mixed-state regional entropy area law for a degenerate ground space (capped gap).**
One universal constant `C > 0` bounds `S(ρ_J)` for every density matrix `ρ` supported on the full
degenerate ground space `G` and every interval `J = [p, r)`.
Supporting ALVV, arXiv:1602.08828v2, Theorem 4.9 (`thm:al-dg`, lines 1048–1099). -/
theorem exists_physical_dg_interval_mixed_entropy_bound :
    ∃ Cbound : ℝ, 0 < Cbound ∧
      ∀ (L q p r : ℕ), p ≤ r → r ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (mu nu gamma : ℝ), 0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1; let J := interval L p r
      ∀ (ρ : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (hρ : ρ.PosSemidef),
        ρ.trace = 1 → LinearMap.range (Matrix.toEuclideanLin ρ) ≤ G →
      vonNeumannEntropy (ManyBody.regionMatrix ρ J)
          (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin q) hρ J).isHermitian ≤
        Real.log (Module.finrank ℂ G : ℝ) +
          Cbound / g * (1 + Real.log (q : ℝ) + Real.log (1 / g)) ^ 3 := by
  classical
  obtain ⟨A, hA, _hA21, hphysical⟩ := exists_accuracy_physical_interval_family_and_bootstrap
  let cA : ℝ := 6 + 2 * Real.log (A + 1)
  have hcA : 0 < cA := by
    have := Real.log_nonneg (by linarith only [hA] : 1 ≤ A + 1)
    dsimp only [cA]; linarith only [this]
  have hAp : 0 < A + 1 := by linarith only [hA]
  refine ⟨14872 * (A + 1) * cA + 54, by positivity, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap G g J ρ hρ hρ1 hsupp
  let beta := fun _ : Fin L ↦ Fin q; let Tm := actualRegionSplit beta J
  let u : ℝ := 1 + Real.log (q : ℝ) + Real.log (1 / g)
  obtain ⟨_hDq, _hlogDq, W0, hWdim, hW0, haccuracy⟩ :=
    hphysical L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  have hq : 2 ≤ q := hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hq1 : 1 ≤ q := Nat.le_trans (by decide) hq
  have hg : 0 < g := lt_min hgamma zero_lt_one; have hg1 : g ≤ 1 := min_le_right _ _
  have hu : 1 ≤ u := by
    have h1 := Real.log_nonneg (by exact_mod_cast hq1 : (1 : ℝ) ≤ q)
    have h2 := Real.log_nonneg ((one_le_div hg).2 hg1); dsimp only [u]; linarith only [h1, h2]
  have hrG : 1 ≤ Module.finrank ℂ G :=
    Submodule.one_le_finrank_iff.mpr (hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl)
  let D : ℕ → ℕ := fun i ↦ let m := q * 2 ^ i; let ui := 1 + Real.log (m : ℝ) + Real.log (1 / g)
    (m * ⌈A * ui ^ 2 / g⌉₊ ^ 2) ^ (22 * ⌈A * ui ^ 2 / g⌉₊)
  have hqm (i : ℕ) : q ≤ q * 2 ^ i := Nat.le_mul_of_pos_right q (pow_pos (by decide) i)
  obtain ⟨hp, hsum, hentropy, htailOfViable⟩ := mixed_cut_spectral_probability
    (ManyBody.cutEquiv beta J) Tm (actualRegionSplit_symm_eq beta J) G hρ hρ1 hsupp
  let hρJ := ManyBody.regionMatrix_posSemidef beta hρ J
  have htail (i : ℕ) (_ : i < Fintype.card (ManyBody.RegionConfig beta J)) :
      (∑ a ∈ Finset.univ.filter (fun a : Fin (Fintype.card (ManyBody.RegionConfig beta J)) ↦
        Module.finrank ℂ G * D 0 ^ 24 * D i ^ 2 ≤ a.val), hρJ.isHermitian.eigenvalues₀ a) ≤
        1 / (2 : ℝ) ^ (i + 1) := by
    let m := q * 2 ^ i
    obtain ⟨_hell, hmD, _hDi, _hlog, Fops, T, Delta, hTG, hGT,
      _hdimT, _hDelta, hbudget, himprove⟩ := haccuracy m (hqm i)
    obtain ⟨hspanDim, hspanViable⟩ := Submodule.viable_enlargement_of_close_improving_target
      Tm G T W0 (Module.finrank ℂ G * D 0 ^ 24) m (D i) Delta (hq1.trans (hqm i)) hmD hW0
      (by simpa only [D, pow_zero, mul_one, u] using hWdim.le) hGT hTG Fops
      (by simpa only [show (0.00001 : ℝ) = 1 / 100000 by norm_num] using hbudget)
      (fun delta hdelta S hS ↦ himprove S delta hS hdelta)
    have hdenom : (2 : ℝ) ^ (i + 1) ≤ 2 * (m : ℝ) := by
      exact_mod_cast (show 2 ^ (i + 1) ≤ 2 * (q * 2 ^ i) by
        rw [pow_succ]; have := Nat.mul_le_mul_right (2 ^ i) hq1; nlinarith only [this])
    exact (htailOfViable (1 / (2 * (m : ℝ))) (⨆ j : Fin (D i ^ 2), W0.map (Fops j).toLinearMap)
      (Module.finrank ℂ G * D 0 ^ 24 * D i ^ 2) hspanDim hspanViable).2.trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hdenom)
  exact dg_entropy_coefficient_bound A g u
    (vonNeumannEntropy (ManyBody.regionMatrix ρ J) hρJ.isHermitian) (Module.finrank ℂ G) hg hg1 hu
    (hentropy.symm ▸ Entropy.probabilityEntropy_le_of_logarithmic_rank_tail_bounds q
      (Module.finrank ℂ G) g (22 * (A + 1) * cA / g) D hq hrG hg hg1 (by positivity)
      (fun i ↦ Nat.le_trans (by decide : 1 ≤ 2) (haccuracy (q * 2 ^ i) (hqm i)).2.2.1)
      (fun i ↦ (haccuracy (q * 2 ^ i) (hqm i)).2.2.2.1) _ hp hsum htail)

/-- **Mixed-state regional entropy area law for frustration-free chains (uncapped gap).**
Uses `gap_le_two_of_isFrustrationFree` to replace `min gamma 1` by the uncapped gap `gamma`.
Supporting ALVV, arXiv:1602.08828v2, Theorem 4.9 (`thm:al-dg`, lines 1085–1099). -/
theorem exists_physical_dg_interval_mixed_entropy_bound_of_isFrustrationFree :
    ∃ Cbound : ℝ, 0 < Cbound ∧
      ∀ (L q p r : ℕ), p ≤ r → r ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (_hff : Φ.IsFrustrationFree) (mu nu gamma : ℝ), 0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1; let J := interval L p r
      ∀ (ρ : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (hρ : ρ.PosSemidef),
        ρ.trace = 1 → LinearMap.range (Matrix.toEuclideanLin ρ) ≤ G →
      vonNeumannEntropy (ManyBody.regionMatrix ρ J)
          (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin q) hρ J).isHermitian ≤
        Real.log (Module.finrank ℂ G : ℝ) +
          Cbound / gamma * (1 + Real.log (q : ℝ) + Real.log (1 / g)) ^ 3 := by
  obtain ⟨Cbound, hC, hent⟩ := exists_physical_dg_interval_mixed_entropy_bound
  refine ⟨2 * Cbound, by positivity, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 hff mu nu gamma hgamma H hH hmu hnu hmunu hgap G g J ρ hρ hρ1 hsupp
  have hγ2 := ALVV.gap_le_two_of_isFrustrationFree L q Φ h0 h1 hff mu nu gamma hmu hnu hmunu hgap
  have hinv : 1 / g ≤ 2 / gamma := by
    dsimp only [g]; rcases le_or_gt gamma 1 with h | h
    · rw [min_eq_left h]; exact div_le_div_of_nonneg_right (by norm_num) hgamma.le
    · rw [min_eq_right h.le, div_one]; exact (le_div_iff₀ hgamma).mpr (by linarith only [hγ2])
  have hcoeff : Cbound / g ≤ 2 * Cbound / gamma :=
    ((div_eq_mul_one_div _ _).trans_le (mul_le_mul_of_nonneg_left hinv hC.le)).trans_eq (by ring)
  exact (hent L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap ρ hρ hρ1 hsupp).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg
      (by linarith only [Real.log_natCast_nonneg q, log_one_div_min_one_nonneg hgamma]) 3)) _)

/-- **Sharp mutual-information area law for the maximally mixed ground-space projector.**
For `ρ_G = (dim G)⁻¹ • P_G` (`S(ρ_G) = log r`), prefix/suffix cuts obey
`I(A : B)_{ρ_G} ≤ log r + 2 C / g · u³` (coefficient `1` on `log r`) and interior intervals obey
`I(J : Jᶜ)_{ρ_G} ≤ 2 log r + 3 C / g · u³`. Supporting ALVV, arXiv:1602.08828v2, Theorem 4.9. -/
theorem exists_physical_dg_maximallyMixed_mutualInformation_bound :
    ∃ Cbound : ℝ, 0 < Cbound ∧
      ∀ (L q : ℕ) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
        (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ), 0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let r := Module.finrank ℂ G; let g := min gamma 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      let ρG : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := ((r : ℂ)⁻¹) • G.starProjectionMatrix
      ∃ hρG : ρG.PosSemidef, ρG.trace = 1 ∧
        vonNeumannEntropy ρG hρG.isHermitian = Real.log (r : ℝ) ∧
        let S := fun R ↦ vonNeumannEntropy (ManyBody.regionMatrix ρG R)
          (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin q) hρG R).isHermitian
        (∀ k : ℕ, k ≤ L →
          S (interval L 0 k) + S (interval L k L) - vonNeumannEntropy ρG hρG.isHermitian ≤
            Real.log (r : ℝ) + 2 * Cbound / g * u ^ 3) ∧
        (∀ p r' : ℕ, p ≤ r' → r' ≤ L →
          S (interval L p r') + S (interval L p r')ᶜ - vonNeumannEntropy ρG hρG.isHermitian ≤
            2 * Real.log (r : ℝ) + 3 * Cbound / g * u ^ 3) := by
  obtain ⟨Cbound, hC, hmix⟩ := exists_physical_dg_interval_mixed_entropy_bound
  refine ⟨Cbound, hC, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap G r g u ρG
  obtain ⟨hρG, hρG1, hentG, hpref, hinter⟩ :=
    maximallyMixed_mutualInformation_of_interval_bound G
      (hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl) (Real.log (r : ℝ) + Cbound / g * u ^ 3)
      (fun ρ hρ hρ1 hsupp p r' hpr hrL ↦
        hmix L q p r' hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap ρ hρ hρ1 hsupp)
  exact ⟨hρG, hρG1, hentG, fun k hkL ↦ (hpref k hkL).trans_eq (by ring),
    fun p r' hpr hrL ↦ (hinter p r' hpr hrL).trans_eq (by ring)⟩

/-- **Sharp mutual-information area law for a frustration-free maximally mixed ground space
(uncapped gap).** Uses `gap_le_two_of_isFrustrationFree` to remove the gap cap from both the
prefix/suffix and interior-interval mutual-information bounds. -/
theorem exists_physical_dg_maximallyMixed_mutualInformation_bound_of_isFrustrationFree :
    ∃ Cbound : ℝ, 0 < Cbound ∧
      ∀ (L q : ℕ) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
        (_h1 : ∀ i, Φ.term i ≤ 1) (_hff : Φ.IsFrustrationFree) (mu nu gamma : ℝ), 0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let r := Module.finrank ℂ G; let g := min gamma 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      let ρG : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := ((r : ℂ)⁻¹) • G.starProjectionMatrix
      ∃ hρG : ρG.PosSemidef, ρG.trace = 1 ∧
        vonNeumannEntropy ρG hρG.isHermitian = Real.log (r : ℝ) ∧
        let S := fun R ↦ vonNeumannEntropy (ManyBody.regionMatrix ρG R)
          (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin q) hρG R).isHermitian
        (∀ k : ℕ, k ≤ L →
          S (interval L 0 k) + S (interval L k L) - vonNeumannEntropy ρG hρG.isHermitian ≤
            Real.log (r : ℝ) + 2 * Cbound / gamma * u ^ 3) ∧
        (∀ p r' : ℕ, p ≤ r' → r' ≤ L →
          S (interval L p r') + S (interval L p r')ᶜ - vonNeumannEntropy ρG hρG.isHermitian ≤
            2 * Real.log (r : ℝ) + 3 * Cbound / gamma * u ^ 3) := by
  obtain ⟨Cbound, hC, hmix⟩ :=
    exists_physical_dg_interval_mixed_entropy_bound_of_isFrustrationFree
  refine ⟨Cbound, hC, ?_⟩
  intro L q Φ h0 h1 hff mu nu gamma hgamma H hH hmu hnu hmunu hgap G r g u ρG
  obtain ⟨hρG, hρG1, hentG, hpref, hinter⟩ :=
    maximallyMixed_mutualInformation_of_interval_bound G
      (hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl)
      (Real.log (r : ℝ) + Cbound / gamma * u ^ 3)
      (fun ρ hρ hρ1 hsupp p r' hpr hrL ↦
        hmix L q p r' hpr hrL Φ h0 h1 hff mu nu gamma hgamma hmu hnu hmunu hgap ρ hρ hρ1 hsupp)
  exact ⟨hρG, hρG1, hentG, fun k hkL ↦ (hpref k hkL).trans_eq (by ring),
    fun p r' hpr hrL ↦ (hinter p r' hpr hrL).trans_eq (by ring)⟩
end DGMixedStateEntropy
section UniformBandwidthLDMixedStateEntropy

private lemma ld_mixed_log_count_le_Keff_cube
    {A cA etaLD g D : ℝ} {m i : ℕ} (hA100 : 100 ≤ A) (hcA : 0 < cA) (hLD : 0 < etaLD)
    (hg : 0 < g) (hg1 : g ≤ 1) (hm : 2 ≤ m) (hlogm : 100 ≤ Real.log (m : ℝ)) :
    let um := 1 + Real.log (m : ℝ) + Real.log (1 / g); let vm := um + Real.log (1 + etaLD)
    let ui := 1 + Real.log ((m * 2 ^ i : ℕ) : ℝ) + Real.log (1 / g)
    let vi := ui + Real.log (1 + etaLD)
    Real.log D ≤ 22 * cA * ((A + 1) * vi ^ 3 / g + etaLD * vi) →
    Real.log D ≤ (22 * cA * ((A + 1) * vm ^ 3 / g + etaLD * vm) / um ^ 3) * ui ^ 3 := by
  intro um vm ui vi hraw
  have hlogeta : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
  have humpos : 0 < um := by
    have := Real.log_nonneg ((one_le_div hg).mpr hg1); dsimp only [um]; linarith only [hlogm, this]
  have hui_ge : um ≤ ui := by
    dsimp only [um, ui]
    linarith only [Real.log_le_log (by exact_mod_cast (by omega : 0 < m))
      (by exact_mod_cast Nat.le_mul_of_pos_right m (pow_pos (by decide) i) :
        (m : ℝ) ≤ ((m * 2 ^ i : ℕ) : ℝ))]
  have huipos : 0 < ui := humpos.trans_le hui_ge
  have hvi_ratio : vi ≤ (vm / um) * ui := by
    rw [div_mul_eq_mul_div, le_div_iff₀ humpos]; dsimp only [vi, vm]
    nlinarith only [hlogeta, hui_ge]
  have hvinn : 0 ≤ vi := by dsimp only [vi]; linarith only [huipos, hlogeta]
  have hvm0 : 0 ≤ vm / um := by dsimp only [vm]; positivity
  clear_value um vm ui vi
  have hsum : (A + 1) * vi ^ 3 / g + etaLD * vi ≤
      ((A + 1) * vm ^ 3 / g + etaLD * vm) / um ^ 3 * ui ^ 3 := by
    have hcube : vi ^ 3 ≤ (vm ^ 3 / um ^ 3) * ui ^ 3 :=
      (pow_le_pow_left₀ hvinn hvi_ratio 3).trans_eq (by rw [mul_pow, div_pow])
    have h1 : ui ≤ ui ^ 3 / um ^ 2 := (le_div_iff₀ (pow_pos humpos 2)).mpr
      (by nlinarith only [pow_le_pow_left₀ humpos.le hui_ge 2, huipos])
    have hlin : vi ≤ (vm / um ^ 3) * ui ^ 3 :=
      (hvi_ratio.trans (mul_le_mul_of_nonneg_left h1 hvm0)).trans_eq
        (by rw [div_mul_div_comm, ← pow_succ', div_mul_eq_mul_div])
    linarith only [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcube
        (by linarith only [hA100] : 0 ≤ A + 1)) hg.le, mul_le_mul_of_nonneg_left hlin hLD.le,
      show (A + 1) * ((vm ^ 3 / um ^ 3) * ui ^ 3) / g + etaLD * ((vm / um ^ 3) * ui ^ 3) =
        ((A + 1) * vm ^ 3 / g + etaLD * vm) / um ^ 3 * ui ^ 3 by simp only [div_eq_mul_inv]; ring]
  exact hraw.trans ((mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 22 * cA)).trans_eq
    (by rw [← mul_assoc, ← mul_div_assoc (22 * cA)]))

private lemma ld_mixed_entropy_combine_capped
    {A Kc cA etaLD v um S rW0 rG : ℝ} {q : ℕ} (hA100 : 100 ≤ A) (hKc : 0 < Kc) (hcA : 0 < cA)
    (hLD : 0 < etaLD) (hv : 0 < v) (hveta : v ≤ etaLD) (hq2 : 2 ≤ q)
    (hrW0 : 0 < rW0) (hrG : 0 < rG) (hum1 : 1 ≤ um) :
    let b := min v (etaLD / 2); let g := min (b / 6) 1
    let g' := min (min (b / 2) (etaLD / 2) / 6) 1
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
    let u' := 1 + Real.log (q : ℝ) + Real.log (1 / g') + Real.log (1 + etaLD)
    let vm := um + Real.log (1 + etaLD)
    let Kcap : ℝ := 16 * Kc + 14872 * cA * (A + 1) * 102 ^ 3 + 54
    let V := 1 + Real.log (q : ℝ) + Real.log (1 + 1 / v) + Real.log (1 + etaLD)
    vm ≤ 102 * u → rW0 ≤ rG * Real.exp (Kc * (u' ^ 3 / g' + etaLD * u')) →
    S ≤ Real.log rW0 +
      676 * (22 * cA * ((A + 1) * vm ^ 3 / g + etaLD * vm) / um ^ 3) * um ^ 3 + 54 * Real.log 2 →
    S ≤ Real.log rG + 1500 * Kcap * ((1 + 1 / v) * V ^ 3 + etaLD * V) := by
  intro b g g' u u' vm Kcap V hvmle hWdim hraw
  have hbpos : 0 < b := lt_min hv (by positivity)
  have hgpos : 0 < g := lt_min (by positivity) zero_lt_one; have hg1 : g ≤ 1 := min_le_right _ _
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hgpos).mpr hg1)
  have hlogeta : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
  have hu1 : 1 ≤ u := by dsimp only [u]; linarith only [hlogq, hlogg, hlogeta]
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogW0 : Real.log rW0 ≤ Real.log rG + 16 * Kc * (u ^ 3 / g + etaLD * u) := by
    have hg'eq : g' = min (b / 12) 1 := by
      dsimp only [g']; rw [min_eq_left (by linarith only [min_le_right v (etaLD / 2), hbpos] :
        b / 2 ≤ etaLD / 2), show b / 2 / 6 = b / 12 by ring]
    have hg'pos : 0 < g' := by rw [hg'eq]; exact lt_min (by positivity) zero_lt_one
    have hinvg' : 1 / g' ≤ 2 / g := (div_le_div_iff₀ hg'pos hgpos).mpr (by
      rw [hg'eq]; dsimp only [g]; rcases le_total (b / 12) 1 with h12 | h12
      · rw [min_eq_left h12]; linarith only [min_le_left (b / 6) (1 : ℝ)]
      · rw [min_eq_right h12]; linarith only [min_le_right (b / 6) (1 : ℝ)])
    have hu'le : u' ≤ 2 * u := by
      have hl := Real.log_le_log (by positivity : 0 < 1 / g') hinvg'
      rw [show (2 : ℝ) / g = 2 * (1 / g) by ring, Real.log_mul (by norm_num) (by positivity)] at hl
      dsimp only [u', u]; linarith only [hl, hlog2, hlogq, hlogg, hlogeta]
    have hu'nn : 0 ≤ u' := by
      have := Real.log_nonneg ((one_le_div hg'pos).mpr (min_le_right _ _))
      dsimp only [u']; linarith only [hlogq, this, hlogeta]
    have h := Real.log_le_log hrW0 hWdim
    rw [Real.log_mul hrG.ne' (Real.exp_ne_zero _), Real.log_exp] at h
    have h1 : u' ^ 3 / g' ≤ 16 * (u ^ 3 / g) := ((div_eq_mul_one_div _ _).trans_le
      (mul_le_mul (pow_le_pow_left₀ hu'nn hu'le 3) hinvg' (by positivity) (by positivity))).trans_eq
      (by ring)
    nlinarith only [h, h1, mul_le_mul_of_nonneg_left hu'le hLD.le,
      mul_nonneg hLD.le (zero_le_one.trans hu1), hKc]
  have hcancel : 676 * (22 * cA * ((A + 1) * vm ^ 3 / g + etaLD * vm) / um ^ 3) * um ^ 3 =
      14872 * cA * ((A + 1) * vm ^ 3 / g + etaLD * vm) := by
    rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 3 (zero_lt_one.trans_le hum1).ne')]; ring
  have hvmterm : (A + 1) * vm ^ 3 / g + etaLD * vm ≤
      (A + 1) * 102 ^ 3 * (u ^ 3 / g + etaLD * u) := by
    linarith only [(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by dsimp only [vm]; linarith only [hum1, hlogeta]) hvmle 3)
        (by linarith only [hA100] : 0 ≤ A + 1)) hgpos.le).trans_eq (by ring :
          (A + 1) * (102 * u) ^ 3 / g = (A + 1) * 102 ^ 3 * (u ^ 3 / g)),
      mul_le_mul_of_nonneg_left hvmle hLD.le, mul_le_mul_of_nonneg_right
        (by nlinarith only [hA100] : (102 : ℝ) ≤ (A + 1) * 102 ^ 3)
        (mul_nonneg hLD.le (zero_le_one.trans hu1))]
  have h54 : 54 * Real.log 2 ≤ 54 * (u ^ 3 / g + etaLD * u) := by
    have h1 : 1 ≤ u ^ 3 / g :=
      (le_div_iff₀ hgpos).mpr (by linarith only [one_le_pow₀ (n := 3) hu1, hg1])
    linarith only [hlog2, h1, mul_nonneg hLD.le (zero_le_one.trans hu1)]
  have hfinal := mul_le_mul_of_nonneg_left
    (Real.uniform_bandwidth_capped_width_to_deficit hLD hv hveta hq2).2.2.2.2
    (show 0 ≤ Kcap by dsimp only [Kcap]; positivity)
  dsimp only [Kcap] at hfinal ⊢
  linarith only [hraw, hcancel, hlogW0, mul_le_mul_of_nonneg_left hvmterm (by positivity :
    0 ≤ 14872 * cA), h54, hfinal]

/-- **Bandwidth-uniform mixed-state regional entropy area law.**
One universal constant `K > 0`, quantified before `etaLD > 0`, bounds `S(ρ_J)` for every density
matrix `ρ` supported on the inner low-energy band `G (etaLD - v)` on every interval `J = [p, r)`,
in every positive local dimension `q ≥ 1`. Supporting ALVV, arXiv:1602.08828v2, Theorem `thm:al-ld`,
lines 1096–1105. -/
theorem exists_uniform_bandwidth_low_density_mixed_regional_entropy :
    ∃ K : ℝ, 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q p r : ℕ) (v : ℝ) (hq : 0 < q), p ≤ r → r ≤ L → 0 < v →
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, 0 ≤ Φ.term j), (∀ j, Φ.term j ≤ 1) →
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun j _ ↦ h0 j)).isHermitian
      let J := interval L p r
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let V := 1 + Real.log (q : ℝ) + Real.log (1 + 1 / v) + Real.log (1 + etaLD)
      ∀ (ρ : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (hρ : ρ.PosSemidef),
        ρ.trace = 1 → LinearMap.range (Matrix.toEuclideanLin ρ) ≤ G (etaLD - v) →
        vonNeumannEntropy (ManyBody.regionMatrix ρ J)
            (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin q) hρ J).isHermitian ≤
          Real.log (Module.finrank ℂ (G etaLD) : ℝ) + K * ((1 + 1 / v) * V ^ 3 + etaLD * V) := by
  classical
  obtain ⟨Kc, hKc, hcapped⟩ := exists_uniform_bandwidth_low_density_minimum_dimension_capped
  obtain ⟨A, hA100, hfamily⟩ := exists_uniform_bandwidth_regional_low_density_family
  let cA : ℝ := 6 + 2 * Real.log (A + 2)
  have hcA : 0 < cA := by
    have := Real.log_nonneg (by linarith only [hA100] : 1 ≤ A + 2)
    dsimp only [cA]; linarith only [this]
  let Kcap : ℝ := 16 * Kc + 14872 * cA * (A + 1) * 102 ^ 3 + 54
  refine ⟨1500 * Kcap, by dsimp only [Kcap]; positivity, ?_⟩
  intro etaLD hLD L q p r v hq hpr hrL hv Φ h0 h1 config H hRaw J G V ρ hρ hρ1 hsupp
  let : Nonempty (Fin L → Fin q) := config
  by_cases hq2 : 2 ≤ q
  · by_cases hveta : v ≤ etaLD
    · let beta := fun _ : Fin L ↦ Fin q; let Tm := actualRegionSplit beta J
      let b := min v (etaLD / 2); let g := min (b / 6) 1; let m := q * ⌈Real.exp 100⌉₊
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
      have hb : 0 < b := lt_min hv (by positivity); have hbv : b ≤ v := min_le_left _ _
      have hbcap : b ≤ etaLD / 2 := min_le_right _ _; have hw : 0 < b / 6 := by positivity
      have hg : 0 < g := lt_min hw zero_lt_one; have hg1 : g ≤ 1 := min_le_right _ _
      have hG {a c : ℝ} (hac : a ≤ c) : G a ≤ G c := Submodule.spectralSpanLE_mono_cutoff
        hRaw.eigenvectorBasis hRaw.eigenvalues (by linarith only [hac])
      obtain ⟨W0, hWdim, hW0⟩ :=
        hcapped etaLD hLD L q p r (b / 2) hq2 hpr hrL (by positivity) Φ h0 h1
      obtain ⟨ψ0, hψ0G, hψ0ne⟩ := (Submodule.ne_bot_iff _).mp
        (ne_bot_of_trace_one_range_le hρ1 hsupp)
      have hr0 : 1 ≤ Module.finrank ℂ W0 := Submodule.one_le_finrank_iff.mpr
        (Submodule.isViable_ne_bot_of_target_ne_bot hW0 (by norm_num)
          ((Submodule.ne_bot_iff _).mpr ⟨Tm ψ0, ⟨ψ0, hG (by linarith only [hbv, hb]) hψ0G, rfl⟩,
            fun hz ↦ hψ0ne (Tm.injective (by rw [hz, map_zero]))⟩))
      have hrR : (0 : ℝ) < Module.finrank ℂ (G etaLD) := by
        exact_mod_cast (Submodule.one_le_finrank_iff.mpr
          ((Submodule.ne_bot_iff _).mpr ⟨ψ0, hG (by linarith only [hv]) hψ0G, hψ0ne⟩))
      obtain ⟨hqm, hm, hlogm, hlogmup⟩ := Real.regularized_filter_count_base_bounds q hq2
      let ellD : ℕ → ℕ := fun i ↦ ⌈A * (1 + Real.log ((m * 2 ^ i : ℕ) : ℝ) + Real.log (1 / g) +
        Real.log (1 + etaLD)) ^ 2 / g + etaLD⌉₊
      let D : ℕ → ℕ := fun i ↦ ((m * 2 ^ i) * ellD i ^ 2) ^ (22 * ellD i)
      let um := 1 + Real.log (m : ℝ) + Real.log (1 / g); let vm := um + Real.log (1 + etaLD)
      have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).mpr hg1)
      have hlogeta : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
      have hum1 : 1 ≤ um := by dsimp only [um]; linarith only [hlogm, hlogg]
      have hvmle : vm ≤ 102 * u := by
        have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q) : (1 : ℝ) ≤ q)
        dsimp only [vm, um, u]; linarith only [hlogmup, this, hlogg, hlogeta]
      let Keff : ℝ := 22 * cA * ((A + 1) * vm ^ 3 / g + etaLD * vm) / um ^ 3
      have hKeff : 0 ≤ Keff := by
        have : 0 ≤ vm := by dsimp only [vm]; linarith only [hum1, hlogeta]
        dsimp only [Keff]; positivity
      have hcounts (i : ℕ) : 1 ≤ D i ∧ 2 ^ i ≤ D i ∧ Real.log (D i : ℝ) ≤
          Keff * (1 + Real.log ((m * 2 ^ i : ℕ) : ℝ) + Real.log (1 / g)) ^ 3 := by
        obtain ⟨hell, hlog, _⟩ :=
          hfamily etaLD hLD L q m p r i (b / 6) hq2 hqm hpr hrL hw Φ h0 h1
        have hell' : 21 ≤ ellD i := hell
        have htwoD : 2 ^ i ≤ D i := by
          have h1 : 2 ^ i ≤ m * 2 ^ i := by
            simpa only [mul_comm] using Nat.le_mul_of_pos_right (2 ^ i) (by omega : 0 < m)
          exact (h1.trans (Nat.le_mul_of_pos_right _ (pow_pos ((by decide : 1 ≤ 21).trans hell')
            2))).trans (Nat.le_self_pow (by omega : 22 * ellD i ≠ 0) _)
        exact ⟨(Nat.one_le_pow i 2 (by decide)).trans htwoD, htwoD,
          ld_mixed_log_count_le_Keff_cube hA100 hcA hLD hg hg1 hm hlogm hlog⟩
      obtain ⟨hp, hsum, hentropy, htailOfViable⟩ := mixed_cut_spectral_probability
        (ManyBody.cutEquiv beta J) Tm (actualRegionSplit_symm_eq beta J)
        (G (etaLD - v)) hρ hρ1 hsupp
      let hρJ := ManyBody.regionMatrix_posSemidef beta hρ J
      have htail (i : ℕ) (_ : i < Fintype.card (ManyBody.RegionConfig beta J)) :
          (∑ a ∈ Finset.univ.filter
            (fun a : Fin (Fintype.card (ManyBody.RegionConfig beta J)) ↦
              Module.finrank ℂ W0 * D 0 ^ 24 * D i ^ 2 ≤ a.val), hρJ.isHermitian.eigenvalues₀ a) ≤
            1 / (2 : ℝ) ^ (i + 1) := by
        obtain ⟨_hell, _hlog, Fops, hF⟩ :=
          hfamily etaLD hLD L q m p r i (b / 6) hq2 hqm hpr hrL hw Φ h0 h1
        obtain ⟨Tlo, Thi, Delta, _hle, hupper, hlower, _hDelta, hbudget, himprove⟩ :=
          hF (etaLD - b / 2) (by linarith only [hbcap, hb]) (by linarith only [hb])
        have hx : (0 : ℝ) < 2 ^ i := pow_pos (by norm_num) i
        have hnu : (1 / 200 : ℝ) / 2 ^ (4 * i) ≤ 1 / (200 * (2 : ℝ) ^ i) :=
          (div_le_div_of_nonneg_left (by norm_num) hx
            (pow_le_pow_right₀ (by norm_num) (by omega : i ≤ 4 * i))).trans_eq (by field_simp)
        obtain ⟨hdim, hrawV⟩ := himprove W0 (1 / 25)
          ((Submodule.IsCloseTo.trans hW0 ((Submodule.isCloseTo_map_iff Tm).mpr hupper)
            (by norm_num)).of_le (by
              have := div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 200)
                (one_le_pow₀ (n := 4 * i) (by norm_num : (1 : ℝ) ≤ 2))
              linarith only [this])) (by norm_num)
        have hshrink : Delta / (1 - (1 / 25 : ℝ)) ^ 2 ≤ 1 / (8 * (2 : ℝ) ^ i) := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat, show (0.04 : ℝ) = 1 / 25 by norm_num] using
            Submodule.improving_error_le_inverse_scale (2 ^ i) (D i) Delta
              (Nat.one_le_pow i 2 (by decide)) (hcounts i).2.1
              (by simpa only [show (0.00001 : ℝ) = 1 / 100000 by norm_num] using hbudget)
        have hVb : Submodule.IsViable (1 / (2 : ℝ) ^ (i + 1))
            (⨆ j : Fin (D i ^ 2), W0.map (Fops j).toLinearMap)
            ((G (etaLD - b)).map Tm.toLinearEquiv.toLinearMap) :=
          (Submodule.IsCloseTo.trans (hrawV.of_le hshrink)
            ((Submodule.isCloseTo_map_iff Tm).mpr (by
              simpa only [G, show minEigenvalue hRaw + (etaLD - b / 2) - 3 * (b / 6) =
                minEigenvalue hRaw + (etaLD - b) by ring] using hlower))
            (by positivity)).of_le (by
              have h1 : 2 * (1 / (8 * (2 : ℝ) ^ i) + 1 / (200 * (2 : ℝ) ^ i)) ≤ 1 / 2 ^ (i + 1) :=
                by rw [pow_succ]; field_simp; norm_num
              linarith only [hnu, h1])
        have hstep : Module.finrank ℂ W0 ≤ Module.finrank ℂ W0 * D 0 ^ 24 := by
          simpa only [mul_one] using Nat.mul_le_mul_left (Module.finrank ℂ W0)
            (Nat.one_le_pow 24 (D 0) (hcounts 0).1)
        exact (htailOfViable _ _ _
          ((hdim.trans_eq (Nat.mul_comm _ _)).trans (Nat.mul_le_mul_right (D i ^ 2) hstep))
          (hVb.of_target_le (Submodule.map_mono
            (hG (a := etaLD - v) (c := etaLD - b) (by linarith only [hbv]))))).2
      exact ld_mixed_entropy_combine_capped hA100 hKc hcA hLD hv hveta hq2
        (Nat.cast_pos.mpr (by omega)) hrR hum1 hvmle hWdim
        (hentropy.symm ▸ Entropy.probabilityEntropy_le_of_logarithmic_rank_tail_bounds m
          (Module.finrank ℂ W0) g Keff D hm hr0 hg hg1 hKeff
          (fun i ↦ (hcounts i).1) (fun i ↦ (hcounts i).2.2) _ hp hsum htail)
    · exact False.elim (ne_bot_of_trace_one_range_le hρ1 hsupp
        (Submodule.span_eq_bot.mpr fun _ ⟨i, hi, _⟩ ↦ False.elim (by
          change hRaw.eigenvalues i ≤ minEigenvalue hRaw + (etaLD - v) at hi
          linarith only [hi, minEigenvalue_le hRaw i, lt_of_not_ge hveta])))
  · obtain rfl : q = 1 := by omega
    rw [vonNeumannEntropy_eq_zero_of_rank_le_one
      (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin 1) hρ J)
      (by rw [ManyBody.trace_regionMatrix, hρ1])
      ((Matrix.rank_le_card_width _).trans_eq (by simp [ManyBody.RegionConfig]))]
    have hVnn : 0 ≤ V := by
      simp only [V, Nat.cast_one, Real.log_one, add_zero]
      linarith only [Real.log_nonneg (by linarith only [one_div_pos.mpr hv] : 1 ≤ 1 + 1 / v),
        Real.log_nonneg (by linarith only [hLD] : 1 ≤ 1 + etaLD)]
    exact add_nonneg (Real.log_natCast_nonneg _) (by dsimp only [Kcap]; positivity)

/-- **Bandwidth-uniform mutual-information area law for the maximally mixed inner low-energy band.**
One universal constant `K > 0` before `etaLD > 0` bounds prefix/suffix and interior-interval
mutual information of `ρ_in = (dim G(etaLD - v))⁻¹ • P_{G(etaLD - v)}` for `q ≥ 1, 0 < v ≤ etaLD`.
Supporting ALVV, arXiv:1602.08828v2, Theorem `thm:al-ld`, lines 1096–1105. -/
theorem exists_uniform_bandwidth_low_density_maximallyMixed_mutualInformation :
    ∃ K : ℝ, 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q : ℕ) (v : ℝ) (hq : 0 < q), 0 < v → v ≤ etaLD →
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, 0 ≤ Φ.term j), (∀ j, Φ.term j ≤ 1) →
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun j _ ↦ h0 j)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let rInner := Module.finrank ℂ (G (etaLD - v)); let rOuter := Module.finrank ℂ (G etaLD)
      let V := 1 + Real.log (q : ℝ) + Real.log (1 + 1 / v) + Real.log (1 + etaLD)
      let ρIn : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
        ((rInner : ℂ)⁻¹) • (G (etaLD - v)).starProjectionMatrix
      ∃ hρIn : ρIn.PosSemidef, ρIn.trace = 1 ∧
        vonNeumannEntropy ρIn hρIn.isHermitian = Real.log (rInner : ℝ) ∧
        let S := fun R ↦ vonNeumannEntropy (ManyBody.regionMatrix ρIn R)
          (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin q) hρIn R).isHermitian
        (∀ k : ℕ, k ≤ L → S (interval L 0 k) + S (interval L k L) -
            vonNeumannEntropy ρIn hρIn.isHermitian ≤ 2 * Real.log (rOuter : ℝ) -
              Real.log (rInner : ℝ) + 2 * K * ((1 + 1 / v) * V ^ 3 + etaLD * V)) ∧
        (∀ p r' : ℕ, p ≤ r' → r' ≤ L → S (interval L p r') + S (interval L p r')ᶜ -
            vonNeumannEntropy ρIn hρIn.isHermitian ≤ 3 * Real.log (rOuter : ℝ) -
              Real.log (rInner : ℝ) + 3 * K * ((1 + 1 / v) * V ^ 3 + etaLD * V)) := by
  obtain ⟨K, hK, hmix⟩ := exists_uniform_bandwidth_low_density_mixed_regional_entropy
  refine ⟨K, hK, ?_⟩
  intro etaLD hLD L q v hq hv hveta Φ h0 h1 config H hRaw G rInner rOuter V ρIn
  let : Nonempty (Fin L → Fin q) := config
  have hGinne : G (etaLD - v) ≠ ⊥ := by
    obtain ⟨i, hi⟩ := minEigenvalue_achieved hRaw
    exact hRaw.spectralSpanLE_ne_bot_of_mem_spectrum
      (by simpa only [hi] using hRaw.eigenvalues_mem_spectrum_real i) (by linarith only [hveta])
  obtain ⟨hρIn, hρIn1, hentIn, hpref, hinter⟩ :=
    maximallyMixed_mutualInformation_of_interval_bound (G (etaLD - v)) hGinne
      (Real.log (rOuter : ℝ) + K * ((1 + 1 / v) * V ^ 3 + etaLD * V))
      (fun ρ hρ hρ1 hsupp p r' hpr hrL ↦
        hmix etaLD hLD L q p r' v hq hpr hrL hv Φ h0 h1 ρ hρ hρ1 hsupp)
  exact ⟨hρIn, hρIn1, hentIn, fun k hkL ↦ (hpref k hkL).trans_eq (by ring),
    fun p r' hpr hrL ↦ (hinter p r' hpr hrL).trans_eq (by ring)⟩
end UniformBandwidthLDMixedStateEntropy
end TNLean.MPS.AreaLaw
