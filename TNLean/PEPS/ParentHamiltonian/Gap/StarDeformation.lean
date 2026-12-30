/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.AnticommutatorBound
import TNLean.PEPS.ParentHamiltonian.Gap.StarGap
import QICLean.Analysis.Projection.CommutingProjectionProduct
import QICLean.Analysis.Projection.MatrixStarProjection
import QICLean.Analysis.Projection.Geometry
import Mathlib.Analysis.InnerProductSpace.Positive
import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.ManyBody.Sites.Twirl
import QICLean.Analysis.Support.ProjectionOrder
import QICLean.Spectral.Gap.PositiveComparisonGap

/-!
# A local filter on the common site of a star

For a commuting family of constraints with pairwise intersections of size at most
one, apply an invertible filter to every site. The new positive terms may be any
operators with the prescribed excited spaces and a common local gap lower bound.
In the star of a site \(v\), all filters away from \(v\) preserve commutation of the
constraints. The loss in that star thus depends only on the condition number at \(v\).
For edges the resulting bound stays positive whenever the squared condition numbers
are bounded strictly below two, independently of the degree.

Compare Schuch, Pérez-García and Cirac, arXiv:1010.3732, Appendix on robustness
of the two-dimensional gap. Here the gap concerns the orthogonal projections onto
the deformed ranges.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace ComplexOrder MatrixOrder

namespace TNLean.PEPS

variable {ι n : Type*} [Fintype n] [DecidableEq n]

private lemma expansion_bounds {T : Matrix n n ℂ} (hT : T.IsHermitian)
    {q : ℝ} (h1 : 1 ≤ T * T) (h2 : T * T ≤ q⁻¹ • 1)
    (x : EuclideanSpace ℂ n) :
    ‖x‖ ^ 2 ≤ ‖toEuclideanLin T x‖ ^ 2 ∧
      ‖toEuclideanLin T x‖ ^ 2 ≤ q⁻¹ * ‖x‖ ^ 2 := by
  have hsymm := isSymmetric_toEuclideanLin_iff.mpr hT
  have hlow := (isPositive_toEuclideanLin_iff.mpr (le_iff.mp h1)).re_inner_nonneg_right x
  have hupp := (isPositive_toEuclideanLin_iff.mpr (le_iff.mp h2)).re_inner_nonneg_right x
  rw [← Complex.coe_smul] at hupp
  simp only [map_sub, map_smul, toLpLin_mul 2 2 2, toLpLin_one, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply, inner_sub_right,
    inner_smul_right, ← hsymm x (toEuclideanLin T x), map_sub, sub_nonneg,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.re_to_complex,
    Complex.re_ofReal_mul] at hlow hupp
  exact ⟨hlow, hupp⟩

private lemma commuting_range_projections {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {S T : E →ₗ[ℂ] E}
    (hT : T.IsSymmetric) (hc : Commute S T) :
    Commute S.kerᗮ.starProjection.toLinearMap T.kerᗮ.starProjection.toLinearMap := by
  have h : Commute S.ker.starProjection.toLinearMap T.ker.starProjection.toLinearMap :=
    hT.kernelProjection_commute_of_commute hc.eq
  have he (U : Submodule ℂ E) :
      Uᗮ.starProjection.toLinearMap = 1 - U.starProjection.toLinearMap :=
    LinearMap.ext fun x ↦ U.starProjection_orthogonal_val x
  rw [he, he]
  exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right h)

/-- The projections onto ranges transformed by a common congruence have a
gap controlled by the condition number of that congruence. -/
private lemma star_gap_conjugated (s : Finset ι) (T : Matrix n n ℂ)
    (P B : ι → Matrix n n ℂ) (hP : ∀ i ∈ s, IsStarProjection (P i))
    (hB : ∀ i ∈ s, (B i).IsHermitian)
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (B i) (B j))
    (hk : ∀ i ∈ s, (toEuclideanLin (P i)).ker = (toEuclideanLin (T * B i * T)).ker)
    {q g : ℝ} (hq : 0 < q) (hg : 0 ≤ g) (hT : T.IsHermitian)
    (h1 : 1 ≤ T * T) (h2 : T * T ≤ q⁻¹ • 1)
    (hcard : g * ((s.card : ℝ) - 1 + q) ≤ s.card * q)
    (v : EuclideanSpace ℂ n) :
    g * ∑ i ∈ s, ‖toEuclideanLin (P i) v‖ ^ 2 ≤
      ‖∑ i ∈ s, toEuclideanLin (P i) v‖ ^ 2 := by
  let A := toEuclideanLin T
  have ha := expansion_bounds hT h1 h2
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h := (ha x).1
    rw [show toEuclideanLin T x = 0 from hx, norm_zero, zero_pow two_ne_zero] at h
    exact norm_eq_zero.mp (by nlinarith only [h])
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  let e := LinearEquiv.ofBijective A ⟨hinj, hsurj⟩
  let Q i := (toEuclideanLin (B i)).kerᗮ.starProjection.toLinearMap
  refine star_gap_of_commuting_ranges s (fun i ↦ toEuclideanLin (P i)) Q e.symm.toLinearMap
    (fun i hi ↦ isSymmetricProjection_toEuclideanLin_iff.mpr (hP i hi))
    (fun i _ ↦ Submodule.isSymmetricProjection_starProjection _) ?_ ?_ hq hg ?_ hcard v
  · intro i hi j hj
    exact commuting_range_projections (isSymmetric_toEuclideanLin_iff.mpr (hB j hj))
      ((hc i hi j hj).map (toLpLinAlgEquiv 2))
  · intro i hi
    have hs := (isSymmetricProjection_toEuclideanLin_iff.mpr (hP i hi)).isSymmetric
    have htb : (T * B i * T).IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hT.eq, (hB i hi).eq, Matrix.mul_assoc]
    have hbs := isSymmetric_toEuclideanLin_iff.mpr (hB i hi)
    have hR : (toEuclideanLin (P i)).range = (toEuclideanLin (T * B i * T)).range := by
      rw [← hs.adjoint_eq, ← LinearMap.orthogonal_ker, hk i hi,
        LinearMap.orthogonal_ker, (isSymmetric_toEuclideanLin_iff.mpr htb).adjoint_eq]
    rw [hR, toLpLin_mul 2 2 2, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr hsurj), toLpLin_mul 2 2 2, LinearMap.range_comp,
      ← Submodule.map_comp]
    change Submodule.map (e.symm.toLinearMap.comp e.toLinearMap) _ =
      LinearMap.range (toEuclideanLin (B i)).kerᗮ.starProjection.toLinearMap
    rw [LinearEquiv.symm_comp, Submodule.map_id, Submodule.range_starProjection,
      LinearMap.orthogonal_ker, hbs.adjoint_eq]
  · intro x
    have h := ha (e.symm x)
    rw [show toEuclideanLin T (e.symm x) = x from e.apply_symm_apply _] at h
    exact ⟨(le_inv_mul_iff₀ hq).mp h.2, h.1⟩

private lemma projection_sum_square [Fintype ι] (P : ι → Matrix n n ℂ)
    (hP : ∀ i, IsStarProjection (P i)) {γ : ℝ}
    (hq : ∀ x, γ * ∑ i, ‖toEuclideanLin (P i) x‖ ^ 2 ≤ ‖∑ i, toEuclideanLin (P i) x‖ ^ 2) :
    γ • ∑ i, P i ≤ (∑ i, P i) * ∑ i, P i := by
  let H := ∑ i, P i
  have hH : H.IsHermitian :=
    (nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun i _ ↦ (hP i).nonneg)).isHermitian
  have hs : (H * H - γ • H).IsHermitian := by
    apply IsHermitian.sub _ (hH.smul (by simp [IsSelfAdjoint]))
    rw [IsHermitian, conjTranspose_mul, hH.eq]
  refine le_iff.mpr (isPositive_toEuclideanLin_iff.mp
    ⟨isSymmetric_toEuclideanLin_iff.mpr hs, fun x ↦ ?_⟩)
  change 0 ≤ RCLike.re ⟪toEuclideanLin (H * H - γ • H) x, x⟫_ℂ
  rw [← Complex.coe_smul, map_sub, map_smul, toLpLin_mul 2 2 2, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, inner_sub_left, inner_smul_left,
    Complex.conj_ofReal, (isSymmetric_toEuclideanLin_iff.mpr hH) _ _]
  have hdiag (i : ι) : RCLike.re ⟪toEuclideanLin (P i) x, x⟫_ℂ =
      ‖toEuclideanLin (P i) x‖ ^ 2 := by
    rw [← (isSymmetricProjection_toEuclideanLin_iff.mpr (hP i)).re_inner_apply_apply_self,
      inner_self_eq_norm_sq]
  rw [map_sub, sub_nonneg, inner_self_eq_norm_sq, RCLike.re_to_complex, Complex.re_ofReal_mul]
  simp only [H, map_sum, LinearMap.sum_apply, sum_inner, Complex.re_sum]
  simpa only [RCLike.re_to_complex] using (show
    γ * ∑ i, RCLike.re ⟪toEuclideanLin (P i) x, x⟫_ℂ ≤
      ‖∑ i, toEuclideanLin (P i) x‖ ^ 2 by simp_rw [hdiag]; exact hq x)

section Sites

variable {V α : Type*} [Fintype ι] [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]

private lemma ker_supportProjection {H : Matrix n n ℂ} (hH : H.PosSemidef) :
    (toEuclideanLin hH.supportProj).ker = (toEuclideanLin H).ker := by
  ext x
  simp only [← ManyBody.groundSpace_zero, ManyBody.mem_groundSpace_iff_mulVec,
    Complex.ofReal_zero, zero_smul]
  refine ⟨fun hx ↦ ?_, hH.supportProj_mulVec_eq_zero_of_mulVec_eq_zero _⟩
  rw [← hH.mul_supportProj_self, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

/-- When all positive terms have gap at least `c`, their sum inherits `c` times
the gap of their range projections. -/
private lemma transfer_sum_gap (H : ι → Matrix n n ℂ) (hH : ∀ i, (H i).PosSemidef)
    {c γ : ℝ} (hc : 0 < c) (hcH : ∀ i, c • H i ≤ H i * H i)
    (hs : γ • ∑ i, (hH i).supportProj ≤ (∑ i, (hH i).supportProj) * ∑ i, (hH i).supportProj) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (toEuclideanLin (∑ i, H i)) μ →
      μ = 0 ∨ ((c * γ : ℝ) : ℂ) ≤ μ := by
  let Q i := (hH i).supportProj
  have hp : 0 ≤ c • ∑ i, Q i := smul_nonneg hc.le
    (Finset.sum_nonneg fun i _ ↦ (hH i).isHermitian.isStarProjection_supportProj.nonneg)
  refine ManyBody.forall_hasEigenvalue_of_le (nonneg_iff_posSemidef.mp hp) ?_ ?_ ?_
  · rw [Finset.smul_sum]
    refine Finset.sum_le_sum fun i _ ↦
      (hH i).isHermitian.smul_supportProj_le_of_spectral_gap ?_
    intro μ hμ
    rw [(hH i).isHermitian.spectrum_real_eq_range_eigenvalues] at hμ
    obtain ⟨j, rfl⟩ := hμ
    exact_mod_cast eq_zero_or_le_of_hasEigenvalue_of_smul_le_mul_self (hH i).nonneg
      (hcH i) ((hH i).isHermitian.hasEigenvalue_toEuclideanLin_iff.mpr ⟨j, rfl⟩)
  · intro x hx
    rw [ManyBody.mem_groundSpace_iff_mulVec, Complex.ofReal_zero, zero_smul] at hx ⊢
    rw [smul_mulVec] at hx
    exact (PosSemidef.sum_supportProj_mulVec_eq_zero_iff hH _).mp
      ((smul_eq_zero.mp hx).resolve_left hc.ne')
  · intro μ hμ
    refine eq_zero_or_le_of_hasEigenvalue_of_smul_le_mul_self hp ?_ hμ
    rw [smul_mul_smul_comm, smul_smul, mul_right_comm, ← smul_smul]
    exact smul_le_smul_of_nonneg_left hs (mul_self_nonneg c)

omit [Fintype V] in
private lemma disjoint_erase_of_card_inter_le {D E : Finset V} {v : V}
    (h : (D ∩ E).card ≤ 1) (hv : v ∈ D) (hw : v ∈ E) : Disjoint (D.erase v) E := by
  refine Finset.disjoint_left.mpr fun w hd he ↦ ?_
  exact (Finset.mem_erase.mp hd).1 (Finset.card_le_one.mp h w
    (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hd).2, he⟩) v (Finset.mem_inter.mpr ⟨hv, hw⟩))

private lemma star_factorization (T : V → Matrix α α ℂ) {D : Finset V} {v : V} (hv : v ∈ D)
    (K : Matrix (V → α) (V → α) ℂ) :
    productOn T D * K * productOn T D = ManyBody.placeAt (X := fun _ ↦ α) v (T v) *
      (productOn T (D.erase v) * K * productOn T (D.erase v)) *
        ManyBody.placeAt (X := fun _ ↦ α) v (T v) := by
  have hone : ManyBody.placeAt (X := fun _ ↦ α) v (T v) = productOn T {v} := by
    rw [ManyBody.placeAt_eq_piKronecker, productOn]
    congr 1
    funext w
    by_cases h : w = v
    · subst w
      simp
    · simp [h]
  have hd : Disjoint {v} (D.erase v) := Finset.disjoint_singleton_left.mpr
    (Finset.notMem_erase _ _)
  have h1 : productOn T {v} * productOn T (D.erase v) = productOn T D := by
    rw [productOn_mul_productOn_of_disjoint T hd, ← Finset.insert_eq, Finset.insert_erase hv]
  have h2 := (commute_productOn T (D.erase v) {v}).eq.trans h1
  rw [hone, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1,
    Matrix.mul_assoc _ (productOn T (D.erase v)), h2]

/-- **Positive terms with locally deformed commuting ranges.**
For terms supported on sets meeting pairwise at most once, let \(P_i\) be positive
with gap at least \(c\) and the same range as \(T_{D_i}K_iT_{D_i}\), where the Hermitian
\(K_i\) commute and \(I\le T_v^2\le q_v^{-1}I\). Write \(n_v\) for the number of terms meeting
\(v\). One can take \(g_v=n_vq_v/(n_v-1+q_v)\) at each nonisolated vertex.
Every nonzero eigenvalue of the sum is at least
\(c(1-\max_i\sum_{v\in D_i}(1-g_v))\). -/
theorem forall_hasEigenvalue_sum_of_local_filters (D : ι → Finset V)
    (hD : ∀ i j, i ≠ j → (D i ∩ D j).card ≤ 1)
    (P K : ι → Matrix (V → α) (V → α) ℂ)
    (hP : ∀ i, (P i).PosSemidef)
    {c : ℝ} (hc0 : 0 < c) (hcP : ∀ i, c • P i ≤ P i * P i)
    (hK : ∀ i, (K i).IsHermitian)
    (hPs : ∀ i, P i ∈ ManyBody.supportedOperators (fun _ ↦ α) (D i))
    (hKs : ∀ i, K i ∈ ManyBody.supportedOperators (fun _ ↦ α) (D i))
    (hc : ∀ i j, Commute (K i) (K j))
    (T : V → Matrix α α ℂ) (hT : ∀ v, (T v).IsHermitian)
    (hk : ∀ i, (toEuclideanLin (P i)).ker =
      (toEuclideanLin (productOn T (D i) * K i * productOn T (D i))).ker)
    (q g : V → ℝ) (hq : ∀ v, 0 < q v) (hg : ∀ v, 0 ≤ g v)
    (h1 : ∀ v, 1 ≤ T v * T v) (h2 : ∀ v, T v * T v ≤ (q v)⁻¹ • 1)
    (hcard : ∀ v, let n := ((Finset.univ.filter (v ∈ D ·)).card : ℝ)
                  g v * (n - 1 + q v) ≤ n * q v)
    {γ : ℝ} (hγ : ∀ i, γ + ((D i).card - 1 : ℝ) ≤ ∑ v ∈ D i, g v) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (toEuclideanLin (∑ i, P i)) μ →
      μ = 0 ∨ ((c * γ : ℝ) : ℂ) ≤ μ := by
  let Q i := (hP i).supportProj
  have hQ (i) : IsStarProjection (Q i) := (hP i).isHermitian.isStarProjection_supportProj
  have hQs (i) : Q i ∈ ManyBody.supportedOperators (fun _ ↦ α) (D i) :=
    ManyBody.supportProj_mem_supportedOperators (hP i).isHermitian (hPs i)
  refine transfer_sum_gap P hP hc0 hcP (projection_sum_square Q hQ
    (gap_of_star_gaps D (fun i ↦ toEuclideanLin (Q i))
      (fun i ↦ isSymmetricProjection_toEuclideanLin_iff.mpr (hQ i)) hD
      (fun i j hd ↦ (ManyBody.commute_of_mem_supportedOperators_of_disjoint
        (hQs i) (hQs j) hd).map (toLpLinAlgEquiv 2)) g hγ ?_))
  intro v x
  let S i := productOn T ((D i).erase v)
  let B i := S i * K i * S i
  have hS (i) := isHermitian_productOn hT ((D i).erase v)
  have hB (i) : (B i).IsHermitian := by
    simp only [B, S, IsHermitian, conjTranspose_mul, (hS i).eq, (hK i).eq, Matrix.mul_assoc]
  have hc' (i) (hi : v ∈ D i) (j) (hj : v ∈ D j) (hne : i ≠ j) : Commute (S i) (K j) :=
    ManyBody.commute_of_mem_supportedOperators_of_disjoint (productOn_mem_supportedOperators _ _)
      (hKs j) (disjoint_erase_of_card_inter_le (hD i j hne) hi hj)
  have hcomm (i) (hi : v ∈ D i) (j) (hj : v ∈ D j) : Commute (B i) (B j) := by
    by_cases he : i = j
    · subst j
      exact Commute.refl _
    have hs : Commute (S i) (S j) := commute_productOn _ _ _
    have hleft : Commute (S i) (B j) := (hs.mul_right (hc' i hi j hj he)).mul_right hs
    have hright := (hc' j hj i hi (Ne.symm he)).symm
    exact (hleft.mul_left ((hright.mul_right (hc i j)).mul_right hright)).mul_left hleft
  refine star_gap_conjugated _ (ManyBody.placeAt (X := fun _ ↦ α) v (T v)) Q B
    (fun i _ ↦ hQ i) (fun i _ ↦ hB i)
    (fun i hi j hj ↦ hcomm i (Finset.mem_filter.mp hi).2 j (Finset.mem_filter.mp hj).2)
    (fun i hi ↦ ?_) (hq v) (hg v) (ManyBody.isHermitian_placeAt (hT v)) ?_ ?_ (hcard v) x
  · rw [show (toEuclideanLin (Q i)).ker = _ from ker_supportProjection (hP i),
      hk, star_factorization T (Finset.mem_filter.mp hi).2]
  · rw [← ManyBody.placeAt_mul, ← ManyBody.placeAt_one (X := fun _ : V ↦ α) v]
    exact ManyBody.placeAt_le_placeAt (h1 v)
  · have h := ManyBody.placeAt_le_placeAt (X := fun _ : V ↦ α) (v := v) (h2 v)
    rwa [ManyBody.placeAt_mul, ← Complex.coe_smul, ManyBody.placeAt_smul,
      ManyBody.placeAt_one, Complex.coe_smul] at h

end Sites

end TNLean.PEPS
