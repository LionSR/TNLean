/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Entropy.Cut.RightLocalLift
public import TNLean.MPS.Tensor.VaryingBond.OpenMPS
public import QICLean.Analysis.Subspace.ViableSubspace
import TNLean.MPS.Tensor.VaryingBond.SequentialTruncation
import TNLean.Algebra.RegionTensorCoordinates
import TNLean.MPS.Tensor.VaryingBond.OpenMPSRank
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank
import QICLean.Analysis.Real.LogRankRounding

/-!
# One normalized sequential MPS from actual marginal tails

The regional overlap-to-tail estimate uses the actual vectors and marginal
spectra. The uniform normalized approximation is an active specialization
of the sequential construction with variable cut ranks. No spectral gap
or independent area law is used. The same helpers therefore serve both
the gapped and buffered low-energy approximations.

The construction projects onto the leading marginal eigenspaces in sequence
and normalizes the one resulting vector. It supports ALVV,
arXiv:1602.08828v2, fixed-cut to global approximation at lines 1080–1086
and the low-density conclusion at lines 1096–1105.

## One normalized MPS with a sharper designated cut

The designated cut and the remaining cuts have different rank and mass
budgets. One actual sequential product of their leading marginal projections
retains both bounds after normalization. Boundary cuts need no projection:
their coefficient matrix has rank at most one.

This supplies the simultaneous approximation reading of ALVV,
arXiv:1602.08828v2, Theorem `thm:al-ld`, lines 1096–1105.

## From fixed-cut approximations to one state and to a basis

`exists_unit_mps_of_prefix_log_rank` starts from approximations at each prefix cut whose
logarithmic Schmidt rank is bounded by a function of the accuracy, and
`exists_orthonormal_mps_basis_of_single_vector_mps` starts from approximations of the unit vectors
of a subspace. The gapped and the low-density approximations both follow from these two statements.
-/

@[expose] public section

open ManyBody (interval)

section

open ManyBody (interval)

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace Matrix

namespace TNLean.MPS.AreaLaw

/-- The actual normalized regional rank approximant controls the original
marginal's missing leading mass.
This is the Ky Fan step in ALVV, arXiv:1602.08828v2, proof of Theorem 4.9,
source lines 1080–1086. -/
theorem one_sub_regional_kyFanNorm_le_twice_error
    {L q : ℕ} (J : Finset (Fin L))
    (ψ φ : EuclideanSpace ℂ (Fin L → Fin q)) (hφ : ‖φ‖ = 1)
    (delta : ℝ) (hdelta1 : delta ≤ 1) (D : ℕ) :
    let e := Entropy.regionConfigurationSplit q J
    Matrix.schmidtRank (WithLp.ofLp (e φ)) ≤ D →
    1 - delta ≤ ‖⟪φ, ψ⟫_ℂ‖ →
    1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q) J ψ).kyFanNorm D ≤
      2 * delta := by
  intro e hrank hoverlap
  have hφe : ‖e φ‖ = 1 := by simpa only [LinearIsometryEquiv.norm_map] using hφ
  have hinner : ‖⟪e ψ, e φ⟫_ℂ‖ = ‖⟪φ, ψ⟫_ℂ‖ := by
    rw [e.inner_map_map, norm_inner_symm]
  have hmass := Matrix.normSq_inner_le_kyFanNorm (e ψ) (e φ) hφe D hrank
  rw [hinner] at hmass
  have hactual : Matrix.schmidtCoeffMatrix (WithLp.ofLp (e ψ)) *
      (Matrix.schmidtCoeffMatrix (WithLp.ofLp (e ψ)))ᴴ = ManyBody.regionState ψ J :=
    Entropy.schmidtCoeffMatrix_regionConfigurationSplit_mul_conjTranspose J ψ
  have hmass' : ‖⟪φ, ψ⟫_ℂ‖ ^ 2 ≤
      (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q) J ψ).kyFanNorm D := by
    simpa only [hactual] using hmass
  have hsquare := pow_le_pow_left₀ (by linarith only [hdelta1] : 0 ≤ 1 - delta) hoverlap 2
  linarith only [hsquare, hmass', sq_nonneg delta]

/-- Uniform missing marginal mass gives one normalized sequential matrix
product state, rather than a collection of cut-dependent vectors. Auxiliary
to ALVV, arXiv:1602.08828v2, Theorem 4.9, source line 1086; the product estimate
is Verstraete--Cirac Proposition 7.1 in the one-dimensional note. -/
theorem exists_unit_mps_of_uniform_prefix_mass
    {L q : ℕ} (ψ : EuclideanSpace ℂ (Fin L → Fin q)) (hψ : ‖ψ‖ = 1)
    (D : ℕ) (delta : ℝ) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (htail : ∀ k ∈ Finset.Ico 1 L,
      1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
        (interval L 0 k) ψ).kyFanNorm D ≤ delta / (8 * ((L : ℝ) + 1))) :
    ∃ Φ : EuclideanSpace ℂ (Fin L → Fin q), ‖Φ‖ = 1 ∧
      IsOpenMPS L q D (fun x ↦ Φ x) ∧ 1 - delta ≤ ‖⟪Φ, ψ⟫_ℂ‖ ∧
      ‖Φ - ψ‖ ^ 2 ≤ delta / 2 := by
  classical
  have hLpos : 0 < (L : ℝ) + 1 := by positivity
  have hcard : ((Finset.Ico 1 L).card : ℝ) ≤ (L : ℝ) + 1 := by
    exact_mod_cast (show (Finset.Ico 1 L).card ≤ L + 1 by rw [Nat.card_Ico]; omega)
  have hsum : (∑ k ∈ Finset.Ico 1 L,
      (1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
        (interval L 0 k) ψ).kyFanNorm D)) ≤ delta / 8 := by
    calc
      _ ≤ (Finset.Ico 1 L).card • (delta / (8 * ((L : ℝ) + 1))) :=
        Finset.sum_le_card_nsmul _ _ _ htail
      _ = ((Finset.Ico 1 L).card : ℝ) * (delta / (8 * ((L : ℝ) + 1))) := by
        rw [nsmul_eq_mul]
      _ ≤ ((L : ℝ) + 1) * (delta / (8 * ((L : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = delta / 8 := by field_simp
  obtain ⟨_hpos, hΦ, hrank, hoverlap, hsq⟩ :=
    normalized_sequentialTruncation_of_prefix_mass ψ hψ (fun _ ↦ D)
      delta hdelta hdelta1 hsum
  exact ⟨_, hΦ, isOpenMPS_of_internal_cutMatrix_rank_le _ hrank, hoverlap.le, hsq⟩

end TNLean.MPS.AreaLaw

end

section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix
open ManyBody (cutMatrix)

namespace TNLean.MPS.AreaLaw

/-- Distinct marginal-mass budgets give one normalized MPS satisfying the
sharper designated-cut rank and the global bond bound simultaneously.
The vector is the actual normalized sequential projection product.
Supporting ALVV, arXiv:1602.08828v2, Theorem `thm:al-ld`, lines 1096–1105. -/
theorem exists_unit_mps_of_designated_prefix_mass
    {L q : ℕ} (ψ : EuclideanSpace ℂ (Fin L → Fin q)) (hψ : ‖ψ‖ = 1)
    (k0 Ds Dg : ℕ) (hDs : 1 ≤ Ds) (hDsg : Ds ≤ Dg)
    (delta : ℝ) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (hspecial : k0 ∈ Finset.Ico 1 L →
      1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
        (interval L 0 k0) ψ).kyFanNorm Ds ≤ delta / 32)
    (hother : ∀ k ∈ Finset.Ico 1 L, k ≠ k0 →
      1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
        (interval L 0 k) ψ).kyFanNorm Dg ≤ delta / (32 * ((L : ℝ) + 1))) :
    ∃ Φ : EuclideanSpace ℂ (Fin L → Fin q), ‖Φ‖ = 1 ∧
      IsOpenMPS L q Dg (fun x ↦ Φ x) ∧ (cutMatrix (interval L 0 k0) Φ).rank ≤ Ds ∧
      1 - delta < ‖⟪Φ, ψ⟫_ℂ‖ ∧ ‖Φ - ψ‖ ^ 2 ≤ delta / 2 := by
  classical
  let D : ℕ → ℕ := fun k ↦ if k = k0 then Ds else Dg
  have hsmall : 0 ≤ delta / (32 * ((L : ℝ) + 1)) := by positivity
  have hpt (k : ℕ) (hk : k ∈ Finset.Ico 1 L) :
      1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
        (interval L 0 k) ψ).kyFanNorm (D k) ≤
        delta / (32 * ((L : ℝ) + 1)) + (if k = k0 then delta / 32 else 0) := by
    by_cases heq : k = k0
    · subst k
      simp only [D, ite_true]
      linarith only [hspecial hk, hsmall]
    · simp only [D, ite_eq_right heq, add_zero]
      exact hother k hk heq
  have hsingle : (∑ k ∈ Finset.Ico 1 L, if k = k0 then delta / 32 else 0) ≤ delta / 32 := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> linarith only [hdelta]
  have hcard : ((Finset.Ico 1 L).card : ℝ) ≤ (L : ℝ) + 1 := by
    exact_mod_cast (show (Finset.Ico 1 L).card ≤ L + 1 by rw [Nat.card_Ico]; omega)
  have hconstant : (∑ _k ∈ Finset.Ico 1 L,
      delta / (32 * ((L : ℝ) + 1))) ≤ delta / 32 := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ ((L : ℝ) + 1) * (delta / (32 * ((L : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right hcard hsmall
      _ = _ := by field_simp
  have hsum : (∑ k ∈ Finset.Ico 1 L,
      (1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
        (interval L 0 k) ψ).kyFanNorm (D k))) ≤ delta / 8 := by
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib]
    linarith only [hsingle, hconstant, hdelta]
  let P : ∀ k : ℕ, LeftBlockMatrix L q k := fun k ↦
    (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
      (interval L 0 k) ψ).leadingEigenprojection (D k)
  let Φ0 := sequentialTruncation P (L - 1) ψ
  let Φ := (‖Φ0‖ : ℂ)⁻¹ • Φ0
  obtain ⟨_hpos, hΦ, hrank, hoverlap, hsq⟩ :=
    normalized_sequentialTruncation_of_prefix_mass ψ hψ D delta hdelta hdelta1 hsum
  refine ⟨Φ, hΦ, ?_, ?_, hoverlap, hsq⟩
  · apply isOpenMPS_of_internal_cutMatrix_rank_le Φ
    intro k hk hkL
    have hD : D k ≤ Dg := by dsimp only [D]; split_ifs <;> omega
    exact (hrank k hk hkL).trans hD
  · rcases Nat.eq_zero_or_pos k0 with rfl | hk0
    · exact (rank_cutMatrix_zero_le Φ).trans hDs
    · rcases lt_or_ge k0 L with hkL | hLk
      · simpa only [D, ite_true] using hrank k0 hk0 hkL
      · exact (rank_cutMatrix_le_one_of_le hLk Φ).trans hDs

/-- Fixed-cut approximations give one matrix product state. Suppose that at every prefix cut and
every accuracy `eps` the unit vector `ψ` has a unit approximation with logarithmic Schmidt rank at
most `log r + E eps`. Then one unit open-boundary matrix product state is within `delta` of `ψ`,
with rank factor `⌈exp (E (delta / 64))⌉₊` at the designated cut and
`⌈exp (E (delta / (64 (L + 1))))⌉₊` at all cuts.
Supporting ALVV, arXiv:1602.08828v2, Theorem 4.9, lines 1080–1086, and Theorem `thm:al-ld`,
lines 1096–1105. -/
theorem exists_unit_mps_of_prefix_log_rank
    {L q r : ℕ} (ψ : EuclideanSpace ℂ (Fin L → Fin q)) (hψ : ‖ψ‖ = 1) (hr : 1 ≤ r) (E : ℝ → ℝ)
    (hcut : ∀ k ≤ L, ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
      ∃ φ : EuclideanSpace ℂ (Fin L → Fin q), ‖φ‖ = 1 ∧ 1 - eps ≤ ‖⟪φ, ψ⟫_ℂ‖ ∧
        Real.log (Matrix.schmidtRank (WithLp.ofLp
          (Entropy.regionConfigurationSplit q (interval L 0 k) φ)) : ℝ) ≤
          Real.log (r : ℝ) + E eps)
    (k0 : ℕ) (delta : ℝ) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (hE : E (delta / 64) ≤ E (delta / (64 * ((L : ℝ) + 1)))) :
    ∃ Φ : EuclideanSpace ℂ (Fin L → Fin q), ‖Φ‖ = 1 ∧
      IsOpenMPS L q (r * ⌈Real.exp (E (delta / (64 * ((L : ℝ) + 1))))⌉₊) (fun x ↦ Φ x) ∧
      (cutMatrix (interval L 0 k0) Φ).rank ≤ r * ⌈Real.exp (E (delta / 64))⌉₊ ∧
      1 - delta < ‖⟪Φ, ψ⟫_ℂ‖ ∧ ‖Φ - ψ‖ ^ 2 ≤ delta / 2 := by
  have hmass (k : ℕ) (hk : k ∈ Finset.Ico 1 L) (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1) :
      1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
        (interval L 0 k) ψ).kyFanNorm (r * ⌈Real.exp (E eps)⌉₊) ≤ 2 * eps := by
    obtain ⟨φ, hφ, hoverlap, hrank⟩ := hcut k (Finset.mem_Ico.mp hk).2.le eps heps heps1
    exact one_sub_regional_kyFanNorm_le_twice_error (interval L 0 k) ψ φ hφ eps heps1 _
      (Nat.le_mul_ceil_exp_of_log_le hr _ hrank) hoverlap
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  refine exists_unit_mps_of_designated_prefix_mass ψ hψ k0 _ _
    (Nat.mul_pos hr (Nat.ceil_pos.mpr (Real.exp_pos _)))
    (Nat.mul_le_mul_left _ (Nat.ceil_mono (Real.exp_le_exp.mpr hE))) delta hdelta hdelta1 ?_ ?_
  · intro hk0
    exact (hmass k0 hk0 _ (by positivity) (by linarith only [hdelta1])).trans_eq (by ring)
  · intro k hk _
    refine (hmass k hk _ (by positivity) ?_).trans_eq (by field_simp; ring)
    exact (div_le_one (by positivity)).mpr (by linarith only [hdelta1, hL])

/-- Matrix product approximations of the standard orthonormal basis of a subspace `G`, each with
squared error at most `delta / (16 (dim G + 1))`, span a subspace of the same dimension that is
`delta`-close to `G` in both directions. Every vector of that subspace, in particular its standard
orthonormal basis, is an open-boundary matrix product state whose bond dimension is `dim G` times
that of the approximations.
Supporting ALVV, arXiv:1602.08828v2, line 288, Theorem 4.9, lines 1048–1086, and Theorem
`thm:al-ld`, lines 1096–1105. -/
theorem exists_orthonormal_mps_basis_of_single_vector_mps
    {L q D M : ℕ} (G : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
    (hM : Module.finrank ℂ G * D = M) {delta : ℝ} (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (hvec : ∀ ψ : EuclideanSpace ℂ (Fin L → Fin q), ψ ∈ G → ‖ψ‖ = 1 →
      ∃ φ : EuclideanSpace ℂ (Fin L → Fin q), ‖φ‖ = 1 ∧ IsOpenMPS L q D (fun x ↦ φ x) ∧
        ‖φ - ψ‖ ^ 2 ≤ (delta / (8 * ((Module.finrank ℂ G : ℝ) + 1))) / 2) :
    ∃ phi : Fin (Module.finrank ℂ G) → EuclideanSpace ℂ (Fin L → Fin q),
      (∀ i, ‖phi i‖ = 1 ∧ IsOpenMPS L q D (fun x ↦ phi i x) ∧
        ‖phi i - (stdOrthonormalBasis ℂ G i : EuclideanSpace ℂ (Fin L → Fin q))‖ ^ 2 ≤
          (delta / (8 * ((Module.finrank ℂ G : ℝ) + 1))) / 2) ∧
    let F := (stdOrthonormalBasis ℂ G).toBasis.constr ℂ phi
    let V := LinearMap.range F
    Function.Injective F ∧ Module.finrank ℂ V = Module.finrank ℂ G ∧
      V = Submodule.span ℂ (Set.range phi) ∧
      Submodule.IsCloseTo delta V G ∧ Submodule.IsCloseTo delta G V ∧
      (∀ x ∈ V, IsOpenMPS L q M (fun w ↦ x w)) ∧
    let basis := stdOrthonormalBasis ℂ V
    ∀ i, IsOpenMPS L q M (fun w ↦ (basis i : EuclideanSpace ℂ (Fin L → Fin q)) w) := by
  classical
  set r := Module.finrank ℂ G
  let targetBasis := stdOrthonormalBasis ℂ G
  choose phi hnorm hmps herr using fun i : Fin r ↦
    hvec (targetBasis i) (targetBasis i).property (targetBasis.norm_eq_one i)
  refine ⟨phi, fun i ↦ ⟨hnorm i, hmps i, herr i⟩, ?_⟩
  intro F V
  have hsum : (∑ i, ‖phi i -
      (targetBasis i : EuclideanSpace ℂ (Fin L → Fin q))‖ ^ 2) ≤ delta / 16 := by
    refine (Finset.sum_le_sum fun i _ ↦ herr i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show (r : ℝ) * (delta / (8 * ((r : ℝ) + 1)) / 2) = r * delta / (16 * ((r : ℝ) + 1)) by
        field_simp; ring]
    apply (div_le_iff₀ (by positivity : 0 < 16 * ((r : ℝ) + 1))).mpr
    linarith only [hdelta]
  obtain ⟨hinj, hdim, hspan, hVG, hGV⟩ :=
    OrthonormalBasis.range_constr_isCloseTo_of_sum_norm_sq_le G
      targetBasis phi (delta / 16) (by linarith only [hdelta1]) hsum
  have hall : ∀ x ∈ V, IsOpenMPS L q M (fun w ↦ x w) := by
    intro x hx
    let R : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ] ((Fin L → Fin q) → ℂ) :=
      (WithLp.linearEquiv 2 ℂ ((Fin L → Fin q) → ℂ)).toLinearMap
    have hxspan : x ∈ Submodule.span ℂ (Set.range phi) := by rw [← hspan]; exact hx
    have hxread : R x ∈ Submodule.span ℂ (Set.range (fun i ↦ R (phi i))) := by
      simpa only [← Set.range_comp, Function.comp_def] using
        Submodule.apply_mem_span_image_of_mem_span R hxspan
    have h := isOpenMPS_of_mem_span_range (fun i ↦ R (phi i)) hmps hxread
    rwa [Fintype.card_fin, hM] at h
  exact ⟨hinj, hdim, hspan, hVG.of_le (by linarith only [hdelta]),
    hGV.of_le (by linarith only [hdelta]), hall, fun i ↦ hall _ (Subtype.property _)⟩

end TNLean.MPS.AreaLaw

end
