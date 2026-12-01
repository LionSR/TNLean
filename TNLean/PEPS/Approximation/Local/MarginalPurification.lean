/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.Unitary.MatrixCoordinateInclusion
import QICLean.ManyBody.Sites.CutMatrix
import QICLean.ManyBody.Sites.RegionMatrix
import TNLean.PEPS.Approximation.Local.RankReduction

/-!
# Exact marginal constraints and purification in a prescribed register

Count a Hermitian marginal on `d` basis configurations as `d²` real measurements. Apply
rank reduction to all regional partial traces at once. A spectral Gram factor uses exactly
the rank in columns and embeds into the specified physical register.
-/

open Matrix ManyBody
open scoped Matrix MatrixOrder ComplexOrder

namespace TNLean.PEPS.Approximation

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {X : V → Type*} [∀ v, Fintype (X v)]

private def marginalMap (S : Finset V) :
    Matrix (Config X) (Config X) ℂ →ₗ[ℝ] Matrix (RegionConfig X S) (RegionConfig X S) ℂ where
  toFun A := regionMatrix A S
  map_add' A B := by ext; simp [Finset.sum_add_distrib]
  map_smul' c A := by ext; simp [Finset.smul_sum]

/-- Preserve the marginals of a positive matrix on a finite family of regions, bounding
the squared rank by the total number of real Hermitian coordinates plus the trace. -/
theorem exists_lowRank_same_marginals (S : I → Finset V) {A : Matrix (Config X) (Config X) ℂ}
    (hA : A.PosSemidef) :
    ∃ B : Matrix (Config X) (Config X) ℂ, B.PosSemidef ∧ B.trace = A.trace ∧
      (∀ i, regionMatrix B (S i) = regionMatrix A (S i)) ∧
      B.rank ^ 2 ≤ 1 + ∑ i, Fintype.card (RegionConfig X (S i)) ^ 2 := by
  classical
  let (i : I) : FiniteDimensional ℝ
      (selfAdjoint (Matrix (RegionConfig X (S i)) (RegionConfig X (S i)) ℂ)) :=
    inferInstanceAs (FiniteDimensional ℝ (selfAdjoint.submodule ℝ _))
  let F := LinearMap.pi (fun i ↦ realPart.comp (marginalMap (X := X) (S i)))
  obtain ⟨B, hB, htr, hF, hr⟩ := exists_rank_sq_le_same_measurements F hA
  refine ⟨B, hB, htr, fun i ↦ ?_, ?_⟩
  · have he := congrArg Subtype.val (congrFun hF i)
    change (realPart (regionMatrix B (S i))).val = (realPart (regionMatrix A (S i))).val at he
    have h₁ : IsSelfAdjoint (regionMatrix B (S i)) := (regionMatrix_posSemidef X hB _).isHermitian
    have h₂ : IsSelfAdjoint (regionMatrix A (S i)) := (regionMatrix_posSemidef X hA _).isHermitian
    simpa only [h₁.coe_realPart, h₂.coe_realPart] using he
  · simpa only [Module.finrank_pi_fintype, finrank_selfAdjoint_matrix] using hr

/-- Matching regional density matrices gives matching density matrices on each subset. -/
theorem regionMatrix_eq_on_subset {A B : Matrix (Config X) (Config X) ℂ} {R S : Finset V}
    (h : R ⊆ S) (he : regionMatrix A S = regionMatrix B S) :
    regionMatrix A R = regionMatrix B R := by
  have hu : R ∪ (S \ R) = S := Finset.union_sdiff_of_subset h
  have he' : regionMatrix A (R ∪ (S \ R)) = regionMatrix B (R ∪ (S \ R)) := by
    rw [← regionMatrix_congr_region X A hu, ← regionMatrix_congr_region X B hu, he]
  have hd : Disjoint R (S \ R) := Finset.disjoint_sdiff
  rw [← partialTraceRight_regionMatrix_union X A R _ hd,
    ← partialTraceRight_regionMatrix_union X B R _ hd, he']

/-- On the empty region only the trace is visible. -/
theorem regionMatrix_empty_eq_of_trace_eq {A B : Matrix (Config X) (Config X) ℂ}
    (h : A.trace = B.trace) : regionMatrix A ∅ = regionMatrix B ∅ := by
  classical
  have hs : Subsingleton (RegionConfig X ∅) := inferInstanceAs (Subsingleton (∀ v : (∅ : Finset V),
    X v.val))
  ext a b
  rw [Subsingleton.elim b a]
  have tr (M : Matrix (Config X) (Config X) ℂ) : regionMatrix M ∅ a a = M.trace := by
    rw [← trace_regionMatrix X M ∅, Matrix.trace, Finset.sum_eq_single a]
    · rfl
    · intro b _ hb
      exact (hb (Subsingleton.elim _ _)).elim
    · intro hn
      exact (hn (Finset.mem_univ a)).elim
  rw [tr, tr, h]

/-- A positive matrix has a Gram factor with columns indexed by any prescribed register
large enough for its rank. -/
theorem exists_gram_on_register {B P : Type*} [Fintype B] [Fintype P] {A : Matrix B B ℂ}
    (hA : A.PosSemidef) (hP : A.rank ≤ Fintype.card P) :
    ∃ C : Matrix B P ℂ, C * Cᴴ = A := by
  classical
  obtain ⟨a, U, ha, _, he⟩ := hA.exists_compact_spectral_isometry
  let e := (Fin.castLEEmb hP).trans (Fintype.equivFin P).symm.toEmbedding
  let K := coordinateInclusion e
  have hK : Kᴴ * K = 1 := coordinateInclusion_isometry e
  let G := diagonal (fun i ↦ (a i : ℂ))
  have hG : G.PosDef := posDef_diagonal_iff.mpr (fun i ↦ by simpa [G] using ha i)
  let S := CFC.sqrt G
  have hS : S * Sᴴ = G := by
    rw [show Sᴴ = S from (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  refine ⟨U * S * Kᴴ, ?_⟩
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Kᴴ K, hK, Matrix.one_mul, ← Matrix.mul_assoc S Sᴴ, hS]
  exact (Matrix.mul_assoc U G Uᴴ).symm.trans he.symm

/-- A density matrix on the data configurations is the exact marginal of a unit vector on
the product with the given register configurations. -/
theorem exists_unit_purification_on_register {B P : Type*} [Fintype B] [Fintype P]
    {A : Matrix B B ℂ} (hA : A.PosSemidef) (htr : A.trace = 1) (hr : A.rank ≤ Fintype.card P) :
    ∃ ψ : EuclideanSpace ℂ (B × P), ‖ψ‖ = 1 ∧
      partialTraceRight (vecMulVec ψ.ofLp (star ψ.ofLp)) = A := by
  obtain ⟨C, hC⟩ := exists_gram_on_register hA hr
  let ψ : EuclideanSpace ℂ (B × P) := WithLp.toLp 2 fun p ↦ C p.1 p.2
  have hm : partialTraceRight (vecMulVec ψ.ofLp (star ψ.ofLp)) = A := by
    rw [partialTraceRight_vecMulVec_eq]
    exact hC
  refine ⟨ψ, ?_, hm⟩
  have h := (congrArg trace hm).trans htr
  rw [trace_partialTraceRight, trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K] at h
  apply (sq_eq_sq₀ (norm_nonneg ψ) zero_le_one).mp
  change (‖ψ‖ : ℂ) ^ 2 = 1 at h
  rw [one_pow]
  exact_mod_cast h

end
end TNLean.PEPS.Approximation
