/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.CanonicalWordTrim
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.FullIntervalFilterTrimming
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalIntervalTransport
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.OperatorMPOFromCutRank
import QICLean.Analysis.Projection.CoordinateRangeProjector
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank
import QICLean.Algebra.OperatorSchmidt.Bounds
import QICLean.Analysis.Projection.MatrixStarProjection
import QICLean.ManyBody.Sites.OperatorSchmidtRank

/-!
# Interval open-MPS and open-MPO bond propagation

This module defines interval-shifted open-boundary matrix product state (`IsIntervalOpenMPS`) and
matrix product operator (`IsIntervalOpenMPO`) certificates on physical subintervals `[p, r)` of a
chain of length `L`, and establishes exact bond propagation across every primitive of the ALVV
low-density merge-tree and Step 3 refinement algorithm (ALVV, arXiv:1602.08828v2, Figure
`fig:algo1`, `fig:merge-prime`, Theorem `t:aisgaplessefficient`, and Theorem 6.3 `t:alg2`):

- short leaves (`isIntervalOpenMPS_of_mem_top`),
- collective interval trimming (`isIntervalOpenMPS_of_isIntervalSpanWithRankBound`),
- adjacent interval tensor merge (`isIntervalOpenMPS_adjacentIntervalMerge`),
- canonical range sampling (`canonicalIntervalRangeSample_le`),
- word-family MPO products and application (`IsIntervalOpenMPO.mul`,
  `isIntervalOpenMPS_iSup_wordFamily`), and
- full-chain affine filter application (`isIntervalOpenMPS_fullInterval_iff`,
  `isIntervalOpenMPS_fullIntervalFilter`).
-/

@[expose] public section

open ManyBody (interval mem_interval cutMatrix)
open scoped BigOperators TensorProduct

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section IntervalDefinitions

/-- Open-boundary matrix product state bond certificate on the subinterval `[p, r)` of a chain of
length `L`, transported to `Fin (r - p)` via `intervalShiftOrderIso`. Supporting ALVV,
arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
def IsIntervalOpenMPS {L q p r : ℕ} (hpr : p ≤ r) (hrL : r ≤ L) (b : ℕ)
    (v : EuclideanSpace ℂ (interval L p r → Fin q)) : Prop :=
  let eJ := intervalShiftOrderIso hpr hrL
  IsOpenMPS (r - p) q b (fun x ↦ v (fun u ↦ x (eJ.symm u)))

/-- Open-boundary matrix product operator bond certificate on the subinterval `[p, r)` of a chain
of length `L`, matching the paired-index open-MPS certificate of `SoftLDTreeFamily` and
`SoftLDPrintedNodeTree`. Supporting ALVV, arXiv:1602.08828v2, Theorem `t:aisgaplessefficient`,
lines 1424–1437. -/
def IsIntervalOpenMPO {L q p r : ℕ} (hpr : p ≤ r) (hrL : r ≤ L) (B : ℕ)
    (M : Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ) : Prop :=
  let eJ := intervalShiftOrderIso hpr hrL
  IsOpenMPS (r - p) (q * q) B (fun z ↦ M
    (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (z (eJ.symm v))).1)
    (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (z (eJ.symm v))).2))

/-- Reindexing an interval vector to `Fin (r - p) → Fin q` via `intervalShiftOrderIso`. -/
private def intervalReadVec {L q p r : ℕ} (hpr : p ≤ r) (hrL : r ≤ L)
    (v : EuclideanSpace ℂ (interval L p r → Fin q)) : EuclideanSpace ℂ (Fin (r - p) → Fin q) :=
  WithLp.toLp 2 (fun x ↦ v (fun u ↦ x ((intervalShiftOrderIso hpr hrL).symm u)))

/-- Reindexing an interval matrix to `Fin (r - p) → Fin q` via `intervalShiftOrderIso`. -/
private def intervalReadMat {L q p r : ℕ} (hpr : p ≤ r) (hrL : r ≤ L)
    (M : Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ) :
    Matrix (Fin (r - p) → Fin q) (Fin (r - p) → Fin q) ℂ :=
  fun x y ↦ M
    (fun u ↦ x ((intervalShiftOrderIso hpr hrL).symm u))
    (fun u ↦ y ((intervalShiftOrderIso hpr hrL).symm u))

private lemma intervalReadMat_mul {L q p r : ℕ} (hpr : p ≤ r) (hrL : r ≤ L)
    (M1 M2 : Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ) :
    intervalReadMat hpr hrL (M1 * M2) =
      intervalReadMat hpr hrL M1 * intervalReadMat hpr hrL M2 := by
  let e : (Fin (r - p) → Fin q) ≃ (interval L p r → Fin q) :=
    Equiv.piCongrLeft' (fun _ ↦ Fin q) (intervalShiftOrderIso hpr hrL).toEquiv
  change (M1 * M2).submatrix e e = M1.submatrix e e * M2.submatrix e e
  exact (Matrix.submatrix_mul_equiv M1 M2 e e e).symm

private lemma intervalReadMat_one {L q p r : ℕ} (hpr : p ≤ r) (hrL : r ≤ L) :
    intervalReadMat (q := q) hpr hrL 1 = 1 := by
  let e : (Fin (r - p) → Fin q) ≃ (interval L p r → Fin q) :=
    Equiv.piCongrLeft' (fun _ ↦ Fin q) (intervalShiftOrderIso hpr hrL).toEquiv
  change (1 : Matrix _ _ ℂ).submatrix e e = 1
  exact Matrix.submatrix_one_equiv e

private lemma intervalReadVec_toEuclideanCLM {L q p r : ℕ} (hpr : p ≤ r) (hrL : r ≤ L)
    (M : Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ)
    (v : EuclideanSpace ℂ (interval L p r → Fin q)) :
    intervalReadVec hpr hrL (Matrix.toEuclideanCLM (𝕜 := ℂ) M v) =
      Matrix.toEuclideanLin (intervalReadMat hpr hrL M) (intervalReadVec hpr hrL v) := by
  let e : (Fin (r - p) → Fin q) ≃ (interval L p r → Fin q) :=
    Equiv.piCongrLeft' (fun _ ↦ Fin q) (intervalShiftOrderIso hpr hrL).toEquiv
  ext x
  change Matrix.mulVec M v.ofLp (e x) = Matrix.mulVec (M.submatrix e e) (v.ofLp ∘ e) x
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  exact (Equiv.sum_comp e (fun y ↦ M (e x) y * v.ofLp y)).symm

private lemma isIntervalOpenMPS_of_mem_span_range {L q p r n b : ℕ}
    {hpr : p ≤ r} {hrL : r ≤ L}
    (u : Fin n → EuclideanSpace ℂ (interval L p r → Fin q))
    (hu : ∀ i, IsIntervalOpenMPS hpr hrL b (u i))
    {v : EuclideanSpace ℂ (interval L p r → Fin q)}
    (hv : v ∈ Submodule.span ℂ (Set.range u)) :
    IsIntervalOpenMPS hpr hrL (n * b) v := by
  let R : EuclideanSpace ℂ (interval L p r → Fin q) →ₗ[ℂ] ((Fin (r - p) → Fin q) → ℂ) :=
    { toFun := fun w x ↦ w (fun t ↦ x ((intervalShiftOrderIso hpr hrL).symm t))
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
  have hv' : R v ∈ Submodule.span ℂ (Set.range (fun i ↦ R (u i))) := by
    simpa only [← Set.range_comp, Function.comp_def] using
      Submodule.apply_mem_span_image_of_mem_span R hv
  exact (show IsOpenMPS (r - p) q (n * b) (R v) from by
    simpa only [Fintype.card_fin] using isOpenMPS_of_mem_span_range (fun i ↦ R (u i)) hu hv')

end IntervalDefinitions

section LeavesAndTrimming

/-- Every vector on a short leaf `[p, r)` (`r - p ≤ width`) has open-MPS bond at most `q ^ width`.
Supporting ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1650–1662. -/
theorem isIntervalOpenMPS_of_mem_top {L q p r width : ℕ} (hq : 1 ≤ q)
    (hpr : p ≤ r) (hrL : r ≤ L) (hshort : r - p ≤ width)
    (v : EuclideanSpace ℂ (interval L p r → Fin q)) :
    IsIntervalOpenMPS hpr hrL (q ^ width) v := by
  apply (isOpenMPS_iff_internal_cutMatrix_rank_le (intervalReadVec hpr hrL v)).mpr
  intro k _ hk
  have hcard : (interval (r - p) 0 k).card ≤ width := by
    have hle : (interval (r - p) 0 k).card ≤ (Finset.range k).card :=
      Finset.card_le_card_of_injOn (fun x : Fin (r - p) ↦ x.val)
        (fun x hx ↦ Finset.mem_range.mpr (mem_interval.mp hx).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
    rw [Finset.card_range] at hle; omega
  calc (cutMatrix (interval (r - p) 0 k) (intervalReadVec hpr hrL v)).rank
      ≤ Fintype.card (ManyBody.RegionConfig (fun _ : Fin (r - p) ↦ Fin q)
          (interval (r - p) 0 k)) := Matrix.rank_le_card_height _
    _ = q ^ (interval (r - p) 0 k).card := by
        change Fintype.card (↥(interval (r - p) 0 k) → Fin q) = _
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Fintype.card_coe]
    _ ≤ q ^ width := Nat.pow_le_pow_right hq hcard

/-- Every vector in a collectively trimmed interval subspace with recorded rank bound
`IsIntervalSpanWithRankBound L q p r count xi S` (`0 < xi`) has open-MPS bond at most
`count * ⌈count / xi²⌉₊`. Supporting ALVV, arXiv:1602.08828v2, `lem:trimming`, lines 660–697. -/
theorem isIntervalOpenMPS_of_isIntervalSpanWithRankBound {L q p r count : ℕ} {xi : ℝ}
    (hxi : 0 < xi) (hpr : p ≤ r) (hrL : r ≤ L)
    {S : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))}
    (hS : IsIntervalSpanWithRankBound L q p r count xi S)
    {v : EuclideanSpace ℂ (interval L p r → Fin q)} (hv : v ∈ S) :
    IsIntervalOpenMPS hpr hrL (count * ⌈(count : ℝ) / xi ^ 2⌉₊) v := by
  obtain ⟨n, hn, vectors, hspan, hranks⟩ := hS
  have hgen (i : Fin n) : IsIntervalOpenMPS hpr hrL ⌈(count : ℝ) / xi ^ 2⌉₊ (vectors i) := by
    apply (isOpenMPS_iff_internal_cutMatrix_rank_le (intervalReadVec hpr hrL (vectors i))).mpr
    intro k hk0 hk
    let eJ := intervalShiftOrderIso hpr hrL
    let A1 : Finset (Fin (r - p)) := interval (r - p) 0 k
    let A2 : Finset ↥(interval L p r) := intervalTrimCut L p r (k - 1)
    have heJ (t : Fin (r - p)) : (eJ t).val.val = p + t.val := rfl
    have hA_iff (t : Fin (r - p)) : t ∈ A1 ↔ eJ t ∈ A2 := by
      simp only [A1, A2, mem_interval, Nat.zero_le, true_and, intervalTrimCut,
        Entropy.mem_subregionCut, heJ]
      omega
    let eL : {t : Fin (r - p) // t ∈ A1} ≃ {u : ↥(interval L p r) // u ∈ A2} :=
      { toFun := fun t ↦ ⟨eJ t.val, (hA_iff t.val).mp t.property⟩
        invFun := fun u ↦ ⟨eJ.symm u.val, (hA_iff (eJ.symm u.val)).mpr (by simp [u.property])⟩
        left_inv := fun t ↦ Subtype.ext (eJ.symm_apply_apply t.val)
        right_inv := fun u ↦ Subtype.ext (eJ.apply_symm_apply u.val) }
    let eR : {t : Fin (r - p) // t ∉ A1} ≃ {u : ↥(interval L p r) // u ∉ A2} :=
      { toFun := fun t ↦ ⟨eJ t.val, fun h ↦ t.property ((hA_iff t.val).mpr h)⟩
        invFun := fun u ↦ ⟨eJ.symm u.val, fun h ↦
          u.property (by simpa using (hA_iff (eJ.symm u.val)).mp h)⟩
        left_inv := fun t ↦ Subtype.ext (eJ.symm_apply_apply t.val)
        right_inv := fun u ↦ Subtype.ext (eJ.apply_symm_apply u.val) }
    let fL := Equiv.piCongrLeft' (fun _ ↦ Fin q) eL
    let fR := Equiv.piCongrLeft' (fun _ ↦ Fin q) eR
    have hmat : cutMatrix A1 (intervalReadVec hpr hrL (vectors i)) =
        (Matrix.schmidtCoeffMatrix (WithLp.ofLp
          (ManyBody.cutVector A2 (vectors i)))).submatrix fL fR := by
      ext a b
      simp only [ManyBody.cutMatrix_apply, Matrix.submatrix_apply, Matrix.schmidtCoeffMatrix,
        intervalReadVec, WithLp.ofLp_toLp]
      change (vectors i) _ = (vectors i) _
      apply congrArg (vectors i).ofLp
      funext u
      by_cases hu : u ∈ A2
      · have ht : eJ.symm u ∈ A1 := (hA_iff (eJ.symm u)).mpr (by simp [hu])
        rw [ManyBody.cutEquiv_symm_apply_mem (X := fun _ ↦ Fin q) a b ht,
          ManyBody.cutEquiv_symm_apply_mem (X := fun _ ↦ Fin q) (fL a) (fR b) hu]
        rfl
      · have ht : eJ.symm u ∉ A1 := fun h ↦ hu (by simpa using (hA_iff (eJ.symm u)).mp h)
        rw [ManyBody.cutEquiv_symm_apply_not_mem (X := fun _ ↦ Fin q) a b ht,
          ManyBody.cutEquiv_symm_apply_not_mem (X := fun _ ↦ Fin q) (fL a) (fR b) hu]
        rfl
    rw [hmat]
    refine (Matrix.rank_submatrix_le_of_finite_width _ fL fR).trans ?_
    have hbound := hranks (k - 1) (by omega) i
    have hreal : (Matrix.schmidtRank (WithLp.ofLp (ManyBody.cutVector A2 (vectors i))) : ℝ) ≤
        (count : ℝ) / xi ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hxi), mul_comm]; exact hbound
    exact_mod_cast hreal.trans (Nat.le_ceil _)
  exact IsOpenMPS.mono
    (isIntervalOpenMPS_of_mem_span_range vectors hgen (by rw [← hspan]; exact hv))
    (Nat.mul_le_mul_right _ hn)

end LeavesAndTrimming

section MergeAndSample

/-- Concatenating two open-boundary matrix product states on `n1` and `n2` sites yields an
open-boundary matrix product state of bond at most `max 1 (max b1 b2)`. -/
private theorem isOpenMPS_concat {n1 n2 q b1 b2 : ℕ}
    {f1 : (Fin n1 → Fin q) → ℂ} {f2 : (Fin n2 → Fin q) → ℂ}
    (hf1 : IsOpenMPS n1 q b1 f1) (hf2 : IsOpenMPS n2 q b2 f2) :
    IsOpenMPS (n1 + n2) q (max 1 (max b1 b2))
      (fun x ↦ f1 (fun i ↦ x ⟨i.val, by omega⟩) * f2 (fun i ↦ x ⟨n1 + i.val, by omega⟩)) := by
  let ψ1 : EuclideanSpace ℂ (Fin n1 → Fin q) := WithLp.toLp 2 f1
  let ψ2 : EuclideanSpace ℂ (Fin n2 → Fin q) := WithLp.toLp 2 f2
  let ψ : EuclideanSpace ℂ (Fin (n1 + n2) → Fin q) := WithLp.toLp 2
    (fun x ↦ f1 (fun i ↦ x ⟨i.val, by omega⟩) * f2 (fun i ↦ x ⟨n1 + i.val, by omega⟩))
  apply (isOpenMPS_iff_internal_cutMatrix_rank_le ψ).mpr
  intro j hj0 hj
  rcases lt_trichotomy j n1 with hlt | hEq | hgt
  · let eA : ManyBody.RegionConfig (fun _ : Fin (n1 + n2) ↦ Fin q) (interval (n1 + n2) 0 j) →
        ManyBody.RegionConfig (fun _ : Fin n1 ↦ Fin q) (interval n1 0 j) :=
      fun a t ↦ a ⟨⟨t.val.val, by omega⟩, mem_interval.mpr ⟨Nat.zero_le _,
        (mem_interval.mp t.property).2⟩⟩
    let eB1 : ({t : Fin (n1 + n2) // t ∉ interval (n1 + n2) 0 j} → Fin q) →
        ({t : Fin n1 // t ∉ interval n1 0 j} → Fin q) :=
      fun b t ↦ b ⟨⟨t.val.val, by omega⟩, fun h ↦
        t.property (mem_interval.mpr ⟨Nat.zero_le _, (mem_interval.mp h).2⟩)⟩
    let eB2 : ({t : Fin (n1 + n2) // t ∉ interval (n1 + n2) 0 j} → Fin q) → (Fin n2 → Fin q) :=
      fun b t ↦ b ⟨⟨n1 + t.val, by omega⟩, by simp [mem_interval]; omega⟩
    have hfac : cutMatrix (interval (n1 + n2) 0 j) ψ =
        (cutMatrix (interval n1 0 j) ψ1).submatrix eA eB1 *
          Matrix.diagonal (fun b ↦ f2 (eB2 b)) := by
      ext a b
      rw [Matrix.mul_diagonal, ManyBody.cutMatrix_apply, Matrix.submatrix_apply,
        ManyBody.cutMatrix_apply]
      change f1 _ * f2 _ = f1 _ * f2 _
      congr 1
      · congr 1; funext i
        by_cases hi : i ∈ interval n1 0 j
        · have hi' : (⟨i.val, by omega⟩ : Fin (n1 + n2)) ∈ interval (n1 + n2) 0 j :=
            mem_interval.mpr ⟨Nat.zero_le _, (mem_interval.mp hi).2⟩
          rw [ManyBody.cutEquiv_symm_apply_mem (X := fun _ ↦ Fin q) a b hi',
            ManyBody.cutEquiv_symm_apply_mem (X := fun _ ↦ Fin q) (eA a) (eB1 b) hi]
        · have hi' : (⟨i.val, by omega⟩ : Fin (n1 + n2)) ∉ interval (n1 + n2) 0 j := fun h ↦
            hi (mem_interval.mpr ⟨Nat.zero_le _, (mem_interval.mp h).2⟩)
          rw [ManyBody.cutEquiv_symm_apply_not_mem (X := fun _ ↦ Fin q) a b hi',
            ManyBody.cutEquiv_symm_apply_not_mem (X := fun _ ↦ Fin q) (eA a) (eB1 b) hi]
      · congr 1; funext i
        have hi' : (⟨n1 + i.val, by omega⟩ : Fin (n1 + n2)) ∉ interval (n1 + n2) 0 j := by
          simp [mem_interval]; omega
        rw [ManyBody.cutEquiv_symm_apply_not_mem (X := fun _ ↦ Fin q) a b hi']
    rw [hfac]
    exact (((Matrix.rank_mul_le_left _ _).trans
        (Matrix.rank_submatrix_le_of_finite_width _ eA eB1)).trans
      (hf1.rank_cutMatrix_le (ψ := ψ1) hj0 hlt)).trans
        ((le_max_left b1 b2).trans (le_max_right _ _))
  · subst hEq
    let eA : ManyBody.RegionConfig (fun _ : Fin (j + n2) ↦ Fin q) (interval (j + n2) 0 j) →
        (Fin j → Fin q) :=
      fun a i ↦ a ⟨⟨i.val, by omega⟩, mem_interval.mpr ⟨Nat.zero_le _, i.isLt⟩⟩
    let eB : ({t : Fin (j + n2) // t ∉ interval (j + n2) 0 j} → Fin q) → (Fin n2 → Fin q) :=
      fun b i ↦ b ⟨⟨j + i.val, by omega⟩, by simp [mem_interval]⟩
    have hfac : cutMatrix (interval (j + n2) 0 j) ψ =
        Matrix.vecMulVec (fun a ↦ f1 (eA a)) (fun b ↦ f2 (eB b)) := by
      ext a b
      rw [ManyBody.cutMatrix_apply, Matrix.vecMulVec_apply]
      change f1 _ * f2 _ = f1 (eA a) * f2 (eB b)
      congr 1
      · congr 1; funext i
        have hi' : (⟨i.val, by omega⟩ : Fin (j + n2)) ∈ interval (j + n2) 0 j :=
          mem_interval.mpr ⟨Nat.zero_le _, i.isLt⟩
        rw [ManyBody.cutEquiv_symm_apply_mem (X := fun _ ↦ Fin q) a b hi']
      · congr 1; funext i
        have hi' : (⟨j + i.val, by omega⟩ : Fin (j + n2)) ∉ interval (j + n2) 0 j := by
          simp [mem_interval]
        rw [ManyBody.cutEquiv_symm_apply_not_mem (X := fun _ ↦ Fin q) a b hi']
    rw [hfac]
    exact (Matrix.rank_vecMulVec_le _ _).trans (le_max_left 1 _)
  · let eA1 : ManyBody.RegionConfig (fun _ : Fin (n1 + n2) ↦ Fin q) (interval (n1 + n2) 0 j) →
        (Fin n1 → Fin q) :=
      fun a i ↦ a ⟨⟨i.val, by omega⟩, mem_interval.mpr ⟨Nat.zero_le _, by dsimp; omega⟩⟩
    let eA2 : ManyBody.RegionConfig (fun _ : Fin (n1 + n2) ↦ Fin q) (interval (n1 + n2) 0 j) →
        ManyBody.RegionConfig (fun _ : Fin n2 ↦ Fin q) (interval n2 0 (j - n1)) :=
      fun a t ↦ a ⟨⟨n1 + t.val.val, by omega⟩,
        mem_interval.mpr ⟨Nat.zero_le _, by have := (mem_interval.mp t.property).2; dsimp; omega⟩⟩
    let eB : ({t : Fin (n1 + n2) // t ∉ interval (n1 + n2) 0 j} → Fin q) →
        ({t : Fin n2 // t ∉ interval n2 0 (j - n1)} → Fin q) :=
      fun b t ↦ b ⟨⟨n1 + t.val.val, by omega⟩, fun h ↦
        t.property (mem_interval.mpr ⟨Nat.zero_le _, by
          have := (mem_interval.mp h).2; dsimp at this; omega⟩)⟩
    have hfac : cutMatrix (interval (n1 + n2) 0 j) ψ =
        Matrix.diagonal (fun a ↦ f1 (eA1 a)) *
          (cutMatrix (interval n2 0 (j - n1)) ψ2).submatrix eA2 eB := by
      ext a b
      rw [Matrix.diagonal_mul, ManyBody.cutMatrix_apply, Matrix.submatrix_apply,
        ManyBody.cutMatrix_apply]
      change f1 _ * f2 _ = f1 (eA1 a) * f2 _
      congr 1
      · congr 1; funext i
        have hi' : (⟨i.val, by omega⟩ : Fin (n1 + n2)) ∈ interval (n1 + n2) 0 j :=
          mem_interval.mpr ⟨Nat.zero_le _, by dsimp; omega⟩
        rw [ManyBody.cutEquiv_symm_apply_mem (X := fun _ ↦ Fin q) a b hi']
      · congr 1; funext i
        by_cases hi : i ∈ interval n2 0 (j - n1)
        · have hi' : (⟨n1 + i.val, by omega⟩ : Fin (n1 + n2)) ∈ interval (n1 + n2) 0 j :=
            mem_interval.mpr ⟨Nat.zero_le _, by have := (mem_interval.mp hi).2; dsimp; omega⟩
          rw [ManyBody.cutEquiv_symm_apply_mem (X := fun _ ↦ Fin q) a b hi',
            ManyBody.cutEquiv_symm_apply_mem (X := fun _ ↦ Fin q) (eA2 a) (eB b) hi]
        · have hi' : (⟨n1 + i.val, by omega⟩ : Fin (n1 + n2)) ∉ interval (n1 + n2) 0 j := fun h ↦
            hi (mem_interval.mpr ⟨Nat.zero_le _, by
              have := (mem_interval.mp h).2; dsimp at this; omega⟩)
          rw [ManyBody.cutEquiv_symm_apply_not_mem (X := fun _ ↦ Fin q) a b hi',
            ManyBody.cutEquiv_symm_apply_not_mem (X := fun _ ↦ Fin q) (eA2 a) (eB b) hi]
    rw [hfac]
    exact (((Matrix.rank_mul_le_right _ _).trans
        (Matrix.rank_submatrix_le_of_finite_width _ eA2 eB)).trans
      (hf2.rank_cutMatrix_le (ψ := ψ2) (by omega) (by omega))).trans
        ((le_max_right b1 b2).trans (le_max_right _ _))

private theorem isOpenMPS_concat_eq {n n1 n2 q b1 b2 : ℕ} (hn : n1 + n2 = n)
    {f1 : (Fin n1 → Fin q) → ℂ} {f2 : (Fin n2 → Fin q) → ℂ}
    (hf1 : IsOpenMPS n1 q b1 f1) (hf2 : IsOpenMPS n2 q b2 f2) :
    IsOpenMPS n q (max 1 (max b1 b2))
      (fun x ↦ f1 (fun i ↦ x ⟨i.val, by omega⟩) * f2 (fun i ↦ x ⟨n1 + i.val, by omega⟩)) := by
  subst hn
  exact isOpenMPS_concat hf1 hf2

/-- Merging two adjacent interval subspaces `S1` (dim `≤ d1`, MPS bond `≤ b1`) and `S2` (dim
`≤ d2`, MPS bond `≤ b2`) produces vectors of open-MPS bond at most `d1 * d2 * max 1 (max b1 b2)`.
Supporting ALVV, arXiv:1602.08828v2, Lemma `l:t`, lines 500–523. -/
theorem isIntervalOpenMPS_adjacentIntervalMerge {L q p k r d1 d2 b1 b2 : ℕ}
    (hpk : p ≤ k) (hkr : k ≤ r) (hrL : r ≤ L)
    {S1 : Submodule ℂ (EuclideanSpace ℂ (interval L p k → Fin q))}
    {S2 : Submodule ℂ (EuclideanSpace ℂ (interval L k r → Fin q))}
    (hd1 : Module.finrank ℂ S1 ≤ d1) (hd2 : Module.finrank ℂ S2 ≤ d2)
    (hb1 : ∀ v ∈ S1, IsIntervalOpenMPS hpk (hkr.trans hrL) b1 v)
    (hb2 : ∀ v ∈ S2, IsIntervalOpenMPS hkr hrL b2 v)
    {w : EuclideanSpace ℂ (interval L p r → Fin q)}
    (hw : w ∈ adjacentIntervalMerge L q p k r hpk hkr S1 S2) :
    IsIntervalOpenMPS (hpk.trans hkr) hrL (d1 * d2 * max 1 (max b1 b2)) w := by
  let e1 := stdOrthonormalBasis ℂ S1
  let e2 := stdOrthonormalBasis ℂ S2
  let Φm : EuclideanSpace ℂ (interval L p k → Fin q) ⊗[ℂ]
      EuclideanSpace ℂ (interval L k r → Fin q) →ₗ[ℂ]
      EuclideanSpace ℂ (interval L p r → Fin q) :=
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (ManyBody.configurationCongr (fun _ : Fin L ↦ Fin q)
        (ManyBody.interval_union_interval hpk hkr))).toLinearEquiv.toLinearMap).comp
      (Entropy.unionTensorCoordinates q (interval L p k) (interval L k r)
        (ManyBody.disjoint_interval_interval p k r)).symm.toLinearEquiv.toLinearMap
  let gen : Fin (Module.finrank ℂ S1 * Module.finrank ℂ S2) →
      EuclideanSpace ℂ (interval L p r → Fin q) :=
    fun idx ↦ Φm ((e1 (finProdFinEquiv.symm idx).1 : _) ⊗ₜ[ℂ]
      (e2 (finProdFinEquiv.symm idx).2 : _))
  have hw_span : w ∈ Submodule.span ℂ (Set.range gen) := by
    rw [adjacentIntervalMerge, Entropy.regionTensorMerge, ← Submodule.map_comp] at hw
    obtain ⟨t, ht, rfl⟩ := Submodule.mem_map.mp hw
    obtain ⟨y, rfl⟩ := ht
    clear hw
    induction y using TensorProduct.inductionOn with
    | tmul u v =>
      change Φm ((u : _) ⊗ₜ[ℂ] (v : _)) ∈ Submodule.span ℂ (Set.range gen)
      rw [← e1.sum_repr' u, ← e2.sum_repr' v]
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, TensorProduct.sum_tmul,
        TensorProduct.tmul_sum, TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_sum,
        map_smul]
      have hmem (i j) : Φm ((e1 i : _) ⊗ₜ[ℂ] (e2 j : _)) ∈ Submodule.span ℂ (Set.range gen) :=
        Submodule.subset_span ⟨finProdFinEquiv (i, j), by simp [gen]⟩
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hmem i j))
    | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  have hgen (idx : Fin (Module.finrank ℂ S1 * Module.finrank ℂ S2)) :
      IsIntervalOpenMPS (hpk.trans hkr) hrL (max 1 (max b1 b2)) (gen idx) := by
    let u := (e1 (finProdFinEquiv.symm idx).1 : EuclideanSpace ℂ (interval L p k → Fin q))
    let v := (e2 (finProdFinEquiv.symm idx).2 : EuclideanSpace ℂ (interval L k r → Fin q))
    have hcat := isOpenMPS_concat_eq (show (k - p) + (r - k) = r - p by omega)
      (hb1 u (e1 _).property) (hb2 v (e2 _).property)
    have hcongr_gen : ∀ {R T : Finset (Fin L)} (h : R = T)
        (c : ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) T) (t : ↥R),
        (ManyBody.configurationCongr (fun _ : Fin L ↦ Fin q) h).symm c t =
          c ⟨t.val, h ▸ t.property⟩ := by
      intro R T h; subst h; intro c t; rfl
    have hEq : (fun x : Fin (r - p) → Fin q ↦ gen idx
        (fun t ↦ x ((intervalShiftOrderIso (hpk.trans hkr) hrL).symm t))) =
      fun x ↦
        u (fun t ↦ x ⟨((intervalShiftOrderIso hpk (hkr.trans hrL)).symm t).val, by omega⟩) *
        v (fun t ↦ x ⟨(k - p) + ((intervalShiftOrderIso hkr hrL).symm t).val, by omega⟩) := by
      funext x
      change (Entropy.unionTensorCoordinates q (interval L p k) (interval L k r)
        (ManyBody.disjoint_interval_interval p k r)).symm (u ⊗ₜ[ℂ] v) _ = _
      rw [Entropy.unionTensorCoordinates_symm_tmul_apply]
      refine congrArg₂ (· * ·) (congrArg u.ofLp ?_) (congrArg v.ofLp ?_)
      · funext t
        change (ManyBody.configurationCongr (fun _ : Fin L ↦ Fin q)
          (ManyBody.interval_union_interval hpk hkr)).symm _ _ = _
        rw [hcongr_gen]
        rfl
      · funext t
        change (ManyBody.configurationCongr (fun _ : Fin L ↦ Fin q)
          (ManyBody.interval_union_interval hpk hkr)).symm _ _ = _
        rw [hcongr_gen]
        have ht := mem_interval.mp t.property
        change x ⟨t.val.val - p, _⟩ = x ⟨(k - p) + (t.val.val - k), _⟩
        congr 1; apply Fin.ext; dsimp; omega
    dsimp only [IsIntervalOpenMPS]
    rw [hEq]
    exact hcat
  exact IsOpenMPS.mono (isIntervalOpenMPS_of_mem_span_range gen hgen hw_span)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul hd1 hd2))

/-- The canonical range sample of an interval subspace is contained in the input subspace, so it
preserves every interval open-MPS bond bound. Supporting ALVV, arXiv:1602.08828v2, Lemma `l:rs`,
lines 530–558. -/
theorem canonicalIntervalRangeSample_le {L q p r s : ℕ}
    (W : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (U : Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :
    canonicalIntervalRangeSample L q p r s W U ≤ W := by
  let e := (Fintype.equivFin (interval L p r → Fin q)).symm
  let I := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let P := ((Matrix.toEuclideanCLM (n := interval L p r → Fin q) (𝕜 := ℂ)).symm
    W.starProjection).reindex e.symm e.symm
  have hsub : Matrix.randomRangeSubspace P s U ≤ LinearMap.range (Matrix.toEuclideanLin P) :=
    Submodule.randomSubspace_le _ _ _
  calc canonicalIntervalRangeSample L q p r s W U
      ≤ (LinearMap.range (Matrix.toEuclideanLin P)).map I.toLinearMap := Submodule.map_mono hsub
    _ = (W.map I.symm.toLinearMap).map I.toLinearMap := by
        rw [Matrix.range_reindex_projectionMatrix e W]
    _ = W := by
        rw [← Submodule.map_comp]
        ext x
        simp only [Submodule.mem_map, LinearMap.coe_comp, Function.comp_apply]
        exact ⟨fun ⟨y, hy, hxy⟩ ↦ by
            have hI : I (I.symm y) = y := I.apply_symm_apply y
            change I (I.symm y) = x at hxy
            rw [hI] at hxy
            exact hxy ▸ hy,
          fun hx ↦ ⟨x, hx, I.apply_symm_apply x⟩⟩

end MergeAndSample

section MPOAndWordFamily

/-- The identity operator on `[p, r)` has interval open-MPO bond at most any `B ≥ 1`. -/
theorem isIntervalOpenMPO_one {L q p r B : ℕ} (hB : 1 ≤ B) (hpr : p ≤ r) (hrL : r ≤ L) :
    IsIntervalOpenMPO (q := q) hpr hrL B 1 := by
  change IsOpenMPS (r - p) (q * q) B (fun z ↦ intervalReadMat (q := q) hpr hrL 1
    (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (z v)).1)
    (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (z v)).2))
  rw [intervalReadMat_one (q := q) hpr hrL,
    MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le]
  intro k _ _
  have hone : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
      (1 : Matrix (Fin (r - p) → Fin q) _ ℂ) (interval (r - p) 0 k) := by
    change (1 : Matrix (Fin (r - p) → Fin q) _ ℂ) ∈
      ManyBody.supportedOperators (fun _ ↦ Fin q) (interval (r - p) 0 k)
    exact Subalgebra.one_mem _
  exact (hone.operatorSchmidtRank_cutOperator_le_one (Or.inl le_rfl)).trans hB

/-- Multiplying two interval open-MPOs multiplies their open-MPO bond bounds. Supporting ALVV,
arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` and `t:alg2`. -/
theorem IsIntervalOpenMPO.mul {L q p r B1 B2 : ℕ} {hpr : p ≤ r} {hrL : r ≤ L}
    {M1 M2 : Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ}
    (hM1 : IsIntervalOpenMPO hpr hrL B1 M1) (hM2 : IsIntervalOpenMPO hpr hrL B2 M2) :
    IsIntervalOpenMPO hpr hrL (B1 * B2) (M1 * M2) := by
  have h1 := (MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le
    (intervalReadMat hpr hrL M1)).mp hM1
  have h2 := (MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le
    (intervalReadMat hpr hrL M2)).mp hM2
  change IsOpenMPS (r - p) (q * q) (B1 * B2) (fun z ↦ intervalReadMat hpr hrL (M1 * M2)
    (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (z v)).1)
    (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (z v)).2))
  rw [MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le, intervalReadMat_mul]
  intro k hk0 hk
  have hcm : ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval (r - p) 0 k)
      (intervalReadMat hpr hrL M1 * intervalReadMat hpr hrL M2) =
      ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval (r - p) 0 k)
        (intervalReadMat hpr hrL M1) *
      ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval (r - p) 0 k)
        (intervalReadMat hpr hrL M2) :=
    (Matrix.submatrix_mul_equiv _ _ _ _ _).symm
  rw [hcm]
  exact (Matrix.operatorSchmidtRank_mul_le _ _).trans (Nat.mul_le_mul (h1 k hk0 hk) (h2 k hk0 hk))

/-- Applying an interval open-MPO of bond `B` to an interval open-MPS of bond `b` gives an
interval open-MPS of bond at most `B * b`. -/
theorem IsIntervalOpenMPO.apply_openMPS {L q p r B b : ℕ} {hpr : p ≤ r} {hrL : r ≤ L}
    {M : Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ}
    {v : EuclideanSpace ℂ (interval L p r → Fin q)}
    (hM : IsIntervalOpenMPO hpr hrL B M) (hv : IsIntervalOpenMPS hpr hrL b v) :
    IsIntervalOpenMPS hpr hrL (B * b) (Matrix.toEuclideanCLM (𝕜 := ℂ) M v) := by
  have hMcut := (MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le
    (intervalReadMat hpr hrL M)).mp hM
  have hres := IsOpenMPS.toEuclideanLin (ψ := intervalReadVec hpr hrL v) hv
    (intervalReadMat hpr hrL M) hMcut
  rw [← intervalReadVec_toEuclideanCLM hpr hrL M v] at hres
  exact hres

/-- Every vector in the image of a subspace `S` (dim `≤ d`, MPS bond `≤ b`) under all words of
length `power` in `n` interval open-MPOs of bond `≤ B` has open-MPS bond at most
`n ^ power * d * (B ^ power * b)`. Supporting ALVV, arXiv:1602.08828v2, Lemma `l:er` and
Theorem `t:alg2`. -/
theorem isIntervalOpenMPS_iSup_wordFamily {L q p r n B power d b : ℕ}
    (hpr : p ≤ r) (hrL : r ≤ L)
    (W : Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ)
    (hW : ∀ i, IsIntervalOpenMPO hpr hrL B (W i))
    {S : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))}
    (hd : Module.finrank ℂ S ≤ d) (hb : ∀ v ∈ S, IsIntervalOpenMPS hpr hrL b v)
    {w : EuclideanSpace ℂ (interval L p r → Fin q)}
    (hw : w ∈ ⨆ u, S.map (wordFamily (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (W j)) power
      u).toLinearMap) :
    IsIntervalOpenMPS hpr hrL (n ^ power * d * (B ^ power * b)) w := by
  let F := fun j : Fin n ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (W j)
  let eS := stdOrthonormalBasis ℂ S
  let wordMat : Fin (n ^ power) → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ :=
    fun u ↦ (List.ofFn (fun j : Fin power ↦ W ((finFunctionFinEquiv.symm u) j))).prod
  have hword_eq (u : Fin (n ^ power)) :
      wordFamily F power u = Matrix.toEuclideanCLM (𝕜 := ℂ) (wordMat u) := by
    have hlist : ∀ l : List (Fin n),
        (l.map F).prod = Matrix.toEuclideanCLM (𝕜 := ℂ) (l.map W).prod := by
      intro l; induction l with
      | nil => ext v x; simp [Matrix.toEuclideanCLM]
      | cons a tl ih =>
        simp only [List.map_cons, List.prod_cons, ih]
        ext v x
        change Matrix.mulVec (W a) (Matrix.mulVec (tl.map W).prod v.ofLp) x =
          Matrix.mulVec (W a * (tl.map W).prod) v.ofLp x
        rw [Matrix.mulVec_mulVec]
    simpa only [wordFamily, wordMat, List.map_ofFn, Function.comp_def] using
      hlist (List.ofFn (fun j : Fin power ↦ (finFunctionFinEquiv.symm u) j))
  have hword_mpo (u : Fin (n ^ power)) : IsIntervalOpenMPO hpr hrL (B ^ power) (wordMat u) := by
    have hlist : ∀ l : List (Fin n), IsIntervalOpenMPO hpr hrL (B ^ l.length) (l.map W).prod := by
      intro l; induction l with
      | nil => simpa using isIntervalOpenMPO_one (q := q) (le_refl 1) hpr hrL
      | cons a tl ih =>
        simpa only [List.map_cons, List.prod_cons, List.length_cons, pow_succ'] using
          (hW a).mul ih
    simpa only [wordMat, List.map_ofFn, List.length_ofFn, Function.comp_def] using
      hlist (List.ofFn (fun j : Fin power ↦ (finFunctionFinEquiv.symm u) j))
  let gen : Fin (n ^ power * Module.finrank ℂ S) → EuclideanSpace ℂ (interval L p r → Fin q) :=
    fun idx ↦ wordFamily F power (finProdFinEquiv.symm idx).1
      (eS (finProdFinEquiv.symm idx).2 : EuclideanSpace ℂ (interval L p r → Fin q))
  have hw_span : w ∈ Submodule.span ℂ (Set.range gen) := by
    have hle : (⨆ u, S.map (wordFamily F power u).toLinearMap) ≤
        Submodule.span ℂ (Set.range gen) := by
      refine iSup_le fun u ↦ ?_
      rintro _ ⟨v, hv, rfl⟩
      have hv_eq : v = ∑ j, inner ℂ (eS j) ⟨v, hv⟩ •
          (eS j : EuclideanSpace ℂ (interval L p r → Fin q)) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          congrArg Subtype.val (eS.sum_repr' ⟨v, hv⟩).symm
      rw [hv_eq, map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ by
        rw [map_smul]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨finProdFinEquiv (u, j), by simp [gen]⟩)
    exact hle hw
  have hgen (idx : Fin (n ^ power * Module.finrank ℂ S)) :
      IsIntervalOpenMPS hpr hrL (B ^ power * b) (gen idx) := by
    dsimp only [gen]
    rw [hword_eq]
    exact (hword_mpo _).apply_openMPS (hb _ (eS _).property)
  exact IsOpenMPS.mono (isIntervalOpenMPS_of_mem_span_range gen hgen hw_span)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd))

end MPOAndWordFamily

section FullIntervalOpenMPS

/-- On the full chain `[0, L)`, `IsIntervalOpenMPS` is equivalent to `IsOpenMPS` of
`fullIntervalRead`. -/
theorem isIntervalOpenMPS_fullInterval_iff {L q b : ℕ}
    (v : EuclideanSpace ℂ (interval L 0 L → Fin q)) :
    IsIntervalOpenMPS (Nat.zero_le L) le_rfl b v ↔ IsOpenMPS L q b (fullIntervalRead L q v) := by
  have hlen : L - 0 = L := Nat.sub_zero L
  have hfun : (fun x : Fin L → Fin q ↦ v (fun u ↦ x ⟨u.val.val - 0, by omega⟩)) =
      fullIntervalRead L q v := by
    funext x; rfl
  unfold IsIntervalOpenMPS
  cases hlen
  exact Iff.of_eq (congrArg (IsOpenMPS L q b) hfun)

/-- Applying a full-chain open-MPO `Kmat` of bond `≤ B` via `fullIntervalFilter` multiplies the
full-interval open-MPS bond bound by at most `B`. -/
theorem isIntervalOpenMPS_fullIntervalFilter {L q B b : ℕ}
    (Kmat : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hK : IsOpenMPS L (q * q) B (fun w ↦ Kmat
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)))
    {v : EuclideanSpace ℂ (interval L 0 L → Fin q)}
    (hv : IsIntervalOpenMPS (Nat.zero_le L) le_rfl b v) :
    IsIntervalOpenMPS (Nat.zero_le L) le_rfl (B * b)
      (fullIntervalFilter L q (Matrix.toEuclideanCLM (𝕜 := ℂ) Kmat) v) := by
  rw [isIntervalOpenMPS_fullInterval_iff] at hv ⊢
  have hKcut := (MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le Kmat).mp hK
  have hv_eq : fullIntervalEquiv L q v = WithLp.toLp 2 (fullIntervalRead L q v) := by
    ext x; rfl
  have hout : fullIntervalRead L q
      (fullIntervalFilter L q (Matrix.toEuclideanCLM (𝕜 := ℂ) Kmat) v) =
      fun x ↦ Matrix.toEuclideanLin Kmat (fullIntervalEquiv L q v) x := by
    funext x
    change ((fullIntervalEquiv L q)
      ((fullIntervalEquiv L q).symm (Matrix.toEuclideanCLM (𝕜 := ℂ) Kmat
        (fullIntervalEquiv L q v)))).ofLp x = _
    rw [(fullIntervalEquiv L q).apply_symm_apply]; rfl
  rw [hout]
  exact IsOpenMPS.toEuclideanLin (ψ := fullIntervalEquiv L q v) (by simpa [hv_eq] using hv)
    Kmat hKcut

end FullIntervalOpenMPS

end TNLean.MPS.AreaLaw.ALVV
