/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import TNLean.MPS.CanonicalForm.FixedPointApproximation.SecondOrderOverlap
public import TNLean.MPS.Transfer.RenormalizationFixedPoint.BlockIsometryState
import QICLean.Algebra.Matrix.MatrixCyclicPathSum
import QICLean.Analysis.FunctionalCalculus.SqrtHolder
import QICLean.Analysis.Norm.NormedRingTelescoping
import TNLean.MPS.CanonicalForm.FixedPointApproximation.PositivePartRate
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Ordered overlap with varying density-matrix references

The reference density matrices may vary between blocks and may be singular. The global
square-root Hölder estimate gives constants uniform over all references of trace one.
The pair on the bond leaving block `j` uses the reference of the following block.

**Scope restriction (ordered mixing):** these are quantitative sufficient conditions for
arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS". They assume
ordered-product estimates and do not infer them from qualitative finite correlation. The
overlap estimates, for corner-supported references and for a fixed bond space, are in
`CornerReferenceOverlap`. See `docs/paper-gaps/mswc24_inhomogeneous_scope.tex`.

## References

* arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS".
* arXiv:2103.13367, Supplemental Material, eq. (26) and proof of Theorem MPS_classification.
-/

@[expose] public section

open Matrix MPSTensor
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Kronecker
  Matrix.Norms.L2Operator

namespace MPSPreparation

/-- The positive-polar error is bounded by the square root of the transfer error whenever
its reference positive matrix squares to the reshuffled reference map. This is the global
Hölder estimate of arXiv:2103.13367, Supplemental Material, eq. (26). -/
theorem exists_norm_polarPos_sub_le_sqrt_transferMatrix_of_square (D : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α : Type} [Fintype α] (A : MPTensor α (Fin D))
      (T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ))
      (H : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ), H.PosSemidef →
      (∀ a b, (H * H) a b = T (Matrix.single b.2 a.2 1) b.1 a.1) →
      ‖Matrix.polarPos (physicalMatrix A) - H‖ ≤
        K * Real.sqrt ‖transferMatrix (Kraus.mapLM A) - transferMatrix T‖ := by
  obtain ⟨K, hK, hgram⟩ := exists_norm_gram_transferMatrix_sub_le_of_entries D
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, fun {α} _ A T H hH hsq => ?_⟩
  have hHH : (H * H).PosSemidef := by
    simpa only [hH.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self H
  have hsqrt := CFC.norm_sqrt_sub_sqrt_le
    (Matrix.posSemidef_conjTranspose_mul_self (physicalMatrix A)).nonneg hHH.nonneg
  rw [CFC.sqrt_mul_self H hH.nonneg] at hsqrt
  refine hsqrt.trans ?_
  calc Real.sqrt ‖(physicalMatrix A)ᴴ * physicalMatrix A - H * H‖
      ≤ Real.sqrt (K * ‖transferMatrix (Kraus.mapLM A) - transferMatrix T‖) :=
        Real.sqrt_le_sqrt (hgram A T (H * H) hsq).1
    _ = _ := Real.sqrt_mul hK.le _

/-- Site-dependent fixed-point tensors give the nearest-neighbor pair of the *following*
site on each outgoing bond. This cyclic shift is invisible in the constant-reference case. -/
theorem mpvFamily_fixedPointTensor {D M : ℕ} [NeZero M]
    (σ : Fin M → Matrix (Fin D) (Fin D) ℂ) (τ : Fin M → Fin (D * D)) :
    mpvFamily (fun j => fixedPointTensor (σ j)) τ =
      pairFamilyState (fun j => fixedPointPair (σ (finRotate M j)))
        (fun j => finProdFinEquiv.symm (τ j)) := by
  classical
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  set S := fun j => CFC.sqrt (σ j)
  set l := fun j => (finProdFinEquiv.symm (τ j)).1
  set r := fun j => (finProdFinEquiv.symm (τ j)).2
  have hletter : ∀ j, fixedPointTensor (σ j) (τ j) =
      S j * Matrix.single (l j) (r j) (1 : ℂ) := fun _ => rfl
  have hentry (j : Fin (L + 1)) (a b : Fin D) :
      (S j * Matrix.single (l j) (r j) (1 : ℂ)) a b =
        if b = r j then S j a (l j) else 0 := by
    split_ifs with h
    · subst b; simp
    · exact Matrix.mul_single_apply_of_ne (hbj := h) ..
  rw [mpvFamily, Matrix.trace_ofFn_prod_eq_sum_cyclic]
  simp only [hletter, hentry]
  rw [Finset.sum_eq_single (fun j => r ((finRotate (L + 1)).symm j))]
  · simp only [Equiv.symm_apply_apply, ite_true]
    rw [pairFamilyState]
    exact (Fintype.prod_equiv (finRotate (L + 1)) _ _ (fun j => by
      simp only [Equiv.symm_apply_apply]; rfl)).symm
  · intro t _ ht
    have : ∃ j, t (finRotate (L + 1) j) ≠ r j := by
      by_contra h
      push Not at h
      exact ht (funext fun j => by simpa using h ((finRotate (L + 1)).symm j))
    obtain ⟨j, hj⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.2 fun h => absurd h hj)
  · simp

/-- The overlap of two inhomogeneous periodic tensor families is the trace of the ordered
mixed-transfer product. -/
theorem sum_mpvFamily_mul_star_mpvFamily {D M κ : ℕ} [NeZero M]
    (X Y : Fin M → MPSTensor κ D) :
    ∑ u : Fin M → Fin κ, mpvFamily X u * star (mpvFamily Y u) =
      Matrix.trace (List.ofFn fun j => transferMatrix (Kraus.mixedMapLM (X j) (Y j))).prod := by
  classical
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  rw [Matrix.trace_ofFn_prod_eq_sum_cyclic]
  simp_rw [transferMatrix_mixedMapLM_apply, Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mpvFamily, Matrix.trace_ofFn_prod_eq_sum_cyclic, mpvFamily,
    Matrix.trace_ofFn_prod_eq_sum_cyclic, star_sum, Finset.sum_mul_sum,
    ← (Equiv.arrowProdEquivProdArrow (Fin (L + 1)) (fun _ => Fin D) (fun _ => Fin D)).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [star_prod, ← Finset.prod_mul_distrib]
  rfl

/-- Transfer matrices of density reset maps and the linear mixed-transfer maps against
their positive tensors have bounds depending only on the ambient bond dimension. -/
theorem exists_uniform_reference_bounds (D : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ σ : Matrix (Fin D) (Fin D) ℂ,
      σ.PosSemidef → σ.trace = 1 →
      ‖transferMatrix (Kraus.mapLM (fixedPointTensor σ))‖ ≤ c ∧
      ‖LinearMap.toContinuousLinearMap
        (transferMatrixLM ∘ₗ mixedMapLMLeft (fixedPointTensor σ) ∘ₗ
          (ofPhysicalMatrixLM (D := D)))‖ ≤ c := by
  classical
  let F (S : Matrix (Fin D) (Fin D) ℂ) : MPSTensor (D * D) D := fun i =>
    Sᴴ * Matrix.single (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 (1 : ℂ)
  let L : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ]
      (Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ →L[ℂ]
        Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :=
    { toFun := fun S => LinearMap.toContinuousLinearMap
        (transferMatrixLM ∘ₗ mixedMapLMLeft (F S) ∘ₗ ofPhysicalMatrixLM)
      map_add' := by
        intro S T
        apply ContinuousLinearMap.ext
        intro G
        change transferMatrixLM (Kraus.mixedMapLM (ofPhysicalMatrixLM G) (F (S + T))) =
          transferMatrixLM (Kraus.mixedMapLM (ofPhysicalMatrixLM G) (F S)) +
            transferMatrixLM (Kraus.mixedMapLM (ofPhysicalMatrixLM G) (F T))
        rw [← map_add]
        congr 1
        ext X : 1
        simp [F, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.mul_add,
          Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro z S
        apply ContinuousLinearMap.ext
        intro G
        change transferMatrixLM (Kraus.mixedMapLM (ofPhysicalMatrixLM G) (F (z • S))) =
          z • transferMatrixLM (Kraus.mixedMapLM (ofPhysicalMatrixLM G) (F S))
        rw [← map_smul]
        congr 1
        ext X : 1
        simp [F, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Finset.smul_sum] }
  let Lc := LinearMap.toContinuousLinearMap L
  let R : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ]
      Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
    { toFun := fun σ => transferMatrix ((Matrix.traceLinearMap (Fin D) ℂ ℂ).smulRight σ)
      map_add' := by intro S T; ext a b; simp [transferMatrix, mul_add]
      map_smul' := by intro z S; ext a b; simp [transferMatrix, mul_comm, mul_assoc] }
  let Rc := LinearMap.toContinuousLinearMap R
  obtain ⟨B, hB⟩ := (densityMatrices_isCompact (D := D)).isBounded.exists_norm_le
  let c := 1 + ‖Rc‖ * |B| + ‖Lc‖ * Real.sqrt |B|
  have hRpos : 0 ≤ ‖Rc‖ * |B| := by positivity
  have hLpos : 0 ≤ ‖Lc‖ * Real.sqrt |B| := by positivity
  refine ⟨c, by dsimp [c]; linarith, fun σ hσ htr => ?_⟩
  have hn : ‖σ‖ ≤ |B| := (hB σ ⟨hσ, htr⟩).trans (le_abs_self B)
  constructor
  · have heq : transferMatrix (Kraus.mapLM (fixedPointTensor σ)) = Rc σ := by
      change transferMatrix (Kraus.mapLM (fixedPointTensor σ)) =
        transferMatrix ((Matrix.traceLinearMap (Fin D) ℂ ℂ).smulRight σ)
      congr 1
      exact LinearMap.ext fun X => transferMap_fixedPointTensor_apply hσ X
    rw [heq]
    exact (Rc.le_opNorm σ).trans ((mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans
      (by dsimp [c]; linarith))
  · have hF : F (CFC.sqrt σ) = fixedPointTensor σ := by
      funext i
      dsimp [F, fixedPointTensor]
      rw [(Matrix.isHermitian_iff_isSelfAdjoint.mpr (CFC.sqrt_nonneg σ).isSelfAdjoint).eq]
    rw [← hF]
    change ‖Lc (CFC.sqrt σ)‖ ≤ c
    have hs : ‖CFC.sqrt σ‖ ≤ Real.sqrt |B| := by
      rw [CFC.norm_sqrt σ hσ.nonneg]
      exact Real.sqrt_le_sqrt hn
    exact (Lc.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans
      (by dsimp [c]; linarith))

/-- Bounded products of reference matrices and errors `‖X_j - Y_j‖ ≤ L ε` give a uniform
exponential bound for the trace of an ordered product. This is the ordered telescoping argument
of arXiv:2103.13367, Supplemental Material, proof of Theorem MPS_classification, followed by
the matrix trace bound. -/
theorem exists_norm_trace_prod_sub_trace_prod_le_of_reference_bounds (D : ℕ) (c L : ℝ)
    (hc : 1 ≤ c) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℕ} (X : Fin M → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
      (Y : ℕ → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) {ε : ℝ}, 0 ≤ ε →
      (∀ a n : ℕ, ‖((List.range n).map (fun j => Y (a + j))).prod‖ ≤ c) →
      (∀ j : Fin M, ‖X j - Y j‖ ≤ L * ε) →
      ‖Matrix.trace (List.ofFn X).prod - Matrix.trace ((List.range M).map Y).prod‖ ≤
        C * (M * ε) * Real.exp (C * (M * ε)) := by
  let trL := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin D × Fin D) ℂ ℂ)
  let K := c * L
  have hc0 : 0 ≤ c := by linarith
  have hK : 0 ≤ K := mul_nonneg hc0 hL
  let C := ‖trL‖ * c * K + K + 1
  refine ⟨C, by dsimp [C]; positivity, fun {M} X Y ε hε hY hXY => ?_⟩
  let X' : ℕ → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ := fun j =>
    if h : j < M then X ⟨j, h⟩ else Y j
  have hX' : ∀ j, ‖X' j - Y j‖ ≤ L * ε := fun j => by
    dsimp only [X']
    split_ifs with h
    · exact hXY ⟨j, h⟩
    · rw [sub_self, norm_zero]; positivity
  have hprod : List.ofFn X = (List.range M).map X' := by
    refine List.ext_getElem (by simp) fun i h _ => ?_
    have hi : i < M := by simpa using h
    simp [X', hi]
  have ht := norm_prod_range_sub_prod_range_le_of_forall_norm_prod_le hY hX' M
  have hgeom := one_add_pow_sub_one_le_mul_exp (show 0 ≤ c * (L * ε) by positivity) M
  rw [← Matrix.trace_sub, hprod]
  change ‖trL _‖ ≤ _
  calc ‖trL _‖ ≤ ‖trL‖ * ‖((List.range M).map X').prod - ((List.range M).map Y).prod‖ :=
        trL.le_opNorm _
    _ ≤ ‖trL‖ * (c * ((1 + c * (L * ε)) ^ M - 1)) := by gcongr
    _ ≤ ‖trL‖ * (c * (M * (c * (L * ε)) * Real.exp (M * (c * (L * ε))))) := by gcongr
    _ = ‖trL‖ * c * K * (M * ε) * Real.exp (K * (M * ε)) := by dsimp [K]; ring_nf
    _ ≤ C * (M * ε) * Real.exp (C * (M * ε)) := by
        have hKC : K ≤ C := by
          dsimp [C]
          linarith [mul_nonneg (mul_nonneg (norm_nonneg trL) hc0) hK]
        have hKC' : ‖trL‖ * c * K ≤ C := by dsimp [C]; linarith
        gcongr

end MPSPreparation
