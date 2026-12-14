/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.Circuit.ControlledTargetQRProduct

/-!
# Clean controlled synthesis from the QR words

The rounded sweep and its target circuit implement the adjoint
elimination product with one shared arithmetic evaluation. A triangular
factor estimate controls the distance to the desired unitary.

Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/


open Matrix ManyBody QuantumCircuit Std.Sat
open scoped Std.Sat.AIG Matrix.Norms.L2Operator

namespace MPUCircuit

open ArctanCircuit

private theorem targetByControlWord_conjTranspose {T C : Type} [Fintype C]
    (V : (C → Bool) → Matrix (T → Bool) (T → Bool) ℂ) :
    (targetByControlWord V)ᴴ = targetByControlWord (fun x ↦ (V x)ᴴ) := by
  classical
  ext i j
  rw [conjTranspose_apply, targetByControlWord_apply, targetByControlWord_apply]
  by_cases h : (fun k : C ↦ i (.inr k)) = fun k : C ↦ j (.inr k)
  · rw [ite_eq_left h, ite_eq_left h.symm, conjTranspose_apply, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

private theorem half_mul_norm_le_toEuclideanLin_of_near_unitary {q : ℕ}
    (A V : Matrix (Fin q) (Fin q) ℂ) (hV : V ∈ unitaryGroup (Fin q) ℂ)
    (hAV : ‖A - V‖ ≤ 1 / 2) (y : EuclideanSpace ℂ (Fin q)) :
    (1 / 2 : ℝ) * ‖y‖ ≤ ‖toEuclideanLin A y‖ := by
  have hGram : Vᴴ * V = (1 : Matrix (Fin q) (Fin q) ℂ)ᴴ * 1 := by
    rw [conjTranspose_one, one_mul]
    exact mem_unitaryGroup_iff'.mp hV
  have hy : ‖toEuclideanLin V y‖ = ‖y‖ := by
    rw [norm_toEuclideanLin_apply_eq_of_conjTranspose_mul_eq hGram, toEuclideanLin_one_apply]
  have hsum : toEuclideanLin V y = toEuclideanLin (V - A) y + toEuclideanLin A y := by
    rw [map_sub, LinearMap.sub_apply, sub_add_cancel]
  have hnorm : ‖V - A‖ ≤ 1 / 2 := by rwa [norm_sub_rev]
  have hdiff := (norm_toEuclideanLin_apply_le (V - A) y).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg y))
  have h := norm_add_le (toEuclideanLin (V - A) y) (toEuclideanLin A y)
  rw [← hsum, hy] at h
  linarith

variable {α T : Type} [Hashable α] [DecidableEq α] [Fintype α] [Fintype T] [DecidableEq T]
variable {q w : ℕ} {aig : AIG α}

/-- From one graph computing approximate target matrices, compile a
single circuit with exactly erased scratch. The error combines the
distance of the exact QR unitary from the desired unitary and the
summed errors of the computed elimination stages. -/
theorem qrSynthesis_from_words [Nonempty T] (e : Fin q ≃ (T → Bool)) (a : Fin q)
    (ha : a.val + 1 = q) (p : ℕ) {v : Fin q → Fin q → (α → Bool) → ComplexWord w}
    (r : ∀ i j, ComplexWordRef aig (v i j))
    (V : (α → Bool) → Matrix (Fin q) (Fin q) ℂ) (hV : ∀ x, V x ∈ unitaryGroup (Fin q) ℂ)
    {δ u : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) (hu : 0 ≤ u)
    (hAV : ∀ x, ‖(Matrix.of fun i j ↦ (v i j x).decode (p + 6)) - V x‖ ≤ δ)
    (hw : 2 * (p + 6) + 5 < w) (hidx : q ≤ 2 ^ w) :
    let s : ℝ := (1 / 2) / (2 * Real.sqrt (q : ℝ))
    let E : ℝ := (2 + 6 / s) ^ (q * q) * u
    (2 ^ (p + 6) : ℝ)⁻¹ ≤ s / 4 →
    (q : ℝ) * ((2 + 16 / s) * (2 ^ (p + 6) : ℝ)⁻¹) ≤ u →
    E ≤ min (s / 4) (1 / 2) →
    let out := qrSweepAngleCircuit p (by omega : 2 * p + 15 ≤ w) r a
    ∃ (U : Matrix (AIGSites T out.graph → Bool) (AIGSites T out.graph → Bool) ℂ)
      (Z : (α → Bool) → Matrix (T → Bool) (T → Bool) ℂ),
      IsGateProduct (Geometry.sitesAndPairs (AIGSites T out.graph) 1 1)
        ((2 * q * q + 1) * qrStageGateBound (Fintype.card T) p +
          49152 * (aig.decls.size + qrSweepAngleNodeBound q p w)) U ∧
      IsCleanImplementation (basisInclusion (zeroAIGScratchEmbedding (T := T) out.graph))
        U (targetByControlWord Z) ∧
      ‖targetByControlWord Z - targetByControlWord (fun x ↦ reindex e e (V x))‖ ≤
        δ + (q : ℝ) * (2 + 4 * (q : ℝ)) ^ q * (3 * δ) +
        ((2 * q * q + 1 : ℕ) : ℝ) * qrStageErrorBound p s (1 / 2) E := by
  intro s E hprec hround hsmall out
  have hq : 0 < q := a.pos
  let : NeZero q := ⟨hq.ne'⟩
  let l := (qrTargetStages q).reverse
  let S := qrTargetStage e out.output
  let P := (liftAIGPerm (β := T) out.graph
      (fun x ↦ evaluateAIGPrefix out.graph x out.graph.decls.size le_rfl)).permMatrix ℂ
  let W := (l.map fun i ↦ targetByControlWord (S i)).prod
  let U := (P * W * Pᴴ)ᴴ
  let F (x : α → Bool) := (l.map fun i ↦ S i (evaluatedAIGControl out.graph x)).prod
  have hclean := isCleanImplementation_qrTargetStages e out.output
  refine ⟨U, (fun x ↦ (F x)ᴴ), hclean.1.mono ?_, ?_, ?_⟩
  · gcongr
    exact out.size_le
  · rw [← targetByControlWord_conjTranspose]
    exact hclean.2
  · rw [norm_targetByControlWord_sub]
    have hs : 0 < s := by dsimp [s]; positivity
    have hE : 0 ≤ E := by dsimp [E, s]; positivity
    have hErr : 0 ≤ qrStageErrorBound p s (1 / 2) E := by unfold qrStageErrorBound; positivity
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro x
    let B : Matrix (Fin q) (Fin q) (ComplexWord w) := Matrix.of fun i j ↦ v i j x
    let A : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j ↦ (B i j).decode (p + 6)
    have hAδ : ‖A - V x‖ ≤ δ := hAV x
    have hA : ‖A‖ ≤ 3 / 2 := by
      calc
        ‖A‖ = ‖(A - V x) + V x‖ := by rw [sub_add_cancel]
        _ ≤ ‖A - V x‖ + ‖V x‖ := norm_add_le _ _
        _ ≤ 3 / 2 := by linarith [CStarRing.norm_of_mem_unitary (hV x)]
    have hgain := half_mul_norm_le_toEuclideanLin_of_near_unitary A (V x) (hV x) (hAδ.trans hδ')
    have hstart : ‖(Matrix.of fun i j ↦ (B i j).decode (p + 6)) - A‖ ≤ u := by
      change ‖A - A‖ ≤ u
      simpa only [sub_self, norm_zero] using hu
    have hp := norm_qrTargetStages_sub_exact_le e out.output x hq A hA
      (by norm_num : (0 : ℝ) < 1 / 2) hu hgain hw hidx hstart hprec hround hsmall
    let X := exactQRPrefix (p + 6) A B q
    let L := qrPivotPhase a (X a a) * (exactQRFactors (p + 6) A B q).reverse.prod
    let R := qrPivotPhase a (X a a) * X
    obtain ⟨_, htri, hdiag, hpos, hpivots, _⟩ := exact_roundedQRPrefix_correct hq A B hA
      (by norm_num : (0 : ℝ) < 1 / 2) hu hgain hw hidx hstart hprec hround hsmall q le_rfl
    obtain ⟨hL, hRL, hRtri, hd⟩ := exactQR_positive_factorization a ha A B
      (by norm_num : (0 : ℝ) ≤ 1 / 2) hgain
      (fun i j ↦ htri i j j.isLt) (fun j ↦ hdiag j j.isLt) (fun j ↦ hpos j j.isLt)
      (fun j ↦ hs.trans_le (hpivots j j.isLt))
    choose d hd₀ hd using hd
    have hqr := norm_qrUnitary_sub_le (hV x) hL hRL hRtri d hd hd₀ hAδ hδ'
    have h₁ : ‖(F x)ᴴ - (reindex e e L)ᴴ‖ ≤
        ((2 * q * q + 1 : ℕ) : ℝ) * qrStageErrorBound p s (1 / 2) E := by
      rw [← conjTranspose_sub, l2_opNorm_conjTranspose]
      exact hp
    have h₂ : ‖(reindex e e L)ᴴ - reindex e e (V x)‖ ≤
        δ + (q : ℝ) * (2 + 4 * (q : ℝ)) ^ q * (3 * δ) := by
      rw [conjTranspose_reindex]
      let re := Matrix.reindexAddEquiv ℂ e e
      change ‖re Lᴴ - re (V x)‖ ≤ _
      rw [← map_sub]
      change ‖reindex e e (Lᴴ - V x)‖ ≤ _
      rw [l2_opNorm_reindex_equiv]
      exact hqr
    change ‖(F x)ᴴ - reindex e e (V x)‖ ≤ _
    calc
      _ = ‖((F x)ᴴ - (reindex e e L)ᴴ) + ((reindex e e L)ᴴ - reindex e e (V x))‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith

end MPUCircuit
