/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.DomainWall.DetectorGeometry

/-!
# Forward sweep of the unconditional line-2108 finite-group anomaly detector

This module proves the forward induction steps for the line-2108 detector operators
`correctedForwardOp`:
* `MPOTensor.GroupFamily.BlockActionData.sliceFn_bufferedWindow`: evaluating a buffered window
  on a non-dependent list slice;
* `MPOTensor.GroupFamily.BlockActionData.correctedForwardOp_zero_mulVec`: initial creation
  `F 0 *ᵥ mpv (A x) = forwardState 0`;
* `MPOTensor.GroupFamily.BlockActionData.correctedForwardOp_succ_mulVec`: inductive step
  `F (r + 1) *ᵥ forwardState r = forwardState (r + 1)` crossing only the fixed central window
  around `j_0`.
-/

@[expose] public section

open Matrix
open scoped Matrix BigOperators

namespace MPOTensor.GroupFamily.BlockActionData

open MPOTensor.FiniteGroupDetector

variable {d : ℕ} {G : Type} {X : Type*} [Group G] {F : GroupFamily G (Fin d)}
  [MulAction G X] {D : X → ℕ} {A : (x : X) → MPSTensor d (D x)}
  (ad : BlockActionData F A)

section ForwardSweep


theorem sliceFn_bufferedWindow (hd : 0 < d) (y z : X) {bL L bR : ℕ}
    (P : (Fin L → Fin d) → Matrix (Fin (D y)) (Fin (D z)) ℂ)
    (w : List (Fin d)) (pos : ℕ) (h : pos + (bL + L + bR) ≤ w.length) :
    bufferedWindow A y z (bL := bL) (bR := bR) P (sliceFn hd (bL + L + bR) w pos) =
      wordSlice (A y) w pos bL * P (sliceFn hd L w (pos + bL)) *
        wordSlice (A z) w (pos + bL + L) bR := by
  simp only [bufferedWindow, wordSlice]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · congr 1
    exact ofFn_sliceFn hd bL w pos (by omega)
  · congr 1; funext i; simp [sliceFn, add_assoc]
  · congr 1
    rw [← ofFn_sliceFn hd bR w (pos + bL + L) (by omega)]
    congr 1; funext i; simp [sliceFn, add_assoc]

theorem correctedForwardOp_zero_mulVec
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hd : 0 < d) (g : G) (x : X)
    (EL : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ)
    (ER : Fin d → Fin d → Matrix (Fin (F.bondDim g)) (Fin 1) ℂ)
    {m : ℕ} (geom : DetectorGeometry m)
    (hK : F.bondDim g * D x ≤ geom.K + 1) :
    correctedForwardOp (F.tensor g) EL ER geom 0 *ᵥ MPTensor.mpv (A x) =
      ad.forwardState hd g x EL ER geom 0 (Nat.zero_le m) := by
  funext σ
  obtain ⟨⟨p, a, μ, b, q⟩, rfl⟩ := (wallConfig geom.f0_eq).surjective σ
  let μL : Fin geom.K → Fin d := fun i ↦ μ (Fin.castAdd geom.K (Fin.castAdd geom.f0MidLen i))
  let μM : Fin geom.f0MidLen → Fin d := fun i ↦ μ (Fin.castAdd geom.K (Fin.natAdd geom.K i))
  let μR : Fin geom.K → Fin d := fun i ↦ μ (Fin.natAdd (geom.K + geom.f0MidLen) i)
  have hμ : μ = Fin.append (Fin.append μL μM) μR := eq_append_append_window μ
  rw [hμ, correctedForwardOp]
  rw [ad.stringOperator_mulVec_trace_homog hperm g x EL ER geom.f0_eq geom.f0MidLen_pos hK
    (fun p ↦ Kraus.evalWord (A x) (List.ofFn p))
    (fun q ↦ Kraus.evalWord (A x) (List.ofFn q))
    (MPTensor.mpv (A x))
    (fun p a μ b q ↦ mpv_wallConfig (A x) geom.f0_eq p a μ b q)]
  simp only [forwardState, leftWallPrefix, rightWallSuffix]
  set w := List.ofFn (wallConfig geom.f0_eq (p, a, Fin.append (Fin.append μL μM) μR, b, q))
  have hw_len : w.length = geom.chainLen := List.length_ofFn
  have hw_eq : w = List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM ++ List.ofFn μR ++ [b] ++
      List.ofFn q := by
    simp only [w, ofFn_wallConfig, List.ofFn_fin_append, List.append_assoc, List.cons_append,
      List.nil_append]
  have hp_len : (List.ofFn p).length = geom.p₀ := by simp [DetectorGeometry.leftPos_zero]
  have hleft1 : geom.leftPos 1 = geom.p₀ + (geom.K + 1) + geom.cL ⟨0, Nat.zero_lt_succ m⟩ := by
    rw [geom.leftPos_succ 0 (Nat.zero_lt_succ m), geom.leftPos_zero, DetectorGeometry.leftSeg]
    omega
  have hws : geom.wStart = geom.leftPos 1 + (geom.wStart - geom.leftPos 1) := by
    have := geom.leftPos_le_wStart (r := 1) (by omega); omega
  have hw0 : wordSlice (A x) w 0 geom.p₀ = Kraus.evalWord (A x) (List.ofFn p) := by
    rw [hw_eq, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      List.append_assoc, wordSlice_append_left _ _ _ _ _ (by simp [hp_len]),
      ← hp_len, wordSlice_full]
  have hwL : sliceFn hd (geom.K + 1) w (geom.leftPos 0) = Fin.cons a μL := by
    rw [hw_eq]
    have hre : List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM ++ List.ofFn μR ++ [b] ++
        List.ofFn q = List.ofFn p ++ [a] ++ List.ofFn μL ++
          (List.ofFn μM ++ List.ofFn μR ++ [b] ++ List.ofFn q) := by
      simp only [List.append_assoc]
    rw [hre]
    exact sliceFn_cons_mid_of_eq hd (List.ofFn p) a μL _ (by simp)
  have hwR : sliceFn hd (geom.K + 1) w (geom.wStart + geom.b) = Fin.snoc μR b := by
    rw [hw_eq]
    have hre : List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM ++ List.ofFn μR ++ [b] ++
        List.ofFn q = (List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM) ++
          List.ofFn μR ++ [b] ++ List.ofFn q := by
      simp only [List.append_assoc]
    rw [hre]
    exact sliceFn_snoc_mid_of_eq hd _ μR b (List.ofFn q) (by
      simp only [List.length_append, List.length_ofFn, List.length_singleton]
      simp only [DetectorGeometry.f0MidLen, DetectorGeometry.leftPos_zero]; omega)
  have hwin_eval :
      ad.centralActIter g (g • x) x
          (bufferedWindow A (g • x) x (bL := geom.b) (bR := geom.b)
            (ad.effectiveRightWall g x ER geom.K)) 0
          (sliceFn hd geom.wLen w geom.wStart) =
        castIndex D (pow_zero_smul_eq g (g • x)).symm *
          (wordSlice (A (g • x)) w geom.wStart geom.b *
            ad.effectiveRightWall g x ER geom.K (Fin.snoc μR b) *
            wordSlice (A x) w (geom.wStart + geom.b + (geom.K + 1)) geom.b) *
          castIndex D (pow_zero_smul_eq g x) := by
    simp only [centralActIter]
    rw [sliceFn_bufferedWindow hd (g • x) x _ w geom.wStart
      (by simp only [hw_len, DetectorGeometry.wEnd, DetectorGeometry.wLen,
        DetectorGeometry.chainLen]; omega), hwR]
  have hM_comb :
      castIndex D (show g ^ 1 • x = g • x by rw [pow_one]) *
        wordSlice (A (g ^ 1 • x)) w (geom.leftPos 0 + (geom.K + 1))
          (geom.cL ⟨0, Nat.zero_lt_succ m⟩) *
        wordSlice (A (g ^ 1 • x)) w (geom.leftPos 1) (geom.wStart - geom.leftPos 1) *
        castIndex D (show g • x = g ^ 1 • x by rw [pow_one]) *
        wordSlice (A (g • x)) w geom.wStart geom.b =
      Kraus.evalWord (A (g • x)) (List.ofFn μM) := by
    have hmerge : wordSlice (A (g ^ 1 • x)) w (geom.leftPos 0 + (geom.K + 1))
          (geom.cL ⟨0, Nat.zero_lt_succ m⟩) *
        wordSlice (A (g ^ 1 • x)) w (geom.leftPos 1) (geom.wStart - geom.leftPos 1) =
        wordSlice (A (g ^ 1 • x)) w (geom.leftPos 0 + (geom.K + 1))
          (geom.cL ⟨0, Nat.zero_lt_succ m⟩ + (geom.wStart - geom.leftPos 1)) := by
      have hpos : geom.leftPos 0 + (geom.K + 1) + geom.cL ⟨0, Nat.zero_lt_succ m⟩ =
          geom.leftPos 1 := by rw [geom.leftPos_zero]; omega
      rw [← hpos, ← wordSlice_add]
    have hc := castIndex_mul_wordSlice (A := A) (show g ^ 1 • x = g • x by rw [pow_one]) w
      (geom.leftPos 0 + (geom.K + 1))
      (geom.cL ⟨0, Nat.zero_lt_succ m⟩ + (geom.wStart - geom.leftPos 1))
    calc _ = (castIndex D (show g ^ 1 • x = g • x by rw [pow_one]) *
              (wordSlice (A (g ^ 1 • x)) w (geom.leftPos 0 + (geom.K + 1))
                  (geom.cL ⟨0, Nat.zero_lt_succ m⟩) *
                wordSlice (A (g ^ 1 • x)) w (geom.leftPos 1) (geom.wStart - geom.leftPos 1)) *
              castIndex D (show g • x = g ^ 1 • x by rw [pow_one])) *
            wordSlice (A (g • x)) w geom.wStart geom.b := by simp only [Matrix.mul_assoc]
      _ = wordSlice (A (g • x)) w (geom.leftPos 0 + (geom.K + 1)) geom.f0MidLen := by
            rw [hmerge, hc]
            have hpos_ws : geom.leftPos 0 + (geom.K + 1) +
                (geom.cL ⟨0, Nat.zero_lt_succ m⟩ + (geom.wStart - geom.leftPos 1)) =
                geom.wStart := by rw [geom.leftPos_zero]; omega
            conv_lhs => arg 2; rw [← hpos_ws]
            rw [← wordSlice_add, DetectorGeometry.f0MidLen]
      _ = _ := by
            rw [hw_eq]
            have hre : List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM ++ List.ofFn μR ++ [b] ++
                List.ofFn q = (List.ofFn p ++ [a] ++ List.ofFn μL) ++ List.ofFn μM ++
                  (List.ofFn μR ++ [b] ++ List.ofFn q) := by simp only [List.append_assoc]
            rw [hre]
            exact wordSlice_mid_ofFn_of_eq (A (g • x)) _ μM _ (by simp)
  have hq_comb :
      wordSlice (A x) w (geom.wStart + geom.b + (geom.K + 1)) geom.b *
        castIndex D (pow_zero_smul_eq g x) *
        wordSlice (A (g ^ 0 • x)) w geom.wEnd (geom.rightInnerSum 0) *
        castIndex D (pow_zero_smul_eq g x).symm *
        wordSlice (A x) (w.drop (geom.rightPos 0)) 0 geom.q₀ =
      Kraus.evalWord (A x) (List.ofFn q) := by
    have hdrop : wordSlice (A x) (w.drop (geom.rightPos 0)) 0 geom.q₀ =
        wordSlice (A x) w (geom.rightPos 0) geom.q₀ := by simp [wordSlice]
    rw [hdrop]
    have hc := castIndex_mul_wordSlice (A := A) (pow_zero_smul_eq g x) w geom.wEnd
      (geom.rightInnerSum 0)
    calc _ = wordSlice (A x) w (geom.wStart + geom.b + (geom.K + 1)) geom.b *
            (castIndex D (pow_zero_smul_eq g x) *
              wordSlice (A (g ^ 0 • x)) w geom.wEnd (geom.rightInnerSum 0) *
              castIndex D (pow_zero_smul_eq g x).symm) *
            wordSlice (A x) w (geom.rightPos 0) geom.q₀ := by simp only [Matrix.mul_assoc]
      _ = wordSlice (A x) w (geom.wStart + geom.b + (geom.K + 1))
            (geom.b + geom.rightInnerSum 0 + geom.q₀) := by
            rw [hc]
            have hpos1 : geom.wStart + geom.b + (geom.K + 1) + geom.b = geom.wEnd := by
              simp only [DetectorGeometry.wEnd, DetectorGeometry.wLen]; omega
            have hpos2 : geom.wStart + geom.b + (geom.K + 1) + (geom.b + geom.rightInnerSum 0) =
                geom.rightPos 0 := by
              simp only [DetectorGeometry.rightPos, DetectorGeometry.wEnd, DetectorGeometry.wLen]
              omega
            rw [← hpos1, ← wordSlice_add, ← hpos2, ← wordSlice_add]
      _ = _ := by
            rw [hw_eq]
            simpa using wordSlice_mid_ofFn_of_eq (A x)
              (List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM ++ List.ofFn μR ++ [b]) q []
              (by simp only [List.length_append, List.length_ofFn, List.length_singleton]
                  simp only [DetectorGeometry.f0MidLen, DetectorGeometry.leftPos_zero]; omega)
  congr 1
  rw [hw0, hwL, hwin_eval,
    ad.castIndex_mul_effectiveLeftWall g (pow_zero_smul_eq g x) EL geom.K (Fin.cons a μL)]
  have hL1 : castIndex D (pow_zero_smul_eq g x) * castIndex D (pow_zero_smul_eq g x).symm = 1 := by
    rw [castIndex_mul_castIndex]; simp
  have hL2 : castIndex D (congrArg (g • ·) (pow_zero_smul_eq g x)) *
      castIndex D (pow_succ'_smul_eq g 0 x).symm =
      castIndex D (show g ^ 1 • x = g • x by rw [pow_one]) := by
    rw [castIndex_mul_castIndex]
  have hL3 : castIndex D (pow_succ_comm g 0 x).symm *
      castIndex D (pow_zero_smul_eq g (g • x)).symm =
      castIndex D (show g • x = g ^ 1 • x by rw [pow_one]) := by
    rw [castIndex_mul_castIndex]
  calc Kraus.evalWord (A x) (List.ofFn p) * ad.effectiveLeftWall g x EL geom.K (Fin.cons a μL) *
          Kraus.evalWord (A (g • x)) (List.ofFn μM) *
          ad.effectiveRightWall g x ER geom.K (Fin.snoc μR b) *
          Kraus.evalWord (A x) (List.ofFn q)
      = Kraus.evalWord (A x) (List.ofFn p) *
          (castIndex D (pow_zero_smul_eq g x) * castIndex D (pow_zero_smul_eq g x).symm) *
          ad.effectiveLeftWall g x EL geom.K (Fin.cons a μL) *
          (castIndex D (show g ^ 1 • x = g • x by rw [pow_one]) *
            wordSlice (A (g ^ 1 • x)) w (geom.leftPos 0 + (geom.K + 1))
              (geom.cL ⟨0, Nat.zero_lt_succ m⟩) *
            wordSlice (A (g ^ 1 • x)) w (geom.leftPos 1) (geom.wStart - geom.leftPos 1) *
            castIndex D (show g • x = g ^ 1 • x by rw [pow_one]) *
            wordSlice (A (g • x)) w geom.wStart geom.b) *
          ad.effectiveRightWall g x ER geom.K (Fin.snoc μR b) *
          (wordSlice (A x) w (geom.wStart + geom.b + (geom.K + 1)) geom.b *
            castIndex D (pow_zero_smul_eq g x) *
            wordSlice (A (g ^ 0 • x)) w geom.wEnd (geom.rightInnerSum 0) *
            castIndex D (pow_zero_smul_eq g x).symm *
            wordSlice (A x) (w.drop (geom.rightPos 0)) 0 geom.q₀) := by
          rw [hL1, Matrix.mul_one, hM_comb, hq_comb]
    _ = _ := by
          rw [← hL2, ← hL3]
          simp only [Matrix.mul_assoc]

/-- Moving a word evaluation at `g ^ (r + 2) • x` to one at `g ^ (r + 1) • (g • x)`, through the
bond identifications of the orbit points. -/
private theorem castIndex_mul_evalWord_pow_succ (g : G) (x : X) (r : ℕ) (v : List (Fin d)) :
    castIndex D (pow_succ'_smul_eq g (r + 1) x).symm * Kraus.evalWord (A (g ^ (r + 2) • x)) v *
        castIndex D (pow_succ_comm g (r + 1) x).symm =
      castIndex D (congrArg (g • ·) (pow_succ_comm g r x).symm) *
        castIndex D (pow_succ'_smul_eq g r (g • x)).symm *
        Kraus.evalWord (A (g ^ (r + 1) • (g • x))) v := by
  have h := castIndex_evalWord (A := A) (pow_succ_comm g (r + 1) x).symm v
  calc _ = castIndex D (pow_succ'_smul_eq g (r + 1) x).symm *
          (castIndex D (pow_succ_comm g (r + 1) x).symm *
            Kraus.evalWord (A (g ^ (r + 1) • (g • x))) v *
            castIndex D (pow_succ_comm g (r + 1) x)) *
          castIndex D (pow_succ_comm g (r + 1) x).symm := by rw [h]
    _ = (castIndex D (pow_succ'_smul_eq g (r + 1) x).symm *
          castIndex D (pow_succ_comm g (r + 1) x).symm) *
          Kraus.evalWord (A (g ^ (r + 1) • (g • x))) v := by
          simp only [Matrix.mul_assoc, castIndex_mul_castIndex, castIndex_mul_castIndex_assoc,
            castIndex_rfl, Matrix.mul_one]
    _ = _ := by
          congr 1
          rw [castIndex_mul_castIndex, castIndex_mul_castIndex]

/-- The coefficient of the forward state at a configuration split at the two walls of step `r`: the
trace of the prefix, the buffered central window and the suffix. -/
private theorem forwardState_wallConfig (hd : 0 < d) (g : G) (x : X)
    (EL : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ)
    (ER : Fin d → Fin d → Matrix (Fin (F.bondDim g)) (Fin 1) ℂ)
    {m : ℕ} (geom : DetectorGeometry m) (r : ℕ) (hr : r < m) :
    let Xfn : (Fin (geom.leftPos (r + 1)) → Fin d) →
        Matrix (Fin (D x)) (Fin (D (g ^ r • (g • x)))) ℂ := fun p' ↦
      ad.leftWallPrefix hd g x EL geom (r + 1) (by omega) (List.ofFn p') *
        castIndex D (pow_succ_comm g r x).symm
    let Yfn : (Fin (geom.rightOuterSum r + geom.q₀) → Fin d) →
        Matrix (Fin (D (g ^ r • x))) (Fin (D x)) ℂ := fun q' ↦
      ad.rightWallSuffix hd g x ER geom r (Nat.le_of_lt hr) (List.ofFn q')
    ∀ p' a' μ' b' q',
      ad.forwardState hd g x EL ER geom r (Nat.le_of_lt hr)
        (wallConfig (geom.fStep_eq r hr) (p', a', μ', b', q')) =
      (Xfn p' * A (g ^ r • (g • x)) a' *
        bufferedWindow A (g ^ r • (g • x)) (g ^ r • x)
          (bL := geom.K + geom.fStepLeftGap r hr) (bR := geom.fStepRightGap r hr + geom.K)
          (ad.centralActIter g (g • x) x
            (bufferedWindow A (g • x) x (bL := geom.b) (bR := geom.b)
              (ad.effectiveRightWall g x ER geom.K)) r) μ' *
        A (g ^ r • x) b' * Yfn q').trace := by
  intro Xfn Yfn p' a' μ' b' q'
  simp only [forwardState, Xfn, Yfn]
  set w' := List.ofFn (wallConfig (geom.fStep_eq r hr) (p', a', μ', b', q'))
  have hw'_eq : w' = List.ofFn p' ++ [a'] ++ List.ofFn μ' ++ [b'] ++ List.ofFn q' := by
    simp only [w', ofFn_wallConfig, List.append_assoc, List.cons_append, List.nil_append]
  have hpre : ad.leftWallPrefix hd g x EL geom (r + 1) (by omega) w' =
      ad.leftWallPrefix hd g x EL geom (r + 1) (by omega) (List.ofFn p') := by
    rw [hw'_eq, List.append_assoc, List.append_assoc, List.append_assoc]
    exact ad.leftWallPrefix_append hd g x EL geom (r + 1) (by omega) (List.ofFn p') _ (by simp)
  have hsuf : w'.drop (geom.rightPos r) = List.ofFn q' := by
    have hpos : geom.rightPos r = (List.ofFn p' ++ [a'] ++ List.ofFn μ' ++ [b']).length := by
      have h1 := geom.rightPos_add_outer r; have h2 := geom.fStep_eq r hr
      simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega
    rw [hw'_eq, hpos, List.drop_left]
  let μ'L : Fin (geom.K + geom.fStepLeftGap r hr) → Fin d :=
    fun i ↦ μ' (Fin.castAdd (geom.fStepRightGap r hr + geom.K) (Fin.castAdd geom.wLen i))
  let μ'W : Fin geom.wLen → Fin d :=
    fun i ↦ μ' (Fin.castAdd (geom.fStepRightGap r hr + geom.K)
      (Fin.natAdd (geom.K + geom.fStepLeftGap r hr) i))
  let μ'R : Fin (geom.fStepRightGap r hr + geom.K) → Fin d :=
    fun i ↦ μ' (Fin.natAdd (geom.K + geom.fStepLeftGap r hr + geom.wLen) i)
  have hμ' : μ' = Fin.append (Fin.append μ'L μ'W) μ'R := eq_append_append_window μ'
  have hleft_gap : geom.wStart - geom.leftPos (r + 1) =
      1 + (geom.K + geom.fStepLeftGap r hr) := by
    have h1 : geom.leftPos (r + 2) = geom.leftPos (r + 1) + geom.leftSeg ⟨r + 1, by omega⟩ :=
      geom.leftPos_succ (r + 1) (by omega)
    have h2 := geom.leftPos_le_wStart (r := r + 2) (by omega)
    simp only [DetectorGeometry.fStepLeftGap, DetectorGeometry.leftSeg] at h1 h2 ⊢; omega
  have hright_gap : geom.rightInnerSum r = (geom.fStepRightGap r hr + geom.K) + 1 := by
    have h1 := geom.rightInnerSum_eq_succ_add r hr
    simp only [DetectorGeometry.fStepRightGap, DetectorGeometry.rightSeg] at h1 ⊢; omega
  have hwsL :
      wordSlice (A (g ^ (r + 1) • x)) w' (geom.leftPos (r + 1))
        (geom.wStart - geom.leftPos (r + 1)) =
      A (g ^ (r + 1) • x) a' * Kraus.evalWord (A (g ^ (r + 1) • x)) (List.ofFn μ'L) := by
    rw [hleft_gap, wordSlice_add, hw'_eq]
    have h1 : wordSlice (A (g ^ (r + 1) • x))
        (List.ofFn p' ++ [a'] ++ List.ofFn μ' ++ [b'] ++ List.ofFn q')
        (geom.leftPos (r + 1)) 1 = A (g ^ (r + 1) • x) a' := by
      rw [List.append_assoc (List.ofFn p' ++ [a']), List.append_assoc (List.ofFn p' ++ [a'])]
      exact wordSlice_mid_singleton_of_eq (A (g ^ (r + 1) • x)) (List.ofFn p') a' _ (by simp)
    have h2 : wordSlice (A (g ^ (r + 1) • x))
        (List.ofFn p' ++ [a'] ++ List.ofFn μ' ++ [b'] ++ List.ofFn q')
        (geom.leftPos (r + 1) + 1) (geom.K + geom.fStepLeftGap r hr) =
        Kraus.evalWord (A (g ^ (r + 1) • x)) (List.ofFn μ'L) := by
      rw [hμ']
      have hre : List.ofFn p' ++ [a'] ++ List.ofFn (Fin.append (Fin.append μ'L μ'W) μ'R) ++
          [b'] ++ List.ofFn q' =
          (List.ofFn p' ++ [a']) ++ List.ofFn μ'L ++
            (List.ofFn μ'W ++ List.ofFn μ'R ++ [b'] ++ List.ofFn q') := by
        simp [List.ofFn_fin_append, List.append_assoc]
      rw [hre]
      exact wordSlice_mid_ofFn_of_eq (A (g ^ (r + 1) • x)) _ μ'L _ (by simp)
    rw [h1, h2]
  have hwsR :
      wordSlice (A (g ^ r • x)) w' geom.wEnd (geom.rightInnerSum r) =
      Kraus.evalWord (A (g ^ r • x)) (List.ofFn μ'R) * A (g ^ r • x) b' := by
    rw [hright_gap, wordSlice_add, hw'_eq]
    have h1 : wordSlice (A (g ^ r • x))
        (List.ofFn p' ++ [a'] ++ List.ofFn μ' ++ [b'] ++ List.ofFn q')
        geom.wEnd (geom.fStepRightGap r hr + geom.K) =
        Kraus.evalWord (A (g ^ r • x)) (List.ofFn μ'R) := by
      rw [hμ']
      have hre : List.ofFn p' ++ [a'] ++ List.ofFn (Fin.append (Fin.append μ'L μ'W) μ'R) ++
          [b'] ++ List.ofFn q' =
          (List.ofFn p' ++ [a'] ++ List.ofFn μ'L ++ List.ofFn μ'W) ++ List.ofFn μ'R ++
            ([b'] ++ List.ofFn q') := by
        simp [List.ofFn_fin_append, List.append_assoc]
      rw [hre]
      exact wordSlice_mid_ofFn_of_eq (A (g ^ r • x)) _ μ'R _ (by
        simp only [List.length_append, List.length_ofFn, List.length_singleton,
          DetectorGeometry.wEnd]; omega)
    have h2 : wordSlice (A (g ^ r • x))
        (List.ofFn p' ++ [a'] ++ List.ofFn μ' ++ [b'] ++ List.ofFn q')
        (geom.wEnd + (geom.fStepRightGap r hr + geom.K)) 1 = A (g ^ r • x) b' :=
      wordSlice_mid_singleton_of_eq (A (g ^ r • x)) (List.ofFn p' ++ [a'] ++ List.ofFn μ') b' _
        (by simp only [List.length_append, List.length_ofFn, List.length_singleton,
          DetectorGeometry.wEnd]; omega)
    rw [h1, h2]
  have hwsW : sliceFn hd geom.wLen w' geom.wStart = μ'W := by
    rw [hw'_eq, hμ']
    have hre : List.ofFn p' ++ [a'] ++ List.ofFn (Fin.append (Fin.append μ'L μ'W) μ'R) ++
        [b'] ++ List.ofFn q' =
        (List.ofFn p' ++ [a'] ++ List.ofFn μ'L) ++ List.ofFn μ'W ++
          (List.ofFn μ'R ++ [b'] ++ List.ofFn q') := by
      simp [List.ofFn_fin_append, List.append_assoc]
    rw [hre]
    exact sliceFn_mid_ofFn_of_eq hd _ μ'W _ (by
      simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega)
  have hcA : A (g ^ (r + 1) • x) a' * Kraus.evalWord (A (g ^ (r + 1) • x)) (List.ofFn μ'L) =
      castIndex D (pow_succ_comm g r x).symm *
        (A (g ^ r • (g • x)) a' * Kraus.evalWord (A (g ^ r • (g • x))) (List.ofFn μ'L)) *
        castIndex D (pow_succ_comm g r x) := by
    have h := castIndex_evalWord (A := A) (pow_succ_comm g r x).symm (a' :: List.ofFn μ'L)
    simpa only [Kraus.evalWord_cons] using h.symm
  congr 1
  rw [hpre, hsuf, hwsL, hwsW, hwsR, hcA]
  conv_rhs => rw [hμ', bufferedWindow_append]
  simp only [Matrix.mul_assoc, castIndex_mul_castIndex_assoc, castIndex_rfl, Matrix.one_mul]

theorem correctedForwardOp_succ_mulVec
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hd : 0 < d) (g : G) (x : X)
    (EL : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ)
    (ER : Fin d → Fin d → Matrix (Fin (F.bondDim g)) (Fin 1) ℂ)
    {m : ℕ} (geom : DetectorGeometry m) (r : ℕ) (hr : r < m)
    (hK : ∀ t ≤ r, F.bondDim g * D (g ^ t • (g • x)) ≤ geom.K ∧
      F.bondDim g * D (g ^ t • x) ≤ geom.K)
    (hb : (r + 1) * geom.K ≤ geom.b) :
    correctedForwardOp (F.tensor g) EL ER geom (r + 1) *ᵥ
        ad.forwardState hd g x EL ER geom r (Nat.le_of_lt hr) =
      ad.forwardState hd g x EL ER geom (r + 1) hr := by
  funext σ
  obtain ⟨⟨p, a, μ, b, q⟩, rfl⟩ := (wallConfig (geom.fStep_eq r hr)).surjective σ
  let μ1 : Fin (geom.K + geom.fStepLeftGap r hr) → Fin d :=
    fun i ↦ μ (Fin.castAdd (geom.fStepRightGap r hr + geom.K) (Fin.castAdd geom.wLen i))
  let μL : Fin geom.K → Fin d := fun i ↦ μ1 (Fin.castAdd (geom.fStepLeftGap r hr) i)
  let μCL : Fin (geom.fStepLeftGap r hr) → Fin d := fun i ↦ μ1 (Fin.natAdd geom.K i)
  let μW : Fin geom.wLen → Fin d :=
    fun i ↦ μ (Fin.castAdd (geom.fStepRightGap r hr + geom.K)
      (Fin.natAdd (geom.K + geom.fStepLeftGap r hr) i))
  let μ2 : Fin (geom.fStepRightGap r hr + geom.K) → Fin d :=
    fun i ↦ μ (Fin.natAdd (geom.K + geom.fStepLeftGap r hr + geom.wLen) i)
  let μCR : Fin (geom.fStepRightGap r hr) → Fin d := fun i ↦ μ2 (Fin.castAdd geom.K i)
  let μR : Fin geom.K → Fin d := fun i ↦ μ2 (Fin.natAdd (geom.fStepRightGap r hr) i)
  have hμ : μ = Fin.append (Fin.append (Fin.append μL μCL) μW) (Fin.append μCR μR) := by
    have h1 : μ1 = Fin.append μL μCL := Fin.append_castAdd_natAdd.symm
    have h2 : μ2 = Fin.append μCR μR := Fin.append_castAdd_natAdd.symm
    rw [← h1, ← h2]
    exact eq_append_append_window μ
  rw [hμ, correctedForwardOp, dite_eq_left hr]
  let Xfn : (Fin (geom.leftPos (r + 1)) → Fin d) →
      Matrix (Fin (D x)) (Fin (D (g ^ r • (g • x)))) ℂ := fun p' ↦
    ad.leftWallPrefix hd g x EL geom (r + 1) (by omega) (List.ofFn p') *
      castIndex D (pow_succ_comm g r x).symm
  let Yfn : (Fin (geom.rightOuterSum r + geom.q₀) → Fin d) →
      Matrix (Fin (D (g ^ r • x))) (Fin (D x)) ℂ := fun q' ↦
    ad.rightWallSuffix hd g x ER geom r (Nat.le_of_lt hr) (List.ofFn q')
  have hψ := ad.forwardState_wallConfig hd g x EL ER geom r hr
  rw [ad.stringOperator_mulVec_trace_central hperm g (g • x) x EL ER r (geom.fStep_eq r hr)
    (geom.fStepLeftGap_pos r hr) (geom.fStepRightGap_pos r hr)
    (fun t ht ↦ (hK t ht).1) (fun t ht ↦ (hK t ht).2) hb hb
    (ad.effectiveRightWall g x ER geom.K) Xfn Yfn
    (ad.forwardState hd g x EL ER geom r (Nat.le_of_lt hr)) hψ p a μL μCL μW μCR μR b q]
  simp only [forwardState, Xfn, Yfn]
  set w := List.ofFn (wallConfig (geom.fStep_eq r hr)
    (p, a, Fin.append (Fin.append (Fin.append μL μCL) μW) (Fin.append μCR μR), b, q))
  have hw_eq : w = List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μCL ++ List.ofFn μW ++
      List.ofFn μCR ++ List.ofFn μR ++ [b] ++ List.ofFn q := by
    simp only [w, ofFn_wallConfig, List.ofFn_fin_append, List.append_assoc, List.cons_append,
      List.nil_append]
  have hpre_old : ad.leftWallPrefix hd g x EL geom (r + 1) (by omega) w =
      ad.leftWallPrefix hd g x EL geom (r + 1) (by omega) (List.ofFn p) := by
    rw [hw_eq]
    have hre : List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μCL ++ List.ofFn μW ++
        List.ofFn μCR ++ List.ofFn μR ++ [b] ++ List.ofFn q =
        List.ofFn p ++ ([a] ++ List.ofFn μL ++ List.ofFn μCL ++ List.ofFn μW ++
          List.ofFn μCR ++ List.ofFn μR ++ [b] ++ List.ofFn q) := by
      simp only [List.append_assoc]
    rw [hre]
    exact ad.leftWallPrefix_append hd g x EL geom (r + 1) (by omega) (List.ofFn p) _ (by simp)
  have hwallL : sliceFn hd (geom.K + 1) w (geom.leftPos (r + 1)) = Fin.cons a μL := by
    rw [hw_eq]
    have hre : List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μCL ++ List.ofFn μW ++
        List.ofFn μCR ++ List.ofFn μR ++ [b] ++ List.ofFn q =
        List.ofFn p ++ [a] ++ List.ofFn μL ++
          (List.ofFn μCL ++ List.ofFn μW ++ List.ofFn μCR ++ List.ofFn μR ++
            [b] ++ List.ofFn q) := by
      simp only [List.append_assoc]
    rw [hre]
    exact sliceFn_cons_mid_of_eq hd (List.ofFn p) a μL _ (by simp)
  have hCL_merge :
      wordSlice (A (g ^ (r + 2) • x)) w (geom.leftPos (r + 1) + (geom.K + 1))
          (geom.cL ⟨r + 1, by omega⟩) *
        wordSlice (A (g ^ (r + 2) • x)) w (geom.leftPos (r + 2))
          (geom.wStart - geom.leftPos (r + 2)) =
      Kraus.evalWord (A (g ^ (r + 2) • x)) (List.ofFn μCL) := by
    have hpos : geom.leftPos (r + 2) =
        geom.leftPos (r + 1) + (geom.K + 1) + geom.cL ⟨r + 1, by omega⟩ := by
      have h1 : geom.leftPos (r + 2) = geom.leftPos (r + 1) + geom.leftSeg ⟨r + 1, by omega⟩ :=
        geom.leftPos_succ (r + 1) (by omega)
      rw [h1, DetectorGeometry.leftSeg]; omega
    have hws2 : wordSlice (A (g ^ (r + 2) • x)) w (geom.leftPos (r + 2))
          (geom.wStart - geom.leftPos (r + 2)) =
        wordSlice (A (g ^ (r + 2) • x)) w
          (geom.leftPos (r + 1) + (geom.K + 1) + geom.cL ⟨r + 1, by omega⟩)
          (geom.wStart - geom.leftPos (r + 2)) :=
      congrArg (fun pos ↦ wordSlice (A (g ^ (r + 2) • x)) w pos
        (geom.wStart - geom.leftPos (r + 2))) hpos
    have hf : geom.cL ⟨r + 1, by omega⟩ + (geom.wStart - geom.leftPos (r + 2)) =
        geom.fStepLeftGap r hr := rfl
    rw [hws2, ← wordSlice_add, hf, hw_eq]
    have hre : List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μCL ++ List.ofFn μW ++
        List.ofFn μCR ++ List.ofFn μR ++ [b] ++ List.ofFn q =
        (List.ofFn p ++ [a] ++ List.ofFn μL) ++ List.ofFn μCL ++
          (List.ofFn μW ++ List.ofFn μCR ++ List.ofFn μR ++ [b] ++ List.ofFn q) := by
      simp only [List.append_assoc]
    rw [hre]
    exact wordSlice_mid_ofFn_of_eq (A (g ^ (r + 2) • x)) _ μCL _ (by simp)
  have hW_eval : sliceFn hd geom.wLen w geom.wStart = μW := by
    rw [hw_eq]
    have hre : List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μCL ++ List.ofFn μW ++
        List.ofFn μCR ++ List.ofFn μR ++ [b] ++ List.ofFn q =
        (List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μCL) ++ List.ofFn μW ++
          (List.ofFn μCR ++ List.ofFn μR ++ [b] ++ List.ofFn q) := by
      simp only [List.append_assoc]
    rw [hre]
    exact sliceFn_mid_ofFn_of_eq hd _ μW _ (by
      have h1 : geom.leftPos (r + 2) = geom.leftPos (r + 1) + geom.leftSeg ⟨r + 1, by omega⟩ :=
        geom.leftPos_succ (r + 1) (by omega)
      have h2 := geom.leftPos_le_wStart (r := r + 2) (by omega)
      simp only [List.length_append, List.length_ofFn, List.length_singleton]
      simp only [DetectorGeometry.fStepLeftGap, DetectorGeometry.leftSeg] at h1 h2 ⊢; omega)
  have hCR_merge :
      wordSlice (A (g ^ (r + 1) • x)) w geom.wEnd (geom.rightInnerSum (r + 1)) *
        wordSlice (A (g ^ (r + 1) • x)) (w.drop (geom.rightPos (r + 1))) 0 (geom.cR ⟨r, hr⟩) =
      Kraus.evalWord (A (g ^ (r + 1) • x)) (List.ofFn μCR) := by
    have hdrop : wordSlice (A (g ^ (r + 1) • x)) (w.drop (geom.rightPos (r + 1))) 0
        (geom.cR ⟨r, hr⟩) =
        wordSlice (A (g ^ (r + 1) • x)) w (geom.rightPos (r + 1)) (geom.cR ⟨r, hr⟩) := by
      simp [wordSlice]
    rw [hdrop, DetectorGeometry.rightPos, ← wordSlice_add, ← DetectorGeometry.fStepRightGap, hw_eq]
    have hre : List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μCL ++ List.ofFn μW ++
        List.ofFn μCR ++ List.ofFn μR ++ [b] ++ List.ofFn q =
        (List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μCL ++ List.ofFn μW) ++ List.ofFn μCR ++
          (List.ofFn μR ++ [b] ++ List.ofFn q) := by
      simp only [List.append_assoc]
    rw [hre]
    exact wordSlice_mid_ofFn_of_eq (A (g ^ (r + 1) • x)) _ μCR _ (by
      have h1 : geom.leftPos (r + 2) = geom.leftPos (r + 1) + geom.leftSeg ⟨r + 1, by omega⟩ :=
        geom.leftPos_succ (r + 1) (by omega)
      have h2 := geom.leftPos_le_wStart (r := r + 2) (by omega)
      simp only [List.length_append, List.length_ofFn, List.length_singleton]
      simp only [DetectorGeometry.wEnd, DetectorGeometry.fStepLeftGap,
        DetectorGeometry.leftSeg] at h1 h2 ⊢
      omega)
  have hwallR : sliceFn hd (geom.K + 1) (w.drop (geom.rightPos (r + 1))) (geom.cR ⟨r, hr⟩) =
      Fin.snoc μR b := by
    rw [sliceFn_drop, hw_eq]
    have hre : List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μCL ++ List.ofFn μW ++
        List.ofFn μCR ++ List.ofFn μR ++ [b] ++ List.ofFn q =
        (List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μCL ++ List.ofFn μW ++ List.ofFn μCR) ++
          List.ofFn μR ++ [b] ++ List.ofFn q := by
      simp only [List.append_assoc]
    rw [hre]
    exact sliceFn_snoc_mid_of_eq hd _ μR b (List.ofFn q) (by
      have h1 : geom.leftPos (r + 2) = geom.leftPos (r + 1) + geom.leftSeg ⟨r + 1, by omega⟩ :=
        geom.leftPos_succ (r + 1) (by omega)
      have h2 := geom.leftPos_le_wStart (r := r + 2) (by omega)
      simp only [List.length_append, List.length_ofFn, List.length_singleton]
      simp only [DetectorGeometry.rightPos, DetectorGeometry.wEnd, DetectorGeometry.fStepLeftGap,
        DetectorGeometry.fStepRightGap, DetectorGeometry.leftSeg] at h1 h2 ⊢; omega)
  have htail : (w.drop (geom.rightPos (r + 1))).drop (geom.rightSeg ⟨r, hr⟩) = List.ofFn q := by
    rw [List.drop_drop]
    have hpos : geom.rightPos (r + 1) + geom.rightSeg ⟨r, hr⟩ =
        (List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μCL ++ List.ofFn μW ++
          List.ofFn μCR ++ List.ofFn μR ++ [b]).length := by
      have h1 := geom.rightPos_eq_succ_add r hr
      have h2 := geom.rightPos_add_outer r
      have h3 := geom.fStep_eq r hr
      simp only [List.length_append, List.length_ofFn, List.length_singleton,
        DetectorGeometry.rightSeg] at h1 h2 h3 ⊢; omega
    rw [hw_eq, hpos, List.drop_left]
  congr 1
  conv_rhs => rw [leftWallPrefix, rightWallSuffix]
  rw [hpre_old, hwallL, hW_eval, hwallR, htail]
  have hCL_cast :
      castIndex D (pow_succ'_smul_eq g (r + 1) x).symm *
        (wordSlice (A (g ^ (r + 2) • x)) w (geom.leftPos (r + 1) + (geom.K + 1))
            (geom.cL ⟨r + 1, by omega⟩) *
          wordSlice (A (g ^ (r + 2) • x)) w (geom.leftPos (r + 2))
            (geom.wStart - geom.leftPos (r + 2))) *
        castIndex D (pow_succ_comm g (r + 1) x).symm =
      castIndex D (congrArg (g • ·) (pow_succ_comm g r x).symm) *
        castIndex D (pow_succ'_smul_eq g r (g • x)).symm *
        Kraus.evalWord (A (g ^ (r + 1) • (g • x))) (List.ofFn μCL) := by
    rw [hCL_merge, castIndex_mul_evalWord_pow_succ g x r]
  rw [ad.castIndex_mul_effectiveLeftWall g (pow_succ_comm g r x) EL geom.K (Fin.cons a μL)]
  calc _ = ad.leftWallPrefix hd g x EL geom (r + 1) (by omega) (List.ofFn p) *
          (castIndex D (pow_succ_comm g r x).symm *
            ad.effectiveLeftWall g (g ^ r • (g • x)) EL geom.K (Fin.cons a μL) *
            castIndex D (congrArg (g • ·) (pow_succ_comm g r x))) *
          (castIndex D (congrArg (g • ·) (pow_succ_comm g r x).symm) *
            castIndex D (pow_succ'_smul_eq g r (g • x)).symm *
            Kraus.evalWord (A (g ^ (r + 1) • (g • x))) (List.ofFn μCL)) *
          ad.centralActIter g (g • x) x
            (bufferedWindow A (g • x) x (bL := geom.b) (bR := geom.b)
              (ad.effectiveRightWall g x ER geom.K)) (r + 1) μW *
          (wordSlice (A (g ^ (r + 1) • x)) w geom.wEnd (geom.rightInnerSum (r + 1)) *
            wordSlice (A (g ^ (r + 1) • x)) (w.drop (geom.rightPos (r + 1))) 0 (geom.cR ⟨r, hr⟩)) *
          (castIndex D (pow_succ'_smul_eq g r x) *
            ad.effectiveRightWall g (g ^ r • x) ER geom.K (Fin.snoc μR b)) *
          ad.rightWallSuffix hd g x ER geom r (Nat.le_of_lt hr) (List.ofFn q) := by
        rw [hCR_merge]
        simp only [Matrix.mul_assoc, castIndex_mul_castIndex_assoc]
    _ = _ := by
        rw [← hCL_cast]
        simp only [Matrix.mul_assoc]

end ForwardSweep

end MPOTensor.GroupFamily.BlockActionData
