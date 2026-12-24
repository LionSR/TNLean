/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Isometry.UnitaryMulVecInner
public import TNLean.MPS.MPU.DomainWall.FiniteGroupDetectorForward
public import TNLean.MPS.MPU.DomainWall.FiniteGroupDetectorTransport

/-!
# Unconditional finite-group anomaly detector under the line-2108 prose ordering

This module proves the unconditional finite-group anomaly detection theorem for the
line-2108 prose ordering `i_0 < i_1 < ... < i_m < j_0 < j_m < ... < j_1` of
arXiv:2405.00439, Section V (`Papers/2405.00439/MPU-DW.tex`, line 2108).

**Local fix (arXiv:2405.00439, `detectG`, lines 2108–2109):** the displayed formula on
line 2109 accidentally reverses the left endpoints (`i_0 < i_m < ... < i_1`), which is
refuted for even-order groups in `FiniteGroupDetectorClock`. Under the prose ordering of
line 2108, no operator crosses any left endpoint `i_r` or right endpoint `j_1, ..., j_m`;
only `j_0` is crossed, and it is crossed exactly `m` times (`g ^ m = 1`). All endpoint
dependence cancels unconditionally across the forward and undo steps, with no
endpoint-calibration, separating-left-inverse, or domain-wall-family assumption.
See `docs/paper-gaps/gs24_truncation_detector_endpoint_dependence.tex`.

## Main results

* `MPOTensor.GroupFamily.BlockActionData.exists_correctedDetector_mulVec_eq_inv_cyclicInvariant`:
  unconditional eigenvalue identity
  `detectorTransportWord F_op D_op m *ᵥ mpv (A x) = (cyclicInvariant ω g m)⁻¹ • mpv (A x)`
  for arbitrary one-site endpoints `(EL, ER)` whose undo intervals are unitary.
* `exists_correctedDetector_expectation_eq_inv_cyclicInvariant`:
  the corresponding expectation-value identity on `mpv (A x)`.
* `MPOTensor.GroupFamily.BlockActionData.exists_correctedZ2Detector_mulVec_eq_inv_cyclicInvariant`:
  the `m = 2` (six-operator) unconditional `ℤ₂` anomaly detector corollary when `g * g = 1`.
-/

@[expose] public section

open Matrix
open scoped Matrix BigOperators

namespace MPOTensor.GroupFamily.BlockActionData

open MPOTensor.FiniteGroupDetector

variable {d : ℕ} {G : Type} {X : Type*} [Group G] {F : GroupFamily G (Fin d)}
  [MulAction G X] {D : X → ℕ} {A : (x : X) → MPSTensor d (D x)}
  (ad : BlockActionData F A)

section CorrectedDetector
private theorem correctedUndoOp_succ_mulVec
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hd : 0 < d) (g : G) (x : X)
    (EL : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ)
    (ER : Fin d → Fin d → Matrix (Fin (F.bondDim g)) (Fin 1) ℂ)
    {m : ℕ} (geom : DetectorGeometry m) (s : ℕ) (hs : s < m)
    (hK : F.bondDim g * D (g ^ (m - 1 - s) • x) ≤ geom.K + 1) :
    correctedUndoOp (F.tensor g) EL ER geom (s + 1) *ᵥ
        ad.undoOuterState hd g x EL ER geom (m - 1 - s) (by omega) =
      ad.undoOuterState hd g x EL ER geom (m - s) (by omega) := by
  let t := m - 1 - s
  have ht : t < m := by omega
  have ht1 : m - s = t + 1 := by omega
  have hsub : ∀ {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m), a = b →
      ad.undoOuterState hd g x EL ER geom a ha = ad.undoOuterState hd g x EL ER geom b hb := by
    rintro a _ ha _ rfl; rfl
  rw [hsub (by omega) (show t + 1 ≤ m by omega) ht1]
  funext σ
  obtain ⟨⟨p, a, μ, b, q⟩, rfl⟩ := (wallConfig (geom.dOuter_eq t ht)).surjective σ
  let μL : Fin geom.K → Fin d :=
    fun i ↦ μ (Fin.castAdd geom.K (Fin.castAdd (geom.dOuterMidLen t ht) i))
  let μM : Fin (geom.dOuterMidLen t ht) → Fin d :=
    fun i ↦ μ (Fin.castAdd geom.K (Fin.natAdd geom.K i))
  let μR : Fin geom.K → Fin d := fun i ↦ μ (Fin.natAdd (geom.K + geom.dOuterMidLen t ht) i)
  have hμ : μ = Fin.append (Fin.append μL μM) μR := eq_append_append_window μ
  rw [hμ, correctedUndoOp, dite_eq_left hs]
  let Xfn : (Fin (geom.leftPos t) → Fin d) → Matrix (Fin (D x)) (Fin (D (g ^ t • x))) ℂ :=
    fun p' ↦ ad.leftWallPrefix hd g x EL geom t (by omega) (List.ofFn p')
  let Yfn : (Fin (geom.rightOuterSum t + geom.q₀) → Fin d) →
      Matrix (Fin (D (g ^ t • x))) (Fin (D x)) ℂ :=
    fun q' ↦ ad.rightWallSuffix hd g x ER geom t (Nat.le_of_lt ht) (List.ofFn q')
  have hψ : ∀ p' a' μ' b' q',
      ad.undoOuterState hd g x EL ER geom t (Nat.le_of_lt ht)
        (wallConfig (geom.dOuter_eq t ht) (p', a', μ', b', q')) =
      (Xfn p' * A (g ^ t • x) a' * Kraus.evalWord (A (g ^ t • x)) (List.ofFn μ') *
        A (g ^ t • x) b' * Yfn q').trace := by
    intro p' a' μ' b' q'
    simp only [undoOuterState, Xfn, Yfn]
    set w' := List.ofFn (wallConfig (geom.dOuter_eq t ht) (p', a', μ', b', q'))
    have hw'_eq : w' = List.ofFn p' ++ [a'] ++ List.ofFn μ' ++ [b'] ++ List.ofFn q' := by
      simp only [w', ofFn_wallConfig, List.append_assoc, List.cons_append, List.nil_append]
    have hpre : ad.leftWallPrefix hd g x EL geom t (by omega) w' =
        ad.leftWallPrefix hd g x EL geom t (by omega) (List.ofFn p') := by
      rw [hw'_eq, List.append_assoc, List.append_assoc, List.append_assoc]
      exact ad.leftWallPrefix_append hd g x EL geom t (by omega) (List.ofFn p') _ (by simp)
    have hspan : geom.rightPos t - geom.leftPos t =
        1 + (geom.K + geom.dOuterMidLen t ht + geom.K) + 1 := by
      have h1 := geom.rightPos_add_outer t; have h2 := geom.dOuter_eq t ht; omega
    have hmid : wordSlice (A (g ^ t • x)) w' (geom.leftPos t) (geom.rightPos t - geom.leftPos t) =
        A (g ^ t • x) a' * Kraus.evalWord (A (g ^ t • x)) (List.ofFn μ') * A (g ^ t • x) b' := by
      rw [hspan, wordSlice_add, wordSlice_add, hw'_eq]
      have h1 : wordSlice (A (g ^ t • x))
          (List.ofFn p' ++ [a'] ++ List.ofFn μ' ++ [b'] ++ List.ofFn q')
          (geom.leftPos t) 1 = A (g ^ t • x) a' := by
        rw [List.append_assoc (List.ofFn p' ++ [a']), List.append_assoc (List.ofFn p' ++ [a'])]
        exact wordSlice_mid_singleton_of_eq (A (g ^ t • x)) (List.ofFn p') a' _ (by simp)
      have h2 : wordSlice (A (g ^ t • x))
          (List.ofFn p' ++ [a'] ++ List.ofFn μ' ++ [b'] ++ List.ofFn q')
          (geom.leftPos t + 1) (geom.K + geom.dOuterMidLen t ht + geom.K) =
          Kraus.evalWord (A (g ^ t • x)) (List.ofFn μ') := by
        rw [List.append_assoc (List.ofFn p' ++ [a'] ++ List.ofFn μ')]
        exact wordSlice_mid_ofFn_of_eq (A (g ^ t • x)) (List.ofFn p' ++ [a']) μ' _ (by simp)
      have h3 : wordSlice (A (g ^ t • x))
          (List.ofFn p' ++ [a'] ++ List.ofFn μ' ++ [b'] ++ List.ofFn q')
          (geom.leftPos t + (1 + (geom.K + geom.dOuterMidLen t ht + geom.K))) 1 =
          A (g ^ t • x) b' :=
        wordSlice_mid_singleton_of_eq (A (g ^ t • x)) (List.ofFn p' ++ [a'] ++ List.ofFn μ') b' _
          (by simp; omega)
      rw [h1, h2, h3]
    have hsuf : w'.drop (geom.rightPos t) = List.ofFn q' := by
      have hpos : geom.rightPos t = (List.ofFn p' ++ [a'] ++ List.ofFn μ' ++ [b']).length := by
        have h1 := geom.rightPos_add_outer t; have h2 := geom.dOuter_eq t ht
        simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega
      rw [hw'_eq, hpos, List.drop_left]
    rw [hpre, hmid, hsuf]
    simp only [Matrix.mul_assoc]
  rw [ad.stringOperator_mulVec_trace_homog hperm g (g ^ t • x) EL ER (geom.dOuter_eq t ht)
    (geom.dOuterMidLen_pos t ht) hK Xfn Yfn
    (ad.undoOuterState hd g x EL ER geom t (Nat.le_of_lt ht)) hψ p a μL μM μR b q]
  simp only [undoOuterState, leftWallPrefix, rightWallSuffix, Xfn, Yfn]
  set w := List.ofFn
    (wallConfig (geom.dOuter_eq t ht) (p, a, Fin.append (Fin.append μL μM) μR, b, q))
  have hw_eq : w = List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM ++ List.ofFn μR ++ [b] ++
      List.ofFn q := by
    simp only [w, ofFn_wallConfig, List.ofFn_fin_append, List.append_assoc, List.cons_append,
      List.nil_append]
  have hpre : ad.leftWallPrefix hd g x EL geom t (by omega) w =
      ad.leftWallPrefix hd g x EL geom t (by omega) (List.ofFn p) := by
    rw [hw_eq]
    have hre : List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM ++ List.ofFn μR ++ [b] ++
        List.ofFn q = List.ofFn p ++ ([a] ++ List.ofFn μL ++ List.ofFn μM ++ List.ofFn μR ++
          [b] ++ List.ofFn q) := by simp only [List.append_assoc]
    rw [hre]
    exact ad.leftWallPrefix_append hd g x EL geom t (by omega) (List.ofFn p) _ (by simp)
  have hwallL : sliceFn hd (geom.K + 1) w (geom.leftPos t) = Fin.cons a μL := by
    rw [hw_eq]
    have hre : List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM ++ List.ofFn μR ++ [b] ++
        List.ofFn q = List.ofFn p ++ [a] ++ List.ofFn μL ++
          (List.ofFn μM ++ List.ofFn μR ++ [b] ++ List.ofFn q) := by simp only [List.append_assoc]
    rw [hre]
    exact sliceFn_cons_mid_of_eq hd (List.ofFn p) a μL _ (by simp)
  have hM_comb :
      wordSlice (A (g ^ (t + 1) • x)) w (geom.leftPos t + (geom.K + 1)) (geom.cL ⟨t, by omega⟩) *
        wordSlice (A (g ^ (t + 1) • x)) w (geom.leftPos (t + 1))
          (geom.rightPos (t + 1) - geom.leftPos (t + 1)) *
        wordSlice (A (g ^ (t + 1) • x)) (w.drop (geom.rightPos (t + 1))) 0 (geom.cR ⟨t, ht⟩) =
      Kraus.evalWord (A (g ^ (t + 1) • x)) (List.ofFn μM) := by
    have hdrop :
        wordSlice (A (g ^ (t + 1) • x)) (w.drop (geom.rightPos (t + 1))) 0 (geom.cR ⟨t, ht⟩) =
        wordSlice (A (g ^ (t + 1) • x)) w (geom.rightPos (t + 1)) (geom.cR ⟨t, ht⟩) := by
      simp [wordSlice]
    rw [hdrop]
    have hpos1 : geom.leftPos (t + 1) = geom.leftPos t + (geom.K + 1) + geom.cL ⟨t, by omega⟩ := by
      rw [geom.leftPos_succ t (by omega), DetectorGeometry.leftSeg]; omega
    have hle1 : geom.leftPos (t + 1) ≤ geom.rightPos (t + 1) := by
      have := geom.leftPos_le_wStart (r := t + 1) (by omega)
      simp only [DetectorGeometry.rightPos, DetectorGeometry.wEnd] at *; omega
    have hpos2 : geom.leftPos t + (geom.K + 1) +
        (geom.cL ⟨t, by omega⟩ + (geom.rightPos (t + 1) - geom.leftPos (t + 1))) =
        geom.rightPos (t + 1) := by omega
    have htot : geom.cL ⟨t, by omega⟩ + (geom.rightPos (t + 1) - geom.leftPos (t + 1)) +
        geom.cR ⟨t, ht⟩ = geom.dOuterMidLen t ht := by
      have := geom.leftPos_le_wStart (r := t + 1) (by omega)
      simp only [DetectorGeometry.dOuterMidLen, DetectorGeometry.rightPos,
        DetectorGeometry.wEnd] at *; omega
    have hws1 : wordSlice (A (g ^ (t + 1) • x)) w (geom.leftPos (t + 1))
          (geom.rightPos (t + 1) - geom.leftPos (t + 1)) =
        wordSlice (A (g ^ (t + 1) • x)) w
          (geom.leftPos t + (geom.K + 1) + geom.cL ⟨t, by omega⟩)
          (geom.rightPos (t + 1) - geom.leftPos (t + 1)) :=
      congrArg (fun pos ↦ wordSlice (A (g ^ (t + 1) • x)) w pos
        (geom.rightPos (t + 1) - geom.leftPos (t + 1))) hpos1
    rw [hws1, ← wordSlice_add]
    conv_lhs => arg 2; rw [← hpos2]
    rw [← wordSlice_add, htot, hw_eq]
    have hre : List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM ++ List.ofFn μR ++ [b] ++
        List.ofFn q = (List.ofFn p ++ [a] ++ List.ofFn μL) ++ List.ofFn μM ++
          (List.ofFn μR ++ [b] ++ List.ofFn q) := by simp only [List.append_assoc]
    rw [hre]
    exact wordSlice_mid_ofFn_of_eq (A (g ^ (t + 1) • x)) _ μM _ (by simp)
  have hwallR : sliceFn hd (geom.K + 1) (w.drop (geom.rightPos (t + 1))) (geom.cR ⟨t, ht⟩) =
      Fin.snoc μR b := by
    rw [sliceFn_drop, hw_eq]
    have hre : List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM ++ List.ofFn μR ++ [b] ++
        List.ofFn q = (List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM) ++
          List.ofFn μR ++ [b] ++ List.ofFn q := by simp only [List.append_assoc]
    rw [hre]
    exact sliceFn_snoc_mid_of_eq hd _ μR b (List.ofFn q) (by
      have h1 := geom.rightPos_eq_succ_add t ht
      have h2 := geom.rightPos_add_outer t
      have h3 := geom.dOuter_eq t ht
      simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega)
  have htail : (w.drop (geom.rightPos (t + 1))).drop (geom.rightSeg ⟨t, ht⟩) = List.ofFn q := by
    rw [List.drop_drop]
    have hpos : geom.rightPos (t + 1) + geom.rightSeg ⟨t, ht⟩ =
        (List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM ++ List.ofFn μR ++ [b]).length := by
      have h1 := geom.rightPos_eq_succ_add t ht
      have h2 := geom.rightPos_add_outer t
      have h3 := geom.dOuter_eq t ht
      simp only [List.length_append, List.length_ofFn, List.length_singleton,
        DetectorGeometry.rightSeg] at h1 h2 h3 ⊢; omega
    rw [hw_eq, hpos, List.drop_left]
  congr 1
  rw [hpre, hwallL, hwallR, htail]
  have hM_cast := castIndex_evalWord (A := A) (pow_succ'_smul_eq g t x).symm (List.ofFn μM)
  calc _ = ad.leftWallPrefix hd g x EL geom t (by omega) (List.ofFn p) *
          (ad.effectiveLeftWall g (g ^ t • x) EL geom.K (Fin.cons a μL) *
            castIndex D (pow_succ'_smul_eq g t x).symm) *
          (wordSlice (A (g ^ (t + 1) • x)) w (geom.leftPos t + (geom.K + 1))
              (geom.cL ⟨t, by omega⟩) *
            wordSlice (A (g ^ (t + 1) • x)) w (geom.leftPos (t + 1))
              (geom.rightPos (t + 1) - geom.leftPos (t + 1)) *
            wordSlice (A (g ^ (t + 1) • x)) (w.drop (geom.rightPos (t + 1))) 0 (geom.cR ⟨t, ht⟩)) *
          (castIndex D (pow_succ'_smul_eq g t x) *
            ad.effectiveRightWall g (g ^ t • x) ER geom.K (Fin.snoc μR b)) *
          ad.rightWallSuffix hd g x ER geom t (Nat.le_of_lt ht) (List.ofFn q) := by
        rw [hM_comb]
        calc _ = ad.leftWallPrefix hd g x EL geom t (by omega) (List.ofFn p) *
                ad.effectiveLeftWall g (g ^ t • x) EL geom.K (Fin.cons a μL) *
                (castIndex D (pow_succ'_smul_eq g t x).symm *
                  Kraus.evalWord (A (g ^ (t + 1) • x)) (List.ofFn μM) *
                  castIndex D (pow_succ'_smul_eq g t x)) *
                ad.effectiveRightWall g (g ^ t • x) ER geom.K (Fin.snoc μR b) *
                ad.rightWallSuffix hd g x ER geom t (Nat.le_of_lt ht) (List.ofFn q) := by
              rw [hM_cast]
          _ = _ := by simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The right end of the final undo interval, measured from its left end. -/
private theorem rightPos_self_eq {m : ℕ} (geom : DetectorGeometry m) :
    geom.rightPos m = geom.leftPos m + (1 + (geom.K + geom.d0MidLen + geom.K) + 1) + geom.b := by
  have h1 := geom.leftPos_succ m (Nat.lt_succ_self m)
  simp only [DetectorGeometry.rightPos_self, DetectorGeometry.wEnd, DetectorGeometry.wLen,
    DetectorGeometry.wStart, DetectorGeometry.d0MidLen, DetectorGeometry.leftSeg] at h1 ⊢
  omega

private theorem correctedUndoOp_zero_mulVec
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hd : 0 < d) {g : G} {m : ℕ} (hg : g ^ m = 1) (x : X)
    (EL : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ)
    (ER : Fin d → Fin d → Matrix (Fin (F.bondDim g)) (Fin 1) ℂ)
    (geom : DetectorGeometry m)
    (hK : F.bondDim g * D x ≤ geom.K + 1) :
    correctedUndoOp (F.tensor g) EL ER geom 0 *ᵥ
        ad.undoOuterState hd g x EL ER geom m le_rfl =
      ad.undoFinalState hd g x EL ER geom hg := by
  funext σ
  obtain ⟨⟨p, a, μ, b, q⟩, rfl⟩ := (wallConfig geom.d0_eq).surjective σ
  let μL : Fin geom.K → Fin d := fun i ↦ μ (Fin.castAdd geom.K (Fin.castAdd geom.d0MidLen i))
  let μM : Fin geom.d0MidLen → Fin d := fun i ↦ μ (Fin.castAdd geom.K (Fin.natAdd geom.K i))
  let μR : Fin geom.K → Fin d := fun i ↦ μ (Fin.natAdd (geom.K + geom.d0MidLen) i)
  have hμ : μ = Fin.append (Fin.append μL μM) μR := eq_append_append_window μ
  rw [hμ, correctedUndoOp]
  let Xfn : (Fin (geom.leftPos m) → Fin d) → Matrix (Fin (D x)) (Fin (D x)) ℂ := fun p' ↦
    ad.leftWallPrefix hd g x EL geom m (by omega) (List.ofFn p') *
      castIndex D (pow_m_smul_eq hg x).symm
  let Yfn : (Fin (geom.b + geom.rightInnerSum 0 + geom.q₀) → Fin d) →
      Matrix (Fin (D x)) (Fin (D x)) ℂ := fun q' ↦
    wordSlice (A x) (List.ofFn q') 0 geom.b * castIndex D (pow_m_smul_eq hg x) *
      ad.rightWallSuffix hd g x ER geom m le_rfl ((List.ofFn q').drop geom.b)
  have hψ : ∀ p' a' μ' b' q',
      ad.undoOuterState hd g x EL ER geom m le_rfl
        (wallConfig geom.d0_eq (p', a', μ', b', q')) =
      (Xfn p' * A x a' * Kraus.evalWord (A x) (List.ofFn μ') * A x b' * Yfn q').trace := by
    intro p' a' μ' b' q'
    simp only [undoOuterState, Xfn, Yfn]
    set w' := List.ofFn (wallConfig geom.d0_eq (p', a', μ', b', q'))
    have hw'_eq : w' = List.ofFn p' ++ [a'] ++ List.ofFn μ' ++ [b'] ++ List.ofFn q' := by
      simp only [w', ofFn_wallConfig, List.append_assoc, List.cons_append, List.nil_append]
    have hpre : ad.leftWallPrefix hd g x EL geom m (by omega) w' =
        ad.leftWallPrefix hd g x EL geom m (by omega) (List.ofFn p') := by
      rw [hw'_eq, List.append_assoc, List.append_assoc, List.append_assoc]
      exact ad.leftWallPrefix_append hd g x EL geom m (by omega) (List.ofFn p') _ (by simp)
    have hspan : geom.rightPos m - geom.leftPos m =
        1 + (geom.K + geom.d0MidLen + geom.K) + 1 + geom.b := by
      rw [rightPos_self_eq]; omega
    have hmid :
        castIndex D (pow_m_smul_eq hg x) *
          wordSlice (A (g ^ m • x)) w' (geom.leftPos m) (geom.rightPos m - geom.leftPos m) *
          castIndex D (pow_m_smul_eq hg x).symm =
        A x a' * Kraus.evalWord (A x) (List.ofFn μ') * A x b' *
          wordSlice (A x) (List.ofFn q') 0 geom.b := by
      rw [castIndex_mul_wordSlice (A := A) (pow_m_smul_eq hg x), hspan, wordSlice_add,
        wordSlice_add, wordSlice_add, hw'_eq]
      have h1 : wordSlice (A x)
          (List.ofFn p' ++ [a'] ++ List.ofFn μ' ++ [b'] ++ List.ofFn q')
          (geom.leftPos m) 1 = A x a' := by
        rw [List.append_assoc (List.ofFn p' ++ [a']), List.append_assoc (List.ofFn p' ++ [a'])]
        exact wordSlice_mid_singleton_of_eq (A x) (List.ofFn p') a' _ (by simp)
      have h2 : wordSlice (A x)
          (List.ofFn p' ++ [a'] ++ List.ofFn μ' ++ [b'] ++ List.ofFn q')
          (geom.leftPos m + 1) (geom.K + geom.d0MidLen + geom.K) =
          Kraus.evalWord (A x) (List.ofFn μ') := by
        rw [List.append_assoc (List.ofFn p' ++ [a'] ++ List.ofFn μ')]
        exact wordSlice_mid_ofFn_of_eq (A x) (List.ofFn p' ++ [a']) μ' _ (by simp)
      have h3 : wordSlice (A x)
          (List.ofFn p' ++ [a'] ++ List.ofFn μ' ++ [b'] ++ List.ofFn q')
          (geom.leftPos m + (1 + (geom.K + geom.d0MidLen + geom.K))) 1 = A x b' :=
        wordSlice_mid_singleton_of_eq (A x) (List.ofFn p' ++ [a'] ++ List.ofFn μ') b' _
          (by simp; omega)
      have h4 : wordSlice (A x)
          (List.ofFn p' ++ [a'] ++ List.ofFn μ' ++ [b'] ++ List.ofFn q')
          (geom.leftPos m + (1 + (geom.K + geom.d0MidLen + geom.K) + 1)) geom.b =
          wordSlice (A x) (List.ofFn q') 0 geom.b := by
        have hlen : (List.ofFn p' ++ [a'] ++ List.ofFn μ' ++ [b']).length =
            geom.leftPos m + (1 + (geom.K + geom.d0MidLen + geom.K) + 1) := by simp; omega
        rw [wordSlice_append_right _ _ _ _ _ (by omega), hlen, Nat.sub_self]
      rw [h1, h2, h3, h4]
    have hsuf : w'.drop (geom.rightPos m) = (List.ofFn q').drop geom.b := by
      have hpos : geom.rightPos m =
          (List.ofFn p' ++ [a'] ++ List.ofFn μ' ++ [b']).length + geom.b := by
        simp only [rightPos_self_eq, List.length_append, List.length_ofFn,
          List.length_singleton]
        omega
      rw [hw'_eq, hpos, ← List.drop_drop, List.drop_left]
    congr 1
    rw [hpre, hsuf]
    calc _ = ad.leftWallPrefix hd g x EL geom m (by omega) (List.ofFn p') *
            (castIndex D (pow_m_smul_eq hg x).symm *
              (castIndex D (pow_m_smul_eq hg x) *
                wordSlice (A (g ^ m • x)) w' (geom.leftPos m) (geom.rightPos m - geom.leftPos m) *
                castIndex D (pow_m_smul_eq hg x).symm) *
              castIndex D (pow_m_smul_eq hg x)) *
            ad.rightWallSuffix hd g x ER geom m le_rfl ((List.ofFn q').drop geom.b) := by
          simp only [Matrix.mul_assoc, castIndex_mul_castIndex_assoc, castIndex_rfl, Matrix.one_mul]
      _ = _ := by
          rw [hmid]
          simp only [Matrix.mul_assoc]
  rw [ad.stringOperator_mulVec_trace_homog hperm g x EL ER geom.d0_eq geom.d0MidLen_pos hK
    Xfn Yfn (ad.undoOuterState hd g x EL ER geom m le_rfl) hψ p a μL μM μR b q]
  simp only [undoFinalState, leftWallPrefix, Xfn, Yfn]
  set w := List.ofFn (wallConfig geom.d0_eq (p, a, Fin.append (Fin.append μL μM) μR, b, q))
  have hw_len : w.length = geom.chainLen := List.length_ofFn
  have hw_eq : w = List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM ++ List.ofFn μR ++ [b] ++
      List.ofFn q := by
    simp only [w, ofFn_wallConfig, List.ofFn_fin_append, List.append_assoc, List.cons_append,
      List.nil_append]
  have hpre : ad.leftWallPrefix hd g x EL geom m (by omega) w =
      ad.leftWallPrefix hd g x EL geom m (by omega) (List.ofFn p) := by
    rw [hw_eq]
    have hre : List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM ++ List.ofFn μR ++ [b] ++
        List.ofFn q = List.ofFn p ++ ([a] ++ List.ofFn μL ++ List.ofFn μM ++ List.ofFn μR ++
          [b] ++ List.ofFn q) := by simp only [List.append_assoc]
    rw [hre]
    exact ad.leftWallPrefix_append hd g x EL geom m (by omega) (List.ofFn p) _ (by simp)
  have hwallL : sliceFn hd (geom.K + 1) w (geom.leftPos m) = Fin.cons a μL := by
    rw [hw_eq]
    have hre : List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM ++ List.ofFn μR ++ [b] ++
        List.ofFn q = List.ofFn p ++ [a] ++ List.ofFn μL ++
          (List.ofFn μM ++ List.ofFn μR ++ [b] ++ List.ofFn q) := by simp only [List.append_assoc]
    rw [hre]
    exact sliceFn_cons_mid_of_eq hd (List.ofFn p) a μL _ (by simp)
  have hwallR : sliceFn hd (geom.K + 1) w (geom.wStart + geom.b) = Fin.snoc μR b := by
    rw [hw_eq]
    have hre : List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM ++ List.ofFn μR ++ [b] ++
        List.ofFn q = (List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM) ++
          List.ofFn μR ++ [b] ++ List.ofFn q := by simp only [List.append_assoc]
    rw [hre]
    exact sliceFn_snoc_mid_of_eq hd _ μR b (List.ofFn q) (by
      have h1 := geom.leftPos_succ m (Nat.lt_succ_self m)
      simp only [List.length_append, List.length_ofFn, List.length_singleton]
      simp only [DetectorGeometry.wStart, DetectorGeometry.d0MidLen,
        DetectorGeometry.leftSeg] at h1 ⊢
      omega)
  have hqB : wordSlice (A x) w (geom.wStart + geom.b + (geom.K + 1)) geom.b =
      wordSlice (A x) (List.ofFn q) 0 geom.b := by
    have hlen : (List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM ++ List.ofFn μR ++ [b]).length =
        geom.wStart + geom.b + (geom.K + 1) := by
      have h1 := geom.leftPos_succ m (Nat.lt_succ_self m)
      simp only [List.length_append, List.length_ofFn, List.length_singleton]
      simp only [DetectorGeometry.wStart, DetectorGeometry.d0MidLen,
        DetectorGeometry.leftSeg] at h1 ⊢
      omega
    rw [hw_eq, wordSlice_append_right _ _ _ _ _ (by omega), hlen, Nat.sub_self]
  have hwin_eval :
      bufferedWindow A (g • x) x (bL := geom.b) (bR := geom.b)
          (ad.effectiveRightWall g x ER geom.K) (sliceFn hd geom.wLen w geom.wStart) =
        wordSlice (A (g • x)) w geom.wStart geom.b *
          ad.effectiveRightWall g x ER geom.K (Fin.snoc μR b) *
          wordSlice (A x) (List.ofFn q) 0 geom.b := by
    rw [sliceFn_bufferedWindow hd (g • x) x _ w geom.wStart
      (by simp only [hw_len, DetectorGeometry.wEnd, DetectorGeometry.wLen,
        DetectorGeometry.chainLen]; omega),
      hwallR, hqB]
  have hM_comb :
      castIndex D (pow_m_succ_eq hg x).symm *
        wordSlice (A (g ^ (m + 1) • x)) w (geom.leftPos m + (geom.K + 1))
          (geom.cL ⟨m, Nat.lt_succ_self m⟩) *
        castIndex D (pow_m_succ_eq hg x) *
        wordSlice (A (g • x)) w geom.wStart geom.b =
      Kraus.evalWord (A (g • x)) (List.ofFn μM) := by
    rw [castIndex_mul_wordSlice (A := A) (pow_m_succ_eq hg x).symm]
    have hpos : geom.wStart = geom.leftPos m + (geom.K + 1) + geom.cL ⟨m, Nat.lt_succ_self m⟩ := by
      rw [DetectorGeometry.wStart, geom.leftPos_succ m (Nat.lt_succ_self m),
        DetectorGeometry.leftSeg]; omega
    rw [hpos, ← wordSlice_add, ← DetectorGeometry.d0MidLen, hw_eq]
    have hre : List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM ++ List.ofFn μR ++ [b] ++
        List.ofFn q = (List.ofFn p ++ [a] ++ List.ofFn μL) ++ List.ofFn μM ++
          (List.ofFn μR ++ [b] ++ List.ofFn q) := by simp only [List.append_assoc]
    rw [hre]
    exact wordSlice_mid_ofFn_of_eq (A (g • x)) _ μM _ (by simp)
  have hsuf : w.drop (geom.rightPos m) = (List.ofFn q).drop geom.b := by
    have hpos : geom.rightPos m =
        (List.ofFn p ++ [a] ++ List.ofFn μL ++ List.ofFn μM ++ List.ofFn μR ++ [b]).length +
          geom.b := by
      have h1 := geom.leftPos_succ m (Nat.lt_succ_self m)
      simp only [List.length_append, List.length_ofFn, List.length_singleton]
      simp only [DetectorGeometry.rightPos_self, DetectorGeometry.wEnd, DetectorGeometry.wLen,
        DetectorGeometry.wStart, DetectorGeometry.d0MidLen, DetectorGeometry.leftSeg] at h1 ⊢
      omega
    rw [hw_eq, hpos, ← List.drop_drop, List.drop_left]
  congr 1
  rw [hpre, hwallL, hwin_eval, hsuf,
    ad.castIndex_mul_effectiveLeftWall g (pow_m_smul_eq hg x) EL geom.K (Fin.cons a μL)]
  have hcast : castIndex D (congrArg (g • ·) (pow_m_smul_eq hg x)) *
      castIndex D (pow_succ'_smul_eq g m x).symm = castIndex D (pow_m_succ_eq hg x).symm := by
    rw [castIndex_mul_castIndex]
  calc _ = ad.leftWallPrefix hd g x EL geom m (by omega) (List.ofFn p) *
          castIndex D (pow_m_smul_eq hg x).symm *
          ad.effectiveLeftWall g x EL geom.K (Fin.cons a μL) *
          (castIndex D (pow_m_succ_eq hg x).symm *
            wordSlice (A (g ^ (m + 1) • x)) w (geom.leftPos m + (geom.K + 1))
              (geom.cL ⟨m, Nat.lt_succ_self m⟩) *
            castIndex D (pow_m_succ_eq hg x) *
            wordSlice (A (g • x)) w geom.wStart geom.b) *
          ad.effectiveRightWall g x ER geom.K (Fin.snoc μR b) *
          wordSlice (A x) (List.ofFn q) 0 geom.b *
          castIndex D (pow_m_smul_eq hg x) *
          ad.rightWallSuffix hd g x ER geom m le_rfl ((List.ofFn q).drop geom.b) := by
        rw [hM_comb]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← hcast]
        simp only [Matrix.mul_assoc]

/-- **Unconditional line-2108 finite-group anomaly detector (eigenvalue form).**
For any normal MPO representation `F` with `mpo (F.tensor 1) N = 1`, any normal MPS orbit `A`
permuted by `F`, any `g` of order dividing `m`, and **completely arbitrary** one-site endpoints
`(EL, ER)` whose undo string operators are unitary, once the effective wall width `K` and
central buffer `b` exceed orbit-dependent thresholds `(K₀, B₀)` (independent of `EL`, `ER`,
and all exterior/gap lengths), the line-2108 detector word acts on `MPTensor.mpv (A x)` as
scalar multiplication by `(cyclicInvariant fd.omega g m)⁻¹`.

Zero endpoint-calibration, separating-left-inverse, or domain-wall-family assumptions are
needed. Source: arXiv:2405.00439, Section V, line 2108 prose ordering. -/
theorem exists_correctedDetector_mulVec_eq_inv_cyclicInvariant
    (fd : FusionData F) (hF : F.IsNormalRepresentation) (hd : 0 < d)
    (hone : ∀ N, 0 < N → mpo (F.tensor 1) N = 1)
    (hA : ∀ x, Kraus.IsNormal (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    {g : G} {m : ℕ} (hg : g ^ m = 1) (x : X) :
    ∃ K₀ B₀ : ℕ, ∀ (geom : DetectorGeometry m),
      K₀ ≤ geom.K → B₀ + m * geom.K ≤ geom.b →
      ∀ (EL : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ)
        (ER : Fin d → Fin d → Matrix (Fin (F.bondDim g)) (Fin 1) ℂ),
        (∀ s < m + 1,
          correctedUndoOp (F.tensor g) EL ER geom s ∈ unitaryGroup (Fin geom.chainLen → Fin d) ℂ) →
        detectorTransportWord (correctedForwardOp (F.tensor g) EL ER geom)
            (correctedUndoOp (F.tensor g) EL ER geom) m *ᵥ
            MPTensor.mpv (N := geom.chainLen) (A x) =
          (((ScalarCohomology.cyclicInvariant fd.omega g m)⁻¹ : ℂˣ) : ℂ) •
            MPTensor.mpv (N := geom.chainLen) (A x) := by
  obtain ⟨ad⟩ := nonempty_blockActionData (F := F) hA hD hperm
  let K₀ : ℕ := (Finset.range (m + 1)).sup fun t ↦
    max (F.bondDim g * D (g ^ t • (g • x))) (F.bondDim g * D (g ^ t • x))
  obtain ⟨B₀, hB₀⟩ :=
    ad.forwardState_m_eq_smul_undoFinalState fd hF hd hone hA hD hperm hg x
  refine ⟨K₀, B₀, fun geom hK hb EL ER hU ↦ ?_⟩
  have hK_orb : ∀ t ≤ m, F.bondDim g * D (g ^ t • (g • x)) ≤ geom.K ∧
      F.bondDim g * D (g ^ t • x) ≤ geom.K := fun t ht ↦ by
    have hle : max (F.bondDim g * D (g ^ t • (g • x))) (F.bondDim g * D (g ^ t • x)) ≤ K₀ :=
      Finset.le_sup (f := fun t ↦ max (F.bondDim g * D (g ^ t • (g • x)))
        (F.bondDim g * D (g ^ t • x))) (Finset.mem_range.mpr (by omega))
    exact ⟨(le_max_left _ _).trans (hle.trans hK), (le_max_right _ _).trans (hle.trans hK)⟩
  have hKx : F.bondDim g * D x ≤ geom.K + 1 := by
    have h0 := (hK_orb 0 (Nat.zero_le m)).2
    rw [pow_zero, one_smul] at h0
    omega
  let Fop := correctedForwardOp (F.tensor g) EL ER geom
  let Dop := correctedUndoOp (F.tensor g) EL ER geom
  let v : ℕ → (Fin geom.chainLen → Fin d) → ℂ := fun r ↦
    if hr : r ≤ m then ad.forwardState hd g x EL ER geom r hr else 0
  let w : ℕ → (Fin geom.chainLen → Fin d) → ℂ := fun s ↦
    if hs : s = 0 then ad.undoFinalState hd g x EL ER geom hg
    else if hs' : s ≤ m + 1 then ad.undoOuterState hd g x EL ER geom (m + 1 - s) (by omega)
    else 0
  have hstart : Fop 0 *ᵥ MPTensor.mpv (A x) = v 0 := by
    simp only [v, dite_eq_left (Nat.zero_le m)]
    exact ad.correctedForwardOp_zero_mulVec hperm hd g x EL ER geom hKx
  have hfwd : ∀ r < m, Fop (r + 1) *ᵥ v r = (1 : ℂ) • v (r + 1) := fun r hr ↦ by
    simp only [v, one_smul, dite_eq_left (Nat.le_of_lt hr), dite_eq_left (show r + 1 ≤ m by omega)]
    exact ad.correctedForwardOp_succ_mulVec hperm hd g x EL ER geom r hr
      (fun t ht ↦ hK_orb t (ht.trans (Nat.le_of_lt hr)))
      ((Nat.mul_le_mul_right geom.K (show r + 1 ≤ m by omega)).trans (by omega))
  have hjoin : v m = (((ScalarCohomology.cyclicInvariant fd.omega g m)⁻¹ : ℂˣ) : ℂ) • w 0 := by
    simp only [v, w, dite_eq_left le_rfl, dite_eq_left rfl]
    exact hB₀ geom (by omega) EL ER
  have hsub_u : ∀ {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m), a = b →
      ad.undoOuterState hd g x EL ER geom a ha = ad.undoOuterState hd g x EL ER geom b hb := by
    rintro a _ ha _ rfl; rfl
  have hundo_fwd : ∀ s < m + 1, Dop s *ᵥ w (s + 1) = w s := fun s hs ↦ by
    rcases s with _ | s
    · simp only [w, Nat.succ_ne_zero, ↓reduceDIte, show 1 ≤ m + 1 by omega]
      rw [hsub_u (by omega) le_rfl (Nat.add_sub_cancel m 1)]
      exact ad.correctedUndoOp_zero_mulVec hperm hd hg x EL ER geom hKx
    · have hs' : s < m := by omega
      have hle1 : s + 1 ≤ m + 1 := by omega
      have hle2 : s + 2 ≤ m + 1 := by omega
      have hK_t : F.bondDim g * D (g ^ (m - 1 - s) • x) ≤ geom.K + 1 :=
        ((hK_orb (m - 1 - s) (by omega)).2).trans (Nat.le_succ _)
      simp only [w, Nat.succ_ne_zero, ↓reduceDIte, hle1, hle2]
      rw [hsub_u (a := m + 1 - (s + 1 + 1)) (by omega) (show m - 1 - s ≤ m by omega) (by omega),
        hsub_u (a := m + 1 - (s + 1)) (by omega) (show m - s ≤ m by omega) (by omega)]
      exact ad.correctedUndoOp_succ_mulVec hperm hd g x EL ER geom s hs' hK_t
  have hundo : ∀ s < m + 1, (Dop s)ᴴ *ᵥ w s = (1 : ℂ) • w (s + 1) := fun s hs ↦ by
    have hunit : (Dop s)ᴴ * Dop s = 1 := by
      simpa [Dop, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hU s hs)
    rw [one_smul, ← hundo_fwd s hs, Matrix.mulVec_mulVec, hunit, Matrix.one_mulVec]
  have hfinish : w (m + 1) = MPTensor.mpv (A x) := by
    simp only [w, Nat.succ_ne_zero, ↓reduceDIte, le_rfl]
    rw [hsub_u (by omega) (Nat.zero_le m) (Nat.sub_self (m + 1))]
    exact ad.undoOuterState_zero hd g x EL ER geom
  have hFprod := reverse_prod_mulVec_eq_smul_of_steps (fun r ↦ Fop (r + 1)) v (fun _ ↦ 1) m hfwd
  have hDprod := reverse_prod_mulVec_eq_smul_of_steps (fun s ↦ (Dop s)ᴴ) w (fun _ ↦ 1) (m + 1) hundo
  have hone_prod : ∀ k, ((List.range k).map (fun _ ↦ (1 : ℂ))).prod = 1 := fun k ↦ by simp
  rw [hone_prod, one_smul] at hFprod hDprod
  rw [detectorTransportWord, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hstart, hFprod,
    hjoin, Matrix.mulVec_smul, hDprod, hfinish]

/-- **Unconditional line-2108 finite-group anomaly detector (expectation-value form).**
Under the hypotheses of `exists_correctedDetector_mulVec_eq_inv_cyclicInvariant`, the
expectation value of the line-2108 detector word in `MPTensor.mpv (A x)` equals
`(cyclicInvariant fd.omega g m)⁻¹ * ‖MPTensor.mpv (A x)‖²`, independently of `(EL, ER)`. -/
theorem exists_correctedDetector_expectation_eq_inv_cyclicInvariant
    (fd : FusionData F) (hF : F.IsNormalRepresentation) (hd : 0 < d)
    (hone : ∀ N, 0 < N → mpo (F.tensor 1) N = 1)
    (hA : ∀ x, Kraus.IsNormal (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    {g : G} {m : ℕ} (hg : g ^ m = 1) (x : X) :
    ∃ K₀ B₀ : ℕ, ∀ (geom : DetectorGeometry m),
      K₀ ≤ geom.K → B₀ + m * geom.K ≤ geom.b →
      ∀ (EL : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ)
        (ER : Fin d → Fin d → Matrix (Fin (F.bondDim g)) (Fin 1) ℂ),
        (∀ s < m + 1,
          correctedUndoOp (F.tensor g) EL ER geom s ∈ unitaryGroup (Fin geom.chainLen → Fin d) ℂ) →
        star (MPTensor.mpv (N := geom.chainLen) (A x)) ⬝ᵥ
            (detectorTransportWord (correctedForwardOp (F.tensor g) EL ER geom)
              (correctedUndoOp (F.tensor g) EL ER geom) m *ᵥ
              MPTensor.mpv (N := geom.chainLen) (A x)) =
          (((ScalarCohomology.cyclicInvariant fd.omega g m)⁻¹ : ℂˣ) : ℂ) *
            (star (MPTensor.mpv (N := geom.chainLen) (A x)) ⬝ᵥ
              MPTensor.mpv (N := geom.chainLen) (A x)) := by
  obtain ⟨K₀, B₀, hdet⟩ :=
    exists_correctedDetector_mulVec_eq_inv_cyclicInvariant fd hF hd hone hA hD hperm hg x
  refine ⟨K₀, B₀, fun geom hK hb EL ER hU ↦ ?_⟩
  rw [hdet geom hK hb EL ER hU, dotProduct_smul, smul_eq_mul]

/-- **Unconditional six-operator `ℤ₂` anomaly detector (`m = 2`).**
While the printed four-operator commutator `detecZ2` of arXiv:2405.00439 is endpoint-dependent
(refuted by `LengthDependentPhase`), specializing the line-2108 detector to `m = 2` (`g * g = 1`)
gives an unconditional six-operator anomaly detector (`3` forward and `3` undo intervals) that
extracts `(cyclicInvariant fd.omega g 2)⁻¹` for arbitrary unitary endpoint truncations. -/
theorem exists_correctedZ2Detector_mulVec_eq_inv_cyclicInvariant
    (fd : FusionData F) (hF : F.IsNormalRepresentation) (hd : 0 < d)
    (hone : ∀ N, 0 < N → mpo (F.tensor 1) N = 1)
    (hA : ∀ x, Kraus.IsNormal (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    {g : G} (hg : g * g = 1) (x : X) :
    ∃ K₀ B₀ : ℕ, ∀ (geom : DetectorGeometry 2),
      K₀ ≤ geom.K → B₀ + 2 * geom.K ≤ geom.b →
      ∀ (EL : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ)
        (ER : Fin d → Fin d → Matrix (Fin (F.bondDim g)) (Fin 1) ℂ),
        (∀ s < 3,
          correctedUndoOp (F.tensor g) EL ER geom s ∈ unitaryGroup (Fin geom.chainLen → Fin d) ℂ) →
        detectorTransportWord (correctedForwardOp (F.tensor g) EL ER geom)
            (correctedUndoOp (F.tensor g) EL ER geom) 2 *ᵥ
            MPTensor.mpv (N := geom.chainLen) (A x) =
          (((ScalarCohomology.cyclicInvariant fd.omega g 2)⁻¹ : ℂˣ) : ℂ) •
            MPTensor.mpv (N := geom.chainLen) (A x) :=
  exists_correctedDetector_mulVec_eq_inv_cyclicInvariant fd hF hd hone hA hD hperm
    (by simpa [sq] using hg) x

end CorrectedDetector

end MPOTensor.GroupFamily.BlockActionData
