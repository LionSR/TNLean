/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetQRExactSchedule
public import QICLean.Analysis.Norm.BlockDiagonalNorm
public import QICLean.Analysis.Norm.L2OpNormReindex
public import TNLean.MPS.MPU.Circuit.ControlledTargetAngles

/-!
# Uniform product error for the scheduled QR gates

The selected physical factors and the exact schedule are compared on
each control input. The swaps agree exactly, and the rotation and
last-phase errors add under multiplication of the unitary factors.

Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix QuantumCircuit Std.Sat
open scoped Std.Sat.AIG Matrix.Norms.L2Operator

namespace MPUCircuit


section ProductError

variable {T C : Type} [Fintype T] [Fintype C] [DecidableEq T] [DecidableEq C]

/-- The operator norm of the difference of two controlled target operators
is the maximum of the block errors over the control words. -/
theorem norm_targetByControlWord_sub (V W : (C → Bool) → Matrix (T → Bool) (T → Bool) ℂ) :
    ‖targetByControlWord V - targetByControlWord W‖ = ‖fun c ↦ V c - W c‖ := by
  let e := (Equiv.sumArrowEquivProdArrow T C Bool).symm
  let d := (Equiv.prodComm (T → Bool) (C → Bool)).trans
    (Equiv.sigmaEquivProd (C → Bool) (T → Bool)).symm
  let R := reindexAddEquiv ℂ e e
  change ‖R (blockDiagonal V) - R (blockDiagonal W)‖ = ‖V - W‖
  rw [← map_sub, ← blockDiagonal_sub, show R (blockDiagonal (V - W)) =
    reindex e e (blockDiagonal (V - W)) from rfl]
  rw [l2_opNorm_reindex_equiv, ← blockDiagonal'_submatrix_eq_blockDiagonal]
  change ‖reindex d.symm d.symm (blockDiagonal' (V - W))‖ = _
  rw [l2_opNorm_reindex_equiv, l2_opNorm_blockDiagonal']

/-- Replacing the factors of an ordered unitary product changes the product
by at most the sum of the factor errors. -/
theorem norm_unitary_list_prod_sub_le {n ι : Type*} [Fintype n] [DecidableEq n]
    (l : List ι) (V W : ι → Matrix n n ℂ)
    (hV : ∀ i ∈ l, V i ∈ unitaryGroup n ℂ) (hW : ∀ i ∈ l, W i ∈ unitaryGroup n ℂ) :
    ‖(l.map V).prod - (l.map W).prod‖ ≤ (l.map fun i ↦ ‖V i - W i‖).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    let P := (l.map V).prod
    let Q := (l.map W).prod
    have hQ : Q ∈ unitaryGroup n ℂ :=
      (unitaryGroup n ℂ).list_prod_mem (fun M hM ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hM
        exact hW j (List.mem_cons_of_mem _ hj))
    have he : V i * P - W i * Q = V i * (P - Q) + (V i - W i) * Q := by
      rw [mul_sub, sub_mul]
      abel
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    change ‖V i * P - W i * Q‖ ≤ _
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ (hV i List.mem_cons_self),
      CStarRing.norm_mul_mem_unitary _ hQ, add_comm]
    exact add_le_add le_rfl (ih (fun j hj ↦ hV j (List.mem_cons_of_mem _ hj))
      (fun j hj ↦ hW j (List.mem_cons_of_mem _ hj)))

end ProductError

open ArctanCircuit

private theorem reindex_qrTwoLevel {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (i j : ι) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    reindex e e (twoLevel i j G) = twoLevel (e i) (e j) G := by
  ext x y
  simp [reindex_apply, twoLevel, twoLevelIdx, Equiv.symm_apply_eq]

private theorem reindex_qrSwap {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (i j : ι) :
    reindex e e (Matrix.swap ℂ i j) = Matrix.swap ℂ (e i) (e j) := by
  ext x y
  have hx : e (Equiv.swap i j (e.symm x)) = Equiv.swap (e i) (e j) x := by
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    by_cases h : x = e i
    · simp [h]
    · by_cases h' : x = e j
      · have hji : j ≠ i := fun hj ↦ h (h'.trans (congrArg e hj))
        simp [h', hji]
      · simp [Equiv.symm_apply_eq, h, h']
  have he : Equiv.swap i j (e.symm x) = e.symm y ↔ Equiv.swap (e i) (e j) x = y := by
    rw [← e.apply_eq_iff_eq, e.apply_symm_apply, hx]
  simp only [reindex_apply, submatrix_apply, Matrix.swap, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some_iff, he]

private theorem reindex_qrPivotPhase {q : ℕ} {κ : Type*} [DecidableEq κ]
    (e : Fin q ≃ κ) (a : Fin q) (z : ℂ) :
    reindex e e (qrPivotPhase a z) =
      diagonal (fun i ↦ if i = e a then phaseOfAngle (-z.arg) else 1) := by
  ext x y
  simp [reindex_apply, qrPivotPhase, diagonal_apply, Equiv.symm_apply_eq]

/-- A common physical error bound for the rotation and final phase
stages. The swap tests reproduce exact exchanges. -/
noncomputable def qrStageErrorBound (p : ℕ) (s c E : ℝ) : ℝ :=
  (4 * (1 / 2 : ℝ) ^ p + 2 * ((1 / (s / 2) + 4 / (s / 2) ^ 2) * (2 ^ (p + 6) : ℝ)⁻¹) +
    4 * E / s) + ((1 / 2 : ℝ) ^ p + 2 * E / c)

variable {α T : Type} [Hashable α] [DecidableEq α] [Fintype α] [Fintype T] [DecidableEq T]
variable {q p w : ℕ} {aig : AIG α} {a : Fin q}
variable {v : Fin q → Fin q → (α → Bool) → ComplexWord w}

omit [Fintype α] [DecidableEq T] in
private theorem qrTargetStage_eval_exchange (e : Fin q ≃ (T → Bool))
    (refs : QRSweepAngleRefs aig p v a) (x : α → Bool) (k : Fin q)
    (j : Fin (qrBelowCount k + 1)) :
    qrTargetStage e refs (.exchange k j) (evaluatedAIGControl aig x) =
      if qrRecordedFlag (p + 6) (Matrix.of fun i j ↦ v i j x) k j then
        Matrix.swap ℂ (e k) (e (qrActiveRow k j)) else 1 := by
  have ht (b : Bool) : (b == true) = b := by cases b <;> rfl
  simp only [qrTargetStage, targetRowExchangeFromRef, guardValue, List.all_cons, List.all_nil,
    Bool.and_true, literalValue_aigLiteral, ht, (refs.flags k j).correct]

omit [Fintype α] in
/-- Each controlled target operation is unitary on every evaluated
control word. -/
theorem qrTargetStage_mem_unitary (e : Fin q ≃ (T → Bool))
    (refs : QRSweepAngleRefs aig p v a) (x : α → Bool) (i : QRTargetStage q) :
    qrTargetStage e refs i (evaluatedAIGControl aig x) ∈ unitaryGroup (T → Bool) ℂ := by
  cases i with
  | exchange k j =>
    rw [qrTargetStage_eval_exchange]
    split
    · exact (Equiv.swap (e k) (e (qrActiveRow k j))).permMatrix_mem_unitaryGroup
    · exact one_mem _
  | rotation i =>
    have hlt : i.1 < (qrEliminatedRows i.1)[i.2.val] :=
      (mem_qrEliminatedRows_iff _ _).mp (List.getElem_mem i.2.isLt)
    rw [qrTargetStage, targetQRGivensFromAIG_eval]
    exact twoLevel_mem_unitary (e.injective.ne (ne_of_lt hlt)) (givensEuler_mem_unitaryGroup _ _ _)
  | phase =>
    rw [qrTargetStage, targetQRPhaseFromAIG_eval]
    exact targetBasisPhase_mem_unitary _ _

omit [Fintype α] in
/-- The measured stage errors bound the difference of the entire
evaluated QR product and its exact elimination product. -/
theorem norm_qrTargetStages_sub_exact_le (e : Fin q ≃ (T → Bool))
    (refs : QRSweepAngleRefs aig p v a) (x : α → Bool) (hq : 0 < q)
    (A : Matrix (Fin q) (Fin q) ℂ) (hA : ‖A‖ ≤ 3 / 2) {c u : ℝ}
    (hc : 0 < c) (hu : 0 ≤ u)
    (hgain : ∀ y : EuclideanSpace ℂ (Fin q), c * ‖y‖ ≤ ‖toEuclideanLin A y‖)
    (hw : 2 * (p + 6) + 5 < w) (hidx : q ≤ 2 ^ w) :
    let B : Matrix (Fin q) (Fin q) (ComplexWord w) := Matrix.of fun i j ↦ v i j x
    let s : ℝ := c / (2 * Real.sqrt (q : ℝ))
    let E : ℝ := (2 + 6 / s) ^ (q * q) * u
    ‖(Matrix.of fun i j ↦ (B i j).decode (p + 6)) - A‖ ≤ u →
    (2 ^ (p + 6) : ℝ)⁻¹ ≤ s / 4 →
    (q : ℝ) * ((2 + 16 / s) * (2 ^ (p + 6) : ℝ)⁻¹) ≤ u →
    E ≤ min (s / 4) (1 / 2) →
    let L := qrPivotPhase a (exactQRPrefix (p + 6) A B q a a) *
      (exactQRFactors (p + 6) A B q).reverse.prod
    ‖((qrTargetStages q).reverse.map fun i ↦ qrTargetStage e refs i
        (evaluatedAIGControl aig x)).prod - reindex e e L‖ ≤
      ((2 * q * q + 1 : ℕ) : ℝ) * qrStageErrorBound p s c E := by
  intro B s E hstart hprec hround hsmall L
  let V (i : QRTargetStage q) := qrTargetStage e refs i (evaluatedAIGControl aig x)
  let W (i : QRTargetStage q) := reindex e e (qrExactStage (p + 6) A B a i)
  let l := (qrTargetStages q).reverse
  let S : ℝ := 2 ^ (p + 6)
  have hs : 0 < s := div_pos hc (by positivity)
  have hE : 0 ≤ E := by positivity
  have hR : 0 ≤ 4 * (1 / 2 : ℝ) ^ p + 2 * ((1 / (s / 2) + 4 / (s / 2) ^ 2) * S⁻¹) + 4 * E / s :=
    by positivity
  have hP : 0 ≤ (1 / 2 : ℝ) ^ p + 2 * E / c := by positivity
  have hnonneg : 0 ≤ qrStageErrorBound p s c E := add_nonneg hR hP
  obtain ⟨hflags, hrot, hlast⟩ :=
    qrSweepRecordedEntries_correct hq A B hA hc hu hgain hw hidx hstart hprec hround hsmall
  have hwunit (i : QRTargetStage q) : W i ∈ unitaryGroup (T → Bool) ℂ := by
    apply reindex_mem_unitaryGroup
    cases i with
    | exchange k j =>
      rw [qrExactStage]
      split
      · exact (Equiv.swap k (qrActiveRow k j)).permMatrix_mem_unitaryGroup
      · exact one_mem _
    | rotation i =>
      have hr : i.1 < (qrEliminatedRows i.1)[i.2.val] :=
        (mem_qrEliminatedRows_iff _ _).mp (List.getElem_mem i.2.isLt)
      have hp := hs.trans_le (hrot i).1
      exact twoLevel_mem_unitary (ne_of_lt hr) (givensPair_mem_unitaryGroup _ _ (by positivity))
    | phase => exact qrPivotPhase_mem_unitary _ _
  have hdiff (i : QRTargetStage q) : ‖V i - W i‖ ≤ qrStageErrorBound p s c E := by
    cases i with
    | exchange k j =>
      have he : V (.exchange k j) = W (.exchange k j) := by
        dsimp only [V, W]
        rw [qrTargetStage_eval_exchange, qrExactStage]
        have hb := hflags k j
        dsimp only [B] at hb
        simp only [hb, decide_eq_true_eq]
        split
        · rw [reindex_qrSwap]
        · simp
      rwa [he, sub_self, norm_zero]
    | rotation i =>
      obtain ⟨hExact, he₁, he₂, hlow, hfirst, hsecond⟩ := hrot i
      have hr : i.1 < (qrEliminatedRows i.1)[i.2.val] :=
        (mem_qrEliminatedRows_iff _ _).mp (List.getElem_mem i.2.isLt)
      dsimp only [V, W, qrTargetStage, qrExactStage]
      rw [reindex_qrTwoLevel]
      refine (norm_targetQRGivensFromAIG_sub_le_of_sound _ _ _
        (e.injective.ne (ne_of_lt hr)) (refs.rotations i).val (refs.rotations i).property
        x _ _ hs hExact hlow hfirst hsecond he₁ he₂
        (by rw [div_div, show (2 : ℝ) * 2 = 4 by norm_num]; exact hprec)).trans ?_
      exact le_add_of_nonneg_right hP
    | phase =>
      obtain ⟨hz, hz', hnorm, herr⟩ := hlast a
      dsimp only [V, W, qrTargetStage, qrExactStage]
      rw [reindex_qrPivotPhase]
      refine (norm_targetQRPhaseFromAIG_sub_le_of_sound _ _ refs.finalPhase.val
        refs.finalPhase.property x _ (hc.trans_le hz) hz' hnorm).trans ?_
      rw [norm_sub_rev]
      refine (show _ ≤ (1 / 2 : ℝ) ^ p + 2 * E / c by gcongr).trans ?_
      exact le_add_of_nonneg_left hR
  have hprod : (l.map W).prod = reindex e e L := by
    let re := Matrix.reindexAlgEquiv ℂ ℂ e
    change (l.map (re ∘ qrExactStage (p + 6) A B a)).prod = re L
    rw [← List.map_map, ← map_list_prod]
    exact congrArg re (qrTargetStages_exact_prod (p + 6) A B a)
  change ‖(l.map V).prod - reindex e e L‖ ≤ _
  rw [← hprod]
  refine (norm_unitary_list_prod_sub_le l V W
    (fun i _ ↦ qrTargetStage_mem_unitary e refs x i) (fun i _ ↦ hwunit i)).trans ?_
  have hsum := List.sum_le_length_nsmul (l.map fun i ↦ ‖V i - W i‖) (qrStageErrorBound p s c E)
    (fun _ hz ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
      exact hdiff i)
  simp only [List.length_map, nsmul_eq_mul] at hsum
  have hl : l.length ≤ 2 * q * q + 1 := by simpa [l] using length_qrTargetStages_le q
  exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hnonneg)

end MPUCircuit
