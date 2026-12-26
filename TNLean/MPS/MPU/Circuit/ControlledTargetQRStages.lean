/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetQRControl
public import TNLean.MPS.MPU.Circuit.ControlledTargetQRPhysical

/-!
# Ordered physical gates for adaptive QR

The target operations follow the column order of elimination. A single
reversible evaluation of the arithmetic graph supplies their controls,
and its reversal erases the scratch register. Taking the adjoint gives
the synthesis order of the unitary factor.

Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix ManyBody QuantumCircuit Std.Internal.Sat
open scoped Std.Internal.Sat.AIG

namespace MPUCircuit

open ArctanCircuit

/-- A scheduled controlled exchange, rotation, or final diagonal phase. -/
inductive QRTargetStage (q : ℕ) where
  | exchange (k : Fin q) (i : Fin (qrBelowCount k + 1))
  | rotation (i : QRRotationIndex q)
  | phase

/-- The order of operations acting within a column. -/
def qrColumnStages {q : ℕ} (k : Fin q) : List (QRTargetStage q) :=
  (List.finRange (qrBelowCount k + 1)).map (QRTargetStage.exchange k) ++
    (List.finRange (qrEliminatedRows k).length).map (fun i ↦ QRTargetStage.rotation ⟨k, i⟩)

/-- The chronological order of the target operations, including the
phase after the last column. -/
def qrTargetStages (q : ℕ) : List (QRTargetStage q) :=
  (List.finRange q).flatMap qrColumnStages ++ [.phase]

/-- At most one exchange test and one rotation per active row and
column, followed by one diagonal phase. -/
theorem length_qrTargetStages_le (q : ℕ) : (qrTargetStages q).length ≤ 2 * q * q + 1 := by
  have hcol (k : Fin q) : (qrColumnStages k).length ≤ 2 * q := by
    simp only [qrColumnStages, List.length_append, List.length_map, List.length_finRange,
      qrEliminatedRows]
    unfold qrBelowCount
    have := k.isLt
    omega
  have hprefix : ((List.finRange q).flatMap qrColumnStages).length ≤ q * (2 * q) := by
    rw [List.length_flatMap]
    have h := List.sum_le_length_nsmul ((List.finRange q).map fun k ↦ (qrColumnStages k).length)
      (2 * q) (fun n hn ↦ by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hn
        exact hcol k)
    simpa [nsmul_eq_mul] using h
  have he : q * (2 * q) = 2 * q * q := by ring
  simpa only [qrTargetStages, List.length_append, List.length_singleton, he] using
    Nat.add_le_add_right hprefix 1

variable {α T : Type} [Hashable α] [DecidableEq α] [Fintype α] [Fintype T] [DecidableEq T]
variable {q p w : ℕ} {aig : AIG α} {a : Fin q}
variable {v : Fin q → Fin q → (α → Bool) → ComplexWord w}

/-- Read one scheduled target operation from an evaluated graph. -/
noncomputable def qrTargetStage (e : Fin q ≃ (T → Bool)) (refs : QRSweepAngleRefs aig p v a) :
    QRTargetStage q → (α ⊕ Fin aig.decls.size → Bool) → Matrix (T → Bool) (T → Bool) ℂ
  | .exchange k i => targetRowExchangeFromRef aig (refs.flags k i).ref (e k) (e (qrActiveRow k i))
  | .rotation i => targetQRGivensFromAIG aig (e i.1) (e (qrEliminatedRows i.1)[i.2.val])
      (refs.rotations i).val
  | .phase => targetQRPhaseFromAIG aig (e a) refs.finalPhase.val

/-- A uniform gate bound per scheduled operation on a target of `t` qubits. -/
def qrStageGateBound (t p : ℕ) : ℕ :=
  (9 * (2 * p + 15)) * (6 * (2 ^ (t + 2) : ℕ) ^ 4)

/-- Each target operation is a counted gate product before uncomputing
the common arithmetic graph. -/
theorem isGateProduct_qrTargetStage [Nonempty T] (e : Fin q ≃ (T → Bool))
    (refs : QRSweepAngleRefs aig p v a) (i : QRTargetStage q) :
    IsGateProduct (Geometry.sitesAndPairs (AIGSites T aig) 1 1)
      (qrStageGateBound (Fintype.card T) p) (targetByControlWord (qrTargetStage e refs i)) := by
  cases i with
  | exchange k j =>
    have h := isGateProduct_targetByControlWord_guard [aigLiteral aig (refs.flags k j).ref true]
      (Equiv.swap (e k) (e (qrActiveRow k j))).permMatrix_mem_unitaryGroup
    refine h.mono ?_
    unfold qrStageGateBound
    simp only [List.length_singleton]
    calc
      _ ≤ 6 * (2 ^ (Fintype.card T + 2) : ℕ) ^ 4 := by gcongr; omega
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  | rotation i =>
    have hi := List.getElem_mem (l := qrEliminatedRows i.1) i.2.isLt
    have hlt : i.1 < (qrEliminatedRows i.1)[i.2.val] := (mem_qrEliminatedRows_iff _ _).mp hi
    exact isGateProduct_targetQRGivensFromAIG aig _ _ (e.injective.ne (ne_of_lt hlt)) _
  | phase =>
    refine (isGateProduct_targetQRPhaseFromAIG aig (e a) refs.finalPhase.val).mono ?_
    unfold qrStageGateBound
    gcongr
    decide

/-- One computation and one erasure of the shared Boolean graph give
the ordered QR target product. Its adjoint implements the reverse
adjoint sequence with the same gate bound and the same clean scratch. -/
theorem isCleanImplementation_qrTargetStages [Nonempty T] (e : Fin q ≃ (T → Bool))
    (refs : QRSweepAngleRefs aig p v a) :
    let l := (qrTargetStages q).reverse
    let V := qrTargetStage e refs
    let P := (liftAIGPerm (β := T) aig
      (fun x ↦ evaluateAIGPrefix aig x aig.decls.size le_rfl)).permMatrix ℂ
    let W := (l.map fun i ↦ targetByControlWord (V i)).prod
    let U := P * W * Pᴴ
    let Z := targetByControlWord (fun x ↦ (l.map fun i ↦ V i (evaluatedAIGControl aig x)).prod)
    let K := (2 * q * q + 1) * qrStageGateBound (Fintype.card T) p + 49152 * aig.decls.size
    IsGateProduct (Geometry.sitesAndPairs (AIGSites T aig) 1 1) K Uᴴ ∧
      IsCleanImplementation (basisInclusion (zeroAIGScratchEmbedding (T := T) aig)) Uᴴ Zᴴ := by
  intro l V P W U Z K
  let c := qrStageGateBound (Fintype.card T) p
  have h := isCleanImplementation_evaluatedAIG_sequence aig l V (fun _ ↦ c)
    (fun i _ ↦ isGateProduct_qrTargetStage e refs i)
  have hc : (l.map (fun _ ↦ c)).sum + 49152 * aig.decls.size ≤ K := by
    simp only [List.map_const', List.sum_replicate_nat, K, c]
    gcongr
    simpa [l] using length_qrTargetStages_le q
  exact ⟨h.1.conjTranspose.mono hc,
    h.2.conjTranspose_of_isometry (basisInclusion_isIsometry _) h.1.mem_unitaryGroup⟩

end MPUCircuit
