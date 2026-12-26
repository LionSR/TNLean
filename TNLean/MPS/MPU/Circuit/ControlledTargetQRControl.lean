/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetQRAngles
public import TNLean.MPS.MPU.Circuit.ControlledTargetQRSequence

/-!
# Shared Boolean graph for the QR sweep and its angles

The sweep records the swap flags and the two entries used by each
rotation. The angle arithmetic extends that graph and preserves the
earlier references. The output retains the error guarantee for each
rotation and for the final diagonal phase.

Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix Std.Internal.Sat
open scoped Std.Internal.Sat.AIG Matrix.Norms.L2Operator

namespace MPUCircuit.ArctanCircuit

variable {α : Type} [Hashable α] [DecidableEq α] {aig g : AIG α} {p w : ℕ}

private theorem evalRefs_cast_eq {m : ℕ} (r : AIG.RefVec aig m)
    (h : AIG.IsPrefix aig.decls g.decls) (x : α → Bool) :
    evalRefs (r.cast h.size_le) x = evalRefs r x :=
  ((Word.ofRefs r).cast h).evalRefs_eq x

/-- Carry all rotation references through a graph extension. -/
def QRGivensAngleRefs.cast (r : QRGivensAngleRefs aig p)
    (h : AIG.IsPrefix aig.decls g.decls) : QRGivensAngleRefs g p :=
  ⟨r.phaseA.cast h.size_le, r.phaseB.cast h.size_le, r.mixing.cast h.size_le,
    r.negA.cast h.size_le, r.negB.cast h.size_le⟩

/-- Evaluation is unchanged by extending the graph. -/
theorem QRGivensAngleRefs.eval_cast (r : QRGivensAngleRefs aig p)
    (h : AIG.IsPrefix aig.decls g.decls) (x : α → Bool) :
    (r.cast h).eval x = r.eval x := by
  have ha : ⟦g, r.negA.cast h.size_le, x⟧ = ⟦aig, r.negA, x⟧ :=
    AIG.denote.eq_of_isPrefix ⟨aig, r.negA⟩ g h
  have hb : ⟦g, r.negB.cast h.size_le, x⟧ = ⟦aig, r.negB, x⟧ :=
    AIG.denote.eq_of_isPrefix ⟨aig, r.negB⟩ g h
  simp only [QRGivensAngleRefs.cast, QRGivensAngleRefs.eval, evalRefs_cast_eq _ h, ha, hb]

/-- The rotation error bound is unchanged by extending the graph. -/
theorem QRGivensAngleRefs.Sound.cast {r : QRGivensAngleRefs aig p}
    {u v : (α → Bool) → ComplexWord w} (hr : r.Sound u v)
    (h : AIG.IsPrefix aig.decls g.decls) : (r.cast h).Sound u v := by
  intro x s hs hp hu hv hf
  rw [QRGivensAngleRefs.eval_cast]
  exact hr x hs hp hu hv hf

/-- Compile a family of recorded pairs while retaining the correctness
guarantee and output references for every pair. -/
noncomputable def qrGivensAngleFamily (p : ℕ) (hw : 2 * p + 15 ≤ w) :
    {start : AIG α} → {n : ℕ} → {u v : Fin n → (α → Bool) → ComplexWord w} →
      (∀ j, ComplexWordRef start (u j)) → (∀ j, ComplexWordRef start (v j)) →
      Built start (n * (54 * w + (54 * w + qrGivensAngleNodeBound p)))
        (fun g ↦ ∀ j, {r : QRGivensAngleRefs g p // r.Sound (u j) (v j)})
  | start, 0, _, _, _, _ => ⟨start, ⟨le_rfl, fun _ _ ↦ rfl⟩, by simp, fun j ↦ j.elim0⟩
  | _, n + 1, u, v, a, b => by
    let out := (qrGivensAngles p (a 0) (b 0) hw).bind fun {next} h first ↦
      (qrGivensAngleFamily p hw (start := next) (fun j : Fin n ↦ (a j.succ).cast h)
        (fun j : Fin n ↦ (b j.succ).cast h)).map fun {g} h' tail ↦
          (Fin.cases ⟨first.val.cast h', first.property.cast h'⟩ tail :
            ∀ j, {r : QRGivensAngleRefs g p // r.Sound (u j) (v j)})
    let K := 54 * w + (54 * w + qrGivensAngleNodeBound p)
    apply out.enlarge
    change K + n * K ≤ (n + 1) * K
    rw [Nat.succ_mul n K, Nat.add_comm K]

/-- The rotations of the sweep, indexed by column and then position
among the rows eliminated in that column. -/
abbrev QRRotationIndex (q : ℕ) := Σ k : Fin q, Fin (qrEliminatedRows k).length

/-- The number of rotations is at most the square of the matrix size. -/
theorem card_qrRotationIndex_le (q : ℕ) : Fintype.card (QRRotationIndex q) ≤ q * q := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, qrEliminatedRows, List.length_map, List.length_finRange]
  exact (Finset.sum_le_sum fun k _ ↦ Nat.sub_le q (k.val + 1)).trans_eq (by simp)

variable {q : ℕ}

/-- The output references of a full sweep with compiled angles. Each
rotation is certified on its own recorded pair. The final phase is
certified on the final rounded pivot. -/
structure QRSweepAngleRefs (g : AIG α) (p : ℕ)
    (v : Fin q → Fin q → (α → Bool) → ComplexWord w) (a : Fin q) where
  flags : ∀ (k : Fin q) (i : Fin (qrBelowCount k + 1)),
    Bit g (fun x ↦ qrRecordedFlag (p + 6) (Matrix.of fun i j ↦ v i j x) k i)
  rotations : ∀ i : QRRotationIndex q,
    {r : QRGivensAngleRefs g p //
      r.Sound (fun x ↦ (qrRecordedPair (p + 6) (Matrix.of fun i j ↦ v i j x) i.1 i.2).1)
        (fun x ↦ (qrRecordedPair (p + 6) (Matrix.of fun i j ↦ v i j x) i.1 i.2).2)}
  finalPhase : {r : QRPhaseAngleRefs g p //
    r.Sound (fun x ↦ roundedQRPrefix (p + 6) (Matrix.of fun i j ↦ v i j x) q a a)}

/-- Node bound for the full sweep and its subsequent angles. -/
def qrSweepAngleNodeBound (q p w : ℕ) : ℕ :=
  q * qrColumnNodeBound q (p + 6) w +
    (q * q * (54 * w + (54 * w + qrGivensAngleNodeBound p)) + qrPhaseNodeBound p w)

/-- Append all angle calculations to one pivoted sweep. Earlier
references are carried through every extension so that the graph
can be evaluated once and subsequently uncomputed once. -/
noncomputable def qrSweepAngleCircuit (p : ℕ) (hw : 2 * p + 15 ≤ w)
    {v : Fin q → Fin q → (α → Bool) → ComplexWord w}
    (r : ∀ i j, ComplexWordRef aig (v i j)) (a : Fin q) :
    Built aig (qrSweepAngleNodeBound q p w) (fun g ↦ QRSweepAngleRefs g p v a) := by
  let e := Fintype.equivFin (QRRotationIndex q)
  let sweep := roundedQRPrefixCircuit (p + 6) (by omega) r q le_rfl
  let out := sweep.bind fun {g} _ values ↦
    let B (x : α → Bool) := Matrix.of fun i j ↦ v i j x
    let pair (i : QRRotationIndex q) (x : α → Bool) := qrRecordedPair (p + 6) (B x) i.1 i.2
    let u (i : Fin (Fintype.card (QRRotationIndex q))) (x : α → Bool) := (pair (e.symm i) x).1
    let t (i : Fin (Fintype.card (QRRotationIndex q))) (x : α → Bool) := (pair (e.symm i) x).2
    (qrGivensAngleFamily p hw (start := g) (u := u) (v := t)
      (fun i ↦ (values.pairs (e.symm i).1 (e.symm i).2).1)
      (fun i ↦ (values.pairs (e.symm i).1 (e.symm i).2).2)).bind fun h rotations ↦
        (qrPhaseAngle p ((values.entries a a).cast h) hw).map
            (S := fun g ↦ QRSweepAngleRefs g p v a) fun h' phase ↦ by
          refine ⟨fun k i ↦ (values.flags k i).cast (prefix_trans h h'), ?_, phase⟩
          intro i
          refine ⟨(rotations (e i)).val.cast h', ?_⟩
          simpa only [u, t, e.symm_apply_apply] using (rotations (e i)).property.cast h'
  apply out.enlarge
  unfold qrSweepAngleNodeBound
  gcongr
  exact card_qrRotationIndex_le q

/-- Expose the common graph bound and the certified pivot and rotation
values needed by the complete target sequence. -/
theorem qrSweepAngleCircuit_correct (p : ℕ) (hw : 2 * p + 15 ≤ w)
    {v : Fin q → Fin q → (α → Bool) → ComplexWord w}
    (r : ∀ i j, ComplexWordRef aig (v i j)) (a : Fin q) :
    let out := qrSweepAngleCircuit p hw r a
    let B (x : α → Bool) := Matrix.of fun i j ↦ v i j x
    out.graph.decls.size ≤ aig.decls.size + qrSweepAngleNodeBound q p w ∧
      (∀ x k i, ⟦out.graph, (out.output.flags k i).ref, x⟧ = qrRecordedFlag (p + 6) (B x) k i) ∧
      (∀ i : QRRotationIndex q, (out.output.rotations i).val.Sound
        (fun x ↦ (qrRecordedPair (p + 6) (B x) i.1 i.2).1)
        (fun x ↦ (qrRecordedPair (p + 6) (B x) i.1 i.2).2)) ∧
      out.output.finalPhase.val.Sound (fun x ↦ roundedQRPrefix (p + 6) (B x) q a a) := by
  intro out B
  exact ⟨out.size_le, fun x k i ↦ (out.output.flags k i).correct x,
    fun i ↦ (out.output.rotations i).property, out.output.finalPhase.property⟩

end MPUCircuit.ArctanCircuit
