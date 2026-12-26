/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Mul
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Udiv
public import Mathlib.Init
import all Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.Udiv

/-!
# Boolean gate counts for fixed-width arithmetic

The verified arithmetic circuits in Lean's standard library implement
addition, subtraction, multiplication, division and comparison on bit-vectors.
The size of an
and-inverter graph increases by the number of new conjunction nodes,
since complementation is recorded on an edge. The ripple-carry and
shift-and-add constructions give linear and quadratic bounds in the
word width.

Source: the finite-precision arithmetic of Proposition `prop:controlled-approx`
in `docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Std.Internal.Sat
open scoped Std.Internal.Sat.AIG
open Std.Tactic.BVDecide (BVPred)
open Std.Tactic.BVDecide.BVExpr.bitblast

namespace MPUCircuit

variable {α : Type} [Hashable α] [DecidableEq α]

private theorem mkGateCached_go_size_le (aig : AIG α) (input : AIG.BinaryInput aig) :
    (AIG.mkGateCached.go aig input).aig.decls.size ≤ aig.decls.size + 1 := by
  cases aig
  unfold AIG.mkGateCached.go
  dsimp only
  split
  · simp
  · split <;> try solve | simp
    split
    · split <;> simp
    · simp

private theorem mkGateCached_size_le (aig : AIG α) (input : AIG.BinaryInput aig) :
    (aig.mkGateCached input).aig.decls.size ≤ aig.decls.size + 1 := by
  unfold AIG.mkGateCached
  dsimp only
  split <;> apply mkGateCached_go_size_le

private theorem mkXorCached_size_le (aig : AIG α) (input : AIG.BinaryInput aig) :
    (aig.mkXorCached input).aig.decls.size ≤ aig.decls.size + 3 := by
  unfold AIG.mkXorCached
  dsimp only
  refine Nat.le_trans (mkGateCached_size_le _ _) ?_
  have h₁ := mkGateCached_size_le aig input
  have h₂ := mkGateCached_size_le (aig.mkGateCached input).aig
    ((input.cast (AIG.LawfulOperator.le_size (f := AIG.mkGateCached) ..)).invert true true)
  omega

private theorem mkFullAdderOut_size_le (aig : AIG α) (input : FullAdderInput aig) :
    (mkFullAdderOut aig input).aig.decls.size ≤ aig.decls.size + 6 := by
  rcases input with ⟨lhs, rhs, cin⟩
  unfold mkFullAdderOut
  dsimp only
  refine Nat.le_trans (mkXorCached_size_le _ _) ?_
  have h := mkXorCached_size_le aig ⟨lhs, rhs⟩
  omega

private theorem mkFullAdderCarry_size_le (aig : AIG α) (input : FullAdderInput aig) :
    (mkFullAdderCarry aig input).aig.decls.size ≤ aig.decls.size + 6 := by
  rcases input with ⟨lhs, rhs, cin⟩
  unfold mkFullAdderCarry AIG.mkAndCached AIG.mkOrCached
  dsimp only
  refine Nat.le_trans (mkGateCached_size_le _ _) (Nat.add_le_add_right ?_ 1)
  refine Nat.le_trans (mkGateCached_size_le _ _) (Nat.add_le_add_right ?_ 1)
  refine Nat.le_trans (mkGateCached_size_le _ _) (Nat.add_le_add_right ?_ 1)
  exact mkXorCached_size_le aig ⟨lhs, rhs⟩

private theorem mkFullAdder_size_le (aig : AIG α) (input : FullAdderInput aig) :
    (mkFullAdder aig input).aig.decls.size ≤ aig.decls.size + 12 := by
  unfold mkFullAdder
  dsimp only
  exact Nat.le_trans (mkFullAdderCarry_size_le _ _)
    (Nat.add_le_add_right (mkFullAdderOut_size_le aig input) 6)

private theorem blastAdd_go_size_le {w : Nat} (aig : AIG α) (lhs rhs : AIG.RefVec aig w)
    (curr : Nat) (hcurr : curr ≤ w) (cin : AIG.Ref aig) (s : AIG.RefVec aig curr) :
    (blastAdd.go aig lhs rhs curr hcurr cin s).aig.decls.size ≤
      aig.decls.size + 12 * (w - curr) := by
  unfold blastAdd.go
  dsimp only
  split
  · rename_i h
    refine Nat.le_trans (blastAdd_go_size_le _ _ _ (curr + 1) _ _ _) ?_
    have hstep := mkFullAdder_size_le aig ⟨lhs.get curr h, rhs.get curr h, cin⟩
    omega
  · simp
termination_by w - curr

/-- Adding two existing width-`w` bit-vectors introduces at most `12 * w`
new nodes in the Boolean circuit. The verified ripple-carry semantics in
`Std.Tactic.BVDecide` give the sum modulo `2^w`. The bound counts the
Boolean arithmetic of Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
private theorem blastAdd_size_le {w : Nat} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (blastAdd aig input).aig.decls.size ≤ aig.decls.size + 12 * w := by
  unfold blastAdd blastAdd.blast
  split <;> simpa only [Nat.sub_zero] using blastAdd_go_size_le aig _ _ 0 _ _ _


private theorem mkIfCached_size_le (aig : AIG α) (input : AIG.TernaryInput aig) :
    (aig.mkIfCached input).aig.decls.size ≤ aig.decls.size + 3 := by
  unfold AIG.mkIfCached AIG.mkOrCached AIG.mkAndCached AIG.mkNotCached
  dsimp only
  refine Nat.le_trans (mkGateCached_size_le _ _) (Nat.add_le_add_right ?_ 1)
  exact Nat.le_trans (mkGateCached_size_le _ _)
    (Nat.add_le_add_right (mkGateCached_size_le aig ⟨input.discr, input.lhs⟩) 1)

private theorem ite_go_size_le {w : Nat} (aig : AIG α) (curr : Nat) (hcurr : curr ≤ w)
    (discr : AIG.Ref aig) (lhs rhs : AIG.RefVec aig w) (s : AIG.RefVec aig curr) :
    (AIG.RefVec.ite.go aig curr hcurr discr lhs rhs s).aig.decls.size ≤
      aig.decls.size + 3 * (w - curr) := by
  unfold AIG.RefVec.ite.go
  dsimp only
  split
  · rename_i h
    refine Nat.le_trans (ite_go_size_le _ (curr + 1) _ _ _ _ _) ?_
    have hsize := mkIfCached_size_le aig ⟨discr, lhs.get curr h, rhs.get curr h⟩
    omega
  · simp
termination_by w - curr

/-- Selecting between two existing words costs at most three conjunctions
per output bit. -/
theorem ite_size_le {w : Nat} (aig : AIG α) (input : AIG.RefVec.IfInput aig w) :
    (AIG.RefVec.ite aig input).aig.decls.size ≤ aig.decls.size + 3 * w := by
  simpa only [AIG.RefVec.ite, Nat.sub_zero] using ite_go_size_le aig 0 _ _ _ _ _

private theorem shiftLeft_go_size {w : Nat} (aig : AIG α) (input : AIG.RefVec aig w)
    (distance curr : Nat) (hcurr : curr ≤ w) (s : AIG.RefVec aig curr) :
    (blastShiftLeftConst.go aig input distance curr hcurr s).aig.decls.size = aig.decls.size := by
  unfold blastShiftLeftConst.go
  dsimp only
  split
  · split <;> apply shiftLeft_go_size
  · rfl
termination_by w - curr

private theorem shiftLeft_size {w : Nat} (aig : AIG α) (input : AIG.ShiftTarget aig w) :
    (blastShiftLeftConst aig input).aig.decls.size = aig.decls.size := by
  unfold blastShiftLeftConst
  apply shiftLeft_go_size

private theorem blastMul_go_size_le {w : Nat} (aig : AIG α) (lhs rhs : AIG.RefVec aig w)
    (curr : Nat) (acc : AIG.RefVec aig w) :
    (blastMul.go aig lhs rhs curr acc).aig.decls.size ≤
      aig.decls.size + (w - curr) * (15 * w) := by
  unfold blastMul.go
  dsimp only
  split
  · rename_i h
    have hcurr : w - curr = (w - (curr + 1)) + 1 := by omega
    rw [hcurr, Nat.add_mul, Nat.one_mul]
    split
    · exact Nat.le_trans (blastMul_go_size_le aig lhs rhs (curr + 1) acc) (by omega)
    · refine Nat.le_trans (blastMul_go_size_le _ _ _ (curr + 1) _) ?_
      calc
        _ ≤ (_ + 3 * w) + (w - (curr + 1)) * (15 * w) :=
          Nat.add_le_add_right (ite_size_le _ _) _
        _ ≤ ((_ + 12 * w) + 3 * w) + (w - (curr + 1)) * (15 * w) :=
          Nat.add_le_add_right (Nat.add_le_add_right (blastAdd_size_le _ _) _) _
        _ = _ := by rw [shiftLeft_size]; omega
  · simp
termination_by w - curr

private theorem blastMul_blast_size_le {w : Nat} (aig : AIG α)
    (input : AIG.BinaryRefVec aig w) :
    (blastMul.blast aig input).aig.decls.size ≤ aig.decls.size + 3 * w + w * (15 * w) := by
  unfold blastMul.blast
  dsimp only
  split
  · simp_all
  · refine Nat.le_trans (blastMul_go_size_le _ _ _ 1 _) ?_
    refine Nat.add_le_add (ite_size_le _ _) ?_
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

/-- Multiplication of two existing width-`w` bit-vectors introduces at
most `3*w + 15*w^2` Boolean nodes. The conditional shifted sums are those
of the verified multiplier modulo `2^w` in `Std.Tactic.BVDecide`.
This bounds another arithmetic operation in Proposition
`prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
private theorem blastMul_size_le {w : Nat} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (blastMul aig input).aig.decls.size ≤ aig.decls.size + 3 * w + w * (15 * w) := by
  unfold blastMul
  split <;> apply blastMul_blast_size_le


/-- The sum circuit computes addition modulo `2^w` with at most
`12*w` new Boolean nodes. -/
theorem blastAdd_correct_with_size {w : Nat} (aig : AIG α) (input : AIG.BinaryRefVec aig w)
    (assign : α → Bool) (x y : BitVec w)
    (hx : ∀ i (hi : i < w), ⟦aig, input.lhs.get i hi, assign⟧ = x.getLsbD i)
    (hy : ∀ i (hi : i < w), ⟦aig, input.rhs.get i hi, assign⟧ = y.getLsbD i) :
    let out := blastAdd aig input
    out.aig.decls.size ≤ aig.decls.size + 12 * w ∧
      ∀ i (hi : i < w), ⟦out.aig, out.vec.get i hi, assign⟧ = (x + y).getLsbD i :=
  ⟨blastAdd_size_le aig input, denote_blastAdd aig x y assign input hx hy⟩

/-- The product circuit computes multiplication modulo `2^w` with at most
`3*w + 15*w^2` new Boolean nodes. -/
theorem blastMul_correct_with_size {w : Nat} (aig : AIG α) (input : AIG.BinaryRefVec aig w)
    (assign : α → Bool) (x y : BitVec w)
    (hx : ∀ i (hi : i < w), ⟦aig, input.lhs.get i hi, assign⟧ = x.getLsbD i)
    (hy : ∀ i (hi : i < w), ⟦aig, input.rhs.get i hi, assign⟧ = y.getLsbD i) :
    let out := blastMul aig input
    out.aig.decls.size ≤ aig.decls.size + 3 * w + w * (15 * w) ∧
      ∀ i (hi : i < w), ⟦out.aig, out.vec.get i hi, assign⟧ = (x * y).getLsbD i :=
  ⟨blastMul_size_le aig input, denote_blastMul aig x y assign input hx hy⟩


private theorem mapNot_go_size {w : Nat} (aig : AIG α) (curr : Nat) (hc : curr ≤ w)
    (s : AIG.RefVec aig curr) (input : AIG.RefVec aig w) :
    (AIG.RefVec.map.go aig curr hc s input AIG.mkNotCached).aig.decls.size = aig.decls.size := by
  unfold AIG.RefVec.map.go
  dsimp only
  split
  · exact mapNot_go_size _ (curr + 1) _ _ _
  · rfl
termination_by w - curr

private theorem blastNot_size {w : Nat} (aig : AIG α) (input : AIG.RefVec aig w) :
    (blastNot aig input).aig.decls.size = aig.decls.size :=
  mapNot_go_size aig 0 _ _ input

private theorem overflow_go_size_le {w : Nat} (aig : AIG α) (lhs rhs : AIG.RefVec aig w)
    (curr : Nat) (cin : AIG.Ref aig) :
    (mkOverflowBit.go aig lhs rhs curr cin).aig.decls.size ≤ aig.decls.size + 6 * (w - curr) := by
  unfold mkOverflowBit.go
  dsimp only
  split
  · rename_i h
    refine Nat.le_trans (overflow_go_size_le _ _ _ (curr + 1) _) ?_
    have hstep := mkFullAdderCarry_size_le aig ⟨lhs.get curr h, rhs.get curr h, cin⟩
    omega
  · simp
termination_by w - curr

private theorem overflow_size_le (aig : AIG α) (input : OverflowInput aig) :
    (mkOverflowBit aig input).aig.decls.size ≤ aig.decls.size + 6 * input.w := by
  simpa only [mkOverflowBit, Nat.sub_zero] using overflow_go_size_le aig _ _ 0 _

private theorem mkUlt_size_le {w : Nat} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (BVPred.mkUlt aig input).aig.decls.size ≤ aig.decls.size + 6 * w := by
  unfold BVPred.mkUlt AIG.mkNotCached
  dsimp only
  refine Nat.le_trans (overflow_size_le _ _) ?_
  rw [blastNot_size]
  exact Nat.le_refl _

/-- Unsigned comparison of existing bit-vectors uses at most `6*w` new
Boolean nodes, computing the order of the represented unsigned integers. -/
theorem mkUlt_correct_with_size {w : Nat} (aig : AIG α) (input : AIG.BinaryRefVec aig w)
    (assign : α → Bool) (x y : BitVec w)
    (hx : ∀ i (hi : i < w), ⟦aig, input.lhs.get i hi, assign⟧ = x.getLsbD i)
    (hy : ∀ i (hi : i < w), ⟦aig, input.rhs.get i hi, assign⟧ = y.getLsbD i) :
    let out := BVPred.mkUlt aig input
    out.aig.decls.size ≤ aig.decls.size + 6 * w ∧ ⟦out, assign⟧ = BitVec.ult x y :=
  ⟨mkUlt_size_le aig input, BVPred.mkUlt_denote_eq aig x y input assign hx hy⟩


private theorem mkBEqCached_size_le (aig : AIG α) (input : AIG.BinaryInput aig) :
    (aig.mkBEqCached input).aig.decls.size ≤ aig.decls.size + 3 := by
  unfold AIG.mkBEqCached
  dsimp only
  refine Nat.le_trans (mkGateCached_size_le _ _) (Nat.add_le_add_right ?_ 1)
  exact Nat.le_trans (mkGateCached_size_le _ _)
    (Nat.add_le_add_right (mkGateCached_size_le aig (input.invert false true)) 1)

private theorem eqZip_go_size_le {w : Nat} (aig : AIG α) (curr : Nat) (hc : curr ≤ w)
    (s : AIG.RefVec aig curr) (lhs rhs : AIG.RefVec aig w) :
    (AIG.RefVec.zip.go aig curr s hc lhs rhs AIG.mkBEqCached).aig.decls.size ≤
      aig.decls.size + 3 * (w - curr) := by
  unfold AIG.RefVec.zip.go
  dsimp only
  split
  · rename_i h
    refine Nat.le_trans (eqZip_go_size_le _ (curr + 1) _ _ _ _) ?_
    have hstep := mkBEqCached_size_le aig ⟨lhs.get curr h, rhs.get curr h⟩
    omega
  · simp
termination_by w - curr

private theorem eqZip_size_le {w : Nat} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (AIG.RefVec.zip aig input AIG.mkBEqCached).aig.decls.size ≤ aig.decls.size + 3 * w := by
  simpa only [AIG.RefVec.zip, Nat.sub_zero] using eqZip_go_size_le aig 0 _ _ _ _

private theorem andFold_go_size_le {w : Nat} (aig : AIG α) (acc : AIG.Ref aig)
    (curr : Nat) (input : AIG.RefVec aig w) :
    (AIG.RefVec.fold.go aig acc curr w input AIG.mkAndCached).aig.decls.size ≤
      aig.decls.size + (w - curr) := by
  unfold AIG.RefVec.fold.go
  dsimp only
  split
  · rename_i h
    refine Nat.le_trans (andFold_go_size_le _ _ (curr + 1) _) ?_
    have hstep := mkGateCached_size_le aig ⟨acc, input.get curr h⟩
    change (AIG.mkGateCached aig ⟨acc, input.get curr h⟩).aig.decls.size +
      (w - (curr + 1)) ≤ _
    omega
  · simp
termination_by w - curr

private theorem andFold_size_le {w : Nat} (aig : AIG α) (input : AIG.RefVec aig w) :
    (AIG.RefVec.fold aig input AIG.mkAndCached).aig.decls.size ≤ aig.decls.size + w := by
  simpa only [AIG.RefVec.fold, Nat.sub_zero] using andFold_go_size_le aig _ 0 _

/-- A word equality test adds at most four conjunction nodes per bit. -/
theorem mkEq_size_le {w : Nat} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (BVPred.mkEq aig input).aig.decls.size ≤ aig.decls.size + 4 * w := by
  unfold BVPred.mkEq
  dsimp only
  refine Nat.le_trans (andFold_size_le _ _) ?_
  have h := eqZip_size_le aig input
  omega

private theorem zeroExtend_go_size {w out : Nat} (aig : AIG α) (input : AIG.RefVec aig w)
    (curr : Nat) (hc : curr ≤ out) (s : AIG.RefVec aig curr) :
    (blastZeroExtend.go aig w input out curr hc s).aig.decls.size = aig.decls.size := by
  unfold blastZeroExtend.go
  dsimp only
  split
  · split <;> apply zeroExtend_go_size
  · rfl
termination_by out - curr

private theorem shiftConcat_size {w : Nat} (aig : AIG α)
    (input : blastUdiv.ShiftConcatInput aig w) :
    (blastUdiv.blastShiftConcat aig input).aig.decls.size = aig.decls.size := by
  unfold blastUdiv.blastShiftConcat blastZeroExtend
  apply zeroExtend_go_size

private theorem blastNeg_size_le {w : Nat} (aig : AIG α) (input : AIG.RefVec aig w) :
    (blastNeg aig input).aig.decls.size ≤ aig.decls.size + 12 * w := by
  unfold blastNeg
  dsimp only
  refine Nat.le_trans (blastAdd_size_le _ _) ?_
  rw [blastNot_size]
  exact Nat.le_refl _

private theorem blastSub_size_le {w : Nat} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (blastSub aig input).aig.decls.size ≤ aig.decls.size + 24 * w := by
  unfold blastSub
  dsimp only
  refine Nat.le_trans (blastAdd_size_le _ _) ?_
  have h := blastNeg_size_le aig input.rhs
  omega

/-- The difference circuit computes subtraction modulo `2^w` with at
most `24*w` new Boolean nodes. -/
theorem blastSub_correct_with_size {w : Nat} (aig : AIG α) (input : AIG.BinaryRefVec aig w)
    (assign : α → Bool) (x y : BitVec w)
    (hx : ∀ i (hi : i < w), ⟦aig, input.lhs.get i hi, assign⟧ = x.getLsbD i)
    (hy : ∀ i (hi : i < w), ⟦aig, input.rhs.get i hi, assign⟧ = y.getLsbD i) :
    let out := blastSub aig input
    out.aig.decls.size ≤ aig.decls.size + 24 * w ∧
      ∀ i (hi : i < w), ⟦out.aig, out.vec.get i hi, assign⟧ = (x - y).getLsbD i :=
  ⟨blastSub_size_le aig input, denote_blastSub aig x y assign input hx hy⟩

private theorem divSubtractShift_size_le {w : Nat} (aig : AIG α) (n d : AIG.RefVec aig w)
    (wn wr : Nat) (q r : AIG.RefVec aig w) :
    (blastUdiv.blastDivSubtractShift aig n d wn wr q r).aig.decls.size ≤
      aig.decls.size + 36 * w := by
  unfold blastUdiv.blastDivSubtractShift
  dsimp only
  calc
    _ ≤ _ + 3 * w := ite_size_le _ _
    _ ≤ (_ + 3 * w) + 3 * w := Nat.add_le_add_right (ite_size_le _ _) _
    _ ≤ ((_ + 6 * w) + 3 * w) + 3 * w :=
      Nat.add_le_add_right (Nat.add_le_add_right (mkUlt_size_le _ _) _) _
    _ ≤ (((_ + 24 * w) + 6 * w) + 3 * w) + 3 * w :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (blastSub_size_le _ _) _) _) _
    _ = _ := by rw [shiftConcat_size, shiftConcat_size, shiftConcat_size]; omega

private theorem blastUdiv_go_size_le {w : Nat} (aig : AIG α) (curr : Nat)
    (n d : AIG.RefVec aig w) (wn wr : Nat) (q r : AIG.RefVec aig w) :
    (blastUdiv.go aig curr n d wn wr q r).aig.decls.size ≤
      aig.decls.size + curr * (36 * w) := by
  induction curr generalizing aig wn wr with
  | zero => simp [blastUdiv.go]
  | succ curr ih =>
    unfold blastUdiv.go
    dsimp only
    refine Nat.le_trans (ih _ _ _ _ _ _ _) ?_
    have h := divSubtractShift_size_le aig n d wn wr q r
    rw [Nat.succ_mul curr (36 * w)]
    omega

private theorem blastUdiv_size_le {w : Nat} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (blastUdiv aig input).aig.decls.size ≤ aig.decls.size + w * (36 * w) + 7 * w := by
  unfold blastUdiv
  dsimp only
  calc
    _ ≤ _ + 3 * w := ite_size_le _ _
    _ ≤ (_ + w * (36 * w)) + 3 * w :=
      Nat.add_le_add_right (blastUdiv_go_size_le _ _ _ _ _ _ _ _) _
    _ ≤ ((aig.decls.size + 4 * w) + w * (36 * w)) + 3 * w :=
      Nat.add_le_add_right (Nat.add_le_add_right (mkEq_size_le _ _) _) _
    _ = _ := by omega

/-- Unsigned division adds at most `36*w^2 + 7*w` Boolean nodes. The
circuit computes the unsigned quotient, using zero when the divisor is
zero as in Lean's bit-vector division. -/
theorem blastUdiv_correct_with_size {w : Nat} (aig : AIG α) (input : AIG.BinaryRefVec aig w)
    (assign : α → Bool) (x y : BitVec w)
    (hx : ∀ i (hi : i < w), ⟦aig, input.lhs.get i hi, assign⟧ = x.getLsbD i)
    (hy : ∀ i (hi : i < w), ⟦aig, input.rhs.get i hi, assign⟧ = y.getLsbD i) :
    let out := blastUdiv aig input
    out.aig.decls.size ≤ aig.decls.size + w * (36 * w) + 7 * w ∧
      ∀ i (hi : i < w), ⟦out.aig, out.vec.get i hi, assign⟧ = (x / y).getLsbD i :=
  ⟨blastUdiv_size_le aig input, denote_blastUdiv aig x y assign input hx hy⟩

end MPUCircuit
