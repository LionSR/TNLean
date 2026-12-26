/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetMixingAngle
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Const
public import TNLean.MPS.MPU.Circuit.ControlledTargetBitArithmetic
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Eq
import Std.Tactic.BVDecide.Normalize.Canonicalize

/-!
# Boolean circuits for arctangent and Givens angles

Compose unsigned word operations by extending the same Boolean graph
and preserving existing references. Square-root bisection evaluates
one midpoint and then selects both next endpoints. Reciprocal range
reduction uses one shared unit-interval evaluation for both branches.
The sign of a real argument is carried by an unchanged sign reference.
Complex phase extraction selects a single ratio and uses the two signs
to choose the quadrant. Two rounded moduli and one more component
ratio give the mixing angle of a Givens step.

These are the angle circuits of Proposition `prop:controlled-approx`
of `docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Std.Internal.Sat
open scoped Std.Internal.Sat.AIG Matrix.Norms.L2Operator
open Std.Tactic.BVDecide (BVPred)
open Std.Tactic.BVDecide.BVExpr.bitblast

namespace MPUCircuit
namespace ArctanCircuit

variable {α : Type} [Hashable α] [DecidableEq α]

/-- A word of existing references with its bitwise interpretation. -/
structure Word (aig : AIG α) {w : ℕ} (value : (α → Bool) → BitVec w) where
  refs : AIG.RefVec aig w
  correct : ∀ assign i (hi : i < w), ⟦aig, refs.get i hi, assign⟧ = (value assign).getLsbD i

/-- Read an existing vector of references as an unsigned word. -/
def evalRefs {aig : AIG α} {w : ℕ} (refs : AIG.RefVec aig w) (a : α → Bool) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin w ↦ ⟦aig, refs.get i.val i.isLt, a⟧)).cast
    List.length_ofFn

/-- View any vector of Boolean references as a word. -/
def Word.ofRefs {aig : AIG α} {w : ℕ} (refs : AIG.RefVec aig w) : Word aig (evalRefs refs) :=
  ⟨refs, fun a i hi ↦ by
    simp only [evalRefs, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, dite_true, Option.getD_some]⟩

/-- Evaluating the references of a certified word gives the specified value. -/
theorem Word.evalRefs_eq {aig : AIG α} {w : ℕ} {v : (α → Bool) → BitVec w}
    (r : Word aig v) (a : α → Bool) : evalRefs r.refs a = v a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact ((Word.ofRefs r.refs).correct a i hi).symm.trans (r.correct a i hi)

/-- A reference with its Boolean interpretation. -/
structure Bit (aig : AIG α) (value : (α → Bool) → Bool) where
  ref : AIG.Ref aig
  correct : ∀ assign, ⟦aig, ref, assign⟧ = value assign

/-- An extension of a Boolean graph with a counted number of new nodes. -/
structure Built (aig : AIG α) (cost : ℕ) (Output : AIG α → Type) where
  graph : AIG α
  preserves : AIG.IsPrefix aig.decls graph.decls
  size_le : graph.decls.size ≤ aig.decls.size + cost
  output : Output graph

/-- Sequence two graph extensions and add their node budgets. -/
def Built.bind {aig : AIG α} {k l : ℕ} {R S : AIG α → Type}
    (first : Built aig k R)
    (next : ∀ {g}, AIG.IsPrefix aig.decls g.decls → R g → Built g l S) :
    Built aig (k + l) S :=
  let finish := next first.preserves first.output
  ⟨finish.graph, prefix_trans first.preserves finish.preserves,
    finish.size_le.trans (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right first.size_le _),
    finish.output⟩

/-- Change the outputs of a graph extension without adding nodes. -/
def Built.map {aig : AIG α} {k : ℕ} {R S : AIG α → Type}
    (first : Built aig k R) (f : ∀ {g}, AIG.IsPrefix aig.decls g.decls → R g → S g) :
    Built aig k S :=
  ⟨first.graph, first.preserves, first.size_le, f first.preserves first.output⟩

/-- Use a larger bound for the number of added nodes. -/
def Built.enlarge {aig : AIG α} {k l : ℕ} {R : AIG α → Type}
    (first : Built aig k R) (h : k ≤ l) : Built aig l R :=
  ⟨first.graph, first.preserves, first.size_le.trans (Nat.add_le_add_left h _), first.output⟩

/-- Carry a word through an extension of its graph. -/
def Word.cast {aig aig' : AIG α} {w : ℕ} {v : (α → Bool) → BitVec w}
    (r : Word aig v) (h : AIG.IsPrefix aig.decls aig'.decls) : Word aig' v where
  refs := r.refs.cast h.size_le
  correct := by
    intro assign i hi
    rw [AIG.RefVec.get_cast]
    exact (AIG.denote.eq_of_isPrefix ⟨aig, r.refs.get i hi⟩ aig' h).trans (r.correct assign i hi)

/-- Carry a Boolean reference through an extension of its graph. -/
def Bit.cast {aig aig' : AIG α} {v : (α → Bool) → Bool}
    (r : Bit aig v) (h : AIG.IsPrefix aig.decls aig'.decls) : Bit aig' v where
  ref := r.ref.cast h.size_le
  correct := fun assign ↦
    (AIG.denote.eq_of_isPrefix ⟨aig, r.ref⟩ aig' h).trans (r.correct assign)

/-- A constant word uses references to the graph’s existing constant node. -/
def constant (aig : AIG α) {w : ℕ} (c : BitVec w) : Word aig (fun _ ↦ c) :=
  ⟨blastConst aig c, denote_blastConst aig c⟩

variable {aig : AIG α} {w : ℕ} {x y : (α → Bool) → BitVec w}

/-- A word operation as a circuit, from a lawful implementation of that operation and a bound on its
cost. -/
def wordOp (f : {n : ℕ} → (g : AIG α) → AIG.BinaryRefVec g n → AIG.RefVecEntry α n)
    [AIG.LawfulVecOperator α AIG.BinaryRefVec f]
    (op : BitVec w → BitVec w → BitVec w) (cost : ℕ)
    (u : Word aig x) (v : Word aig y)
    (h : ∀ assign,
      let r := f aig ⟨u.refs, v.refs⟩
      r.aig.decls.size ≤ aig.decls.size + cost ∧
        ∀ i (hi : i < w), ⟦r.aig, r.vec.get i hi, assign⟧ = (op (x assign) (y assign)).getLsbD i) :
    Built aig cost (fun g ↦ Word g (fun assign ↦ op (x assign) (y assign))) :=
  let input : AIG.BinaryRefVec aig w := ⟨u.refs, v.refs⟩
  let r := f aig input
  ⟨r.aig, AIG.LawfulVecOperator.isPrefix_aig (f := f) aig input, (h (fun _ ↦ false)).1,
    ⟨r.vec, fun assign ↦ (h assign).2⟩⟩

/-- Add two words modulo their word modulus using at most `12 * w` new nodes. -/
def add (u : Word aig x) (v : Word aig y) :
    Built aig (12 * w) (fun g ↦ Word g (fun a ↦ x a + y a)) :=
  wordOp blastAdd (· + ·) _ u v fun a ↦
    blastAdd_correct_with_size aig ⟨u.refs, v.refs⟩ a _ _ (u.correct a) (v.correct a)

/-- Subtract two words modulo their word modulus using at most `24 * w` new nodes. -/
def sub (u : Word aig x) (v : Word aig y) :
    Built aig (24 * w) (fun g ↦ Word g (fun a ↦ x a - y a)) :=
  wordOp blastSub (· - ·) _ u v fun a ↦
    blastSub_correct_with_size aig ⟨u.refs, v.refs⟩ a _ _ (u.correct a) (v.correct a)

/-- Multiply words modulo their word modulus using a quadratic node budget. -/
def mul (u : Word aig x) (v : Word aig y) :
    Built aig (3 * w + w * (15 * w)) (fun g ↦ Word g (fun a ↦ x a * y a)) :=
  wordOp blastMul (· * ·) _ u v fun a ↦ by
    simpa only [Nat.add_assoc] using
      blastMul_correct_with_size aig ⟨u.refs, v.refs⟩ a _ _ (u.correct a) (v.correct a)

/-- Divide unsigned words with a quadratic bound on the number of added nodes. -/
def div (u : Word aig x) (v : Word aig y) :
    Built aig (w * (36 * w) + 7 * w) (fun g ↦ Word g (fun a ↦ x a / y a)) :=
  wordOp blastUdiv (· / ·) _ u v fun a ↦ by
    simpa only [Nat.add_assoc] using
      blastUdiv_correct_with_size aig ⟨u.refs, v.refs⟩ a _ _ (u.correct a) (v.correct a)

/-- Compare two unsigned words using at most six new nodes per bit. -/
def ult (u : Word aig x) (v : Word aig y) :
    Built aig (6 * w) (fun g ↦ Bit g (fun a ↦ (x a).ult (y a))) :=
  let input : AIG.BinaryRefVec aig w := ⟨u.refs, v.refs⟩
  let r := BVPred.mkUlt aig input
  let h (a : α → Bool) := mkUlt_correct_with_size aig input a _ _ (u.correct a) (v.correct a)
  ⟨r.aig, AIG.LawfulOperator.isPrefix_aig (f := BVPred.mkUlt) aig input,
    (h (fun _ ↦ false)).1, ⟨r.ref, fun a ↦ (h a).2⟩⟩

/-- Compare two words for equality with a linear bound on new nodes. -/
def eqBit (u : Word aig x) (v : Word aig y) :
    Built aig (4 * w) (fun g ↦ Bit g (fun a ↦ x a == y a)) :=
  let input : AIG.BinaryRefVec aig w := ⟨u.refs, v.refs⟩
  let r := BVPred.mkEq aig input
  ⟨r.aig, AIG.LawfulOperator.isPrefix_aig (f := BVPred.mkEq) aig input,
    mkEq_size_le aig input, ⟨r.ref, fun a ↦
      BVPred.mkEq_denote_eq aig input a _ _ (u.correct a) (v.correct a)⟩⟩

/-- Select one of two words with at most three new conjunction nodes per bit. -/
def select {d : (α → Bool) → Bool} (flag : Bit aig d) (u : Word aig x) (v : Word aig y) :
    Built aig (3 * w) (fun g ↦ Word g (fun a ↦ if d a then x a else y a)) :=
  let input : AIG.RefVec.IfInput aig w := ⟨flag.ref, u.refs, v.refs⟩
  let r := AIG.RefVec.ite aig input
  ⟨r.aig, AIG.LawfulVecOperator.isPrefix_aig (f := AIG.RefVec.ite) aig input,
    ite_size_le aig input, ⟨r.vec, by
      intro a i hi
      rw [AIG.RefVec.denote_ite]
      change (if ⟦aig, flag.ref, a⟧ then ⟦aig, u.refs.get i hi, a⟧
        else ⟦aig, v.refs.get i hi, a⟧) = _
      rw [flag.correct, u.correct, v.correct]
      split <;> rfl⟩⟩

/-- One bisection step of the square root of `q` on words: the midpoint of the interval replaces the
upper end if its square exceeds `q`, and the lower end otherwise. -/
def sqrtStep {q lo hi : (α → Bool) → BitVec w}
    (target : Word aig q) (lower : Word aig lo) (upper : Word aig hi) :
    let mid a := lo a + (hi a - lo a) / 2
    let test a := (q a).ult (mid a * mid a)
    Built aig (51 * w ^ 2 + 58 * w) (fun g ↦
      Word g (fun a ↦ if test a then lo a else mid a) ×
      Word g (fun a ↦ if test a then mid a else hi a)) :=
  ((sub upper lower).bind fun hd δ ↦
    (div δ (constant _ 2)).bind fun hh half ↦
      let h := prefix_trans hd hh
      (add (lower.cast h) half).bind fun hm mid ↦
        let h := prefix_trans h hm
        (mul mid mid).bind fun hs square ↦
          let h := prefix_trans h hs
          (ult (target.cast h) square).bind fun ht test ↦
            let h := prefix_trans h ht
            let mid := mid.cast (prefix_trans hs ht)
            (select test (lower.cast h) mid).bind fun hl low ↦
              (select (test.cast hl) (mid.cast hl) (upper.cast (prefix_trans h hl))).map
                fun hu high ↦ (low.cast hu, high)).enlarge (by ring_nf; omega)

private theorem sqrtBisectWord_succ_select (q lo hi : BitVec w) (steps : ℕ) :
    let mid := lo + (hi - lo) / 2
    let test := q.ult (mid * mid)
    sqrtBisectWord q (steps + 1) lo hi =
      sqrtBisectWord q steps (if test then lo else mid) (if test then mid else hi) := by
  dsimp only
  rw [sqrtBisectWord]
  simp only [BitVec.ult_eq_decide_lt, decide_eq_true_eq]
  let mid : BitVec w := lo + (hi - lo) / 2
  change (if mid * mid ≤ q then sqrtBisectWord q steps mid hi
    else sqrtBisectWord q steps lo mid) =
    sqrtBisectWord q steps (if q < mid * mid then lo else mid)
      (if q < mid * mid then mid else hi)
  by_cases h : q < mid * mid
  · have hn : ¬mid * mid ≤ q :=
      fun hp ↦ (Nat.not_le_of_lt (BitVec.lt_def.mp h)) (BitVec.le_def.mp hp)
    rw [ite_eq_right hn, ite_eq_left h, ite_eq_left h]
  · have hp : mid * mid ≤ q :=
      BitVec.le_def.mpr (Nat.le_of_not_gt fun he ↦ h (BitVec.lt_def.mpr he))
    rw [ite_eq_left hp, ite_eq_right h, ite_eq_right h]

/-- Boolean compilation of the unsigned word square-root recurrence.
Each step computes the midpoint and squared midpoint once and selects
the next pair of endpoints with two word multiplexers. -/
def sqrtBisect {w : ℕ} (steps : ℕ) {aig : AIG α} {q lo hi : (α → Bool) → BitVec w}
    (target : Word aig q) (lower : Word aig lo) (upper : Word aig hi) :
    Built aig (steps * (51 * w ^ 2 + 58 * w))
      (fun g ↦ Word g (fun a ↦ sqrtBisectWord (q a) steps (lo a) (hi a))) :=
  match steps with
  | 0 => ⟨aig, AIG.IsPrefix.rfl, by simp, lower⟩
  | steps + 1 =>
    ((sqrtStep target lower upper).bind fun h endpoints ↦
      (sqrtBisect steps (target.cast h) endpoints.1 endpoints.2).map
        (S := fun g ↦ Word g (fun a ↦ sqrtBisectWord (q a) (steps + 1) (lo a) (hi a)))
        fun _ res ↦ ⟨res.refs, fun a i hi ↦ by
          rw [sqrtBisectWord_succ_select]
          exact res.correct a i hi⟩).enlarge (by ring_nf; omega)

/-- The Horner evaluation of the arctangent polynomial with `n` steps as a circuit. -/
def horner (m : Word aig x) (S : BitVec w) (n : ℕ) :
    Built aig (n * (51 * w ^ 2 + 34 * w))
      (fun g ↦ Word g (fun a ↦ arctanHornerWord S (x a) 0 n)) :=
  let out := blastArctanHorner aig m.refs S 0 n
  let h (a : α → Bool) := blastArctanHorner_correct_with_size aig m.refs S (x a) a
    (m.correct a) 0 n
  ⟨out.val.aig, out.property, (h (fun _ ↦ false)).1, ⟨out.val.vec, fun a ↦ (h a).2⟩⟩

/-- Boolean compilation of the complete fixed-width arctangent on the
nonnegative unit interval. The fixed number of bisections and Horner
updates is independent of the bit values. -/
def arctanUnit (input : Word aig x) (f n : ℕ) :
    Built aig ((f + 1) * (51 * w ^ 2 + 58 * w) + n * (51 * w ^ 2 + 34 * w) +
      (183 * w ^ 2 + 60 * w))
      (fun g ↦ Word g (fun a ↦ arctanUnitWord f n (x a))) :=
  let S := BitVec.ofNat w (2 ^ f)
  let hi := BitVec.ofNat w (2 ^ (f + 1))
  ((mul input input).bind fun ha square ↦
    (add (constant _ (S * S)) square).bind fun hq q ↦
      (sqrtBisect (f + 1) q (constant _ 0) (constant _ hi)).bind fun hb root ↦
        (add (constant _ S) root).bind fun hd denominator ↦
          let h := prefix_trans ha (prefix_trans hq (prefix_trans hb hd))
          (mul (constant _ S) (input.cast h)).bind fun hc numerator ↦
            (div numerator (denominator.cast hc)).bind fun _ r ↦
              (mul r r).bind fun hm rSquared ↦
                (div rSquared (constant _ S)).bind fun hM m ↦
                  (horner m S n).bind fun hy y ↦
                    let r := r.cast (prefix_trans hm (prefix_trans hM hy))
                    (mul (constant _ 2) r).bind fun hr twiceR ↦
                      (mul twiceR (y.cast hr)).bind fun _ product ↦
                        div product (constant _ S)).enlarge (by ring_nf; omega)

/-- Boolean arctangent on all nonnegative input words. The comparison
selects the argument for the shared unit-interval circuit and then
selects the output, adding a fixed number of word operations. -/
def arctanNonneg (input : Word aig x) (f n : ℕ) (halfPi : BitVec w) :
    Built aig ((f + 1) * (51 * w ^ 2 + 58 * w) + n * (51 * w ^ 2 + 34 * w) +
      (219 * w ^ 2 + 103 * w))
      (fun g ↦ Word g (fun a ↦ arctanNonnegWord f n halfPi (x a))) :=
  let S := BitVec.ofNat w (2 ^ f)
  ((ult (constant _ S) input).bind fun hc above ↦
    let input := input.cast hc
    (div (constant _ (S * S)) input).bind fun hr reciprocal ↦
      let above := above.cast hr
      (select above reciprocal (input.cast hr)).bind fun hx chosen ↦
        (arctanUnit chosen f n).bind fun hy angle ↦
          (sub (constant _ halfPi) angle).bind fun hz complement ↦
            select (above.cast (prefix_trans hx (prefix_trans hy hz))) complement
              (angle.cast hz)).enlarge (by ring_nf; omega)

/-- A counted Boolean circuit approximates arctangent on real arguments
in sign-magnitude form.
The sign reference is preserved and can be used to interpret the output
without adding any Boolean nodes. -/
theorem arctanSigned_correct_with_size (p : ℕ)
    (input : AIG.RefVec aig (2 * p + 13)) (negative : AIG.Ref aig) :
    let w := 2 * p + 13
    let scale : ℕ := 2 ^ (p + 5)
    let halfPi := BitVec.ofNat w (arctanHalfPiNat scale)
    let out := arctanNonneg (Word.ofRefs input) (p + 5) (p + 1) halfPi
    out.graph.decls.size ≤ aig.decls.size +
      ((p + 6) * (51 * w ^ 2 + 58 * w) + (p + 1) * (51 * w ^ 2 + 34 * w) +
        (219 * w ^ 2 + 103 * w)) ∧
      ∀ a : α → Bool,
        let sign := ⟦aig, negative, a⟧
        let x := ((evalRefs input a).toNat : ℝ) / scale
        ⟦out.graph, negative.cast out.preserves.size_le, a⟧ = sign ∧
        ∃ v : BitVec w,
          (∀ i (hi : i < w), ⟦out.graph, out.output.refs.get i hi, a⟧ = v.getLsbD i) ∧
          let y := (v.toNat : ℝ) / scale
          ‖(if sign then -y else y) - Real.arctan (if sign then -x else x)‖ ≤ (1 / 2 : ℝ) ^ p := by
  intro w scale halfPi out
  refine ⟨out.size_le, fun a ↦ ⟨AIG.denote.eq_of_isPrefix ⟨aig, negative⟩ out.graph
    out.preserves, arctanNonnegWord (p + 5) (p + 1) halfPi (evalRefs input a),
    out.output.correct a, norm_arctanSignedWord_sub_le p (evalRefs input a) ⟦aig, negative, a⟧⟩⟩

/-- Boolean compilation of the quadrant reduction. Both magnitude
orders share a single unit-interval arctangent evaluation. -/
def componentPhase (real : Word aig x) (imag : Word aig y) (f n : ℕ) (halfPi : BitVec w)
    {negative : (α → Bool) → Bool} (negRe : Bit aig negative) :
    Built aig ((f + 1) * (51 * w ^ 2 + 58 * w) + n * (51 * w ^ 2 + 34 * w) +
      (234 * w ^ 2 + 136 * w))
      (fun g ↦ Word g (fun a ↦ componentPhaseAngleWord f n halfPi (x a) (y a) (negative a))) :=
  let S := BitVec.ofNat w (2 ^ f)
  ((ult real imag).bind fun hc swap ↦
    let real := real.cast hc
    let imag := imag.cast hc
    (select swap real imag).bind fun hs small ↦
      let swap := swap.cast hs
      (select swap (imag.cast hs) (real.cast hs)).bind fun hl large ↦
        (mul (constant _ S) (small.cast hl)).bind fun hn numerator ↦
          (div numerator (large.cast hn)).bind fun hr ratio ↦
            (arctanUnit ratio f n).bind fun ha angle ↦
              (sub (constant _ halfPi) angle).bind fun hq reflected ↦
                let hangle := prefix_trans hl
                  (prefix_trans hn (prefix_trans hr (prefix_trans ha hq)))
                (select (swap.cast hangle) reflected (angle.cast hq)).bind fun hb quadrant ↦
                  (sub (constant _ (halfPi + halfPi)) quadrant).bind fun hf final ↦
                    let h := prefix_trans hc
                      (prefix_trans hs (prefix_trans hangle (prefix_trans hb hf)))
                    select (negRe.cast h) final (quadrant.cast hf)).enlarge (by ring_nf; omega)

/-- A counted Boolean circuit computes the signed phase angle from
the two component magnitudes and signs. At magnitude width `2p+15`
and scale `2^(p+6)`, when the magnitude of each component is at
most four, its output phase has chord error at most `2⁻ᵖ`. -/
theorem componentPhase_correct_with_size (p : ℕ)
    (real imag : AIG.RefVec aig (2 * p + 15)) (negRe negIm : AIG.Ref aig) :
    let w := 2 * p + 15
    let scale : ℕ := 2 ^ (p + 6)
    let halfPi := BitVec.ofNat w (arctanHalfPiNat scale)
    let realSign : Bit aig (fun a ↦ ⟦aig, negRe, a⟧) := ⟨negRe, fun _ ↦ rfl⟩
    let out := componentPhase (Word.ofRefs real) (Word.ofRefs imag) (p + 6) (p + 1) halfPi realSign
    out.graph.decls.size ≤ aig.decls.size +
      ((p + 7) * (51 * w ^ 2 + 58 * w) + (p + 1) * (51 * w ^ 2 + 34 * w) +
        (234 * w ^ 2 + 136 * w)) ∧
      ∀ a : α → Bool,
        let x := evalRefs real a
        let y := evalRefs imag a
        let sign := ⟦aig, negIm, a⟧
        let z := signedComponents ((x.toNat : ℝ) / scale) ((y.toNat : ℝ) / scale)
          ⟦aig, negRe, a⟧ sign
        ⟦out.graph, negIm.cast out.preserves.size_le, a⟧ = sign ∧
        ∃ v : BitVec w,
          (∀ i (hi : i < w), ⟦out.graph, out.output.refs.get i hi, a⟧ = v.getLsbD i) ∧
          (max x.toNat y.toNat ≤ 4 * scale → 0 < x.toNat + y.toNat →
            let t := (v.toNat : ℝ) / scale
            ‖phaseOfAngle (if sign then -t else t) - phaseOfAngle z.arg‖ ≤ (1 / 2 : ℝ) ^ p) := by
  intro w scale halfPi realSign out
  refine ⟨out.size_le, fun a ↦ ?_⟩
  intro x y sign z
  exact ⟨AIG.denote.eq_of_isPrefix ⟨aig, negIm⟩ out.graph out.preserves,
    componentPhaseAngleWord (p + 6) (p + 1) halfPi x y ⟦aig, negRe, a⟧,
    out.output.correct a, fun hm hn ↦
      norm_phaseOfAngle_componentPhaseAngleWord_sub_le p x y hm hn ⟦aig, negRe, a⟧ sign⟩

/-- The modulus of a complex fixed-point word as a circuit: the square root of the sum of squares,
by bisection. -/
def modulus (real : Word aig x) (imag : Word aig y) (f : ℕ) :
    Built aig ((f + 2) * (51 * w ^ 2 + 58 * w) + 30 * w ^ 2 + 18 * w)
      (fun g ↦ Word g (fun a ↦ complexModulusWord f (x a) (y a))) :=
  let upper := BitVec.ofNat w (2 ^ (f + 1) + 1)
  ((mul real real).bind fun hr reSquared ↦
    let imag := imag.cast hr
    (mul imag imag).bind fun hi imSquared ↦
      (add (reSquared.cast hi) imSquared).bind fun _ sum ↦
        sqrtBisect (f + 2) sum (constant _ 0) (constant _ upper)).enlarge (by ring_nf; omega)

/-- Compile the two word moduli and the first-quadrant mixing angle. -/
def mixingAngle {ar ai br bi : (α → Bool) → BitVec w}
    (aReal : Word aig ar) (aImag : Word aig ai) (bReal : Word aig br) (bImag : Word aig bi)
    (f n : ℕ) (halfPi : BitVec w) :
    Built aig ((3 * f + 5) * (51 * w ^ 2 + 58 * w) + n * (51 * w ^ 2 + 34 * w) +
      (294 * w ^ 2 + 172 * w))
      (fun g ↦ Word g (fun a ↦ mixingAngleWord f n halfPi (ar a) (ai a) (br a) (bi a))) :=
  ((modulus aReal aImag f).bind fun ha ma ↦
    (modulus (bReal.cast ha) (bImag.cast ha) f).bind fun hb mb ↦
      componentPhase (ma.cast hb) mb f n halfPi
        (⟨AIG.mkConstCached _ false, fun _ ↦ AIG.denote_mkConstCached⟩ :
          Bit _ (fun _ ↦ false))).enlarge (by ring_nf; omega)

/-- A shared graph for the two phase angles and the mixing angle.
It keeps the input sign references available for the output phases. -/
def givensAngles {ar ai br bi : (α → Bool) → BitVec w} {nar nbr : (α → Bool) → Bool}
    (aReal : Word aig ar) (aImag : Word aig ai) (bReal : Word aig br) (bImag : Word aig bi)
    (aSign : Bit aig nar) (bSign : Bit aig nbr) (f n : ℕ) (halfPi : BitVec w) :
    Built aig ((5 * f + 7) * (51 * w ^ 2 + 58 * w) + 3 * n * (51 * w ^ 2 + 34 * w) +
      (762 * w ^ 2 + 444 * w))
      (fun g ↦ Word g (fun a ↦ componentPhaseAngleWord f n halfPi (ar a) (ai a) (nar a)) ×
        Word g (fun a ↦ componentPhaseAngleWord f n halfPi (br a) (bi a) (nbr a)) ×
        Word g (fun a ↦ mixingAngleWord f n halfPi (ar a) (ai a) (br a) (bi a))) :=
  ((componentPhase aReal aImag f n halfPi aSign).bind fun ha phaseA ↦
    (componentPhase (bReal.cast ha) (bImag.cast ha) f n halfPi (bSign.cast ha)).bind
      fun hb phaseB ↦
        let h := prefix_trans ha hb
        (mixingAngle (aReal.cast h) (aImag.cast h) (bReal.cast h) (bImag.cast h) f n halfPi).map
          fun ht theta ↦ (phaseA.cast (prefix_trans hb ht), phaseB.cast ht, theta)).enlarge
    (by ring_nf; omega)

/-- The counted Boolean calculation of all three Givens angles, with
operator-norm error for the exactly unitary matrix decoded from them. -/
theorem givensAngles_correct_with_size (p : ℕ) (ar ai br bi : AIG.RefVec aig (2 * p + 15))
    (nar nai nbr nbi : AIG.Ref aig) (s : ℝ) (hs : 0 < s) :
    let w := 2 * p + 15
    let scale : ℕ := 2 ^ (p + 6)
    let halfPi := BitVec.ofNat w (arctanHalfPiNat scale)
    let aSign : Bit aig (fun a ↦ ⟦aig, nar, a⟧) := ⟨nar, fun _ ↦ rfl⟩
    let bSign : Bit aig (fun a ↦ ⟦aig, nbr, a⟧) := ⟨nbr, fun _ ↦ rfl⟩
    let out := givensAngles (Word.ofRefs ar) (Word.ofRefs ai) (Word.ofRefs br) (Word.ofRefs bi)
      aSign bSign (p + 6) (p + 1) halfPi
    out.graph.decls.size ≤ aig.decls.size +
      ((5 * (p + 6) + 7) * (51 * w ^ 2 + 58 * w) + 3 * (p + 1) * (51 * w ^ 2 + 34 * w) +
        (762 * w ^ 2 + 444 * w)) ∧
      ∀ a : α → Bool,
        let u := signedComponents (((evalRefs ar a).toNat : ℝ) / scale)
          (((evalRefs ai a).toNat : ℝ) / scale) ⟦aig, nar, a⟧ ⟦aig, nai, a⟧
        let v := signedComponents (((evalRefs br a).toNat : ℝ) / scale)
          (((evalRefs bi a).toNat : ℝ) / scale) ⟦aig, nbr, a⟧ ⟦aig, nbi, a⟧
        ⟦out.graph, nai.cast out.preserves.size_le, a⟧ = ⟦aig, nai, a⟧ ∧
        ⟦out.graph, nbi.cast out.preserves.size_le, a⟧ = ⟦aig, nbi, a⟧ ∧
        ∃ α β θ : BitVec w,
          (∀ i (hi : i < w), ⟦out.graph, out.output.1.refs.get i hi, a⟧ = α.getLsbD i) ∧
          (∀ i (hi : i < w), ⟦out.graph, out.output.2.1.refs.get i hi, a⟧ = β.getLsbD i) ∧
          (∀ i (hi : i < w), ⟦out.graph, out.output.2.2.refs.get i hi, a⟧ = θ.getLsbD i) ∧
          let α' := (α.toNat : ℝ) / scale
          let β' := (β.toNat : ℝ) / scale
          let θ' := (θ.toNat : ℝ) / scale
          let U := givensEuler (if ⟦aig, nai, a⟧ then -α' else α')
            (if ⟦aig, nbi, a⟧ then -β' else β') θ'
          U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
            (s ≤ ‖u‖ → ‖u‖ ≤ 2 → ‖v‖ ≤ 2 → (scale : ℝ)⁻¹ ≤ s / 2 →
              ‖U - givensPair u v‖ ≤
                4 * (1 / 2 : ℝ) ^ p + 2 * ((1 / s + 4 / s ^ 2) * (scale : ℝ)⁻¹)) := by
  intro w scale halfPi aSign bSign out
  refine ⟨out.size_le, fun a ↦ ?_⟩
  intro u v
  refine ⟨AIG.denote.eq_of_isPrefix ⟨aig, nai⟩ out.graph out.preserves,
    AIG.denote.eq_of_isPrefix ⟨aig, nbi⟩ out.graph out.preserves, ?_⟩
  exact ⟨componentPhaseAngleWord (p + 6) (p + 1) halfPi (evalRefs ar a) (evalRefs ai a)
      ⟦aig, nar, a⟧,
    componentPhaseAngleWord (p + 6) (p + 1) halfPi (evalRefs br a) (evalRefs bi a) ⟦aig, nbr, a⟧,
    mixingAngleWord (p + 6) (p + 1) halfPi (evalRefs ar a) (evalRefs ai a)
      (evalRefs br a) (evalRefs bi a),
    out.output.1.correct a, out.output.2.1.correct a, out.output.2.2.correct a,
    givensEuler_mem_unitaryGroup _ _ _,
    norm_givensEuler_of_words_sub_le p (evalRefs ar a) (evalRefs ai a)
      (evalRefs br a) (evalRefs bi a)
      ⟦aig, nar, a⟧ ⟦aig, nai, a⟧ ⟦aig, nbr, a⟧ ⟦aig, nbi, a⟧ s hs⟩

end ArctanCircuit
end MPUCircuit
