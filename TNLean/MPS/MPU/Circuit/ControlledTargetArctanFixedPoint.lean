/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetArctan
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.Mul
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.Udiv
import TNLean.MPS.MPU.Circuit.ControlledTargetFixedPoint
import TNLean.MPS.MPU.Circuit.ControlledTargetBitArithmetic
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Const
import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Fixed-point Horner evaluation for arctangent

The reduced arctangent polynomial is evaluated by an unsigned recurrence.
Both the coefficients and the products are rounded downward. Their
rounding errors enter with opposite signs in the subtraction, giving a
one-unit local error. The reduced multiplier has magnitude at most one
quarter, so the error bound is independent of the number of terms.

The word computation is implemented by an and-inverter graph built
from the verified multiplication, division and subtraction circuits.
This provides the polynomial-evaluation step in Proposition
`prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

namespace MPUCircuit

/-- Fixed-point Horner evaluation with integer scale `S` and the
multiplier represented by `m`. The coefficient and product each
use unsigned integer division. -/
def arctanHornerNat (S m k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => S / (2 * k + 1) - m * arctanHornerNat S m (k + 1) n / S

/-- All the integer Horner accumulators are bounded by their coefficient. -/
theorem arctanHornerNat_le (S m k n : ℕ) :
    arctanHornerNat S m k n ≤ S / (2 * k + 1) := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact Nat.sub_le _ _

private theorem arctanHornerNat_subtrahend_le {S m : ℕ} (hm : m ≤ S) (k n : ℕ) :
    m * arctanHornerNat S m (k + 1) n / S ≤ S / (2 * k + 1) := by
  calc
    _ ≤ arctanHornerNat S m (k + 1) n :=
      Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hm)
    _ ≤ S / (2 * (k + 1) + 1) := arctanHornerNat_le S m (k + 1) n
    _ ≤ S / (2 * k + 1) := Nat.div_le_div_left (by omega) (by omega)

private theorem norm_arctanHornerNat_step_le {S m : ℕ} (hS : 0 < S) (hm : m ≤ S)
    (k n : ℕ) :
    ‖(arctanHornerNat S m k (n + 1) : ℝ) / S -
      (1 / (↑(2 * k + 1) : ℝ) -
        ((m : ℝ) / S) * ((arctanHornerNat S m (k + 1) n : ℝ) / S))‖ ≤ (S : ℝ)⁻¹ := by
  let y := arctanHornerNat S m (k + 1) n
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hc := scaled_nat_div_error S (2 * k + 1) S (by omega) hs
  have hp := scaled_nat_div_error (m * y) S S hS hs
  rw [sub_div] at hc hp
  have hc' : (S : ℝ) / (↑(2 * k + 1) : ℝ) / S = 1 / (↑(2 * k + 1) : ℝ) := by
    field_simp
  have hp' : ((↑(m * y) : ℝ) / S) / S = ((m : ℝ) / S) * ((y : ℝ) / S) := by
    push_cast
    ring
  rw [hc'] at hc
  rw [hp'] at hp
  rw [arctanHornerNat, Nat.cast_sub (arctanHornerNat_subtrahend_le hm k n), sub_div,
    Real.norm_eq_abs, abs_le]
  change _ ≤ (↑(S / (2 * k + 1)) : ℝ) / S - (↑(m * y / S) : ℝ) / S -
    (1 / (↑(2 * k + 1) : ℝ) - ((m : ℝ) / S) * ((y : ℝ) / S)) ∧ _ ≤ _
  constructor <;> linarith [hc.1, hc.2, hp.1, hp.2]

/-- At scale `S` each rounded Horner step contributes at most one unit
in the last place. Errors contract by at most one quarter at each step.
The multiplier may itself have been rounded. -/
theorem norm_arctanHornerNat_sub_le {S m : ℕ} (hS : 0 < S) (hm : 4 * m ≤ S)
    {t v : ℝ} (ht : ‖t‖ ≤ 1 / 4) (hv : ‖(m : ℝ) / S - t‖ ≤ v) (k n : ℕ) :
    ‖(arctanHornerNat S m k n : ℝ) / S - arctanHorner t k n‖ ≤
      (4 / 3) * ((S : ℝ)⁻¹ + (4 / 3) * v) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  let b := (m : ℝ) / S
  let E := (4 / 3) * ((S : ℝ)⁻¹ + (4 / 3) * v)
  have hv0 := (norm_nonneg _).trans hv
  have hb : ‖b‖ ≤ 1 / 4 := by
    rw [Real.norm_of_nonneg (by dsimp [b]; positivity)]
    change (m : ℝ) / S ≤ _
    rw [div_le_iff₀ hs]
    have hm' : (4 : ℝ) * m ≤ S := by exact_mod_cast hm
    linarith
  induction n generalizing k with
  | zero => simp only [arctanHornerNat, arctanHorner, Nat.cast_zero, zero_div, sub_self, norm_zero]
            positivity
  | succ n ih =>
    let Y := (arctanHornerNat S m (k + 1) n : ℝ) / S
    let H := arctanHorner t (k + 1) n
    let a : ℝ := 1 / (↑(2 * k + 1) : ℝ)
    have hsplit :
        (arctanHornerNat S m k (n + 1) : ℝ) / S - arctanHorner t k (n + 1) =
          ((arctanHornerNat S m k (n + 1) : ℝ) / S - (a - b * Y)) +
            (-b * (Y - H) + (t - b) * H) := by
      conv_lhs => rw [arctanHorner]
      change _ - (a - t * H) = _
      ring
    have hrec : ‖Y - H‖ ≤ E := ih (k + 1)
    have htail : ‖H‖ ≤ 4 / 3 := norm_arctanHorner_le t ht (k + 1) n
    have hround := norm_arctanHornerNat_step_le hS (show m ≤ S by omega) k n
    rw [hsplit]
    calc
      _ ≤ (S : ℝ)⁻¹ + (‖-b * (Y - H)‖ + ‖(t - b) * H‖) :=
        (norm_add_le _ _).trans (add_le_add hround (norm_add_le _ _))
      _ ≤ (S : ℝ)⁻¹ + ((1 / 4) * E + v * (4 / 3)) := by
        rw [norm_mul, norm_mul, norm_neg, norm_sub_rev t b]
        exact add_le_add le_rfl (add_le_add (mul_le_mul hb hrec (norm_nonneg _) (by norm_num))
          (mul_le_mul hv htail (norm_nonneg _) hv0))
      _ = _ := by dsimp [E]; ring

/-- Unsigned word implementation of the Horner accumulator at fixed width.
The coefficient denominators are constants of the circuit. -/
def arctanHornerWord {w : ℕ} (S m : BitVec w) (k : ℕ) : ℕ → BitVec w
  | 0 => 0
  | n + 1 => S / BitVec.ofNat w (2 * k + 1) - m * arctanHornerWord S m (k + 1) n / S

/-- The fixed-width evaluation agrees with its integer specification.
All products fit when the square of the scale fits, and all subtractions
are nonnegative. -/
theorem toNat_arctanHornerWord {w S m k n : ℕ} (hm : m ≤ S)
    (hS : S < 2 ^ w) (hprod : S * S < 2 ^ w) (hden : 2 * (k + n) + 1 < 2 ^ w) :
    (arctanHornerWord (BitVec.ofNat w S) (BitVec.ofNat w m) k n).toNat =
      arctanHornerNat S m k n := by
  have hm' := hm.trans_lt hS
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have hden' : 2 * k + 1 < 2 ^ w := by omega
    have hrec := ih (k := k + 1) (by omega)
    have hacc : arctanHornerNat S m (k + 1) n ≤ S :=
      (arctanHornerNat_le S m (k + 1) n).trans (Nat.div_le_self _ _)
    have hp : m * arctanHornerNat S m (k + 1) n < 2 ^ w :=
      (Nat.mul_le_mul hm hacc).trans_lt hprod
    rw [arctanHornerWord, arctanHornerNat, BitVec.toNat_sub_of_le]
    · simp only [BitVec.toNat_udiv, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS,
        Nat.mod_eq_of_lt hm', Nat.mod_eq_of_lt hden', hrec, Nat.mod_eq_of_lt hp]
    · apply BitVec.le_def.mpr
      simp only [BitVec.toNat_udiv, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS,
        Nat.mod_eq_of_lt hm', Nat.mod_eq_of_lt hden', hrec, Nat.mod_eq_of_lt hp]
      exact arctanHornerNat_subtrahend_le hm k n


section BooleanCircuit

open Std.Internal.Sat
open scoped Std.Internal.Sat.AIG
open Std.Tactic.BVDecide.BVExpr.bitblast

variable {α : Type} [Hashable α] [DecidableEq α]

omit [Hashable α] [DecidableEq α] in
theorem prefix_trans {a b c : Array (AIG.Decl α)}
    (hab : AIG.IsPrefix a b) (hbc : AIG.IsPrefix b c) : AIG.IsPrefix a c :=
  ⟨hab.size_le.trans hbc.size_le,
    fun j hj ↦ (hbc.idx_eq j (hj.trans_le hab.size_le)).trans (hab.idx_eq j hj)⟩

private theorem denote_cast_vec {aig aig' : AIG α} {w : ℕ} (h : AIG.IsPrefix aig.decls aig'.decls)
    (v : AIG.RefVec aig w) (assign : α → Bool) (i : ℕ) (hi : i < w) :
    ⟦aig', (v.cast h.size_le).get i hi, assign⟧ = ⟦aig, v.get i hi, assign⟧ := by
  rw [AIG.RefVec.get_cast]
  exact AIG.denote.eq_of_isPrefix ⟨aig, v.get i hi⟩ aig' h

/-- One step of the fixed-point Horner scheme on words: multiply by `m`, divide by `S`, and subtract
from `c`. -/
def blastHornerStep {w : ℕ} (aig : AIG α) (m y : AIG.RefVec aig w)
    (S c : BitVec w) : {out : AIG.RefVecEntry α w // AIG.IsPrefix aig.decls out.aig.decls} :=
  let xy : AIG.BinaryRefVec aig w := ⟨m, y⟩
  let prod := blastMul aig xy
  let pn : AIG.BinaryRefVec prod.aig w := ⟨prod.vec, blastConst prod.aig S⟩
  let quot := blastUdiv prod.aig pn
  let cq : AIG.BinaryRefVec quot.aig w := ⟨blastConst quot.aig c, quot.vec⟩
  let res := blastSub quot.aig cq
  ⟨res, prefix_trans (AIG.LawfulVecOperator.isPrefix_aig (f := blastMul) aig xy)
      (prefix_trans (AIG.LawfulVecOperator.isPrefix_aig (f := blastUdiv) prod.aig pn)
        (AIG.LawfulVecOperator.isPrefix_aig (f := blastSub) quot.aig cq))⟩

private theorem blastHornerStep_correct {w : ℕ} (aig : AIG α) (m y : AIG.RefVec aig w)
    (S c mv yv : BitVec w) (assign : α → Bool)
    (hm : ∀ i (hi : i < w), ⟦aig, m.get i hi, assign⟧ = mv.getLsbD i)
    (hy : ∀ i (hi : i < w), ⟦aig, y.get i hi, assign⟧ = yv.getLsbD i) :
    let out := (blastHornerStep aig m y S c).val
    out.aig.decls.size ≤ aig.decls.size + (51 * w ^ 2 + 34 * w) ∧
      ∀ i (hi : i < w),
        ⟦out.aig, out.vec.get i hi, assign⟧ = (c - mv * yv / S).getLsbD i := by
  let prod := blastMul aig ⟨m, y⟩
  let quot := blastUdiv prod.aig ⟨prod.vec, blastConst prod.aig S⟩
  let res := blastSub quot.aig ⟨blastConst quot.aig c, quot.vec⟩
  have hp := blastMul_correct_with_size aig ⟨m, y⟩ assign mv yv hm hy
  have hq := blastUdiv_correct_with_size prod.aig ⟨prod.vec, blastConst prod.aig S⟩
    assign (mv * yv) S hp.2 (denote_blastConst prod.aig S assign)
  have hr := blastSub_correct_with_size quot.aig ⟨blastConst quot.aig c, quot.vec⟩
    assign c ((mv * yv) / S) (denote_blastConst quot.aig c assign) hq.2
  change res.aig.decls.size ≤ _ ∧ _
  refine ⟨?_, hr.2⟩
  calc
    res.aig.decls.size ≤ quot.aig.decls.size + 24 * w := hr.1
    _ ≤ (prod.aig.decls.size + w * (36 * w) + 7 * w) + 24 * w :=
      Nat.add_le_add_right hq.1 _
    _ ≤ (aig.decls.size + 3 * w + w * (15 * w) + w * (36 * w) + 7 * w) + 24 * w := by
      gcongr
      exact hp.1
    _ = _ := by ring

/-- Extend an and-inverter graph by a fixed-width arctangent Horner
calculation. The scale and all coefficients are constants. -/
def blastArctanHorner {w : ℕ} (aig : AIG α) (m : AIG.RefVec aig w) (S : BitVec w)
    (k : ℕ) : (n : ℕ) → {out : AIG.RefVecEntry α w // AIG.IsPrefix aig.decls out.aig.decls}
  | 0 => ⟨⟨aig, blastConst aig 0⟩, AIG.IsPrefix.rfl⟩
  | n + 1 =>
    let tail := blastArctanHorner aig m S (k + 1) n
    let step := blastHornerStep tail.val.aig (m.cast tail.property.size_le) tail.val.vec
      S (S / BitVec.ofNat w (2 * k + 1))
    ⟨step.val, prefix_trans tail.property step.property⟩

/-- The Boolean Horner circuit computes the fixed-width recurrence using
at most `n * (51 * w^2 + 34 * w)` additional conjunction nodes. -/
theorem blastArctanHorner_correct_with_size {w : ℕ} (aig : AIG α) (m : AIG.RefVec aig w)
    (S mv : BitVec w) (assign : α → Bool)
    (hm : ∀ i (hi : i < w), ⟦aig, m.get i hi, assign⟧ = mv.getLsbD i) (k n : ℕ) :
    let out := (blastArctanHorner aig m S k n).val
    out.aig.decls.size ≤ aig.decls.size + n * (51 * w ^ 2 + 34 * w) ∧
      ∀ i (hi : i < w),
        ⟦out.aig, out.vec.get i hi, assign⟧ = (arctanHornerWord S mv k n).getLsbD i := by
  induction n generalizing k with
  | zero =>
    exact ⟨by simp [blastArctanHorner], denote_blastConst aig 0 assign⟩
  | succ n ih =>
    let tail := blastArctanHorner aig m S (k + 1) n
    have htail := ih (k + 1)
    have hm' : ∀ i (hi : i < w),
        ⟦tail.val.aig, (m.cast tail.property.size_le).get i hi, assign⟧ = mv.getLsbD i :=
      fun i hi ↦ (denote_cast_vec tail.property m assign i hi).trans (hm i hi)
    have hstep := blastHornerStep_correct tail.val.aig (m.cast tail.property.size_le)
      tail.val.vec S (S / BitVec.ofNat w (2 * k + 1)) mv (arctanHornerWord S mv (k + 1) n)
      assign hm' htail.2
    refine ⟨?_, hstep.2⟩
    calc
      _ ≤ tail.val.aig.decls.size + (51 * w ^ 2 + 34 * w) := hstep.1
      _ ≤ (aig.decls.size + n * (51 * w ^ 2 + 34 * w)) + (51 * w ^ 2 + 34 * w) :=
        Nat.add_le_add_right htail.1 _
      _ = _ := by ring

end BooleanCircuit

end MPUCircuit
