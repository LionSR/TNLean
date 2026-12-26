/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetQRWordCircuit
import Std.Tactic.BVDecide.Normalize.BitVec

/-!
# Rotation angles from signed QR words

The numerical sweep stores the coordinates as signed binary words.
The angle arithmetic uses unsigned magnitudes and separate sign bits.
For a bounded input, the conversion preserves the scale and the decoded
complex value. The ensuing Boolean graph computes the angles of each
Givens rotation and the phase of the last pivot.

Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Std.Internal.Sat
open scoped Std.Internal.Sat.AIG Matrix.Norms.L2Operator

namespace MPUCircuit

private theorem toInt_eq_signed_magnitude {w : ℕ} (x : BitVec w) :
    x.toInt = if x.msb then -(x.abs.toNat : ℤ) else (x.abs.toNat : ℤ) := by
  have hx := x.isLt.le
  rw [BitVec.toInt_eq_msb_cond, BitVec.toNat_abs]
  cases x.msb <;> simp [Int.ofNat_sub hx]

private theorem cast_toInt_eq_signed_magnitude {w : ℕ} (x : BitVec w) :
    (x.toInt : ℝ) = if x.msb then -(x.abs.toNat : ℝ) else (x.abs.toNat : ℝ) := by
  rw [toInt_eq_signed_magnitude]
  cases x.msb <;> simp

private theorem abs_cast_toInt_eq_magnitude {w : ℕ} (x : BitVec w) :
    |(x.toInt : ℝ)| = (x.abs.toNat : ℝ) := by
  rw [cast_toInt_eq_signed_magnitude]
  split <;> simp only [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) x.abs.toNat)]

/-- The unsigned part of a signed QR coordinate in the angle circuit's width. -/
def qrAngleMagnitude (p : ℕ) {w : ℕ} (x : BitVec w) : BitVec (2 * p + 15) :=
  x.abs.setWidth (2 * p + 15)

private theorem qrAngleMagnitude_toNat {w : ℕ} (p : ℕ) (x : BitVec w)
    (hx : (x.abs.toNat : ℝ) ≤ 2 * (2 : ℝ) ^ (p + 6)) :
    (qrAngleMagnitude p x).toNat = x.abs.toNat := by
  have hn : x.abs.toNat ≤ 2 * (2 : ℕ) ^ (p + 6) := by exact_mod_cast hx
  have he : x.abs.toNat < 2 ^ (2 * p + 15) := by
    refine hn.trans_lt ?_
    rw [← pow_succ']
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [qrAngleMagnitude, BitVec.toNat_setWidth, Nat.mod_eq_of_lt he]

/-- At scale `2^(p+6)`, bounded QR words retain their complex value
when represented by the signs and unsigned magnitudes used by the
angle circuits. The magnitude bound is also retained. -/
theorem ComplexWord.qrAngleMagnitude_correct {w : ℕ} (p : ℕ) (z : ComplexWord w)
    (hz : ‖z.decode (p + 6)‖ ≤ 2) :
    let S : ℝ := 2 ^ (p + 6)
    let x := qrAngleMagnitude p z.1
    let y := qrAngleMagnitude p z.2
    signedComponents ((x.toNat : ℝ) / S) ((y.toNat : ℝ) / S) z.1.msb z.2.msb =
      z.decode (p + 6) ∧ max x.toNat y.toNat ≤ 2 * 2 ^ (p + 6) := by
  intro S x y
  have hS : 0 < S := by positivity
  have hre : (z.decode (p + 6)).re = (z.1.toInt : ℝ) / S := by
    rw [ComplexWord.decode, show (2 : ℂ) ^ (p + 6) = (S : ℂ) by simp [S],
      Complex.div_ofReal_re]
    rw [ComplexWord.toGaussian, GaussianInt.re_toComplex]
  have him : (z.decode (p + 6)).im = (z.2.toInt : ℝ) / S := by
    rw [ComplexWord.decode, show (2 : ℂ) ^ (p + 6) = (S : ℂ) by simp [S],
      Complex.div_ofReal_im]
    rw [ComplexWord.toGaussian, GaussianInt.im_toComplex]
  have hr := (Complex.abs_re_le_norm (z.decode (p + 6))).trans hz
  have hi := (Complex.abs_im_le_norm (z.decode (p + 6))).trans hz
  rw [hre, abs_div, abs_of_pos hS, abs_cast_toInt_eq_magnitude] at hr
  rw [him, abs_div, abs_of_pos hS, abs_cast_toInt_eq_magnitude] at hi
  have hx : x.toNat = z.1.abs.toNat := qrAngleMagnitude_toNat p _ ((div_le_iff₀ hS).mp hr)
  have hy : y.toNat = z.2.abs.toNat := qrAngleMagnitude_toNat p _ ((div_le_iff₀ hS).mp hi)
  constructor
  · apply Complex.ext
    · rw [show (signedComponents ((x.toNat : ℝ) / S) ((y.toNat : ℝ) / S)
          z.1.msb z.2.msb).re = (if z.1.msb then -((x.toNat : ℝ) / S) else
            (x.toNat : ℝ) / S) from rfl, hx, hre, cast_toInt_eq_signed_magnitude]
      split <;> simp only [neg_div]
    · rw [show (signedComponents ((x.toNat : ℝ) / S) ((y.toNat : ℝ) / S)
          z.1.msb z.2.msb).im = (if z.2.msb then -((y.toNat : ℝ) / S) else
            (y.toNat : ℝ) / S) from rfl, hy, him, cast_toInt_eq_signed_magnitude]
      split <;> simp only [neg_div]
  · rw [max_le_iff, hx, hy]
    exact ⟨by exact_mod_cast (show (z.1.abs.toNat : ℝ) ≤ 2 * (2 : ℝ) ^ (p + 6) from
        (div_le_iff₀ hS).mp hr),
      by exact_mod_cast (show (z.2.abs.toNat : ℝ) ≤ 2 * (2 : ℝ) ^ (p + 6) from
        (div_le_iff₀ hS).mp hi)⟩

namespace ArctanCircuit

variable {α : Type} [Hashable α] [DecidableEq α] {aig : AIG α} {w : ℕ}

/-- The low bits of a word are existing references of the Boolean graph. -/
def Word.lowBits {v : (α → Bool) → BitVec w} (r : Word aig v) {m : ℕ} (hm : m ≤ w) :
    Word aig (fun a ↦ (v a).setWidth m) where
  refs := ⟨Vector.ofFn fun i : Fin m ↦ r.refs.refs[i.val]'(i.isLt.trans_le hm),
    fun hi ↦ by
      rw [Vector.getElem_ofFn]
      apply r.refs.hrefs⟩
  correct := by
    intro a i hi
    have he : (⟨Vector.ofFn fun j : Fin m ↦ r.refs.refs[j.val]'(j.isLt.trans_le hm),
        fun hj ↦ by rw [Vector.getElem_ofFn]; apply r.refs.hrefs⟩ :
        AIG.RefVec aig m).get i hi = r.refs.get i (hi.trans_le hm) := by
      simp [AIG.RefVec.get]
    rw [he, r.correct, BitVec.getLsbD_setWidth]
    simp [hi]

/-- Take the signed magnitude of a coordinate and retain just the bits
needed by the angle calculation. Its sign always refers to the original
word, including at the most negative signed word. -/
def qrAngleCoordinate (p : ℕ) {v : (α → Bool) → BitVec w} (r : Word aig v)
    (hw : 2 * p + 15 ≤ w) :
    Built aig (27 * w) (fun g ↦
      Word g (fun a ↦ qrAngleMagnitude p (v a)) × Bit g (fun a ↦ (v a).msb)) :=
  let sign := r.signBit (by omega)
  ((sub (constant aig (0 : BitVec w)) r).bind fun h neg ↦
    (select (sign.cast h) neg (r.cast h)).map fun h' magnitude ↦
      (magnitude.lowBits hw,
        sign.cast (prefix_trans h h'))).enlarge (by omega)

/-- Magnitudes and signs of both coordinates, in one extended graph. -/
structure QRAngleInput (g : AIG α) (p : ℕ) (v : (α → Bool) → ComplexWord w) where
  real : Word g (fun a ↦ qrAngleMagnitude p (v a).1)
  imag : Word g (fun a ↦ qrAngleMagnitude p (v a).2)
  negRe : Bit g (fun a ↦ (v a).1.msb)
  negIm : Bit g (fun a ↦ (v a).2.msb)

/-- Prepare a complex QR word for the angle circuits. -/
def qrAngleInput (p : ℕ) {v : (α → Bool) → ComplexWord w} (r : ComplexWordRef aig v)
    (hw : 2 * p + 15 ≤ w) : Built aig (54 * w) (fun g ↦ QRAngleInput g p v) :=
  ((qrAngleCoordinate p r.real hw).bind fun h (re, sr) ↦
    (qrAngleCoordinate p (r.imag.cast h) hw).map fun h' (im, si) ↦
      ⟨re.cast h', im, sr.cast h', si⟩).enlarge (by omega)

/-- Carry the two magnitudes and signs through a graph extension. -/
def QRAngleInput.cast {g : AIG α} {p : ℕ} {v : (α → Bool) → ComplexWord w}
    (r : QRAngleInput aig p v) (h : AIG.IsPrefix aig.decls g.decls) : QRAngleInput g p v :=
  ⟨r.real.cast h, r.imag.cast h, r.negRe.cast h, r.negIm.cast h⟩

/-- Gate count for the angle calculation after the signs and magnitudes
have been separated. -/
abbrev qrGivensAngleNodeBound (p : ℕ) : ℕ :=
  let m := 2 * p + 15
  (5 * (p + 6) + 7) * (51 * m ^ 2 + 58 * m) + 3 * (p + 1) * (51 * m ^ 2 + 34 * m) +
    (762 * m ^ 2 + 444 * m)

/-- The three angle words and two phase signs needed to enact a rotation. -/
structure QRGivensAngleRefs (g : AIG α) (p : ℕ) where
  phaseA : AIG.RefVec g (2 * p + 15)
  phaseB : AIG.RefVec g (2 * p + 15)
  mixing : AIG.RefVec g (2 * p + 15)
  negA : AIG.Ref g
  negB : AIG.Ref g

/-- The two-level matrix obtained by reading the signed phase words and
the unsigned mixing word. -/
noncomputable def QRGivensAngleRefs.eval {p : ℕ} (r : QRGivensAngleRefs aig p) (a : α → Bool) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let S : ℝ := 2 ^ (p + 6)
  let u := ((evalRefs r.phaseA a).toNat : ℝ) / S
  let v := ((evalRefs r.phaseB a).toNat : ℝ) / S
  givensEuler (if ⟦aig, r.negA, a⟧ then -u else u) (if ⟦aig, r.negB, a⟧ then -v else v)
    (((evalRefs r.mixing a).toNat : ℝ) / S)

private theorem qrGivensAngleRefs_correct {p : ℕ} {u v : (α → Bool) → ComplexWord w}
    (m₁ : Word aig (fun a ↦ componentPhaseAngleWord (p + 6) (p + 1)
      (BitVec.ofNat (2 * p + 15) (arctanHalfPiNat (2 ^ (p + 6))))
      (qrAngleMagnitude p (u a).1) (qrAngleMagnitude p (u a).2) (u a).1.msb))
    (m₂ : Word aig (fun a ↦ componentPhaseAngleWord (p + 6) (p + 1)
      (BitVec.ofNat (2 * p + 15) (arctanHalfPiNat (2 ^ (p + 6))))
      (qrAngleMagnitude p (v a).1) (qrAngleMagnitude p (v a).2) (v a).1.msb))
    (θ : Word aig (fun a ↦ mixingAngleWord (p + 6) (p + 1)
      (BitVec.ofNat (2 * p + 15) (arctanHalfPiNat (2 ^ (p + 6))))
      (qrAngleMagnitude p (u a).1) (qrAngleMagnitude p (u a).2)
      (qrAngleMagnitude p (v a).1) (qrAngleMagnitude p (v a).2)))
    (s₁ : Bit aig (fun a ↦ (u a).2.msb)) (s₂ : Bit aig (fun a ↦ (v a).2.msb))
    (x : α → Bool) {s : ℝ} (hs : 0 < s) (h₁ : s ≤ ‖(u x).decode (p + 6)‖)
    (h₂ : ‖(u x).decode (p + 6)‖ ≤ 2) (h₃ : ‖(v x).decode (p + 6)‖ ≤ 2)
    (he : (2 ^ (p + 6) : ℝ)⁻¹ ≤ s / 2) :
    let r : QRGivensAngleRefs aig p := ⟨m₁.refs, m₂.refs, θ.refs, s₁.ref, s₂.ref⟩
    ‖r.eval x - givensPair ((u x).decode (p + 6)) ((v x).decode (p + 6))‖ ≤
      4 * (1 / 2 : ℝ) ^ p + 2 * ((1 / s + 4 / s ^ 2) * (2 ^ (p + 6) : ℝ)⁻¹) := by
  have ha := ((u x).qrAngleMagnitude_correct p h₂).1
  have hb := ((v x).qrAngleMagnitude_correct p h₃).1
  have h := norm_givensEuler_of_words_sub_le p (qrAngleMagnitude p (u x).1)
    (qrAngleMagnitude p (u x).2) (qrAngleMagnitude p (v x).1) (qrAngleMagnitude p (v x).2)
    (u x).1.msb (u x).2.msb (v x).1.msb (v x).2.msb s hs
  push_cast at h
  simp only [ha, hb] at h
  simp only [QRGivensAngleRefs.eval, m₁.evalRefs_eq, m₂.evalRefs_eq, θ.evalRefs_eq,
    s₁.correct, s₂.correct]
  exact h h₁ h₂ h₃ he

/-- The error guarantee carried with a compiled rotation. -/
def QRGivensAngleRefs.Sound {p : ℕ} (r : QRGivensAngleRefs aig p)
    (u v : (α → Bool) → ComplexWord w) : Prop :=
  ∀ (x : α → Bool) {s : ℝ}, 0 < s →
    s ≤ ‖(u x).decode (p + 6)‖ → ‖(u x).decode (p + 6)‖ ≤ 2 →
    ‖(v x).decode (p + 6)‖ ≤ 2 → (2 ^ (p + 6) : ℝ)⁻¹ ≤ s / 2 →
    ‖r.eval x - givensPair ((u x).decode (p + 6)) ((v x).decode (p + 6))‖ ≤
      4 * (1 / 2 : ℝ) ^ p + 2 * ((1 / s + 4 / s ^ 2) * (2 ^ (p + 6) : ℝ)⁻¹)

/-- The Givens angles of a pair of matrix entries as a circuit, with the reference data for the next
step. -/
noncomputable def qrGivensAngleCore {p : ℕ} {u v : (α → Bool) → ComplexWord w}
    (a : QRAngleInput aig p u) (b : QRAngleInput aig p v) :
    Built aig (qrGivensAngleNodeBound p) (fun g ↦ {r : QRGivensAngleRefs g p // r.Sound u v}) :=
  let halfPi := BitVec.ofNat (2 * p + 15) (arctanHalfPiNat (2 ^ (p + 6)))
  (givensAngles a.real a.imag b.real b.imag a.negRe b.negRe (p + 6) (p + 1) halfPi).map
    fun {g} h angles ↦ by
      let sa := a.negIm.cast h
      let sb := b.negIm.cast h
      exact ⟨⟨angles.1.refs, angles.2.1.refs, angles.2.2.refs, sa.ref, sb.ref⟩,
        fun x _ hs h₁ h₂ h₃ he ↦ by
          exact qrGivensAngleRefs_correct (p := p) (u := u) (v := v)
            (aig := g) angles.1 angles.2.1 angles.2.2 sa sb x hs h₁ h₂ h₃ he⟩

/-- Compile a QR rotation directly from its two signed fixed-point words. -/
noncomputable def qrGivensAngles (p : ℕ) {u v : (α → Bool) → ComplexWord w}
    (a : ComplexWordRef aig u) (b : ComplexWordRef aig v) (hw : 2 * p + 15 ≤ w) :
    Built aig (54 * w + (54 * w + qrGivensAngleNodeBound p))
      (fun g ↦ {r : QRGivensAngleRefs g p // r.Sound u v}) :=
  (qrAngleInput p a hw).bind fun h₁ first ↦
    (qrAngleInput p (b.cast h₁) hw).bind fun h₂ second ↦ qrGivensAngleCore (first.cast h₂) second

/-- The signed input conversion and angle calculation form one counted
graph. The decoded rotation is unitary and approximates the Givens
matrix on the original signed input values. -/
theorem qrGivensAngles_correct (p : ℕ) {u v : (α → Bool) → ComplexWord w}
    (a : ComplexWordRef aig u) (b : ComplexWordRef aig v) (hw : 2 * p + 15 ≤ w)
    (x : α → Bool) {s : ℝ} (hs : 0 < s) (h₁ : s ≤ ‖(u x).decode (p + 6)‖)
    (h₂ : ‖(u x).decode (p + 6)‖ ≤ 2) (h₃ : ‖(v x).decode (p + 6)‖ ≤ 2)
    (he : (2 ^ (p + 6) : ℝ)⁻¹ ≤ s / 2) :
    let out := qrGivensAngles p a b hw
    out.graph.decls.size ≤ aig.decls.size + (54 * w + (54 * w + qrGivensAngleNodeBound p)) ∧
      out.output.val.eval x ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      ‖out.output.val.eval x - givensPair ((u x).decode (p + 6)) ((v x).decode (p + 6))‖ ≤
        4 * (1 / 2 : ℝ) ^ p + 2 * ((1 / s + 4 / s ^ 2) * (2 ^ (p + 6) : ℝ)⁻¹) := by
  intro out
  exact ⟨out.size_le, givensEuler_mem_unitaryGroup _ _ _, out.output.property x hs h₁ h₂ h₃ he⟩

/-- The gate count for computing the phase of a single signed word,
including the signs and magnitudes. -/
abbrev qrPhaseNodeBound (p w : ℕ) : ℕ :=
  let m := 2 * p + 15
  54 * w + ((p + 7) * (51 * m ^ 2 + 58 * m) + (p + 1) * (51 * m ^ 2 + 34 * m) +
    (234 * m ^ 2 + 136 * m))

/-- The magnitude and sign references of the final phase angle. -/
structure QRPhaseAngleRefs (g : AIG α) (p : ℕ) where
  magnitude : AIG.RefVec g (2 * p + 15)
  negative : AIG.Ref g

/-- Interpret the final phase as an elimination angle, which is the
negative of the recovered argument. -/
noncomputable def QRPhaseAngleRefs.eval {p : ℕ} (r : QRPhaseAngleRefs aig p) (x : α → Bool) : ℝ :=
  let t := ((evalRefs r.magnitude x).toNat : ℝ) / 2 ^ (p + 6)
  if ⟦aig, r.negative, x⟧ then t else -t

private theorem phaseOfAngle_neg_eq_conj (t : ℝ) :
    phaseOfAngle (-t) = star (phaseOfAngle t) := by
  rw [phaseOfAngle, phaseOfAngle, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [neg_mul, mul_neg]

/-- Perturbing a nonzero pivot changes its conjugate unit phase by at
most twice the input error divided by the modulus of the exact pivot. -/
theorem norm_qrPivotPhase_sub_le (z t : ℂ) (hz : 0 < ‖z‖) (ht : 0 < ‖t‖) :
    ‖phaseOfAngle (-z.arg) - phaseOfAngle (-t.arg)‖ ≤ 2 * ‖z - t‖ / ‖z‖ := by
  have he (a : ℂ) (ha : 0 < ‖a‖) :
      phaseOfAngle a.arg = (‖a‖⁻¹ : ℝ) • a := by
    have h := Complex.norm_mul_exp_arg_mul_I a
    change (‖a‖ : ℂ) * phaseOfAngle a.arg = a at h
    change phaseOfAngle a.arg = ((‖a‖⁻¹ : ℝ) : ℂ) * a
    rw [Complex.ofReal_inv]
    have hc : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    calc
      _ = (‖a‖ : ℂ)⁻¹ * ((‖a‖ : ℂ) * phaseOfAngle a.arg) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      _ = _ := by rw [h]
  rw [phaseOfAngle_neg_eq_conj, phaseOfAngle_neg_eq_conj, ← star_sub, norm_star, he z hz, he t ht]
  exact norm_normalized_sub_le z t hz ht

private theorem qrPhaseAngleRefs_correct (p : ℕ) {v : (α → Bool) → ComplexWord w}
    (m : Word aig (fun a ↦ componentPhaseAngleWord (p + 6) (p + 1)
      (BitVec.ofNat (2 * p + 15) (arctanHalfPiNat (2 ^ (p + 6))))
      (qrAngleMagnitude p (v a).1) (qrAngleMagnitude p (v a).2) (v a).1.msb))
    (sign : Bit aig (fun a ↦ (v a).2.msb)) (x : α → Bool)
    (hz : (v x).decode (p + 6) ≠ 0) (hV : ‖(v x).decode (p + 6)‖ ≤ 2) :
    let out : QRPhaseAngleRefs aig p := ⟨m.refs, sign.ref⟩
    ‖phaseOfAngle (out.eval x) - phaseOfAngle (-((v x).decode (p + 6)).arg)‖ ≤ (1 / 2 : ℝ) ^ p := by
  let re := qrAngleMagnitude p (v x).1
  let im := qrAngleMagnitude p (v x).2
  obtain ⟨hvalue, hsize⟩ := (v x).qrAngleMagnitude_correct p hV
  have hsize' : max re.toNat im.toNat ≤ 4 * (2 : ℕ) ^ (p + 6) :=
    hsize.trans (Nat.mul_le_mul_right _ (by decide))
  have hne : 0 < re.toNat + im.toNat := by
    by_contra hn
    have hr : re.toNat = 0 := by omega
    have hi : im.toNat = 0 := by omega
    apply hz
    rw [← hvalue]
    change signedComponents ((re.toNat : ℝ) / 2 ^ (p + 6))
      ((im.toNat : ℝ) / 2 ^ (p + 6)) _ _ = 0
    apply Complex.ext <;> simp [hr, hi, signedComponents]
  have h := norm_phaseOfAngle_componentPhaseAngleWord_sub_le p re im hsize' hne
    (v x).1.msb (v x).2.msb
  push_cast at h
  rw [hvalue] at h
  let mag := ((evalRefs m.refs x).toNat : ℝ) / 2 ^ (p + 6)
  have he : (if (v x).2.msb then mag else -mag) = -(if (v x).2.msb then -mag else mag) := by
    cases (v x).2.msb <;> simp
  simp only [QRPhaseAngleRefs.eval, sign.correct]
  change ‖phaseOfAngle (if (v x).2.msb then mag else -mag) - _‖ ≤ _
  rw [he, phaseOfAngle_neg_eq_conj, phaseOfAngle_neg_eq_conj, ← star_sub, norm_star]
  dsimp only [mag]
  rw [m.evalRefs_eq]
  exact h

/-- The chord error guarantee of a compiled last-pivot phase. -/
def QRPhaseAngleRefs.Sound {p : ℕ} (r : QRPhaseAngleRefs aig p)
    (v : (α → Bool) → ComplexWord w) : Prop :=
  ∀ (x : α → Bool), (v x).decode (p + 6) ≠ 0 → ‖(v x).decode (p + 6)‖ ≤ 2 →
    ‖phaseOfAngle (r.eval x) - phaseOfAngle (-((v x).decode (p + 6)).arg)‖ ≤ (1 / 2 : ℝ) ^ p

/-- Compute the last elimination phase from the final signed matrix entry. -/
noncomputable def qrPhaseAngle (p : ℕ) {v : (α → Bool) → ComplexWord w}
    (r : ComplexWordRef aig v) (hw : 2 * p + 15 ≤ w) :
    Built aig (qrPhaseNodeBound p w) (fun g ↦ {r : QRPhaseAngleRefs g p // r.Sound v}) :=
  let halfPi := BitVec.ofNat (2 * p + 15) (arctanHalfPiNat (2 ^ (p + 6)))
  (qrAngleInput p r hw).bind fun _ z ↦
    (componentPhase z.real z.imag (p + 6) (p + 1) halfPi z.negRe).map fun {g} h m ↦ by
      let sign := z.negIm.cast h
      exact ⟨⟨m.refs, sign.ref⟩,
        by exact qrPhaseAngleRefs_correct (v := v) (aig := g) p m sign⟩

/-- For a nonzero bounded pivot, the computed elimination phase is
within chord distance `2⁻ᵖ` of the conjugate of its exact phase. -/
theorem qrPhaseAngle_correct (p : ℕ) {v : (α → Bool) → ComplexWord w}
    (r : ComplexWordRef aig v) (hw : 2 * p + 15 ≤ w) (x : α → Bool)
    (hz : (v x).decode (p + 6) ≠ 0) (hV : ‖(v x).decode (p + 6)‖ ≤ 2) :
    let out := qrPhaseAngle p r hw
    out.graph.decls.size ≤ aig.decls.size + qrPhaseNodeBound p w ∧
      ‖phaseOfAngle (out.output.val.eval x) - phaseOfAngle (-((v x).decode (p + 6)).arg)‖ ≤
        (1 / 2 : ℝ) ^ p := by
  intro out
  exact ⟨out.size_le, out.output.property x hz hV⟩

end ArctanCircuit
end MPUCircuit
