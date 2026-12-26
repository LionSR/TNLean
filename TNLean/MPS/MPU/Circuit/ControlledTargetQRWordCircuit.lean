/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetDotCircuit
public import TNLean.MPS.MPU.Circuit.ControlledTargetQRRow

/-!
# Boolean arithmetic for Givens row updates

A signed numerator is divided by an unsigned length word and its sign
is restored. The four component squares give one length for both rows.
All columns share this length and the signed pivot coefficients, and
untouched entries retain their original references.

This realizes the rounded row arithmetic in Proposition
`prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Std.Internal.Sat
open scoped Std.Internal.Sat.AIG

namespace MPUCircuit.ArctanCircuit

variable {α : Type} [Hashable α] [DecidableEq α] {aig : AIG α} {w : ℕ}

/-- Read the sign of a nonempty signed word without extending its graph. -/
def Word.signBit {v : (α → Bool) → BitVec w} (r : Word aig v) (hw : 0 < w) :
    Bit aig (fun a ↦ (v a).msb) :=
  ⟨r.refs.get (w - 1) (by omega), fun a ↦ by
    rw [BitVec.msb_eq_getLsbD_last]
    exact r.correct a _ _⟩

/-- The negative of a word as a circuit. -/
def wordNeg {v : (α → Bool) → BitVec w} (r : Word aig v) :
    Built aig (24 * w) (fun g ↦ Word g (fun a ↦ -(v a))) :=
  sub (constant aig (0 : BitVec w)) r

/-- Divide a signed word by an unsigned word. The magnitude is divided,
then the original sign is restored. -/
def signedDiv {v d : (α → Bool) → BitVec w} (x : Word aig v) (y : Word aig d) (hw : 0 < w) :
    Built aig (36 * w ^ 2 + 61 * w) (fun g ↦ Word g (fun a ↦ signedDivUnsigned (v a) (d a))) :=
  let sign := x.signBit hw
  ((wordNeg x).bind fun h₁ nx ↦
    (select (sign.cast h₁) nx (x.cast h₁)).bind fun h₂ ax ↦
      let h := prefix_trans h₁ h₂
      (div ax (y.cast h)).bind fun h₃ quotient ↦
        let h := prefix_trans h h₃
        (wordNeg quotient).bind fun h₄ nq ↦
          (select (sign.cast (prefix_trans h h₄)) nq (quotient.cast h₄)).map fun _ out ↦ by
            simpa only [signedDivUnsigned, BitVec.abs_eq] using out).enlarge (by ring_nf; omega)

/-- Compute the unsigned squared modulus of a complex word. -/
def modulusSq {v : (α → Bool) → ComplexWord w} (x : ComplexWordRef aig v) :
    Built aig (30 * w ^ 2 + 18 * w) (fun g ↦ Word g (fun a ↦ (v a).modulusSqWord)) :=
  ((mul x.real x.real).bind fun h₁ rr ↦
    (mul (x.imag.cast h₁) (x.imag.cast h₁)).bind fun h₂ ii ↦
      add (rr.cast h₂) ii).enlarge (by ring_nf; omega)

/-- Compute the rounded length of two complex words in one square-root
bisection, after adding the four squared components at the squared scale. -/
def pairLength (f : ℕ) {u v : (α → Bool) → ComplexWord w}
    (x : ComplexWordRef aig u) (y : ComplexWordRef aig v) :
    Built aig (60 * w ^ 2 + 48 * w + (f + 2) * (51 * w ^ 2 + 58 * w))
      (fun g ↦ Word g (fun a ↦ ComplexWord.pairLengthWord f (u a) (v a))) :=
  ((modulusSq x).bind fun h₁ xx ↦
    (modulusSq (y.cast h₁)).bind fun h₂ yy ↦
      (add (xx.cast h₂) yy).bind fun _ sum ↦
        (sqrtBisect (f + 2) sum (constant _ (0 : BitVec w))
          (constant _ (BitVec.ofNat w (2 ^ (f + 2))))).map fun _ out ↦ by
            simpa only [ComplexWord.pairLengthWord, ComplexWord.pairLengthSqWord,
              ComplexWord.modulusSqWord, BitVec.add_assoc] using out).enlarge (by ring_nf; omega)

/-- The conjugate of a complex word as a circuit. -/
def conjugate {u : (α → Bool) → ComplexWord w} (x : ComplexWordRef aig u) :
    Built aig (24 * w) (fun g ↦ ComplexWordRef g (fun a ↦ (u a).conj)) :=
  (wordNeg x.imag).map fun h im ↦ ⟨x.real.cast h, im⟩

/-- The negative of a complex word as a circuit. -/
def negateComplex {u : (α → Bool) → ComplexWord w} (x : ComplexWordRef aig u) :
    Built aig (48 * w) (fun g ↦ ComplexWordRef g (fun a ↦ (u a).neg)) :=
  ((wordNeg x.real).bind fun h re ↦
    (wordNeg (x.imag.cast h)).map fun h' im ↦
      (⟨re.cast h', im⟩ : ComplexWordRef _ (fun a ↦ (u a).neg))).enlarge (by omega)

/-- The sum of two products of complex words, before division, as a circuit. -/
def rawDotTwo {u v x y : (α → Bool) → ComplexWord w}
    (a₀ : ComplexWordRef aig u) (b₀ : ComplexWordRef aig v)
    (x₀ : ComplexWordRef aig x) (y₀ : ComplexWordRef aig y) :
    Built aig (120 * w ^ 2 + 144 * w) (fun g ↦ ComplexWordRef g
      (fun a ↦ ComplexWord.rawDot [(u a, x a), (v a, y a)])) := by
  let r : ∀ i : Fin 2, ComplexWordRef aig (Fin.cases u (fun _ ↦ v) i) :=
    Fin.cases a₀ (fun _ ↦ b₀)
  let s : ∀ i : Fin 2, ComplexWordRef aig (Fin.cases x (fun _ ↦ y) i) :=
    Fin.cases x₀ (fun _ ↦ y₀)
  have t := (rawComplexDot r s).enlarge
    (show 2 * (60 * w ^ 2 + 72 * w) ≤ 120 * w ^ 2 + 144 * w by ring_nf; omega)
  exact t.map fun _ z ↦ by simpa only [List.ofFn_succ, List.ofFn_zero, Fin.cases_zero,
    Fin.cases_succ] using z

/-- The division of a complex word by an unsigned word as a circuit. -/
def divideComplex {v : (α → Bool) → ComplexWord w} {d : (α → Bool) → BitVec w}
    (a : ComplexWordRef aig v) (q : Word aig d) (hw : 0 < w) :
    Built aig (72 * w ^ 2 + 122 * w) (fun g ↦ ComplexWordRef g
      (fun x ↦ (signedDivUnsigned (v x).1 (d x), signedDivUnsigned (v x).2 (d x)))) := by
  let out := (signedDiv a.real q hw).bind fun h re ↦
    (signedDiv (a.imag.cast h) (q.cast h) hw).map fun h' im ↦
      (⟨re.cast h', im⟩ : ComplexWordRef _ (fun x ↦
        (signedDivUnsigned (v x).1 (d x), signedDivUnsigned (v x).2 (d x))))
  exact out.enlarge (by ring_nf; omega)

/-- The sum of two products of complex words divided by an unsigned word, as a circuit. -/
def divideRawDotTwo {u v x y : (α → Bool) → ComplexWord w} {d : (α → Bool) → BitVec w}
    (a₀ : ComplexWordRef aig u) (b₀ : ComplexWordRef aig v)
    (x₀ : ComplexWordRef aig x) (y₀ : ComplexWordRef aig y) (q : Word aig d) (hw : 0 < w) :
    Built aig (192 * w ^ 2 + 266 * w) (fun g ↦ ComplexWordRef g
      (fun a ↦ ComplexWord.divideRawDot [(u a, x a), (v a, y a)] (d a))) :=
  ((rawDotTwo a₀ b₀ x₀ y₀).bind fun h z ↦
    divideComplex z (q.cast h) hw).enlarge (by ring_nf; omega)

/-- The data shared by all columns of a Givens step: the length of the pair, both conjugates and one
negative. -/
def givensCommonData (f : ℕ) {u v : (α → Bool) → ComplexWord w}
    (a : ComplexWordRef aig u) (b : ComplexWordRef aig v) :
    Built aig ((60 * w ^ 2 + 48 * w + (f + 2) * (51 * w ^ 2 + 58 * w)) + 96 * w)
      (fun g ↦ Word g (fun x ↦ ComplexWord.pairLengthWord f (u x) (v x)) ×
        ComplexWordRef g (fun x ↦ (u x).conj) × ComplexWordRef g (fun x ↦ (v x).conj) ×
        ComplexWordRef g (fun x ↦ (v x).neg)) :=
  ((pairLength f a b).bind fun hd d ↦
    (conjugate (a.cast hd)).bind fun ha ac ↦
      let h := prefix_trans hd ha
      (conjugate (b.cast h)).bind fun hb bc ↦
        let h := prefix_trans h hb
        (negateComplex (b.cast h)).map fun hn bn ↦
          let h' := prefix_trans hb hn
          (d.cast (prefix_trans ha h'), ac.cast h', bc.cast hn, bn)).enlarge (by omega)

/-- One row of a Givens step, column by column, as a circuit. -/
noncomputable def divideRawDotRow {ι : Type} [Fintype ι] {aig : AIG α}
    {u v : (α → Bool) → ComplexWord w} {x y : ι → (α → Bool) → ComplexWord w}
    {d : (α → Bool) → BitVec w} (a : ComplexWordRef aig u) (b : ComplexWordRef aig v)
    (r : ∀ j, ComplexWordRef aig (x j)) (s : ∀ j, ComplexWordRef aig (y j))
    (q : Word aig d) (hw : 0 < w) :
    Built aig (Fintype.card ι * (192 * w ^ 2 + 266 * w)) (fun g ↦ ∀ j, ComplexWordRef g
      (fun a ↦ ComplexWord.divideRawDot [(u a, x j a), (v a, y j a)] (d a))) := by
  let e := Fintype.equivFin ι
  let p (k : Fin (Fintype.card ι)) (a : α → Bool) :=
    ComplexWord.divideRawDot [(u a, x (e.symm k) a), (v a, y (e.symm k) a)] (d a)
  let out : Built aig _ (fun g ↦ ∀ k, ComplexWordRef g (p k)) :=
    makeComplexWordFamily fun k _ h ↦
      divideRawDotTwo (a.cast h) (b.cast h) ((r (e.symm k)).cast h) ((s (e.symm k)).cast h)
        (q.cast h) hw
  refine out.map fun _ r' j ↦ ?_
  have he : p (e j) = (fun a ↦ ComplexWord.divideRawDot [(u a, x j a), (v a, y j a)] (d a)) := by
    funext a
    unfold p
    rw [e.symm_apply_apply]
  exact he ▸ r' (e j)

/-- Compile both rounded rows using one common length and three common
signed coefficients for every column. -/
noncomputable def roundedGivensRows {ι : Type} [Fintype ι] (f : ℕ)
    {u v : (α → Bool) → ComplexWord w} {x y : ι → (α → Bool) → ComplexWord w}
    (a : ComplexWordRef aig u) (b : ComplexWordRef aig v)
    (r : ∀ j, ComplexWordRef aig (x j)) (s : ∀ j, ComplexWordRef aig (y j)) (hw : 0 < w) :
    Built aig ((60 * w ^ 2 + 144 * w + (f + 2) * (51 * w ^ 2 + 58 * w)) +
      Fintype.card ι * (384 * w ^ 2 + 532 * w))
      (fun g ↦ ∀ j, ComplexWordRef g (fun a ↦ (ComplexWord.roundedGivensPair f (u a) (v a)
        (x j a) (y j a)).1) × ComplexWordRef g (fun a ↦ (ComplexWord.roundedGivensPair f (u a) (v a)
        (x j a) (y j a)).2)) := by
  let out := (givensCommonData f a b).bind fun h (d, ac, bc, bn) ↦
    (divideRawDotRow ac bc (fun j ↦ (r j).cast h) (fun j ↦ (s j).cast h) d hw).bind fun h' top ↦
      let h'' := prefix_trans h h'
      (divideRawDotRow (bn.cast h') (a.cast h'') (fun j ↦ (r j).cast h'')
        (fun j ↦ (s j).cast h'') (d.cast h') hw).map fun hf bottom ↦
          (fun j ↦ ⟨(top j).cast hf, bottom j⟩ : ∀ j,
            ComplexWordRef _ (fun a ↦
              (ComplexWord.roundedGivensPair f (u a) (v a) (x j a) (y j a)).1) ×
            ComplexWordRef _ (fun a ↦
              (ComplexWord.roundedGivensPair f (u a) (v a) (x j a) (y j a)).2))
  exact out.enlarge (by ring_nf; omega)

/-- Compile a whole rounded Givens step on a prescribed pivot, eliminated
row and column. The unchanged entries keep their original references. -/
noncomputable def roundedGivensRowStepCircuit {ι : Type} [Fintype ι] [DecidableEq ι] (f : ℕ)
    {v : ι → ι → (α → Bool) → ComplexWord w} (r : ∀ i j, ComplexWordRef aig (v i j))
    (p q k : ι) (hw : 0 < w) :
    Built aig ((60 * w ^ 2 + 144 * w + (f + 2) * (51 * w ^ 2 + 58 * w)) +
      Fintype.card ι * (384 * w ^ 2 + 532 * w))
      (fun g ↦ ∀ i j, ComplexWordRef g (fun a ↦ ComplexWord.roundedGivensRowStep f p q k
        (Matrix.of fun i j ↦ v i j a) i j)) :=
  (roundedGivensRows f (r p k) (r q k) (r p) (r q) hw).map fun h out i j ↦ by
    by_cases hp : i = p
    · simpa only [ComplexWord.roundedGivensRowStep, Matrix.of_apply, hp, ite_true] using (out j).1
    by_cases hq : i = q
    · have hqp : q ≠ p := hq ▸ hp
      simpa only [ComplexWord.roundedGivensRowStep, Matrix.of_apply, hq, ite_eq_right hqp, ite_true]
        using (out j).2
    simpa only [ComplexWord.roundedGivensRowStep, Matrix.of_apply, ite_eq_right hp, ite_eq_right hq]
      using (r i j).cast h

/-- The output references evaluate to the two rounded rows and all the
unchanged entries, with the displayed bound on newly added nodes. -/
theorem roundedGivensRowStepCircuit_correct_with_size {ι : Type} [Fintype ι] [DecidableEq ι] (f : ℕ)
    {v : ι → ι → (α → Bool) → ComplexWord w} (r : ∀ i j, ComplexWordRef aig (v i j))
    (p q k : ι) (hw : 0 < w) :
    let out := roundedGivensRowStepCircuit f r p q k hw
    out.graph.decls.size ≤ aig.decls.size +
      ((60 * w ^ 2 + 144 * w + (f + 2) * (51 * w ^ 2 + 58 * w)) +
        Fintype.card ι * (384 * w ^ 2 + 532 * w)) ∧
    ∀ a i j, (evalRefs (out.output i j).real.refs a, evalRefs (out.output i j).imag.refs a) =
      ComplexWord.roundedGivensRowStep f p q k (Matrix.of fun i j ↦ v i j a) i j :=
  ⟨(roundedGivensRowStepCircuit f r p q k hw).size_le,
    fun a i j ↦ ((roundedGivensRowStepCircuit f r p q k hw).output i j).evalRefs_eq a⟩

end MPUCircuit.ArctanCircuit
