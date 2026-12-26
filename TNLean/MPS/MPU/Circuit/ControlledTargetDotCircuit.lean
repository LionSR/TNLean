/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetArctanCircuit
public import TNLean.MPS.MPU.Circuit.ControlledTargetDotProduct
import Std.Tactic.BVDecide.Normalize.BitVec

/-!
# Boolean circuits for complex fixed-point dot products

The circuit forms the exact integer products in the word ring, sums
at the product scale, then shifts both signed coordinates. A shift by
a fixed number of digits just selects existing references. Thus each
term contributes four word multiplications and four word additions or
subtractions, and the final rounding adds no conjunction nodes.

This is the dot-product circuit for Proposition `prop:controlled-approx`
of `docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Std.Internal.Sat
open scoped Std.Internal.Sat.AIG

namespace MPUCircuit.ArctanCircuit

variable {α : Type} [Hashable α] [DecidableEq α]
variable {aig : AIG α} {w : ℕ}

/-- The bit position `f + i`, limited to the last bit of a word of width `w`. -/
def shiftIndex (w f i : ℕ) : ℕ := if f + i < w then f + i else w - 1

private theorem shiftIndex_lt {w f i : ℕ} (hi : i < w) : shiftIndex w f i < w := by
  unfold shiftIndex
  split <;> omega

/-- A fixed arithmetic shift reuses the references of the input word.
Positions above its last bit copy the sign bit. -/
def Word.sshiftRight {v : (α → Bool) → BitVec w} (r : Word aig v) (f : ℕ) :
    Word aig (fun a ↦ (v a).sshiftRight f) where
  refs := ⟨Vector.ofFn fun i : Fin w ↦ r.refs.refs[shiftIndex w f i]'(by
    exact shiftIndex_lt i.isLt),
    fun hi ↦ by rw [Vector.getElem_ofFn]; apply r.refs.hrefs⟩
  correct := by
    intro a i hi
    have href : (⟨Vector.ofFn fun j : Fin w ↦ r.refs.refs[shiftIndex w f j]'(shiftIndex_lt j.isLt),
        fun hj ↦ by rw [Vector.getElem_ofFn]; apply r.refs.hrefs⟩ : AIG.RefVec aig w).get i hi =
        r.refs.get (shiftIndex w f i) (shiftIndex_lt hi) := by
      simp [AIG.RefVec.get]
    rw [href, r.correct, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
    by_cases h : f + i < w <;> simp [shiftIndex, Nat.not_le.mpr hi, h]

/-- Two certified words with a common complex-valued interpretation. -/
structure ComplexWordRef (aig : AIG α) {w : ℕ} (v : (α → Bool) → ComplexWord w) where
  real : Word aig (fun a ↦ (v a).1)
  imag : Word aig (fun a ↦ (v a).2)

/-- Evaluate both coordinate words of a certified complex number. -/
theorem ComplexWordRef.evalRefs_eq {v : (α → Bool) → ComplexWord w}
    (r : ComplexWordRef aig v) (a : α → Bool) :
    (evalRefs r.real.refs a, evalRefs r.imag.refs a) = v a := by
  exact Prod.ext (r.real.evalRefs_eq a) (r.imag.evalRefs_eq a)

/-- Carry both coordinates through a graph extension. -/
def ComplexWordRef.cast {aig' : AIG α} {v : (α → Bool) → ComplexWord w}
    (r : ComplexWordRef aig v) (h : AIG.IsPrefix aig.decls aig'.decls) : ComplexWordRef aig' v :=
  ⟨r.real.cast h, r.imag.cast h⟩

/-- Build a finite family of complex words by extending a shared graph.
The preparation of each word can reuse the original references. -/
def makeComplexWordFamily {aig : AIG α} {n cost : ℕ}
    {v : Fin n → (α → Bool) → ComplexWord w}
    (r : ∀ i g, AIG.IsPrefix aig.decls g.decls → Built g cost (fun g' ↦ ComplexWordRef g' (v i))) :
    Built aig (n * cost) (fun g ↦ ∀ i, ComplexWordRef g (v i)) :=
  match n with
  | 0 => ⟨aig, ⟨le_rfl, fun _ _ ↦ rfl⟩, by simp, fun i ↦ Fin.elim0 i⟩
  | n + 1 => by
    let out := (r 0 aig ⟨le_rfl, fun _ _ ↦ rfl⟩).bind fun h first ↦
      (makeComplexWordFamily (fun (i : Fin n) g hg ↦ r i.succ g (prefix_trans h hg))).map
        fun h' rest ↦ (Fin.cases (first.cast h') rest : ∀ i, ComplexWordRef _ (v i))
    exact out.enlarge (by rw [Nat.succ_mul, Nat.add_comm])

variable {v u : (α → Bool) → ComplexWord w}

/-- Select one of two complex words at a cost of at most six nodes per bit. -/
def complexSelect {d : (α → Bool) → Bool} (flag : Bit aig d)
    (r : ComplexWordRef aig u) (s : ComplexWordRef aig v) :
    Built aig (6 * w) (fun g ↦ ComplexWordRef g (fun a ↦ if d a then u a else v a)) :=
  ((select flag r.real s.real).bind fun h re ↦
    (select (flag.cast h) (r.imag.cast h) (s.imag.cast h)).map fun h' im ↦ by
      refine ⟨?_, ?_⟩
      · simpa only [apply_ite Prod.fst] using re.cast h'
      · simpa only [apply_ite Prod.snd] using im).enlarge (by omega)

/-- Choose between two fixed complex coefficients by reading a reference
of the input graph. This is the letter selection for a control site in
the Choi contraction, where the diagonal control bit labels both indices. -/
def complexSelectCoefficient (flag : AIG.Ref aig) (z₀ z₁ : ComplexWord w) :
    Built aig (6 * w) (fun g ↦ ComplexWordRef g
      (fun a ↦ if ⟦aig, flag, a⟧ then z₁ else z₀)) :=
  complexSelect ⟨flag, fun _ ↦ rfl⟩
    ⟨constant aig z₁.1, constant aig z₁.2⟩ ⟨constant aig z₀.1, constant aig z₀.2⟩

/-- Compile the sum of two complex words. -/
def complexAdd (r : ComplexWordRef aig u) (s : ComplexWordRef aig v) :
    Built aig (24 * w) (fun g ↦ ComplexWordRef g (fun a ↦ (u a).add (v a))) :=
  ((add r.real s.real).bind fun h re ↦
    (add (r.imag.cast h) (s.imag.cast h)).map fun h' im ↦
      (⟨re.cast h', im⟩ : ComplexWordRef _ (fun a ↦ (u a).add (v a)))).enlarge (by omega)

/-- Compile the product of two complex words at the product scale, without a shift. -/
def complexRawMul (r : ComplexWordRef aig u) (s : ComplexWordRef aig v) :
    Built aig (60 * w ^ 2 + 48 * w) (fun g ↦ ComplexWordRef g (fun a ↦ (u a).rawMul (v a))) :=
  ((mul r.real s.real).bind fun h₁ rr ↦
    (mul (r.imag.cast h₁) (s.imag.cast h₁)).bind fun h₂ ii ↦
      let h := prefix_trans h₁ h₂
      (mul (r.real.cast h) (s.imag.cast h)).bind fun h₃ ri ↦
        let h := prefix_trans h h₃
        (mul (r.imag.cast h) (s.real.cast h)).bind fun h₄ ir ↦
          let h := prefix_trans h₃ h₄
          (sub (rr.cast (prefix_trans h₂ h)) (ii.cast h)).bind fun h₅ re ↦
            (add (ri.cast (prefix_trans h₄ h₅)) (ir.cast h₅)).map fun h₆ im ↦
              (⟨re.cast h₆, im⟩ : ComplexWordRef _ (fun a ↦ (u a).rawMul (v a)))).enlarge
    (by ring_nf; omega)

/-- Compile a complex dot product and retain the integer accumulator
at the product scale for subsequent rounding or division. -/
def rawComplexDot {d : ℕ} {aig : AIG α} {u v : Fin d → (α → Bool) → ComplexWord w}
    (r : ∀ j, ComplexWordRef aig (u j)) (s : ∀ j, ComplexWordRef aig (v j)) :
    Built aig (d * (60 * w ^ 2 + 72 * w)) (fun g ↦ ComplexWordRef g
      (fun a ↦ ComplexWord.rawDot (List.ofFn fun j ↦ (u j a, v j a)))) :=
  match d with
  | 0 => by
    have h : AIG.IsPrefix aig.decls aig.decls := ⟨le_rfl, fun _ _ ↦ rfl⟩
    refine ⟨aig, h, by simp, ?_⟩
    simpa only [List.ofFn_zero, ComplexWord.rawDot] using
      (⟨constant aig (0 : BitVec w), constant aig (0 : BitVec w)⟩ :
        ComplexWordRef aig (fun _ ↦ (0, 0)))
  | d + 1 => by
    let out := (complexRawMul (r 0) (s 0)).bind fun h first ↦
      (rawComplexDot (fun j : Fin d ↦ (r j.succ).cast h)
        (fun j : Fin d ↦ (s j.succ).cast h)).bind fun h' rest ↦
          complexAdd (first.cast h') rest
    exact (out.map (fun _ t ↦ by
      simpa only [List.ofFn_succ, ComplexWord.rawDot] using t)).enlarge (by ring_nf; omega)

/-- The counted word circuit for a complex dot product of `d` terms.
The output words are interpreted after one arithmetic shift. -/
def complexDot (f : ℕ) {d : ℕ} {u v : Fin d → (α → Bool) → ComplexWord w}
    (r : ∀ j, ComplexWordRef aig (u j)) (s : ∀ j, ComplexWordRef aig (v j)) :
    Built aig (d * (60 * w ^ 2 + 72 * w)) (fun g ↦ ComplexWordRef g
      (fun a ↦ ComplexWord.dot f (List.ofFn fun j ↦ (u j a, v j a)))) :=
  (rawComplexDot r s).map fun _ t ↦ ⟨t.real.sshiftRight f, t.imag.sshiftRight f⟩

/-- Construct all rows of a rectangular matrix–vector product in one graph.
Each of the `m * d` product terms contributes at most `60 * w ^ 2 + 72 * w` nodes. -/
def complexMatVec (f : ℕ) {m d : ℕ} {aig : AIG α}
    {A : Fin m → Fin d → (α → Bool) → ComplexWord w} {x : Fin d → (α → Bool) → ComplexWord w}
    (r : ∀ i j, ComplexWordRef aig (A i j)) (s : ∀ j, ComplexWordRef aig (x j)) :
    Built aig (m * d * (60 * w ^ 2 + 72 * w)) (fun g ↦
      ∀ i, ComplexWordRef g (fun a ↦ ComplexWord.matVec f (fun i j ↦ A i j a) (fun j ↦ x j a) i)) :=
  match m with
  | 0 => ⟨aig, ⟨le_rfl, fun _ _ ↦ rfl⟩, by simp, fun i ↦ Fin.elim0 i⟩
  | m + 1 => by
    let out := (complexDot f (r 0) s).bind fun h first ↦
      (complexMatVec f (fun (i : Fin m) j ↦ (r i.succ j).cast h)
        (fun j ↦ (s j).cast h)).map fun h' rest ↦
          (Fin.cases (first.cast h') rest : ∀ i,
            ComplexWordRef _ (fun a ↦ ComplexWord.matVec f (fun i j ↦ A i j a) (fun j ↦ x j a) i))
    exact out.enlarge (by ring_nf; omega)

/-- Construct the contraction of the first `n` letter matrices in a single
Boolean graph. The count is the sum of the budgets for the individual products. -/
def complexContract (f : ℕ) {b : ℕ → ℕ}
    {A : ∀ k, Fin (b (k + 1)) → Fin (b k) → (α → Bool) → ComplexWord w}
    {x : Fin (b 0) → (α → Bool) → ComplexWord w}
    (r : ∀ k i j, ComplexWordRef aig (A k i j)) (s : ∀ j, ComplexWordRef aig (x j)) :
    (n : ℕ) → Built aig (∑ k ∈ Finset.range n, b (k + 1) * b k * (60 * w ^ 2 + 72 * w))
      (fun g ↦ ∀ i, ComplexWordRef g (fun a ↦
        ComplexWord.contract f (fun k i j ↦ A k i j a) (fun j ↦ x j a) n i))
  | 0 => ⟨aig, ⟨le_rfl, fun _ _ ↦ rfl⟩, by simp, s⟩
  | n + 1 => by
    have out := (complexContract f r s n).bind fun h running ↦
      complexMatVec f (fun i j ↦ (r n i j).cast h) running
    exact out.enlarge (by rw [Finset.sum_range_succ])

/-- At bond dimension at most `D`, the contraction circuit adds at most
`n * D^2 * (60 * w^2 + 72 * w)` nodes and computes the fixed-point contraction. -/
theorem complexContract_correct_with_size (f : ℕ) {b : ℕ → ℕ}
    {A : ∀ k, Fin (b (k + 1)) → Fin (b k) → (α → Bool) → ComplexWord w}
    {x : Fin (b 0) → (α → Bool) → ComplexWord w}
    (r : ∀ k i j, ComplexWordRef aig (A k i j)) (s : ∀ j, ComplexWordRef aig (x j))
    (n D : ℕ) (hb : ∀ k, b k ≤ D) :
    let out := complexContract f r s n
    out.graph.decls.size ≤ aig.decls.size + n * D ^ 2 * (60 * w ^ 2 + 72 * w) ∧
      ∀ a i, (evalRefs (out.output i).real.refs a, evalRefs (out.output i).imag.refs a) =
        ComplexWord.contract f (fun k i j ↦ A k i j a) (fun j ↦ x j a) n i := by
  intro out
  refine ⟨out.size_le.trans (Nat.add_le_add_left ?_ _), fun a i ↦ (out.output i).evalRefs_eq a⟩
  calc
    _ ≤ ∑ _ ∈ Finset.range n, D ^ 2 * (60 * w ^ 2 + 72 * w) := by
      apply Finset.sum_le_sum
      intro k _
      exact Nat.mul_le_mul_right _ (by simpa only [pow_two] using Nat.mul_le_mul (hb _) (hb _))
    _ = _ := by simp [Nat.mul_assoc]

end MPUCircuit.ArctanCircuit
