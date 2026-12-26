/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Lean.Elab.Tactic.Omega
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

/-!
# Charges of words in the three-letter fifth-root Weyl example

The three letters have charges `(1,0)`, `(0,1)` and `(-1,-1)` modulo five. The words of `n`
letters reach every charge when `n ≥ 8`, exactly the nonzero charges when `n = 7`, and every charge
outside `(0,4)`, `(1,1)`, `(4,0)` when `n = 6`. These are statements about finite words only.

Source context: the finite-prefix obligation in SPWC10, arXiv:0909.5347,
Theorem 5, main.tex lines 850--880. The construction is audited in
`docs/audits/2026-10-29_weyl_short_volume_candidate.md`.
-/

@[expose] public section

namespace MPSTensor.ShortMomentum

/-- The two virtual Weyl charges of the physical letter counts. -/
def countCharge (a b c : ℕ) : ZMod 5 × ZMod 5 :=
  ((a : ZMod 5) - c, (b : ZMod 5) - c)

/-- The charge of a three-letter physical word. -/
def wordCharge (w : List (Fin 3)) : ZMod 5 × ZMod 5 :=
  countCharge (w.count 0) (w.count 1) (w.count 2)

/-- The three physical letters carry the three cyclic Weyl charges. -/
def letterCharge : Fin 3 → ZMod 5 × ZMod 5 := ![(1, 0), (0, 1), (-1, -1)]

/-- Concatenation adds the virtual charge. -/
theorem wordCharge_append (u v : List (Fin 3)) :
    wordCharge (u ++ v) = wordCharge u + wordCharge v := by
  apply Prod.ext <;> dsimp [wordCharge, countCharge] <;>
    simp only [List.count_append, Nat.cast_add] <;> ring

/-- Charge addition agrees with the letter counts. -/
theorem wordCharge_cons (i : Fin 3) (w : List (Fin 3)) :
    wordCharge (i :: w) = letterCharge i + wordCharge w := by
  fin_cases i <;> apply Prod.ext <;>
    simp [wordCharge, countCharge, letterCharge] <;> ring

@[simp] theorem wordCharge_singleton (i : Fin 3) : wordCharge [i] = letterCharge i := by
  rw [wordCharge_cons]
  simp [wordCharge, countCharge]

/-- The three letter counts sum to the word length. -/
theorem sum_letter_counts (w : List (Fin 3)) :
    w.count 0 + w.count 1 + w.count 2 = w.length := by
  induction w with
  | nil => simp
  | cons i w ih => fin_cases i <;> simp <;> omega

/-- No word of seven letters has charge zero: seven is neither a multiple of five nor the sum of
three equal residues below five and a multiple of five. -/
theorem wordCharge_ne_zero_of_length_seven {w : List (Fin 3)} (hw : w.length = 7) :
    wordCharge w ≠ 0 := by
  intro h
  have ha : (w.count 0 : ZMod 5) = w.count 2 := sub_eq_zero.mp (congrArg Prod.fst h)
  have hb : (w.count 1 : ZMod 5) = w.count 2 := sub_eq_zero.mp (congrArg Prod.snd h)
  have h₁ := (ZMod.natCast_eq_natCast_iff' _ _ 5).mp ha
  have h₂ := (ZMod.natCast_eq_natCast_iff' _ _ 5).mp hb
  have := sum_letter_counts w
  omega

/-- The charges reached by words of `n ≥ 6` letters: at six letters the charges `(0,4)`, `(1,1)`
and `(4,0)` are missing, at seven letters only the zero charge is. -/
def IsReached (n : ℕ) (p : ZMod 5 × ZMod 5) : Prop :=
  (n = 6 → p ∉ ({(0, 4), (1, 1), (4, 0)} : Finset (ZMod 5 × ZMod 5))) ∧ (n = 7 → p ≠ 0)

/-- Every charge that is not missing is the charge of a word of the given length. At six letters
the letter counts are found by inspection; a longer word starts with a letter whose removal leaves
a charge that is again not missing. -/
theorem exists_word_of_isReached {n : ℕ} (hn : 6 ≤ n) {p : ZMod 5 × ZMod 5}
    (hp : IsReached n p) : ∃ w : List (Fin 3), w.length = n ∧ wordCharge w = p := by
  induction n, hn using Nat.le_induction generalizing p with
  | base =>
    have h : ∀ p ∉ ({(0, 4), (1, 1), (4, 0)} : Finset (ZMod 5 × ZMod 5)),
        ∃ a b : Fin 7, a.val + b.val ≤ 6 ∧ countCharge a b (6 - a - b) = p := by decide
    obtain ⟨a, b, hab, rfl⟩ := h p (hp.1 rfl)
    refine ⟨List.replicate a 0 ++ List.replicate b 1 ++ List.replicate (6 - a - b) 2, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]
      omega
    · simp [wordCharge, List.count_replicate]
  | succ n hn ih =>
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, IsReached n (p - letterCharge i) := by
      by_cases hn6 : n = 6
      · have h : ∀ p : ZMod 5 × ZMod 5, p ≠ 0 → ∃ i, p - letterCharge i ∉
            ({(0, 4), (1, 1), (4, 0)} : Finset (ZMod 5 × ZMod 5)) := by decide
        obtain ⟨i, hi⟩ := h p (hp.2 (by omega))
        exact ⟨i, fun _ ↦ hi, by omega⟩
      · have h : ∀ p : ZMod 5 × ZMod 5, ∃ i, p - letterCharge i ≠ 0 := by decide
        obtain ⟨i, hi⟩ := h p
        exact ⟨i, by omega, fun _ ↦ hi⟩
    obtain ⟨w, hw, hc⟩ := ih hi
    exact ⟨i :: w, by rw [List.length_cons, hw], by rw [wordCharge_cons, hc, add_sub_cancel]⟩

/-- Every charge is reached at each length at least eight. -/
theorem exists_word_of_eight_le_of_charge (n : ℕ) (hn : 8 ≤ n) (p : ZMod 5 × ZMod 5) :
    ∃ w : List (Fin 3), w.length = n ∧ wordCharge w = p :=
  exists_word_of_isReached (by omega) ⟨by omega, by omega⟩

/-- The configurations of `n` sites reach the same charges as the words of `n` letters. -/
theorem exists_config_of_isReached {n : ℕ} (hn : 6 ≤ n) {p : ZMod 5 × ZMod 5}
    (hp : IsReached n p) : ∃ σ : Fin n → Fin 3, wordCharge (List.ofFn σ) = p := by
  obtain ⟨w, rfl, hc⟩ := exists_word_of_isReached hn hp
  exact ⟨w.get, by rw [List.ofFn_get, hc]⟩

end MPSTensor.ShortMomentum
