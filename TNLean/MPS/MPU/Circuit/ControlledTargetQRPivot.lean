/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetQRWordCircuit

/-!
# Pivot selection from represented entries

Compare squared moduli in the unsigned word ring. A scan keeps the
largest score and its index. The index is selected by the same bit
as the score, so it remains an index of a maximizing entry after
every comparison.

This realizes the numerical pivot selection in Proposition
`prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

namespace MPUCircuit

/-- Scan a nonempty family of unsigned scores, retaining its first largest
score and the word carrying its index. -/
def largestScoreWord {w : ℕ} : (n : ℕ) → (Fin (n + 1) → BitVec w) → BitVec w × BitVec w
  | 0, s => (0, s 0)
  | n + 1, s =>
    let prev := largestScoreWord n (fun i ↦ s i.castSucc)
    let last := s (Fin.last (n + 1))
    if prev.2.ult last then (BitVec.ofNat w (n + 1), last) else prev

/-- If the indices fit in a word, the scan returns a valid index attaining
the largest score. -/
theorem largestScoreWord_correct {w : ℕ} (n : ℕ) (s : Fin (n + 1) → BitVec w)
    (hw : n + 1 ≤ 2 ^ w) :
    let out := largestScoreWord n s
    ∃ i : Fin (n + 1), out.1.toNat = i.val ∧ out.2 = s i ∧ ∀ j, (s j).toNat ≤ (s i).toNat := by
  induction n with
  | zero =>
    refine ⟨0, rfl, rfl, fun j ↦ ?_⟩
    fin_cases j
    exact le_rfl
  | succ n ih =>
    let prev := largestScoreWord n (fun i ↦ s i.castSucc)
    obtain ⟨i, hi, hs, hmax⟩ := ih (fun i ↦ s i.castSucc) (by omega)
    let k := Fin.last (n + 1)
    change ∃ j, (if prev.2.ult (s k) then (BitVec.ofNat w (n + 1), s k) else prev).1.toNat = j.val ∧
      (if prev.2.ult (s k) then (BitVec.ofNat w (n + 1), s k) else prev).2 = s j ∧
      ∀ l, (s l).toNat ≤ (s j).toNat
    by_cases h : prev.2.toNat < (s k).toNat
    · have h' : prev.2.ult (s k) = true := by simpa [BitVec.ult_eq_decide_lt, BitVec.lt_def] using h
      rw [h', ite_eq_left rfl]
      refine ⟨k, ?_, rfl, fun j ↦ Fin.lastCases le_rfl (fun l ↦ ?_) j⟩
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rfl
      · exact (hmax l).trans (by simpa only [prev, hs] using h.le)
    · have h' : ¬prev.2.ult (s k) := by simpa [BitVec.ult_eq_decide_lt, BitVec.lt_def] using h
      rw [ite_eq_right h']
      refine ⟨i.castSucc, hi, hs, fun j ↦ Fin.lastCases ?_ hmax j⟩
      simpa only [prev, hs] using Nat.le_of_not_gt h

/-- Comparing the unsigned scores selects a represented entry with maximum
complex modulus, provided the scores and indices fit in the word. -/
theorem largestModulusWord_correct {w f : ℕ} (n : ℕ) (u : Fin (n + 1) → ComplexWord w)
    (hu : ∀ i, ‖(u i).decode f‖ ≤ 2) (hw : 2 * f + 2 < w) (hi : n + 1 ≤ 2 ^ w) :
    let out := largestScoreWord n (fun i ↦ (u i).modulusSqWord)
    ∃ i : Fin (n + 1), out.1.toNat = i.val ∧ ∀ j, ‖(u j).decode f‖ ≤ ‖(u i).decode f‖ := by
  intro out
  obtain ⟨i, hi', _, hm⟩ := largestScoreWord_correct n (fun i ↦ (u i).modulusSqWord) hi
  refine ⟨i, hi', fun j ↦ ?_⟩
  have he : ((u j).modulusSqWord.toNat : ℝ) ≤ ((u i).modulusSqWord.toNat : ℝ) := by
    exact_mod_cast hm j
  rw [ComplexWord.toReal_modulusSqWord _ (hu j) hw,
    ComplexWord.toReal_modulusSqWord _ (hu i) hw] at he
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((mul_le_mul_iff_of_pos_right (by positivity)).mp he)

end MPUCircuit

namespace MPUCircuit.ArctanCircuit

open Std.Internal.Sat

variable {α : Type} [Hashable α] [DecidableEq α] {w : ℕ}

/-- Compile a scan for a largest-modulus pivot. Each new candidate adds
one squared magnitude, an unsigned comparison, and two word selectors. -/
def largestModulusCircuit {aig : AIG α} {n : ℕ} {u : Fin (n + 1) → (α → Bool) → ComplexWord w}
    (r : ∀ i, ComplexWordRef aig (u i)) :
    Built aig ((n + 1) * (30 * w ^ 2 + 18 * w) + n * (12 * w)) (fun g ↦
      Word g (fun a ↦ (largestScoreWord n (fun i ↦ (u i a).modulusSqWord)).1) ×
      Word g (fun a ↦ (largestScoreWord n (fun i ↦ (u i a).modulusSqWord)).2)) :=
  match n with
  | 0 => by
    have out := (modulusSq (r 0)).map fun {g} _ score ↦
      (constant g (0 : BitVec w), score)
    simpa only [zero_add, one_mul, zero_mul, add_zero, largestScoreWord] using out
  | n + 1 => by
    let ans (a : α → Bool) := largestScoreWord (n + 1) (fun i ↦ (u i a).modulusSqWord)
    let out := (largestModulusCircuit (fun i : Fin (n + 1) ↦ r i.castSucc)).bind
      fun h₁ (bestIdx, bestScore) ↦
        (modulusSq ((r (Fin.last (n + 1))).cast h₁)).bind fun h₂ candidate ↦
          (ult (bestScore.cast h₂) candidate).bind fun h₃ wins ↦
            (select wins (constant _ (BitVec.ofNat w (n + 1)))
              (bestIdx.cast (prefix_trans h₂ h₃))).bind fun h₄ newIdx ↦
                let h := prefix_trans h₃ h₄
                (select (wins.cast h₄) (candidate.cast h) (bestScore.cast (prefix_trans h₂ h))).map
                  fun {g} h₅ newScore ↦
                    (show Word g (fun a ↦ (ans a).1) × Word g (fun a ↦ (ans a).2) from
                      ⟨by simpa only [ans, largestScoreWord, apply_ite] using newIdx.cast h₅,
                       by simpa only [ans, largestScoreWord, apply_ite] using newScore⟩)
    exact out.enlarge (by ring_nf; omega)

/-- The selected index is a valid largest-modulus pivot for the represented
entries. The graph extension and correctness are uniform in the input bits. -/
theorem largestModulusCircuit_correct {aig : AIG α} {n f : ℕ}
    {u : Fin (n + 1) → (α → Bool) → ComplexWord w} (r : ∀ i, ComplexWordRef aig (u i))
    (hu : ∀ a i, ‖(u i a).decode f‖ ≤ 2) (hw : 2 * f + 2 < w) (hi : n + 1 ≤ 2 ^ w) :
    let out := largestModulusCircuit r
    out.graph.decls.size ≤ aig.decls.size + ((n + 1) * (30 * w ^ 2 + 18 * w) + n * (12 * w)) ∧
      ∀ a, ∃ i : Fin (n + 1), (evalRefs out.output.1.refs a).toNat = i.val ∧
        ∀ j, ‖(u j a).decode f‖ ≤ ‖(u i a).decode f‖ := by
  intro out
  refine ⟨out.size_le, fun a ↦ ?_⟩
  rw [out.output.1.evalRefs_eq]
  exact largestModulusWord_correct n (fun i ↦ u i a) (hu a) hw hi

end MPUCircuit.ArctanCircuit
