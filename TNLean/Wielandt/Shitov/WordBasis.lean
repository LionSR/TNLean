/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Shortlex
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Lexicographic bases of spaces of matrix words

For a family in an algebra, retain a word at its length when its evaluation
does not belong to the span of the lexicographically earlier words of that
length. The retained words span and are closed under taking contiguous
factors. This is the basis construction used in Shitov's proof of the
quadratic Wielandt bound (viXra:2308.0028, §4).
-/

namespace Wielandt

variable {F R ι : Type*} [Field F] [Ring R] [Algebra F R] [LinearOrder ι]

/-- The evaluation of a word in a family of algebra elements. -/
abbrev wordEval (A : ι → R) (w : List ι) : R :=
  (w.map A).prod

/-- The span of the evaluated words strictly before a word of the same length. -/
def earlierSpan (A : ι → R) (w : List ι) : Submodule F R :=
  Submodule.span F {x | ∃ v : List ι, v.length = w.length ∧
    v < w ∧ wordEval A v = x}

/-- A basic word contributes a new direction to the span at its own length. -/
def IsBasicWord (A : ι → R) (w : List ι) : Prop :=
  wordEval A w ∉ earlierSpan (F := F) A w

/-- The evaluations of the basic words at or before a word span its evaluation. -/
theorem eval_mem_span_basicWords [WellFoundedLT ι] (A : ι → R) (w : List ι) :
    wordEval A w ∈ Submodule.span F {x | ∃ v : List ι, v.length = w.length ∧
      (v = w ∨ v < w) ∧ IsBasicWord (F := F) A v ∧
      wordEval A v = x} := by
  induction w using (List.Shortlex.wf (r := (· < · : ι → ι → Prop)) wellFounded_lt).induction with
  | h w ih =>
    by_cases hw : IsBasicWord (F := F) A w
    · exact Submodule.subset_span ⟨w, rfl, Or.inl rfl, hw, rfl⟩
    · have hmem : wordEval A w ∈ earlierSpan (F := F) A w := not_not.mp hw
      refine (Submodule.span_le.mpr ?_) hmem
      rintro _ ⟨v, hvlen, hv, rfl⟩
      refine (Submodule.span_mono ?_) (ih v (List.Shortlex.of_lex hvlen hv))
      rintro _ ⟨u, hulen, hu, hubasic, rfl⟩
      refine ⟨u, hulen.trans hvlen, Or.inr ?_, hubasic, rfl⟩
      rcases hu with rfl | hu
      · exact hv
      · exact hu.trans hv

/-- Every contiguous factor of a basic word is basic. -/
theorem IsBasicWord.of_factor {A : ι → R} {u v w : List ι}
    (h : IsBasicWord (F := F) A (u ++ v ++ w)) : IsBasicWord (F := F) A v := by
  intro hv
  apply h
  let f : R →ₗ[F] R :=
    (LinearMap.mulRight F (wordEval A w)).comp (LinearMap.mulLeft F (wordEval A u))
  have hf : (earlierSpan (F := F) A v).map f ≤ earlierSpan (F := F) A (u ++ v ++ w) := by
    rw [earlierSpan, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨v', hlen, hlt, rfl⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨u ++ v' ++ w, by simp [hlen], ?_, by simp [f, wordEval, List.prod_append, mul_assoc]⟩
    exact (List.append_right_lt_iff_of_length_eq w (by simp [hlen])).2
      (List.append_left_lt hlt)
  exact hf ⟨wordEval A v, hv, by simp [f, wordEval, List.prod_append, mul_assoc]⟩

/-- The evaluated basic words of a fixed length are linearly independent. -/
theorem linearIndepOn_basicWords (A : ι → R) (n : ℕ) :
    LinearIndepOn F (wordEval A) {w | w.length = n ∧ IsBasicWord (F := F) A w} := by
  classical
  rw [linearIndepOn_iff_linearIndepOn_finset]
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert w s hlt ih =>
    intro hs
    have hw := hs (by simp : w ∈ (↑(insert w s) : Set (List ι)))
    rw [Finset.coe_insert]
    apply (ih (fun _ hv => hs (Finset.mem_insert_of_mem hv))).insert
    refine fun h => hw.2 ((Submodule.span_mono ?_) h)
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, (hs (Finset.mem_insert_of_mem hv)).1.trans hw.1.symm, hlt v hv, rfl⟩

/-- The basic words of a given length span all evaluations at that length. -/
theorem span_basicWords_eq [WellFoundedLT ι] (A : ι → R) (n : ℕ) :
    Submodule.span F (wordEval A '' {w | w.length = n ∧ IsBasicWord (F := F) A w}) =
      Submodule.span F (wordEval A '' {w | w.length = n}) := by
  refine le_antisymm (Submodule.span_mono (Set.image_mono ?_)) ?_
  · intro w hw
    exact hw.1
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, rfl⟩
  refine (Submodule.span_mono ?_) (eval_mem_span_basicWords (F := F) A w)
  rintro _ ⟨v, hlen, _, hv, rfl⟩
  exact ⟨v, ⟨hlen.trans hw, hv⟩, rfl⟩

section WordSpan

open scoped Pointwise

omit [LinearOrder ι] in
/-- The fixed-length word span is the corresponding power of the one-letter span. -/
theorem span_evalWords_eq_pow (A : ι → R) (n : ℕ) :
    Submodule.span F (wordEval A '' {w | w.length = n}) =
      Submodule.span F (Set.range A) ^ n := by
  rw [Submodule.span_pow]
  congr 1
  induction n with
  | zero =>
    ext x
    simp [wordEval]
  | succ n ih =>
    rw [pow_succ', ← ih]
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      cases w with
      | nil => simp at hw
      | cons a w =>
        exact Set.mul_mem_mul (Set.mem_range_self a) ⟨w, by simpa using hw, rfl⟩
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨a :: w, by simpa using congrArg Nat.succ hw, rfl⟩

/-- If a positive power of a linear subspace is the full algebra, so are all
higher powers. -/
theorem submodule_pow_eq_top_of_le {S : Submodule F R} {m n : ℕ}
    (hm : 0 < m) (hfull : S ^ m = ⊤) (hle : m ≤ n) : S ^ n = ⊤ := by
  have htop : (⊤ : Submodule F R) * S = ⊤ := by
    apply top_unique
    calc
      ⊤ = S ^ m := hfull.symm
      _ = S ^ (m - 1) * S := by
        rw [← pow_succ, show m - 1 + 1 = m by omega]
      _ ≤ ⊤ * S := Submodule.smul_mono_left le_top
  induction n, hle using Nat.le_induction with
  | base => exact hfull
  | succ n _ ih => rw [pow_succ, ih, htop]

/-- The number of basic words of a fixed length equals the dimension of the
corresponding word span. -/
theorem card_basicWords [WellFoundedLT ι] [Module.Finite F R] (A : ι → R) (n : ℕ) :
    Nat.card {w : List ι // w.length = n ∧ IsBasicWord (F := F) A w} =
      Module.finrank F (Submodule.span F (Set.range A) ^ n : Submodule F R) := by
  classical
  let B := {w : List ι | w.length = n ∧ IsBasicWord (F := F) A w}
  have hli : LinearIndependent F (fun w : B => wordEval A w.1) := linearIndepOn_basicWords A n
  let : Finite B := hli.finite
  let : Fintype B := Fintype.ofFinite B
  have hset : Set.range (fun w : B => wordEval A w.1) = wordEval A '' B := by
    ext x
    exact ⟨fun ⟨w, hw⟩ => ⟨w.1, w.2, hw⟩, fun ⟨w, hw, hx⟩ => ⟨⟨w, hw⟩, hx⟩⟩
  change Nat.card B = _
  rw [Nat.card_eq_fintype_card, ← finrank_span_eq_card hli, hset]
  dsimp only [B]
  rw [span_basicWords_eq, span_evalWords_eq_pow]

end WordSpan

end Wielandt
