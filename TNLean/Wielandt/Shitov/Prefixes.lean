/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TNLean.Wielandt.Shitov.ColumnSpaces
import TNLean.Wielandt.Shitov.WordBasis

/-!
# Prefixes of long basic words

If words of length `n` span the entire endomorphism algebra, a word is
the prefix of a basic word with `n` further letters precisely when its
column space contributes to the sum of the column spaces of earlier words.
In particular, the collection of such prefixes is independent of the
length of the suffix once its word span is full.
-/

namespace Wielandt

variable {F V W ι : Type*} [Field F] [LinearOrder ι]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]

/-- The sum of the column spaces of all strictly earlier words of the same length. -/
def earlierColumns (A : ι → Module.End F V) (w : List ι) : Submodule F V :=
  ⨆ v : {v : List ι // v.length = w.length ∧ v < w}, LinearMap.range (wordEval A v.1)

/-- A word contributes a new column direction at its own length. -/
def IsPersistentPrefix (A : ι → Module.End F V) (w : List ι) : Prop :=
  ¬ LinearMap.range (wordEval A w) ≤ earlierColumns A w

variable {A : ι → Module.End F V}

omit [LinearOrder ι] [Module.Finite F V] in
/-- If the suffix words span all endomorphisms, the condition that their left
multiples lie in a given subspace holds for every left multiple. -/
theorem range_postcomp_le_of_full_suffix (P : V →ₗ[F] W) {n : ℕ}
    (hn : Submodule.span F (Set.range A) ^ n = ⊤) {T : Submodule F (V →ₗ[F] W)}
    (h : ∀ v : List ι, v.length = n → P.comp (wordEval A v) ∈ T) :
    LinearMap.range (postcomp V P) ≤ T := by
  have hs : Submodule.span F (wordEval A '' {v : List ι | v.length = n}) = ⊤ :=
    (span_evalWords_eq_pow A n).trans hn
  rw [← Submodule.map_top, ← hs, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  exact h v hv

omit [LinearOrder ι] [Module.Finite F V] in
/-- Postcomposition by a word concatenation is successive postcomposition. -/
theorem postcomp_eval_append (P : V →ₗ[F] W) (u v : List ι) :
    P.comp (wordEval A (u ++ v)) = (P.comp (wordEval A u)).comp (wordEval A v) := by
  simp [wordEval, List.prod_append, Module.End.mul_eq_comp, LinearMap.comp_assoc]

/-- If a suffix spans the full algebra, any basic word with such a suffix
has a prefix which contributes a new column direction. -/
theorem IsBasicWord.persistentPrefix_of_full_suffix {w t : List ι}
    (ht : Submodule.span F (Set.range A) ^ t.length = ⊤)
    (hw : IsBasicWord (F := F) A (w ++ t)) :
    IsPersistentPrefix A w := by
  intro h
  apply hw
  have hw' : LinearMap.range (wordEval A (w ++ t)) ≤ earlierColumns A w := by
    rw [wordEval, List.map_append, List.prod_append, Module.End.mul_eq_comp]
    exact (LinearMap.range_comp_le_range _ _).trans h
  have hmem := (mem_iSup_range_postcomp_iff
    (fun v : {v : List ι // v.length = w.length ∧ v < w} => wordEval A v.1)
    (wordEval A (w ++ t))).mpr hw'
  have hle : (⨆ v : {v : List ι // v.length = w.length ∧ v < w},
      LinearMap.range (postcomp V (wordEval A v.1))) ≤ earlierSpan (F := F) A (w ++ t) := by
    apply iSup_le
    intro v
    apply range_postcomp_le_of_full_suffix (wordEval A v.1) ht
    intro s hs
    apply Submodule.subset_span
    refine ⟨v.1 ++ s, by simp [v.2.1, hs], ?_, ?_⟩
    · exact (List.append_lt_append_iff_of_length_eq v.2.1).2 (Or.inl v.2.2)
    · simp [wordEval, List.prod_append, Module.End.mul_eq_comp]
  exact hle hmem

/-- A prefix contributing a new column direction extends to a basic word
whenever the suffix span is full. -/
theorem IsPersistentPrefix.exists_basic_append [WellFoundedLT ι] {w : List ι}
    (hw : IsPersistentPrefix A w) {n : ℕ} (hn : Submodule.span F (Set.range A) ^ n = ⊤) :
    ∃ t : List ι, t.length = n ∧ IsBasicWord (F := F) A (w ++ t) := by
  by_contra! h
  apply hw
  let H := ⨆ v : {v : List ι // v.length = w.length ∧ v < w},
    LinearMap.range (postcomp V (wordEval A v.1))
  have hrange : LinearMap.range (postcomp V (wordEval A w)) ≤ H := by
    apply range_postcomp_le_of_full_suffix _ hn
    intro s hs
    rw [show (wordEval A w).comp (wordEval A s) = wordEval A (w ++ s) by
      simp [wordEval, List.prod_append, Module.End.mul_eq_comp]]
    refine (Submodule.span_le.mpr ?_) (eval_mem_span_basicWords (F := F) A (w ++ s))
    rintro _ ⟨u, hulen, hu, hub, rfl⟩
    have hle : u ≤ w ++ s := hu.elim (fun h => h.le) le_of_lt
    let v := u.take w.length
    let t := u.drop w.length
    have hvt : v ++ t = u := List.take_append_drop _ _
    have hvlen : v.length = w.length := by
      simp only [v, List.length_take]
      rw [Nat.min_eq_left]
      simp [hulen]
    have htlen : t.length = n := by simp [t, hulen, hs]
    rw [← hvt] at hle hub ⊢
    rcases lt_trichotomy v w with hlt | heq | hgt
    · apply Submodule.mem_iSup_of_mem ⟨v, hvlen, hlt⟩
      exact ⟨wordEval A t, by simp [postcomp, LinearMap.llcomp_apply', wordEval,
        List.prod_append, Module.End.mul_eq_comp]⟩
    · rw [heq] at hub
      exact (h t htlen hub).elim
    · have hbad : w ++ s < v ++ t :=
        (List.append_lt_append_iff_of_length_eq hvlen.symm).2 (Or.inl hgt)
      exact ((not_lt_of_ge hle) hbad).elim
  have hmem : wordEval A w ∈ H := hrange ⟨1, by ext x; rfl⟩
  exact (mem_iSup_range_postcomp_iff _ _).mp hmem

/-- The column-space criterion for a prefix to have a basic extension. -/
theorem exists_basic_append_iff [WellFoundedLT ι] {w : List ι} {n : ℕ}
    (hn : Submodule.span F (Set.range A) ^ n = ⊤) :
    (∃ t : List ι, t.length = n ∧ IsBasicWord (F := F) A (w ++ t)) ↔
      IsPersistentPrefix A w := by
  constructor
  · rintro ⟨t, rfl, hb⟩
    exact hb.persistentPrefix_of_full_suffix hn
  · exact fun hw => hw.exists_basic_append hn

omit [Module.Finite F V] in
/-- Earlier words contribute only to the column space already accumulated
at a later word of the same length. -/
theorem earlierColumns_sup_le {u v : List ι} (hlen : u.length = v.length) (h : u < v) :
    earlierColumns A u ⊔ LinearMap.range (wordEval A u) ≤ earlierColumns A v := by
  let T := {w : List ι // w.length = v.length ∧ w < v}
  change _ ≤ ⨆ w : T, LinearMap.range (wordEval A w.1)
  apply sup_le
  · apply iSup_le
    intro w
    exact le_iSup (fun w : T => LinearMap.range (wordEval A w.1))
      ⟨w.1, w.2.1.trans hlen, w.2.2.trans h⟩
  · exact le_iSup (fun w : T => LinearMap.range (wordEval A w.1)) ⟨u, hlen, h⟩

/-- The persistent prefixes at a given length number at most the dimension
of the underlying space. -/
theorem card_persistentPrefixes_le (A : ι → Module.End F V) (g : ℕ) :
    Nat.card {w : List ι // w.length = g ∧ IsPersistentPrefix A w} ≤ Module.finrank F V := by
  let P := {w : List ι // w.length = g ∧ IsPersistentPrefix A w}
  let C (w : P) := earlierColumns A w.1 ⊔ LinearMap.range (wordEval A w.1)
  have hlt (w : P) : earlierColumns A w.1 < C w := by
    refine lt_of_le_of_ne le_sup_left fun he => w.2.2 ?_
    rw [he]
    exact le_sup_right
  have hpos (w : P) : 0 < Module.finrank F (C w) := by
    have h := Submodule.finrank_lt_finrank_of_lt (bot_le.trans_lt (hlt w))
    simpa using (show Module.finrank F (⊥ : Submodule F V) < _ from h)
  let f (w : P) : Fin (Module.finrank F V) :=
    ⟨Module.finrank F (C w) - 1, by
      have hle := Submodule.finrank_le (C w)
      have hp := hpos w
      omega⟩
  have hf : StrictMono f := by
    intro u v huv
    have hcomp := earlierColumns_sup_le (A := A) (u.2.1.trans v.2.1.symm) huv
    have hdim : Module.finrank F (C u) < Module.finrank F (C v) :=
      Submodule.finrank_lt_finrank_of_lt (hcomp.trans_lt (hlt v))
    have hposU := hpos u
    have hposV := hpos v
    change Module.finrank F (C u) - 1 < Module.finrank F (C v) - 1
    omega
  simpa using Nat.card_le_card_of_injective f hf.injective

end Wielandt
