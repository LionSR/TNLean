/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Transition
public import QICLean.Kraus.Wielandt.Shitov.BasicPeriod
import QICLean.Kraus.Wielandt.Shitov.BasicLanguage
import QICLean.Kraus.Wielandt.Shitov.PrefixSpans
import Mathlib.Data.List.Shortlex
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Transitions on persistent heads

Use the first deterministic position of Shitov's prefix language.
If `w` has unique persistent continuation `wa` and `v` is the suffix
obtained by dropping its first letter, then `P_w A_a` has the range
of `P_w` and kills the kernel of `P_v`. Here `P_w` is evaluation
of `w` modulo the column spaces of earlier words.

Project argument using QICLean's formalization of Shitov (2026),
doi:10.1007/s00023-026-01728-6. No estimate on the terminal part of a
basic word is required.
-/

@[expose] public section

noncomputable section

open Module LinearMap Wielandt

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

open WordLanguage

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
variable {A : ι → End F V} {N h : ℕ}

/-- The new columns contributed by a head, as a map into the column quotient. -/
def headMap (A : ι → End F V) (w : List ι) :
    V →ₗ[F] (V ⧸ earlierColumns A w) :=
  (earlierColumns A w).mkQ.comp (wordEval A w)

omit [WellFoundedLT ι] [Module.Finite F V] in
/-- A persistent prefix contributes a nonzero observation. -/
theorem headMap_ne_zero {w : List ι} (hw : IsPersistentPrefix A w) :
    headMap A w ≠ 0 := by
  intro he
  apply hw
  rw [← Submodule.ker_mkQ (earlierColumns A w), range_le_ker_iff]
  exact he

omit [LinearOrder ι] [WellFoundedLT ι] [Module.Finite F V] in
/-- A positive-length identity combination forces the letters' column spaces
to span the entire space. This also applies to periodic systems. -/
theorem columns_of_one (hN : 0 < N) (he : 1 ∈ (Submodule.span F (Set.range A)) ^ N) :
    (⨆ a, range (A a)) = ⊤ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let U := ⨆ a, range (A a)
  have hc (Y : End F V) (hy : Y ∈ Submodule.span F (Set.range A)) : range Y ≤ U := by
    have h : Submodule.span F (Set.range A) ≤ ker (postcomp V U.mkQ) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, rfl⟩
      change U.mkQ.comp (A a) = 0
      rw [← range_le_ker_iff, Submodule.ker_mkQ]
      exact le_iSup (fun a ↦ range (A a)) a
    rw [← Submodule.ker_mkQ U, range_le_ker_iff]
    exact mem_ker.mp (h hy)
  rw [pow_succ'] at he
  apply top_unique
  intro x _
  suffices (1 : End F V) x ∈ U from this
  refine Submodule.mul_induction_on he (C := fun Y ↦ Y x ∈ U)
    (fun Y hy Z _ ↦ hc Y hy (mem_range_self Y (Z x))) ?_
  exact fun _ _ hs ht ↦ U.add_mem hs ht

omit [Module.Finite F V] in
private theorem range_of_persistent {u : List ι} {P : V →ₗ[F] W} {T : Submodule F W}
    (h : ∀ v : List ι, v.length = u.length → v ≤ u → IsPersistentPrefix A v →
      range (P.comp (wordEval A v)) ≤ T) :
    range (P.comp (wordEval A u)) ≤ T := by
  induction u using (List.Shortlex.wf (r := (· < · : ι → ι → Prop)) wellFounded_lt).induction with
  | h u ih =>
    by_cases hu : IsPersistentPrefix A u
    · exact h _ rfl le_rfl hu
    rw [range_comp, Submodule.map_le_iff_le_comap]
    refine (not_not.mp hu).trans (iSup_le ?_)
    rintro ⟨v, hv, hlt⟩
    rw [← Submodule.map_le_iff_le_comap, ← range_comp]
    exact ih v (List.Shortlex.of_lex hv hlt)
      (fun z hz he ↦ h z (hz.trans hv) (he.trans hlt.le))

omit [Module.Finite F V] in
private theorem range_snoc_le {w : List ι} {b : ι}
    {T : Submodule F (V ⧸ earlierColumns A w)}
    (h : ∀ v : List ι, v.length = w.length + 1 → v ≤ w ++ [b] → IsPersistentPrefix A v →
      v.take w.length = w → range ((earlierColumns A w).mkQ.comp (wordEval A v)) ≤ T) :
    range ((headMap A w).comp (A b)) ≤ T := by
  let P := (earlierColumns A w).mkQ
  have hcomp : P.comp (wordEval A (w ++ [b])) = (headMap A w).comp (A b) := by
    rw [postcomp_eval_append, show wordEval A [b] = A b by simp [wordEval]]
    rfl
  rw [← hcomp]
  refine range_of_persistent fun v hv hv' hp ↦ ?_
  simp only [List.length_append, List.length_singleton] at hv
  have hlen : (v.take w.length).length = w.length := by simp [hv]
  rcases hv'.eq_or_lt with rfl | hlt
  · exact h _ hv le_rfl hp (by simp)
  nth_rw 1 [← List.take_append_drop w.length v] at hlt
  rcases (List.append_lt_append_iff_of_length_eq hlen).mp hlt with hl | ⟨hl, _⟩
  · nth_rw 1 [← List.take_append_drop w.length v]
    rw [postcomp_eval_append, earlierColumns_mkQ_comp_eval_eq_zero hlen hl, zero_comp, range_zero]
    exact bot_le
  exact h _ hv hv' hp hl

omit [Module.Finite F V] [WellFoundedLT ι] in
private theorem span_snoc (he : (⨆ a, range (A a)) = ⊤) {w : List ι}
    {T : Submodule F (V ⧸ earlierColumns A w)}
    (h : ∀ b, range ((headMap A w).comp (A b)) ≤ T) : range (headMap A w) ≤ T := by
  rw [← Submodule.map_top, ← he, Submodule.map_le_iff_le_comap]
  refine iSup_le fun b ↦ ?_
  rw [← Submodule.map_le_iff_le_comap, ← range_comp]
  exact h b

omit [Module.Finite F V] in
/-- Every persistent head has a persistent one-letter extension when the
column spaces of the letters span. -/
theorem extend_head (he : (⨆ a, range (A a)) = ⊤) {w : List ι}
    (hw : IsPersistentPrefix A w) : ∃ a, IsPersistentPrefix A (w ++ [a]) := by
  by_contra! hc
  apply headMap_ne_zero hw
  apply range_eq_bot.mp
  refine bot_unique (span_snoc he fun b ↦ range_snoc_le fun v hv _ hp htake ↦ ?_)
  have hl : (v.drop w.length).length = 1 := by simp [hv]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hl
  have heq := List.take_append_drop w.length v
  rw [htake, ha] at heq
  exact False.elim (hc a (heq.symm ▸ hp))

omit [Module.Finite F V] [WellFoundedLT ι] in
private theorem unique_snoc {w v : List ι} {a : ι}
    (ha : IsPersistentPrefix A (w ++ [a]))
    (hs : Steady {t | IsPersistentPrefix A t} w.length (w.length + 1))
    (hv : v.length = w.length + 1) (hp : IsPersistentPrefix A v) (ht : v.take w.length = w) :
    v = w ++ [a] := by
  have he := steady_iff.mp hs v ⟨hv, hp⟩ (w ++ [a]) ⟨by simp, ha⟩ (by simp [ht])
  rwa [List.take_of_length_le hv.le, List.take_of_length_le (by simp)] at he

omit [Module.Finite F V] in
private theorem range_snoc (he : (⨆ a, range (A a)) = ⊤)
    {w : List ι} {a : ι} (ha : IsPersistentPrefix A (w ++ [a]))
    (hs : Steady {t | IsPersistentPrefix A t} w.length (w.length + 1)) :
    range ((headMap A w).comp (A a)) = range (headMap A w) := by
  refine le_antisymm (range_comp_le_range _ _)
    (span_snoc he fun b ↦ range_snoc_le fun v hv _ hp ht ↦ ?_)
  rw [unique_snoc ha hs hv hp ht, postcomp_eval_append,
    show wordEval A [a] = A a by simp [wordEval]]
  exact le_rfl

omit [Module.Finite F V] in
private theorem kill_earlier_snoc {w : List ι} {a : ι} (ha : IsPersistentPrefix A (w ++ [a]))
    (hs : Steady {t | IsPersistentPrefix A t} w.length (w.length + 1))
    {u : List ι} (hl : u.length = w.length + 1) (hu : u < w ++ [a]) :
    (earlierColumns A w).mkQ.comp (wordEval A u) = 0 := by
  apply range_eq_bot.mp
  refine bot_unique (range_of_persistent fun v hv he hp ↦ ?_)
  have hlen : (v.take w.length).length = w.length := by simp [hv, hl]
  have hlt := he.trans_lt hu
  have hl' := hlt
  nth_rw 1 [← List.take_append_drop w.length v] at hlt
  rcases (List.append_lt_append_iff_of_length_eq hlen).mp hlt with h | ⟨h, _⟩
  · nth_rw 1 [← List.take_append_drop w.length v]
    rw [postcomp_eval_append, earlierColumns_mkQ_comp_eval_eq_zero hlen h, zero_comp, range_zero]
  exact (hl'.ne (unique_snoc ha hs (hv.trans hl) hp h)).elim

omit [Module.Finite F V] in
/-- The suffix reached by the unique persistent extension is a valid
successor observation in the dimension count. -/
theorem follows_drop (he : (⨆ a, range (A a)) = ⊤)
    {w : List ι} {a : ι} (ha : IsPersistentPrefix A (w ++ [a]))
    (hs : Steady {t | IsPersistentPrefix A t} w.length (w.length + 1)) :
    Follows (headMap A w) (A a) (headMap A ((w ++ [a]).drop 1)) := by
  refine ⟨range_snoc he ha hs, ?_⟩
  let v := (w ++ [a]).drop 1
  let b := (w ++ [a]).take 1
  have hv : b ++ v = w ++ [a] := List.take_append_drop _ _
  have hlen : b.length + v.length = w.length + 1 := by rw [← List.length_append, hv]; simp
  let P := (earlierColumns A w).mkQ.comp (wordEval A b)
  have hk : earlierColumns A v ≤ ker P := by
    apply iSup_le
    rintro ⟨u, hu, ht⟩
    rw [range_le_ker_iff]
    have ht' : b ++ u < w ++ [a] := hv ▸ List.append_left_lt (l₁ := b) ht
    exact (postcomp_eval_append _ _ _).symm.trans
      (kill_earlier_snoc ha hs (by simp [hu, hlen]) ht')
  have hcomp : (headMap A w).comp (A a) = P.comp (wordEval A v) := by
    change (headMap A w).comp (A a) =
      ((earlierColumns A w).mkQ.comp (wordEval A b)).comp (wordEval A v)
    rw [← postcomp_eval_append, hv, postcomp_eval_append, headMap]
    simp only [wordEval, List.map_singleton, List.prod_singleton]
  rw [hcomp]
  intro x hx
  have hx' : wordEval A v x ∈ ker (earlierColumns A v).mkQ := mem_ker.mpr (mem_ker.mp hx)
  rw [Submodule.ker_mkQ] at hx'
  exact mem_ker.mpr (mem_ker.mp (hk hx'))

omit [Module.Finite F V] in
/-- Every letter earlier than the unique continuation is killed,
even before taking the next column quotient. -/
theorem headMap_comp_of_lt
    {w : List ι} {a b : ι} (ha : IsPersistentPrefix A (w ++ [a]))
    (hs : Steady {t | IsPersistentPrefix A t} w.length (w.length + 1))
    (hb : b < a) : (headMap A w).comp (A b) = 0 := by
  have h := kill_earlier_snoc (u := w ++ [b]) ha hs (by simp)
    (List.append_left_lt (List.cons_lt_cons_iff.mpr (.inl hb)))
  rw [postcomp_eval_append, show wordEval A [b] = A b by simp [wordEval]] at h
  exact h

end MPSTensor.WordGrowth
