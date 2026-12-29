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

private theorem same_head (hN : 0 < N) (he : Submodule.span F (Set.range A) ^ N = ⊤)
    {w : List ι} {a : ι} (ha : IsPersistentPrefix A (w ++ [a]))
    (hs : Steady {t | IsPersistentPrefix A t} w.length (w.length + 1)) {q : ℕ}
    (hq : w.length + 1 + N ≤ q)
    {y : List ι} (hy : y ∈ wordsAt {t | IsBasicWord (F := F) A t} q)
    (hw : y.take w.length = w) :
    y.take (w.length + 1) = w ++ [a] := by
  have hv : y.take (w.length + 1) ∈ heads {t | IsBasicWord (F := F) A t} q (w.length + 1) :=
    ⟨y, hy, rfl⟩
  rw [heads_basicWords_eq (by omega) (submodule_pow_eq_top_of_le hN he (by omega))] at hv
  have hh := steady_iff.mp hs (y.take (w.length + 1)) hv (w ++ [a]) ⟨by simp, ha⟩
    (by simp [List.take_take, hw])
  rw [List.take_of_length_le (show (w ++ [a]).length ≤ w.length + 1 by simp)] at hh
  simpa [List.take_take] using hh

private theorem range_snoc (hN : 0 < N) (he : Submodule.span F (Set.range A) ^ N = ⊤)
    {w : List ι} {a : ι} (ha : IsPersistentPrefix A (w ++ [a]))
    (hs : Steady {t | IsPersistentPrefix A t} w.length (w.length + 1)) :
    range ((headMap A w).comp (A a)) = range (headMap A w) := by
  have hh := postcomp_map_eq_range_of_common_prefix (A := A) (e := N)
    (earlierColumns A w).mkQ (w := w) (u := w ++ [a]) ⟨_, rfl⟩
    (submodule_pow_eq_top_of_le hN he (by simp; omega))
    (fun _ hv h ↦ earlierColumns_mkQ_comp_eval_eq_zero hv h)
    (fun _ hy hw ↦ by simpa using same_head hN he ha hs (by simp) hy hw)
  rw [postcomp_eval_append, show wordEval A [a] = A a by simp [wordEval]] at hh
  have hm : headMap A w ∈ range (postcomp V (headMap A w)) := ⟨1, rfl⟩
  rw [headMap, ← hh] at hm
  obtain ⟨Y, _, hy⟩ := hm
  exact le_antisymm (range_comp_le_range _ _) (by
    rintro _ ⟨v, rfl⟩
    exact ⟨Y v, LinearMap.congr_fun hy v⟩)

private theorem kill_earlier_snoc (hN : 0 < N) (he : Submodule.span F (Set.range A) ^ N = ⊤)
    {w : List ι} {a : ι} (ha : IsPersistentPrefix A (w ++ [a]))
    (hs : Steady {t | IsPersistentPrefix A t} w.length (w.length + 1))
    {u : List ι} (hl : u.length = w.length + 1) (hu : u < w ++ [a]) :
    (earlierColumns A w).mkQ.comp (wordEval A u) = 0 := by
  have hlen : (u.take w.length).length = w.length := by simp [hl]
  have hlt := hu
  nth_rw 1 [← List.take_append_drop w.length u] at hlt
  rcases (List.append_lt_append_iff_of_length_eq hlen).mp hlt with h | ⟨h, _⟩
  · nth_rw 1 [← List.take_append_drop w.length u]
    rw [postcomp_eval_append, earlierColumns_mkQ_comp_eval_eq_zero hlen h, zero_comp]
  · refine comp_eval_eq_zero_of_earlier_prefix (A := A) (earlierColumns A w).mkQ
      (w := w) (by omega) he h (fun _ hv ht ↦ earlierColumns_mkQ_comp_eval_eq_zero hv ht) ?_
    intro y hy hw
    rw [hl, same_head hN he ha hs (by omega) hy hw]
    exact hu

/-- The suffix reached by the unique persistent extension is a valid
successor observation in the dimension count. -/
theorem follows_drop (hN : 0 < N) (he : Submodule.span F (Set.range A) ^ N = ⊤)
    {w : List ι} {a : ι} (ha : IsPersistentPrefix A (w ++ [a]))
    (hs : Steady {t | IsPersistentPrefix A t} w.length (w.length + 1)) :
    Follows (headMap A w) (A a) (headMap A ((w ++ [a]).drop 1)) := by
  refine ⟨range_snoc hN he ha hs, ?_⟩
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
      (kill_earlier_snoc hN he ha hs (by simp [hu, hlen]) ht')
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

/-- Every letter earlier than the unique continuation is killed,
even before taking the next column quotient. -/
theorem headMap_comp_of_lt (hN : 0 < N) (he : Submodule.span F (Set.range A) ^ N = ⊤)
    {w : List ι} {a b : ι} (ha : IsPersistentPrefix A (w ++ [a]))
    (hs : Steady {t | IsPersistentPrefix A t} w.length (w.length + 1))
    (hb : b < a) : (headMap A w).comp (A b) = 0 := by
  have h := kill_earlier_snoc (u := w ++ [b]) hN he ha hs (by simp)
    (List.append_left_lt (List.cons_lt_cons_iff.mpr (.inl hb)))
  rw [postcomp_eval_append, show wordEval A [b] = A b by simp [wordEval]] at h
  exact h

end MPSTensor.WordGrowth
