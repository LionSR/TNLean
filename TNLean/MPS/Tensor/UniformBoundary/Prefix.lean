/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.List.Lex

/-!
# Residual spaces of a cyclic word function

For a cyclic function \(f\) supported on words of length \(N\), the residual
after reading \(w\) is \(v\mapsto f(wv)\). At a fixed length their span is
a physical Schmidt space. Choose a basis greedily in lexicographic order.
Every contiguous subword of a chosen word is chosen at its length, since a
linear relation at the subword extends through both contexts.

Consequently if the dimensions are bounded by \(K\), every chosen word of
length \(K^2+K\) contains two equal windows of length \(K^2\). The distance
between them will be the period of a finite-dimensional realization.
-/

@[expose] public section

noncomputable section

open Module Submodule
namespace MPSTensor.UniformBoundary

variable {d K N : ℕ}

/-- A function of finite words. -/
abbrev Series (d : ℕ) := List (Fin d) → ℂ

/-- The residual following a prefix. -/
def row (f : Series d) (w : List (Fin d)) : Series d := fun v ↦ f (w ++ v)

/-- The span of rows at one cut. -/
def rows (f : Series d) (k : ℕ) : Submodule ℂ (Series d) :=
  span ℂ (row f '' {w | w.length = k})

/-- Translate the argument by adding a word on the left. -/
def readWord (w : List (Fin d)) : End ℂ (Series d) :=
  LinearMap.funLeft ℂ ℂ (fun v ↦ w ++ v)

/-- Translate the argument by adding a word on the right. -/
def addEnd (w : List (Fin d)) : End ℂ (Series d) :=
  LinearMap.funLeft ℂ ℂ (fun v ↦ v ++ w)

variable {f : Series d} {w : List (Fin d)}

theorem readWord_row (f : Series d) (w v : List (Fin d)) :
    readWord v (row f w) = row f (w ++ v) := by
  ext t
  change f (w ++ (v ++ t)) = f ((w ++ v) ++ t)
  rw [List.append_assoc]

theorem addEnd_row (hc : ∀ x y, f (x ++ y) = f (y ++ x)) (u w : List (Fin d)) :
    addEnd u (row f w) = row f (u ++ w) := by
  ext t
  change f (w ++ (t ++ u)) = f ((u ++ w) ++ t)
  rw [← List.append_assoc, hc, List.append_assoc]

theorem readWord_addEnd (u v : List (Fin d)) (g : Series d) :
    readWord v (addEnd u g) = addEnd u (readWord v g) := by
  ext t
  change g ((v ++ t) ++ u) = g (v ++ (t ++ u))
  rw [List.append_assoc]

theorem row_mem_rows (f : Series d) (hw : w.length = N) : row f w ∈ rows f N :=
  subset_span ⟨w, hw, rfl⟩

theorem finite_words (d n : ℕ) : {w : List (Fin d) | w.length = n}.Finite := by
  refine (Set.finite_range (fun σ : Fin n → Fin d ↦ List.ofFn σ)).subset ?_
  intro w hw
  change w.length = n at hw
  subst n
  exact ⟨w.get, List.ofFn_get w⟩

instance (f : Series d) (k : ℕ) : FiniteDimensional ℂ (rows f k) :=
  FiniteDimensional.span_of_finite ℂ ((finite_words d k).image (row f))

/-- Residuals of lexicographically earlier words at the same length. -/
def earlier (f : Series d) (w : List (Fin d)) : Submodule ℂ (Series d) :=
  span ℂ (row f '' {v | v.length = w.length ∧ v < w})

/-- Words selected by the greedy choice of independent rows. -/
def chosen (f : Series d) (n : ℕ) :=
  {w : List (Fin d) | w.length = n ∧ row f w ∉ earlier f w}

private theorem earlier_le (f : Series d) (hw : w.length = N) : earlier f w ≤ rows f N := by
  refine span_le.mpr ?_
  rintro _ ⟨v, ⟨hv, _⟩, rfl⟩
  exact row_mem_rows f (hv.trans hw)

theorem span_chosen (f : Series d) (n : ℕ) : span ℂ (row f '' chosen f n) = rows f n := by
  refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
  · rintro _ ⟨w, hw, rfl⟩
    exact row_mem_rows f hw.1
  · rintro _ ⟨w, hw, rfl⟩
    by_contra hn
    let S := {v : List (Fin d) | v.length = n ∧ row f v ∉ span ℂ (row f '' chosen f n)}
    have hS : S.Finite := (finite_words d n).subset fun _ h ↦ h.1
    obtain ⟨u, ⟨hu, hnu⟩, hmin⟩ := hS.exists_minimal ⟨w, hw, hn⟩
    apply hnu
    apply subset_span
    refine ⟨u, ⟨hu, fun h ↦ hnu ?_⟩, rfl⟩
    refine (show earlier f u ≤ span ℂ (row f '' chosen f n) from span_le.mpr ?_) h
    rintro _ ⟨v, ⟨hv, hlt⟩, rfl⟩
    exact of_not_not fun h' ↦ hlt.not_ge (hmin ⟨hv.trans hu, h'⟩ hlt.le)

instance (f : Series d) (n : ℕ) : Fintype (chosen f n) :=
  ((finite_words d n).subset (show chosen f n ⊆ _ from fun _ h ↦ h.1)).fintype

/-- Record a chosen row by the number of independent rows before it. -/
theorem card_chosen_le (f : Series d) (n : ℕ) :
    Fintype.card (chosen f n) ≤ finrank ℂ (rows f n) := by
  let idx : chosen f n → Fin (finrank ℂ (rows f n)) := fun w ↦
    ⟨finrank ℂ (earlier f w), finrank_lt_finrank_of_lt
      (lt_of_le_not_ge (earlier_le f w.property.1) fun h ↦
        w.property.2 (h (row_mem_rows f w.property.1)))⟩
  have hs : StrictMono idx := by
    intro u v huv
    have := finiteDimensional_of_le (earlier_le f v.property.1)
    apply Fin.mk_lt_mk.mpr
    apply finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge (span_le.mpr ?_) ?_
    · rintro _ ⟨w, ⟨hw, hlt⟩, rfl⟩
      exact subset_span ⟨w, ⟨hw.trans (u.property.1.trans v.property.1.symm),
        hlt.trans huv⟩, rfl⟩
    · exact fun h ↦ u.property.2 (h (subset_span ⟨u, ⟨u.property.1.trans v.property.1.symm,
        huv⟩, rfl⟩))
  simpa using Fintype.card_le_of_injective idx hs.injective

/-- A relation on an interval can be used in any surrounding words. -/
theorem chosen_subword (hc : ∀ x y, f (x ++ y) = f (y ++ x)) (x w y : List (Fin d))
    (h : x ++ w ++ y ∈ chosen f N) : w ∈ chosen f w.length := by
  refine ⟨rfl, fun hw ↦ h.2 ?_⟩
  let T := readWord y ∘ₗ addEnd x
  have he (v) : T (row f v) = row f (x ++ v ++ y) := by
    simp only [T, LinearMap.comp_apply, addEnd_row hc, readWord_row]
  rw [← he]
  refine (show earlier f w ≤ (earlier f (x ++ w ++ y)).comap T from span_le.mpr ?_) hw
  rintro _ ⟨v, ⟨hv, hlt⟩, rfl⟩
  rw [SetLike.mem_coe, mem_comap, he]
  refine subset_span ⟨x ++ v ++ y, ⟨by simp [hv], ?_⟩, rfl⟩
  exact (List.append_lt_append_iff_of_length_eq (by simp [hv])).mpr
    (.inl ((List.append_lt_append_iff_of_length_eq rfl).mpr (.inr ⟨rfl, hlt⟩)))


/-- Two windows of a chosen word coincide, at distance between one and \(K\). -/
theorem repeated_window (hc : ∀ x y, f (x ++ y) = f (y ++ x))
    (hr : finrank ℂ (rows f (K ^ 2)) ≤ K) (hw : w ∈ chosen f (K ^ 2 + K)) :
    ∃ (x v : List (Fin d)) (p : ℕ), w = x ++ v ∧ 0 < p ∧ p ≤ K ∧
      K ^ 2 + p ≤ v.length ∧ v.take (K ^ 2) = (v.drop p).take (K ^ 2) := by
  have hch (i : Fin (K + 1)) : (w.drop i).take (K ^ 2) ∈ chosen f (K ^ 2) := by
    have hl := hw.1
    have h := chosen_subword hc (w.take i) ((w.drop i).take (K ^ 2))
      ((w.drop i).drop (K ^ 2)) (N := K ^ 2 + K) (by
        rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
        exact hw)
    simpa only [List.length_take, List.length_drop, min_eq_left (by omega : K ^ 2 ≤
      w.length - i)] using h
  let win : Fin (K + 1) → chosen f (K ^ 2) := fun i ↦ ⟨_, hch i⟩
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt win
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le ((card_chosen_le f _).trans hr))
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm he.symm (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm hne))
  refine ⟨w.take i, w.drop i, j - i, (List.take_append_drop _ _).symm, by omega,
    by omega, ?_, ?_⟩
  · rw [List.length_drop]
    have := hw.1
    omega
  · rw [List.drop_drop, Nat.add_sub_of_le hij.le]
    exact congrArg Subtype.val he

end MPSTensor.UniformBoundary
