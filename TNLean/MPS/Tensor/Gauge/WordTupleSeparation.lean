/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Simultaneous word spans from unequal pair lengths

To separate a family, one may first separate the smallest block in a linear relation
from each of the other blocks in that relation. This permits different word lengths for
different pairs. Only separation from blocks of equal or greater weight is needed.

The argument applies to the individual word spans, including the proper subspaces that
occur for periodic blocks. It generalizes the pairwise argument of quant-ph/0608197,
Lemma `lem:direct-sum`.
-/

@[expose] public section

namespace MPSTensor

variable {α : Type*} {r : ℕ} {dim : Fin r → ℕ}

private lemma component_mem_wordSpan (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {L : ℕ} {X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ}
    (h : X ∈ Submodule.span ℂ (Set.range (wordTuple A L))) (j : Fin r) :
    X j ∈ Kraus.wordSpan (A j) L := by
  have hle : Submodule.span ℂ (Set.range (wordTuple A L)) ≤
      (Kraus.wordSpan (A j) L).comap (LinearMap.proj j) :=
    Submodule.span_le.mpr <| by
      rintro _ ⟨w, rfl⟩
      exact Submodule.subset_span (Set.mem_range_self w)
  exact hle h

/-- Suppose the words of length `S i j` can realize any matrix in the corresponding
word span at `i` while vanishing at `j`, whenever `i ≠ j` and `w i ≤ w j`. For simultaneous
realization it suffices that the sum of these lengths for each fixed `i` is at most `L`.
Neither injectivity nor a common pair length is required. -/
theorem mem_span_wordTuple_of_pairwise (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (w : Fin r → ℕ) (S : Fin r → Fin r → ℕ)
    (hpair : ∀ i j, i ≠ j → w i ≤ w j →
      ∀ X ∈ Kraus.wordSpan (A i) (S i j),
        (X, (0 : Matrix (Fin (dim j)) (Fin (dim j)) ℂ)) ∈
          Submodule.span ℂ (Set.range fun σ : Fin (S i j) → α ↦
            (Kraus.evalWord (A i) (List.ofFn σ), Kraus.evalWord (A j) (List.ofFn σ))))
    {L : ℕ} (hL : ∀ i (s : Finset (Fin r)), i ∉ s → (∀ j ∈ s, w i ≤ w j) →
      ∑ j ∈ s, S i j ≤ L)
    (X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hX : ∀ j, X j ∈ Kraus.wordSpan (A j) L) :
    X ∈ Submodule.span ℂ (Set.range (wordTuple A L)) := by
  classical
  let W (n : ℕ) := Submodule.span ℂ (Set.range (wordTuple A n))
  -- Concatenation adds the pair lengths and preserves each zero already obtained.
  have select (i : Fin r) (s : Finset (Fin r)) (hi : i ∉ s) (hw : ∀ j ∈ s, w i ≤ w j)
      (n : ℕ) (hn : ∑ j ∈ s, S i j ≤ n) (Z) (hZ : Z ∈ Kraus.wordSpan (A i) n) :
      ∃ T ∈ W n, T i = Z ∧ ∀ j ∈ s, T j = 0 := by
    induction s using Finset.induction_on generalizing n Z with
    | empty =>
      have hlift : Kraus.wordSpan (A i) n ≤ (W n).map (LinearMap.proj i) :=
        Submodule.span_le.mpr <| by
          rintro _ ⟨σ, rfl⟩
          exact ⟨_, Submodule.subset_span ⟨σ, rfl⟩, rfl⟩
      obtain ⟨T, hT, hTi⟩ := hlift hZ
      exact ⟨T, hT, hTi, by simp⟩
    | insert j s hj ih =>
      rw [Finset.sum_insert hj] at hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show S i j ≤ n by omega)
      have hsep := hpair i j (fun e ↦ hi (e ▸ Finset.mem_insert_self j s))
        (hw j (Finset.mem_insert_self j s))
      have hlift : Submodule.span ℂ (Set.range fun σ : Fin (S i j) → α ↦
          (Kraus.evalWord (A i) (List.ofFn σ), Kraus.evalWord (A j) (List.ofFn σ))) ≤
          (W (S i j)).map ((LinearMap.proj i).prod (LinearMap.proj j)) :=
        Submodule.span_le.mpr <| by
          rintro _ ⟨σ, rfl⟩
          exact ⟨_, Submodule.subset_span ⟨σ, rfl⟩, rfl⟩
      rw [Kraus.wordSpan_add] at hZ
      refine Submodule.mul_induction_on hZ (fun P hP R hR ↦ ?_) ?_
      · obtain ⟨U, hU, hUij⟩ := hlift (hsep P hP)
        obtain ⟨hUi, hUj⟩ := Prod.ext_iff.mp hUij
        obtain ⟨V, hV, hVi, hVs⟩ := ih (fun h ↦ hi (Finset.mem_insert_of_mem h))
          (fun k hk ↦ hw k (Finset.mem_insert_of_mem hk)) m (by omega) R hR
        refine ⟨_, pointwise_mul_mem_span_wordTuple_add A hU hV, congrArg₂ _ hUi hVi, ?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact (congrArg (· * V k) hUj).trans (zero_mul _)
        · exact (congrArg (U k * ·) (hVs k hk)).trans (mul_zero _)
      · rintro _ _ ⟨U, hU, hUi, hUs⟩ ⟨V, hV, hVi, hVs⟩
        exact ⟨U + V, add_mem hU hV, congrArg₂ (· + ·) hUi hVi,
          fun k hk ↦ by rw [Pi.add_apply, hUs k hk, hVs k hk, add_zero]⟩
  by_contra h
  obtain ⟨φ, hφX, hφ⟩ := Submodule.exists_le_ker_of_notMem h
  let active (i : Fin r) := ∃ Z ∈ Kraus.wordSpan (A i) L, φ (Pi.single i Z) ≠ 0
  let s := Finset.univ.filter active
  have hs : s.Nonempty := by
    by_contra hempty
    apply hφX
    rw [← Finset.univ_sum_single X, map_sum]
    exact Finset.sum_eq_zero fun i hi ↦ by_contra fun hne ↦
      hempty ⟨i, Finset.mem_filter.mpr ⟨hi, X i, hX i, hne⟩⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s w hs
  obtain ⟨Z, hZ, hz⟩ := (Finset.mem_filter.mp hi).2
  have hw : ∀ j ∈ s.erase i, w i ≤ w j := fun j hj ↦ hmin j (Finset.mem_of_mem_erase hj)
  obtain ⟨T, hT, hTi, hTs⟩ := select i (s.erase i) (Finset.notMem_erase _ _) hw L
    (hL _ _ (Finset.notMem_erase _ _) hw) Z hZ
  have hzero : φ T = 0 := LinearMap.mem_ker.mp (hφ hT)
  rw [← Finset.univ_sum_single T, map_sum, Finset.sum_eq_single i, hTi] at hzero
  · exact hz hzero
  · intro j hj hji
    by_cases hjs : j ∈ s
    · rw [hTs j (Finset.mem_erase.mpr ⟨hji, hjs⟩), Pi.single_zero, map_zero]
    · exact by_contra fun hne ↦ hjs (Finset.mem_filter.mpr
        ⟨hj, T j, component_mem_wordSpan A hT j, hne⟩)
  · simp

end MPSTensor
