/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.WordRecord.Reduction
public import QICLean.ManyBody.Sites.Support

/-!
# Reading a word from a column of spins

Read letters at occupied sites, skip holes and cancel neighbouring inverse
pairs. A local operator on the first and last `r` sites can change the
resulting word by at most `4r` end edits. The proof allows entangled vectors
supported on many configurations for each word, including Bell pairs.
See §5 of `docs/new-results/word-record-area-law.md`.
-/

@[expose] public section

open Finset Matrix ManyBody
open scoped InnerProductSpace

namespace WordRecord

variable {α V : Type*} [DecidableEq α] {R r : ℕ}

/-- A column with vacancies, read in increasing order and freely reduced. -/
def columnWord (x : Fin R → Option (α × Bool)) : List (α × Bool) :=
  FreeGroup.reduce ((List.ofFn x).filterMap id)

/-- A perturbation confined to both ends has a bound independent of column height. -/
theorem columnWord_dist_le (x y : Fin R → Option (α × Bool))
    (h : ∀ k : Fin R, r ≤ k.val → k.val + r < R → x k = y k) :
    dist (columnWord x) (columnWord y) ≤ 4 * r := by
  let m := R - r - r
  let middle (z : Fin R → Option (α × Bool)) := ((List.ofFn z).drop r).take m
  have he : middle x = middle y := by
    refine List.ext_getElem (by simp [middle]) fun i hi _ ↦ ?_
    simp only [middle, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    simp only [middle, m, List.length_take, List.length_drop, List.length_ofFn] at hi
    exact h _ (by dsimp; omega) (by dsimp; omega)
  let left (z : Fin R → Option (α × Bool)) := ((List.ofFn z).take r).filterMap id
  let right (z : Fin R → Option (α × Bool)) :=
    (((List.ofFn z).drop r).drop m).filterMap id
  have hleft (z) : (left z).length ≤ r :=
    (List.length_filterMap_le _ _).trans (List.length_take_le _ _)
  have hright (z) : (right z).length ≤ r := by
    refine (List.length_filterMap_le _ _).trans ?_
    simp only [List.length_drop, List.length_ofFn, m]
    omega
  have split (z) : columnWord z =
      FreeGroup.reduce (left z ++ (middle z).filterMap id ++ right z) := by
    simp only [left, middle, right, List.append_assoc, ← List.filterMap_append,
      List.take_append_drop, columnWord]
  rw [split x, split y, he]
  exact (dist_reduce_append_append_le _ _ _ _ _).trans (by
    have := hleft x
    have := hright x
    have := hleft y
    have := hright y
    omega)

variable [Fintype V] [DecidableEq V] {Z : V → Type*} [∀ v, Fintype (Z v)]
  [∀ v, DecidableEq (Z v)]

/-- A microscopic support condition gives the forbidden matrix elements used
in the word estimate. The local basis labels may include unobserved degrees
of freedom. -/
theorem column_inner_eq_zero {A : Matrix (Config Z) (Config Z) ℂ} {D : Finset V}
    (hA : A ∈ supportedOperators Z D) (site : Fin R → V)
    (read : ∀ k, Z (site k) → Option (α × Bool))
    (hs : ∀ k : Fin R, r ≤ k.val → k.val + r < R → site k ∉ D)
    {u v : EuclideanSpace ℂ (Config Z)} {x y : List (α × Bool)}
    (hx : ∀ σ, u σ ≠ 0 → columnWord (fun k ↦ read k (σ (site k))) = x)
    (hy : ∀ σ, v σ ≠ 0 → columnWord (fun k ↦ read k (σ (site k))) = y)
    (hd : 4 * r < dist x y) :
    ⟪u, toEuclideanLin A v⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine sum_eq_zero fun σ _ ↦ ?_
  by_cases hu : u σ = 0
  · rw [hu, inner_zero_left]
  suffices (A *ᵥ v.ofLp) σ = 0 by
    change ⟪u σ, (A *ᵥ v.ofLp) σ⟫_ℂ = 0
    rw [this, inner_zero_right]
  refine sum_eq_zero fun τ _ ↦ ?_
  by_cases hv : v τ = 0
  · rw [hv, mul_zero]
  have hne : A σ τ = 0 := by
    by_contra hn
    apply hd.not_ge
    rw [← hx σ hu, ← hy τ hv]
    refine columnWord_dist_le _ _ fun k hk hk' ↦ ?_
    exact congrArg (read k) (by
      by_contra h
      exact hn (apply_eq_zero_of_mem_supportedOperators hA (hs k hk hk') h))
  exact mul_eq_zero_of_left hne _

end WordRecord
