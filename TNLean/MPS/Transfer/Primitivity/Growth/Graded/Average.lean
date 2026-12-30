/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Graded.Observation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# One dimensional budget for a full period of words

Even after observation by a persistent head, the exact-length word
spaces in any window of `m` consecutive lengths form a direct sum.
This divides the available dimension per step by the period on cycles.

Project result.
-/

@[expose] public section

noncomputable section

open Module LinearMap Wielandt

namespace MPSTensor.WordGrowth.Graded

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {m n : ℕ} {S : Submodule F (End F V)}

namespace Resolution

variable {ι : Type*} [LinearOrder ι] {A : ι → End F V} {w : List ι} {h : ℕ}
variable (r : Resolution (Submodule.span F (Set.range A)) m)

include r

private theorem independent (w : List ι) {k : ℕ} (hk : k < m) :
    let S := Submodule.span F (Set.range A)
    let P := postcomp V (headMap A w)
    (∑ j ∈ Finset.range k, S ^ (n + j)).map P ⊓ (S ^ (n + k)).map P = ⊥ := by
  intro S P
  have hle : (∑ j ∈ Finset.range k, S ^ (n + j)) ≤ ker (r.proj (n + k)) := by
    refine Finset.sum_induction _ (fun U ↦ U ≤ ker (r.proj (n + k)))
      (fun _ _ ha hb ↦ sup_le ha hb) bot_le ?_
    intro j hj Y hy
    have := Finset.mem_range.mp hj
    exact mem_ker.mpr (r.separate (by omega) (by omega) hy)
  apply bot_unique
  rintro _ ⟨⟨X, hx, he⟩, ⟨Y, hy, rfl⟩⟩
  have h := r.observe (w := w) (Y := X) (Z := Y) he (n + k)
  rw [mem_ker.mp (hle hx), comp_zero, r.fixed hy] at h
  exact (Submodule.mem_bot F).mpr h.symm

/-- Exact additivity of observed dimensions on an interval of at most one period. -/
theorem finrank_window (w : List ι) (n : ℕ) {k : ℕ} (hk : k ≤ m) :
    let S := Submodule.span F (Set.range A)
    finrank F ((∑ j ∈ Finset.range k, S ^ (n + j)).map (postcomp V (headMap A w))) =
      ∑ j ∈ Finset.range k, rowDim S (headMap A w) (n + j) := by
  intro S
  induction k with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty, Submodule.zero_eq_bot]
    apply Submodule.finrank_eq_zero.mpr
    apply bot_unique
    rintro _ ⟨Y, hy, rfl⟩
    rw [(Submodule.mem_bot F).mp hy, map_zero]
    exact Submodule.zero_mem _
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Submodule.add_eq_sup, Submodule.map_sup]
    have he := Submodule.finrank_sup_add_finrank_inf_eq
      ((∑ j ∈ Finset.range k, S ^ (n + j)).map (postcomp V (headMap A w)))
      ((S ^ (n + k)).map (postcomp V (headMap A w)))
    rw [r.independent (n := n) w hk, Submodule.finrank_eq_zero.mpr rfl,
      add_zero, ih (by omega)] at he
    exact he

/-- A full period of observations costs at most one copy of the unrestricted
observation space, regardless of the first length. -/
theorem sum_rowDim_le (w : List ι) (n : ℕ) :
    ∑ j ∈ Finset.range m, rowDim (Submodule.span F (Set.range A)) (headMap A w) (n + j) ≤
      finrank F V * finrank F (range (headMap A w)) := by
  rw [← r.finrank_window w n le_rfl, ← finrank_postcomp_range]
  exact Submodule.finrank_mono map_le_range

end Resolution

end MPSTensor.WordGrowth.Graded
