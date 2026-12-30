/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.RowImage
import TNLean.MPS.Transfer.Primitivity.Growth.FiniteGrowth
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Transitions between observed word spans

A letter `X` leads from observation `P` to `Q` if `PX` has the same
range as `P` and kills the kernel of `Q`. In particular, `rank P ≤ rank Q`.
Around cycles the ranks coincide, and postcomposition by `PX` sees
exactly as many dimensions as postcomposition by `Q`. This permits a
single count over all the observations.

Project argument for the absolute quantum Wielandt bound.
-/

@[expose] public section

noncomputable section

open Module LinearMap Wielandt

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {P : V →ₗ[F] W} {Q : V →ₗ[F] Z} {S : Submodule F (End F V)}
  {X : End F V}

/-- A letter identifies the row space needed at the next step, possibly
as a subspace of a larger one. -/
def Follows (P : V →ₗ[F] W) (X : End F V) (Q : V →ₗ[F] Z) : Prop :=
  range (P.comp X) = range P ∧ ker Q ≤ ker (P.comp X)

/-- Observation ranks cannot decrease along a transition. -/
theorem Follows.rank_le (h : Follows P X Q) :
    finrank F (range P) ≤ finrank F (range Q) := by
  have hm := Submodule.finrank_mono h.2
  rw [← h.1]
  have := (P.comp X).finrank_range_add_finrank_ker
  have := Q.finrank_range_add_finrank_ker
  omega

/-- For a transition of equal ranks the kernels coincide. -/
theorem Follows.ker_eq (h : Follows P X Q) (hr : finrank F (range P) = finrank F (range Q)) :
    ker Q = ker (P.comp X) := by
  apply Submodule.eq_of_le_of_finrank_le h.2
  have hh := (P.comp X).finrank_range_add_finrank_ker
  rw [h.1, hr] at hh
  have := Q.finrank_range_add_finrank_ker
  omega

/-- At equal ranks the transition identifies all projected dimensions. -/
theorem Follows.rowDim_eq (h : Follows P X Q) (hr : finrank F (range P) = finrank F (range Q))
    (S : Submodule F (End F V)) (n : ℕ) : rowDim S (P.comp X) n = rowDim S Q n := by
  have hk := h.ker_eq hr
  exact le_antisymm (rowDim_le_of_ker_le hk.le S n) (rowDim_le_of_ker_le hk.ge S n)

/-- On equal ranks the successor dimension contributes in full to the next step. -/
theorem Follows.step (h : Follows P X Q) (hx : X ∈ S) (n : ℕ)
    (hr : finrank F (range P) = finrank F (range Q)) :
    rowDim S Q n ≤ rowDim S P (n + 1) := by
  rw [← h.rowDim_eq hr S n]
  exact Submodule.finrank_mono (rowImage_le hx P n)

/-- Equality across an equal-rank transition persists under right multiplication. -/
theorem Follows.stay (h : Follows P X Q) (hx : X ∈ S) (n : ℕ)
    (hr : finrank F (range P) = finrank F (range Q))
    (he : rowDim S Q n = rowDim S P (n + 1)) : rowDim S Q (n + 1) = rowDim S P (n + 2) := by
  rw [← h.rowDim_eq hr S n] at he
  have hsub := Submodule.eq_of_le_of_finrank_le (rowImage_le hx P n) he.ge
  refine le_antisymm (h.step hx _ hr) ?_
  rw [← h.rowDim_eq hr S (n + 1)]
  exact Submodule.finrank_mono (rowImage_stable hsub.ge)

/-- Once the successor observation is full, the predecessor is full one step later. -/
theorem Follows.full (h : Follows P X Q) (hX : X ∈ S) (n : ℕ)
    (he : rowDim S Q n = finrank F V * finrank F (range Q)) :
    rowDim S P (n + 1) = finrank F V * finrank F (range P) := by
  have hh := rowDim_eq_iff.mpr (rowImage_full_of_ker_le h.2 (rowDim_eq_iff.mp he))
  rw [h.1] at hh
  exact le_antisymm (rowDim_le _ _ _)
    (hh.ge.trans (Submodule.finrank_mono (rowImage_le hX P n)))

/-- For a finite collection of nonzero observations closed under a choice
of transitions, all observed word spans are full after at most
`∑ᵢ (D rank Pᵢ − 1)` steps. Only the chosen states need to be counted. -/
theorem full_of_transitions {ι : Type*} {U : ι → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module F (U i)]
    (P : ∀ i, V →ₗ[F] U i) (hP : ∀ i, P i ≠ 0)
    (f : ι → ι) (X : ι → End F V) (hX : ∀ i, X i ∈ S)
    (ht : ∀ i, Follows (P i) (X i) (P (f i))) (hd : 2 ≤ finrank F V)
    {N : ℕ} (hN : 0 < N) (he : S ^ N = ⊤) (s : Finset ι)
    (hs : ∀ i ∈ s, f i ∈ s) (k : ℕ)
    (hk : finrank F V * ∑ i ∈ s, finrank F (range (P i)) ≤ s.card + k) :
    ∀ i ∈ s, (S ^ k).map (postcomp V (P i)) = range (postcomp V (P i)) := by
  let g (i : ι) := rowDim S (P i)
  let c (i : ι) := finrank F V * finrank F (range (P i))
  have htwo (i : ι) : 2 ≤ c i := by
    have hi := rowDim_le S (P i) 0
    rw [rowDim_zero S (hP i)] at hi
    have hpos : 0 < finrank F (range (P i)) := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hi
      omega
    exact hd.trans (Nat.le_mul_of_pos_right _ hpos)
  have hcap (i : ι) : c i ≤ c (f i) := Nat.mul_le_mul_left _ (ht i).rank_le
  have hevent (i : ι) (n : ℕ) (hn : N ≤ n) : g i n = c i := by
    apply rowDim_eq_iff.mpr
    rw [submodule_pow_eq_top_of_le hN he hn, Submodule.map_top]
  have hr (i : ι) (hi : c i = c (f i)) :
      finrank F (range (P i)) = finrank F (range (P (f i))) :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < finrank F V) hi
  rw [Finset.mul_sum] at hk
  intro i hi
  exact rowDim_eq_iff.mp (saturated_of_capacity (g := g) s hs htwo hcap
    (fun j ↦ rowDim_zero S (hP j)) (fun j ↦ rowDim_le S (P j)) hevent
    (fun j ↦ (ht j).full (hX j)) (fun j n h ↦ (ht j).step (hX j) n (hr j h))
    (fun j n h ↦ (ht j).stay (hX j) n (hr j h)) k hk i hi)

end MPSTensor.WordGrowth
