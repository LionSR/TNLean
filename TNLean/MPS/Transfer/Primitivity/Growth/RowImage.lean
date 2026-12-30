/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.Wielandt.Shitov.HeadQuotients
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Exact word spans seen through a linear map

For an observation `P : V → W` we count the independent maps `PX`,
`X ∈ S^n`. The capacity is `dim V · rank P`. A letter `A ∈ S`
gives `PA S^n ⊆ P S^(n+1)`. If this inclusion is an equality at
one length, it remains so at every larger length by right multiplication.

Project argument using the column quotients of Shitov (2026),
doi:10.1007/s00023-026-01728-6, in QICLean.
-/

@[expose] public section

noncomputable section

open Module LinearMap Wielandt

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

/-- The dimension of the exact length-`n` word span after postcomposition. -/
def rowDim (S : Submodule F (End F V)) (P : V →ₗ[F] W) (n : ℕ) : ℕ :=
  finrank F ((S ^ n).map (postcomp V P))

variable {P : V →ₗ[F] W} {Q : V →ₗ[F] Z} {S : Submodule F (End F V)}
  {X : End F V} {n : ℕ}

/-- If `P` kills every vector killed by `Q`, then knowing `QY`
determines `PY` for every word combination `Y`. -/
theorem rowDim_le_of_ker_le (h : ker Q ≤ ker P) (S : Submodule F (End F V)) (n : ℕ) :
    rowDim S P n ≤ rowDim S Q n := by
  let T := S ^ n
  have hle : ker ((postcomp V Q).comp T.subtype) ≤ ker ((postcomp V P).comp T.subtype) := by
    intro Y hY
    rw [mem_ker] at hY ⊢
    ext x
    exact (mem_ker.mp (h (show Y.val x ∈ ker Q from
      mem_ker.mpr (LinearMap.congr_fun hY x))))
  have h₁ := ((postcomp V P).comp T.subtype).finrank_range_add_finrank_ker
  have h₂ := ((postcomp V Q).comp T.subtype).finrank_range_add_finrank_ker
  rw [range_comp, Submodule.range_subtype] at h₁ h₂
  have := Submodule.finrank_mono hle
  unfold rowDim
  change finrank F (T.map (postcomp V P)) ≤ finrank F (T.map (postcomp V Q))
  omega

/-- The exact dimension of the unrestricted observation space. -/
theorem finrank_postcomp_range (P : V →ₗ[F] W) :
    finrank F (range (postcomp V P)) = finrank F V * finrank F (range P) := by
  have hi : Function.Injective (postcomp V P.range.subtype) := by
    intro a b h
    ext x
    exact LinearMap.congr_fun h x
  obtain ⟨R, hR⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  have hs : range (postcomp V P.rangeRestrict) = ⊤ := by
    apply range_eq_top.mpr
    intro Y
    exact ⟨R.comp Y, by rw [postcomp, llcomp_apply', ← LinearMap.comp_assoc, hR, id_comp]⟩
  have he : postcomp V P = (postcomp V P.range.subtype).comp (postcomp V P.rangeRestrict) := by
    rw [postcomp_comp, subtype_comp_rangeRestrict]
  rw [he, range_comp, hs, Submodule.map_top, finrank_range_of_inj hi, finrank_linearMap]

/-- Saturation in restriction to `P` is detected by dimension alone. -/
theorem rowDim_eq_iff :
    rowDim S P n = finrank F V * finrank F (range P) ↔
      (S ^ n).map (postcomp V P) = range (postcomp V P) := by
  rw [← finrank_postcomp_range P]
  exact ⟨fun h ↦ Submodule.eq_of_le_of_finrank_le map_le_range h.ge,
    fun h ↦ by rw [rowDim, h]⟩

/-- The available dimension in every projected word span. -/
theorem rowDim_le (S : Submodule F (End F V)) (P : V →ₗ[F] W) (n : ℕ) :
    rowDim S P n ≤ finrank F V * finrank F (range P) := by
  rw [← finrank_postcomp_range P]
  exact Submodule.finrank_mono map_le_range

section
omit [Module.Finite F V]

/-- The empty product contributes one independent map to every nonzero observation. -/
theorem rowDim_zero (S : Submodule F (End F V)) (hP : P ≠ 0) : rowDim S P 0 = 1 := by
  rw [rowDim, pow_zero, Submodule.one_eq_span_one_set]
  change finrank F ((Submodule.span F {1}).map (postcomp V P)) = 1
  rw [Submodule.map_span, Set.image_singleton, show postcomp V P 1 = P by ext; rfl]
  exact finrank_span_singleton hP

/-- Prepending one prescribed letter produces a subspace of the next observation. -/
theorem rowImage_le (hX : X ∈ S) (P : V →ₗ[F] W) (n : ℕ) :
    (S ^ n).map (postcomp V (P.comp X)) ≤ (S ^ (n + 1)).map (postcomp V P) := by
  rintro _ ⟨Y, hY, rfl⟩
  exact ⟨X * Y, by rw [pow_succ']; exact Submodule.mul_mem_mul hX hY, rfl⟩

/-- If prepending `X` already accounts for the entire observed space,
the same is true one step later. -/
theorem rowImage_stable
    (h : (S ^ (n + 1)).map (postcomp V P) ≤ (S ^ n).map (postcomp V (P.comp X))) :
    (S ^ (n + 1 + 1)).map (postcomp V P) ≤
      (S ^ (n + 1)).map (postcomp V (P.comp X)) := by
  rintro _ ⟨Y, hY, rfl⟩
  rw [pow_succ] at hY
  let T := (S ^ (n + 1)).map (postcomp V (P.comp X))
  refine Submodule.mul_induction_on hY (C := fun Y ↦ postcomp V P Y ∈ T) ?_ ?_
  · intro A hA B hB
    obtain ⟨C, hC, hc⟩ := h (Submodule.mem_map_of_mem hA)
    exact ⟨C * B, by rw [pow_succ]; exact Submodule.mul_mem_mul hC hB,
      congrArg (fun L : V →ₗ[F] W ↦ L.comp B) hc⟩
  · intro A B ha hb
    rw [map_add]
    exact T.add_mem ha hb

/-- A saturated observation remains saturated after passing to a coarser quotient. -/
theorem rowImage_full_of_ker_le (h : ker Q ≤ ker P)
    (hQ : (S ^ n).map (postcomp V Q) = range (postcomp V Q)) :
    (S ^ n).map (postcomp V P) = range (postcomp V P) := by
  refine le_antisymm map_le_range ?_
  rintro _ ⟨Y, rfl⟩
  obtain ⟨A, hA, ha⟩ := hQ.symm ▸ LinearMap.mem_range_self (postcomp V Q) Y
  refine ⟨A, hA, ?_⟩
  ext x
  have hx : A x - Y x ∈ ker Q := by
    rw [mem_ker, map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun ha x)
  change P (A x) = P (Y x)
  rw [← sub_eq_zero, ← map_sub]
  exact mem_ker.mp (h hx)

end

end MPSTensor.WordGrowth
