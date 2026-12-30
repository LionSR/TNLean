/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Avoiding rank loss on a pencil

A finite-dimensional range can be preserved in dimension along a
pencil outside a finite set of parameters. We use the same elementary
argument for the kernel of a maximum-rank operator and for the dimension
of a matrix centralizer.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

/-- A projection onto the image of `X` is still onto when restricted to
the image of `tX-Y`, outside a finite set. -/
theorem finite_not_surjective_on_pencil (X Y : V →ₗ[F] W)
    (p : W →ₗ[F] range X) (hp : ∀ w : range X, p w = w) :
    {t : F | ¬ Function.Surjective (p.comp (range (t • X - Y)).subtype)}.Finite := by
  obtain ⟨R, hR⟩ := X.rangeRestrict.exists_rightInverse_of_surjective X.range_rangeRestrict
  let T := (p.comp Y).comp R
  refine (Module.End.finite_spectrum T).subset ?_
  intro t ht
  by_contra h
  apply ht
  intro v
  obtain ⟨u, hu⟩ := ((End.isUnit_iff _).mp (spectrum.notMem_iff.mp h)).2 v
  refine ⟨⟨(t • X - Y) (R u), mem_range_self _ _⟩, ?_⟩
  have hru : X (R u) = u := congrArg Subtype.val (LinearMap.congr_fun hR u)
  change p (t • X (R u) - Y (R u)) = v
  rw [map_sub, map_smul, hru, hp]
  rw [Algebra.algebraMap_eq_smul_one] at hu
  exact hu

/-- The rank of `tX-Y` is at least that of `X` off a finite exceptional set. -/
theorem finite_rank_drop (X Y : V →ₗ[F] W) :
    {t : F | finrank F (range (t • X - Y)) < finrank F (range X)}.Finite := by
  obtain ⟨p, hp⟩ := (range X).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine (finite_not_surjective_on_pencil X Y p (fun u ↦ LinearMap.congr_fun hp u)).subset ?_
  exact fun _ ht hs ↦ (not_lt_of_ge (finrank_le_finrank_of_surjective hs)) ht

/-- Rank avoidance relative to the constant term of a pencil. -/
theorem finite_rank_drop_const (X Y : V →ₗ[F] W) :
    {t : F | finrank F (range (t • X - Y)) < finrank F (range Y)}.Finite := by
  refine ((finite_rank_drop Y X).image Inv.inv |>.insert 0).subset ?_
  intro t ht
  by_cases hz : t = 0
  · exact .inl hz
  refine .inr ⟨t⁻¹, ?_, inv_inv t⟩
  have he : t⁻¹ • Y - X = (-t⁻¹) • (t • X - Y) := by
    rw [neg_smul, smul_sub, inv_smul_smul₀ hz, neg_sub]
  change finrank F (range (t⁻¹ • Y - X)) < _
  rw [he, LinearMap.range_smul _ _ (by simp [hz])]
  exact ht

end MPSTensor.WordGrowth
