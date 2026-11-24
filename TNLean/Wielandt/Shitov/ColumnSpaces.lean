/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Column spaces and left multiplication

A sum of spaces of left multiples is determined by the corresponding sum of
column spaces. We express the statement for linear maps, so it can be applied
after taking a quotient of the codomain.
-/

namespace Wielandt

variable {F U V W : Type*} [Field F]
variable [AddCommGroup U] [Module F U] [Module.Finite F U]
variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- Postcomposition with a fixed linear map. -/
abbrev postcomp (U : Type*) [AddCommGroup U] [Module F U] (a : V →ₗ[F] W) :
    (U →ₗ[F] V) →ₗ[F] (U →ₗ[F] W) :=
  LinearMap.llcomp F U V W a

/-- A sum of spaces of left multiples consists of the maps with range in the
sum of the corresponding column spaces. -/
theorem mem_iSup_range_postcomp_iff {ι : Type*} (A : ι → V →ₗ[F] W) (g : U →ₗ[F] W) :
    g ∈ (⨆ i, LinearMap.range (postcomp U (A i))) ↔
      LinearMap.range g ≤ ⨆ i, LinearMap.range (A i) := by
  classical
  constructor
  · intro hg
    rintro _ ⟨x, rfl⟩
    let ev := LinearMap.applyₗ (R := F) (M₂ := W) x
    have hle :
        (⨆ i, LinearMap.range (postcomp U (A i))) ≤
          (⨆ i, LinearMap.range (A i)).comap ev := by
      apply iSup_le
      intro i
      rintro _ ⟨f, rfl⟩
      exact Submodule.mem_iSup_of_mem i ⟨f x, rfl⟩
    exact hle hg
  · intro hg
    let b := Module.finBasis F U
    let H := ⨆ i, LinearMap.range (postcomp U (A i))
    have hpiece (j : Fin (Module.finrank F U)) :
        (b.coord j).smulRight (g (b j)) ∈ H := by
      have hj : g (b j) ∈ ⨆ i, LinearMap.range (A i) :=
        hg (LinearMap.mem_range_self g (b j))
      refine Submodule.iSup_induction _ (motive := fun v => (b.coord j).smulRight v ∈ H)
        hj ?_ ?_ ?_
      · rintro i _ ⟨v, rfl⟩
        apply Submodule.mem_iSup_of_mem i
        refine ⟨(b.coord j).smulRight v, ?_⟩
        ext x
        simp
      · simp
      · intro x y hx hy
        have heq : (b.coord j).smulRight (x + y) =
            (b.coord j).smulRight x + (b.coord j).smulRight y := by
          ext z
          simp [smul_add]
        exact heq ▸ H.add_mem hx hy
    have hsum : (∑ j, (b.coord j).smulRight (g (b j))) = g := by
      ext x
      simpa only [LinearMap.sum_apply, LinearMap.smulRight_apply,
        Module.Basis.coord_apply, map_sum, map_smul] using congrArg g (b.sum_repr x)
    rw [← hsum]
    exact H.sum_mem fun j _ => hpiece j

end Wielandt
