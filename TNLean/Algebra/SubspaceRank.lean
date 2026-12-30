/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Rank-nullity on a subspace

Evaluation and restriction of word spaces use the same dimension
identity as the refinement argument for nonprimitive blocks.
-/

@[expose] public section

open Module (finrank)
open LinearMap (ker range mem_ker)

namespace Submodule

/-- Rank-nullity on a finite-dimensional subspace:
`finrank K (M.map f) + finrank K (M ⊓ ker f) = finrank K M`. -/
theorem finrank_map_add_finrank_inf_ker {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W)
    (M : Submodule K V) :
    finrank K (M.map f) + finrank K (M ⊓ ker f : Submodule K V) = finrank K M := by
  have hEq : (ker (f.comp M.subtype)).map M.subtype = M ⊓ ker f := by
    ext x; simp [mem_ker, Submodule.mem_inf]; tauto
  rw [← hEq, Submodule.finrank_map_subtype_eq,
    ← show range (f.comp M.subtype) = M.map f by rw [LinearMap.range_comp, M.range_subtype]]
  exact LinearMap.finrank_range_add_finrank_ker _

end Submodule
