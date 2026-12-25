/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.LineCompression
import TNLean.MPS.FundamentalTheorem.Refinement.RectRankThreeCompression

/-!
# Word expansion of `(3, 1)`- and `(4, 2)`-compressed subspaces of `M_5(ℂ)`

Both are special cases of `Matrix.hasWordExpansion_of_compressed_line`, the second one after
transposition. Source context: de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029,
Theorem 4.1, lines 715--818; see `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (mem_map mem_map_of_mem mul_mem_mul)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators

namespace Matrix

/-- **Word expansion for `(3, 1)`-compressed irreducible subspaces of `M_5(ℂ)`**: combines the
`dim â(S) = 1`, `dim â(S) = 2`, and `dim â(S) ∈ {3, 4}` branches. Source context:
arXiv:1708.00029, Theorem 4.1. -/
theorem hasWordExpansion_of_compressed_three_one
    (S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ))
    (hIrred : ∀ U : Submodule ℂ (Fin 5 → ℂ),
      (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    {V W : Submodule ℂ (Fin 5 → ℂ)} (hV : finrank ℂ V = 3) (hW : finrank ℂ W = 1)
    (hComp : ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) :
    HasWordExpansion S :=
  hasWordExpansion_of_compressed_line S hIrred V W (by omega) (by omega) (by omega) hW hComp

/-- **Word expansion for `(4, 2)`-compressed irreducible subspaces of `M_5(ℂ)`**: follows from
`hasWordExpansion_of_compressed_three_one` via transpose duality (`compressed_transpose_rect`).
Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem hasWordExpansion_of_compressed_four_two
    (S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ))
    (hIrred : ∀ U : Submodule ℂ (Fin 5 → ℂ),
      (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    {V W : Submodule ℂ (Fin 5 → ℂ)} (hV : finrank ℂ V = 4) (hW : finrank ℂ W = 2)
    (hComp : ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) :
    HasWordExpansion S := by
  let ST := S.map (Matrix.transposeLinearEquiv (Fin 5) (Fin 5) ℂ ℂ).toLinearMap
  have hIrredT : ∀ U : Submodule ℂ (Fin 5 → ℂ),
      (∀ M ∈ ST, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤ := (isIrreducible_iff_transpose S).mp hIrred
  obtain ⟨V', W', hV', hW', hComp'⟩ := compressed_transpose_rect hV hW hComp
  have hExpT : HasWordExpansion ST :=
    hasWordExpansion_of_compressed_three_one ST hIrredT (by omega) (by omega) (by
      rintro _ ⟨M, hM, rfl⟩ y hy; exact hComp' M hM y hy)
  exact (hasWordExpansion_iff_transpose S).mpr hExpT

end Matrix
