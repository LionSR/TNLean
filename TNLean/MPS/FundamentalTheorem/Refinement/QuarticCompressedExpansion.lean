/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.LineCompression
import TNLean.MPS.FundamentalTheorem.Refinement.NondecreasingExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.QutritRootRank

/-!
# Full `HasWordExpansion` for all irreducible subspaces of `M_4(ℂ)`

Proves `HasWordExpansion` for every irreducible subspace of `M_d(ℂ)` with `d ≤ 4`, feeding the
unconditional `D = 4` and multi-4-block Theorem 4.1 proofs for
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. `Matrix.hasWordExpansion_of_irreducible_fin_four`: an irreducible subspace of `M_4(ℂ)` decreases
   the dimension of no subspace (`Matrix.hasWordExpansion_of_nondecreasing`), or it or its transpose
   sends a subspace of dimension at least two into a line
   (`Matrix.hasWordExpansion_of_compressed_line`).
2. `Matrix.hasWordExpansion_of_irreducible_le_four`: all irreducible subspaces of dimension
   `d ≤ 4`.

**Scope restriction (irreducible subspaces of dimension `d ≤ 4`):** Establishes
`HasWordExpansion` for every irreducible matrix subspace of dimension `≤ 4`; irreducible
singular nonunital subspaces at `d ≥ 5` remain open. See
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open scoped Matrix BigOperators

namespace Matrix

/-- **Unconditional `D = 4` `HasWordExpansion`**: every irreducible subspace `S ≤ M_4(ℂ)`
satisfies `HasWordExpansion S`. Source: arXiv:1708.00029, Theorem 4.1, lines 715--818. -/
theorem hasWordExpansion_of_irreducible_fin_four
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin 4 → ℂ), (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    HasWordExpansion S := by
  have hNoR := no_right_ker_of_irreducible (by norm_num) hIrr
  have hNoL := no_left_ker_of_irreducible (by norm_num) hIrr
  rcases nondecreasing_or_exists_compression S hNoR hNoL with h | ⟨V, W, hW1, hWV, hV, hComp⟩
  · exact hasWordExpansion_of_nondecreasing S h
  by_cases hW' : finrank ℂ W = 1
  · exact hasWordExpansion_of_compressed_line S hIrr V W (by omega) hV (by omega) hW' hComp
  -- The transpose sends the annihilator of `W` into the annihilator of `V`.
  obtain ⟨V', hV', hV'd⟩ := exists_dotProduct_annihilator V
  obtain ⟨W', hW'', hW'd⟩ := exists_dotProduct_annihilator W
  refine (hasWordExpansion_iff_transpose S).mpr
    (hasWordExpansion_of_compressed_line _ ((isIrreducible_iff_transpose S).mp hIrr)
      W' V' (by omega) (by omega) (by omega) (by omega) ?_)
  rintro _ ⟨M, hMS, rfl⟩ w hw
  refine (hV' _).mpr fun v hv ↦ ?_
  change v ⬝ᵥ (Mᵀ *ᵥ w) = 0
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
  exact (hW'' w).mp hw _ (hComp M hMS v hv)

/-- **Unified `HasWordExpansion` for all irreducible matrix subspaces of dimension `d ≤ 4`.**
Source: arXiv:1708.00029, Theorem 4.1, lines 715--818. -/
theorem hasWordExpansion_of_irreducible_le_four {d : ℕ} (hd : d ≤ 4)
    (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    HasWordExpansion S := by
  rcases (by omega : d ≤ 3 ∨ d = 4) with h3 | rfl
  · exact hasWordExpansion_of_irreducible_le_three h3 S hIrr
  · exact hasWordExpansion_of_irreducible_fin_four S hIrr

end Matrix
