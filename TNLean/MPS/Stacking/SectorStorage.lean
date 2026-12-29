/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Spectrum.SectorStorage.Packing
public import TNLean.MPS.Stacking.PackingConverse

/-!
# Two meanings of the same order on multiplicities

Compare isometric storage preserving sector probabilities with restriction
of superpositions of wire rings by a translation-invariant map on the
physical indices. The two maps go in opposite directions.
-/

@[expose] public section

namespace SectorStorage

open MPTensor

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- With no energy restriction, storing the band with multiplicities `E` in
the one with multiplicities `D` is equivalent to taking the superposition of
wire rings for `D` to the one for `E` at every positive ring length. -/
theorem encoding_iff_tiRestricts (D : ι → ℕ) (E : κ → ℕ) (hE : ∀ k, 0 < E k) :
    Nonempty (Encoding D E (fun _ _ ↦ True)) ↔ TIRestricts (sectors D) (sectors E) := by
  rw [encoding_iff_assignment, tiRestricts_sectors_iff_exists_assignment D E hE]
  simp

omit [DecidableEq ι] in
/-- The order on unpriced storage profiles is the packing order of TNLean. -/
theorem encoding_iff_packs (D : ι → ℕ+) (E : κ → ℕ+) :
    Nonempty (Encoding (fun i ↦ (D i : ℕ)) (fun k ↦ (E k : ℕ)) (fun _ _ ↦ True)) ↔
      BinPacking.Packs (Finset.univ.val.map D) (Finset.univ.val.map E) := by
  classical
  exact (encoding_iff_tiRestricts _ _ fun k ↦ (E k).pos).trans tiRestricts_sectors_iff_packs

end SectorStorage
