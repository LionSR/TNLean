/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.GridLengths
public import TNLean.MPS.FundamentalTheorem.Refinement.Prescribed
import TNLean.MPS.FundamentalTheorem.Refinement.DivisibleOfRefinable

/-!
# Physical refinement of a tensor with a product grid

The exact product law on Choi ranks supplies the missing dimension
estimate for this class of targets, including when the fine alphabet
is smaller than the coarse one.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of matrix product
  states: theory and applications*, arXiv:1708.00029, Section 4.1, Theorem 4.1.
-/

@[expose] public section

namespace MPSTensor.LayerCut

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d D m p : ℕ} {B : MPSTensor d D}

/-- For a periodic tensor with a product grid, the only dimensional
constraint on a physical refinement is fitting the coarse space. -/
theorem HasProductGrid.refinement_iff (h : HasProductGrid ι (Kraus.mapLM B))
    (hB : IsPeriodic m B) (hp : 0 < p) (f : ℕ) :
    (∃ W : Matrix (Fin p → Fin f) (Fin d) ℂ, IsRefinementIsometry B W) ↔
      d ≤ f ^ p ∧ ∃ F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
        IsCPMap F ∧ F ^ p = Kraus.mapLM B := by
  rw [exists_refinementIsometry_iff_exists_cp_root hB hp]
  refine and_congr_right fun hd ↦ ⟨fun ⟨F, hF, he, _⟩ ↦ ⟨F, hF, he⟩, ?_⟩
  rintro ⟨F, hF, hpow⟩
  have hg : HasProductGrid ι (F ^ p) := hpow.symm ▸ h
  refine ⟨F, hF, hpow, le_of_pow_le_pow_left₀ hp.ne' (Nat.zero_le _) ?_⟩
  rw [hg.choiRank_pow hF, ← h.choiRank]
  exact (Channel.choiRank_le_of_hasKrausCard ⟨B, fun _ ↦ rfl⟩).trans hd

/-- The equivalence of Theorem 4.1 for periodic product-grid targets.
No hypothesis on a selected root is required. -/
theorem HasProductGrid.isPRefinable_iff (h : HasProductGrid ι (Kraus.mapLM B))
    (hB : IsPeriodic m B) (hp : 0 < p) :
    IsPRefinable B p ↔ IsPDivisibleChannel (Kraus.mapLM B) p := by
  refine ⟨isPDivisibleChannel_of_isPRefinable_of_isPeriodic B hB hp, ?_⟩
  rintro ⟨F, hF, hpow⟩
  rw [isPRefinable_iff_exists_isometry, h.refinement_iff hB hp]
  exact ⟨Nat.le_self_pow hp.ne' _, F, hF.cp, hpow.symm⟩

end MPSTensor.LayerCut
