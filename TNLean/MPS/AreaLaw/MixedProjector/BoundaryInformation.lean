/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import QICLean.ManyBody.Thermal.MutualInformation
public import QICLean.ManyBody.Sites.Lattice.ChainCut
import QICLean.ManyBody.Entropy.RegionStrongSubadditivity
import QICLean.ManyBody.Entropy.MixedRegionEntropy

/-!
# A mixed-state cut bound from interval bounds

For disjoint regions, ordinary subadditivity applies to their entropies
and strong subadditivity applies to the two complementary regions.
This gives subadditivity of mutual information with the complement.
We can therefore remove components one interval at a time.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.MixedProjector

open ManyBody ManyBody.GlobalMarkov

variable {L q : ℕ}
  {ρ : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}

private theorem cut_union_le (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (A B : Finset (Fin L)) (h : Disjoint A B) :
    stateMutualInformation ρ hρ.isHermitian (A ∪ B) (A ∪ B)ᶜ ≤
      stateMutualInformation ρ hρ.isHermitian A Aᶜ +
      stateMutualInformation ρ hρ.isHermitian B Bᶜ := by
  let S := regionEntropyOf ρ hρ.isHermitian
  have hsub : S (A ∪ B) ≤ S A + S B :=
    regionMatrix_vonNeumannEntropy_union_le _ hρ ht A B h
  have hssa : S (Aᶜ ∪ Bᶜ) + S (Aᶜ ∩ Bᶜ) ≤ S Aᶜ + S Bᶜ :=
    regionMatrix_vonNeumannEntropy_submodular _ hρ Aᶜ Bᶜ
  rw [← compl_inter, Finset.disjoint_iff_inter_eq_empty.mp h, compl_empty, ← compl_union] at hssa
  simp only [stateMutualInformation, Finset.union_compl]
  change S (A ∪ B) + S (A ∪ B)ᶜ - S univ ≤
    S A + S Aᶜ - S univ + (S B + S Bᶜ - S univ)
  linarith only [hsub, hssa]

/-- Every interval costs at most one boundary budget. Removing a maximal
component of a nonempty proper set strictly decreases its edge boundary. -/
theorem cut_information_le_mul_boundary_of_intervals
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ a b : ℕ, a ≤ b → b ≤ L →
      stateMutualInformation ρ hρ.isHermitian (interval L a b) (interval L a b)ᶜ ≤ C)
    (A : Finset (Fin L)) :
    stateMutualInformation ρ hρ.isHermitian A Aᶜ ≤ C * (boundaryEdges L A).card := by
  have he : regionEntropyOf ρ hρ.isHermitian ∅ ≤ 0 := by
    simpa using regionEntropyOf_le_card_mul_log hρ ht ∅
      (d := q) (fun _ _ ↦ (Fintype.card_fin q).le)
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases hA : A = Finset.univ
    · subst A
      simpa [stateMutualInformation, boundaryEdges_univ] using he
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simpa [stateMutualInformation, boundaryEdges_empty] using he
    obtain ⟨a, b, hIA, hIne, hss⟩ := exists_interval_subset_boundaryEdges_sdiff_ssubset hne hA
    have h1 := ih _ (Finset.sdiff_ssubset hIA hIne)
    have h2 : stateMutualInformation ρ hρ.isHermitian (interval L a b) (interval L a b)ᶜ ≤ C := by
      obtain ⟨i, hi'⟩ := hIne
      rw [mem_interval] at hi'
      have hcut : interval L a b = interval L a (min b L) := by
        ext j
        simp only [mem_interval]
        omega
      rw [hcut]
      exact hi _ _ (by omega) (min_le_right _ _)
    have h3 : ((boundaryEdges L (A \ interval L a b)).card : ℝ) + 1 ≤
        (boundaryEdges L A).card := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.card_lt_card hss)
    have h4 := cut_union_le hρ ht (interval L a b) (A \ interval L a b) Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset hIA] at h4
    linarith only [h1, h2, h4, mul_le_mul_of_nonneg_left h3 hC]

end TNLean.MPS.AreaLaw.MixedProjector
