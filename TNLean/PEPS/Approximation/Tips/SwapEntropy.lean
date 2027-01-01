/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Entropy.SumSitesProduct

/-!
# What the swap does to a conditional mutual information

On the exchanged vector the region `Y` in one replica is independent
of all the sites `G ∪ B` arriving from the other. The mutual information
of `G` with the whole `B ∪ Y` is therefore exactly the old `I(G:B)`.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}

variable {Ω : EuclideanSpace ℂ (V → Fin q)} {A G B Y : Finset V}

private theorem copy_entropy (hu : ‖Ω‖ = 1) (hB : B ⊆ A) (hY : Disjoint Y A) :
    let Ψ := sumSitesProduct (X := fun _ : V ⊕ V ↦ Fin q) Ω Ω
    regionEntropy (toEuclideanLin (replicaSwapOp (Fin q) A) Ψ) ((B ∪ Y).disjSum ∅) =
      regionEntropy Ω Y + regionEntropy Ω B := by
  intro Ψ
  have h (w : V ⊕ V) : w ∈ Y.disjSum B ↔ replicaSwap A w ∈ (B ∪ Y).disjSum ∅ := by
    rcases w with v | v <;> by_cases hv : v ∈ A <;>
      simp [replicaSwap_inl, replicaSwap_inr, hv] <;> grind [Finset.disjoint_left]
  change regionEntropy (WithLp.toLp 2 (replicaSwapOp (Fin q) A *ᵥ WithLp.ofLp Ψ)) _ = _
  rw [← sitePermOp_replicaSwap, sitePermOp_mulVec_eq_relabelVector]
  exact (regionEntropy_relabel _ _ (replicaSwap A) h _ Ψ).trans
    (regionEntropy_sumSitesProduct (X := fun _ : V ⊕ V ↦ Fin q) hu hu _ _)

theorem swap_information (hu : ‖Ω‖ = 1) (hG : G ⊆ A) (hB : B ⊆ A) (hY : Disjoint Y A) :
    let Ψ := sumSitesProduct (X := fun _ : V ⊕ V ↦ Fin q) Ω Ω
    regionMutualInformation (toEuclideanLin (replicaSwapOp (Fin q) A) Ψ)
      (G.disjSum ∅) ((B ∪ Y).disjSum ∅) = regionMutualInformation Ω G B := by
  have h : G.disjSum (∅ : Finset V) ∪ (B ∪ Y).disjSum ∅ = ((G ∪ B) ∪ Y).disjSum ∅ := by
    ext w
    rcases w with v | v <;> simp
  have h₀ := copy_entropy hu hG (Finset.disjoint_empty_left A)
  rw [Finset.union_empty, regionEntropy_empty _ Ω hu, zero_add] at h₀
  intro Ψ
  rw [regionMutualInformation, h, h₀, copy_entropy hu hB hY,
    copy_entropy hu (Finset.union_subset hG hB) hY, regionMutualInformation]
  ring

/-- Subtracting the information on the old region turns a large
first argument into a small one. -/
theorem information_increment (Ω : EuclideanSpace ℂ (V → Fin q))
    {B X : Finset V} (hB : B ⊆ X) (Y : Finset V) :
    regionMutualInformation Ω X Y - regionMutualInformation Ω B Y =
      regionMutualInformation Ω (X \ B) (B ∪ Y) - regionMutualInformation Ω (X \ B) B := by
  simp only [regionMutualInformation, ← Finset.union_assoc, Finset.sdiff_union_of_subset hB]
  ring

end TNLean.PEPS.Approximation.Tips
