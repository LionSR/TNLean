/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusInformation.Continuity
import QICLean.ManyBody.Entropy.RegionStrongSubadditivity

/-!
# Moving the exterior estimate to a different purification

For a pure state the three entropies in an interior–exterior
mutual information all have representatives inside the window.
In particular the marginal on that window controls the correlation
with *any* register outside it.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusInformation

open scoped InnerProductSpace

variable {A V W : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] {q : ℕ} {δ : ℝ} {f : A ↪ V} {g : A ↪ W}
  {Ω : EuclideanSpace ℂ (V → Fin q)} {ψ : EuclideanSpace ℂ (W → Fin q)}

/-- Write the mutual information using only entropies in the window. -/
theorem exterior_identity (f : A ↪ V) (Ω : EuclideanSpace ℂ (V → Fin q)) (T : Finset A) :
    regionMutualInformation Ω (T.map f) (Finset.univ.map f)ᶜ =
      regionEntropy Ω (T.map f) + regionEntropy Ω (Finset.univ.map f) -
        regionEntropy Ω (Tᶜ.map f) := by
  have hc : (T.map f ∪ (Finset.univ.map f)ᶜ)ᶜ = Tᶜ.map f := by
    rw [Finset.compl_union, compl_compl, inf_comm, ← sdiff_eq, ← Finset.map_sdiff]
    rfl
  rw [regionMutualInformation, regionEntropy_compl, ← hc, regionEntropy_compl]

theorem Matches.exterior (h : Matches f g Ω ψ δ) (hq : 1 ≤ q)
    (hΩ : ‖Ω‖ = 1) (hψ : ‖ψ‖ = 1) (T : Finset A) :
    |regionMutualInformation Ω (T.map f) (Finset.univ.map f)ᶜ -
      regionMutualInformation ψ (T.map g) (Finset.univ.map g)ᶜ| ≤
      12 * √(δ / 2) * (1 + Fintype.card A * Real.log q) := by
  rw [exterior_identity, exterior_identity]
  have h₁ := abs_le.mp (h.region_entropy hq hΩ hψ T)
  have h₂ := abs_le.mp (h.entropy hq hΩ hψ)
  have h₃ := abs_le.mp (h.region_entropy hq hΩ hψ Tᶜ)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The register may occupy any subset of the target exterior. -/
theorem Matches.register (h : Matches f g Ω ψ δ) (hq : 1 ≤ q)
    (hΩ : ‖Ω‖ = 1) (hψ : ‖ψ‖ = 1) (T : Finset A)
    {P : Finset W} (hP : P ⊆ (Finset.univ.map g)ᶜ) :
    regionMutualInformation ψ (T.map g) P ≤
      regionMutualInformation Ω (T.map f) (Finset.univ.map f)ᶜ +
        12 * √(δ / 2) * (1 + Fintype.card A * Real.log q) := by
  have ht : T.map g ⊆ Finset.univ.map g :=
    Finset.map_subset_map.mpr (Finset.subset_univ _)
  refine (regionMutualInformation_mono_right (fun _ ↦ Fin q) ψ hP
    ((disjoint_compl_right (a := Finset.univ.map g)).mono_left ht)).trans ?_
  linarith [(abs_le.mp (h.exterior hq hΩ hψ T)).1]

end TNLean.PEPS.TorusInformation
