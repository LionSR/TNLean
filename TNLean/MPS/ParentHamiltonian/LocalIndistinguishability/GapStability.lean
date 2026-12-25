/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
import TNLean.MPS.ParentHamiltonian.LocalIndistinguishability.Ring
import TNLean.MPS.ParentHamiltonian.LocalIndistinguishability.RingRegions
import QICLean.ManyBody.Hamiltonian.Stability.UniqueGroundState
import QICLean.Entropy.VonNeumann.MaximallyMixedSubspace
import TNLean.MPS.ParentHamiltonian.ParentInteraction.KernelChainGroundSpace

/-!
# Stability of the gap of the parent Hamiltonian

The parent Hamiltonian of an injective matrix product state on a ring keeps a nondegenerate ground
state and a gap independent of the length of the ring under every sufficiently weak quasi-local
perturbation of stretched-exponential decay. The perturbation need not be frustration-free or
translation-invariant, and its ground state need not be a matrix product state.

**Scope restriction (decay of the perturbation):** the norms of the terms on balls of radius `r` are
assumed to decay like a stretched exponential in `r`. The corollary of arXiv:1306.4003 is stated for
arbitrary quasi-local perturbations, and arXiv:1109.1588 remarks that a sufficiently fast power law
is enough; power laws are not covered. See
https://sirui-lu.com/QICLean/paper-gaps/mz11_perturbation_decay_rate.pdf.

## Main results

* `MPSTensor.exists_parentRingInteraction_gap_stability`

## References

* Cirac, Michalakis, Pérez-García and Schuch, arXiv:1306.4003, the corollary of Theorem
  `thm:MPS-LTQO`.
* Michalakis and Zwolak, arXiv:1109.1588, Theorem `thm:main_result`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Matrix ManyBody MPTensor

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- **Stability of the gap of the parent Hamiltonian.** Let the words of length `S ≥ 1` of `A` span
the full matrix algebra, let `R ≥ S + 1`, and let `f ≥ 0` decay like a stretched exponential. There
are `J₀ > 0` and `δ > 0` such that on every ring of `N ≥ R` sites, for every sum of Hermitian terms
on the balls of radius `r` about the sites `u`, of norm at most `J f r` with `J ≤ J₀`, the perturbed
parent Hamiltonian of range `R` has a nondegenerate ground state and a gap at least `δ`.
arXiv:1306.4003, the corollary of Theorem `thm:MPS-LTQO`. -/
theorem exists_parentRingInteraction_gap_stability [NeZero D] {A : MPTensor α (Fin D)} {S R : ℕ}
    (hS : 0 < S) (hA : Kraus.IsNBlkInjective A S) (hR : S + 1 ≤ R) {f : ℕ → ℝ} {Cf cf a : ℝ}
    (hcf : 0 < cf) (ha : 0 < a) (ha1 : a ≤ 1) (hf : HasStretchedDecay f Cf cf a)
    (hf0 : ∀ r, 0 ≤ f r) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) [NeZero N], R ≤ N →
      ∀ (K : ℕ) (Ψ : Interaction (fun _ : Fin N ↦ α)
        (fun k : Fin N × Fin K ↦ graphBall (SimpleGraph.cycleGraph N) k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ J₀ → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        ∃ E : ℝ, IsGapped ((parentRingInteraction A R N).hamiltonian + Ψ.hamiltonian) E δ ∧
          Module.finrank ℂ (ManyBody.groundSpace
            ((parentRingInteraction A R N).hamiltonian + Ψ.hamiltonian) E) = 1 := by
  obtain ⟨C, lam, g₀, -, -, -, hg₀, hdecay, h⟩ :=
    exists_parentRingInteraction_stability_hypotheses hS hA hR
  obtain ⟨J₀, hJ₀, hstab⟩ := exists_gap_stability_of_unique R R R 2 1 0 hg₀ hg₀
    (Δ := fun l ↦ C * lam ^ l) hdecay hcf ha ha1 hf hf0
  refine ⟨J₀, hJ₀, g₀ / 4, by linarith, fun N _ hRN K Ψ J hJ hJ1 hΨh hΨ ↦ ?_⟩
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hpos, hzero, hgap, hcard, hloc⟩ := h N hRN
  refine hstab (SimpleGraph.cycleGraph N) (parentRingInteraction A R N) ⟨h1, h2, h3, h4, h5⟩ hpos
    hzero ?_ hgap N hcard (hloc N).1 ?_ K Ψ J hJ hJ1 hΨh hΨ
  · rw [Interaction.regionGroundProjection, Interaction.partialHamiltonian_filter_subset_univ,
      kernelProjection_hamiltonian_parentRingInteraction_eq hS hA hR hRN,
      Submodule.trace_starProjectionMatrix, finrank_span_singleton, Nat.cast_one]
    simpa using (parentHamiltonian_unique_gs hA hS hR hRN).2
  · intro u r hr
    rw [Interaction.regionGroundProjection]
    simpa using (hloc N).2 u r hr

end MPSTensor
