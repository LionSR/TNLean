/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.PhysicalDeformation
import TNLean.MPS.ParentHamiltonian.LocalIndistinguishability.Ring
import TNLean.MPS.ParentHamiltonian.LocalIndistinguishability.RingRegions
import QICLean.ManyBody.Hamiltonian.Stability.UniqueGroundState
import QICLean.Entropy.VonNeumann.MaximallyMixedSubspace
import TNLean.MPS.ParentHamiltonian.ParentInteraction.KernelChainGroundSpace
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
import TNLean.MPS.ParentHamiltonian.LocalIndistinguishability.ProjectionCompression
import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.Spectral.Gap.PositiveComparisonGap
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Stability of the gap of the parent Hamiltonian

A parent Hamiltonian of an injective matrix product state on a ring, with any positive local term
whose kernel is the local ground space, keeps a nondegenerate ground
state and a gap independent of the length of the ring under every sufficiently weak quasi-local
perturbation that decays faster than every power. The perturbation need not be frustration-free or
translation-invariant, and its ground state need not be a matrix product state.

**Scope restriction (decay of the perturbation):** the norms of the terms on balls of radius `r` are
assumed to decay faster than every power of `r`. The corollary of arXiv:1306.4003 is stated for
arbitrary quasi-local perturbations, and arXiv:1109.1588 remarks that a sufficiently fast power law
is enough; power laws are not covered. See
https://sirui-lu.com/QICLean/paper-gaps/mz11_perturbation_decay_rate.pdf.

## Main results

* `MPSTensor.IsParentInteraction.exists_gap_stability`: the theorem for every positive interaction
  whose kernel is the local ground space.
* `MPSTensor.exists_parentRingInteraction_gap_stability`: the canonical parent interaction.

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

/-- **Stability of the gap of a parent Hamiltonian.** Let the words of length `S ≥ 1` of `A` span
the full matrix algebra, let `R ≥ S + 1`, let `h` be a parent interaction, that is, a positive
semidefinite operator on `R` sites whose kernel is the local ground space, and let `f ≥ 0` decay
faster than every power. There are `J₀ > 0` and `δ > 0` such that on every ring of `N ≥ R` sites,
for every sum of Hermitian terms on the balls of radius `r` about the sites `u`, of norm at most
`J f r` with `J ≤ J₀`, the perturbed Hamiltonian of the translates of `h` has a nondegenerate
ground state and a gap at least `δ`. arXiv:2011.12127, lines 2247--2250; arXiv:1306.4003, the
corollary of Theorem `thm:MPS-LTQO`. -/
theorem IsParentInteraction.exists_gap_stability [NeZero D] {A : MPTensor α (Fin D)} {S R : ℕ}
    (hS : 0 < S) (hA : Kraus.IsNBlkInjective A S) (hR : S + 1 ≤ R)
    {h : Matrix (Fin R → α) (Fin R → α) ℂ} (hh : IsParentInteraction A R (toEuclideanLin h))
    {f : ℕ → ℝ} (hf : HasRapidDecay f) (hf0 : ∀ r, 0 ≤ f r) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) [NeZero N], R ≤ N →
      ∀ (K : ℕ) (Ψ : Interaction (fun _ : Fin N ↦ α)
        (fun k : Fin N × Fin K ↦ graphBall (SimpleGraph.cycleGraph N) k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ J₀ → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        ∃ E : ℝ,
          IsGapped ((Interaction.translationInvariant N h).hamiltonian + Ψ.hamiltonian) E δ ∧
          Module.finrank ℂ (ManyBody.groundSpace
            ((Interaction.translationInvariant N h).hamiltonian + Ψ.hamiltonian) E) = 1 := by
  obtain ⟨C, lam, g₀, -, -, -, hg₀, hdecay, hyp⟩ :=
    exists_parentRingInteraction_stability_hypotheses hS hA hR
  obtain ⟨κ, c, hκ, hc, hlow, hup⟩ :=
    hh.exists_pos_comparison_toEuclideanLin_toMatrix'_parentInteraction
  rw [← map_smul] at hlow hup
  have hlow := toEuclideanLin_le_toEuclideanLin_iff.mp hlow
  have hup := toEuclideanLin_le_toEuclideanLin_iff.mp hup
  have hhpos : h.PosSemidef := isPositive_toEuclideanLin_iff.mp hh.isPositive
  have hg : 0 < κ * g₀ := mul_pos hκ hg₀
  obtain ⟨J₀, hJ₀, hstab⟩ := exists_gap_stability_of_unique R R (R * ‖h‖) 2 1 0 hg hg
    (Δ := fun l ↦ C * lam ^ l) hdecay hf hf0
  refine ⟨J₀, hJ₀, κ * g₀ / 4, by linarith, fun N _ hRN K Ψ J hJ hJ1 hΨh hΨ ↦ ?_⟩
  obtain ⟨-, hpos, hzero, hgap, hcard, hloc⟩ := hyp N hRN
  have hterm {B : Matrix (Fin R → α) (Fin R → α) ℂ} (hB : B.PosSemidef) (i : Fin N) :
      ((Interaction.translationInvariant N B).term i).PosSemidef :=
    Matrix.LE.le.posSemidef (Interaction.translationInvariant_term_nonneg hB.nonneg i)
  have hsmul (a : ℂ) (B : Matrix (Fin R → α) (Fin R → α) ℂ) (i : Fin N) :
      (Interaction.translationInvariant N (a • B)).term i =
        a • (Interaction.translationInvariant N B).term i := by
    rw [Interaction.translationInvariant_term_of_le _ hRN,
      Interaction.translationInvariant_term_of_le _ hRN, placeAlong_smul]
  have hpos' := hterm hhpos
  -- the Hamiltonians of the two interactions on every region are comparable
  have hcomp (s : Finset (Fin N)) :
      (κ : ℂ) • (parentRingInteraction A R N).partialHamiltonian s ≤
          (Interaction.translationInvariant N h).partialHamiltonian s ∧
        (Interaction.translationInvariant N h).partialHamiltonian s ≤
          (c : ℂ) • (parentRingInteraction A R N).partialHamiltonian s := by
    simp only [LocalInteraction.partialHamiltonian, Finset.smul_sum, ← hsmul]
    exact ⟨Finset.sum_le_sum fun i _ ↦ Interaction.translationInvariant_term_mono hlow i,
      Finset.sum_le_sum fun i _ ↦ Interaction.translationInvariant_term_mono hup i⟩
  have hPsd {B : Matrix (Fin R → α) (Fin R → α) ℂ} (hB : B.PosSemidef) (s : Finset (Fin N)) :
      ((Interaction.translationInvariant N B).partialHamiltonian s).PosSemidef :=
    posSemidef_sum _ fun i _ ↦ hterm hB i
  have hcan := isPositive_toEuclideanLin_iff.mp
    (isParentInteraction_toEuclideanLin_toMatrix'_parentInteraction A R).isPositive
  have hkerS (s : Finset (Fin N)) :
      LinearMap.ker (toEuclideanLin
          ((Interaction.translationInvariant N h).partialHamiltonian s)) =
        LinearMap.ker (toEuclideanLin ((parentRingInteraction A R N).partialHamiltonian s)) := by
    refine ((isPositive_toEuclideanLin_iff.mpr (hPsd hcan s)).ker_eq_of_smul_le_of_le_smul
      (isPositive_toEuclideanLin_iff.mpr (hPsd hhpos s)) hκ zero_lt_one hc ?_ ?_).symm
    · rw [Complex.ofReal_one, one_smul, ← map_smul, toEuclideanLin_le_toEuclideanLin_iff]
      exact (hcomp s).1
    · rw [Complex.ofReal_one, one_smul, ← map_smul, toEuclideanLin_le_toEuclideanLin_iff]
      exact (hcomp s).2
  have hker (s : Finset (Fin N)) :
      kernelProjection ((Interaction.translationInvariant N h).partialHamiltonian s) =
        kernelProjection ((parentRingInteraction A R N).partialHamiltonian s) := by
    rw [kernelProjection_eq_starProjectionMatrix_ker (hPsd hhpos s).isHermitian,
      kernelProjection_eq_starProjectionMatrix_ker (hPsd hcan s).isHermitian]
    exact Submodule.starProjectionMatrix_congr (hkerS s)
  have hscale {s : Finset (Fin N)}
      (hs : (g₀ : ℂ) • (1 - kernelProjection ((parentRingInteraction A R N).partialHamiltonian s)) ≤
        (parentRingInteraction A R N).partialHamiltonian s) :
      ((κ * g₀ : ℝ) : ℂ) •
          (1 - kernelProjection ((Interaction.translationInvariant N h).partialHamiltonian s)) ≤
        (Interaction.translationInvariant N h).partialHamiltonian s := by
    rw [hker, Complex.ofReal_mul, mul_smul]
    exact (smul_le_smul_of_nonneg_left hs (by exact_mod_cast hκ.le)).trans (hcomp s).1
  obtain ⟨h1, h2, h3, h4, h5⟩ := translationInvariant_uniformlyLocal (N := N)
    (show 1 ≤ R by omega) h
  have huniv := Interaction.partialHamiltonian_filter_subset_univ (parentRingInteraction A R N)
  have huniv' := Interaction.partialHamiltonian_filter_subset_univ
    (Interaction.translationInvariant N h)
  refine hstab (SimpleGraph.cycleGraph N) (Interaction.translationInvariant N h)
    ⟨h1, h2, h3, h4, h5⟩ hpos'
    ?_ ?_ ?_ N hcard ?_ ?_ K Ψ J hJ hJ1 hΨh hΨ
  · rwa [Interaction.zeroSpace_eq_groundSpace hpos', ManyBody.groundSpace_zero, ← huniv', hkerS,
      huniv, ← ManyBody.groundSpace_zero, ← Interaction.zeroSpace_eq_groundSpace hpos]
  · rw [Interaction.regionGroundProjection, hker, huniv,
      kernelProjection_hamiltonian_parentRingInteraction_eq hS hA hR hRN,
      Submodule.trace_starProjectionMatrix, finrank_span_singleton, Nat.cast_one]
    simpa using (parentHamiltonian_unique_gs hA hS hR hRN).2
  · exact (hscale (hgap.trans_eq huniv.symm)).trans_eq huniv'
  · intro u r l hr hl hlN O hO
    simp only [Interaction.regionGroundProjection, hker]
    exact (hloc N).1 u r l hr hl hlN O hO
  · intro u r hr
    rw [Interaction.regionGroundProjection]
    simpa using hscale ((hloc N).2 u r hr)

/-- **Stability of the gap of the canonical parent Hamiltonian**, whose local term is the
orthogonal projection onto the complement of the local ground space. arXiv:1306.4003, the corollary
of Theorem `thm:MPS-LTQO`. -/
theorem exists_parentRingInteraction_gap_stability [NeZero D] {A : MPTensor α (Fin D)} {S R : ℕ}
    (hS : 0 < S) (hA : Kraus.IsNBlkInjective A S) (hR : S + 1 ≤ R) {f : ℕ → ℝ}
    (hf : HasRapidDecay f) (hf0 : ∀ r, 0 ≤ f r) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) [NeZero N], R ≤ N →
      ∀ (K : ℕ) (Ψ : Interaction (fun _ : Fin N ↦ α)
        (fun k : Fin N × Fin K ↦ graphBall (SimpleGraph.cycleGraph N) k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ J₀ → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        ∃ E : ℝ, IsGapped ((parentRingInteraction A R N).hamiltonian + Ψ.hamiltonian) E δ ∧
          Module.finrank ℂ (ManyBody.groundSpace
            ((parentRingInteraction A R N).hamiltonian + Ψ.hamiltonian) E) = 1 :=
  (isParentInteraction_toEuclideanLin_toMatrix'_parentInteraction A R).exists_gap_stability
    hS hA hR hf hf0

end MPSTensor
