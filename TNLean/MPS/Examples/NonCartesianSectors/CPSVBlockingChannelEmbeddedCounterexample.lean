/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.NonCartesianSectors.NeighboringTraceObstructionAmbientBlocks
public import TNLean.MPS.Operator.PhysicalSector.SitewisePhysicalRecovery
import TNLean.MPS.Examples.NonCartesianSectors.CPSVBlockingChannelObstruction
import TNLean.MPS.MPDO.BNTSectors.BNTChannelComposition
import TNLean.MPS.MPDO.BNTSectors.BNTFactorizationChannels
import TNLean.MPS.Operator.PhysicalSector.SitewisePhysicalMatrix
import QICLean.Algebra.Kronecker.PiKroneckerProducts

/-!
# The CPSV16 blocking-channel obstruction after physical embedding

The four-letter counterexample embeds isometrically into the five-letter
physical space used by the ambient simple-biCF construction.  A hypothetical
channel between the embedded closure families could be composed with the
sitewise embedding and its trace-preserving recovery, producing a channel
between the original closure families.  The trace-norm obstruction therefore
survives the physical embedding, and with it the nonexistence of a
physical-sector factorization with normalized rank-one neighboring traces.
-/

@[expose] public section

open scoped Matrix

noncomputable section

namespace MPOTensor.CPSVBlockingChannelCounterexample

open NeighboringTraceObstructionAmbientBlocks

/-- A channel between embedded closure families descends through the
sitewise physical isometry to a channel between the original families. -/
private theorem exists_sourceMap_of_exists_embeddedMap (N : ℕ)
    (h : ∃ T : Matrix (Fin 2 → Fin 5) (Fin 2 → Fin 5) ℂ →ₗ[ℂ]
        Matrix (Fin N → Fin 5) (Fin N → Fin 5) ℂ,
      IsChannel T ∧
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
        T (physCloseN embeddedObstruction 2 X) =
          physCloseN embeddedObstruction N X) :
    ∃ T : Matrix (Fin 2 → Fin 4) (Fin 2 → Fin 4) ℂ →ₗ[ℂ]
        Matrix (Fin N → Fin 4) (Fin N → Fin 4) ℂ,
      IsChannel T ∧
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
        T (physCloseN NonCartesianActiveSectorCandidate.tensor 2 X) =
          physCloseN NonCartesianActiveSectorCandidate.tensor N X := by
  obtain ⟨T, hT, hclose⟩ := h
  let Tsource : Matrix (Fin 2 → Fin 4) (Fin 2 → Fin 4) ℂ →ₗ[ℂ]
      Matrix (Fin N → Fin 4) (Fin N → Fin 4) ℂ :=
    sitewisePhysicalRecovery physicalInclusion N ∘ₗ T ∘ₗ
      singleKrausMap (Matrix.piKronecker fun _ : Fin 2 ↦ physicalInclusion)
  have hForward : IsChannel
      (singleKrausMap (Matrix.piKronecker fun _ : Fin 2 ↦ physicalInclusion)) :=
    singleKrausMap_isChannel (Matrix.piKronecker fun _ : Fin 2 ↦ physicalInclusion)
      (Matrix.piKronecker_const_isometry physicalInclusion
        physicalInclusion_isometry 2)
  have hRecover : IsChannel
      (sitewisePhysicalRecovery physicalInclusion N) :=
    sitewisePhysicalRecovery_isChannel physicalInclusion
      physicalInclusion_isometry N
  have hTsource : IsChannel Tsource :=
    isChannel_comp (isChannel_comp hForward hT) hRecover
  refine ⟨Tsource, hTsource, fun X ↦ ?_⟩
  simp only [Tsource, LinearMap.comp_apply]
  rw [singleKrausMap_piKronecker_physCloseN]
  change sitewisePhysicalRecovery physicalInclusion N
      (T (physCloseN embeddedObstruction 2 X)) = _
  rw [hclose X]
  simpa [embeddedObstruction] using
    sitewisePhysicalRecovery_physCloseN physicalInclusion
      physicalInclusion_isometry
      NonCartesianActiveSectorCandidate.tensor N X

/-- No trace-preserving completely positive map sends all two-site closures
of the embedded obstruction to the corresponding three-site closures. -/
theorem not_exists_embedded_two_to_three_site_map :
    ¬ ∃ T : Matrix (Fin 2 → Fin 5) (Fin 2 → Fin 5) ℂ →ₗ[ℂ]
        Matrix (Fin 3 → Fin 5) (Fin 3 → Fin 5) ℂ,
      IsChannel T ∧
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
        T (physCloseN embeddedObstruction 2 X) =
          physCloseN embeddedObstruction 3 X := by
  intro h
  exact not_exists_two_to_three_site_map
    (exists_sourceMap_of_exists_embeddedMap 3 h)

/-- No trace-preserving completely positive map sends all two-site closures
of the embedded obstruction to the corresponding four-site closures. -/
theorem not_exists_embedded_two_to_four_site_map :
    ¬ ∃ T : Matrix (Fin 2 → Fin 5) (Fin 2 → Fin 5) ℂ →ₗ[ℂ]
        Matrix (Fin 4 → Fin 5) (Fin 4 → Fin 5) ℂ,
      IsChannel T ∧
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
        T (physCloseN embeddedObstruction 2 X) =
          physCloseN embeddedObstruction 4 X := by
  intro h
  exact not_exists_two_to_four_site_map
    (exists_sourceMap_of_exists_embeddedMap 4 h)

/-- The embedded obstruction admits no physical-sector factorization with normalized rank-one
neighboring traces. -/
theorem embedded_not_exists_neighboringTraceFactorization :
    ¬∃ F : PhysicalSectorFactorization embeddedObstruction,
      Nonempty F.NeighboringTraceFactorization := by
  rintro ⟨F, ⟨H⟩⟩
  exact not_exists_embedded_two_to_four_site_map
    H.blockTwo_isRFPViaTS.exists_isChannel_two_to_four

end MPOTensor.CPSVBlockingChannelCounterexample

end
