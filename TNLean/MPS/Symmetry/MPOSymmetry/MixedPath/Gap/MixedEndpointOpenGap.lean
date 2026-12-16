/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.MixedEndpointActiveEdgeNormalization
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.MixedEndpointZeroSectorGap
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.MixedEndpointActiveHamiltonian
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.MixedEndpointCoreHamiltonianSpectators
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.MixedEndpointRightOpenTransport
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.MixedEndpointPeriodicStateContinuity
import QICLean.Spectral.Gap.PositiveComparisonGap

/-!
# A derived uniform open gap at the first mixed endpoint

The derived termwise kernel transport identifies both orientations of the
canonical boundary deformation with the actual local projections. The
fixed first- and last-site bounds therefore compare their spectral gaps
with constants independent of the bulk length. The zero-second-sector
comparison supplies an intrinsic ordinary injective-parent gap. The
normalized core is unchanged when the free exterior spectators are
replaced, and the inactive-sector estimate completes the uniform gap
for the actual extended open Hamiltonian.

Source: arXiv:2203.12563, Section 5, lines 1690–1692.

It also contains the following results.

* `MPSTensor.MPOSymmetry.exists_uniform_mixedEndpoint_open_one_gap`,
  `MPSTensor.MPOSymmetry.exists_uniform_mixedEndpoint_open_endpoints_gap`: a derived uniform open
  gap at the second mixed endpoint.
* Uniform periodic spectral gap along the closed mixed interpolation
  (`exists_uniform_isGapped_mixedEndpoint_hamiltonian_translationInvariant_path` in
  `MPSTensor.MPOSymmetry`).
-/

section MixedEndpointOpenGap

open scoped BigOperators ComplexOrder

namespace MPSTensor
namespace MPOSymmetry

noncomputable section

open ManyBody.Interaction (chainTranslates)

variable {D₀ D₁ N : ℕ}

/-- The fixed condition factor for both actual boundary coordinate changes. -/
def mixedEndpointBoundaryCondition
    (A₀ : MPSTensor (D₀ * D₀) D₀) (hA₀ : Kraus.IsInjective A₀) (D₁ : ℕ) : ℝ :=
  mixedEndpointBoundaryForwardBound A₀ hA₀ D₁ ^ 2 *
    mixedEndpointBoundaryInverseBound A₀ hA₀ D₁ ^ 2

/-- Boundary normalization has a strictly positive, volume-independent
condition factor. -/
theorem mixedEndpointBoundaryCondition_pos
    (A₀ : MPSTensor (D₀ * D₀) D₀) (hA₀ : Kraus.IsInjective A₀) (D₁ : ℕ) :
    0 < mixedEndpointBoundaryCondition A₀ hA₀ D₁ :=
  mul_pos (sq_pos_of_pos (mixedEndpointBoundaryForwardBound_pos A₀ hA₀ D₁))
    (sq_pos_of_pos (mixedEndpointBoundaryInverseBound_pos A₀ hA₀ D₁))

/-- A gap of the actual compressed endpoint gives a gap of the actual
normalized sum, with the derived fixed-boundary loss: if every eigenvalue of
the compressed endpoint is `0` or at least `δ`, then every eigenvalue of the
normalized sum is `0` or at least `δ` divided by the boundary condition factor. -/
theorem mixedEndpointActiveNormalizedHamiltonian_gap_of_actual
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hA₀ : Kraus.IsInjective A₀) {δ : ℝ} (hδ : 0 < δ)
    (hGap : ∀ μ : ℂ, Module.End.HasEigenvalue
      (mixedEndpointActiveHamiltonian A₀ A₁ (N + 1)) μ → μ = 0 ∨ (δ : ℂ) ≤ μ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue
      (mixedEndpointActiveNormalizedHamiltonian (D₁ := D₁) A₀ N) μ →
        μ = 0 ∨ ((δ / mixedEndpointBoundaryCondition A₀ hA₀ D₁ : ℝ) : ℂ) ≤ μ := by
  let F := activeBoundaryNormalizationEquivES (D₁ := D₁) A₀ hA₀ (N + 1)
  have hGap' : ∀ μ : ℂ, Module.End.HasEigenvalue (∑ p : MixedEndpointActiveEdgeSite N,
      mixedEndpointActiveLocalInteraction A₀ A₁ (mixedEndpointActiveEdgeStart p)) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
    simpa only [← mixedEndpointActiveHamiltonian_eq_sum_edges] using hGap
  have h := F.symm.forall_hasEigenvalue_sum_deformedConstraintProjection
    (fun p : MixedEndpointActiveEdgeSite N =>
      mixedEndpointActiveLocalInteraction A₀ A₁ (mixedEndpointActiveEdgeStart p))
    (fun p => mixedEndpointActiveLocalInteraction_isSymmetricProjection A₀ A₁ _)
    (mixedEndpointBoundaryInverseBound_pos A₀ hA₀ D₁)
    (mixedEndpointBoundaryForwardBound_pos A₀ hA₀ D₁) hδ
    (norm_activeBoundaryNormalizationEquivES_symm_apply_le A₀ hA₀)
    (norm_activeBoundaryNormalizationEquivES_apply_le A₀ hA₀) hGap'
  have hden : mixedEndpointBoundaryInverseBound A₀ hA₀ D₁ ^ 2 *
      mixedEndpointBoundaryForwardBound A₀ hA₀ D₁ ^ 2 =
        mixedEndpointBoundaryCondition A₀ hA₀ D₁ := mul_comm _ _
  rw [hden] at h
  simpa only [F, activeBoundaryNormalization_symm_deformed_actualLocal_eq_normalized A₀ A₁ hA₀,
    mixedEndpointActiveNormalizedHamiltonian] using h

/-- Conversely the normalized sum's gap gives a gap of the actual active
Hamiltonian, through its proved canonical local constraints: the lower bound on
the nonzero eigenvalues loses the same boundary condition factor. -/
theorem mixedEndpointActiveHamiltonian_gap_of_normalized
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hA₀ : Kraus.IsInjective A₀) {δ : ℝ} (hδ : 0 < δ)
    (hGap : ∀ μ : ℂ, Module.End.HasEigenvalue
      (mixedEndpointActiveNormalizedHamiltonian (D₁ := D₁) A₀ N) μ → μ = 0 ∨ (δ : ℂ) ≤ μ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (mixedEndpointActiveHamiltonian A₀ A₁ (N + 1)) μ →
      μ = 0 ∨ ((δ / mixedEndpointBoundaryCondition A₀ hA₀ D₁ : ℝ) : ℂ) ≤ μ := by
  let F := activeBoundaryNormalizationEquivES (D₁ := D₁) A₀ hA₀ (N + 1)
  have hGap' : ∀ μ : ℂ, Module.End.HasEigenvalue (∑ p : MixedEndpointActiveEdgeSite N,
      mixedEndpointActiveNormalizedLocalInteraction (D₁ := D₁) A₀ p) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := hGap
  have h := F.forall_hasEigenvalue_sum_deformedConstraintProjection
    (fun p : MixedEndpointActiveEdgeSite N =>
      mixedEndpointActiveNormalizedLocalInteraction (D₁ := D₁) A₀ p)
    (mixedEndpointActiveNormalizedLocalInteraction_isSymmetricProjection A₀)
    (mixedEndpointBoundaryForwardBound_pos A₀ hA₀ D₁)
    (mixedEndpointBoundaryInverseBound_pos A₀ hA₀ D₁) hδ
    (norm_activeBoundaryNormalizationEquivES_apply_le A₀ hA₀)
    (norm_activeBoundaryNormalizationEquivES_symm_apply_le A₀ hA₀) hGap'
  simpa only [F, activeBoundaryNormalization_deformed_normalizedLocal_eq_actual A₀ A₁ hA₀,
    ← mixedEndpointActiveHamiltonian_eq_sum_edges, mixedEndpointBoundaryCondition] using h

/-- The actual compressed zero-endpoint Hamiltonian has a positive gap
uniform in all sufficiently large active-chain lengths: every eigenvalue is `0`
or at least the gap. The proof derives
its reference gap from the ordinary injective tensor, then uses the actual
termwise boundary normalizations and the proved free-exterior factorization.
No endpoint gap, local-kernel identity, or reduction is assumed. -/
theorem exists_mixedEndpointActiveHamiltonian_uniform_gap
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hA₀ : Kraus.IsInjective A₀) :
    ∃ W : ℕ, 1 ≤ W ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, W ≤ N → ∀ μ : ℂ, Module.End.HasEigenvalue
        (mixedEndpointActiveHamiltonian A₀ A₁ N) μ → μ = 0 ∨ (δ : ℂ) ≤ μ := by
  by_cases hD₀ : D₀ = 0
  · subst D₀
    refine ⟨1, le_rfl, 1, zero_lt_one, fun N _ μ hμ ↦ ?_⟩
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    refine absurd ?_ hv.2
    apply PiLp.ext
    rintro ⟨a, ⟨b, σ, c⟩, e⟩
    exact Fin.elim0 b
  · let : NeZero D₀ := ⟨hD₀⟩
    obtain ⟨W, hW, δ, hδ, hGap₀⟩ :=
      exists_mixedEndpointActiveHamiltonian_zeroSector_uniform_gap A₀ hA₀
    let C₀ := mixedEndpointBoundaryCondition A₀ hA₀ 0
    let C₁ := mixedEndpointBoundaryCondition A₀ hA₀ D₁
    have hC₀ : 0 < C₀ := mixedEndpointBoundaryCondition_pos A₀ hA₀ 0
    have hC₁ : 0 < C₁ := mixedEndpointBoundaryCondition_pos A₀ hA₀ D₁
    have hδ' : 0 < δ / C₀ := div_pos hδ hC₀
    refine ⟨max 1 W, le_max_left _ _, δ / C₀ / C₁, div_pos hδ' hC₁, ?_⟩
    intro N hWN
    cases N with
    | zero => have := le_max_left 1 W; omega
    | succ n =>
      have hGapZero := mixedEndpointActiveNormalizedHamiltonian_gap_of_actual
        A₀ emptyEndpointTensor hA₀ hδ (hGap₀ (n + 1) (by omega))
      exact mixedEndpointActiveHamiltonian_gap_of_normalized A₀ A₁ hA₀ hδ' fun μ hμ ↦
        hGapZero μ
          ((mixedEndpointActiveNormalizedHamiltonian_hasEigenvalue_iff_zeroSector
            (D₁ := D₁) A₀ n μ).mp hμ)

/-- The nonzero eigenvalues of the actual extended first-endpoint open Hamiltonian have a
positive volume-independent lower bound for all sufficiently large windows. The inactive
sectors contribute the derived one-half lower bound. The two exterior
registers remain free, so no smaller padded-endpoint ground space is used.
Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem exists_uniform_mixedEndpoint_open_zero_gap
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hA₀ : Kraus.IsInjective A₀) :
    ∃ W : ℕ, 3 ≤ W ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, W ≤ N → ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
          (chainTranslates 2 N (mixedEndpointParentInteraction A₀ A₁ 0)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨W, hW, δ, hδ, hGap⟩ :=
    exists_mixedEndpointActiveHamiltonian_uniform_gap A₀ A₁ hA₀
  refine ⟨W + 1 + 1, by omega, min δ (1 / 2), lt_min hδ (by norm_num), ?_⟩
  intro N hWN
  have hlen : N - 2 + 1 + 1 = N := by omega
  rw [← hlen]
  exact mixedEndpoint_open_gap_of_active_gap A₀ A₁ (hGap (N - 2) (by omega))

end
end MPOSymmetry
end MPSTensor

end MixedEndpointOpenGap

section MixedEndpointRightOpenGap

/-!
## A derived uniform open gap at the second mixed endpoint

The actual second-endpoint open Hamiltonian is unitarily conjugate to the
first-endpoint Hamiltonian for the reversed pair. Its uniform gap therefore
follows from the bounded-boundary comparison already proved at zero, with
no change in the constant and no assumption about its ground space.

Source: arXiv:2203.12563, Section 5, lines 1690–1692.
-/

open scoped InnerProductSpace ComplexOrder

namespace MPSTensor
namespace MPOSymmetry

open ManyBody.Interaction (chainTranslates)

variable {D₀ D₁ : ℕ}

/-- The nonzero eigenvalues of the actual extended second-endpoint open Hamiltonian have a
positive lower bound uniform in all sufficiently large windows. Its reference gap, sector
reduction, local projections, and kernel transport are derived. -/
theorem exists_uniform_mixedEndpoint_open_one_gap
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hA₁ : Kraus.IsInjective A₁) :
    ∃ W : ℕ, 3 ≤ W ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, W ≤ N → ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
          (chainTranslates 2 N (mixedEndpointParentInteraction A₀ A₁ 1)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨W, hW, δ, hδ, hGap⟩ := exists_uniform_mixedEndpoint_open_zero_gap A₁ A₀ hA₁
  refine ⟨W, hW, δ, hδ, ?_⟩
  intro N hWN μ hμ
  exact hGap N hWN μ ((ManyBody.hasEigenvalue_iff_of_intertwine
    (physicalReindexLinearIsometryEquiv (mixedEndpointPhysicalSwap D₀ D₁) N).toLinearEquiv
    (mixedEndpoint_hamiltonian_chainTranslates_one_apply_swap A₀ A₁ N) μ).mp hμ)

/-- One eventual lower bound on the nonzero eigenvalues works at both endpoints, retaining the
actual extended ground spaces at each end. -/
theorem exists_uniform_mixedEndpoint_open_endpoints_gap
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hA₀ : Kraus.IsInjective A₀) (hA₁ : Kraus.IsInjective A₁) :
    ∃ W : ℕ, 3 ≤ W ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ p : ℝ, p = 0 ∨ p = 1 → ∀ N : ℕ, W ≤ N →
        ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
            (chainTranslates 2 N (mixedEndpointParentInteraction A₀ A₁ p)).hamiltonian) μ →
          μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨W₀, hW₀, δ₀, hδ₀, hGap₀⟩ := exists_uniform_mixedEndpoint_open_zero_gap A₀ A₁ hA₀
  obtain ⟨W₁, hW₁, δ₁, hδ₁, hGap₁⟩ := exists_uniform_mixedEndpoint_open_one_gap A₀ A₁ hA₁
  refine ⟨max W₀ W₁, hW₀.trans (le_max_left _ _), min δ₀ δ₁, lt_min hδ₀ hδ₁, ?_⟩
  rintro p (rfl | rfl) N hWN
  · exact ManyBody.forall_hasEigenvalue_mono (min_le_left _ _)
      (hGap₀ N ((le_max_left _ _).trans hWN))
  · exact ManyBody.forall_hasEigenvalue_mono (min_le_right _ _)
      (hGap₁ N ((le_max_right _ _).trans hWN))

end MPOSymmetry
end MPSTensor

end MixedEndpointRightOpenGap

section MixedEndpointUniformPathGap

/-!
## A uniform periodic gap along the closed mixed interpolation

The Hamiltonian of the translates of the extended mixed interaction is gapped at zero, with
one positive gap for the closed parameter interval and every ring of at least two sites: its
kernel is nonzero and every nonzero eigenvalue is at least the gap.
Only positivity of the two endpoint bond dimensions and one-site
injectivity of the two given endpoint tensors are required.

The endpoint open-gap estimates and the injective interior supply strict
finite windows. A smaller strict window bound persists near each parameter.
Knabe's estimate applies to the canonical parent strictly inside the
interval; the independent actual endpoint periodic estimates cover its
ends. Compactness makes the resulting large-volume bound uniform, and
continuity of the actual periodic kernel handles the finitely many shorter
rings. The conclusion concerns the gap of this concrete interpolation.

Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563, Section 5,
lines 1687–1692; the compact finite-window argument is arXiv:1010.3732,
Appendix A, lines 2575–2578.
-/

open scoped InnerProductSpace Topology ComplexOrder

namespace MPSTensor
namespace MPOSymmetry

open ManyBody.Interaction (translationInvariant chainTranslates)

variable {D₀ D₁ : ℕ}

/-- A point of the unit interval other than its two endpoints lies in the
open interval. -/
private theorem mem_Ioo_of_not_endpoint {γ : unitInterval}
    (hend : ¬((γ : ℝ) = 0 ∨ (γ : ℝ) = 1)) : (γ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hzero : (γ : ℝ) ≠ 0 := fun h => hend (Or.inl h)
  have hone : (γ : ℝ) ≠ 1 := fun h => hend (Or.inr h)
  exact ⟨lt_of_le_of_ne γ.property.left (Ne.symm hzero),
    lt_of_le_of_ne γ.property.right hone⟩

/-- Every parameter of the closed mixed path admits a strict finite open
window for its actual extended interaction. At an endpoint this is derived
from its eventual open gap; in the interior it follows from injectivity
and the exact canonical open kernel. Source: arXiv:2203.12563, Section 5,
lines 1690–1692. -/
private theorem exists_strict_mixedEndpoint_open_window [NeZero D₀] [NeZero D₁]
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (h₀ : Kraus.IsInjective A₀) (h₁ : Kraus.IsInjective A₁)
    (γ : unitInterval) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ η : ℝ, 1 < (m : ℝ) * η ∧ ManyBody.IsGapped
      (chainTranslates 2 (m + 1) (mixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian 0 η := by
  have hne (m : ℕ) (hm : 2 ≤ m) :=
    groundSpace_mixedEndpoint_hamiltonian_chainTranslates_ne_bot A₀ A₁ h₀ h₁
      (NeZero.pos D₀) (NeZero.pos D₁) γ (by omega : 2 ≤ m + 1)
  by_cases hend : (γ : ℝ) = 0 ∨ (γ : ℝ) = 1
  · obtain ⟨W, hW, η, hη, hgap⟩ :=
      exists_uniform_mixedEndpoint_open_endpoints_gap A₀ A₁ h₀ h₁
    obtain ⟨n, hn⟩ := exists_lt_nsmul hη (1 : ℝ)
    let m := n + W
    have hm : 2 ≤ m := by dsimp only [m]; omega
    have hnum : 1 < (m : ℝ) * η := by
      have hnm : (n : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (by dsimp only [m]; omega : n ≤ m)
      calc
        (1 : ℝ) < n • η := hn
        _ = (n : ℝ) * η := by simp only [nsmul_eq_mul]
        _ ≤ (m : ℝ) * η := mul_le_mul_of_nonneg_right hnm hη.le
    exact ⟨m, hm, η, hnum, ManyBody.isGapped_zero_iff.mpr
      ⟨hne m hm, hgap γ hend (m + 1) (by dsimp only [m]; omega)⟩⟩
  have hγ := mem_Ioo_of_not_endpoint hend
  let : NeZero (D₀ + D₁) := ⟨by have := NeZero.ne D₀; omega⟩
  have hInj := isInjective_mixedEndpointInterpolation A₀ A₁ h₀ h₁ hγ
  obtain ⟨m, hm, η, hnum, hgap⟩ :=
    exists_strict_hamiltonian_parentChainInteraction_two_window_of_isInjective _ hInj
  refine ⟨m, hm, η, hnum, ManyBody.isGapped_zero_iff.mpr ⟨hne m hm, ?_⟩⟩
  rw [mixedEndpoint_hamiltonian_chainTranslates_eq_of_mem_Ioo A₀ A₁ hγ]
  exact hgap

/-- Near every parameter of the closed path, one positive lower bound on the nonzero
eigenvalues and one length threshold work for the actual periodic Hamiltonians. The canonical
Knabe estimate is used only in the interior; the independently derived
endpoint periodic gaps cover the endpoints. Source: arXiv:2203.12563,
Section 5, lines 1690–1692; arXiv:1010.3732, Appendix A. -/
private theorem eventually_mixedEndpoint_periodic_long_gap [NeZero D₀] [NeZero D₁]
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (h₀ : Kraus.IsInjective A₀) (h₁ : Kraus.IsInjective A₁)
    (γ₀ : unitInterval) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ᶠ γ : unitInterval in 𝓝 γ₀,
      ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (translationInvariant N
          (mixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian) μ → μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨m, hm, η, hnum, hgap⟩ :=
    exists_strict_mixedEndpoint_open_window A₀ A₁ h₀ h₁ γ₀
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hthreshold : 1 / (m : ℝ) < η :=
    (div_lt_iff₀ hmpos).mpr (by simpa only [mul_comm] using hnum)
  obtain ⟨η', hη'lower, hη'upper⟩ := exists_between hthreshold
  have hnearReal := eventually_isGapped_mixedEndpoint_hamiltonian_chainTranslates A₀ A₁ h₀ h₁
    (NeZero.pos D₀) (NeZero.pos D₁) (by omega : 2 ≤ m + 1) hη'upper hgap
  have hnear := (show ContinuousAt (fun γ : unitInterval => (γ : ℝ)) γ₀
    from continuous_subtypeVal.continuousAt).eventually hnearReal
  have hnum' : 1 < (m : ℝ) * η' := by
    simpa only [mul_comm] using (div_lt_iff₀ hmpos).mp hη'lower
  let δK : ℝ := ((m : ℝ) * η' - 1) / ((m : ℝ) - 1)
  have hδK : 0 < δK := by
    apply div_pos (sub_pos.mpr hnum')
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨δE, hδE, hEndpoint⟩ :=
    exists_uniform_isGapped_mixedEndpoint_hamiltonian_translationInvariant_endpoints
      A₀ A₁ h₀ h₁
  refine ⟨min δK δE, lt_min hδK hδE, 2 * m, ?_⟩
  filter_upwards [hnear] with γ hOpen
  intro N _ hN
  by_cases hend : (γ : ℝ) = 0 ∨ (γ : ℝ) = 1
  · exact ManyBody.forall_hasEigenvalue_mono (min_le_right δK δE)
      (ManyBody.isGapped_zero_iff.mp (hEndpoint γ hend N (by omega))).right
  have hγ := mem_Ioo_of_not_endpoint hend
  have hOpenCanonical : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
      (parentChainInteraction (mixedEndpointInterpolation A₀ A₁ γ) 2
        (m + 2 - 1)).hamiltonian) μ → μ = 0 ∨ (η' : ℂ) ≤ μ := by
    rw [show m + 2 - 1 = m + 1 by omega,
      ← mixedEndpoint_hamiltonian_chainTranslates_eq_of_mem_Ioo A₀ A₁ hγ]
    exact (ManyBody.isGapped_zero_iff.mp hOpen).right
  have hKnabe :=
    (hamiltonian_parentRingInteraction_gap_of_hamiltonian_parentChainInteraction_gap
      (mixedEndpointInterpolation A₀ A₁ γ) (R := 2) (m := m) (by norm_num) hm
      (by simpa only [Nat.cast_ofNat, show ((2 : ℝ) - 1) ^ 2 = 1 by norm_num] using hnum')
      hOpenCanonical).right N hN
  rw [mixedEndpoint_hamiltonian_translationInvariant_eq_of_mem_Ioo A₀ A₁ hγ]
  refine ManyBody.forall_hasEigenvalue_mono (min_le_left δK δE) ?_
  simpa only [δK, Nat.cast_ofNat, show ((2 : ℝ) - 1) ^ 2 = 1 by norm_num,
    show (m : ℝ) - 2 + 1 = (m : ℝ) - 1 by ring] using hKnabe

/-- Compactness gives one lower bound on the nonzero eigenvalues for the actual mixed periodic
path at all sufficiently large lengths, allowing the strict open-window length to
vary with the parameter. Source: arXiv:2203.12563, Section 5,
lines 1690–1692; arXiv:1010.3732, Appendix A. -/
private theorem exists_uniform_mixedEndpoint_periodic_long_gap [NeZero D₀] [NeZero D₁]
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (h₀ : Kraus.IsInjective A₀) (h₁ : Kraus.IsInjective A₁) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ γ : unitInterval, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (translationInvariant N
        (mixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian) μ → μ = 0 ∨ (δ : ℂ) ≤ μ := by
  have hcompact : IsCompact (Set.univ : Set unitInterval) := isCompact_univ
  obtain ⟨δ, hδ, N₀, hgap⟩ := hcompact.exists_uniform_pos_nat_bounds
    (fun δ N₀ γ => ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (translationInvariant N
        (mixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian) μ → μ = 0 ∨ (δ : ℂ) ≤ μ)
    (by
      intro δ δ' N₀ γ hle hgap N _ hN
      exact ManyBody.forall_hasEigenvalue_mono hle (hgap N hN))
    (by
      intro δ N₀ N₁ γ hle hgap N _ hN
      exact hgap N (hle.trans hN))
    (fun γ _ => eventually_mixedEndpoint_periodic_long_gap A₀ A₁ h₀ h₁ γ)
  exact ⟨δ, hδ, N₀, fun γ => hgap γ (Set.mem_univ γ)⟩

/-- The Hamiltonian of the translates of the actual extended mixed interaction of two one-site
injective endpoint tensors is gapped at zero with one positive gap over the whole closed
parameter interval and every ring of length at least two. All strict open
windows, endpoint periodic gaps, and fixed-volume kernel continuity are
derived from the endpoint tensors. Source: arXiv:2203.12563, Section 5,
lines 1687–1692; arXiv:1010.3732, Appendix A, lines 2575–2578. -/
theorem exists_uniform_isGapped_mixedEndpoint_hamiltonian_translationInvariant_path
    [NeZero D₀] [NeZero D₁]
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (h₀ : Kraus.IsInjective A₀) (h₁ : Kraus.IsInjective A₁) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      ManyBody.IsGapped
        (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian 0 δ := by
  obtain ⟨δ₀, hδ₀, N₀, hlong⟩ :=
    exists_uniform_mixedEndpoint_periodic_long_gap A₀ A₁ h₀ h₁
  obtain ⟨δ, hδ, hgap⟩ := Nat.exists_pos_forall_of_eventually
    (P := fun N δ => ∀ hN : 2 ≤ N, ∀ γ : unitInterval,
      haveI : NeZero N := ⟨by omega⟩;
      ManyBody.IsGapped
        (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian 0 δ)
    (fun N η δ hle h hN γ => (h hN γ).mono hle)
    (fun N => by
      by_cases hN : 2 ≤ N
      · obtain ⟨η, hη, hfixed⟩ :=
          exists_uniform_isGapped_mixedEndpoint_hamiltonian_translationInvariant_fixed_volume
            A₀ A₁ h₀ h₁ hN
        exact ⟨η, hη, fun _ => hfixed⟩
      · exact ⟨1, one_pos, fun h => (hN h).elim⟩)
    hδ₀ (fun N hN h2 γ =>
      haveI : NeZero N := ⟨by omega⟩
      ManyBody.isGapped_zero_iff.mpr
        ⟨groundSpace_mixedEndpoint_hamiltonian_translationInvariant_ne_bot A₀ A₁ h₀ h₁ γ h2,
          hlong γ N hN⟩)
  exact ⟨δ, hδ, fun γ N hN => hgap N hN γ⟩

end MPOSymmetry
end MPSTensor

end MixedEndpointUniformPathGap
