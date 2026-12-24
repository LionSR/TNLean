/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Information.CoarseInformation
public import TNLean.PEPS.AreaLaw.CollarEntropy.CollarInformation.PhysicalCollarInformation
public import TNLean.PEPS.AreaLaw.RangeSquareGroundState
public import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# Coarse mutual information from the global spectral gap

The physical sublinear collar bound discharges the remaining premise in Proposition 3.1
of the polynomial-PEPS manuscript. The constants precede the scale, finite domain,
Hamiltonian, ground vector and regions. The first physical region may be any subset of
the sampled rectangle union; empty samples and arbitrary choices of rectangle sides are
included. No collar or area-law estimate is assumed.

At every interaction range `R`, the collar constant and threshold at the transport constants of the
companion library are closed-form functions of `q, R, J, Δ` (`collarConstantClosed`,
`collarThresholdClosed`), and so are the constant and the scale threshold of Proposition 3.1. The
polynomial-PEPS manuscript treats only nearest-neighbour interactions, so the statements at range
`R` are auxiliary results.

Source: polynomial-PEPS manuscript, Proposition 3.1 (`prop:coarse`),
`02-information.tex`, lines 91–145, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

open ManyBody (Config Qudits SquareLatticeVertex)
open scoped Matrix.Norms.L2Operator

open ManyBody (IsGapped groundSpace SquareInteraction PlaneInteraction rectangleEmbedding supDist
  natCast_supDist rectangleSiteEquiv rectangleSiteEquiv_val)

namespace TNLean.PEPS.Approximation

open AreaLaw

/-! ### The collar constants at range `R` -/

/-- The safe-box constant of area-law Proposition 9.5 at interaction range `R`, at the transport
constants of the companion library: `Scan.physicalBoxConstantExplicit q R J Δ` at threshold
`1/8`, entropy constant `200000` with exponent `2`, and energy constant
`3 (18 π² + 6144 e^{π² + 1})` with exponent `4`. Source: area-law Proposition 9.5,
`08-scanner.tex`, lines 681–805, with Proposition 7.4, `06-transport.tex`, lines 377–434. -/
noncomputable def collarBoxConstantClosed (q R : ℕ) (J Δ : ℝ) : ℝ :=
  AreaLaw.Scan.physicalBoxConstantExplicit q R J Δ TensorPower.ReplicaTransport.transportThreshold
    TensorPower.ReplicaTransport.transportEntropyConst
    TensorPower.ReplicaTransport.transportEntropyExponent
    TensorPower.ReplicaTransport.transportEnergyConst
    TensorPower.ReplicaTransport.transportEnergyExponent

/-- The constant of the sublinear collar bound at range `R`, at the transport constants of the
companion library: `sublinearCollarConstant q J Δ (collarBoxConstantClosed q R J Δ)`. Source:
area-law Proposition 9.6, `08-scanner.tex`, lines 808–827 and 942–943. -/
noncomputable def collarConstantClosed (q R : ℕ) (J Δ : ℝ) : ℝ :=
  AreaLaw.sublinearCollarConstant q J Δ (collarBoxConstantClosed q R J Δ)

/-- The threshold of the sublinear collar bound at range `R`, at the transport constants of the
companion library, with the truncation constant `latticeTruncationRadiusConstant R J Δ 10`.
Source: area-law Proposition 9.6, `08-scanner.tex`, lines 808–827 and 942–943. -/
noncomputable def collarThresholdClosed (q R : ℕ) (J Δ : ℝ) : ℕ :=
  AreaLaw.sublinearCollarThreshold q R J Δ (collarBoxConstantClosed q R J Δ)
    (ManyBody.latticeTruncationRadiusConstant R J Δ 10)
    TensorPower.ReplicaTransport.transportThreshold
    TensorPower.ReplicaTransport.transportEntropyConst
    TensorPower.ReplicaTransport.transportEntropyExponent
    TensorPower.ReplicaTransport.transportEnergyConst
    TensorPower.ReplicaTransport.transportEnergyExponent

/-- **Proposition 9.6 at range `R`, at closed-form constants.** For `q ≥ 1`, `J ≥ 0`,
`Δ > 0` and every clearance `D₀ > 2R + 10`, the sublinear collar bound at range `R`, clearance
`D₀` and template constant `24` holds with the constant `collarConstantClosed q R J Δ` and the
threshold `collarThresholdClosed q R J Δ`; neither depends on `D₀`. Source: area-law
Propositions 9.5 and 9.6, `08-scanner.tex`, lines 681–827 and 942–943, with Proposition 7.4,
`06-transport.tex`, lines 377–434. -/
theorem sublinearCollarBoundAt_closed {q R : ℕ} (hq : 1 ≤ q) {J Δ D₀ : ℝ} (hJ : 0 ≤ J)
    (hΔ : 0 < Δ) (hD₀ : 2 * (R : ℝ) + 10 < D₀) :
    AreaLaw.SublinearCollarBoundAt q R J Δ D₀ 24 (collarConstantClosed q R J Δ)
      (collarThresholdClosed q R J Δ) :=
  AreaLaw.sublinearCollarBound_real_explicit (D₀ := D₀) (Ctpl := 24) q R hq hJ hΔ hD₀
    (by norm_num) _ _ _ _ _ TensorPower.ReplicaTransport.transportThreshold_pos
    AreaLaw.Scan.CollarScan.finiteFamilyTransportBound_explicit

/-- Coarse mutual information on any finite induced domain, from the original
Hamiltonian and its full-system gap. The constants are uniform in the finite
physical data, scale and rectangle union.
Source: polynomial-PEPS manuscript, Proposition 3.1 (`prop:coarse`),
`02-information.tex`, lines 91–145. This version also allows arbitrary finite
induced domains and interaction range. -/
theorem coarse_mutualInformation_le {q R : ℕ} (hq : 1 ≤ q) {J Δ : ℝ}
    (hJ : 0 ≤ J) (hΔ : 0 < Δ) (N₀ : ℕ) (A₀ : ℝ) :
    ∃ β : ℝ, β < 1 ∧ ∃ C u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
      ∀ (Λ : Finset (ℤ × ℤ)) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)), IsPlaneGroundState R J Δ Ω →
        ∀ T : Finset (ℤ × ℤ), IsBoxUnion N₀ T →
          (∀ x ∈ T, ∀ y ∈ T, ((supDist x y : ℤ) : ℝ) ≤ A₀ * u) →
          ∀ X ⊆ Finset.univ.filter (fun x : ↥Λ ↦ x.val ∈ T),
          ∀ E : Finset ↥Λ,
            (∀ t ∈ T, ∀ y ∈ E, u ^ β < ((supDist t y.val : ℤ) : ℝ)) →
            ManyBody.regionMutualInformation Ω X E ≤ C := by
  exact ⟨_, beta_lt_one, _, _, coarse_mutualInformation_le_of_sublinearCollarBoundAt
    (sublinearCollarBoundAt_closed (R := R) (D₀ := 2 * (R : ℝ) + 11) hq hJ hΔ (by linarith))
    (amplificationBoundAt_collarAmplification hΔ _) N₀ A₀⟩

/-- Proposition 3.1 on the original square grid, with no assumed collar bound.
The constants precede the scale, Hamiltonian, ground vector, translated
rectangle union and both physical regions. The local dimension may be one
and the interaction bound may be zero.
Source: polynomial-PEPS manuscript, Proposition 3.1 (`prop:coarse`),
`02-information.tex`, lines 91–145. -/
theorem coarse_mutualInformation_le_square {q : ℕ} (hq : 1 ≤ q)
    {J Δ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (N₀ : ℕ) (A₀ : ℝ) :
    ∃ β : ℝ, β < 1 ∧ ∃ C u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
      ∀ (L : ℕ) (h : SquareInteraction L q) (_ : h.hamiltonian.IsHermitian)
          (_ : ∀ i, ‖h.term i‖ ≤ J) (E₀ : ℝ)
          (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))),
        ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
        groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
        ∀ c : ℤ × ℤ, ∀ T : Finset (ℤ × ℤ), IsBoxUnion N₀ T →
          (∀ x ∈ T, ∀ y ∈ T, ((supDist x y : ℤ) : ℝ) ≤ A₀ * u) →
          ∀ X ⊆ Finset.univ.filter (fun v : SquareLatticeVertex L L ↦ rectangleEmbedding v + c ∈ T),
          ∀ E : Finset (SquareLatticeVertex L L),
            (∀ t ∈ T, ∀ v ∈ E,
              u ^ β < ((supDist t (rectangleEmbedding v + c) : ℤ) : ℝ)) →
            ManyBody.regionMutualInformation Ω X E ≤ C := by
  classical
  obtain ⟨β, hβ, C, u₀, hmain⟩ :=
    coarse_mutualInformation_le (R := 1) hq hJ hΔ N₀ A₀
  refine ⟨β, hβ, C, u₀, fun u hu L h hh hhJ E₀ Ω hΩ hgap hspan c T hT hdiam X hX E hE ↦ ?_⟩
  set σ := rectangleSiteEquiv L L
  have hdist (x y : ℤ × ℤ) :
      (supDist (x + -c) y : ℤ) = (supDist x (y + c) : ℤ) := by
    simp only [natCast_supDist, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
      Prod.snd_neg]
    congr 2 <;> ring_nf
  have hdist' (x y : ℤ × ℤ) :
      (supDist (x + -c) (y + -c) : ℤ) = (supDist x y : ℤ) := by
    rw [hdist, neg_add_cancel_right]
  have h := hmain u hu (ManyBody.rectangularDomain L L)
    (ManyBody.rectangleAreaLawState Ω)
    (IsSquareGroundState.isRangeSquareGroundState ⟨h, hh, hhJ, E₀, hΩ, hgap, hspan⟩)
    (T.image fun t ↦ t + -c) (hT.translate (-c))
    (by
      simp only [Finset.mem_image]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [hdist']
      exact hdiam x hx y hy)
    (X.map σ.toEmbedding)
    (by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
      have hv' := (Finset.mem_filter.mp (hX hv)).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr
        ⟨rectangleEmbedding v + c, hv', ?_⟩⟩
      simp [σ])
    (E.map σ.toEmbedding)
    (by
      simp only [Finset.mem_image, Finset.mem_map]
      rintro _ ⟨t, ht, rfl⟩ _ ⟨v, hv, rfl⟩
      rw [Equiv.toEmbedding_apply, rectangleSiteEquiv_val, hdist]
      exact hE t ht v hv)
  rwa [ManyBody.rectangleAreaLawState, show ManyBody.rectangleConfigurationEquiv L L q =
    σ.arrowCongr (Equiv.refl (Fin q)) from rfl,
    finiteProductMutualInformation_relabel] at h

end TNLean.PEPS.Approximation
