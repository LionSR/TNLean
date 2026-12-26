/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.TorusCharge.TorusCorrelatedChargeFluxCrossing
public import TNLean.PEPS.Graph.Plaquette.VerticalTwoPlaquetteGeometry
import TNLean.PEPS.Injectivity.TorusCharge.TorusPhysicalChargeMotion
import TNLean.PEPS.Injectivity.TorusCharge.TorusPhysicalChargePairCreation
import TNLean.PEPS.Injectivity.TorusCharge.TorusPhysicalChargePairInterference
import TNLean.PEPS.Injectivity.Charge.RegularTwistedStateNonzero
import QICLean.Algebra.Combinatorics.ZModIntCast
import QICLean.Analysis.Isometry.UnitaryMulVecInner
import TNLean.PEPS.Injectivity.Charge.RegularChargeLabels
import TNLean.PEPS.Injectivity.Charge.RegularPhysicalChargeMotion
import TNLean.PEPS.Injectivity.Entropy.RegularTorusEntropy
import TNLean.PEPS.Injectivity.Regular.RegularCoherentGlobalTransport
import TNLean.PEPS.Injectivity.Regular.RegularRegionGaugeContraction
import Mathlib.LinearAlgebra.FreeModule.PID
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Representation.Character.DeltaPositive

/-!
# Chronological closed-torus charge–flux braid experiment and return probability

Starting from the global closed-torus flux-string state for a background flux `k`, a fixed
sequence of local physical unitaries prepares a correlated irreducible charge pair on six
sites below the string, transports one partner around the stationary partner onto the crossing
bond, executes the eight-site correlated charge–flux crossing, and returns the braided charge
to the adjacent pair configuration. A fixed six-site complete binary projection measurement
then yields the exact global normalized return probability `‖χ(k) / dim χ‖²`, with global
Euclidean norms tracked and nonvanishing proved at every chronological stage.

Source: SCP10, arXiv:1001.3807, Section 6.6, lines 2560–2615.
**Scope restriction (finite simple torus and regular action):** The horizontal period is at
least five and the vertical period at least four, with regular `G`-isometric site tensors and
all translations and periodic seams included. See
`docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.
-/

@[expose] public section

open ManyBody (Edge)
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace TNLean.PEPS

section FlatRegionLifting

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}
private abbrev SiteFn (Γ : SimpleGraph V) (G : Type*) (d : ℕ) :=
  (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ

private theorem regularWeighted_eq_untwisted_of_internal_one
    (a : SiteFn Γ G d) (R : Finset V) (u : Edge Γ → G)
    (hflat : ∀ e : Edge Γ, e.val.1 ∈ R → e.val.2 ∈ R → u e = 1)
    (F : ({e : Edge Γ // ManyBody.IsRegionIncidentEdge R e} → G) → ℂ)
    (hF : ∀ η, F (regularRegionGaugeIncidentLabels R (fun _ => 1) u η) = F η)
    (θ : RegionBoundaryEdge Γ R → G) :
    regularWeightedOpenRegionWeight a R u F θ = regularWeightedOpenRegionWeight a R (fun _ => 1) F
      (regularRegionBoundaryTransport R (fun _ => 1) u θ) := by
  classical
  have hge : regularRegionGaugeEdgeOperators R (fun _ => (1 : G)) u = fun _ => 1 := by
    funext e; unfold regularRegionGaugeEdgeOperators regularRegionGaugeResidual
    split_ifs with h <;> [simp [hflat e h.1 h.2]; rfl]
  funext σ; unfold regularWeightedOpenRegionWeight
  conv_rhs => rw [← Equiv.sum_comp (regularRegionGaugeIncidentLabels R (fun _ => 1) u)]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [regularRegionGaugeIncidentLabels_boundary,
    (regularRegionBoundaryTransport R (fun _ => 1) u).injective.eq_iff]
  split_ifs
  · rw [hF η]; congr 1; refine Finset.prod_congr rfl fun w _ => ?_
    have htw := regularRegionGaugeIncidentLabels_twisted R (fun _ => 1) u η w
    rw [hge] at htw; simp only [inv_one, one_mul] at htw; rw [htw]
  · rfl

private theorem sum_openRegionWeight_correlated_twisted
    (a : SiteFn Γ G d) (R : Finset V) (u : Edge Γ → G) (e₀ e₁ : RegionInternalEdge Γ R)
    (χ : G → ℂ) (p z : G) (θ : RegionBoundaryEdge Γ R → G) :
    (∑ q : G, openRegionWeight (groupBondTensor (regularEdgeCharacterSite
      (regularEdgeCharacterSite (regularTwistedSite a u) e₀.val
        (fun t => χ (p * q⁻¹ * z * t)) 1)
      e₁.val (fun t => if t = q then 1 else 0) 1)) R (fun f => Fintype.equivFin G (θ f))) =
    regularWeightedOpenRegionWeight a R u (fun η =>
      χ (p * (η ⟨e₁.val, Or.inl e₁.property.1⟩)⁻¹ * z *
        η ⟨e₀.val, Or.inl e₀.property.1⟩)) θ := by
  classical
  funext σ; simp only [Finset.sum_apply]
  simp_rw [openRegionWeight_groupBondTensor_eq_graphOpenRegionNetwork]
  unfold graphOpenRegionNetwork regularWeightedOpenRegionWeight
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs
  · have hp (e : RegionInternalEdge Γ R) (b : SiteFn Γ G d) (f : G → ℂ) :
        (∏ w : {v : V // v ∈ R}, regularEdgeCharacterSite b e.val f 1 w.val
          (fun j => η ⟨j.val, isRegionIncidentEdge_of_regionVertex R w j⟩) (σ w)) =
        f (η ⟨e.val, Or.inl e.property.1⟩) * ∏ w : {v : V // v ∈ R},
          b w.val (fun j => η ⟨j.val, isRegionIncidentEdge_of_regionVertex R w j⟩) (σ w) := by
      have hf (w : {v : V // v ∈ R}) : regularEdgeCharacterSite b e.val f 1 w.val
            (fun j => η ⟨j.val, isRegionIncidentEdge_of_regionVertex R w j⟩) (σ w) =
          (if w = ⟨e.val.val.1, e.property.1⟩ then f (η ⟨e.val, Or.inl e.property.1⟩) else 1) *
            b w.val (fun j => η ⟨j.val, isRegionIncidentEdge_of_regionVertex R w j⟩) (σ w) := by
        unfold regularEdgeCharacterSite; by_cases hw : w.val = e.val.val.1
        · obtain rfl : w = ⟨e.val.val.1, e.property.1⟩ := Subtype.ext hw; simp
        · simp [hw, show w ≠ ⟨e.val.val.1, e.property.1⟩
            from fun hs => hw (congrArg Subtype.val hs)]
      simp_rw [hf]; rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
    simp_rw [hp e₁, hp e₀]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, regularTwistedSite]
  · simp only [Finset.sum_const_zero]

omit [Group G] [DecidableEq G] in
private theorem place_mulVec_sum_stateCoeff_of_openColumns {I : Type*} [Fintype I]
    (R : Finset V) (a₀ : SiteFn Γ G d) (b₁ b₂ : I → SiteFn Γ G d) (c : ℂ)
    (M : Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) R) ℂ)
    (hcols : ∀ μ : RegionBoundaryEdge Γ R → Fin (Fintype.card G),
      M *ᵥ (∑ i, openRegionWeight (groupBondTensor (b₁ i)) R μ) =
        c • (∑ i, openRegionWeight (groupBondTensor (b₂ i)) R μ))
    (hout₁ : ∀ i v, v ∉ R → b₁ i v = a₀ v)
    (hout₂ : ∀ i v, v ∉ R → b₂ i v = a₀ v) :
    ManyBody.place (X := fun _ ↦ Fin _) R M *ᵥ (∑ i, stateCoeff (groupBondTensor (b₁ i))) =
      c • (∑ i, stateCoeff (groupBondTensor (b₂ i))) := by
  classical
  have hexp (b : I → SiteFn Γ G d) (ho : ∀ i v, v ∉ R → b i v = a₀ v) (σ τ) :
      (∑ i, stateCoeff (groupBondTensor (b i))) (assembleRegionσ R σ τ) =
        ∑ μ : RegionBoundaryEdge Γ R → Fin (Fintype.card G),
          (∑ i, openRegionWeight (groupBondTensor (b i)) R μ) σ *
          openRegionWeight (groupBondTensor a₀) (Finset.univ \ R)
            (regionComplementBoundaryConfig (groupBondTensor a₀) R μ) τ := by
    have hs (i : I) : stateCoeff (groupBondTensor (b i)) (assembleRegionσ R σ τ) =
        ∑ μ : RegionBoundaryEdge Γ R → Fin (Fintype.card G),
          openRegionWeight (groupBondTensor (b i)) R μ σ *
          openRegionWeight (groupBondTensor a₀) (Finset.univ \ R)
            (regionComplementBoundaryConfig (groupBondTensor a₀) R μ) τ := by
      rw [stateCoeff_eq_openRegionComplement _ R]
      exact Finset.sum_congr rfl fun μ _ => by
        rw [openRegionWeight_groupBondTensor_congr_on (Finset.univ \ R) (b i) a₀
          (fun v hv => ho i v (Finset.mem_sdiff.mp hv).2)]; rfl
    simp only [Finset.sum_apply, hs]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => (Finset.sum_mul ..).symm
  funext ξ; obtain ⟨⟨σ, τ⟩, rfl⟩ := (regionConfigEquiv (d := d) R).symm.surjective ξ
  change (ManyBody.place (X := fun _ ↦ Fin _) R M *ᵥ _) (assembleRegionσ R σ τ) =
    c * (∑ i, stateCoeff (groupBondTensor (b₂ i))) (assembleRegionσ R σ τ)
  rw [place_mulVec_assemble]
  simp only [Matrix.mulVec, dotProduct, hexp b₁ hout₁, Finset.mul_sum]
  rw [Finset.sum_comm]; simp only [← mul_assoc, ← Finset.sum_mul]
  rw [hexp b₂ hout₂, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by
    rw [← mul_assoc]; congr 1; exact congrFun (hcols μ) σ

/-- Lift an untwisted regional linear relation between correlated charge columns on `R`
into the global closed contraction for any background `u` trivial on internal bonds of `R`.
Covers both pair preparation and binary return measurement. Source: SCP10, lines 2505–2615. -/
theorem place_mulVec_regularCorrelatedChargeState_of_internal_one
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (R : Finset V) (u : Edge Γ → G)
    (hflat : ∀ e : Edge Γ, e.val.1 ∈ R → e.val.2 ∈ R → u e = 1) (e₀ e₁ : RegionInternalEdge Γ R)
    (χ₁ χ₂ : G → ℂ) (p₁ z₁ p₂ z₂ : G) (c : ℂ)
    (M : Matrix ({v : V // v ∈ R} → Fin d) ({v : V // v ∈ R} → Fin d) ℂ)
    (hcols : ∀ θ : RegionBoundaryEdge Γ R → G,
      M *ᵥ regularWeightedOpenRegionWeight a R (fun _ => 1) (fun η =>
          χ₁ (p₁ * (η ⟨e₁.val, Or.inl e₁.property.1⟩)⁻¹ * z₁ *
            η ⟨e₀.val, Or.inl e₀.property.1⟩)) θ =
        c • regularWeightedOpenRegionWeight a R (fun _ => 1) (fun η =>
          χ₂ (p₂ * (η ⟨e₁.val, Or.inl e₁.property.1⟩)⁻¹ * z₂ *
            η ⟨e₀.val, Or.inl e₀.property.1⟩)) θ) :
    ManyBody.place (X := fun _ ↦ Fin _) R M *ᵥ
        regularCorrelatedChargeState a u e₀.val e₁.val χ₁ p₁ z₁ =
      c • regularCorrelatedChargeState a u e₀.val e₁.val χ₂ p₂ z₂ := by
  classical
  have hout (χ : G → ℂ) (p z q : G) (v : V) (hv : v ∉ R) :
      regularEdgeCharacterSite (regularEdgeCharacterSite (regularTwistedSite a u) e₀.val
        (fun t => χ (p * q⁻¹ * z * t)) 1) e₁.val (fun t => if t = q then 1 else 0) 1 v =
      regularTwistedSite a u v := by
    funext α s; simp only [regularEdgeCharacterSite,
      show v ≠ e₀.val.val.1 from fun h => hv (h.symm ▸ e₀.property.1),
      show v ≠ e₁.val.val.1 from fun h => hv (h.symm ▸ e₁.property.1), ↓reduceDIte]
  apply place_mulVec_sum_stateCoeff_of_openColumns R (regularTwistedSite a u) _ _ c M
    (fun μ => ?_) (hout χ₁ p₁ z₁) (hout χ₂ p₂ z₂)
  let θ : RegionBoundaryEdge Γ R → G := fun f => (Fintype.equivFin G).symm (μ f)
  rw [show μ = fun f => Fintype.equivFin G (θ f) from
      funext fun f => ((Fintype.equivFin G).apply_symm_apply (μ f)).symm,
    sum_openRegionWeight_correlated_twisted, sum_openRegionWeight_correlated_twisted,
    regularWeighted_eq_untwisted_of_internal_one a R u hflat _
      (fun η => by simp [regularRegionGaugeIncidentLabels, e₀.property.1, e₁.property.1]),
    regularWeighted_eq_untwisted_of_internal_one a R u hflat _
      (fun η => by simp [regularRegionGaugeIncidentLabels, e₀.property.1, e₁.property.1])]
  exact hcols _

/-- Lift an untwisted local charge-motion operator on `R` to move the active charge `e_from`
to `e_to` in the closed correlated charge state for any background `u` trivial inside `R` and
any stationary partner edge `e_partner` with tail outside `R`.
Source: SCP10, lines 2489–2507 and 2560–2615. -/
theorem place_mulVec_regularCorrelatedChargeState_move_of_internal_one
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (R : Finset V) (u : Edge Γ → G)
    (hflat : ∀ e : Edge Γ, e.val.1 ∈ R → e.val.2 ∈ R → u e = 1)
    (e_from e_to : RegionInternalEdge Γ R) (e_partner : Edge Γ) (hpartner : e_partner.val.1 ∉ R)
    (W : Matrix ({v : V // v ∈ R} → Fin d) ({v : V // v ∈ R} → Fin d) ℂ)
    (hcols : ∀ (χ : G → ℂ) (p : G) (θ : RegionBoundaryEdge Γ R → G),
      W *ᵥ openRegionWeight (groupBondTensor (regularEdgeCharacterSite a e_from.val χ p)) R
          (fun f => Fintype.equivFin G (θ f)) =
        openRegionWeight (groupBondTensor (regularEdgeCharacterSite a e_to.val χ p)) R
          (fun f => Fintype.equivFin G (θ f)))
    (χ : G → ℂ) (p z : G) :
    ManyBody.place (X := fun _ ↦ Fin _) R W *ᵥ
        regularCorrelatedChargeState a u e_from.val e_partner χ p z =
      regularCorrelatedChargeState a u e_to.val e_partner χ p z := by
  classical
  unfold regularCorrelatedChargeState; rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  let f : G → ℂ := fun t => χ (p * q⁻¹ * z * t)
  let mk (e : RegionInternalEdge Γ R) := regularEdgeCharacterSite
    (regularEdgeCharacterSite (regularTwistedSite a u) e.val f 1) e_partner
    (fun t => if t = q then 1 else 0) 1
  change ManyBody.place (X := fun _ ↦ Fin _) R W *ᵥ stateCoeff (groupBondTensor (mk e_from)) =
    stateCoeff (groupBondTensor (mk e_to))
  apply place_mulVec_stateCoeff_of_openColumns R (mk e_from) (mk e_to) W
  · intro μ; let θ : RegionBoundaryEdge Γ R → G := fun g => (Fintype.equivFin G).symm (μ g)
    have hred (e : RegionInternalEdge Γ R) : openRegionWeight (groupBondTensor (mk e)) R μ =
        openRegionWeight (groupBondTensor (regularEdgeCharacterSite a e.val f 1)) R
          (fun g => Fintype.equivFin G (regularRegionBoundaryTransport R (fun _ => 1) u θ g)) := by
      rw [openRegionWeight_groupBondTensor_congr_on R (mk e)
        (regularEdgeCharacterSite (regularTwistedSite a u) e.val f 1) (fun v hv => by
          funext α s; simp only [mk, regularEdgeCharacterSite,
            show v ≠ e_partner.val.1 from fun h => hpartner (h ▸ hv), ↓reduceDIte]) μ,
        show μ = fun g => Fintype.equivFin G (θ g) from
          funext fun g => ((Fintype.equivFin G).apply_symm_apply (μ g)).symm,
        openRegionWeight_regularEdgeCharacterSite_eq_weighted a R u e.val e.property.1 f 1 θ,
        regularWeighted_eq_untwisted_of_internal_one a R u hflat _
          (fun η => by simp [regularRegionGaugeIncidentLabels, e.property.1]) θ,
        regularWeightedOpenRegionWeight_eq_openRegionWeight_regularEdgeCharacterSite a R e f 1]
    rw [hred e_from, hred e_to]
    exact hcols f 1 (regularRegionBoundaryTransport R (fun _ => 1) u θ)
  · intro v hv; funext α s; simp only [mk, regularEdgeCharacterSite,
      show v ≠ e_from.val.val.1 from fun h => hv (h.symm ▸ e_from.property.1),
      show v ≠ e_to.val.val.1 from fun h => hv (h.symm ▸ e_to.property.1), ↓reduceDIte]

private theorem weighted_eq_pairOpenMatrix (a : SiteFn Γ G d) (R : Finset V)
    (e₀ e₁ : RegionInternalEdge Γ R) (χ : G → ℂ) (p : G) (θ : RegionBoundaryEdge Γ R → G) :
    (fun s => regularChargePairOpenRegionMatrix a R e₀ e₁ χ p s θ) =
      regularWeightedOpenRegionWeight a R (fun _ => 1) (fun η =>
        χ (p * (η ⟨e₁.val, Or.inl e₁.property.1⟩)⁻¹ * 1 *
          η ⟨e₀.val, Or.inl e₀.property.1⟩)) θ := by
  classical
  have htw (w : V) (α : IncidentEdge Γ w → G) :
      regularTwistedLabels (fun _ : Edge Γ => (1 : G)) w α = α := by
    funext i; simp [regularTwistedLabels]
  funext s; unfold regularWeightedOpenRegionWeight regularChargePairOpenRegionMatrix
  refine Finset.sum_congr rfl fun η _ => ?_; split_ifs <;> [simp [htw]; rfl]

end FlatRegionLifting

section CharacterReturnBounds

variable {G : Type*} [Group G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private theorem character_defect_trace_eq (σ : Representation ℂ G H) [σ.IsIrreducible]
    (hσ : ∀ g, LinearMap.adjoint (σ g) = σ g⁻¹) (k : G) :
    ((LinearMap.toMatrix (stdOrthonormalBasis ℂ H).toBasis (stdOrthonormalBasis ℂ H).toBasis
        (σ k - (σ.character k / (Module.finrank ℂ H : ℂ)) • (1 : H →ₗ[ℂ] H)))ᴴ *
      LinearMap.toMatrix (stdOrthonormalBasis ℂ H).toBasis (stdOrthonormalBasis ℂ H).toBasis
        (σ k - (σ.character k / (Module.finrank ℂ H : ℂ)) • (1 : H →ₗ[ℂ] H))).trace =
      (((Module.finrank ℂ H : ℝ) *
        (1 - ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2) : ℝ) : ℂ) := by
  let b := stdOrthonormalBasis ℂ H; let d : ℂ := Module.finrank ℂ H
  let c : ℂ := σ.character k / d; let A : H →ₗ[ℂ] H := σ k - c • 1
  have hd_ne : d ≠ 0 := Nat.cast_ne_zero.mpr (Representation.finrank_pos_of_isIrreducible σ).ne'
  have hAdj : LinearMap.adjoint A = σ k⁻¹ - star c • (1 : H →ₗ[ℂ] H) := by
    simp only [A, map_sub, map_smulₛₗ, starRingEnd_apply, hσ]
    rw [show LinearMap.adjoint (1 : H →ₗ[ℂ] H) = 1 from LinearMap.adjoint_id]
  change ((LinearMap.toMatrix b.toBasis b.toBasis A)ᴴ *
      LinearMap.toMatrix b.toBasis b.toBasis A).trace =
    (((Module.finrank ℂ H : ℝ) * (1 - ‖c‖ ^ 2) : ℝ) : ℂ)
  rw [← LinearMap.toMatrix_adjoint b b, ← LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis,
    ← LinearMap.trace_eq_matrix_trace ℂ b.toBasis, hAdj]
  have hcomp :
      (σ k⁻¹ - star c • (1 : H →ₗ[ℂ] H)) ∘ₗ (σ k - c • (1 : H →ₗ[ℂ] H)) =
        (1 : H →ₗ[ℂ] H) - c • σ k⁻¹ - star c • σ k + (star c * c) • 1 := by
    change (σ k⁻¹ - star c • 1) * (σ k - c • 1) = _
    rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      ← map_mul, inv_mul_cancel, map_one, one_mul, mul_one, mul_one, smul_smul]; abel
  rw [hcomp, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, LinearMap.trace_one]
  change d - c * σ.character k⁻¹ - star c * σ.character k + star c * c * d = _
  have hχ : σ.character k = c * d := by simp only [c, div_mul_cancel₀ _ hd_ne]
  have hχs : star (σ.character k) = star c * d := by rw [hχ, star_mul, mul_comm]; simp [d]
  have hnm : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by simp [RCLike.star_def, RCLike.conj_mul]
  rw [Representation.character_inv_of_unitary σ hσ k, hχs, hχ,
    show (((Module.finrank ℂ H : ℝ) * (1 - ‖c‖ ^ 2) : ℝ) : ℂ) =
      d * (1 - ((‖c‖ ^ 2 : ℝ) : ℂ)) by simp [d], ← hnm]; ring

/-- The normalized return probability of any unitary irreducible character lies in `[0, 1]`.
Source: SCP10, lines 2597–2615. -/
theorem norm_character_div_finrank_sq_le_one (σ : Representation ℂ G H) [σ.IsIrreducible]
    (hσ : ∀ g, LinearMap.adjoint (σ g) = σ g⁻¹) (k : G) :
    ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2 ≤ 1 := by
  have hd_pos : (0 : ℝ) < Module.finrank ℂ H :=
    Nat.cast_pos.mpr (Representation.finrank_pos_of_isIrreducible σ)
  have hre := congrArg Complex.re (character_defect_trace_eq σ hσ k)
  rw [Complex.ofReal_re, Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq] at hre
  have hnn : 0 ≤ (Module.finrank ℂ H : ℝ) *
      (1 - ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2) :=
    hre ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

/-- Unit return probability holds if and only if the flux operator acts as a scalar multiple
of the identity in the irreducible representation. Source: SCP10, lines 2597–2615. -/
theorem norm_character_div_finrank_sq_eq_one_iff (σ : Representation ℂ G H) [σ.IsIrreducible]
    (hσ : ∀ g, LinearMap.adjoint (σ g) = σ g⁻¹) (k : G) :
    ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2 = 1 ↔
      ∃ c : ℂ, σ k = c • (1 : H →ₗ[ℂ] H) := by
  have hd_pos : 0 < Module.finrank ℂ H := Representation.finrank_pos_of_isIrreducible σ
  have hd_ne : (Module.finrank ℂ H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  constructor
  · intro h1; let b := (stdOrthonormalBasis ℂ H).toBasis
    have htr := character_defect_trace_eq σ hσ k
    rw [h1, sub_self, mul_zero, Complex.ofReal_zero] at htr
    exact ⟨_, sub_eq_zero.mp ((LinearMap.toMatrix b b).injective
      (by simpa [b] using Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr))⟩
  · rintro ⟨c, hc⟩
    have hdiv : σ.character k / (Module.finrank ℂ H : ℂ) = c := by
      rw [show σ.character k = c * (Module.finrank ℂ H : ℂ) by
        simp [Representation.character, hc, LinearMap.trace_one], mul_div_cancel_right₀ _ hd_ne]
    have htr := character_defect_trace_eq σ hσ k
    rw [hdiv, sub_eq_zero.mpr hc, map_zero, Matrix.conjTranspose_zero, Matrix.zero_mul,
      Matrix.trace_zero] at htr
    rw [hdiv]; linarith [(mul_eq_zero.mp (Complex.ofReal_injective htr.symm)).resolve_left
      (Nat.cast_ne_zero.mpr hd_pos.ne')]

/-- Trivial flux `k = 1` always gives unit return probability `1`.
Source: SCP10, lines 2597–2615. -/
theorem norm_character_div_finrank_sq_one (σ : Representation ℂ G H) [σ.IsIrreducible]
    (hσ : ∀ g, LinearMap.adjoint (σ g) = σ g⁻¹) :
    ‖σ.character (1 : G) / (Module.finrank ℂ H : ℂ)‖ ^ 2 = 1 :=
  (norm_character_div_finrank_sq_eq_one_iff σ hσ 1).mpr ⟨1, by simp⟩

/-- Every one-dimensional (abelian) unitary irreducible representation has unit return
probability `1` and unimodular braiding phase `‖χ(k)‖ = 1`.
Source: SCP10, lines 2597–2615. -/
theorem norm_character_div_finrank_sq_eq_one_of_finrank_eq_one (σ : Representation ℂ G H)
    [σ.IsIrreducible] (hσ : ∀ g, LinearMap.adjoint (σ g) = σ g⁻¹)
    (h1 : Module.finrank ℂ H = 1) (k : G) :
    ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2 = 1 ∧ ‖σ.character k‖ = 1 := by
  have hp : ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2 = 1 :=
    (norm_character_div_finrank_sq_eq_one_iff σ hσ k).mpr <| by
      let b := Module.finBasisOfFinrankEq ℂ H h1
      refine ⟨b.repr (σ k (b 0)) 0, b.ext fun i => ?_⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simpa [Fin.sum_univ_one] using (b.sum_repr (σ k (b 0))).symm
  exact ⟨hp, by nlinarith [norm_nonneg (σ.character k), (by simpa [h1] using hp :
    ‖σ.character k‖ ^ 2 = 1)]⟩

/-- A faithful unitary irreducible representation experiences strict interference suppression
`‖χ(k) / dim χ‖² < 1` on every non-central flux `k ∉ Z(G)`.
Source: SCP10, lines 2597–2615. -/
theorem norm_character_div_finrank_sq_lt_one_of_injective_not_mem_center
    (σ : Representation ℂ G H) [σ.IsIrreducible]
    (hσ : ∀ g, LinearMap.adjoint (σ g) = σ g⁻¹)
    (hfaith : Function.Injective σ) {k : G} (hk : k ∉ Subgroup.center G) :
    ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2 < 1 := by
  apply lt_of_le_of_ne (norm_character_div_finrank_sq_le_one σ hσ k); intro heq
  obtain ⟨c, hc⟩ := (norm_character_div_finrank_sq_eq_one_iff σ hσ k).mp heq
  apply hk; rw [Subgroup.mem_center_iff]
  intro g; apply hfaith; rw [map_mul, map_mul, hc]; ext x; simp

end CharacterReturnBounds

section TorusChargeFluxBraidExperiment

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (4 < width)] [Fact (3 < height)]
local notation "TV" => TorusVertex width height
local notation "Γₜ" => torusGraph width height

/-- Operator space on the physical spins of a finite torus region `R`. -/
abbrev TorusRegionOp (d : ℕ) (R : Finset TV) :=
  Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) R) ℂ

/-- The six-site vertical two-plaquette region below the crossing strip where the charge
pair is prepared and measured. Source: SCP10, Section 6.6, lines 2505–2615. -/
abbrev torusChargeBraidPairRegion (v : TV) : Finset TV :=
  verticalTwoPlaquetteRegion (v.1 + 1, v.2 - 1)

/-- The four-site horizontal transport strip on row `v.2 - 1` (for `upper = false`) or row
`v.2 + 1` (for `upper = true`). Source: SCP10, Section 6.6, lines 2489–2507 and 2560–2615. -/
def torusChargeBraidHorizontalRegion (v : TV) (upper : Bool) : Finset TV :=
  let y := if upper then v.2 + 1 else v.2 - 1
  {(v.1 - 1, y), (v.1, y), (v.1 + 1, y), (v.1 + 2, y)}

/-- The initial global closed-torus flux-string state for background flux `k : G`.
Source: SCP10, Section 6.6, lines 2560–2615. -/
def torusChargeBraidInitialState {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (a : G → G → G → G → Fin d → ℂ) (v : TV) (k : G) : (TV → Fin d) → ℂ :=
  stateCoeff (groupBondTensor (regularTwistedSite (torusIncidentSite a)
    (torusSweptStringInitialOperators v k 1)))

/-- Local operators implementing the chronological closed-torus charge–flux braid experiment:
six-site pair preparation, four four-site transport steps, eight-site correlated crossing,
and six-site binary return measurement, all chosen before the background flux `k : G`.
Source: SCP10, Section 6.6, lines 2560–2615. -/
structure TorusChargeFluxBraidProtocol (d : ℕ) (v : TV) where
  prep : TorusRegionOp d (torusChargeBraidPairRegion v)
  h1 : TorusRegionOp d (torusChargeBraidHorizontalRegion v false)
  v1 : TorusRegionOp d (torusPlaquetteRegion (v.1 - 1, v.2 - 1))
  v2 : TorusRegionOp d (torusPlaquetteRegion (v.1 - 1, v.2))
  h2 : TorusRegionOp d (torusChargeBraidHorizontalRegion v true)
  cross : TorusRegionOp d (torusChargeFluxCrossingRegion v)
  meas : Bool → TorusRegionOp d (torusChargeBraidPairRegion v)
  prep_mem : prep ∈ Matrix.unitaryGroup _ ℂ
  h1_mem : h1 ∈ Matrix.unitaryGroup _ ℂ
  v1_mem : v1 ∈ Matrix.unitaryGroup _ ℂ
  v2_mem : v2 ∈ Matrix.unitaryGroup _ ℂ
  h2_mem : h2 ∈ Matrix.unitaryGroup _ ℂ
  cross_mem : cross ∈ Matrix.unitaryGroup _ ℂ
  meas_hp : ∀ b, (meas b).IsHermitian ∧ (meas b).PosSemidef
  meas_mul : ∀ b r, meas b * meas r = if b = r then meas b else 0
  meas_sum : (∑ b, meas b) = 1

/-- Global placement of the six-site charge-pair preparation unitary. -/
def TorusChargeFluxBraidProtocol.prepOp {d : ℕ} {v : TV}
    (P : TorusChargeFluxBraidProtocol (width := width) (height := height) d v) :
    Matrix (TV → Fin d) (TV → Fin d) ℂ :=
  ManyBody.place (X := fun _ : TV ↦ Fin d) (torusChargeBraidPairRegion v) P.prep

/-- Chronological four-step global forward charge-transport unitary. -/
def TorusChargeFluxBraidProtocol.fwdOp {d : ℕ} {v : TV}
    (P : TorusChargeFluxBraidProtocol (width := width) (height := height) d v) :
    Matrix (TV → Fin d) (TV → Fin d) ℂ :=
  ManyBody.place (X := fun _ : TV ↦ Fin d) (torusChargeBraidHorizontalRegion v true) P.h2 *
  ManyBody.place (X := fun _ : TV ↦ Fin d) (torusPlaquetteRegion (v.1 - 1, v.2)) P.v2 *
  ManyBody.place (X := fun _ : TV ↦ Fin d) (torusPlaquetteRegion (v.1 - 1, v.2 - 1)) P.v1 *
  ManyBody.place (X := fun _ : TV ↦ Fin d) (torusChargeBraidHorizontalRegion v false) P.h1

/-- Global placement of the eight-site correlated charge–flux crossing unitary. -/
def TorusChargeFluxBraidProtocol.crossOp {d : ℕ} {v : TV}
    (P : TorusChargeFluxBraidProtocol (width := width) (height := height) d v) :
    Matrix (TV → Fin d) (TV → Fin d) ℂ :=
  ManyBody.place (X := fun _ : TV ↦ Fin d) (torusChargeFluxCrossingRegion v) P.cross

/-- Global placement of the binary return-measurement outcome projector (`true` = return). -/
def TorusChargeFluxBraidProtocol.measOp {d : ℕ} {v : TV}
    (P : TorusChargeFluxBraidProtocol (width := width) (height := height) d v) (b : Bool) :
    Matrix (TV → Fin d) (TV → Fin d) ℂ :=
  ManyBody.place (X := fun _ : TV ↦ Fin d) (torusChargeBraidPairRegion v) (P.meas b)

/-- Full chronological global braid unitary `U_fwdᴴ * U_cross * U_fwd * U_prep`. -/
def TorusChargeFluxBraidProtocol.braidOp {d : ℕ} {v : TV}
    (P : TorusChargeFluxBraidProtocol (width := width) (height := height) d v) :
    Matrix (TV → Fin d) (TV → Fin d) ℂ :=
  P.fwdOpᴴ * P.crossOp * P.fwdOp * P.prepOp

omit [Fact (4 < width)] [Fact (3 < height)] in
private theorem pl_unitary {d : ℕ} {R : Finset TV} {W : TorusRegionOp d R}
    (hW : W ∈ Matrix.unitaryGroup _ ℂ) :
    ManyBody.place (X := fun _ : TV ↦ Fin d) R W ∈ Matrix.unitaryGroup (TV → Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← ManyBody.place_conjTranspose,
    ← ManyBody.place_mul, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hW,
    ManyBody.place_one]

private theorem zmod_add_ne_add {n : ℕ} (x : ZMod n) (a b : ℤ)
    (hab : (b - a).natAbs < n) (hne : a ≠ b) : x + a ≠ x + b :=
  fun h => hne ((ZMod.intCast_eq_intCast_iff_of_natAbs_sub_lt a b hab).mp (add_left_cancel h))

private theorem sweptInit_eq_one_of_snd_ne {G : Type*} [Group G] (v : TV) (k : G) (e : Edge Γₜ)
    (h1 : e.val.1.2 ≠ v.2 + 2) (h2 : e.val.2.2 ≠ v.2 + 2) :
    torusSweptStringInitialOperators v k 1 e = 1 := by
  unfold torusSweptStringInitialOperators; rcases hq : torusEdgeEquiv.symm e with p | p
  · simp [torusSweptStringInitialRight]
  · have he : e = ManyBody.Edge.ofAdj (torusGraph_adj_up p.1 p.2) :=
      torusEdgeEquiv.symm.injective (hq.trans (torusEdgeEquiv.symm_apply_apply (Sum.inr p)).symm)
    have hp : p.2 ≠ v.2 + 1 := fun hp => by
      have hup : p.2 + 1 = v.2 + 2 := by rw [hp]; ring
      rcases ManyBody.Edge.ofAdj_endpoints (torusGraph_adj_up p.1 p.2) with
        ⟨_, hh⟩ | ⟨ht, _⟩
      · exact h2 (by rw [he, hh, hup])
      · exact h1 (by rw [he, ht, hup])
    simp [torusSweptStringInitialUp, hp]

omit [NeZero width] [NeZero height] [Fact (4 < width)] in
private theorem snd_ne_add_two (v : TV) {y : ZMod height}
    (hy : y = v.2 - 1 ∨ y = v.2 ∨ y = v.2 + 1) : y ≠ v.2 + 2 := by
  have hh := Fact.out (p := 3 < height); rcases hy with rfl | rfl | rfl
  · simpa [sub_eq_add_neg] using zmod_add_ne_add v.2 (-1) 2 (by omega) (by decide)
  · simpa using zmod_add_ne_add v.2 0 2 (by omega) (by decide)
  · simpa using zmod_add_ne_add v.2 1 2 (by omega) (by decide)

omit [NeZero width] [NeZero height] in
private theorem pairRegion_snd_ne_top (v : TV) :
    ∀ w ∈ torusChargeBraidPairRegion v, w.2 ≠ v.2 + 2 := fun w hw => by
  obtain ⟨i, hi⟩ := (verticalTwoPlaquetteIso (v.1 + 1, v.2 - 1)).surjective ⟨w, hw⟩
  have hy := congrArg (fun z : {x : TV // x ∈ torusChargeBraidPairRegion v} => z.val.2) hi
  rw [verticalTwoPlaquetteIso_apply] at hy; dsimp only at hy; rw [← hy]
  apply snd_ne_add_two v
  fin_cases i <;>
    [exact Or.inl (by simp); exact Or.inr (Or.inl (by simp));
     exact Or.inr (Or.inr (by norm_num; ring)); exact Or.inr (Or.inr (by norm_num; ring));
     exact Or.inr (Or.inl (by simp)); exact Or.inl (by simp)]

omit [NeZero width] [NeZero height] [Fact (4 < width)] in
private theorem horizontalRegion_snd_ne_top (v : TV) (upper : Bool) :
    ∀ w ∈ torusChargeBraidHorizontalRegion v upper, w.2 ≠ v.2 + 2 := fun w hw => by
  apply snd_ne_add_two v
  cases upper <;> simp only [torusChargeBraidHorizontalRegion, Bool.false_eq_true, ↓reduceIte,
    Finset.mem_insert, Finset.mem_singleton] at hw <;> rcases hw with rfl | rfl | rfl | rfl
  all_goals first | exact Or.inl rfl | exact Or.inr (Or.inr rfl)

omit [NeZero width] [NeZero height] in
private theorem plaquette_snd_ne_top (v : TV) (y : ZMod height) (hy : y = v.2 - 1 ∨ y = v.2) :
    ∀ w ∈ torusPlaquetteRegion (v.1 - 1, y), w.2 ≠ v.2 + 2 := fun w hw => by
  apply snd_ne_add_two v
  simp only [torusPlaquetteRegion, torusPlaquetteWalk, SimpleGraph.Walk.support,
    List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hy with rfl | rfl <;> simp only [sub_add_cancel] at hw <;>
    rcases hw with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

private theorem partnerEdge_not_mem_horizontal (v : TV) (upper : Bool) :
    (torusChargeFluxPartnerEdge v).val.1 ∉ torusChargeBraidHorizontalRegion v upper := by
  intro hmem
  have hy : (torusChargeFluxPartnerEdge v).val.1.2 = v.2 := by
    rcases ManyBody.Edge.ofAdj_endpoints (torusGraph_adj_right (v.1 + 1) v.2) with
      ⟨ht, _⟩ | ⟨ht, _⟩ <;> simp [torusChargeFluxPartnerEdge, ht]
  cases upper <;> simp only [torusChargeBraidHorizontalRegion, Bool.false_eq_true, ↓reduceIte,
    Finset.mem_insert, Finset.mem_singleton] at hmem <;>
    rcases hmem with h | h | h | h <;> rw [h] at hy
  all_goals first | exact (by simp [sub_eq_add_neg] : v.2 ≠ v.2 - 1) hy.symm
                  | exact (by simp : v.2 ≠ v.2 + 1) hy.symm

private theorem partnerEdge_not_mem_plaquette (v : TV) (y : ZMod height) :
    (torusChargeFluxPartnerEdge v).val.1 ∉ torusPlaquetteRegion (v.1 - 1, y) := by
  have hw := Fact.out (p := 4 < width); intro hmem
  have hx : (torusChargeFluxPartnerEdge v).val.1.1 = v.1 + 1 ∨
      (torusChargeFluxPartnerEdge v).val.1.1 = v.1 + 2 := by
    rcases ManyBody.Edge.ofAdj_endpoints (torusGraph_adj_right (v.1 + 1) v.2) with
      ⟨ht, _⟩ | ⟨ht, _⟩
    · exact Or.inl (by rw [torusChargeFluxPartnerEdge, ht])
    · exact Or.inr (by rw [torusChargeFluxPartnerEdge, ht]; dsimp only; ring)
  simp only [torusPlaquetteRegion, torusPlaquetteWalk, SimpleGraph.Walk.support,
    List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hx' : (torusChargeFluxPartnerEdge v).val.1.1 = v.1 - 1 ∨
      (torusChargeFluxPartnerEdge v).val.1.1 = v.1 := by
    rcases hmem with h | h | h | h | h <;> simp [h]
  rcases hx with hx1 | hx2 <;> rcases hx' with hxm | hx0
  · exact (by simpa [sub_eq_add_neg] using
      zmod_add_ne_add v.1 1 (-1) (by omega) (by decide) : v.1 + 1 ≠ v.1 - 1) (hx1.symm.trans hxm)
  · exact (by simp : v.1 + 1 ≠ v.1) (hx1.symm.trans hx0)
  · exact (by simpa [sub_eq_add_neg] using
      zmod_add_ne_add v.1 2 (-1) (by omega) (by decide) : v.1 + 2 ≠ v.1 - 1) (hx2.symm.trans hxm)
  · exact (by simpa using zmod_add_ne_add v.1 2 0 (by omega) (by decide) : v.1 + 2 ≠ v.1)
      (hx2.symm.trans hx0)

private theorem connected_horizontalRegion (v : TV) (upper : Bool) :
    ((Γₜ).induce (torusChargeBraidHorizontalRegion v upper : Set TV)).Connected := by
  let y : ZMod height := if upper then v.2 + 1 else v.2 - 1
  have h01 : (Γₜ).Adj (v.1 - 1, y) (v.1, y) := by
    have h := torusGraph_adj_right (v.1 - 1) y; rwa [sub_add_cancel] at h
  have h23 : (Γₜ).Adj (v.1 + 1, y) (v.1 + 2, y) := by
    have h := torusGraph_adj_right (v.1 + 1) y; rwa [add_assoc, one_add_one_eq_two] at h
  let w : (Γₜ).Walk (v.1 - 1, y) (v.1 + 2, y) :=
    .cons h01 (.cons (torusGraph_adj_right v.1 y) (.cons h23 .nil))
  rw [show (torusChargeBraidHorizontalRegion v upper : Set TV) = {x | x ∈ w.support} by
    ext x; simp [torusChargeBraidHorizontalRegion, w, y]]
  exact w.connected_induce_support

private def horizontalRegionBond (v : TV) (upper right : Bool) :
    {e : Edge Γₜ // e.val.1 ∈ torusChargeBraidHorizontalRegion v upper ∧
      e.val.2 ∈ torusChargeBraidHorizontalRegion v upper} := by
  let y : ZMod height := if upper then v.2 + 1 else v.2 - 1
  let x : ZMod width := if right then v.1 + 1 else v.1 - 1
  have hL : (x, y) ∈ torusChargeBraidHorizontalRegion v upper := by
    cases right <;> simp [torusChargeBraidHorizontalRegion, x, y]
  have hR : (x + 1, y) ∈ torusChargeBraidHorizontalRegion v upper := by
    cases right <;> simp [torusChargeBraidHorizontalRegion, x, y, add_assoc, one_add_one_eq_two]
  refine ⟨ManyBody.Edge.ofAdj (torusGraph_adj_right x y), ?_⟩
  rcases ManyBody.Edge.ofAdj_endpoints (torusGraph_adj_right x y) with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · exact ⟨by rw [ht]; exact hL, by rw [hh]; exact hR⟩
  · exact ⟨by rw [ht]; exact hR, by rw [hh]; exact hL⟩

/-- The real part of \(\varphi^\dagger \varphi\) is the squared Euclidean norm. -/
theorem dot_re_eq_normSq {α : Type*} [Fintype α] (φ : α → ℂ) :
    (star φ ⬝ᵥ φ).re = ‖WithLp.toLp 2 φ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp only [dotProduct, Pi.star_apply, Complex.re_sum,
    RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem unitary_mulVec_normSq {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : U ∈ Matrix.unitaryGroup α ℂ) (ψ : α → ℂ) :
    ‖WithLp.toLp 2 (U *ᵥ ψ)‖ ^ 2 = ‖WithLp.toLp 2 ψ‖ ^ 2 := by
  have hg : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hd : star (U *ᵥ ψ) ⬝ᵥ (U *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
    rw [Matrix.star_dotProduct_mulVec, Matrix.mulVec_mulVec, hg, Matrix.one_mulVec]
  simpa only [dot_re_eq_normSq] using congrArg Complex.re hd

private theorem binary_projection_normSq_add {α : Type*} [Fintype α] [DecidableEq α]
    (P₁ P₀ : Matrix α α ℂ) (hgram : P₁ᴴ * P₁ + P₀ᴴ * P₀ = 1) (ψ : α → ℂ) :
    ‖WithLp.toLp 2 (P₁ *ᵥ ψ)‖ ^ 2 + ‖WithLp.toLp 2 (P₀ *ᵥ ψ)‖ ^ 2 =
      ‖WithLp.toLp 2 ψ‖ ^ 2 := by
  have hre := congrArg Complex.re (show star (P₁ *ᵥ ψ) ⬝ᵥ (P₁ *ᵥ ψ) +
      star (P₀ *ᵥ ψ) ⬝ᵥ (P₀ *ᵥ ψ) = star ψ ⬝ᵥ ψ by
    rw [Matrix.star_dotProduct_mulVec, Matrix.star_dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← add_dotProduct, ← star_add, ← Matrix.add_mulVec, hgram,
      Matrix.one_mulVec])
  rwa [Complex.add_re, dot_re_eq_normSq, dot_re_eq_normSq, dot_re_eq_normSq] at hre

/-- The global operators of a charge–flux braid protocol are unitary, and the global measurement
is a complete binary projection measurement. -/
private theorem TorusChargeFluxBraidProtocol.global_unitary_and_projective {d : ℕ} {v : TV}
    (P : TorusChargeFluxBraidProtocol (width := width) (height := height) d v) :
    P.prepOp ∈ Matrix.unitaryGroup (TV → Fin d) ℂ ∧
      P.fwdOp ∈ Matrix.unitaryGroup (TV → Fin d) ℂ ∧
      P.crossOp ∈ Matrix.unitaryGroup (TV → Fin d) ℂ ∧
      P.braidOp ∈ Matrix.unitaryGroup (TV → Fin d) ℂ ∧
      (∀ b, (P.measOp b).IsHermitian ∧ (P.measOp b).PosSemidef) ∧
      (∀ b r, P.measOp b * P.measOp r = if b = r then P.measOp b else 0) ∧
      P.measOp true + P.measOp false = 1 := by
  have hU_prep : P.prepOp ∈ Matrix.unitaryGroup (TV → Fin d) ℂ := pl_unitary P.prep_mem
  have hU_fwd : P.fwdOp ∈ Matrix.unitaryGroup (TV → Fin d) ℂ :=
    mul_mem (mul_mem (mul_mem (pl_unitary P.h2_mem) (pl_unitary P.v2_mem)) (pl_unitary P.v1_mem))
      (pl_unitary P.h1_mem)
  have hU_cross : P.crossOp ∈ Matrix.unitaryGroup (TV → Fin d) ℂ := pl_unitary P.cross_mem
  have hU_braid : P.braidOp ∈ Matrix.unitaryGroup (TV → Fin d) ℂ :=
    mul_mem (mul_mem (mul_mem (Unitary.star_mem hU_fwd) hU_cross) hU_fwd) hU_prep
  have hMhp : ∀ b, (P.measOp b).IsHermitian ∧ (P.measOp b).PosSemidef := fun b =>
    ⟨ManyBody.isHermitian_place (P.meas_hp b).1, ManyBody.posSemidef_place (P.meas_hp b).2⟩
  have hMmul : ∀ b r, P.measOp b * P.measOp r = if b = r then P.measOp b else 0 := fun b r => by
    rw [TorusChargeFluxBraidProtocol.measOp, TorusChargeFluxBraidProtocol.measOp,
      ← ManyBody.place_mul, P.meas_mul b r]; split_ifs <;> [rfl; exact ManyBody.place_zero]
  have hMsum : P.measOp true + P.measOp false = 1 := by
    rw [TorusChargeFluxBraidProtocol.measOp, TorusChargeFluxBraidProtocol.measOp,
      ← ManyBody.place_add, show P.meas true + P.meas false = 1 by
      simpa only [Fintype.sum_bool] using P.meas_sum, ManyBody.place_one]
  exact ⟨hU_prep, hU_fwd, hU_cross, hU_braid, hMhp, hMmul, hMsum⟩

/-- Complete chronological closed-torus physical charge–flux braid experiment: starting from
the closed flux-string state for any flux `k : G`, a fixed local protocol (chosen before `k`)
prepares the conjugate charge pair on six sites, transports one charge around the stationary
partner onto the crossing bond via four four-site steps, executes the eight-site correlated
charge–flux crossing, returns it to the adjacent pair configuration, and performs a fixed
six-site complete binary projection measurement. Global Euclidean norms are preserved and
nonzero at every stage, giving the exact normalized return probability `‖χ(k) / dim χ‖²`.
Source: SCP10, arXiv:1001.3807, Section 6.6, lines 2560–2615. -/
theorem IsGIsometric.exists_torusChargeFluxBraidExperiment
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (σ : Representation ℂ G H) [σ.IsIrreducible]
    (hσ : ∀ g, LinearMap.adjoint (σ g) = σ g⁻¹)
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a)) (v : TV) (p : G) :
    ∃ P : TorusChargeFluxBraidProtocol (width := width) (height := height) d v,
      P.prepOp ∈ Matrix.unitaryGroup (TV → Fin d) ℂ ∧
      P.fwdOp ∈ Matrix.unitaryGroup (TV → Fin d) ℂ ∧
      P.crossOp ∈ Matrix.unitaryGroup (TV → Fin d) ℂ ∧
      P.braidOp ∈ Matrix.unitaryGroup (TV → Fin d) ℂ ∧
      (∀ b, (P.measOp b).IsHermitian ∧ (P.measOp b).PosSemidef) ∧
      (∀ b r, P.measOp b * P.measOp r = if b = r then P.measOp b else 0) ∧
      P.measOp true + P.measOp false = 1 ∧
      ∀ k : G,
        let u_k := torusSweptStringInitialOperators v k 1
        let ψ_init := torusChargeBraidInitialState a v k
        let ψ_prep := P.prepOp *ᵥ ψ_init
        let ψ_trans := P.fwdOp *ᵥ ψ_prep
        let ψ_cross := P.crossOp *ᵥ ψ_trans
        let ψ_final := P.braidOp *ᵥ ψ_init
        ψ_init ≠ 0 ∧ 0 < ‖WithLp.toLp 2 ψ_init‖ ^ 2 ∧
        ψ_prep = regularCorrelatedChargeState (torusIncidentSite a) u_k
          (verticalTwoPlaquetteCycleBond (v.1 + 1, v.2 - 1) 0).val.val
          (torusChargeFluxPartnerEdge v) σ.character p 1 ∧
        ψ_trans = regularCorrelatedChargeState (torusIncidentSite a) u_k
          (torusSweptStringChargeEdge v) (torusChargeFluxPartnerEdge v) σ.character p 1 ∧
        ψ_cross = regularCorrelatedChargeState (torusIncidentSite a) u_k
          (torusSweptStringChargeEdge v) (torusChargeFluxPartnerEdge v) σ.character p k⁻¹ ∧
        ψ_final = regularCorrelatedChargeState (torusIncidentSite a) u_k
          (verticalTwoPlaquetteCycleBond (v.1 + 1, v.2 - 1) 0).val.val
          (torusChargeFluxPartnerEdge v) σ.character p k⁻¹ ∧
        ‖WithLp.toLp 2 ψ_prep‖ ^ 2 = ‖WithLp.toLp 2 ψ_init‖ ^ 2 ∧
        ‖WithLp.toLp 2 ψ_trans‖ ^ 2 = ‖WithLp.toLp 2 ψ_init‖ ^ 2 ∧
        ‖WithLp.toLp 2 ψ_cross‖ ^ 2 = ‖WithLp.toLp 2 ψ_init‖ ^ 2 ∧
        ‖WithLp.toLp 2 ψ_final‖ ^ 2 = ‖WithLp.toLp 2 ψ_init‖ ^ 2 ∧
        P.measOp true *ᵥ ψ_final =
          (σ.character k⁻¹ / (Module.finrank ℂ H : ℂ)) • ψ_prep ∧
        P.measOp false *ᵥ ψ_final =
          ψ_final - (σ.character k⁻¹ / (Module.finrank ℂ H : ℂ)) • ψ_prep ∧
        ‖WithLp.toLp 2 (P.measOp true *ᵥ ψ_final)‖ ^ 2 =
          ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2 *
            ‖WithLp.toLp 2 ψ_init‖ ^ 2 ∧
        ‖WithLp.toLp 2 (P.measOp true *ᵥ ψ_final)‖ ^ 2 / ‖WithLp.toLp 2 ψ_init‖ ^ 2 =
          ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2 ∧
        ‖WithLp.toLp 2 (P.measOp false *ᵥ ψ_final)‖ ^ 2 / ‖WithLp.toLp 2 ψ_init‖ ^ 2 =
          1 - ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2 := by
  let sA := torusIncidentSite (width := width) (height := height) a
  let ep := torusChargeFluxPartnerEdge v
  obtain ⟨W_prep, hW_prep, hact_prep⟩ :=
    IsGIsometric.exists_unitary_torusPhysicalChargePairCreation ha (v.1 + 1, v.2 - 1)
      σ.character (character_mem_regularChargeLabels σ) p
  obtain ⟨W_h1, hW_h1, hact_h1⟩ := exists_unitary_regularPhysicalChargeMotion_of_connected
    (torusChargeBraidHorizontalRegion v false) sA (fun w => ha.isGIsometric_torusIncidentSite w)
    (connected_horizontalRegion v false)
    (horizontalRegionBond v false true) (horizontalRegionBond v false false)
  obtain ⟨W_v1_d, hW_v1_d, hact_v1_d⟩ :=
    IsGIsometric.exists_unitary_torusPhysicalChargeMotion ha (v.1 - 1, v.2 - 1)
  obtain ⟨W_v2_d, hW_v2_d, hact_v2_d⟩ :=
    IsGIsometric.exists_unitary_torusPhysicalChargeMotion ha (v.1 - 1, v.2)
  obtain ⟨W_h2, hW_h2, hact_h2⟩ := exists_unitary_regularPhysicalChargeMotion_of_connected
    (torusChargeBraidHorizontalRegion v true) sA (fun w => ha.isGIsometric_torusIncidentSite w)
    (connected_horizontalRegion v true)
    (horizontalRegionBond v true false) (horizontalRegionBond v true true)
  obtain ⟨W_cross, hW_cross, _, hact_cross⟩ :=
    IsGIsometric.exists_unitary_torusCorrelatedChargeFluxCrossing_global a ha v
  obtain ⟨Q, hQhp, hQmul, hQsum, hact_Q⟩ :=
    IsGIsometric.exists_torusPhysicalChargePairReturnMeasurement σ hσ ha (v.1 + 1, v.2 - 1) p
  let P : TorusChargeFluxBraidProtocol (width := width) (height := height) d v :=
    ⟨W_prep, W_h1, W_v1_dᴴ, W_v2_dᴴ, W_h2, W_cross, Q, hW_prep, hW_h1,
      Unitary.star_mem hW_v1_d, Unitary.star_mem hW_v2_d, hW_h2, hW_cross, hQhp, hQmul, hQsum⟩
  obtain ⟨hU_prep, hU_fwd, hU_cross, hU_braid, hMhp, hMmul, hMsum⟩ :=
    P.global_unitary_and_projective
  refine ⟨P, hU_prep, hU_fwd, hU_cross, hU_braid, hMhp, hMmul, hMsum, fun k => ?_⟩
  let u_k := torusSweptStringInitialOperators v k 1
  let ψ_init := torusChargeBraidInitialState a v k
  let ψ_prep := P.prepOp *ᵥ ψ_init; let ψ_trans := P.fwdOp *ᵥ ψ_prep
  let ψ_cross := P.crossOp *ᵥ ψ_trans; let ψ_final := P.braidOp *ᵥ ψ_init
  let b0 := (verticalTwoPlaquetteCycleBond (v.1 + 1, v.2 - 1) 0).val
  let b1 := (verticalTwoPlaquetteCycleBond (v.1 + 1, v.2 - 1) 1).val
  have hflat (R : Finset TV) (hR : ∀ w ∈ R, w.2 ≠ v.2 + 2) (e : Edge Γₜ)
      (h1 : e.val.1 ∈ R) (h2 : e.val.2 ∈ R) : u_k e = 1 :=
    sweptInit_eq_one_of_snd_ne v k e (hR _ h1) (hR _ h2)
  have hb1 : b1.val = ep := by
    rw [show b1.val = _ from rfl, verticalTwoPlaquetteCycleBond_eq_right]
    simp only [Fin.val_one, Nat.cast_one, sub_add_cancel, ep, torusChargeFluxPartnerEdge]
  have hfwd_act (z : G) :
      P.fwdOp *ᵥ regularCorrelatedChargeState sA u_k b0.val ep σ.character p z =
        regularCorrelatedChargeState sA u_k (torusSweptStringChargeEdge v) ep σ.character p z := by
    have hbot : b0.val = (horizontalRegionBond v false true).val := by
      rw [show b0.val = _ from rfl, verticalTwoPlaquetteCycleBond_eq_right]
      simp only [Fin.val_zero, Nat.cast_zero, add_zero, horizontalRegionBond,
        Bool.false_eq_true, ↓reduceIte]
    have hs1 := place_mulVec_regularCorrelatedChargeState_move_of_internal_one sA _ u_k
      (hflat _ (horizontalRegion_snd_ne_top v false)) (horizontalRegionBond v false true)
      (horizontalRegionBond v false false) ep (partnerEdge_not_mem_horizontal v false)
      W_h1 hact_h1 σ.character p z
    have hs2 := Matrix.conjTranspose_mulVec_eq_of_mulVec_eq (pl_unitary hW_v1_d)
      (place_mulVec_regularCorrelatedChargeState_move_of_internal_one sA _ u_k
        (hflat _ (plaquette_snd_ne_top v (v.2 - 1) (Or.inl rfl)))
        (torusPlaquetteChargeMotionBond (v.1 - 1, v.2 - 1) true)
        (torusPlaquetteChargeMotionBond (v.1 - 1, v.2 - 1) false) ep
        (partnerEdge_not_mem_plaquette v (v.2 - 1)) W_v1_d hact_v1_d σ.character p z)
    have hs3 := Matrix.conjTranspose_mulVec_eq_of_mulVec_eq (pl_unitary hW_v2_d)
      (place_mulVec_regularCorrelatedChargeState_move_of_internal_one sA _ u_k
        (hflat _ (plaquette_snd_ne_top v v.2 (Or.inr rfl)))
        (torusPlaquetteChargeMotionBond (v.1 - 1, v.2) true)
        (torusPlaquetteChargeMotionBond (v.1 - 1, v.2) false) ep
        (partnerEdge_not_mem_plaquette v v.2) W_v2_d hact_v2_d σ.character p z)
    have hs4 := place_mulVec_regularCorrelatedChargeState_move_of_internal_one sA _ u_k
      (hflat _ (horizontalRegion_snd_ne_top v true)) (horizontalRegionBond v true false)
      (horizontalRegionBond v true true) ep (partnerEdge_not_mem_horizontal v true)
      W_h2 hact_h2 σ.character p z
    rw [← ManyBody.place_conjTranspose] at hs2 hs3
    have he2 : (torusPlaquetteChargeMotionBond (v.1 - 1, v.2 - 1) true).val =
        (torusPlaquetteChargeMotionBond (v.1 - 1, v.2) false).val := by
      simp only [torusPlaquetteChargeMotionBond_val, ↓reduceIte,
        Bool.false_eq_true, sub_add_cancel]
    simp only [TorusChargeFluxBraidProtocol.fwdOp, ← Matrix.mulVec_mulVec]
    rw [hbot, hs1, show (horizontalRegionBond v false false).val =
      (torusPlaquetteChargeMotionBond (v.1 - 1, v.2 - 1) false).val from rfl]
    change ManyBody.place (X := fun _ : TV ↦ Fin d) _ W_h2 *ᵥ
      (ManyBody.place (X := fun _ : TV ↦ Fin d) _ W_v2_dᴴ *ᵥ
        (ManyBody.place (X := fun _ : TV ↦ Fin d) _ W_v1_dᴴ *ᵥ _)) = _
    rw [hs2, he2, hs3, show (torusPlaquetteChargeMotionBond (v.1 - 1, v.2) true).val =
      (horizontalRegionBond v true false).val from rfl, hs4]; rfl
  have hinit_ne : ψ_init ≠ 0 := IsGIsometric.stateCoeff_torusRegularTwistedSite_ne_zero ha _
  have hinit_pos : 0 < ‖WithLp.toLp 2 ψ_init‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h => hinit_ne (congrArg WithLp.ofLp h))
  have hprep : ψ_prep = regularCorrelatedChargeState sA u_k b0.val ep σ.character p 1 := by
    rw [← hb1]; change P.prepOp *ᵥ ψ_init = _
    rw [show ψ_init = regularCorrelatedChargeState sA u_k b0.val b1.val (fun _ => 1) 1 1 by
      funext s; dsimp only [ψ_init, torusChargeBraidInitialState]
      rw [regularCorrelatedChargeState_apply, stateCoeff_groupBondTensor_eq_graphBondNetwork,
        graphBondNetwork]; simp [regularTwistedSite, u_k, sA],
      ← one_smul ℂ (regularCorrelatedChargeState sA u_k b0.val b1.val _ p 1)]
    apply place_mulVec_regularCorrelatedChargeState_of_internal_one sA
      (torusChargeBraidPairRegion v) u_k (hflat _ (pairRegion_snd_ne_top v))
      b0 b1 (fun _ => 1) σ.character 1 1 p 1 1 W_prep
    intro θ; rw [regularWeightedOpenRegionWeight_one, regularTwistedSite_one, hact_prep, one_smul,
      weighted_eq_pairOpenMatrix]
  have htrans : ψ_trans = regularCorrelatedChargeState sA u_k
      (torusSweptStringChargeEdge v) ep σ.character p 1 := by
    change P.fwdOp *ᵥ ψ_prep = _; rw [hprep]; exact hfwd_act 1
  have hcross : ψ_cross = regularCorrelatedChargeState sA u_k
      (torusSweptStringChargeEdge v) ep σ.character p k⁻¹ := by
    change P.crossOp *ᵥ ψ_trans = _; rw [htrans]; exact hact_cross k σ.character p
  have hfinal : ψ_final = regularCorrelatedChargeState sA u_k b0.val ep σ.character p k⁻¹ := by
    change P.braidOp *ᵥ ψ_init = _
    simp only [TorusChargeFluxBraidProtocol.braidOp, ← Matrix.mulVec_mulVec]
    change P.fwdOpᴴ *ᵥ ψ_cross = _
    rw [hcross]; exact Matrix.conjTranspose_mulVec_eq_of_mulVec_eq hU_fwd (hfwd_act k⁻¹)
  have hn1 := unitary_mulVec_normSq P.prepOp hU_prep ψ_init
  have hn2 : ‖WithLp.toLp 2 ψ_trans‖ ^ 2 = ‖WithLp.toLp 2 ψ_init‖ ^ 2 := by
    rw [unitary_mulVec_normSq P.fwdOp hU_fwd ψ_prep, hn1]
  have hn3 : ‖WithLp.toLp 2 ψ_cross‖ ^ 2 = ‖WithLp.toLp 2 ψ_init‖ ^ 2 := by
    rw [unitary_mulVec_normSq P.crossOp hU_cross ψ_trans, hn2]
  have hn4 := unitary_mulVec_normSq P.braidOp hU_braid ψ_init
  have hret : P.measOp true *ᵥ ψ_final =
      (σ.character k⁻¹ / (Module.finrank ℂ H : ℂ)) • ψ_prep := by
    rw [hfinal, hprep, ← hb1]
    apply place_mulVec_regularCorrelatedChargeState_of_internal_one sA
      (torusChargeBraidPairRegion v) u_k (hflat _ (pairRegion_snd_ne_top v)) b0 b1
      σ.character σ.character p k⁻¹ p 1
      (σ.character k⁻¹ / (Module.finrank ℂ H : ℂ)) (Q true)
    intro θ; rw [(hact_Q k θ).1, weighted_eq_pairOpenMatrix]
  have hrej : P.measOp false *ᵥ ψ_final =
      ψ_final - (σ.character k⁻¹ / (Module.finrank ℂ H : ℂ)) • ψ_prep := by
    rw [eq_sub_iff_add_eq.mpr (by rw [add_comm, hMsum] : P.measOp false + P.measOp true = 1),
      Matrix.sub_mulVec, Matrix.one_mulVec, hret]
  have hret_num : ‖WithLp.toLp 2 (P.measOp true *ᵥ ψ_final)‖ ^ 2 =
      ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2 *
        ‖WithLp.toLp 2 ψ_init‖ ^ 2 := by
    rw [hret]
    change ‖(σ.character k⁻¹ / (Module.finrank ℂ H : ℂ)) •
      WithLp.toLp 2 ψ_prep‖ ^ 2 = _
    rw [norm_smul, mul_pow, show ‖σ.character k⁻¹ / (Module.finrank ℂ H : ℂ)‖ =
      ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ by
      rw [Representation.character_inv_of_unitary σ hσ k, norm_div, norm_div,
        RCLike.star_def, Complex.norm_conj], hn1]
  have hret_prob :
      ‖WithLp.toLp 2 (P.measOp true *ᵥ ψ_final)‖ ^ 2 / ‖WithLp.toLp 2 ψ_init‖ ^ 2 =
        ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2 := by
    rw [hret_num, mul_div_cancel_right₀ _ hinit_pos.ne']
  have hrej_prob :
      ‖WithLp.toLp 2 (P.measOp false *ᵥ ψ_final)‖ ^ 2 / ‖WithLp.toLp 2 ψ_init‖ ^ 2 =
        1 - ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2 := by
    have hpyth : ‖WithLp.toLp 2 (P.measOp true *ᵥ ψ_final)‖ ^ 2 +
        ‖WithLp.toLp 2 (P.measOp false *ᵥ ψ_final)‖ ^ 2 =
          ‖WithLp.toLp 2 ψ_init‖ ^ 2 := by
      rw [binary_projection_normSq_add _ _ (by
        rw [(hMhp true).1.eq, (hMhp false).1.eq, hMmul true true, hMmul false false]
        simpa using hMsum), hn4]
    rw [show ‖WithLp.toLp 2 (P.measOp false *ᵥ ψ_final)‖ ^ 2 =
      (1 - ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2) *
        ‖WithLp.toLp 2 ψ_init‖ ^ 2 by linarith, mul_div_cancel_right₀ _ hinit_pos.ne']
  exact ⟨hinit_ne, hinit_pos, hprep, htrans, hcross, hfinal, hn1, hn2, hn3, hn4,
    hret, hrej, hret_num, hret_prob, hrej_prob⟩

/-- Physical regimes of the global closed-torus charge–flux braid experiment:
(1) trivial flux `k = 1` gives unit return probability `1` and unchanged prepared state;
(2) any one-dimensional (abelian) irrep gives unit return probability `1` with Aharonov–Bohm
phase `χ(k⁻¹)`, altering the prepared state whenever `χ(k) ≠ 1`;
(3) any faithful irrep on a non-central flux `k ∉ Z(G)` gives strict interference suppression
`‖χ(k) / dim χ‖² < 1` and strictly positive rejection probability.
Source: SCP10, arXiv:1001.3807, Section 6.6, lines 2560–2615. -/
theorem IsGIsometric.exists_torusChargeFluxBraidExperiment_regimes
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (σ : Representation ℂ G H) [σ.IsIrreducible]
    (hσ : ∀ g, LinearMap.adjoint (σ g) = σ g⁻¹)
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a)) (v : TV) (p : G) :
    ∃ P : TorusChargeFluxBraidProtocol (width := width) (height := height) d v,
      (let ψ₁ := torusChargeBraidInitialState a v 1;
        ‖WithLp.toLp 2 (P.measOp true *ᵥ (P.braidOp *ᵥ ψ₁))‖ ^ 2 /
          ‖WithLp.toLp 2 ψ₁‖ ^ 2 = 1 ∧
        P.measOp true *ᵥ (P.braidOp *ᵥ ψ₁) = P.prepOp *ᵥ ψ₁) ∧
      (Module.finrank ℂ H = 1 → ∀ k : G,
        let ψ₀ := torusChargeBraidInitialState a v k
        ‖WithLp.toLp 2 (P.measOp true *ᵥ (P.braidOp *ᵥ ψ₀))‖ ^ 2 /
          ‖WithLp.toLp 2 ψ₀‖ ^ 2 = 1 ∧
        P.measOp true *ᵥ (P.braidOp *ᵥ ψ₀) =
          σ.character k⁻¹ • (P.prepOp *ᵥ ψ₀) ∧
        (σ.character k ≠ 1 →
          P.measOp true *ᵥ (P.braidOp *ᵥ ψ₀) ≠ P.prepOp *ᵥ ψ₀)) ∧
      (Function.Injective σ → ∀ k : G, k ∉ Subgroup.center G →
        let ψ₀ := torusChargeBraidInitialState a v k
        ‖WithLp.toLp 2 (P.measOp true *ᵥ (P.braidOp *ᵥ ψ₀))‖ ^ 2 /
          ‖WithLp.toLp 2 ψ₀‖ ^ 2 < 1 ∧
        0 < ‖WithLp.toLp 2 (P.measOp false *ᵥ (P.braidOp *ᵥ ψ₀))‖ ^ 2 /
          ‖WithLp.toLp 2 ψ₀‖ ^ 2 ∧ P.measOp false *ᵥ (P.braidOp *ᵥ ψ₀) ≠ 0) := by
  obtain ⟨P, _, _, _, _, _, _, _, hexp⟩ :=
    IsGIsometric.exists_torusChargeFluxBraidExperiment σ hσ ha v p
  refine ⟨P, ?_, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hret, _, _, hprob, _⟩ := hexp 1
    have hd_ne : (Module.finrank ℂ H : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Representation.finrank_pos_of_isIrreducible σ).ne'
    exact ⟨by rw [hprob, norm_character_div_finrank_sq_one σ hσ], by
      rw [hret, show σ.character (1 : G)⁻¹ / (Module.finrank ℂ H : ℂ) = 1 by
        simp [Representation.character, LinearMap.trace_one, hd_ne], one_smul]⟩
  · intro hdim k
    obtain ⟨_, hpos, _, _, _, _, hn1, _, _, _, hret, _, _, hprob, _⟩ := hexp k
    have hph : P.measOp true *ᵥ (P.braidOp *ᵥ torusChargeBraidInitialState a v k) =
        σ.character k⁻¹ • (P.prepOp *ᵥ torusChargeBraidInitialState a v k) := by
      simpa [hdim] using hret
    refine ⟨by rw [hprob,
      (norm_character_div_finrank_sq_eq_one_of_finrank_eq_one σ hσ hdim k).1],
      hph, fun hne heq => ?_⟩
    rw [hph] at heq
    have hprep_ne : P.prepOp *ᵥ torusChargeBraidInitialState a v k ≠ 0 := fun hz => by
      rw [← hn1, hz] at hpos; simp at hpos
    have hsc : σ.character k⁻¹ = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (by
      rw [sub_smul, one_smul, heq, sub_self])).resolve_right hprep_ne)
    rw [Representation.character_inv_of_unitary σ hσ k] at hsc
    exact hne (by simpa using congrArg star hsc)
  · intro hfaith k hnc
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hprob, hrejp⟩ := hexp k
    have hlt := norm_character_div_finrank_sq_lt_one_of_injective_not_mem_center σ hσ hfaith hnc
    have hrp : 0 < ‖WithLp.toLp 2 (P.measOp false *ᵥ (P.braidOp *ᵥ
        torusChargeBraidInitialState a v k))‖ ^ 2 /
        ‖WithLp.toLp 2 (torusChargeBraidInitialState a v k)‖ ^ 2 := by rw [hrejp]; linarith
    exact ⟨hprob ▸ hlt, hrp, fun hz => by rw [hz] at hrp; simp at hrp⟩

end TorusChargeFluxBraidExperiment

end TNLean.PEPS
