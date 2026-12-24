/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Flux.RegularGaugedCyclePhysicalPermutation
public import TNLean.PEPS.Graph.Holonomy.RegularInternalGaugeTransport

/-!
# Physical cycle operations on an arbitrary actual bond assignment

The actual operators on a region determine their root-normalized tree gauge
and cycle residuals. Reconstructing those derived coordinates recovers every
original internal coefficient. A fixed physical cycle operation therefore acts
on arbitrary actual inputs, without a supplied common-background representation.
The transformed assignment retains every exterior and crossing operator.

Source: SCP10, arXiv:1001.3807, accessible coordinates, lines 1765–1920, and
Theorem 6.16, lines 2271–2305.

**Scope restriction (regular action and chosen finite region):** The physical
statement retains a chosen tree and a conjugation-equivariant cycle permutation.
Interpreting it as native occupied-to-vacant plaquette movement requires the
corresponding actual holonomy calculation; it does not establish the complete
four-endpoint braid. See `docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.

## Actual cycle operations and their physical inverses

The same original-spin unitary acts on the cycle coordinates derived from
every actual input. Its adjoint implements the inverse cycle permutation,
with the original tree background and all exterior operators retained.
Source: SCP10, arXiv:1001.3807, lines 1765–1920 and Theorem 6.16,
lines 2271–2305. This is an auxiliary chosen-tree statement, not the
complete prescribed braid or a parent-Hamiltonian assertion.
-/

@[expose] public section

section

open ManyBody (Edge)

noncomputable section
open scoped Matrix
namespace TNLean.PEPS
variable {V : Type*} [LinearOrder V]
variable {Γ : SimpleGraph V}
variable {G : Type*} [Group G] [Fintype G]
variable (R : Finset V) (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
variable (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v // v ∈ R})

/-- The normalized gauge and residuals derived from an actual assignment recover
its internal ordered coefficients. Source: SCP10, lines 1765–1920. -/
theorem regularGaugedTreeCycleAssignment_treeGauge_of_internal (u : Edge Γ → G)
    (e : Edge Γ) (he : e.val.1 ∈ R ∧ e.val.2 ∈ R) :
    regularGaugedTreeCycleAssignment R T (regularRegionTreeGauge R T hT htree o u).val
      (regularRegionTreeCycleResidual R T hT htree o u) e = u e := by
  classical
  simp only [regularGaugedTreeCycleAssignment, dite_eq_left he,
    regularTreeCycleAssignment, dite_eq_left he.1, dite_eq_left he.2]
  by_cases hn : ¬ T.Adj ⟨e.val.1, he.1⟩ ⟨e.val.2, he.2⟩
  · simp only [dite_eq_left hn, regularRegionTreeCycleResidual,
      regularRegionGaugeResidual]
    group
  · simp only [dite_eq_right hn, mul_one]
    exact regularRegionTreeGauge_gradient R T hT htree o u ⟨e, he⟩ (not_not.mp hn)

/-- Retaining the literal exterior recovers the whole original bond assignment.
Source: SCP10, the reversible coordinate construction, lines 1765–1920. -/
theorem regularRegionBondExtension_treeGauge (u : Edge Γ → G) :
    regularRegionBondExtension R
      (regularGaugedTreeCycleAssignment R T (regularRegionTreeGauge R T hT htree o u).val
        (regularRegionTreeCycleResidual R T hT htree o u)) u = u :=
  regularRegionBondExtension_eq_of_internal R _ u
    (regularGaugedTreeCycleAssignment_treeGauge_of_internal R T hT htree o u)

/-- Change the derived cycle residuals and reconstruct with the original tree
background, preserving every exterior operator. Source: SCP10, lines 1765–1920
and Theorem 6.16, lines 2271–2305. -/
def regularActualCyclePermutation (φ : Equiv.Perm (RegionCycleEdge Γ R T → G))
    (u : Edge Γ → G) : Edge Γ → G :=
  regularRegionBondExtension R
    (regularGaugedTreeCycleAssignment R T (regularRegionTreeGauge R T hT htree o u).val
      (φ (regularRegionTreeCycleResidual R T hT htree o u))) u

variable [Fintype V] [DecidableRel Γ.Adj]

/-- A fixed original-spin unitary acts on every actual bond assignment using
only its derived tree gauge and cycle residuals. Source: SCP10, accessible
operations and Theorem 6.16, lines 1765–1920 and 2271–2305. -/
theorem exists_unitary_regularActualCyclePhysicalPermutation {d : ℕ}
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v)))
    (φ : Equiv.Perm (RegionCycleEdge Γ R T → G))
    (hφ : ∀ z x, φ (fun e => x * z e * x⁻¹) = fun e => x * φ z e * x⁻¹) :
    ∃ W : Matrix ({v : V // v ∈ R} → Fin d) ({v : V // v ∈ R} → Fin d) ℂ,
      W ∈ Matrix.unitaryGroup ({v : V // v ∈ R} → Fin d) ℂ ∧
      ManyBody.place (X := fun _ ↦ Fin _) R W ∈ Matrix.unitaryGroup (V → Fin d) ℂ ∧
      (∀ (u : Edge Γ → G) (θ : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G),
        W *ᵥ openRegionWeight (groupBondTensor (regularTwistedSite a u)) R
          (fun f => Fintype.equivFin G (θ f)) =
        openRegionWeight (groupBondTensor (regularTwistedSite a
          (regularActualCyclePermutation R T hT htree o φ u))) R
          (fun f => Fintype.equivFin G (θ f))) ∧
      ∀ u : Edge Γ → G,
        ManyBody.place (X :=
            fun _ ↦ Fin _) R W *ᵥ stateCoeff (groupBondTensor (regularTwistedSite a u)) =
        stateCoeff (groupBondTensor (regularTwistedSite a
          (regularActualCyclePermutation R T hT htree o φ u))) := by
  obtain ⟨W, hW, hglobal, hlocal, hact⟩ :=
    exists_unitary_regularGaugedCyclePhysicalPermutation R T a ha hT htree o φ hφ
  refine ⟨W, hW, hglobal, ?_, ?_⟩
  · intro u θ
    have H := hlocal (regularRegionTreeGauge R T hT htree o u).val
      (regularRegionTreeCycleResidual R T hT htree o u) u θ
    rw [regularRegionBondExtension_treeGauge R T hT htree o u] at H
    exact H
  · intro u
    have H := hact (regularRegionTreeGauge R T hT htree o u).val
      (regularRegionTreeCycleResidual R T hT htree o u) u
    rw [regularRegionBondExtension_treeGauge R T hT htree o u] at H
    exact H

end TNLean.PEPS
end

end

section

open ManyBody (Edge)

noncomputable section
open scoped Matrix
namespace TNLean.PEPS
variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {G : Type*} [Group G] [Fintype G]
variable (R : Finset V) (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
variable (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v // v ∈ R})

/-- Reconstruct the forward or inverse permutation from the actual input's
own normalized coordinates. Source: SCP10, Theorem 6.16, lines 2271–2305. -/
def regularActualCycleDirectionalPermutation
    (φ : Equiv.Perm (RegionCycleEdge Γ R T → G))
    (reverse : Bool) (u : Edge Γ → G) : Edge Γ → G :=
  regularActualCyclePermutation R T hT htree o (if reverse then φ.symm else φ) u

/-- One physical unitary and its adjoint implement both directions on every
actual input, before all input and boundary data. Source: SCP10,
Theorem 6.16, lines 2271–2305. -/
theorem exists_unitary_regularActualCycleBidirectionalPermutation {d : ℕ}
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v)))
    (φ : Equiv.Perm (RegionCycleEdge Γ R T → G))
    (hφ : ∀ z x, φ (fun e => x * z e * x⁻¹) = fun e => x * φ z e * x⁻¹) :
    ∃ W : Matrix ({v : V // v ∈ R} → Fin d) ({v : V // v ∈ R} → Fin d) ℂ,
      W ∈ Matrix.unitaryGroup ({v : V // v ∈ R} → Fin d) ℂ ∧
      ManyBody.place (X := fun _ ↦ Fin _) R W ∈ Matrix.unitaryGroup (V → Fin d) ℂ ∧
      (∀ (reverse : Bool) (u : Edge Γ → G)
          (θ : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e} → G),
        (if reverse then W.conjTranspose else W) *ᵥ
          openRegionWeight (groupBondTensor (regularTwistedSite a u)) R
            (fun f => Fintype.equivFin G (θ f)) =
        openRegionWeight (groupBondTensor (regularTwistedSite a
          (regularActualCycleDirectionalPermutation R T hT htree o φ reverse u))) R
          (fun f => Fintype.equivFin G (θ f))) ∧
      ∀ (reverse : Bool) (u : Edge Γ → G),
        (if reverse then (ManyBody.place (X := fun _ ↦ Fin _) R W).conjTranspose else
            ManyBody.place (X := fun _ ↦ Fin _) R W) *ᵥ
          stateCoeff (groupBondTensor (regularTwistedSite a u)) =
        stateCoeff (groupBondTensor (regularTwistedSite a
          (regularActualCycleDirectionalPermutation R T hT htree o φ reverse u))) := by
  obtain ⟨W, hW, hglobal, hlocal, hact⟩ :=
    exists_unitary_regularGaugedCyclePhysicalPermutation R T a ha hT htree o φ hφ
  refine ⟨W, hW, hglobal, ?_, ?_⟩
  · intro reverse u θ
    cases reverse
    · have H := hlocal (regularRegionTreeGauge R T hT htree o u).val
        (regularRegionTreeCycleResidual R T hT htree o u) u θ
      rw [regularRegionBondExtension_treeGauge R T hT htree o u] at H
      exact H
    · have H := hlocal (regularRegionTreeGauge R T hT htree o u).val
        (φ.symm (regularRegionTreeCycleResidual R T hT htree o u)) u θ
      rw [Equiv.apply_symm_apply, regularRegionBondExtension_treeGauge R T hT htree o u] at H
      exact Matrix.conjTranspose_mulVec_eq_of_mulVec_eq hW H
  · intro reverse u
    cases reverse
    · have H := hact (regularRegionTreeGauge R T hT htree o u).val
        (regularRegionTreeCycleResidual R T hT htree o u) u
      rw [regularRegionBondExtension_treeGauge R T hT htree o u] at H
      exact H
    · have H := hact (regularRegionTreeGauge R T hT htree o u).val
        (φ.symm (regularRegionTreeCycleResidual R T hT htree o u)) u
      rw [Equiv.apply_symm_apply, regularRegionBondExtension_treeGauge R T hT htree o u] at H
      exact Matrix.conjTranspose_mulVec_eq_of_mulVec_eq hglobal H

end TNLean.PEPS
end

end
