/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Representation.GaussOperator
public import TNLean.MPS.Operator.Interaction.PhysicalGibbsEmbedding

/-!
# Finite-chain placement of the local Gauss projector

The local Gauss projector is reindexed from a two-site matter configuration
and two gauge-leg labels into two chain-site coordinates. It is then placed
on the periodic window of two consecutive sites beginning at `j`. This is the position-dependent
projector of FBC25, Equation `eq:gauge_projs` (arXiv:2502.20257,
lines 3494--3499).

Gauged-MPS invariance, commutativity, a spectral gap, and ground-space
completeness are not treated here.
-/

@[expose] public section

noncomputable section

namespace MPOTensor

variable (d : ℕ) (G : Type*) [Group G] [Fintype G]

/-- The coordinate equivalence from a two-site matter configuration and its
ordered pair of gauge labels to two chain sites, each carrying one matter and
one gauge label.

This is the coordinate identification used to place the local kernel from
FBC25, Equation `eq:gauge_projs` (arXiv:2502.20257, lines 3494--3499). -/
def gaussLocalCoordinateEquiv :
    ((Fin 2 → Fin d) × (G × G)) ≃
      (Fin 2 → Fin (Fintype.card (Fin d × G))) :=
  ((Equiv.refl (Fin 2 → Fin d)).prodCongr
      (finTwoArrowEquiv G).symm).trans
    ((Equiv.arrowProdEquivProdArrow (Fin 2) (fun _ ↦ Fin d)
      (fun _ ↦ G)).symm.trans
        (Equiv.arrowCongr (Equiv.refl (Fin 2))
          (Fintype.equivFin (Fin d × G))))

omit [Group G] in
@[simp]
theorem gaussLocalCoordinateEquiv_apply_zero
    (x : (Fin 2 → Fin d) × (G × G)) :
    gaussLocalCoordinateEquiv d G x 0 =
      Fintype.equivFin (Fin d × G) (x.1 0, x.2.1) :=
  rfl

omit [Group G] in
@[simp]
theorem gaussLocalCoordinateEquiv_apply_one
    (x : (Fin 2 → Fin d) × (G × G)) :
    gaussLocalCoordinateEquiv d G x 1 =
      Fintype.equivFin (Fin d × G) (x.1 1, x.2.2) :=
  rfl

variable [DecidableEq G]

/-- The local Gauss projector reindexed into two-site chain-window
coordinates. -/
def gaussWindowProjector
    (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ) :
    Matrix (Fin 2 → Fin (Fintype.card (Fin d × G)))
      (Fin 2 → Fin (Fintype.card (Fin d × G))) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (gaussLocalCoordinateEquiv d G)
    (GaussLaw.gaussProjector R)

/-- Reindexing the local Gauss projector into chain-window coordinates
preserves its star-projection property. -/
theorem isStarProjection_gaussWindowProjector
    (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ) :
    IsStarProjection (gaussWindowProjector d G R) := by
  rw [isStarProjection_iff']
  have h := (isStarProjection_iff').mp
    (GaussLaw.isStarProjection_gaussProjector R)
  constructor
  · rw [gaussWindowProjector, ← map_mul, h.1]
  · change
      (Matrix.reindex (gaussLocalCoordinateEquiv d G)
        (gaussLocalCoordinateEquiv d G)
        (GaussLaw.gaussProjector R)).conjTranspose =
      Matrix.reindex (gaussLocalCoordinateEquiv d G)
        (gaussLocalCoordinateEquiv d G) (GaussLaw.gaussProjector R)
    rw [Matrix.conjTranspose_reindex]
    simpa [Matrix.star_eq_conjTranspose] using congrArg
      (Matrix.reindex (gaussLocalCoordinateEquiv d G)
        (gaussLocalCoordinateEquiv d G)) h.2

/-- The local Gauss projector placed on the periodic two-site window beginning
at `j`, as in FBC25, Equation `eq:gauge_projs` (arXiv:2502.20257,
lines 3494--3499). -/
def placedGaussProjector
    (N : ℕ) (hN : 2 ≤ N) (j : Fin N)
    (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ) :
    MPOTensor.ChainOperator (Fintype.card (Fin d × G)) N :=
  ManyBody.placeAlong (X := fun _ ↦ Fin (Fintype.card (Fin d × G))) (ManyBody.ringWindow hN j)
    (gaussWindowProjector d G R)

/-- The Gauss projector placed on any periodic two-site window is a star
projection. -/
theorem isStarProjection_placedGaussProjector
    (N : ℕ) (hN : 2 ≤ N) (j : Fin N)
    (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ) :
    IsStarProjection (placedGaussProjector d G N hN j R) :=
  (isStarProjection_gaussWindowProjector d G R).map
    (ManyBody.placeAlongHom (X := fun _ ↦ Fin (Fintype.card (Fin d × G)))
      (ManyBody.ringWindow hN j))

end MPOTensor
