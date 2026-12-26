/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.InsertionAlgebra
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TNLean.PEPS.FundamentalTheorem.Normal.NormalFundamentalTheorem

/-!
# The per-edge gauge from a transfer of inserted coefficients

Let `f` be a boundary edge of a region `R`, and suppose that `R` and its complement are
blocked-tensor injective for both tensors. If every matrix inserted on `f` in one tensor
has a matching matrix on `f` in the other tensor, with the same inserted coefficients,
then the matching matrix is unique. The resulting forward map is unital; when it is also
multiplicative, it is conjugation by an invertible matrix, the gauge on `f`.

No single vertex has to be injective.

## References

- [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled
  pair states generating the same state*, arXiv:1804.04964, Section 3, Lemma
  `inj_isomorph`, lines 254--582 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean
namespace PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- A chosen forward per-edge matrix transfer from a coefficient transfer: for each
inserted matrix `M` on the first tensor, a matrix on the second tensor whose
region-inserted coefficient matches. The matching is the defining property
`coeffTransferMap_coeff`. -/
noncomputable def coeffTransferMap (A B : Tensor G d) (R : Finset V)
    (f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f})
    (htransfer : ∀ M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ,
      ∃ N : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ,
        ∀ (σ : RegionPhysicalConfig (V := V) (d := d) R)
          (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ R)),
          regionInsertedCoeff (G := G) A R f M σ τ =
            regionInsertedCoeff (G := G) B R f N σ τ)
    (M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ) :
    Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ :=
  (htransfer M).choose

/-- The chosen forward transfer matches the region-inserted coefficients. -/
theorem coeffTransferMap_coeff (A B : Tensor G d) (R : Finset V)
    (f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f})
    (htransfer : ∀ M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ,
      ∃ N : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ,
        ∀ (σ : RegionPhysicalConfig (V := V) (d := d) R)
          (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ R)),
          regionInsertedCoeff (G := G) A R f M σ τ =
            regionInsertedCoeff (G := G) B R f N σ τ)
    (M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ)
    (σ : RegionPhysicalConfig (V := V) (d := d) R)
    (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ R)) :
    regionInsertedCoeff (G := G) A R f M σ τ =
      regionInsertedCoeff (G := G) B R f (coeffTransferMap (G := G) A B R f htransfer M) σ τ :=
  (htransfer M).choose_spec σ τ

/-- The chosen forward transfer is unital, by the `SameState` identity insertion. The
region-inserted coefficient of the identity is the interior bond product times the
closed-state coefficient (`regionInsertedCoeff_one_eq_stateCoeff`), matched across the
two tensors by `SameState` and equal bond dimensions. Block injectivity of the second
tensor then forces the chosen transfer of `1` to be `1`. -/
theorem coeffTransferMap_one (A B : Tensor G d) (R : Finset V)
    (f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f})
    (hRB : RegionBlockedTensorInjective (G := G) B R)
    (hCB : RegionBlockedTensorInjective (G := G) B (Finset.univ \ R))
    (hAB : SameState A B) (hposB : ∀ e : Edge G, 0 < B.bondDim e)
    (hDim : A.bondDim = B.bondDim)
    (htransfer : ∀ M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ,
      ∃ N : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ,
        ∀ (σ : RegionPhysicalConfig (V := V) (d := d) R)
          (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ R)),
          regionInsertedCoeff (G := G) A R f M σ τ =
            regionInsertedCoeff (G := G) B R f N σ τ) :
    coeffTransferMap (G := G) A B R f htransfer 1 = 1 := by
  refine regionInsertedCoeff_injective (G := G) B R hRB hCB hposB f _ 1 (fun σ τ => ?_)
  rw [← coeffTransferMap_coeff A B R f htransfer 1 σ τ,
    regionInsertedCoeff_one_eq_stateCoeff (G := G) A R f σ τ,
    regionInsertedCoeff_one_eq_stateCoeff (G := G) B R f σ τ,
    regionInteriorBondProd_congr A B R hDim, hAB _]

/-- **Region insertion transfer datum from a region-injective coefficient transfer.**
Given coefficient transfers in both directions (for each inserted matrix on one
tensor a matching matrix on the other), matched bond dimensions, `SameState`,
positive bond dimensions, region/complement blocked injectivity of both tensors, and
multiplicativity of the chosen forward transfer, the per-edge matrix transfer maps
assemble into a `RegionInsertionTransfer` datum.

The multiplicativity of the forward transfer is a hypothesis here;
`exists_regionEdgeGauge_of_blockingData` derives it, together with both coefficient
transfers, from one-edge blocking data.

Source: arXiv:1804.04964, Section 3, Lemma `inj_isomorph`, lines 254--582 of
`Papers/1804.04964/paper_normal.tex`. -/
noncomputable def regionInsertionTransfer_of_coeffTransfer (A B : Tensor G d) (R : Finset V)
    (f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f})
    (hRB : RegionBlockedTensorInjective (G := G) B R)
    (hCB : RegionBlockedTensorInjective (G := G) B (Finset.univ \ R))
    (hAB : SameState A B)
    (hposB : ∀ e : Edge G, 0 < B.bondDim e) (hDim : A.bondDim = B.bondDim)
    (htransferAB : ∀ M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ,
      ∃ N : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ,
        ∀ (σ : RegionPhysicalConfig (V := V) (d := d) R)
          (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ R)),
          regionInsertedCoeff (G := G) A R f M σ τ =
            regionInsertedCoeff (G := G) B R f N σ τ)
    (htransferBA : ∀ N : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ,
      ∃ M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ,
        ∀ (σ : RegionPhysicalConfig (V := V) (d := d) R)
          (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ R)),
          regionInsertedCoeff (G := G) B R f N σ τ =
            regionInsertedCoeff (G := G) A R f M σ τ)
    (hmul : ∀ M M' : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ,
      coeffTransferMap (G := G) A B R f htransferAB (M * M') =
        coeffTransferMap (G := G) A B R f htransferAB M *
          coeffTransferMap (G := G) A B R f htransferAB M') :
    RegionInsertionTransfer (G := G) A B R f where
  fwd M := coeffTransferMap (G := G) A B R f htransferAB M
  bwd N := coeffTransferMap (G := G) B A R f htransferBA N
  fwd_coeff M σ τ := coeffTransferMap_coeff A B R f htransferAB M σ τ
  bwd_coeff N σ τ := coeffTransferMap_coeff B A R f htransferBA N σ τ
  fwd_mul M M' := hmul M M'
  fwd_one := coeffTransferMap_one A B R f hRB hCB hAB hposB hDim htransferAB

/-- **Per-edge gauge from a region-injective coefficient transfer.** Given coefficient
transfers in both directions with a multiplicative forward choice, region/complement
blocked injectivity of both tensors, positive bond dimensions, `SameState`, and
matched bond dimensions, the chosen forward per-edge matrix transfer on the boundary
edge `f` is conjugation by an invertible gauge matrix `Z`, and the two bond
dimensions on `f` coincide.

Source: arXiv:1804.04964, Section 3, lines 254--586 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem exists_regionEdgeGauge_of_coeffTransfer (A B : Tensor G d) (R : Finset V)
    (f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f})
    (hRA : RegionBlockedTensorInjective (G := G) A R)
    (hCA : RegionBlockedTensorInjective (G := G) A (Finset.univ \ R))
    (hRB : RegionBlockedTensorInjective (G := G) B R)
    (hCB : RegionBlockedTensorInjective (G := G) B (Finset.univ \ R))
    (hAB : SameState A B) (hposA : ∀ e : Edge G, 0 < A.bondDim e)
    (hposB : ∀ e : Edge G, 0 < B.bondDim e) (hDim : A.bondDim = B.bondDim)
    (htransferAB : ∀ M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ,
      ∃ N : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ,
        ∀ (σ : RegionPhysicalConfig (V := V) (d := d) R)
          (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ R)),
          regionInsertedCoeff (G := G) A R f M σ τ =
            regionInsertedCoeff (G := G) B R f N σ τ)
    (htransferBA : ∀ N : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ,
      ∃ M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ,
        ∀ (σ : RegionPhysicalConfig (V := V) (d := d) R)
          (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ R)),
          regionInsertedCoeff (G := G) B R f N σ τ =
            regionInsertedCoeff (G := G) A R f M σ τ)
    (hmul : ∀ M M' : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ,
      coeffTransferMap (G := G) A B R f htransferAB (M * M') =
        coeffTransferMap (G := G) A B R f htransferAB M *
          coeffTransferMap (G := G) A B R f htransferAB M') :
    ∃ hEdge : A.bondDim f.val = B.bondDim f.val,
      ∃ Z : GL (Fin (B.bondDim f.val)) ℂ,
        ∀ M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ,
          (regionInsertionTransfer_of_coeffTransfer A B R f hRB hCB hAB hposB hDim
              htransferAB htransferBA hmul).fwd M =
            (Z : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) *
              Matrix.reindexAlgEquiv ℂ ℂ (finCongr hEdge) M *
              ((Z⁻¹ : GL (Fin (B.bondDim f.val)) ℂ) :
                Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) :=
  exists_regionEdgeGauge_of_transfer A B R f
    (regionInsertionTransfer_of_coeffTransfer A B R f hRB hCB hAB hposB hDim
      htransferAB htransferBA hmul)
    hRA hCA hposA hRB hCB hposB

end PEPS
end TNLean
