/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Reduction.ReductionBlocking
public import TNLean.MPS.Transfer.ReductionExistence
public import TNLean.MPS.CanonicalForm.SimpleMPU.GroupRepresentation
public import TNLean.MPS.FundamentalTheorem.OperatorGroup.Associator

/-!
# Common blocking for the pair reductions of an MPU representation

For an MPU representation $\{\mathcal U_g\}_{g\in G}$ by simple injective
tensors, the product tensor $\mathcal U_g\mathcal U_h$ and the tensor
$\mathcal U_{gh}$ generate the same positive-length matrix product vectors, so
each pair $(g,h)$ admits a rectangular reduction $(V_{g,h},W_{g,h})$ from
$\mathcal U_g\mathcal U_h$ to $\mathcal U_{gh}$, packaged in
`MPOTensor.GroupFamily.FusionData`.  This file constructs such fusion data for
every representation, records each pair's MGSC18 nilpotency length
$N_0(g,h)$, and chooses one positive common blocking length $L$ with
$N_0(g,h)\leq L+1$ for every pair.  After blocking every tensor by $L$
sites, the selected reductions are reductions of the blocked representation,
and one blocked exterior site suffices for the exterior identity of every
pair:
$$
  B^{\mathbf p}W_{g,h}A^{\mathbf c}V_{g,h}B^{\mathbf q}
    =B^{\mathbf p\mathbf c\mathbf q},
  \qquad |\mathbf p|,|\mathbf q|\geq1,\ \mathbf c\neq\emptyset,
$$
with $A=\mathcal U_{gh}^{[L]}$ and $B=\mathcal U_g^{[L]}\mathcal U_h^{[L]}$.

**Local fix (arXiv:2502.20257, `main.tex` line 1498):** the source says that
the nilpotency length can always be reduced to one by blocking.  The
one-site exterior identity above is the content of that sentence used here.
The blocked residual letters need not vanish, and the blocked nilpotency
length of MGSC18 Definition 8 need not equal one; see
`docs/paper-gaps/mgsc18_nilpotency_length_one_terminology.tex`.

The associator is not used here; this module equips
`MPOTensor.GroupFamily.FusionData` with interior/exterior buffer identities,
common blocking, and compatibility with `MPOTensor.GroupFamily.FusionData.rescale`.

## Main definitions

* `MPOTensor.GroupFamily.productTensor`, `MPOTensor.GroupFamily.targetTensor`:
  the tensors $\mathcal U_g\mathcal U_h$ and $\mathcal U_{gh}$.
* `MPOTensor.GroupFamily.FusionData.nilpotencyLength`: the MGSC18
  nilpotency length of the selected reduction of a pair.
* `MPOTensor.GroupFamily.FusionData.HasExteriorBufferLength`: common exterior
  buffer length for every pair.
* `MPOTensor.GroupFamily.FusionData.commonBufferLength`: one positive
  length `L` with `N₀(g,h) ≤ L + 1` for every pair.
* `MPOTensor.GroupFamily.FusionData.block`: the selected reductions as
  reductions of the commonly blocked representation.

## Main results

* `MPOTensor.GroupFamily.IsRepresentation.nonempty_fusionData`: a
  representation admits fusion data (`FusionData F`).
* `MPOTensor.GroupFamily.FusionData.interior`: the all-word interior fusion
  identity (including the empty word).
* `MPOTensor.GroupFamily.FusionData.block_hasExteriorBufferLength_one`:
  after blocking by any positive `L` with `N₀(g,h) ≤ L + 1` for every pair,
  one exterior site suffices for every pair.
* `MPOTensor.GroupFamily.IsRepresentation.exists_block_fusionData_one`:
  the common-blocking theorem, packaged with the blocked representation.
* `MPOTensor.GroupFamily.FusionData.hasExteriorBufferLength_rescale`,
  `MPOTensor.GroupFamily.FusionData.block_rescale`: the reciprocal scalar
  rescaling `FusionData.rescale` preserves exterior buffer lengths and commutes
  with blocking.

Sources: arXiv:2502.20257, `main.tex` lines 1403--1405 and 1498;
arXiv:2405.00439v2, Theorem 1 and its footnote, `MPU-DW.tex` lines 358--364.
-/

@[expose] public section

open scoped Matrix

namespace MPOTensor

namespace GroupFamily

universe u

variable {G : Type u} {α : Type*} [Fintype α]

/-- The product tensor $\mathcal U_g\mathcal U_h$ on the pair alphabet, the
source of the reduction for the pair `(g, h)`.

Source: arXiv:2502.20257, `main.tex` lines 1403--1405. -/
noncomputable def productTensor (F : GroupFamily G α) (g h : G) :
    MPTensor (α × α) (Fin (F.bondDim g * F.bondDim h)) :=
  mulTensor (F.tensor g) (F.tensor h)

/-- Blocking every tensor by `L` sites blocks the product tensor, up to the
canonical pairing of the blocked ket and bra words. -/
theorem productTensor_block (F : GroupFamily G α) (g h : G) (L : ℕ) :
    (F.block L).productTensor g h =
      Kraus.reindexPhysical
        (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ ↦ α) (fun _ ↦ α)).symm
        (Kraus.block (F.productTensor g h) L) := by
  change mulTensor ((F.tensor g).blockOp L) ((F.tensor h).blockOp L) = _
  rw [← blockOp_mulTensor]
  rfl

variable [Group G]

/-- The tensor $\mathcal U_{gh}$ on the pair alphabet, the target of the
reduction for the pair `(g, h)`.

Source: arXiv:2502.20257, `main.tex` lines 1403--1405. -/
def targetTensor (F : GroupFamily G α) (g h : G) :
    MPTensor (α × α) (Fin (F.bondDim (g * h))) :=
  F.tensor (g * h)

omit [Fintype α] in
/-- Blocking every tensor by `L` sites blocks the target tensor, up to the
canonical pairing of the blocked ket and bra words. -/
theorem targetTensor_block (F : GroupFamily G α) (g h : G) (L : ℕ) :
    (F.block L).targetTensor g h =
      Kraus.reindexPhysical
        (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ ↦ α) (fun _ ↦ α)).symm
        (Kraus.block (F.targetTensor g h) L) :=
  rfl

/-- A simple injective MPU representation admits a selected reduction for every
pair: the product tensor and the target tensor generate the same
positive-length matrix product vectors, and the target is injective.

Source: arXiv:2502.20257, `main.tex` lines 1403--1405, invoking
arXiv:1706.07329v2, Proposition 20 in its equality case. -/
theorem IsRepresentation.nonempty_fusionData [DecidableEq α] (F : GroupFamily G α)
    (hF : F.IsRepresentation) : Nonempty (FusionData F) := by
  have hpair : ∀ g h : G,
      ∃ (V : Matrix (Fin (F.bondDim (g * h))) (Fin (F.bondDim g * F.bondDim h)) ℂ)
        (W : Matrix (Fin (F.bondDim g * F.bondDim h)) (Fin (F.bondDim (g * h))) ℂ),
        MPTensor.IsReduction (F.productTensor g h) (F.targetTensor g h) V W :=
    fun g h ↦ MPSTensor.exists_isReduction_of_isInjective_of_sameMPV₂Pos _ _
      (hF.isInjective (g * h)) (hF.sameMPV₂Pos_mulTensor F g h).symm
  choose V W hVW using hpair
  exact ⟨⟨V, W, hVW⟩⟩

namespace FusionData

variable {F : GroupFamily G α}

/-- The MGSC18 nilpotency length $N_0(g,h)$ of the selected reduction of the
pair `(g, h)`.

Source: arXiv:1706.07329v2, Definition 8, `cornerproblem.tex` lines
3147--3152. -/
noncomputable def nilpotencyLength (fd : FusionData F) (g h : G) : ℕ :=
  MPTensor.reductionResidualNilpotencyLength (F.productTensor g h)
    (F.targetTensor g h) (fd.V g h) (fd.W g h)

/-- Every selected reduction satisfies the exterior identity with exterior
buffers of at least `m` sites on each side:
$B^{\mathbf p}W_{g,h}A^{\mathbf c}V_{g,h}B^{\mathbf q}=B^{\mathbf p\mathbf c\mathbf q}$
for every nonempty central word $\mathbf c$ and all $|\mathbf p|,|\mathbf q|\geq m$.

Source: arXiv:2502.20257, `eq:fusion_1`, `main.tex` lines 1409--1498, with
$m\geq\ell$. -/
def HasExteriorBufferLength (fd : FusionData F) (m : ℕ) : Prop :=
  ∀ g h : G, MPSTensor.IsReductionExteriorBufferLength (F.productTensor g h)
    (F.targetTensor g h) (fd.V g h) (fd.W g h) m

/-- All-word interior fusion identity, including the empty word (`V W = 1`).
Source: arXiv:2502.20257, `eq:fusion_2`, `main.tex` lines 1459--1497. -/
theorem interior (fd : FusionData F) (g h : G) (w : List (α × α)) :
    fd.V g h * Kraus.evalWord (mulTensor (F.tensor g) (F.tensor h)) w * fd.W g h =
      Kraus.evalWord (F.tensor (g * h)) w :=
  (fd.isReduction g h).evalWord w

/-- The nilpotency length of a pair, less one, is an exterior buffer length for
that pair.  Positive-length closed-chain equality comes from the
representation law. -/
theorem isReductionExteriorBufferLength_nilpotencyLength [DecidableEq α] (fd : FusionData F)
    (hF : F.IsRepresentation) (g h : G) :
    MPSTensor.IsReductionExteriorBufferLength (F.productTensor g h)
      (F.targetTensor g h) (fd.V g h) (fd.W g h) (fd.nilpotencyLength g h - 1) :=
  (fd.isReduction g h).isReductionExteriorBufferLength_nilpotencyLength
    (hF.sameMPV₂Pos_mulTensor F g h).symm

/-- The exterior identity `eq:fusion_1` before blocking: any `m` with
$N_0(g,h)\leq m+1$ for every pair is a common exterior buffer length.

Source: arXiv:2502.20257, `eq:fusion_1`, `main.tex` lines 1409--1498. -/
theorem hasExteriorBufferLength_of_le [DecidableEq α] (fd : FusionData F)
    (hF : F.IsRepresentation) {m : ℕ}
    (hN : ∀ g h : G, fd.nilpotencyLength g h ≤ m + 1) :
    fd.HasExteriorBufferLength m :=
  fun g h ↦ (fd.isReductionExteriorBufferLength_nilpotencyLength hF g h).mono
    (by have := hN g h; omega)

/-- The selected reductions, transported to the representation blocked by `L`
sites.  The reduction matrices are unchanged; only the physical alphabet of the
tensors changes. -/
def block (fd : FusionData F) (L : ℕ) :
    FusionData (F.block L) where
  V := fd.V
  W := fd.W
  isReduction g h := by
    change MPTensor.IsReduction ((F.block L).productTensor g h)
      ((F.block L).targetTensor g h) (fd.V g h) (fd.W g h)
    rw [productTensor_block, targetTensor_block]
    exact ((fd.isReduction g h).block L).reindexPhysical _

/-- After blocking by a positive `L` with $N_0(g,h)\leq L+1$ for every pair,
one blocked exterior site suffices for every pair.

Source: arXiv:2502.20257, `main.tex` line 1498, read as the exterior identity
`eq:fusion_1` with $m\geq1$; arXiv:2405.00439v2, Theorem 1 and its footnote,
`MPU-DW.tex` lines 358--364. -/
theorem block_hasExteriorBufferLength_one [DecidableEq α] (fd : FusionData F)
    (hF : F.IsRepresentation) {L : ℕ} (hL : 0 < L)
    (hN : ∀ g h : G, fd.nilpotencyLength g h ≤ L + 1) :
    (fd.block L).HasExteriorBufferLength 1 := by
  intro g h
  change MPSTensor.IsReductionExteriorBufferLength ((F.block L).productTensor g h)
    ((F.block L).targetTensor g h) (fd.V g h) (fd.W g h) 1
  rw [productTensor_block, targetTensor_block]
  exact ((fd.isReductionExteriorBufferLength_nilpotencyLength hF g h).block hL
    (by have := hN g h; omega)).reindexPhysical _

section Finite

variable [Fintype G]

/-- One positive common blocking length for a finite group: the common buffer
length of the family of nilpotency lengths $N_0(g,h)$ over all pairs. -/
noncomputable def commonBufferLength (fd : FusionData F) : ℕ :=
  _root_.commonBufferLength fun p : G × G ↦ fd.nilpotencyLength p.1 p.2

/-- The common blocking length is positive. -/
theorem commonBufferLength_pos (fd : FusionData F) : 0 < fd.commonBufferLength :=
  _root_.commonBufferLength_pos _

/-- Every pair satisfies $N_0(g,h)\leq L+1$ for the common blocking length `L`. -/
theorem nilpotencyLength_le_commonBufferLength_add_one (fd : FusionData F) (g h : G) :
    fd.nilpotencyLength g h ≤ fd.commonBufferLength + 1 :=
  le_commonBufferLength_add_one (fun p : G × G ↦ fd.nilpotencyLength p.1 p.2) (g, h)

/-- After the common block, one blocked exterior site suffices for every pair. -/
theorem block_commonBufferLength_hasExteriorBufferLength_one [DecidableEq α]
    (fd : FusionData F) (hF : F.IsRepresentation) :
    (fd.block fd.commonBufferLength).HasExteriorBufferLength 1 :=
  fd.block_hasExteriorBufferLength_one hF fd.commonBufferLength_pos
    fd.nilpotencyLength_le_commonBufferLength_add_one

end Finite

end FusionData

/-- Common blocking for the one-site fusion identities of a finite-group MPU
representation: there is a positive length `L` such that the blocked family is
again a simple injective MPU representation and admits, for every pair
`(g, h)`, a reduction from $\mathcal U_g^{[L]}\mathcal U_h^{[L]}$ to
$\mathcal U_{gh}^{[L]}$ whose exterior identity holds with one blocked site on
each side.

Source: arXiv:2502.20257, `main.tex` line 1498; arXiv:2405.00439v2, Theorem 1
and its footnote, `MPU-DW.tex` lines 358--364. -/
theorem IsRepresentation.exists_block_fusionData_one [Finite G] [DecidableEq α]
    (F : GroupFamily G α) (hF : F.IsRepresentation) :
    ∃ L : ℕ, 0 < L ∧ (F.block L).IsRepresentation ∧
      ∃ fd : FusionData (F.block L), fd.HasExteriorBufferLength 1 := by
  have := Fintype.ofFinite G
  obtain ⟨fd⟩ := hF.nonempty_fusionData F
  exact ⟨fd.commonBufferLength, fd.commonBufferLength_pos,
    hF.block F fd.commonBufferLength fd.commonBufferLength_pos,
    fd.block fd.commonBufferLength, fd.block_commonBufferLength_hasExteriorBufferLength_one hF⟩

end GroupFamily

/-! ### Scalar rescaling of selected reductions -/

namespace GroupFamily.FusionData

variable {G : Type} [Group G] {α : Type*} [Fintype α] {F : GroupFamily G α}

/-- The reciprocal scalar rescaling `FusionData.rescale` preserves the exterior
identity `eq:fusion_1` for the same buffer length, in both directions: the two
scalars meet inside the central segment $W_{g,h}A_{g,h}^{\mathbf c}V_{g,h}$ and
cancel.

Source: arXiv:2502.20257, `eq:scalar_fus_ten`, `main.tex` lines 1500--1504. -/
theorem hasExteriorBufferLength_rescale (fd : FusionData F)
    (β : ScalarCocycle G) (m : ℕ) :
    (fd.rescale β).HasExteriorBufferLength m ↔ fd.HasExteriorBufferLength m := by
  unfold HasExteriorBufferLength
  refine forall_congr' fun g ↦ forall_congr' fun h ↦ ?_
  exact MPSTensor.IsReductionExteriorBufferLength.reciprocal_smul_iff
    (β (g, h)).ne_zero

/-- The reciprocal scalar rescaling `FusionData.rescale` commutes with physical
blocking: blocking acts on the tensors only, and the rescaling acts on the
fusion matrices only. -/
theorem block_rescale (fd : FusionData F) (β : ScalarCocycle G)
    (L : ℕ) : (fd.rescale β).block L = (fd.block L).rescale β := rfl

end GroupFamily.FusionData

end MPOTensor
