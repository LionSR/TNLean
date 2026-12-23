/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.BNT.Construction
import TNLean.MPS.CanonicalForm.BNT.PhaseCover
import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapNT
import TNLean.MPS.Tensor.BondReindex
import TNLean.MPS.Transfer.Spectrum.PrimitiveOverlap
import TNLean.MPS.Transfer.Spectrum.GaugePhase
import TNLean.MPS.Tensor.DirectSum.SectorDecomposition

/-!
# Phase-class BNT sector data

This file builds BNT sector decompositions by quotienting a family of primitive
irreducible blocks by MPV phase equivalence, and also provides the granular
one-sector-per-block decomposition `trivialSectorDecomp`.  It proves the
representative overlap data and transports finite-length MPV span identities
through the chosen phase classes.
-/

open MPTensor
open scoped Matrix BigOperators
open Filter

namespace MPSTensor

variable {α : Type*} [Fintype α]

/-! ### Granular one-sector-per-block decomposition -/

/-- **One-sector-per-block `SectorDecomposition`.**

Forms from a block family `(μ, blocks)` a `SectorDecomposition` with `copies j = 1`
for every `j`.  Each input block becomes its own sector basis tensor with sector
weight `μ j`.  This construction is deliberately only a structural form: by itself
it does **not** assert the basis-of-normal-tensors linear-independence condition
`HasBNTSectorData` from `TNLean.MPS.Tensor.DirectSum.SectorDecomposition`, and it is
not the paper's minimal BNT representative construction. -/
def trivialSectorDecomp {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (blocks : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hμne : ∀ k, μ k ≠ 0) : SectorDecomposition α where
  basisCount := r
  basisDim   := dim
  basis      := blocks
  sectors    := {
    copies         := fun _ => 1
    copies_pos     := fun _ => Nat.one_pos
    weight         := fun j _ => μ j
    weight_ne_zero := fun j _ => hμne j
  }

omit [Fintype α] in
/-- **MPV identity for `trivialSectorDecomp`.**

The tensor of `trivialSectorDecomp μ blocks hμne` has the same MPV family
as `toTensorFromBlocks μ blocks`.  The proof expands both sides using the
sector-decomposition formula and the block-sum formula, together with the identity
`coeff N j = (μ j)^N` because `copies j = 1`. -/
lemma sameMPV_trivialSectorDecomp {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (blocks : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hμne : ∀ k, μ k ≠ 0) :
    SameMPV (trivialSectorDecomp μ blocks hμne).toTensor
      (toTensorFromBlocks (α := α) (μ := μ) blocks) := by
  intro N σ
  set P := trivialSectorDecomp μ blocks hμne
  calc mpv P.toTensor σ
      = ∑ j : Fin r, P.coeff N j * mpv (P.basis j) σ :=
          P.mpv_toTensor_eq_sum_coeff σ
    _ = ∑ j : Fin r, (μ j) ^ N * mpv (blocks j) σ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hcoeff : P.coeff N j = (μ j) ^ N := by
            change (∑ _q : Fin 1, μ j ^ N) = μ j ^ N
            exact Fin.sum_univ_one (fun _q : Fin 1 => μ j ^ N)
          rw [hcoeff]
          rfl
    _ = mpv (toTensorFromBlocks (α := α) (μ := μ) blocks) σ := by
          symm
          simpa [smul_eq_mul] using mpv_toTensorFromBlocks_eq_sum μ blocks σ

/-! ### Phase-class quotient construction -/

/-- The concrete sector decomposition obtained from representatives of MPV phase classes.

Made non-`private` so the prepared-block SectorBNT constructor
(`TNLean.MPS.CanonicalForm.BNTPresentation.PreparedBlocks`) can construct an
`IsLeftCanonicalBNTPresentation P` directly on top of this concrete `P`, with full access
to the underlying phase-class representatives. -/
noncomputable def collapsedBntSectorDecomp
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ)
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hμne : ∀ k, μ k ≠ 0) : SectorDecomposition α :=
  let classes := mpvPhaseClassData blocks
  let ζFn : (j : Fin classes.g) → Fin (classes.copies j) → ℂ :=
    fun j q => (classes.enum_phase j q).choose
  let hζ_ne : ∀ j q, ζFn j q ≠ 0 :=
    fun j q => (classes.enum_phase j q).choose_spec.1
  let sectors : SectorWeightData classes.g := {
    copies := classes.copies
    copies_pos := classes.copies_pos
    weight := fun j q => ζFn j q * μ (classes.enum j q)
    weight_ne_zero := fun j q => mul_ne_zero (hζ_ne j q) (hμne (classes.enum j q))
  }
  {
    basisCount := classes.g
    basisDim := fun j => dim (classes.repr j)
    basis := fun j => blocks (classes.repr j)
    sectors := sectors
  }

omit [Fintype α] in
/-- The total tensor of `collapsedBntSectorDecomp` has the same MPV at every positive
length as the original `toTensorFromBlocks μ blocks`.

Source: CPSV16, Proposition `prop:char-BNT`, lines 1135–1148. -/
theorem collapsedBntSectorDecomp_sameMPV₂Pos
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ)
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hμne : ∀ k, μ k ≠ 0) :
    SameMPV₂Pos (collapsedBntSectorDecomp μ blocks hμne).toTensor
      (toTensorFromBlocks (μ := μ) blocks) := by
  classical
  let classes := mpvPhaseClassData blocks
  let ζFn : (j : Fin classes.g) → Fin (classes.copies j) → ℂ :=
    fun j q => (classes.enum_phase j q).choose
  have hζ_mpv : ∀ j q (N : ℕ), 0 < N → ∀ σ : Fin N → α,
      mpv (blocks (classes.enum j q)) σ = (ζFn j q) ^ N * mpv (blocks (classes.repr j)) σ :=
    fun j q N hN σ => (classes.enum_phase j q).choose_spec.2 N hN σ
  let P := collapsedBntSectorDecomp μ blocks hμne
  intro N hN σ
  calc mpv P.toTensor σ
      = ∑ j : Fin P.basisCount,
          ∑ q : Fin (P.copies j), (P.weight j q) ^ N * mpv (P.basis j) σ :=
          P.mpv_toTensor_eq_sum_sectors σ
    _ = ∑ j : Fin classes.g,
          ∑ q : Fin (classes.copies j),
            (ζFn j q * μ (classes.enum j q)) ^ N *
              mpv (blocks (classes.repr j)) σ := by
            rfl
    _ = ∑ j : Fin classes.g,
          ∑ q : Fin (classes.copies j),
            (μ (classes.enum j q)) ^ N * mpv (blocks (classes.enum j q)) σ := by
            refine Finset.sum_congr rfl (fun j _ =>
              Finset.sum_congr rfl (fun q _ => ?_))
            rw [mul_pow, hζ_mpv j q N hN σ]
            ring
    _ = ∑ k : Fin r, (μ k) ^ N * mpv (blocks k) σ :=
          classes.regroup (fun k => (μ k) ^ N * mpv (blocks k) σ)
    _ = mpv (toTensorFromBlocks (μ := μ) blocks) σ := by
            symm
            simpa [smul_eq_mul] using mpv_toTensorFromBlocks_eq_sum μ blocks σ

omit [Fintype α] in
/-- **Total dimension of a dimension-preserving phase-class quotient.**

If every block in an MPV phase class has the same bond dimension as the
chosen representative of that class, then the collapsed BNT sector
decomposition has the same total bond dimension as the original direct sum.

This is a finite-sum identity for the multiplicities of the grouped blocks; it
does not enter the positive-length MPV relation. -/
theorem collapsedBntSectorDecomp_totalDim_eq_sum_dim
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ)
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hμne : ∀ k, μ k ≠ 0)
    (hDim : ∀ j q,
      dim ((mpvPhaseClassData blocks).enum j q) =
        dim ((mpvPhaseClassData blocks).repr j)) :
    (collapsedBntSectorDecomp μ blocks hμne).totalDim =
      ∑ k : Fin r, dim k := by
  classical
  let classes := mpvPhaseClassData blocks
  let P := collapsedBntSectorDecomp μ blocks hμne
  have hRegroupC :
      (∑ j : Fin classes.g, ∑ q : Fin (classes.copies j),
          (dim (classes.enum j q) : ℂ)) =
        ∑ k : Fin r, (dim k : ℂ) :=
    classes.regroup (fun k : Fin r => (dim k : ℂ))
  have hRegroupN :
      (∑ j : Fin classes.g, ∑ q : Fin (classes.copies j),
          dim (classes.enum j q)) =
        ∑ k : Fin r, dim k := by
    exact_mod_cast hRegroupC
  have hRepEnum :
      (∑ j : Fin classes.g, ∑ q : Fin (classes.copies j), dim (classes.repr j)) =
        ∑ j : Fin classes.g, ∑ q : Fin (classes.copies j),
          dim (classes.enum j q) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    exact (hDim j q).symm
  have hFlat :
      P.totalDim =
        ∑ x : (j : Fin classes.g) × Fin (classes.copies j), dim (classes.repr x.1) := by
    change (∑ s : Fin (∑ j : Fin classes.g, classes.copies j),
        dim (classes.repr ((finSigmaFinEquiv.symm s).1))) =
      ∑ x : (j : Fin classes.g) × Fin (classes.copies j), dim (classes.repr x.1)
    symm
    simpa using
      (Equiv.sum_comp
        (finSigmaFinEquiv (m := classes.g) (n := classes.copies))
        (fun s : Fin (∑ j : Fin classes.g, classes.copies j) =>
          dim (classes.repr ((finSigmaFinEquiv.symm s).1))))
  calc
    P.totalDim =
        ∑ x : (j : Fin classes.g) × Fin (classes.copies j), dim (classes.repr x.1) := hFlat
    _ = ∑ j : Fin classes.g, ∑ q : Fin (classes.copies j), dim (classes.repr j) := by
      rw [Fintype.sum_sigma]
    _ = ∑ j : Fin classes.g, ∑ q : Fin (classes.copies j), dim (classes.enum j q) :=
      hRepEnum
    _ = ∑ k : Fin r, dim k := hRegroupN

/-- `collapsedBntSectorDecomp` carries `HasBNTSectorData`.  Exposed (was previously
`private`) for the prepared-block SectorBNT constructor. -/
theorem collapsedBntSectorDecomp_hasBNT
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (μ : Fin r → ℂ)
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hTP : ∀ k, ∑ i : α, (blocks k i)ᴴ * blocks k i = 1)
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (blocks k))
    (hPrim : ∀ k, _root_.IsPrimitive (Kraus.mapLM (ι := α) (n := Fin (dim k)) (blocks k)))
    (hμne : ∀ k, μ k ≠ 0) :
    HasBNTSectorData (collapsedBntSectorDecomp μ blocks hμne) := by
  classical
  let classes := mpvPhaseClassData blocks
  let P := collapsedBntSectorDecomp μ blocks hμne
  have hLI : ∃ N0 : ℕ, ∀ N > N0,
      LinearIndependent ℂ
        (fun j : Fin classes.g => mpvState (α := α) (blocks (classes.repr j)) N) := by
    apply exists_eventually_linearIndependent_of_overlap_tendsto_orthonormal
      (fun j : Fin classes.g => blocks (classes.repr j))
    · intro j
      exact overlap_tendsto_one_of_peripheralPrimitive_of_irreducible
        (blocks (classes.repr j)) (hIrr (classes.repr j))
        (hTP (classes.repr j)) (hPrim (classes.repr j))
    · intro i j hij
      exact cross_overlap_tendsto_zero_of_separated_normal_bnt_data
        (fun j : Fin classes.g => blocks (classes.repr j))
        (fun j => hIrr (classes.repr j))
        (fun j => hTP (classes.repr j))
        classes.blocks_not_equiv i j hij
  exact hLI

end MPSTensor
