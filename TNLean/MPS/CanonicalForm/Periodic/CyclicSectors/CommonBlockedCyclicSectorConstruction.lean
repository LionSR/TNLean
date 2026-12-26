/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.CommonBlockedCyclicSectorFamily
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.CyclicSectorDecomposition
import TNLean.MPS.CanonicalForm.NormalBlocks.TPGauge

/-!
# Common blocked cyclic-sector construction

This file constructs the common blocked cyclic-sector family used in the
canonical-form reduction.  The cyclic-sector decomposition itself lives in
`CyclicSectorDecomposition`; this module encodes the one-block period-removal
data and chooses a common physical blocking length for a finite block family.

It also contains the following results.

* `MPSTensor.afterBlocking_perBlockCyclicData_of_sameMPV₂Pos`,
  `MPSTensor.afterBlocking_commonLengthCommonSectorData_of_sameMPV₂Pos`: common-sector witnesses for
  the after-blocking reduction.
* `MPSTensor.unconditional_commonPrimitiveIrreducibleBlocks`: common-sector transport after
  canonical-form blocking.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators ComplexOrder MatrixOrder
open Filter

namespace MPSTensor

section CommonBlockedCyclicSectorConstruction

variable {α : Type*} [Fintype α] {D : ℕ}

section CommonBlockedConstruction

/-- One-block period-removal data with primitive irreducible sectors.

`HasPrimitiveIrreducibleCyclicSectors A` means that some positive period `m`
removes the cyclic peripheral structure of `A`: the blocked tensor `A^[m]` is
represented by unit-weight sector blocks, each of which is trace-preserving, has
primitive transfer map, is tensor-irreducible, and has positive bond dimension.
The later common-refinement or Wielandt/injectivity blocking length is deliberately
not part of this predicate. -/
def HasPrimitiveIrreducibleCyclicSectors {α : Type*} [Fintype α] {D : ℕ}
    (A : MPTensor α (Fin D)) : Prop :=
  ∃ (m : ℕ), 0 < m ∧
  ∃ (dim : Fin m → ℕ) (blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k))),
    (∀ k, ∑ i : (Fin m → α), (blocks k i)ᴴ * blocks k i = 1) ∧
    SameMPV (Kraus.block A m)
      (toTensorFromBlocks (α := (Fin m → α)) (μ := fun _ : Fin m => (1 : ℂ)) blocks) ∧
    (∀ k, _root_.IsPrimitive
      (Kraus.mapLM (ι := (Fin m → α)) (n := Fin (dim k)) (blocks k))) ∧
    (∀ k, Kraus.IsIrreducibleFamily (blocks k)) ∧
    (∀ k, 0 < dim k)

/-- A finite family of nonzero-weight blocks with per-block primitive irreducible cyclic sectors
admits a prescribed common physical blocking length, provided that the prescribed
length is a positive multiple of every period-removal length.

This variant is used for two-sided constructions: one first chooses a common
multiple of the period-removal lengths on both sides, then builds each one-sided
cyclic sector family at that same physical length. -/
theorem exists_commonBlockedCyclicSectorFamily_of_commonMultiple
    {α : Type*} [Fintype α] {r : ℕ} {dim : Fin r → ℕ}
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hcyc : ∀ k, HasPrimitiveIrreducibleCyclicSectors (blocks k))
    (p : ℕ) (hp : 0 < p)
    (hperiod_dvd : ∀ k, (hcyc k).choose ∣ p) :
    Nonempty { F : CommonBlockedCyclicSectorFamily blocks // F.p = p } := by
  have h k := (hcyc k).choose_spec.2.choose_spec.choose_spec
  exact ⟨⟨{
    p := p
    p_pos := hp
    period := fun k => (hcyc k).choose
    period_pos := fun k => (hcyc k).choose_spec.1
    extra := fun k => (hperiod_dvd k).choose
    extra_pos := fun k => Nat.pos_of_mul_pos_left ((hperiod_dvd k).choose_spec ▸ hp)
    p_eq_period_mul_extra := fun k => (hperiod_dvd k).choose_spec
    sectorDim := fun k => (hcyc k).choose_spec.2.choose
    sectorBlocks := fun k => (hcyc k).choose_spec.2.choose_spec.choose
    sector_tp := fun k => (h k).1
    sector_same := fun k => (h k).2.1
    sector_primitive := fun k => (h k).2.2.1
    sector_irreducible := fun k => (h k).2.2.2.1
    sector_dim_pos := fun k => (h k).2.2.2.2 }, rfl⟩⟩

/-- A finite family of nonzero-weight blocks with per-block primitive irreducible cyclic sectors
admits one common physical blocking length for all those sectors.

This theorem chooses the least common multiple of the per-block period-removal
lengths.  Each cyclic sector is then blocked by the corresponding quotient,
identified with the common physical alphabet, and collected into one finite
flattened family.  Trace preservation, primitive transfer maps, tensor
irreducibility, positive bond dimensions, nonzero unit weights, and the per-block
iterated-blocking MPV compatibility conditions are all retained. -/
theorem exists_commonBlockedCyclicSectorFamily_of_hasPrimitiveIrreducibleCyclicSectors
    {α : Type*} [Fintype α] {r : ℕ} {dim : Fin r → ℕ}
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hcyc : ∀ k, HasPrimitiveIrreducibleCyclicSectors (blocks k)) :
    Nonempty (CommonBlockedCyclicSectorFamily blocks) := by
  obtain ⟨F, -⟩ := exists_commonBlockedCyclicSectorFamily_of_commonMultiple blocks hcyc _
    (lcmPeriod_pos fun k => (hcyc k).choose_spec.1) (dvd_lcmPeriod _)
  exact ⟨F⟩

end CommonBlockedConstruction

end CommonBlockedCyclicSectorConstruction

section CommonSectorData

/-!
## Common-sector witnesses for the after-blocking reduction

This file collects the common-sector continuation of the structural
canonical-form reduction following arXiv:1606.00608. Starting from the
nonzero irreducible decomposition and its trace-preserving gauge, it records the per-block
weights, blocks, and positive-length agreements of the nonzero part, chooses
common blocking lengths, and states the relabeled common-sector families needed
to compare the resulting sector families.

### Main statements

* `afterBlocking_perBlockCyclicData_of_sameMPV₂Pos` — per-block weights, blocks,
  cyclic-sector decompositions, and positive-length nonzero-sector identities.
* `afterBlocking_commonLengthCommonSectorData_of_sameMPV₂Pos` — a two-sided
  common blocking length with common-sector families.

### References

* [Cirac–Pérez-García–Schuch–Verstraete, arXiv:1606.00608, Section 2.3 + Appendix A]
* [Cirac–Pérez-García–Schuch–Verstraete, arXiv:2011.12127, Section IV]

### Tags

matrix product states, canonical form, common sectors, blocking
-/

variable {α : Type*} [Fintype α] {D : ℕ}

section FundamentalTheoremAfterBlocking

/-- **Per-block cyclic-sector decomposition after removing zero blocks.**

This is the faithful predecessor to the common nonzero-sector statement. From
`SameMPV₂Pos A B`, it discards the all-zero blocks at positive lengths and then
applies the TP gauge to obtain irreducible nonzero-weight blocks on both sides. It then removes the
period of each block separately, producing primitive irreducible cyclic sectors for every
nonzero-weight block. The tensor on each side agrees with its nonzero part at every positive
length, and the two nonzero parts agree at every positive length.

The theorem intentionally keeps the per-block period-removal lengths inside
`HasPrimitiveIrreducibleCyclicSectors`. It does not conflate those lengths with a
later common-refinement or Wielandt/injectivity blocking length; assembling the
per-block cyclic sectors at one physical blocking level is the next formal
statement in the reduction chain.

Source: Pérez-García, Verstraete, Wolf, and Cirac, Theorem `Th:TIcanonical`, proof lines
761--832, for the nonzero irreducible canonical blocks; arXiv:1606.00608, equation
`eq:II_Aiplusk1`, Section II.C, and Appendix A, for removing zero blocks and resolving periodic
blocks into cyclic sectors. The positive-length convention is recorded in
`docs/paper-gaps/cpsv16_zero_tail_length_zero_decomposition.tex`. -/
theorem afterBlocking_perBlockCyclicData_of_sameMPV₂Pos
    {α : Type*} [Fintype α] {D₁ D₂ : ℕ}
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (hSame : SameMPV₂Pos A B) :
    ∃ (rA : ℕ) (dimA : Fin rA → ℕ) (μA : Fin rA → ℂ)
      (blocksA : (k : Fin rA) → MPTensor α (Fin (dimA k))),
    ∃ (rB : ℕ) (dimB : Fin rB → ℕ) (μB : Fin rB → ℂ)
      (blocksB : (k : Fin rB) → MPTensor α (Fin (dimB k))),
      (∀ k, Kraus.IsIrreducibleFamily (blocksA k)) ∧
      (∀ k, Kraus.IsIrreducibleFamily (blocksB k)) ∧
      (∀ k, ∑ i : α, (blocksA k i)ᴴ * blocksA k i = 1) ∧
      (∀ k, ∑ i : α, (blocksB k i)ᴴ * blocksB k i = 1) ∧
      (∀ k, μA k ≠ 0) ∧
      (∀ k, μB k ≠ 0) ∧
      (∀ k, 0 < dimA k) ∧
      (∀ k, 0 < dimB k) ∧
      SameMPV₂Pos A (toTensorFromBlocks (α := α) (μ := μA) blocksA) ∧
      SameMPV₂Pos B (toTensorFromBlocks (α := α) (μ := μB) blocksB) ∧
      SameMPV₂Pos
        (toTensorFromBlocks (α := α) (μ := μA) blocksA)
        (toTensorFromBlocks (α := α) (μ := μB) blocksB) ∧
      (∀ k, HasPrimitiveIrreducibleCyclicSectors (blocksA k)) ∧
      (∀ k, HasPrimitiveIrreducibleCyclicSectors (blocksB k)) := by
  obtain ⟨rA, dimA, μA, blocksA,
      hIrrA, hTPA, hμPosA, hDimA, hAPos, _hDimBoundA⟩ :=
    exists_tp_gauge_from_arbitrary A
  obtain ⟨rB, dimB, μB, blocksB,
      hIrrB, hTPB, hμPosB, hDimB, hBPos, _hDimBoundB⟩ :=
    exists_tp_gauge_from_arbitrary B
  have hcyc {r : ℕ} {dim : Fin r → ℕ} {blocks : (k : Fin r) → MPTensor α (Fin (dim k))}
      (hIrr : ∀ k, Kraus.IsIrreducibleFamily (blocks k))
      (hTP : ∀ k, ∑ i : α, (blocks k i)ᴴ * blocks k i = 1) (hdim : ∀ k, 0 < dim k) (k : Fin r) :
      HasPrimitiveIrreducibleCyclicSectors (blocks k) := by
    have : NeZero (dim k) := ⟨(hdim k).ne'⟩
    simpa [HasPrimitiveIrreducibleCyclicSectors] using
      exists_primitive_irreducible_cyclic_sector_decomp_of_TP_of_isIrreducibleFamily
        (blocks k) (hTP k) (hIrr k)
  -- The two nonzero parts agree at positive length: chain through the common MPV family.
  exact ⟨rA, dimA, μA, blocksA, rB, dimB, μB, blocksB, hIrrA, hIrrB, hTPA, hTPB,
    fun k => (hμPosA k).ne', fun k => (hμPosB k).ne', hDimA, hDimB, hAPos, hBPos,
    (hAPos.symm.trans hSame).trans hBPos, hcyc hIrrA hTPA hDimA, hcyc hIrrB hTPB hDimB⟩

/-- **Two-sided common-length relabeled cyclic-sector theorem.**

Starting from `SameMPV₂Pos A B`, this theorem chooses one positive physical blocking
length for both sides.  At that common length it gives, for each side, the
positive-length equality between the blocked tensor and its weighted nonzero part,
the positive-length equality of the two nonzero parts, the relabeled
cyclic-sector families produced by `CommonBlockedCyclicSectorFamily`, and the
structural hypotheses for their flattened sector blocks. -/
theorem afterBlocking_commonLengthCommonSectorData_of_sameMPV₂Pos
    {α : Type*} [Fintype α] {D₁ D₂ : ℕ}
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (hSame : SameMPV₂Pos A B) :
    ∃ (p : ℕ), 0 < p ∧
    ∃ (rA : ℕ) (dimA : Fin rA → ℕ) (μA : Fin rA → ℂ)
      (blocksA : (k : Fin rA) → MPTensor α (Fin (dimA k))),
    ∃ (rB : ℕ) (dimB : Fin rB → ℕ) (μB : Fin rB → ℂ)
      (blocksB : (k : Fin rB) → MPTensor α (Fin (dimB k))),
    ∃ (familyA : CommonBlockedCyclicSectorFamily blocksA),
    ∃ (familyB : CommonBlockedCyclicSectorFamily blocksB),
      familyA.p = p ∧
      familyB.p = p ∧
      SameMPV₂Pos
        (Kraus.block A p)
        (toTensorFromBlocks (α := (Fin p → α))
          (fun k => (μA k) ^ p)
          (fun k => Kraus.block (blocksA k) p)) ∧
      SameMPV₂Pos
        (Kraus.block B p)
        (toTensorFromBlocks (α := (Fin p → α))
          (fun k => (μB k) ^ p)
          (fun k => Kraus.block (blocksB k) p)) ∧
      SameMPV₂Pos
        (toTensorFromBlocks (α := (Fin p → α))
          (fun k => (μA k) ^ p)
          (fun k => Kraus.block (blocksA k) p))
        (toTensorFromBlocks (α := (Fin p → α))
          (fun k => (μB k) ^ p)
          (fun k => Kraus.block (blocksB k) p)) ∧
      (∀ x, familyA.commonFlatWeight μA x ≠ 0) ∧
      (∀ x, familyB.commonFlatWeight μB x ≠ 0) ∧
      (∀ x, ∑ i : (Fin familyA.p → α),
        (familyA.commonFlatBlocks x i)ᴴ * familyA.commonFlatBlocks x i = 1) ∧
      (∀ x, ∑ i : (Fin familyB.p → α),
        (familyB.commonFlatBlocks x i)ᴴ * familyB.commonFlatBlocks x i = 1) ∧
      (∀ x, _root_.IsPrimitive
        (Kraus.mapLM (ι := (Fin familyA.p → α))
          (n := Fin (familyA.commonFlatDim x))
          (familyA.commonFlatBlocks x))) ∧
      (∀ x, _root_.IsPrimitive
        (Kraus.mapLM (ι := (Fin familyB.p → α))
          (n := Fin (familyB.commonFlatDim x))
          (familyB.commonFlatBlocks x))) ∧
      (∀ x, Kraus.IsIrreducibleFamily (familyA.commonFlatBlocks x)) ∧
      (∀ x, Kraus.IsIrreducibleFamily (familyB.commonFlatBlocks x)) ∧
      (∀ x, 0 < familyA.commonFlatDim x) ∧
      (∀ x, 0 < familyB.commonFlatDim x) := by
  obtain ⟨rA, dimA, μA, blocksA,
      rB, dimB, μB, blocksB,
      _hIrrA, _hIrrB, _hTPA, _hTPB, hμA, hμB, _hDimA, _hDimB,
      hAPos, hBPos, hPos, hCycA, hCycB⟩ :=
    afterBlocking_perBlockCyclicData_of_sameMPV₂Pos A B hSame
  let pA := lcmPeriod fun k => (hCycA k).choose
  let pB := lcmPeriod fun k => (hCycB k).choose
  have hp : 0 < pA.lcm pB := Nat.lcm_pos (lcmPeriod_pos fun k => (hCycA k).choose_spec.1)
    (lcmPeriod_pos fun k => (hCycB k).choose_spec.1)
  obtain ⟨⟨familyA, hFamilyA⟩⟩ :=
    exists_commonBlockedCyclicSectorFamily_of_commonMultiple blocksA hCycA _ hp
      fun k => (dvd_lcmPeriod _ k).trans (Nat.dvd_lcm_left pA pB)
  obtain ⟨⟨familyB, hFamilyB⟩⟩ :=
    exists_commonBlockedCyclicSectorFamily_of_commonMultiple blocksB hCycB _ hp
      fun k => (dvd_lcmPeriod _ k).trans (Nat.dvd_lcm_right pA pB)
  exact ⟨_, hp, rA, dimA, μA, blocksA, rB, dimB, μB, blocksB, familyA, familyB,
    hFamilyA, hFamilyB,
    sameMPV₂Pos_block_toTensorFromBlocks A μA blocksA hAPos _ hp,
    sameMPV₂Pos_block_toTensorFromBlocks B μB blocksB hBPos _ hp,
    sameMPV₂Pos_toTensorFromBlocks_blockPower μA blocksA μB blocksB hPos _ hp,
    fun _ => pow_ne_zero _ (hμA _), fun _ => pow_ne_zero _ (hμB _),
    fun _ => (familyA.derived_properties _ _).1, fun _ => (familyB.derived_properties _ _).1,
    fun _ => (familyA.derived_properties _ _).2.1, fun _ => (familyB.derived_properties _ _).2.1,
    fun _ => (familyA.derived_properties _ _).2.2.1,
    fun _ => (familyB.derived_properties _ _).2.2.1,
    fun _ => (familyA.derived_properties _ _).2.2.2,
    fun _ => (familyB.derived_properties _ _).2.2.2⟩

/-!
### The full Fundamental Theorem of arXiv:1606.00608

The blocked-word relabeling and the common primitive irreducible nonzero-block
decompositions above are the structural reduction. The comparison of two arbitrary
tensors `A, B` with `SameMPV₂Pos A B` by bases of normal tensors, including the block
injectivity, the sector matching and the global gauge, is
`fundamentalTheorem_equal_afterBlocking` in
`TNLean.MPS.FundamentalTheorem.Sectors.AfterBlocking`.
-/

end FundamentalTheoremAfterBlocking

end CommonSectorData

section CommonSectorTransport

/-!
## Common-sector transport after canonical-form blocking

This module contains the common-sector transport theorem used after the structural
canonical-form reduction has produced common cyclic-sector families.

### Main statements

* `unconditional_commonPrimitiveIrreducibleBlocks` turns the structural common-sector
  families into common primitive irreducible block decompositions.

### References

* [Cirac–Pérez-García–Schuch–Verstraete, arXiv:1606.00608, Section 2.3 + Appendix A]
* [Cirac–Pérez-García–Schuch–Verstraete, arXiv:2011.12127, Section IV]

### Tags

matrix product states, canonical form, common sectors
-/

/-- **Unconditional common primitive irreducible block decompositions.**

Two tensors with the same MPV family at every positive length have one common positive blocking
length
whose nonzero parts are weighted families of trace-preserving, primitive,
tensor-irreducible blocks with positive bond dimensions and nonzero weights. At
every positive length each blocked tensor equals its nonzero part, and the two
nonzero parts equal each other. All-zero blocks are omitted because they vanish
at every positive length.

The proof uses the family-level common-alphabet nonzero-part identity directly,
rather than passing through a separate relabeling hypothesis.

Source: arXiv:1606.00608, Appendix A and Section II.C, where the nonnormal
canonical-form reduction is blocked to primitive sector families before the
multi-block comparison. -/
theorem unconditional_commonPrimitiveIrreducibleBlocks
    {α : Type*} [Fintype α] {D₁ D₂ : ℕ}
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (hSame : SameMPV₂Pos A B) :
    ∃ p : ℕ, 0 < p ∧
    ∃ (rA : ℕ) (dimA : Fin rA → ℕ) (μA : Fin rA → ℂ)
      (blocksA : (x : Fin rA) → MPTensor (Fin p → α) (Fin (dimA x))),
    ∃ (rB : ℕ) (dimB : Fin rB → ℕ) (μB : Fin rB → ℂ)
      (blocksB : (x : Fin rB) → MPTensor (Fin p → α) (Fin (dimB x))),
      SameMPV₂Pos (Kraus.block A p)
        (toTensorFromBlocks (α := (Fin p → α)) (μ := μA) blocksA) ∧
      SameMPV₂Pos (Kraus.block B p)
        (toTensorFromBlocks (α := (Fin p → α)) (μ := μB) blocksB) ∧
      SameMPV₂Pos
        (toTensorFromBlocks (α := (Fin p → α)) (μ := μA) blocksA)
        (toTensorFromBlocks (α := (Fin p → α)) (μ := μB) blocksB) ∧
      (∀ x, μA x ≠ 0) ∧
      (∀ x, μB x ≠ 0) ∧
      (∀ x, ∑ i : (Fin p → α), (blocksA x i)ᴴ * blocksA x i = 1) ∧
      (∀ x, ∑ i : (Fin p → α), (blocksB x i)ᴴ * blocksB x i = 1) ∧
      (∀ x, _root_.IsPrimitive
        (Kraus.mapLM (ι := (Fin p → α)) (n := Fin (dimA x)) (blocksA x))) ∧
      (∀ x, _root_.IsPrimitive
        (Kraus.mapLM (ι := (Fin p → α)) (n := Fin (dimB x)) (blocksB x))) ∧
      (∀ x, Kraus.IsIrreducibleFamily (blocksA x)) ∧
      (∀ x, Kraus.IsIrreducibleFamily (blocksB x)) ∧
      (∀ x, 0 < dimA x) ∧
      (∀ x, 0 < dimB x) := by
  obtain ⟨p, hp, rA₀, dimA₀, μA₀, blocksA₀,
      rB₀, dimB₀, μB₀, blocksB₀, familyA, familyB,
      hFamilyA, hFamilyB, hAPosCanon, hBPosCanon, hPosCanon,
      hμA, hμB, -⟩ :=
    afterBlocking_commonLengthCommonSectorData_of_sameMPV₂Pos A B hSame
  -- At the common length each flattened family is a family on the common blocked alphabet.
  have side {r : ℕ} {dim : Fin r → ℕ} {blocks : (k : Fin r) → MPTensor α (Fin (dim k))}
      (F : CommonBlockedCyclicSectorFamily blocks) (hF : F.p = p) (μ : Fin r → ℂ)
      (hμ : ∀ x, F.commonFlatWeight μ x ≠ 0) :
      ∃ (r' : ℕ) (dim' : Fin r' → ℕ) (μ' : Fin r' → ℂ)
        (blocks' : (x : Fin r') → MPTensor (Fin p → α) (Fin (dim' x))),
        SameMPV (toTensorFromBlocks (fun k => μ k ^ p) fun k => Kraus.block (blocks k) p)
          (toTensorFromBlocks μ' blocks') ∧
        (∀ x, μ' x ≠ 0) ∧ (∀ x, ∑ i, (blocks' x i)ᴴ * blocks' x i = 1) ∧
        (∀ x, _root_.IsPrimitive (Kraus.mapLM (blocks' x))) ∧
        (∀ x, Kraus.IsIrreducibleFamily (blocks' x)) ∧ ∀ x, 0 < dim' x := by
    subst hF
    exact ⟨_, _, F.commonFlatWeight μ, F.commonFlatBlocks, F.reindexed_nonzero_part μ, hμ,
      fun _ => (F.derived_properties _ _).1, fun _ => (F.derived_properties _ _).2.1,
      fun _ => (F.derived_properties _ _).2.2.1, fun _ => (F.derived_properties _ _).2.2.2⟩
  obtain ⟨rA, dimA, μA, blocksA, hA, hA'⟩ := side familyA hFamilyA μA₀ hμA
  obtain ⟨rB, dimB, μB, blocksB, hB, hB'⟩ := side familyB hFamilyB μB₀ hμB
  exact ⟨p, hp, rA, dimA, μA, blocksA, rB, dimB, μB, blocksB,
    fun N hN σ => (hAPosCanon N hN σ).trans (hA N σ),
    fun N hN σ => (hBPosCanon N hN σ).trans (hB N σ),
    fun N hN σ => ((hA N σ).symm.trans (hPosCanon N hN σ)).trans (hB N σ),
    hA'.1, hB'.1, hA'.2.1, hB'.2.1, hA'.2.2.1, hB'.2.2.1, hA'.2.2.2.1, hB'.2.2.2.1,
    hA'.2.2.2.2, hB'.2.2.2.2⟩

end CommonSectorTransport

end MPSTensor
