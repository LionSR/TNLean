/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.BNTPresentation.LeftCanonical
import TNLean.MPS.CanonicalForm.BNTPresentation.SingleSector

/-!
# Concrete tensors and BNT canonical forms

The scalar unit tensor below is an elementary example used by several MPS
constructions. The remaining examples present one-sector BNT canonical forms
built from a normal block `C`. The single-copy construction is provided by
`singleSectorDecomposition`; the remaining examples illustrate nontrivial copy
weights.

* A single normal block `C`, with coefficient `1`.
* The sign-flip GHZ pair `C ⊕ (-C)`, with length-`N` coefficient
  `1 + (-1)^N`.
* The phase pair `C ⊕ e^{iθ}C`, with coefficient `1 + e^{iNθ}`.
* The unequal-modulus pair `C ⊕ (1/2)C`, with coefficient `1 + (1/2)^N`.

The sign-flip and phase pairs have weights of equal modulus.  The final pair
has weights of different moduli, so it is a presentation without satisfying the
equal-modulus condition (`HasEqualModulusWeightLayer`).
-/

open MPTensor

open scoped Matrix BigOperators
open Filter Topology

namespace MPSTensor

/-! ## Elementary tensors -/

/-- The bond-dimension-one tensor every letter of which is the matrix `1`. -/
def scalarUnitTensor {α : Type*} : MPTensor α (Fin 1) := fun _ => 1

/-- Every word of the scalar unit tensor evaluates to the identity matrix. -/
@[simp] theorem scalarUnitTensor_evalWord {α : Type*} (w : List α) :
    Kraus.evalWord scalarUnitTensor w = 1 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
      rw [Kraus.evalWord_cons, ih]
      simp [scalarUnitTensor]

private theorem scalarUnitTensor_transferMap {α : Type*} [Fintype α] [Unique α] :
    Kraus.mapLM (scalarUnitTensor : MPTensor α (Fin 1)) = LinearMap.id := by
  apply LinearMap.ext
  intro X
  ext a b
  fin_cases a
  fin_cases b
  simp [scalarUnitTensor]

/-- The one-dimensional scalar unit tensor is normal.

Source: arXiv:1606.00608, canonical-form normal-block condition, lines 233--245. -/
theorem scalarUnitTensor_isNormalTensor {α : Type*} [Fintype α] [Unique α] :
    IsNormalTensor (scalarUnitTensor : MPTensor α (Fin 1)) :=
  isNormalTensor_of_bondDim_one_of_transferMap_eq_id
    scalarUnitTensor scalarUnitTensor_transferMap

/-! ## Optional equal-modulus weight layer -/

/--
**Optional equal-modulus weight layer.**

This optional structure layers a spectral level `λ_j` and within-sector
unit-modulus phase weights `ν_{j,q}` on top of a `SectorDecomposition`,
factoring `P.weight j q = spectral_level j · phase_weight j q`.

It captures the sub-class of BNT canonical forms in which every sector's
copies share a common modulus.  It is NOT required by, nor part of, the
core BNT predicate `IsLeftCanonicalBNTPresentation` (see `SectorBNT/Basic.lean`).  The
valid CPSV BNT canonical form `C ⊕ (1/2)C` admits no such factorization.

Paper anchors:

* CPSV16 lines 217–246 — the optional global normalization
  `|μ_k| ≤ 1` with at least one of modulus 1.
* CPSV21 lines 1905–1908 — the unital gauge is optional.
-/
structure HasEqualModulusWeightLayer {d : ℕ} (P : SectorDecomposition (Fin d)) where
  /-- The spectral level `λ_j`, one complex scalar per basis block. -/
  spectral_level : Fin P.basisCount → ℂ
  /-- The spectral level is everywhere nonzero. -/
  spectral_level_ne_zero : ∀ j : Fin P.basisCount, spectral_level j ≠ 0
  /-- The spectral-level moduli are antitone in `j` (≥, not strict).  The
  non-strict form admits equal-modulus distinct basis blocks. -/
  spectral_level_antitone :
    Antitone (fun j : Fin P.basisCount => ‖spectral_level j‖)
  /-- **Dominant normalization**: the leading basis block has spectral
  norm 1 (CPSV16 lines 217–246, optional convention). -/
  spectral_level_dom_norm_one :
    ∀ h : 0 < P.basisCount, ‖spectral_level ⟨0, h⟩‖ = 1
  /-- Within-sector unit-modulus phase weights `ν_{j,q}`. -/
  phase_weight : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ
  /-- Every phase weight has unit modulus. -/
  phase_weight_norm_one : ∀ (j : Fin P.basisCount) (q : Fin (P.copies j)),
    ‖phase_weight j q‖ = 1
  /-- Factorization of raw sector weights as `μ_{j,q} = λ_j · ν_{j,q}`. -/
  weight_factor : ∀ (j : Fin P.basisCount) (q : Fin (P.copies j)),
    P.weight j q = spectral_level j * phase_weight j q

namespace SectorBNT.Examples

variable {d D : ℕ}

/-! ## Example 1 — single sector, single copy -/

/-- **Example 1**: a single BNT sector with a single copy and weight `1`. -/
noncomputable example
    (C : MPSTensor d D) [NeZero D]
    (hCIrr : Kraus.IsIrreducibleFamily C)
    (hCLeft : IsLeftCanonical C)
    (hCSelf : Tendsto (fun N : ℕ => mpvOverlap (α := Fin d) C C N) atTop (𝓝 1)) :
    IsLeftCanonicalBNTPresentation (singleSectorDecomposition C) :=
  isLeftCanonicalBNTPresentation_singleSectorDecomposition hCIrr hCLeft hCSelf

/-! ## Example 2 — `C ⊕ (-C)` -/

/-- The single-sector two-copy decomposition of `C` with raw weights
`(1, -1)`. -/
@[reducible] noncomputable def signFlipDecomp (C : MPSTensor d D) :
    SectorDecomposition (Fin d) where
  basisCount := 1
  basisDim := fun _ => D
  basis := fun _ => C
  sectors :=
    { copies := fun _ => 2
      copies_pos := fun _ => Nat.succ_pos 1
      weight := fun _ q => if q = 0 then (1 : ℂ) else -1
      weight_ne_zero := by
        intro _ q
        split_ifs with hq
        · exact one_ne_zero
        · exact neg_ne_zero.mpr one_ne_zero }

/-- **Example 2** — `C ⊕ (-C)`: a single BNT sector with two copies of
raw weights `(1, -1)`.  The sector coefficient is `1 + (-1)^N`, which is
*not* a scalar power.  This is the smallest example showing that a BNT sector
must retain the raw copy weights in its coefficient. -/
noncomputable example
    (C : MPSTensor d D) (hDpos : 0 < D)
    (hCIrr : Kraus.IsIrreducibleFamily C)
    (hCLeft : IsLeftCanonical C)
    (hCSelf : Tendsto (fun N : ℕ => mpvOverlap (α := Fin d) C C N) atTop (𝓝 1))
    (hCNonzero : ∃ N0 : ℕ, ∀ N > N0, mpvState C N ≠ 0) :
    IsLeftCanonicalBNTPresentation (signFlipDecomp C) := by
  refine IsLeftCanonicalBNTPresentation.of_irreducible_selfOverlap Nat.one_pos (fun _ => hDpos)
    (fun _ => hCIrr) (fun _ => hCLeft) (fun _ => hCSelf) ?_
  obtain ⟨N0, hN0⟩ := hCNonzero
  exact ⟨N0, fun N hN => LinearIndependent.of_subsingleton (i := (0 : Fin 1)) (hN0 N hN)⟩

/-! ## Example 3 — `C ⊕ e^{iθ} C` -/

/-- The single-sector two-copy decomposition of `C` with raw weights
`(1, e^{iθ})`, illustrating equal-modulus grouping with a non-trivial
phase. -/
@[reducible] noncomputable def phaseDecomp (C : MPSTensor d D) (θ : ℝ) :
    SectorDecomposition (Fin d) where
  basisCount := 1
  basisDim := fun _ => D
  basis := fun _ => C
  sectors :=
    { copies := fun _ => 2
      copies_pos := fun _ => Nat.succ_pos 1
      weight := fun _ q =>
        if q = 0 then (1 : ℂ) else Complex.exp (Complex.I * θ)
      weight_ne_zero := by
        intro _ q
        split_ifs with hq
        · exact one_ne_zero
        · exact Complex.exp_ne_zero _ }

/-- **Example 3** — `C ⊕ e^{iθ}C`: a single BNT sector with two copies of
raw weights `(1, e^{iθ})`.  The sector coefficient is `1 + e^{iNθ}`,
illustrating equal-modulus grouping in the CPSV16 two-layer BNT
decomposition. -/
noncomputable example
    (C : MPSTensor d D) (θ : ℝ) (hDpos : 0 < D)
    (hCIrr : Kraus.IsIrreducibleFamily C)
    (hCLeft : IsLeftCanonical C)
    (hCSelf : Tendsto (fun N : ℕ => mpvOverlap (α := Fin d) C C N) atTop (𝓝 1))
    (hCNonzero : ∃ N0 : ℕ, ∀ N > N0, mpvState C N ≠ 0) :
    IsLeftCanonicalBNTPresentation (phaseDecomp C θ) := by
  refine IsLeftCanonicalBNTPresentation.of_irreducible_selfOverlap Nat.one_pos (fun _ => hDpos)
    (fun _ => hCIrr) (fun _ => hCLeft) (fun _ => hCSelf) ?_
  obtain ⟨N0, hN0⟩ := hCNonzero
  exact ⟨N0, fun N hN => LinearIndependent.of_subsingleton (i := (0 : Fin 1)) (hN0 N hN)⟩

/-! ## Example 4 — equal-modulus weight layer on `signFlipDecomp`

This example exercises the **optional** equal-modulus layer
`HasEqualModulusWeightLayer` on top of `signFlipDecomp`, demonstrating
that the equal-modulus subclass is non-empty.

Note (audit §Q4 counter-example): replacing the weight `-1` by `1/2` in
`signFlipDecomp` would give a decomposition `C ⊕ (1/2)C` that is still a
valid `IsLeftCanonicalBNTPresentation` (a single BNT basis tensor with coefficient
`1 + (1/2)^N` and raw weights `(1, 1/2)`), but it would NOT extend to
`HasEqualModulusWeightLayer`: the two copies have unequal moduli, so no
choice of `spectral_level 0` makes both quotients unit-modulus.  The
equal-modulus layer is therefore strictly stronger than the core BNT
predicate; this is the central point of the audit. -/

/-- **Example 4** — equal-modulus weight layer on `signFlipDecomp`:
the factorization `(1, -1) = 1 · (1, -1)` with `spectral_level = 1`
and `phase_weight = (1, -1)` lifts `signFlipDecomp C` to
`HasEqualModulusWeightLayer`. -/
noncomputable example
    (C : MPSTensor d D) :
    HasEqualModulusWeightLayer (signFlipDecomp C) where
  spectral_level := fun _ => 1
  spectral_level_ne_zero := fun _ => one_ne_zero
  spectral_level_antitone := by
    intro a b _
    simp
  spectral_level_dom_norm_one := fun _ => by simp
  phase_weight := fun _ q => if q = 0 then (1 : ℂ) else -1
  phase_weight_norm_one := by
    intro _ q
    split_ifs with hq
    · simp
    · simp
  weight_factor := by
    intro _ q
    change (if q = 0 then (1 : ℂ) else -1) =
        1 * (if q = 0 then (1 : ℂ) else -1)
    rw [one_mul]

/-! ## Example 5 — `C ⊕ (1/2)C`, unequal-modulus admissibility

This example demonstrates that `IsLeftCanonicalBNTPresentation` admits decompositions
whose copies have **unequal** moduli: the construction below has one
unit-modulus copy and one `1/2`-modulus copy.  This is the
`docs/audits/2026-05-13_cpsv16_sector_bnt_phase_1_multiplicity_audit.md` §Q4
counter-example, here written as a positive example.

The decomposition does NOT admit `HasEqualModulusWeightLayer`: the
optional equal-modulus layer above would
require a single per-sector `spectral_level` with all phase weights of
unit modulus, which fails here because `|1| ≠ |1/2|`. -/

/-- The single-sector two-copy decomposition of `C` with raw weights
`(1, 1/2)`, demonstrating admissibility of unequal-modulus copies. -/
@[reducible] noncomputable def halvedDecomp (C : MPSTensor d D) :
    SectorDecomposition (Fin d) where
  basisCount := 1
  basisDim := fun _ => D
  basis := fun _ => C
  sectors :=
    { copies := fun _ => 2
      copies_pos := fun _ => Nat.succ_pos 1
      weight := fun _ q => if q = 0 then (1 : ℂ) else (1 / 2 : ℂ)
      weight_ne_zero := by
        intro _ q
        split_ifs with hq
        · exact one_ne_zero
        · norm_num }

/-- **Example 5** — `C ⊕ (1/2)C`: a single BNT sector with two copies of
raw weights `(1, 1/2)`.  The sector coefficient is `1 + (1/2)^N → 1`,
not a scalar power.  Demonstrates that `IsLeftCanonicalBNTPresentation` admits
unequal-modulus copies.

Paper anchor: CPSV16 eq. `II_ABasicTensors` and `decBSV`, lines 281--301,
with raw copy weights `μ_{j,q}`.  See also
`docs/audits/2026-05-13_cpsv16_sector_bnt_phase_1_multiplicity_audit.md` §Q4
for the original counter-example. -/
noncomputable example
    (C : MPSTensor d D) (hDpos : 0 < D)
    (hCIrr : Kraus.IsIrreducibleFamily C)
    (hCLeft : IsLeftCanonical C)
    (hCSelf : Tendsto (fun N : ℕ => mpvOverlap (α := Fin d) C C N) atTop (𝓝 1))
    (hCNonzero : ∃ N0 : ℕ, ∀ N > N0, mpvState C N ≠ 0) :
    IsLeftCanonicalBNTPresentation (halvedDecomp C) := by
  refine IsLeftCanonicalBNTPresentation.of_irreducible_selfOverlap Nat.one_pos (fun _ => hDpos)
    (fun _ => hCIrr) (fun _ => hCLeft) (fun _ => hCSelf) ?_
  obtain ⟨N0, hN0⟩ := hCNonzero
  exact ⟨N0, fun N hN => LinearIndependent.of_subsingleton (i := (0 : Fin 1)) (hN0 N hN)⟩

end SectorBNT.Examples
end MPSTensor
