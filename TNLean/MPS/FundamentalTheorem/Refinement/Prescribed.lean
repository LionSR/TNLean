/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausRank
public import TNLean.MPS.FundamentalTheorem.Refinement.Defs
import TNLean.MPS.FundamentalTheorem.Refinement.RefinableOfDivisible
import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import QICLean.Channel.KrausMap.KrausFreedom
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Kraus.Transfer
import TNLean.MPS.Tensor.Physical.PhysicalIndexMixing
public import TNLean.MPS.Transfer.Irreducible.Periodic
public import TNLean.MPS.FundamentalTheorem.Refinement.ExactBlocking
import TNLean.MPS.FundamentalTheorem.Refinement.IsometryTensor
import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor
import TNLean.MPS.Transfer.Irreducible.CommonBlockingPeriod
import QICLean.Kraus.IrreducibleAction
import QICLean.Kraus.Wielandt.LowDim

/-!
# Refinement with a prescribed physical isometry

A positive-length family of periodic vectors may be refined using an
arbitrary bond. For a fixed isometry the same vectors can be realized by
an exact blocking on the original bond. We allow different fine and
coarse physical dimensions.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of matrix product
  states: theory and applications*, arXiv:1708.00029, Section 4.1, Eq. (13).
-/

@[expose] public section

open MPTensor Matrix

namespace MPSTensor

variable {d f D p : ℕ}

/-- The given isometry from one coarse site to \(p\) fine sites implements
refinement of all positive-length periodic vectors, with unrestricted fine bond. -/
def IsRefinementIsometry (B : MPSTensor d D) (W : Matrix (Fin p → Fin f) (Fin d) ℂ) : Prop :=
  Wᴴ * W = 1 ∧ ∃ (D' : ℕ) (A : MPSTensor f D'),
    ∀ (N : ℕ), 0 < N → ∀ τ : Fin N → Fin p → Fin f,
      coeff (Kraus.block A p) (List.ofFn τ) =
        ∑ σ : Fin N → Fin d, (∏ k, W (τ k) (σ k)) * coeff B (List.ofFn σ)

theorem isPRefinable_iff_exists_isometry (B : MPSTensor d D) :
    IsPRefinable B p ↔ ∃ W : Matrix (Fin p → Fin d) (Fin d) ℂ, IsRefinementIsometry B W :=
  ⟨fun ⟨D', A, W, hW, h⟩ ↦ ⟨W, hW, D', A, h⟩,
    fun ⟨W, hW, D', A, h⟩ ↦ ⟨D', A, W, hW, h⟩⟩

/-- Write the coefficient identity for a prescribed pair as equality of
the blocked family and the isometric image of the target. -/
theorem refinement_coeff_iff {D' : ℕ} (B : MPSTensor d D) (A : MPSTensor f D')
    (W : Matrix (Fin p → Fin f) (Fin d) ℂ) :
    (∀ (N : ℕ), 0 < N → ∀ τ : Fin N → Fin p → Fin f,
      coeff (Kraus.block A p) (List.ofFn τ) =
        ∑ σ : Fin N → Fin d, (∏ k, W (τ k) (σ k)) * coeff B (List.ofFn σ)) ↔
      SameMPV₂Pos (Kraus.block A p) (fun w ↦ ∑ j, W w j • B j) := by
  simp only [SameMPV₂Pos, mpv_eq, coeff_eq, evalWord_sum_smul_ofFn, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]

/-- A prescribed refinement can be implemented on the original bond,
preserving all fine vectors. The bond cannot be reduced further. -/
theorem exact_refinement_of_isPeriodic {D' m : ℕ} {B : MPSTensor d D}
    (hB : IsPeriodic m B) (A : MPSTensor f D') (hp : 0 < p)
    {W : Matrix (Fin p → Fin f) (Fin d) ℂ} (hW : Wᴴ * W = 1)
    (h : SameMPV₂Pos (Kraus.block A p) (fun w ↦ ∑ j, W w j • B j)) :
    D ≤ D' ∧ ∃ R : MPSTensor f D, SameMPV₂Pos A R ∧
      Kraus.block R p = fun w ↦ ∑ j, W w j • B j := by
  let C : MPTensor (Fin p → Fin f) (Fin D) := fun w ↦ ∑ j, W w j • B j
  have hC := isPeriodic_kraus_isometry B W hW hB
  have := (isIrreducibleAction_and_pos_iff_isSimpleModule C).mp
    ⟨Kraus.isIrreducibleAction_of_isIrreducibleFamily C hC.irreducible,
      Nat.pos_of_ne_zero hC.bondDim_ne_zero⟩
  exact exists_sameMPV₂Pos_block_eq A hp (B := C) inferInstance
    (fun _ ↦ Kraus.eq_zero_of_isTP_of_forall_mulVec_eq_zero C hC.leftCanonical) h

/-- For a periodic target one can keep the very same isometry and realize
its full action on the letters, on the original bond space. -/
theorem isRefinementIsometry_iff_block_eq {B : MPSTensor d D} {m : ℕ}
    (hB : IsPeriodic m B) (hp : 0 < p) (W : Matrix (Fin p → Fin f) (Fin d) ℂ) :
    IsRefinementIsometry B W ↔
      Wᴴ * W = 1 ∧ ∃ R : MPSTensor f D,
        Kraus.block R p = fun w ↦ ∑ j, W w j • B j := by
  constructor
  · rintro ⟨hW, D', A, h⟩
    obtain ⟨_, R, _, hR⟩ := exact_refinement_of_isPeriodic hB A hp hW
      ((refinement_coeff_iff B A W).mp h)
    exact ⟨hW, R, hR⟩
  · rintro ⟨hW, R, hR⟩
    exact ⟨hW, D, R, (refinement_coeff_iff B R W).mpr
      (fun N _ τ ↦ by rw [hR])⟩

/-- All refinement isometries depend only on the positive-length vectors. -/
theorem IsRefinementIsometry.of_sameMPV₂Pos {D' : ℕ} {B : MPSTensor d D}
    {C : MPSTensor d D'} {W : Matrix (Fin p → Fin f) (Fin d) ℂ}
    (hW : IsRefinementIsometry B W) (h : SameMPV₂Pos B C) :
    IsRefinementIsometry C W := by
  obtain ⟨hw, b, A, hA⟩ := hW
  refine ⟨hw, b, A, fun N hN τ ↦ (hA N hN τ).trans (Finset.sum_congr rfl fun σ _ ↦ ?_)⟩
  exact congrArg (_ * ·) (h N hN σ)

/-- The two physical dimension constraints for a periodic target.
The isometry must fit the original alphabet and its fine tensor
must fit a Kraus representation of some completely positive root. -/
theorem exists_refinementIsometry_iff_exists_cp_root {m : ℕ} {B : MPSTensor d D}
    (hB : IsPeriodic m B) (hp : 0 < p) (f : ℕ) :
    (∃ W : Matrix (Fin p → Fin f) (Fin d) ℂ, IsRefinementIsometry B W) ↔
      d ≤ f ^ p ∧ ∃ F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
        IsCPMap F ∧ F ^ p = Kraus.mapLM B ∧ Channel.choiRank F ≤ f := by
  constructor
  · rintro ⟨W, h⟩
    obtain ⟨hW, R, hR⟩ := (isRefinementIsometry_iff_block_eq hB hp W).mp h
    refine ⟨?_, Kraus.mapLM R, Kraus.isCPMap_mapLM _, ?_,
      Channel.choiRank_le_of_hasKrausCard ⟨R, fun X ↦ Kraus.transferMap_apply R X⟩⟩
    · simpa using Matrix.IsIsometry.card_le W hW
    · rw [← Kraus.transferMap_block, hR, transferMap_kraus_isometry _ _ hW]
  · rintro ⟨hd, F, hF, h, hr⟩
    obtain ⟨R, hR⟩ := exists_tensor_of_hasKrausRankLE
      ⟨_, hr, Channel.hasKrausCard_choiRank_of_cp hF⟩
    obtain ⟨W, hW, hw⟩ := kraus_rectangular_freedom' (Kraus.block R p) B
      (fun X ↦ by rw [← Kraus.transferMap_apply, ← Kraus.transferMap_apply,
        Kraus.transferMap_block, hR, h]) (by simpa using hd)
    exact ⟨W, (isRefinementIsometry_iff_block_eq hB hp W).mpr ⟨hW, R, funext hw⟩⟩

end MPSTensor
