/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Periodic.RepeatedBlocks
public import TNLean.MPS.CanonicalForm.BNT.PhaseCover
import TNLean.MPS.Transfer.Irreducible.UnitaryGauge
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import QICLean.Analysis.Order.ComplexPhasePositivity

/-!
# Periodic blocks in matrix-product-vector phase classes

The proportional fundamental theorem identifies periodic blocks in the same
matrix-product-vector phase class. The existing finite class enumeration thus
retains each original block with its bond dimension, period, unit phase, and
unitary similarity to its representative when the blocks are left-canonical.
These are the blockwise data for the grouping in arXiv:1708.00029,
`def:repeated` and `eq:bdnr`, lines 276–305.
-/

@[expose] public section

open MPTensor

open scoped BigOperators Matrix

namespace MPSTensor

/-- Proportional periodic blocks are repeated, without requiring a prescribed
power law for the proportionality scalars. This is the one-block case of
arXiv:1708.00029, `thm:bd`, lines 613–623: otherwise the vectors of the two blocks would be
linearly independent at all large common multiples of the two periods. -/
theorem hetRepeatedBlocks_of_nonzeroProportionalMPV₂ {α : Type*} [Fintype α] {D E m n : ℕ}
    {A : MPTensor α (Fin D)} {B : MPTensor α (Fin E)}
    (hA : IsSpectrallyPeriodic m A) (hB : IsSpectrallyPeriodic n B)
    (hProp : NonzeroProportionalMPV₂ A B) : HetRepeatedBlocks A B := by
  by_contra h
  let C : (b : Bool) → MPTensor α (Fin (cond b D E)) := Bool.rec B A
  obtain ⟨N₀, hN₀⟩ := exists_forall_coeff_eq_zero_of_isSpectrallyPeriodic C
    (period := fun b => cond b m n) (Bool.rec hB hA)
    (Bool.rec (Bool.rec (absurd rfl) fun _ h' => h h'.symm) (Bool.rec (fun _ => h) (absurd rfl)))
  have hmn := Nat.mul_pos hA.period_pos hB.period_pos
  obtain ⟨c, -, hc⟩ := hProp (m * n * (N₀ + 1)) (Nat.mul_pos hmn N₀.succ_pos)
  refine one_ne_zero (hN₀ (m * n * (N₀ + 1)) ?_ (fun b => cond b 1 (-c)) (fun σ => ?_) true
    ((dvd_mul_right m n).mul_right _))
  · exact (Nat.le_succ N₀).trans (Nat.le_mul_of_pos_left _ hmn)
  · simp [C, hc σ, -mpv_eq]

/-- Periodic blocks in one matrix-product-vector phase class are repeated.
Source: arXiv:1708.00029, `thm:bd`, lines 613–623. -/
theorem MPVBlockPhaseEquiv.hetRepeatedBlocks_of_isSpectrallyPeriodic {α : Type*} [Fintype α]
    {D E m n : ℕ}
    {A : MPTensor α (Fin D)} {B : MPTensor α (Fin E)}
    (hA : IsSpectrallyPeriodic m A) (hB : IsSpectrallyPeriodic n B)
    (h : MPVBlockPhaseEquiv A B) : HetRepeatedBlocks A B := by
  obtain ⟨ζ, hζ, he⟩ := h
  exact (hetRepeatedBlocks_of_nonzeroProportionalMPV₂ hB hA (fun N hN ↦
    ⟨ζ ^ N, pow_ne_zero N hζ, he N hN⟩)).symm

/-- Repeated left-canonical periodic blocks are related by a unit phase and a unitary similarity.
Source: arXiv:1708.00029, the paragraph after `thm:bd`, line 625. -/
theorem HetRepeatedBlocks.exists_unitaryScalarGaugeEquiv {α : Type*} [Fintype α] {D E m n : ℕ}
    {A : MPTensor α (Fin D)} {B : MPTensor α (Fin E)}
    (h : HetRepeatedBlocks A B) (hA : IsPeriodic m A) (hB : IsPeriodic n B) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ UnitaryScalarGaugeEquiv ξ A B := by
  obtain ⟨rfl, hrep⟩ := h
  obtain ⟨X, ξ, hξ, hrel⟩ := hrep.symm.exists_norm_eq_one
  have : NeZero D := ⟨hA.bondDim_ne_zero⟩
  obtain ⟨U, _, hU⟩ :=
    exists_unitaryConj_of_gaugePhase_data_of_leftCanonical_irreducible X ξ
      (Complex.ne_zero_of_norm_eq_one hξ) hrel hB.leftCanonical hA.leftCanonical
      hB.irreducible hA.irreducible
  exact ⟨ξ, hξ, U, Matrix.mem_unitaryGroup_iff.1 U.property,
    Matrix.mem_unitaryGroup_iff'.1 U.property, hU⟩

/-- Representatives of different matrix-product-vector phase classes are not
repeated blocks, as required by arXiv:1708.00029, `eq:bdnr`, lines 286–305. -/
theorem MPVPhaseClassData.not_hetRepeatedBlocks {α : Type*} [Finite α] {r : ℕ} {dim : Fin r → ℕ}
    {blocks : (k : Fin r) → MPTensor α (Fin (dim k))} (classes : MPVPhaseClassData blocks)
    (i j : Fin classes.g) (hij : i ≠ j) :
    ¬ HetRepeatedBlocks (blocks (classes.repr i)) (blocks (classes.repr j)) := by
  have : Fintype α := Fintype.ofFinite α
  rintro ⟨hd, hrep⟩
  exact classes.blocks_not_equiv i j hij hd hrep.toGaugePhaseEquiv

/-- Every enumerated periodic block has the period of its representative and is a unit phase times a
unitary conjugate of it. The original block remains identified by `classes.enum j q`.
Source: arXiv:1708.00029, `eq:bdnr`, lines 286–305, and line 625. -/
theorem MPVPhaseClassData.periodic_unitary_match {α : Type*} [Fintype α] {r : ℕ} {dim : Fin r → ℕ}
    {blocks : (k : Fin r) → MPTensor α (Fin (dim k))} (classes : MPVPhaseClassData blocks)
    {period : Fin r → ℕ} (hper : ∀ k, IsPeriodic (period k) (blocks k))
    (j : Fin classes.g) (q : Fin (classes.copies j)) :
    period (classes.enum j q) = period (classes.repr j) ∧
      ∃ ξ : ℂ, ‖ξ‖ = 1 ∧
        UnitaryScalarGaugeEquiv ξ (blocks (classes.enum j q)) (blocks (classes.repr j)) := by
  have hrep := (MPVBlockPhaseEquiv.hetRepeatedBlocks_of_isSpectrallyPeriodic
    (hper _).isSpectrallyPeriodic (hper _).isSpectrallyPeriodic (classes.enum_phase j q)).symm
  exact ⟨(hper _).isSpectrallyPeriodic.period_eq_of_hetRepeatedBlocks
    (hper _).isSpectrallyPeriodic hrep, hrep.exists_unitaryScalarGaugeEquiv (hper _) (hper _)⟩

end MPSTensor
