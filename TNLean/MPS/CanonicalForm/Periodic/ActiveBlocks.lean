/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNT.Separation
public import TNLean.MPS.Transfer.Irreducible.Periodic
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.StateVectorDecomposition
import TNLean.MPS.CanonicalForm.BNT.PhaseCover
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Active blocks of a periodic state at a fixed length

Regroup a periodic decomposition by phase classes. At the specified positive length
discard classes whose scalar coefficients cancel, and those whose period does not
divide the length. The statement allows an empty sum. The coefficients
and the retained family can depend on the length.

This is the fixed-ring reduction used in the W-state argument of Pérez-García,
Verstraete, Wolf and Cirac, arXiv:quant-ph/0608197, with periodic blocks retained.
-/

@[expose] public section

noncomputable section

open MPTensor

namespace MPSTensor

private theorem mpvPhaseClassData_repr_inj {α : Type*} {r : ℕ} {dim : Fin r → ℕ}
    {blocks : (k : Fin r) → MPTensor α (Fin (dim k))}
    (C : MPVPhaseClassData blocks)
    (h0 : ∀ j, C.enum j ⟨0, C.copies_pos j⟩ = C.repr j) : Function.Injective C.repr := by
  intro j₁ j₂ h
  have heq : C.enumEquiv ⟨j₁, ⟨0, C.copies_pos j₁⟩⟩ = C.enumEquiv ⟨j₂, ⟨0, C.copies_pos j₂⟩⟩ := by
    simp only [MPVPhaseClassData.enumEquiv_apply, h0, h]
  exact congrArg Sigma.fst (C.enumEquiv.injective heq)

/-- A physical ring admits a weighted sum of pairwise inequivalent periodic blocks
of total dimension no larger than its original bond. Each retained coefficient is
nonzero and each retained period divides the ring length. -/
theorem exists_active_periodic_blocks {α : Type*} [Fintype α] {D N : ℕ}
    (A : MPTensor α (Fin D)) (hN : 0 < N) :
    ∃ (b : ℕ) (d m : Fin b → ℕ) (B : (j : Fin b) → MPTensor α (Fin (d j)))
      (coef : Fin b → ℂ), (∀ j, IsPeriodic (m j) (B j)) ∧ (∀ j, m j ∣ N) ∧
      (∀ j, coef j ≠ 0) ∧ BlocksNotGaugePhaseEquiv B ∧ (∑ j, d j) ≤ D ∧
      ∀ σ : Fin N → α, ∑ j, coef j * mpv (B j) σ = mpv A σ := by
  classical
  obtain ⟨r, dim, μ, blocks, period, hPer, _, _, hSame, hSumDim⟩ :=
    exists_periodic_blockDecomposition A
  let classes := mpvPhaseClassData blocks
  choose phase hphase_ne hphase_mpv using fun j q ↦ classes.enum_phase j q
  let rawCoef : Fin classes.g → ℂ := fun j ↦
    ∑ q : Fin (classes.copies j), (μ (classes.enum j q) * phase j q) ^ N
  have hmpv_regroup : ∀ σ : Fin N → α,
      mpv A σ = ∑ j : Fin classes.g, rawCoef j * mpv (blocks (classes.repr j)) σ := by
    intro σ
    have hsameN := hSame N hN σ
    rw [hsameN, mpv_toTensorFromBlocks_eq_sum]
    simp only [smul_eq_mul]
    rw [← classes.regroup (fun k ↦ μ k ^ N * mpv (blocks k) σ)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [rawCoef, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hphase_mpv j q N hN σ, mul_pow]
    ring
  let S : Finset (Fin classes.g) :=
    Finset.univ.filter fun j ↦ rawCoef j ≠ 0 ∧ period (classes.repr j) ∣ N
  have hmpv_S : ∀ σ : Fin N → α,
      mpv A σ = ∑ j ∈ S, rawCoef j * mpv (blocks (classes.repr j)) σ := by
    intro σ
    rw [hmpv_regroup σ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : rawCoef j ≠ 0 ∧ period (classes.repr j) ∣ N
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : rawCoef j = 0
      · simp [h2]
      · have hndvd : ¬ period (classes.repr j) ∣ N := fun hd ↦ h1 ⟨h2, hd⟩
        rw [pgvwc07_stateVector_eq_zero_of_not_dvd (blocks (classes.repr j))
          (hPer (classes.repr j)) hndvd σ, mul_zero]
  let b := Fintype.card S
  let eS : Fin b ≃ S := (Fintype.equivFin S).symm
  let idx : Fin b → Fin r := fun j ↦ classes.repr (eS j).val
  let d : Fin b → ℕ := fun j ↦ dim (idx j)
  let m : Fin b → ℕ := fun j ↦ period (idx j)
  let B : (j : Fin b) → MPTensor α (Fin (d j)) := fun j ↦ blocks (idx j)
  let coef : Fin b → ℂ := fun j ↦ rawCoef (eS j).val
  have hcoef_ne : ∀ j : Fin b, coef j ≠ 0 :=
    fun j ↦ (Finset.mem_filter.mp (eS j).property).right.left
  have hm_dvd : ∀ j : Fin b, m j ∣ N :=
    fun j ↦ (Finset.mem_filter.mp (eS j).property).right.right
  have hPerB : ∀ j : Fin b, IsPeriodic (m j) (B j) := fun j ↦ hPer (idx j)
  have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦
    eS.injective (Subtype.ext
      (mpvPhaseClassData_repr_inj classes (mpvPhaseClassData_enum_zero_eq_repr blocks) h))
  have hSum_d : ∑ j : Fin b, d j ≤ D := by
    have h1 : ∑ j : Fin b, dim (idx j) ≤ ∑ k : Fin r, dim k := by
      have hmap : ∑ j : Fin b, dim (idx j) = ∑ k ∈ Finset.univ.image idx, dim k :=
        (Finset.sum_image fun x _ y _ hxy ↦ hidx_inj hxy).symm
      rw [hmap]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    exact h1.trans hSumDim
  have hDistinct : BlocksNotGaugePhaseEquiv B := fun j₁ j₂ hne hdim hGP ↦
    classes.blocks_not_equiv (eS j₁).val (eS j₂).val
      (fun heq ↦ hne (eS.injective (Subtype.ext heq))) hdim hGP
  refine ⟨b, d, m, B, coef, hPerB, hm_dvd, hcoef_ne, hDistinct, hSum_d, ?_⟩
  intro σ
  rw [hmpv_S σ, ← Finset.sum_coe_sort S]
  exact eS.sum_comp (fun x : S ↦ rawCoef x.val * mpv (blocks (classes.repr x.val)) σ)

variable {α : Type*} {N D b : ℕ}

/-- Minimal bond among all homogeneous periodic representations on this one ring.
This convention permits the zero-dimensional representation of the zero state. -/
def IsBondMinimalAt (A : MPTensor α (Fin D)) (N : ℕ) : Prop :=
  ∀ {E : ℕ} (B : MPTensor α (Fin E)), (∀ σ : Fin N → α, mpv B σ = mpv A σ) → D ≤ E

/-- Every represented ring admits a representation with the smallest possible bond. -/
theorem exists_bondMinimalAt (A : MPTensor α (Fin D)) (N : ℕ) :
    ∃ (E : ℕ) (B : MPTensor α (Fin E)), E ≤ D ∧ IsBondMinimalAt B N ∧
      ∀ σ : Fin N → α, mpv B σ = mpv A σ := by
  let S := {E : ℕ | ∃ B : MPTensor α (Fin E), ∀ σ : Fin N → α, mpv B σ = mpv A σ}
  have h : D ∈ S := ⟨A, fun _ ↦ rfl⟩
  obtain ⟨B, hB⟩ := Nat.sInf_mem (show S.Nonempty from ⟨D, h⟩)
  refine ⟨_, B, Nat.sInf_le h, ?_, hB⟩
  exact fun C hC ↦ Nat.sInf_le (show _ ∈ S from ⟨C, fun σ ↦ (hC σ).trans (hB σ)⟩)

/-- At a positive length arbitrary scalar coefficients can be absorbed into the
letters, at a total cost equal to the sum of the individual bond dimensions. -/
theorem exists_mpv_eq_weighted_sum {dim : Fin b → ℕ} (hN : 0 < N)
    (B : (j : Fin b) → MPTensor α (Fin (dim j))) (c : Fin b → ℂ) :
    ∃ T : MPTensor α (Fin (∑ j, dim j)), ∀ σ : Fin N → α,
      mpv T σ = ∑ j, c j * mpv (B j) σ := by
  choose μ hμ using fun j ↦ IsAlgClosed.exists_pow_nat_eq (c j) hN
  refine ⟨toTensorFromBlocks μ B, fun σ ↦ ?_⟩
  rw [mpv_toTensorFromBlocks_eq_sum]
  simp only [hμ, smul_eq_mul]

/-- In a minimum-dimensional representation the active blocks exhaust the bond. -/
theorem IsBondMinimalAt.exists_active_periodic_blocks [Fintype α] {A : MPTensor α (Fin D)}
    (hA : IsBondMinimalAt A N) (hN : 0 < N) :
    ∃ (b : ℕ) (d m : Fin b → ℕ) (B : (j : Fin b) → MPTensor α (Fin (d j)))
      (coef : Fin b → ℂ), (∀ j, IsPeriodic (m j) (B j)) ∧ (∀ j, m j ∣ N) ∧
      (∀ j, coef j ≠ 0) ∧ BlocksNotGaugePhaseEquiv B ∧ (∑ j, d j) = D ∧
      ∀ σ : Fin N → α, ∑ j, coef j * mpv (B j) σ = mpv A σ := by
  obtain ⟨b, d, m, B, c, hp, hdvd, hc, hne, hle, he⟩ :=
    MPSTensor.exists_active_periodic_blocks A hN
  obtain ⟨T, hT⟩ := exists_mpv_eq_weighted_sum hN B c
  exact ⟨b, d, m, B, c, hp, hdvd, hc, hne,
    le_antisymm hle (hA T fun σ ↦ (hT σ).trans (he σ)), he⟩

end MPSTensor
