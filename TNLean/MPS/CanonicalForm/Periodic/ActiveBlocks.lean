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
import TNLean.MPS.Tensor.DirectSum.BlockAssembly
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Contributing periodic blocks at a single length

At a fixed positive length, group proportional blocks and remove both cancellations
and periods that do not divide the length. Selecting actual representatives preserves
the bound on the *sum* of bond dimensions. The argument also works for other
conditions that hold on all contributing representatives.

Source context: PGVWC07, arXiv:quant-ph/0608197, Theorem 5, lines 849--880,
and the grouping of blocks at lines 1314--1330. The sum bound and the
fixed-length formulation here are project results.
-/

@[expose] public section

noncomputable section

open MPTensor

namespace MPSTensor

variable {α : Type*} {N D r : ℕ}

/-- Collect proportional blocks, keep only representatives satisfying `P` with
nonzero resulting coefficient, and control the total dimension. -/
theorem exists_subfamily_of_mpv_eq_sum {dim : Fin r → ℕ}
    (A : MPTensor α (Fin D)) (B : (j : Fin r) → MPTensor α (Fin (dim j)))
    (μ : Fin r → ℂ) (hN : 0 < N)
    (heq : ∀ σ : Fin N → α, mpv A σ = ∑ k, μ k * mpv (B k) σ)
    (P : Fin r → Prop) (hzero : ∀ k, ¬P k → ∀ σ : Fin N → α, mpv (B k) σ = 0) :
    ∃ (b : ℕ) (ι : Fin b → Fin r) (c : Fin b → ℂ), Function.Injective ι ∧
      (∑ j, dim (ι j)) ≤ ∑ k, dim k ∧ (∀ j, P (ι j)) ∧
      BlocksNotGaugePhaseEquiv (fun j ↦ B (ι j)) ∧ (∀ j, c j ≠ 0) ∧
      ∀ σ : Fin N → α, mpv A σ = ∑ j, c j * mpv (B (ι j)) σ := by
  classical
  let C := mpvPhaseClassData B
  choose ξ _ hξ using fun j q ↦ C.enum_phase j q
  let γ : Fin C.g → ℂ := fun j ↦ ∑ q, μ (C.enum j q) * ξ j q ^ N
  let T : Finset (Fin C.g) := Finset.univ.filter fun j ↦ γ j ≠ 0 ∧ P (C.repr j)
  have hsumT (σ : Fin N → α) :
      mpv A σ = ∑ j ∈ T, γ j * mpv (B (C.repr j)) σ := by
    unfold T
    rw [Finset.sum_filter_of_ne, heq, ← C.regroup (fun k ↦ μ k * mpv (B k) σ)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [γ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [hξ j q N hN σ, mul_assoc]
    · intro j _ hj
      exact ⟨left_ne_zero_of_mul hj, by_contra fun h ↦ right_ne_zero_of_mul hj (hzero _ h σ)⟩
  let e : Fin T.card ≃ T := T.equivFin.symm
  let k : Fin T.card → Fin C.g := fun j ↦ (e j).val
  have hk : Function.Injective k := Subtype.val_injective.comp e.injective
  have hkT (j) : γ (k j) ≠ 0 ∧ P (C.repr (k j)) := (Finset.mem_filter.mp (e j).property).2
  have hi : Function.Injective (C.repr ∘ k) := (mpvPhaseClassData_repr_injective B).comp hk
  refine ⟨_, C.repr ∘ k, γ ∘ k, hi, ?_, fun j ↦ (hkT j).2,
    C.blocks_not_equiv.comp hk, fun j ↦ (hkT j).1, fun σ ↦ ?_⟩
  · rw [← Finset.sum_image hi.injOn]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · rw [hsumT, ← Finset.sum_coe_sort T]
    exact (e.sum_comp (fun x : T ↦ γ x * mpv (B (C.repr x)) σ)).symm

/-- A physical ring admits a weighted sum of pairwise inequivalent periodic blocks
of total dimension no larger than its original bond. Each retained coefficient is
nonzero and each retained period divides the ring length. -/
theorem exists_active_periodic_blocks [Fintype α]
    (A : MPTensor α (Fin D)) (hN : 0 < N) :
    ∃ (b : ℕ) (d m : Fin b → ℕ) (B : (j : Fin b) → MPTensor α (Fin (d j)))
      (coef : Fin b → ℂ), (∀ j, IsPeriodic (m j) (B j)) ∧ (∀ j, m j ∣ N) ∧
      (∀ j, coef j ≠ 0) ∧ BlocksNotGaugePhaseEquiv B ∧ (∑ j, d j) ≤ D ∧
      ∀ σ : Fin N → α, ∑ j, coef j * mpv (B j) σ = mpv A σ := by
  obtain ⟨r, dim, μ, B, m, hPer, -, -, hSame, hdim⟩ := exists_periodic_blockDecomposition A
  obtain ⟨b, ι, c, -, hsum, hdvd, hsep, hc, heq⟩ :=
    exists_subfamily_of_mpv_eq_sum A B (fun j ↦ μ j ^ N) hN
      (fun σ ↦ by rw [hSame N hN σ, mpv_toTensorFromBlocks_eq_sum]; rfl)
      (fun j ↦ m j ∣ N) (fun j ↦ pgvwc07_stateVector_eq_zero_of_not_dvd _ (hPer j))
  exact ⟨b, dim ∘ ι, m ∘ ι, fun j ↦ B (ι j), c, fun j ↦ hPer _, hdvd, hc,
    hsep, hsum.trans hdim, fun σ ↦ (heq σ).symm⟩

variable {b : ℕ}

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
