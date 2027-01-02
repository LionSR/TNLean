/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNTPresentation.LeftCanonical
public import TNLean.MPS.FundamentalTheorem.Periodic.RepeatedBlocks
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
import TNLean.MPS.CanonicalForm.BNTPresentation.PreparedBlocksNormalized
import TNLean.MPS.CanonicalForm.BNTPresentation.SectorBlocking
import TNLean.MPS.FundamentalTheorem.Sectors.Presentation
import TNLean.MPS.CanonicalForm.BNTPresentation.PreparedBlocks
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.Tensor.Physical.Blocking
import TNLean.MPS.Transfer.Irreducible.CommonBlockingPeriod

/-!
# The Fundamental Theorem for arbitrary tensors, after blocking

The Fundamental Theorem of matrix product vectors for arbitrary tensors `A` and `B`: no canonical
form is assumed, and a common blocking brings both tensors into block-injective canonical form
(arXiv:1606.00608, lines 214--361 and 1135--1199; arXiv:2011.12127, Section IV, Theorem IV.4 and
Corollary IV.5, lines 1793--1906 and 2114--2124).

Every tensor has, at all positive multiples of one blocking length, a presentation by a
left-canonical basis of normal tensors whose one-site matrices span the full product algebra
(`exists_blockInjective_bnt_presentation`). Two tensors therefore have such presentations at a
common length, and the theorems for left-canonical normal tensors apply. A tensor whose vectors all
vanish is presented by the empty basis.

## Main results

* `MPSTensor.exists_blockInjective_bnt_presentation`
* `MPSTensor.fundamentalTheorem_proportional_afterBlocking`
* `MPSTensor.fundamentalTheorem_equal_afterBlocking`
-/

@[expose] public section

open MPTensor
open scoped Matrix BigOperators
open Filter

namespace MPSTensor

variable {α : Type*} [Fintype α]

/-- **Block-injective presentation of an arbitrary tensor.**

For every tensor `A` there is a length `p₀ > 0` such that, for every positive multiple `p` of
`p₀`, the blocked tensor `A^[p]` generates the vectors of a sector decomposition `P` whose one-site
matrices span the full product algebra. The basis of `P` is nonempty exactly when `A` generates a
nonzero vector at some positive length, and `P` is then a presentation by a left-canonical basis of
normal tensors.

Source: `arXiv:1606.00608`, lines 214--345 and 1135--1148; `arXiv:2011.12127`,
lines 1793--1885 and 2114--2124. -/
theorem exists_blockInjective_bnt_presentation {D : ℕ} (A : MPTensor α (Fin D)) :
    ∃ p₀ : ℕ, 0 < p₀ ∧ ∀ p : ℕ, 0 < p → p₀ ∣ p →
      ∃ P : SectorDecomposition (Fin p → α),
        SameMPV₂Pos (Kraus.block A p) P.toTensor ∧ WordTupleSpanTop P.basis 1 ∧
        (0 < P.basisCount ↔ ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0) ∧
        (0 < P.basisCount → IsLeftCanonicalBNTPresentation P) := by
  classical
  by_cases hA : ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0
  · obtain ⟨m, hm, r, dim, μ, blocks, hNormal, hLeft, -, hμ, hSame⟩ :=
      exists_prepared_BNT_blocks_afterBlocking_pos A
    have hr : 0 < r := by
      refine Nat.pos_of_ne_zero fun hr => ?_
      obtain ⟨N, hN, σ, hσ⟩ := exists_mpv_block_ne_zero A hA m
      subst hr
      exact hσ (by rw [hSame N hN σ, mpv_toTensorFromBlocks_eq_sum, Fintype.sum_empty])
    obtain ⟨P, hAP, hP⟩ : ∃ P : SectorDecomposition (Fin m → α),
        SameMPV₂Pos (Kraus.block A m) P.toTensor ∧ IsLeftCanonicalBNTPresentation P :=
      ⟨_, hSame.trans (collapsedBntSectorDecomp_sameMPV₂Pos μ blocks hμ).symm,
        isLeftCanonicalBNTPresentation_collapsedBntSectorDecomp μ blocks hNormal hLeft hμ hr⟩
    obtain ⟨L, hL, hSpan⟩ := exists_positive_wordTupleSpanTop_of_isNormal
      (fun j => (hP.basis_normal j).isNormal)
      hP.basis_dim_pos hP.toIsBNTSectorPresentation.blocks_not_gaugePhaseEquiv
    refine ⟨m * L, Nat.mul_pos hm hL, ?_⟩
    rintro p hp ⟨c, rfl⟩
    have hc : 0 < c := Nat.pos_of_mul_pos_left hp
    have hLc : 0 < c * L := Nat.mul_pos hc hL
    let e := nestedBlockEquiv α (show m * L * c = m * (c * L) by ring)
    have hPe := SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical
      (SectorDecomposition.IsLeftCanonicalBNTPresentation.block hP hLc) e
    refine ⟨(P.block (c * L)).reindexPhysical e, fun N hN σ => ?_,
      (wordTupleSpanTop_reindexPhysical_equiv e (P.block (c * L)).basis 1).2
        (wordTupleSpanTop_block_one P.basis
          (wordTupleSpanTop_of_ge _ hL hSpan (Nat.le_mul_of_pos_left L hc))),
      ⟨fun _ => hA, fun _ => hPe.basisCount_pos⟩, fun _ => hPe⟩
    rw [SectorDecomposition.reindexPhysical_toTensor, ← SectorDecomposition.block_toTensor,
      ← reindexPhysical_nestedBlockEquiv_block_block A (show m * L * c = m * (c * L) by ring),
      mpv_reindexPhysical]
    exact (sameMPV₂Pos_block _ _ hAP _ hLc N hN _).trans
      (mpv_reindexPhysical e (Kraus.block P.toTensor (c * L)) σ).symm
  · push Not at hA
    refine ⟨1, one_pos, fun p hp _ => ?_⟩
    let P : SectorDecomposition (Fin p → α) :=
      { basisCount := 0
        basisDim := fun _ => 0
        basis := fun j => j.elim0
        sectors :=
          { copies := fun _ => 0
            copies_pos := fun j => j.elim0
            weight := fun j => j.elim0
            weight_ne_zero := fun j => j.elim0 } }
    refine ⟨P, fun N hN σ => ?_, Subsingleton.elim _ _,
      ⟨fun h => absurd h (lt_irrefl 0), fun ⟨N, hN, σ, hσ⟩ => absurd (hA N hN σ) hσ⟩,
      fun h => absurd h (lt_irrefl 0)⟩
    rw [mpv_block_eq_mpv_blockConfig, hA _ (Nat.mul_pos hN hp), P.mpv_toTensor_eq_sum_coeff σ]
    exact Fintype.sum_empty _ |>.symm

/-- **Fundamental Theorem of matrix product vectors for arbitrary tensors, proportional case.**

Let `A` and `B` be arbitrary tensors whose vectors are proportional, with nonzero factors, at all
large lengths. At one common blocking length `p` they have block-injective presentations `P` and `Q`
by left-canonical bases of normal tensors, which match up to a bijection, unit phases and unitary
similarities, and the sector coefficients are proportional at all large lengths.

Source: `arXiv:1606.00608`, Theorem `thm1` and Corollary `thm:Fundamental-CFII`,
lines 214--352 and 1135--1199; `arXiv:2011.12127`, Section IV, Theorem IV.4. -/
theorem fundamentalTheorem_proportional_afterBlocking
    {D₁ D₂ : ℕ} (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (hProp : EventuallyNonzeroProportionalMPV₂ A B) :
    ∃ (p : ℕ), 0 < p ∧
    ∃ (P Q : SectorDecomposition (Fin p → α)),
      SameMPV₂Pos (Kraus.block A p) P.toTensor ∧ SameMPV₂Pos (Kraus.block B p) Q.toTensor ∧
      WordTupleSpanTop P.basis 1 ∧ WordTupleSpanTop Q.basis 1 ∧
      (0 < P.basisCount ↔ ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0) ∧
      (0 < P.basisCount → IsLeftCanonicalBNTPresentation P) ∧
      (0 < Q.basisCount → IsLeftCanonicalBNTPresentation Q) ∧
      ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount) (ζ : Fin Q.basisCount → ℂ),
        (∀ k, ‖ζ k‖ = 1) ∧
        (∀ k, UnitaryScalarGaugeEquiv (ζ k) (Q.basis k) (P.basis (β k))) ∧
        ∀ᶠ N in atTop, ∃ c : ℂ, c ≠ 0 ∧
          ∀ k, P.coeff N (β k) = c * ζ k ^ N * Q.coeff N k := by
  obtain ⟨pA, hpA, hPA⟩ := exists_blockInjective_bnt_presentation A
  obtain ⟨pB, hpB, hPB⟩ := exists_blockInjective_bnt_presentation B
  have hp : 0 < pA * pB := Nat.mul_pos hpA hpB
  obtain ⟨P, hAP, hSpanP, hPosP, hLP⟩ := hPA _ hp (Dvd.intro _ rfl)
  obtain ⟨Q, hBQ, hSpanQ, -, hLQ⟩ := hPB _ hp (Dvd.intro_left _ rfl)
  refine ⟨pA * pB, hp, P, Q, hAP, hBQ, hSpanP, hSpanQ, hPosP, hLP, hLQ,
    fundamentalTheorem_proportional_canonicalForm_unitary
      (fun j => (hLP j.pos).isPeriodic_one j) (fun k => (hLQ k.pos).isPeriodic_one k)
      (fun i => (hLP i.pos).not_hetRepeatedBlocks i) (fun i => (hLQ i.pos).not_hetRepeatedBlocks i)
      ?_⟩
  filter_upwards [hProp.block _ hp, eventually_gt_atTop 0] with N ⟨c, hc, hEq⟩ hN
  exact ⟨c, hc, fun σ => by rw [← hAP N hN σ, ← hBQ N hN σ]; exact hEq σ⟩

/-- **Fundamental Theorem of matrix product vectors for arbitrary tensors, equal case.**

Let `A` and `B` be arbitrary tensors with the same vectors at every positive length. At one common
blocking length `p` they have block-injective presentations `P` and `Q` by left-canonical bases of
normal tensors, which match up to a bijection, unit phases and unitary similarities; the copies
match with the inverse phases in their weights, and one unitary similarity relates the assembled
tensors.

Source: `arXiv:1606.00608`, Corollary `II_cor2` and Corollary `thm:Fundamental-CFII`,
lines 214--361 and 1135--1199; `arXiv:2011.12127`, Section IV, Corollary IV.5. -/
theorem fundamentalTheorem_equal_afterBlocking
    {D₁ D₂ : ℕ} (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (hSame : SameMPV₂Pos A B) :
    ∃ (p : ℕ), 0 < p ∧
    ∃ (P Q : SectorDecomposition (Fin p → α)),
      SameMPV₂Pos (Kraus.block A p) P.toTensor ∧ SameMPV₂Pos (Kraus.block B p) Q.toTensor ∧
      WordTupleSpanTop P.basis 1 ∧ WordTupleSpanTop Q.basis 1 ∧
      (0 < P.basisCount ↔ ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0) ∧
      (0 < P.basisCount → IsLeftCanonicalBNTPresentation P) ∧
      (0 < Q.basisCount → IsLeftCanonicalBNTPresentation Q) ∧
      ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount) (ζ : Fin Q.basisCount → ℂ)
        (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k))),
        (∀ k, ‖ζ k‖ = 1) ∧
        (∀ k, UnitaryScalarGaugeEquiv (ζ k) (Q.basis k) (P.basis (β k))) ∧
        (∀ k q, Q.weight k q = (ζ k)⁻¹ * P.weight (β k) (τ k q)) ∧
        UnitaryScalarGaugeEquiv 1 Q.toTensor P.toTensor := by
  obtain ⟨pA, hpA, hPA⟩ := exists_blockInjective_bnt_presentation A
  obtain ⟨pB, hpB, hPB⟩ := exists_blockInjective_bnt_presentation B
  have hp : 0 < pA * pB := Nat.mul_pos hpA hpB
  obtain ⟨P, hAP, hSpanP, hPosP, hLP⟩ := hPA _ hp (Dvd.intro _ rfl)
  obtain ⟨Q, hBQ, hSpanQ, -, hLQ⟩ := hPB _ hp (Dvd.intro_left _ rfl)
  exact ⟨pA * pB, hp, P, Q, hAP, hBQ, hSpanP, hSpanQ, hPosP, hLP, hLQ,
    fundamentalTheorem_equal_canonicalForm_unitary
      (fun j => (hLP j.pos).isPeriodic_one j) (fun k => (hLQ k.pos).isPeriodic_one k)
      (fun i => (hLP i.pos).not_hetRepeatedBlocks i) (fun i => (hLQ i.pos).not_hetRepeatedBlocks i)
      (hAP.symm.trans ((sameMPV₂Pos_block A B hSame _ hp).trans hBQ))⟩

end MPSTensor
