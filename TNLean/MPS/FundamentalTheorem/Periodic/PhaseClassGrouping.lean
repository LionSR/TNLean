/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Periodic.EqualCase
public import TNLean.MPS.CanonicalForm.BNT.PhaseCover
public import QICLean.Analysis.Order.ComplexPhasePositivity
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import TNLean.MPS.FundamentalTheorem.Periodic.PhaseClasses
import TNLean.MPS.Tensor.DirectSum.MatchedBlocks

/-!
# Grouping of periodic phase classes

Group a weighted family of irreducible blocks of spectral radius one into a
non-repeated basis, retaining the original copy indices. The phases in the
blockwise identifications are absorbed into the corresponding weights, so every
weight modulus and the total bond dimension are preserved.

The resulting sector decomposition is related to the original block sum by a
single similarity, which is unitary when the blocks are trace-preserving.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of Matrix Product
  States: Theory and Applications*, arXiv:1708.00029, `eq:bdnr`, lines 286–305, and
  the trace-preserving gauge of line 625.
-/

@[expose] public section

open MPTensor

open scoped BigOperators Matrix
namespace MPSTensor

variable {α : Type*} [Fintype α] {r : ℕ} {dim : Fin r → ℕ}
variable {blocks : (k : Fin r) → MPTensor α (Fin (dim k))}

/-- Group the original weights by phase class, absorbing a chosen unit phase
into each copy. This is the multiplicity formula of arXiv:1708.00029,
`eq:bdnr`, lines 286–305. The matching phases are supplied by
`MPVPhaseClassData.exists_sectorDecomposition`. -/
def MPVPhaseClassData.toSectorDecomposition (classes : MPVPhaseClassData blocks)
    (μ : Fin r → ℂ) (ξ : (j : Fin classes.g) → Fin (classes.copies j) → ℂ)
    (hμ : ∀ k, μ k ≠ 0) (hξ : ∀ j q, ‖ξ j q‖ = 1) : SectorDecomposition α where
  basisCount := classes.g
  basisDim := fun j ↦ dim (classes.repr j)
  basis := fun j ↦ blocks (classes.repr j)
  sectors := {
    copies := classes.copies
    copies_pos := classes.copies_pos
    weight := fun j q ↦ μ (classes.enum j q) * ξ j q
    weight_ne_zero := fun j q ↦ mul_ne_zero (hμ _) (Complex.ne_zero_of_norm_eq_one (hξ j q)) }

omit [Fintype α] in
/-- Absorbing a unit phase does not change the modulus of a weight. -/
theorem MPVPhaseClassData.norm_weight_toSectorDecomposition (classes : MPVPhaseClassData blocks)
    (μ : Fin r → ℂ) {ξ : (j : Fin classes.g) → Fin (classes.copies j) → ℂ}
    (hμ : ∀ k, μ k ≠ 0) (hξ : ∀ j q, ‖ξ j q‖ = 1) (j : Fin classes.g)
    (q : Fin (classes.copies j)) :
    ‖(classes.toSectorDecomposition μ ξ hμ hξ).weight j q‖ = ‖μ (classes.enum j q)‖ :=
  (norm_mul _ _).trans (by rw [hξ, mul_one])

/-- **Grouping of repeated blocks.** A weighted direct sum of irreducible blocks of spectral radius
one is similar to a direct sum of multiplicity matrices times pairwise non-repeated representatives.
The weight moduli and the total bond dimension are preserved, and each grouped copy remains
identified with `classes.enum j q` in the original family. If all blocks are trace-preserving, the
similarity is unitary.

The same similarity carries a multiplicity gauge on the grouped copies back to
the original family: a scalar `c j q` on the grouped copy `(j, q)` becomes a
factor `c j q` on the weight of the original block `classes.enum j q`. This
transports the multiplicity gauge `Z` of `thm:bdequal`, lines 653--655.

Source: arXiv:1708.00029, `eq:bdnr`, lines 286–305, and for the unitary similarity lines 332 and
625. -/
theorem MPVPhaseClassData.exists_sectorDecomposition
    (classes : MPVPhaseClassData blocks) (μ : Fin r → ℂ) (hμ : ∀ k, μ k ≠ 0)
    {period : Fin r → ℕ} (hper : ∀ k, IsSpectrallyPeriodic (period k) (blocks k)) :
    ∃ (ξ : (j : Fin classes.g) → Fin (classes.copies j) → ℂ) (hξ : ∀ j q, ‖ξ j q‖ = 1),
      let P := classes.toSectorDecomposition μ ξ hμ hξ
      P.totalDim = ∑ k, dim k ∧ SameMPV₂Pos (toTensorFromBlocks μ blocks) P.toTensor ∧
      ∃ (Y : Matrix (Fin (∑ k, dim k)) (Fin P.totalDim) ℂ)
        (Y' : Matrix (Fin P.totalDim) (Fin (∑ k, dim k)) ℂ),
        Y * Y' = 1 ∧ Y' * Y = 1 ∧ ((∀ k, IsLeftCanonical (blocks k)) → Y' = Yᴴ) ∧
        (∀ i, toTensorFromBlocks μ blocks i = Y * P.toTensor i * Y') ∧
        ∀ (c : (j : Fin classes.g) → Fin (classes.copies j) → ℂ) (i : α),
          toTensorFromBlocks (fun k ↦ c (classes.enumEquiv.symm k).1
              (classes.enumEquiv.symm k).2 * μ k) blocks i =
            Y * (P.multiplicityGauge c * P.toTensor i) * Y' := by
  have hmatch (j : Fin classes.g) (q : Fin (classes.copies j)) :
      ∃ (ξ : ℂ) (U : Matrix (Fin (dim (classes.enum j q))) (Fin (dim (classes.repr j))) ℂ)
        (U' : Matrix (Fin (dim (classes.repr j))) (Fin (dim (classes.enum j q))) ℂ),
        ‖ξ‖ = 1 ∧ U * U' = 1 ∧ U' * U = 1 ∧ ((∀ k, IsLeftCanonical (blocks k)) → U' = Uᴴ) ∧
        ∀ i, blocks (classes.enum j q) i = ξ • (U * blocks (classes.repr j) i * U') := by
    by_cases hLC : ∀ k, IsLeftCanonical (blocks k)
    · obtain ⟨-, ξ, hξ, U, hU₁, hU₂, hU⟩ := classes.periodic_unitary_match (period := period)
        (fun k ↦ ⟨(hper k).irreducible, hLC k, (hper k).period_pos, (hper k).peripheral_eq⟩) j q
      exact ⟨ξ, U, Uᴴ, hξ, hU₁, hU₂, fun _ ↦ rfl, hU⟩
    · have hrep := MPVBlockPhaseEquiv.hetRepeatedBlocks_of_isSpectrallyPeriodic
        (hper _) (hper _) (classes.enum_phase j q)
      generalize blocks (classes.enum j q) = B at hrep
      generalize blocks (classes.repr j) = R at hrep
      generalize dim (classes.enum j q) = a at B hrep
      obtain ⟨rfl, hrep⟩ := hrep
      obtain ⟨X, ξ, hξ, hX⟩ := hrep.exists_norm_eq_one
      exact ⟨ξ, X.val, X⁻¹.val, hξ, X.mul_inv, X.inv_mul, fun h ↦ absurd h hLC, hX⟩
  choose ξ U U' hξ hU₁ hU₂ hUu hU using hmatch
  let P := classes.toSectorDecomposition μ ξ hμ hξ
  obtain ⟨Y, Y', hYY', hY'Y, hYu, hY⟩ :=
    SectorDecomposition.exists_conj_toTensorFromBlocks_of_matched (P := P) classes.enumEquiv μ
      blocks (fun y ↦ U y.1 y.2) (fun y ↦ U' y.1 y.2) (fun y ↦ hU₁ y.1 y.2)
      (fun y ↦ hU₂ y.1 y.2) fun y i ↦ (congrArg (μ (classes.enum y.1 y.2) • ·) (hU y.1 y.2 i)).trans
        (smul_smul _ _ _)
  have h (i) : toTensorFromBlocks μ blocks i = Y * P.toTensor i * Y' := by
    have h := hY (fun _ _ ↦ 1) i
    simp only [one_mul] at h
    exact h
  refine ⟨ξ, hξ, by simpa using (Matrix.square_of_invertible Y Y' hYY' hY'Y).symm, ?_,
    Y, Y', hYY', hY'Y, fun hLC ↦ hYu fun y ↦ hUu y.1 y.2 hLC, h, fun c i ↦ (hY c i).trans
      (congrArg (Y * · * Y') (P.multiplicityGauge_mul_toTensor c i).symm)⟩
  exact sameMPV₂Pos_of_reconstruction _ _ Y' Y hY'Y h

open scoped ComplexOrder in
/-- Every tensor has the same vectors, at every positive length, as a sum of left-canonical periodic
blocks grouped into pairwise non-repeated representatives, of at most the same bond dimension.

Source: arXiv:1708.00029, Proposition 2.1 (`thm:irr`, lines 266--271) and `eq:bdnr`,
lines 286--305. -/
theorem exists_periodic_sectorDecomposition {D : ℕ} (A : MPTensor α (Fin D)) :
    ∃ (P : SectorDecomposition α) (period : Fin P.basisCount → ℕ),
      (∀ j, IsPeriodic (period j) (P.basis j)) ∧
      (∀ i j, i ≠ j → ¬ HetRepeatedBlocks (P.basis i) (P.basis j)) ∧
      P.totalDim ≤ D ∧ SameMPV₂Pos A P.toTensor := by
  obtain ⟨r, dim, μ, blocks, period, hPer, hμ, _, hSame, hDim⟩ :=
    exists_periodic_blockDecomposition A
  let classes := mpvPhaseClassData blocks
  obtain ⟨ξ, hξ, hTotal, hGroup, -⟩ :=
    classes.exists_sectorDecomposition μ (fun k ↦ (hμ k).ne')
      fun k ↦ (hPer k).isSpectrallyPeriodic
  exact ⟨classes.toSectorDecomposition μ ξ (fun k ↦ (hμ k).ne') hξ, _,
    fun j ↦ hPer (classes.repr j), classes.not_hetRepeatedBlocks, hTotal.trans_le hDim,
    hSame.trans hGroup⟩

/-- If a weighted sum of left-canonical periodic blocks has the same positive-length
vectors as a non-repeated periodic decomposition with unit-modulus weights, all
original weights have modulus one. Grouping repeated blocks is constructed here,
not assumed as extra input.

This is the multiplicity normalization step for the corrected forward direction
of arXiv:1708.00029, Theorem 4.1, lines 743–756.

**Scope restriction (unit-modulus target weights):** the premise `hQweight` is the
trace-preservation correction to the forward direction of Theorem 4.1, which is
false as printed without it; see
`docs/paper-gaps/dccsp17_thm41_forward_trace_preservation.tex`. -/
theorem weight_norm_eq_one_of_block_sum_sameMPV₂Pos (μ : Fin r → ℂ) (hμ : ∀ k, μ k ≠ 0)
    {period : Fin r → ℕ} (hper : ∀ k, IsPeriodic (period k) (blocks k))
    (Q : SectorDecomposition α) {periodQ : Fin Q.basisCount → ℕ}
    (hPerQ : ∀ j, IsPeriodic (periodQ j) (Q.basis j))
    (hNonRepQ : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (Q.basis i) (Q.basis j))
    (hSame : SameMPV₂Pos (toTensorFromBlocks μ blocks) Q.toTensor)
    (hQweight : ∀ j q, ‖Q.weight j q‖ = 1) (k : Fin r) : ‖μ k‖ = 1 := by
  let classes := mpvPhaseClassData blocks
  obtain ⟨ξ, hξ, -, hgroup, -⟩ := classes.exists_sectorDecomposition μ hμ
    fun k ↦ (hper k).isSpectrallyPeriodic
  obtain ⟨j, q, rfl⟩ := classes.exists_enum_eq k
  exact (classes.norm_weight_toSectorDecomposition μ hμ hξ j q).symm.trans <|
    weight_norm_eq_one_of_sameMPV₂Pos (classes.toSectorDecomposition μ ξ hμ hξ) Q
      (fun j ↦ hper (classes.repr j)) hPerQ classes.not_hetRepeatedBlocks hNonRepQ
      (hgroup.symm.trans hSame) hQweight j q

end MPSTensor
