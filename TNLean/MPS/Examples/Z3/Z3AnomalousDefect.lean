/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.Examples.Z3.Z3AnomalousTensor
import TNLean.MPS.Operator.Product.OperatorProductBlockDiagonal
import TNLean.MPS.FundamentalTheorem.Compression.AssemblyLemmas
import TNLean.MPS.Operator.PairAlphabet

/-!
# Anomalous `ℤ/3` example: the condensation defect `1 ⊕ U ⊕ U†` and its stacked square

**Source.** Construction of this development: no source prints the `ℤ/3` tensors of
`Z3AnomalousTensor.lean` or the compression data below. Garre-Rubio and Schuch
(arXiv:2405.00439), subsection "Example: `G = ℤ_n` with fully symmetry breaking",
`Papers/2405.00439/MPU-DW.tex` lines 2038–2040, print the cyclic `3`-cocycles
`ω_j(a, b, c) = exp(2πi j a (b + c - [b + c]) / n²)` of `ℤ/n`; the representative used here has
class `j = 1` for `n = 3`, a fact checked only in the verification script and not formalized.
Garre-Rubio, Lootens and Molnár (arXiv:2203.12563), subsubsection "Periodic boundary condition
case", `Papers/2203.12563/REsubmission.tex` lines 2202–2224, construct periodic matrix product
operator representations of a finite group with a `3`-cocycle and print the `ℤ/2` instance
`∏ CZ_{i,i+1} Z_i ∏ X_i` (line 2224); the phase-decorated shift used here is a `ℤ/3` operator of
the same kind, not the operator of that construction.

The name *condensation defect* follows Roumpedakis, Seifnashri and Shao (arXiv:2204.02407),
subsection "Higher gauging and condensation defects",
`References/2204.02407/source/condensation_draft.tex` lines 145–150, where a condensation
defect is a sum over insertions of symmetry defects on a submanifold. That paper treats
`1`-form symmetries of `2+1`-dimensional quantum field theories; the lattice defect
`A = 1 ⊕ U ⊕ U†`, the sum of the three group operators, and its fusion `A² = 3A` are
constructions of this development.

**Formalized here.** The defect is the block-diagonal tensor of bond dimension five whose
blocks are the identity tensor and the two nontrivial group elements, and its periodic operator
is the sum of the three group operators. The stacked square `A ⊗ A` of bond dimension
twenty-five is block diagonal over the nine pairs of summands, the `(g, h)` block being the
stacked product `U_g ⊗ U_h`. This file sets the square up for the multi-block asymmetric
compression theorem of this development (P5 note,
`Notes/OpenProblemsTN/problems/p5_asymmetric_fundamental_theorem.tex`, theorem
`thm:p5-asymmetric-compression`, lines 495–569); the compression datum and the identity
`A² = 3A` are in `Z3AnomalousDefectCompression.lean`. Because the representation is exact, the
structure constants of `A²` are constant, every weight equal to one, in contrast with the
length-dependent coefficients of the non-anomalous clock symmetry of the data file (§3) and of
the `ℤ/2` Example E.

The assembly is carried out abstractly: the defect is defined as a reindexed block-diagonal
tensor, and its square is identified with the reindexed block-diagonal tensor of the nine
stacked products by an entrywise decision, so that no product of matrices of size twenty-five
is ever decided.

## Main definitions

* `Z3Anomalous.summandDim`, `Z3Anomalous.summandMPS`: the three summands `δ`, `U`, `U†`.
* `Z3Anomalous.defectTensor`: the condensation defect `1 ⊕ U ⊕ U†`.
* `Z3Anomalous.defectSquare`: its stacked square, of bond dimension twenty-five.
* `Z3Anomalous.pairStackEis`, `Z3Anomalous.squareBond`: the nine pair blocks and the labelling
  of the bond coordinates of the square by their coordinates.

## Main results

* `Z3Anomalous.defectMPS_trace_evalWord`, `Z3Anomalous.mpo_defectTensor`: the defect is the sum
  of its three summands.
* `Z3Anomalous.defectSquareEis_eq`: the square is block diagonal over the nine pairs of
  summands.

## References

- [arXiv:2405.00439](https://arxiv.org/abs/2405.00439) -- J. Garre-Rubio, N. Schuch,
  *Fractional domain wall statistics in spin chains with anomalous symmetries*
- [arXiv:2203.12563](https://arxiv.org/abs/2203.12563) -- J. Garre-Rubio, L. Lootens,
  A. Molnár, *Classifying phases protected by matrix product operator symmetries using matrix
  product states*
- [arXiv:2204.02407](https://arxiv.org/abs/2204.02407) -- K. Roumpedakis, S. Seifnashri,
  S.-H. Shao, *Higher Gauging and Non-invertible Condensation Defects*

## Provenance

The defect data were first recorded in `Notes/OpenProblemsTN/checks/asym_z3_anomalous_data.md`,
§2.5, and checked over `ℤ[ω]` by `Notes/OpenProblemsTN/checks/asym_z3_anomalous_verify.py`;
they are verification records, not the source.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Z3Anomalous

open EisensteinInt MPSTensor

/-! ### The three summands and the defect -/

/-- The bond dimensions of the three summands `δ`, `U`, `U†`. -/
def summandDim : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 2

/-- The three summands over `ℤ[ω]`, as matrix product operator tensors: the group elements
`U_0 = 1`, `U_1 = U`, `U_2 = U†` of the representation. -/
def summandEis :
    (k : Fin 3) → Fin 3 × Fin 3 → Matrix (Fin (summandDim k)) (Fin (summandDim k)) EisensteinInt
  | 0 => identityEis
  | 1 => uEis
  | 2 => uDagEis

/-- The three summands as matrix product operator tensors. -/
def summandMPS : (k : Fin 3) → MPOTensor 3 (summandDim k)
  | 0 => identityTensor
  | 1 => uTensor
  | 2 => uDagTensor

theorem summandMPS_eq (k : Fin 3) (a : Fin 3 × Fin 3) :
    summandMPS k a = complexOfEisenstein (summandEis k a) := by
  fin_cases k <;> rfl

/-- The first bond coordinate of each summand inside the bond space of the defect: `δ` occupies
the coordinate `0`, `U` the coordinates `1, 2` and `U†` the coordinates `3, 4` (data file
§2.5). -/
def summandOffset : Fin 3 → ℕ := ![0, 1, 3]

/-- The bond coordinate of the defect attached to a coordinate of a summand. -/
def defectBondNat (x : Σ k : Fin 3, Fin (summandDim k)) : ℕ := summandOffset x.1 + (x.2 : ℕ)

theorem defectBondNat_lt (x : Σ k : Fin 3, Fin (summandDim k)) : defectBondNat x < 5 := by
  revert x
  decide

/-- The labelling of the five bond coordinates of the defect by the coordinates of its
summands. -/
def defectBond : (Σ k : Fin 3, Fin (summandDim k)) ≃ Fin 5 where
  toFun x := ⟨defectBondNat x, defectBondNat_lt x⟩
  invFun
    | 0 => ⟨0, ⟨0, by decide⟩⟩
    | 1 => ⟨1, ⟨0, by decide⟩⟩
    | 2 => ⟨1, ⟨1, by decide⟩⟩
    | 3 => ⟨2, ⟨0, by decide⟩⟩
    | 4 => ⟨2, ⟨1, by decide⟩⟩
  left_inv := by decide
  right_inv := by decide

/-- The condensation defect `A = 1 ⊕ U ⊕ U†` over `ℤ[ω]`: the block-diagonal tensor of bond
dimension five with the three summands on its diagonal (data file §2.5). -/
def defectEis (ij : Fin 3 × Fin 3) : Matrix (Fin 5) (Fin 5) EisensteinInt :=
  (Matrix.blockDiagonal' fun k => summandEis k ij).submatrix defectBond.symm defectBond.symm

/-- The condensation defect as a matrix product operator tensor. -/
def defectTensor : MPOTensor 3 5 := fun ij => complexOfEisenstein (defectEis ij)

theorem defectMPS_eq_blockDiagonal (a : Fin 3 × Fin 3) :
    defectTensor a =
      (Matrix.blockDiagonal' fun k => summandMPS k a).submatrix defectBond.symm
        defectBond.symm := by
  change complexOfEisenstein ((Matrix.blockDiagonal' fun k => summandEis k a).submatrix
    defectBond.symm defectBond.symm) = _
  rw [complexOfEisenstein, Matrix.complexOfRing_submatrix, Matrix.complexOfRing_blockDiagonal']
  congr 2
  funext k
  exact (summandMPS_eq k a).symm

/-- **The defect is the sum of its summands at the level of word traces.** -/
theorem defectMPS_trace_evalWord (w : List (Fin 3 × Fin 3)) :
    Matrix.trace (Kraus.evalWord defectTensor w) =
      Matrix.trace (Kraus.evalWord identityTensor w) + Matrix.trace (Kraus.evalWord uTensor w) +
        Matrix.trace (Kraus.evalWord uDagTensor w) := by
  have h := trace_evalWord_blockDiagonal'_submatrix defectBond (fun a k => summandMPS k a) w
  rw [show (fun a => (Matrix.blockDiagonal' fun k => summandMPS k a).submatrix
      defectBond.symm defectBond.symm) = defectTensor from
    funext fun a => (defectMPS_eq_blockDiagonal a).symm] at h
  rw [h, Fin.sum_univ_three]
  rfl

/-- **The defect is the sum of its summands as periodic operators**: `A = 1 + U + U†` at every
length. -/
theorem mpo_defectTensor (L : ℕ) :
    MPOTensor.mpo defectTensor L =
      MPOTensor.mpo identityTensor L + MPOTensor.mpo uTensor L + MPOTensor.mpo uDagTensor L := by
  ext σ τ
  simp only [Matrix.add_apply, MPOTensor.mpo_apply_eq_trace_kraus_evalWord]
  exact defectMPS_trace_evalWord _

/-! ### The stacked square and its pair blocks -/

/-- The stacked square `A ⊗ A` of the defect, of bond dimension twenty-five (data file §2.5). -/
def defectSquare : MPOTensor 3 25 := MPOTensor.mulTensor defectTensor defectTensor

/-- The Eisenstein matrices of the stacked square, in the bond order `5 p₁ + p₂`. -/
def defectSquareEis : Fin 3 × Fin 3 → Matrix (Fin 25) (Fin 25) EisensteinInt :=
  mulTensorR defectEis defectEis

theorem defectSquare_eq (a : Fin 3 × Fin 3) :
    defectSquare a = complexOfEisenstein (defectSquareEis a) :=
  mulTensor_complexOfRing _ defectEis defectEis _

/-- The bond dimension of the pair block `U_g ⊗ U_h`. -/
abbrev pairBlockDim (ab : Fin 3 × Fin 3) : ℕ := summandDim ab.1 * summandDim ab.2

/-- The stacked product `U_g ⊗ U_h` of two summands, over `ℤ[ω]`. -/
def pairStackEis (ab : Fin 3 × Fin 3) :
    Fin 3 × Fin 3 → Matrix (Fin (pairBlockDim ab)) (Fin (pairBlockDim ab)) EisensteinInt :=
  mulTensorR (summandEis ab.1) (summandEis ab.2)

/-- The bond coordinate of the square attached to a coordinate of a pair block, in the bond
order `5 p₁ + p₂` of `A ⊗ A`. -/
def squareBondNat (x : Σ ab : Fin 3 × Fin 3, Fin (pairBlockDim ab)) : ℕ :=
  5 * (summandOffset x.1.1 + (x.2 : ℕ) / summandDim x.1.2) + summandOffset x.1.2 +
    (x.2 : ℕ) % summandDim x.1.2

theorem squareBondNat_lt (x : Σ ab : Fin 3 × Fin 3, Fin (pairBlockDim ab)) :
    squareBondNat x < 25 := by
  revert x
  decide

/-- The labelling of the twenty-five bond coordinates of the square by the coordinates of the
nine pair blocks. -/
def squareBond : (Σ ab : Fin 3 × Fin 3, Fin (pairBlockDim ab)) ≃ Fin 25 where
  toFun x := ⟨squareBondNat x, squareBondNat_lt x⟩
  invFun :=
    ![⟨(0, 0), ⟨0, by decide⟩⟩,
      ⟨(0, 1), ⟨0, by decide⟩⟩,
      ⟨(0, 1), ⟨1, by decide⟩⟩,
      ⟨(0, 2), ⟨0, by decide⟩⟩,
      ⟨(0, 2), ⟨1, by decide⟩⟩,
      ⟨(1, 0), ⟨0, by decide⟩⟩,
      ⟨(1, 1), ⟨0, by decide⟩⟩,
      ⟨(1, 1), ⟨1, by decide⟩⟩,
      ⟨(1, 2), ⟨0, by decide⟩⟩,
      ⟨(1, 2), ⟨1, by decide⟩⟩,
      ⟨(1, 0), ⟨1, by decide⟩⟩,
      ⟨(1, 1), ⟨2, by decide⟩⟩,
      ⟨(1, 1), ⟨3, by decide⟩⟩,
      ⟨(1, 2), ⟨2, by decide⟩⟩,
      ⟨(1, 2), ⟨3, by decide⟩⟩,
      ⟨(2, 0), ⟨0, by decide⟩⟩,
      ⟨(2, 1), ⟨0, by decide⟩⟩,
      ⟨(2, 1), ⟨1, by decide⟩⟩,
      ⟨(2, 2), ⟨0, by decide⟩⟩,
      ⟨(2, 2), ⟨1, by decide⟩⟩,
      ⟨(2, 0), ⟨1, by decide⟩⟩,
      ⟨(2, 1), ⟨2, by decide⟩⟩,
      ⟨(2, 1), ⟨3, by decide⟩⟩,
      ⟨(2, 2), ⟨2, by decide⟩⟩,
      ⟨(2, 2), ⟨3, by decide⟩⟩]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- **The stacked square is block diagonal over the nine pairs of summands**, the `(g, h)` block
being the stacked product `U_g ⊗ U_h` (data file §2.5). -/
theorem defectSquareEis_eq (a : Fin 3 × Fin 3) :
    defectSquareEis a =
      (Matrix.blockDiagonal' fun ab => pairStackEis ab a).submatrix squareBond.symm
        squareBond.symm := by
  obtain ⟨i, k⟩ := a
  have hbond : squareBond = MPOTensor.mulBond defectBond defectBond :=
    Equiv.ext (by decide +kernel)
  rw [hbond]
  refine Matrix.ext fun x y => ?_
  obtain ⟨⟨⟨k₁, l₁⟩, r⟩, rfl⟩ := (MPOTensor.mulBond defectBond defectBond).surjective x
  obtain ⟨⟨⟨k₂, l₂⟩, c⟩, rfl⟩ := (MPOTensor.mulBond defectBond defectBond).surjective y
  simp only [defectSquareEis, mulTensorR, pairStackEis, defectEis, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  simp only [MPOTensor.mulBond, MPOTensor.sigmaProdFinEquiv, Equiv.trans_apply, Equiv.coe_fn_mk,
    Equiv.prodCongr_apply, Prod.map, Equiv.symm_apply_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    by_cases hl : l₁ = l₂
    · subst hl
      simp [Matrix.blockDiagonal'_apply_eq, Matrix.sum_apply]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (fun h => hl (congrArg Prod.snd h))]
      simp [Matrix.blockDiagonal'_apply_ne _ _ _ hl]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (fun h => hk (congrArg Prod.fst h))]
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ hk]

end Z3Anomalous
