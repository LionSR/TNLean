/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Fusion.ZipperUniqueness
public import QICLean.Algebra.MatrixAlgebra.MatrixFamilyAction
public import TNLean.MPS.FundamentalTheorem.Compression.LabelledFlag
import TNLean.MPS.FundamentalTheorem.Compression.AdmissibleBlock
import TNLean.MPS.FundamentalTheorem.Compression.UniquenessBlocks
import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor
import TNLean.MPS.FundamentalTheorem.WordModule.GaugeWordModule

/-!
# Uniqueness of split multi-block reductions

A multi-block reduction `P` of a tensor `B` onto blocks `C s`, `s ∈ S`, is *split* when its
transitions vanish: in the block coordinates every letter is block diagonal,
$$g B^i g^{-1} = \bigoplus_b \hat B^i_{bb},$$
with `C s` on the slot `s` and the `1 × 1` zero matrix on each zero slot. Equivalently the remainder
$B^i - \sum_s V_s C_s^i W_s$ vanishes, which is the zipper condition.

For two split reductions `P` and `Q` of the same tensor onto the same family, with coordinate
changes `g` and `g_tilde`, the relative gauge $h = \tilde g g^{-1}$ intertwines the two block
diagonal tensors, so its block $h_{b'b}$ intertwines the diagonal block at `b` with the diagonal
block at `b'`. For nonzero irreducible blocks this block vanishes unless the two blocks are gauge
related, and it is a scalar multiple of a fixed intertwiner when they are; it also vanishes between
a block slot and a zero slot. When no two blocks of the family are gauge related, the reading maps
and injections of the two reductions agree up to one nonzero scalar per block, $$\widetilde W_s =
\lambda_s W_s,\qquad \widetilde V_s = \lambda_s^{-1} V_s,$$ as matrices, with no words attached.

This is the bare uniqueness of split compressions (blueprint `prop:asym_uniq_split`, *Uniqueness of
split compressions, bare form*), for the multi-block reductions of blueprint `thm:asym_multiblock`,
*Multi-block asymmetric compression theorem*.

## Main definitions

* `MPSTensor.blockEntry`: the block $X_{b'b}$ of a matrix between two graded coordinate spaces,
  the submatrix of `X` on the coordinates of `b'` and `b` (`MPSTensor.blockEntry_eq_submatrix`).
* `MPSTensor.MultiBlockCompression.relativeGauge`: the relative gauge $h = \tilde g g^{-1}$ of two
  reductions.
* `MPSTensor.MultiBlockCompression.splitScalar`: the scalar $\lambda_s$ of a block slot.

## Main statements

* `MPSTensor.MultiBlockCompression.remainder_eq_zero_iff_conjMatrix_eq_blockDiagonal'`: a reduction
  is split exactly when every letter is block diagonal in its coordinates.
* `MPSTensor.MultiBlockCompression.blockEntry_intertwines`: the blocks of the relative gauge of two
  split reductions intertwine the diagonal blocks.
* `MPSTensor.MultiBlockCompression.blockEntry_eq_zero_of_not_isGaugeRelated`,
  `MPSTensor.MultiBlockCompression.blockEntry_inl_inr_eq_zero`,
  `MPSTensor.MultiBlockCompression.blockEntry_inr_inl_eq_zero`: the blocks vanish between blocks
  that are not gauge related and between a block slot and a zero slot.
* `MPSTensor.MultiBlockCompression.exists_blockEntry_eq_smul_of_intertwines`: between gauge related
  blocks the block is a scalar multiple of a fixed intertwiner.
* `MPSTensor.MultiBlockCompression.left_eq_smul_of_split_of_pairwise_not_isGaugeRelated`,
  `MPSTensor.MultiBlockCompression.right_eq_smul_of_split_of_pairwise_not_isGaugeRelated`: without
  repeated blocks, $\widetilde W_s = \lambda_s W_s$ and $\widetilde V_s = \lambda_s^{-1} V_s$.
* `MPSTensor.MultiBlockCompression.range_rightCol_le_iSup_range_rightCol`: with repeated blocks
  allowed, the range of `V_b` lies in the sum of the ranges of the `V_tilde_{b'}` over the slots
  `b'` gauge equivalent to `b` (*The asymmetric fundamental theorem of matrix product states*,
  Proposition 6.12).

## References

Blueprint chapter *The Multi-Block Asymmetric Fundamental Theorem* (`ch:asymmetric_ft`):
`prop:asym_uniq_split`, *Uniqueness of split compressions, bare form*; *The asymmetric fundamental
theorem of matrix product states*, Proposition 6.12.
-/

@[expose] public section

open scoped Matrix

namespace MPSTensor

variable {d DB : ℕ}

/-! ### Blocks of a matrix between graded coordinate spaces -/

section BlockEntries

variable {ι : Type*} {D : ι → ℕ} [DecidableEq ι] {S : Finset ι} {C : ∀ s, MPSTensor d (D s)}

/-- The block $X_{b'b}$ of a matrix `X` from the graded coordinate space with `z` zero slots to
the one with `z'` zero slots: its rows at the coordinates of `b'` and its columns at those of
`b`. -/
def blockEntry {z z' : ℕ} (X : Matrix (BlockSpace D S z') (BlockSpace D S z) ℂ)
    (b' : BlockIndex S z') (b : BlockIndex S z) :
    Matrix (Fin (slotSize D b')) (Fin (slotSize D b)) ℂ :=
  Matrix.blockProj (slotSize D) b' * X * Matrix.blockEmbed (slotSize D) b

variable {z z' : ℕ}

/-- The block $X_{b'b}$ is the submatrix of `X` on the coordinates of `b'` and of `b`. -/
theorem blockEntry_eq_submatrix (X : Matrix (BlockSpace D S z') (BlockSpace D S z) ℂ)
    (b' : BlockIndex S z') (b : BlockIndex S z) :
    blockEntry X b' b = X.submatrix (Sigma.mk b') (Sigma.mk b) := by
  ext i j
  simp [blockEntry, Matrix.mul_apply, Matrix.blockProj, Matrix.blockEmbed, ite_mul, mul_ite]

/-- The rows of `X` at the slot `b'`, expanded over its blocks. -/
theorem blockProj_mul_eq_sum (X : Matrix (BlockSpace D S z') (BlockSpace D S z) ℂ)
    (b' : BlockIndex S z') :
    Matrix.blockProj (slotSize D) b' * X =
      ∑ b, blockEntry X b' b * Matrix.blockProj (slotSize D) b := by
  simp only [blockEntry, Matrix.mul_assoc, ← Matrix.mul_sum]
  rw [Matrix.sum_blockEmbed_mul_blockProj, Matrix.mul_one]

/-- The columns of `X` at the slot `b`, expanded over its blocks. -/
theorem mul_blockEmbed_eq_sum (X : Matrix (BlockSpace D S z') (BlockSpace D S z) ℂ)
    (b : BlockIndex S z) :
    X * Matrix.blockEmbed (slotSize D) b =
      ∑ b', Matrix.blockEmbed (slotSize D) b' * blockEntry X b' b := by
  simp only [blockEntry, ← Matrix.mul_assoc, ← Matrix.sum_mul]
  rw [Matrix.sum_blockEmbed_mul_blockProj, Matrix.one_mul]

/-- If the row of `X` at the block slot `s` has no nonzero block off the column of `s`, then its
rows at `s` are its diagonal block at `s` applied to the coordinates of `s`. -/
theorem blockProj_mul_eq_of_blockEntry_eq_zero
    (X : Matrix (BlockSpace D S z') (BlockSpace D S z) ℂ) (s : {s // s ∈ S})
    (h0 : ∀ b : BlockIndex S z, b ≠ Sum.inl s → blockEntry X (Sum.inl s) b = 0) :
    Matrix.blockProj (slotSize D) (Sum.inl s : BlockIndex S z') * X =
      blockEntry X (Sum.inl s) (Sum.inl s) *
        Matrix.blockProj (slotSize D) (Sum.inl s : BlockIndex S z) := by
  rw [blockProj_mul_eq_sum, Finset.sum_eq_single (Sum.inl s)]
  · intro b _ hb
    rw [h0 b hb, Matrix.zero_mul]
  · simp

/-- If the column of `X` at the block slot `s` has no nonzero block off the row of `s`, then its
columns at `s` are the coordinates of `s` composed with its diagonal block at `s`. -/
theorem mul_blockEmbed_eq_of_blockEntry_eq_zero
    (X : Matrix (BlockSpace D S z') (BlockSpace D S z) ℂ) (s : {s // s ∈ S})
    (h0 : ∀ b' : BlockIndex S z', b' ≠ Sum.inl s → blockEntry X b' (Sum.inl s) = 0) :
    X * Matrix.blockEmbed (slotSize D) (Sum.inl s : BlockIndex S z) =
      Matrix.blockEmbed (slotSize D) (Sum.inl s : BlockIndex S z') *
        blockEntry X (Sum.inl s) (Sum.inl s) := by
  rw [mul_blockEmbed_eq_sum, Finset.sum_eq_single (Sum.inl s)]
  · intro b' _ hb'
    rw [h0 b' hb', Matrix.mul_zero]
  · simp

/-- A matrix intertwining two block diagonal matrices has blocks intertwining their diagonal
blocks: if `X * blockDiagonal' M = blockDiagonal' M' * X`, then
`X_{b'b} * M b = M' b' * X_{b'b}`. -/
theorem blockEntry_mul_eq_of_mul_blockDiagonal'
    {X : Matrix (BlockSpace D S z') (BlockSpace D S z) ℂ}
    {M : ∀ b : BlockIndex S z, Matrix (Fin (slotSize D b)) (Fin (slotSize D b)) ℂ}
    {M' : ∀ b : BlockIndex S z', Matrix (Fin (slotSize D b)) (Fin (slotSize D b)) ℂ}
    (hX : X * Matrix.blockDiagonal' M = Matrix.blockDiagonal' M' * X)
    (b' : BlockIndex S z') (b : BlockIndex S z) :
    blockEntry X b' b * M b = M' b' * blockEntry X b' b := by
  calc blockEntry X b' b * M b
      = Matrix.blockProj (slotSize D) b' * (X * Matrix.blockDiagonal' M) *
          Matrix.blockEmbed (slotSize D) b := by
        simp only [blockEntry, Matrix.mul_assoc, Matrix.blockDiagonal'_mul_blockEmbed]
    _ = Matrix.blockProj (slotSize D) b' * Matrix.blockDiagonal' M' * X *
          Matrix.blockEmbed (slotSize D) b := by
        rw [hX]
        simp only [Matrix.mul_assoc]
    _ = M' b' * blockEntry X b' b := by
        rw [Matrix.blockProj_mul_blockDiagonal']
        simp only [blockEntry, Matrix.mul_assoc]

end BlockEntries

/-! ### Block vanishing for intertwiners of block-diagonal forms -/

section Intertwiners

variable {ι : Type*} [DecidableEq ι] {D : ι → ℕ} {S : Finset ι}
  {C : ∀ s, MPSTensor d (D s)} {z z' : ℕ}

/-- **No entry from a zero slot to a block**: an intertwiner of the block diagonal forms has
zero block entry from a zero slot to an irreducible block with a nonzero letter. -/
theorem blockEntry_inl_inr_eq_zero_of_mul_blockDiagonal'_eq
    {X : Matrix (BlockSpace D S z') (BlockSpace D S z) ℂ}
    (hX : ∀ i, X * Matrix.blockDiagonal' (blockOf (z := z) D C i) =
      Matrix.blockDiagonal' (blockOf (z := z') D C i) * X)
    (s : {s // s ∈ S}) (hs : ∃ i, C s.val i ≠ 0) (hirrs : Matrix.IsIrreducibleAction (C s.val))
    (u : Fin z) : blockEntry X (Sum.inl s) (Sum.inr u) = 0 := by
  refine eq_zero_of_forall_apply_mul_eq_zero hirrs hs fun i => ?_
  have h := blockEntry_mul_eq_of_mul_blockDiagonal' (hX i) (Sum.inl s) (Sum.inr u)
  change _ * 0 = C s.val i * _ at h
  rw [Matrix.mul_zero] at h
  exact h.symm

/-- **No entry from a block to a zero slot**: an intertwiner of the block diagonal forms has
zero block entry from an irreducible block with a nonzero letter to a zero slot. -/
theorem blockEntry_inr_inl_eq_zero_of_mul_blockDiagonal'_eq
    {X : Matrix (BlockSpace D S z') (BlockSpace D S z) ℂ}
    (hX : ∀ i, X * Matrix.blockDiagonal' (blockOf (z := z) D C i) =
      Matrix.blockDiagonal' (blockOf (z := z') D C i) * X)
    (u : Fin z') (s : {s // s ∈ S}) (hs : ∃ i, C s.val i ≠ 0)
    (hirrs : Matrix.IsIrreducibleAction (C s.val)) : blockEntry X (Sum.inr u) (Sum.inl s) = 0 := by
  refine eq_zero_of_forall_mul_apply_eq_zero hirrs hs fun i => ?_
  have h := blockEntry_mul_eq_of_mul_blockDiagonal' (hX i) (Sum.inr u) (Sum.inl s)
  change _ * C s.val i = 0 * _ at h
  rw [Matrix.zero_mul] at h
  exact h

/-- **No entry between inequivalent blocks**: an intertwiner of the block diagonal forms has
zero block entry between two irreducible blocks that are not gauge equivalent. -/
theorem blockEntry_inl_inl_eq_zero_of_mul_blockDiagonal'_eq
    {X : Matrix (BlockSpace D S z') (BlockSpace D S z) ℂ}
    (hX : ∀ i, X * Matrix.blockDiagonal' (blockOf (z := z) D C i) =
      Matrix.blockDiagonal' (blockOf (z := z') D C i) * X)
    {t s : {s // s ∈ S}} (ht : Matrix.IsIrreducibleAction (C t.val))
    (hs : Matrix.IsIrreducibleAction (C s.val)) (hts : ¬ IsGaugeRelated (C t.val) (C s.val)) :
    blockEntry X (Sum.inl t) (Sum.inl s) = 0 :=
  eq_zero_of_intertwines_of_not_isGaugeRelated (C := C s.val) (C' := C t.val) hs ht
    (fun i => blockEntry_mul_eq_of_mul_blockDiagonal' (hX i) (Sum.inl t) (Sum.inl s))
    fun h => hts h.symm

end Intertwiners

/-! ### Split reductions and their relative gauge -/

variable {ι : Type*} {D : ι → ℕ} [DecidableEq ι] {S : Finset ι} {C : ∀ s, MPSTensor d (D s)}

namespace MultiBlockCompression

variable {B : MPSTensor d DB} (P Q : MultiBlockCompression B S C)

/-- **Split reductions** (blueprint `prop:asym_uniq_split`, *Uniqueness of split compressions, bare
form*). The remainder of a reduction vanishes exactly when, in its coordinates, every letter is the
block diagonal matrix of the prescribed blocks: `C s` on the slot `s` and `0` on each zero slot. -/
theorem remainder_eq_zero_iff_conjMatrix_eq_blockDiagonal' :
    P.remainder = 0 ↔ ∀ i,
      conjMatrix P.gauge (B i) = Matrix.blockDiagonal' (blockOf (S := S) (z := P.z) D C i) := by
  have key : ∀ i, Matrix.blockDiagonal' (conjMatrix P.gauge (B i)).blockDiag' =
      Matrix.blockDiagonal' (blockOf (S := S) (z := P.z) D C i) :=
    fun i => congrArg _ (funext (P.blockDiag'_conjMatrix i))
  constructor
  · intro h i
    have hr := P.conjMatrix_remainder i
    rw [h, Pi.zero_apply, conjMatrix_zero, key, eq_comm, sub_eq_zero] at hr
    exact hr
  · intro h
    funext i
    apply conjMatrix_injective P.gauge
    rw [P.conjMatrix_remainder i, key, h i, sub_self, Pi.zero_apply, conjMatrix_zero]

/-- The **relative gauge** $h = \tilde g g^{-1}$ of two reductions `P` (coordinates `g`) and `Q`
(coordinates `g_tilde`) of the same tensor (blueprint `prop:asym_uniq_split`, *Uniqueness of split
compressions, bare form*). -/
noncomputable def relativeGauge : Matrix (BlockSpace D S Q.z) (BlockSpace D S P.z) ℂ :=
  gaugeMatrix Q.gauge * gaugeMatrixInv P.gauge

/-- The relative gauge intertwines the letters in the two coordinate systems. -/
theorem relativeGauge_mul_conjMatrix (i : Fin d) :
    P.relativeGauge Q * conjMatrix P.gauge (B i) =
      conjMatrix Q.gauge (B i) * P.relativeGauge Q := by
  simp only [relativeGauge, conjMatrix_eq_gaugeMatrix_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (gaugeMatrixInv P.gauge) (gaugeMatrix P.gauge),
    gaugeMatrixInv_mul_gaugeMatrix, Matrix.one_mul,
    ← Matrix.mul_assoc (gaugeMatrixInv Q.gauge) (gaugeMatrix Q.gauge),
    gaugeMatrixInv_mul_gaugeMatrix, Matrix.one_mul]

/-- The coordinate change of `Q` is the relative gauge composed with that of `P`,
$\tilde g = h g$. -/
theorem gaugeMatrix_eq_relativeGauge_mul :
    gaugeMatrix Q.gauge = P.relativeGauge Q * gaugeMatrix P.gauge := by
  rw [relativeGauge, Matrix.mul_assoc, gaugeMatrixInv_mul_gaugeMatrix, Matrix.mul_one]

/-- The inverse coordinate change of `Q` is that of `P` composed with the relative gauge in the
reverse direction, $\tilde g^{-1} = g^{-1} h^{-1}$ with $h^{-1} = g \tilde g^{-1}$. -/
theorem gaugeMatrixInv_eq_mul_relativeGauge :
    gaugeMatrixInv Q.gauge = gaugeMatrixInv P.gauge * Q.relativeGauge P := by
  rw [relativeGauge, ← Matrix.mul_assoc, gaugeMatrixInv_mul_gaugeMatrix, Matrix.one_mul]

/-- The block of the relative gauge between two block slots is the product of the reading map of
`Q` and the injection of `P`, $h_{ts} = \widetilde W_t V_s$. -/
theorem blockEntry_relativeGauge_inl_inl (t s : {s // s ∈ S}) :
    blockEntry (P.relativeGauge Q) (Sum.inl t) (Sum.inl s) = Q.left t * P.right s := by
  simp only [blockEntry, relativeGauge, left, right, Matrix.mul_assoc]

variable {P Q}

/-- For two split reductions, the relative gauge intertwines the block-diagonal forms. -/
theorem relativeGauge_mul_blockDiagonal (hP : P.remainder = 0) (hQ : Q.remainder = 0) :
    ∀ i, P.relativeGauge Q * Matrix.blockDiagonal' (blockOf (z := P.z) D C i) =
      Matrix.blockDiagonal' (blockOf (z := Q.z) D C i) * P.relativeGauge Q := fun i => by
  rw [← (P.remainder_eq_zero_iff_conjMatrix_eq_blockDiagonal').mp hP i,
    ← (Q.remainder_eq_zero_iff_conjMatrix_eq_blockDiagonal').mp hQ i,
    relativeGauge_mul_conjMatrix]

/-- **The blocks of the relative gauge intertwine the diagonal blocks** (blueprint
`prop:asym_uniq_split`, *Uniqueness of split compressions, bare form*, first step of the proof). For
two split reductions the block $h_{b'b}$ of $h = \tilde g g^{-1}$ intertwines the diagonal block at
`b` with that at `b'`. -/
theorem blockEntry_intertwines (hP : P.remainder = 0) (hQ : Q.remainder = 0) (i : Fin d)
    (b' : BlockIndex S Q.z) (b : BlockIndex S P.z) :
    blockEntry (P.relativeGauge Q) b' b * blockOf D C i b =
      blockOf D C i b' * blockEntry (P.relativeGauge Q) b' b :=
  blockEntry_mul_eq_of_mul_blockDiagonal' (relativeGauge_mul_blockDiagonal hP hQ i) b' b

/-- **Blocks that are not gauge related do not mix** (blueprint `prop:asym_uniq_split`, *Uniqueness
of split compressions, bare form*, Schur step). For two split reductions and nonzero irreducible
blocks `C t`, `C s` that are not gauge related, the block $h_{ts}$ of the relative gauge vanishes.
-/
theorem blockEntry_eq_zero_of_not_isGaugeRelated (hP : P.remainder = 0) (hQ : Q.remainder = 0)
    {t s : {s // s ∈ S}} (ht : Matrix.IsIrreducibleAction (C t.val))
    (hs : Matrix.IsIrreducibleAction (C s.val))
    (hts : ¬ IsGaugeRelated (C t.val) (C s.val)) :
    blockEntry (P.relativeGauge Q) (Sum.inl t) (Sum.inl s) = 0 :=
  blockEntry_inl_inl_eq_zero_of_mul_blockDiagonal'_eq
    (relativeGauge_mul_blockDiagonal hP hQ) ht hs hts

/-- **A block slot does not mix with a zero slot of the other reduction** (blueprint
`prop:asym_uniq_split`, *Uniqueness of split compressions, bare form*). The block of the relative
gauge from a zero slot of `P` to a nonzero irreducible block slot of `Q` vanishes: it is a column
killed by every letter of the block. -/
theorem blockEntry_inl_inr_eq_zero (hP : P.remainder = 0) (hQ : Q.remainder = 0)
    {s : {s // s ∈ S}} (hs : Matrix.IsIrreducibleAction (C s.val)) (hl : ∃ i, C s.val i ≠ 0)
    (t : Fin P.z) :
    blockEntry (P.relativeGauge Q) (Sum.inl s) (Sum.inr t) = 0 :=
  blockEntry_inl_inr_eq_zero_of_mul_blockDiagonal'_eq
    (relativeGauge_mul_blockDiagonal hP hQ) s hl hs t

/-- **A zero slot does not mix with a block slot of the other reduction** (blueprint
`prop:asym_uniq_split`, *Uniqueness of split compressions, bare form*). The block of the relative
gauge from a nonzero irreducible block slot of `P` to a zero slot of `Q` vanishes: it is a row
killed by every letter of the block. -/
theorem blockEntry_inr_inl_eq_zero (hP : P.remainder = 0) (hQ : Q.remainder = 0)
    (t : Fin Q.z) {s : {s // s ∈ S}} (hs : Matrix.IsIrreducibleAction (C s.val))
    (hl : ∃ i, C s.val i ≠ 0) :
    blockEntry (P.relativeGauge Q) (Sum.inr t) (Sum.inl s) = 0 :=
  blockEntry_inr_inl_eq_zero_of_mul_blockDiagonal'_eq
    (relativeGauge_mul_blockDiagonal hP hQ) t s hl hs

/-- **Between gauge related blocks the relative gauge is a scalar multiple of one intertwiner**
(blueprint `prop:asym_uniq_split`, *Uniqueness of split compressions, bare form*, the line of
intertwiners). If an invertible `Y` intertwines the nonzero irreducible block `C s` with `C t`,
`C t i * Y = Y * C s i`, then the block $h_{ts}$ of the relative gauge of two split reductions is
`μ • Y` for a scalar `μ`. -/
theorem exists_blockEntry_eq_smul_of_intertwines (hP : P.remainder = 0) (hQ : Q.remainder = 0)
    {t s : {s // s ∈ S}} (hs : Matrix.IsIrreducibleAction (C s.val))
    {Y : Matrix (Fin (D t.val)) (Fin (D s.val)) ℂ}
    {Y' : Matrix (Fin (D s.val)) (Fin (D t.val)) ℂ}
    (hYY' : Y * Y' = 1) (hY'Y : Y' * Y = 1) (hY : ∀ i, C t.val i * Y = Y * C s.val i) :
    ∃ μ : ℂ, blockEntry (P.relativeGauge Q) (Sum.inl t) (Sum.inl s) = μ • Y := by
  set E : Matrix (Fin (D t.val)) (Fin (D s.val)) ℂ :=
    blockEntry (P.relativeGauge Q) (Sum.inl t) (Sum.inl s) with hEdef
  have hE : ∀ i, E * C s.val i = C t.val i * E := fun i =>
    blockEntry_intertwines hP hQ i (Sum.inl t) (Sum.inl s)
  have hY' : ∀ i, Y' * C t.val i = C s.val i * Y' := fun i => by
    calc Y' * C t.val i = Y' * (C t.val i * Y) * Y' := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hYY', Matrix.mul_one]
      _ = C s.val i * Y' := by
          rw [hY, ← Matrix.mul_assoc, hY'Y, Matrix.one_mul]
  obtain ⟨μ, hμ⟩ := exists_eq_smul_one_of_intertwines hs (X := Y' * E) fun i => by
    rw [Matrix.mul_assoc, hE, ← Matrix.mul_assoc, hY', Matrix.mul_assoc]
  refine ⟨μ, ?_⟩
  calc E = Y * (Y' * E) := by rw [← Matrix.mul_assoc, hYY', Matrix.one_mul]
    _ = μ • Y := by rw [hμ, Matrix.mul_smul, Matrix.mul_one]

variable (P Q)

/-- The scalar $\lambda_s = \operatorname{tr}(\widetilde W_s V_s)/D_s$ of a block slot, for the
reductions `P` (maps $W$, $V$) and `Q` (maps $\widetilde W$, $\widetilde V$) (blueprint
`prop:asym_uniq_split`, *Uniqueness of split compressions, bare form*). -/
noncomputable def splitScalar (s : {s // s ∈ S}) : ℂ :=
  (D s.val : ℂ)⁻¹ * (Q.left s * P.right s).trace

variable {P Q}

/-- For split reductions and a nonzero irreducible block, the diagonal block of the relative gauge
at a block slot is the scalar $\lambda_s$: $\widetilde W_s V_s = \lambda_s 1$. -/
theorem left_mul_right_eq_splitScalar_smul (hP : P.remainder = 0) (hQ : Q.remainder = 0)
    {s : {s // s ∈ S}} (hs : Matrix.IsIrreducibleAction (C s.val)) :
    Q.left s * P.right s = P.splitScalar Q s • 1 := by
  obtain ⟨y, hy⟩ := exists_eq_smul_one_of_intertwines hs (X := Q.left s * P.right s) fun i => by
    rw [← blockEntry_relativeGauge_inl_inl]
    exact blockEntry_intertwines hP hQ i (Sum.inl s) (Sum.inl s)
  rcases Nat.eq_zero_or_pos (D s.val) with hlet | hlet
  · ext a b
    exact absurd a.isLt (by omega)
  rw [hy, splitScalar, hy, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    ← mul_assoc, mul_comm _ y, mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hlet.ne'), mul_one]

/-- Without repeated blocks, the row of the relative gauge at a block slot has no nonzero block
off its diagonal. -/
theorem blockEntry_relativeGauge_inl_eq_zero (hP : P.remainder = 0) (hQ : Q.remainder = 0)
    (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction (C s)) (hlet : ∀ s ∈ S, ∃ i, C s i ≠ 0)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ¬ IsGaugeRelated (C s) (C t)) (s : {s // s ∈ S}) :
    ∀ b : BlockIndex S P.z, b ≠ Sum.inl s →
      blockEntry (P.relativeGauge Q) (Sum.inl s) b = 0 := by
  rintro (t | t) hb
  · exact blockEntry_eq_zero_of_not_isGaugeRelated hP hQ (hirr _ s.property) (hirr _ t.property)
      (hsep _ s.property _ t.property fun h => hb (congrArg Sum.inl (Subtype.ext h).symm))
  · exact blockEntry_inl_inr_eq_zero hP hQ (hirr _ s.property) (hlet _ s.property) t

/-- Without repeated blocks, the column of the relative gauge at a block slot has no nonzero
block off its diagonal. -/
theorem blockEntry_relativeGauge_eq_zero_inl (hP : P.remainder = 0) (hQ : Q.remainder = 0)
    (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction (C s)) (hlet : ∀ s ∈ S, ∃ i, C s i ≠ 0)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ¬ IsGaugeRelated (C s) (C t)) (s : {s // s ∈ S}) :
    ∀ b' : BlockIndex S Q.z, b' ≠ Sum.inl s →
      blockEntry (P.relativeGauge Q) b' (Sum.inl s) = 0 := by
  rintro (t | t) hb
  · exact blockEntry_eq_zero_of_not_isGaugeRelated hP hQ (hirr _ t.property) (hirr _ s.property)
      (hsep _ t.property _ s.property fun h => hb (congrArg Sum.inl (Subtype.ext h)))
  · exact blockEntry_inr_inl_eq_zero hP hQ t (hirr _ s.property) (hlet _ s.property)

/-- **The reading maps of split reductions without repeated blocks** (blueprint
`prop:asym_uniq_split`, *Uniqueness of split compressions, bare form*, last sentence). If no two
blocks of the family are gauge related, then $\widetilde W_s = \lambda_s W_s$ as matrices, with no
words attached. -/
theorem left_eq_smul_of_split_of_pairwise_not_isGaugeRelated (hP : P.remainder = 0)
    (hQ : Q.remainder = 0) (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction (C s)) (hlet : ∀ s ∈ S,
    ∃ i, C s i ≠ 0)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ¬ IsGaugeRelated (C s) (C t)) (s : {s // s ∈ S}) :
    Q.left s = P.splitScalar Q s • P.left s := by
  calc Q.left s = Matrix.blockProj (slotSize D) (Sum.inl s : BlockIndex S Q.z) *
        P.relativeGauge Q * gaugeMatrix P.gauge := by
        rw [left, P.gaugeMatrix_eq_relativeGauge_mul Q, Matrix.mul_assoc]
    _ = (Q.left s * P.right s) * P.left s := by
        rw [blockProj_mul_eq_of_blockEntry_eq_zero _ s
          (blockEntry_relativeGauge_inl_eq_zero hP hQ hirr hlet hsep s),
          blockEntry_relativeGauge_inl_inl, Matrix.mul_assoc]
        rfl
    _ = P.splitScalar Q s • P.left s := by
        rw [left_mul_right_eq_splitScalar_smul hP hQ (hirr _ s.property), Matrix.smul_mul,
          Matrix.one_mul]

/-- Without repeated blocks, the injections of two split reductions differ by the scalar of the
reverse comparison, $\widetilde V_s = \lambda'_s V_s$, where $W_s \widetilde V_s = \lambda'_s 1$. -/
theorem right_eq_splitScalar_smul (hP : P.remainder = 0) (hQ : Q.remainder = 0)
    (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction (C s)) (hlet : ∀ s ∈ S, ∃ i, C s i ≠ 0)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ¬ IsGaugeRelated (C s) (C t)) (s : {s // s ∈ S}) :
    Q.right s = Q.splitScalar P s • P.right s := by
  calc Q.right s = gaugeMatrixInv P.gauge * (Q.relativeGauge P *
        Matrix.blockEmbed (slotSize D) (Sum.inl s : BlockIndex S Q.z)) := by
        rw [right, P.gaugeMatrixInv_eq_mul_relativeGauge Q, Matrix.mul_assoc]
    _ = P.right s * (P.left s * Q.right s) := by
        rw [mul_blockEmbed_eq_of_blockEntry_eq_zero _ s
          (blockEntry_relativeGauge_eq_zero_inl hQ hP hirr hlet hsep s),
          blockEntry_relativeGauge_inl_inl, ← Matrix.mul_assoc]
        rfl
    _ = Q.splitScalar P s • P.right s := by
        rw [left_mul_right_eq_splitScalar_smul hQ hP (hirr _ s.property), Matrix.mul_smul,
          Matrix.mul_one]

/-- The scalars of the two directions are mutually inverse, $\lambda_s\lambda'_s = 1$, by
biorthogonality of the reading map and the injection of `Q` at `s`. -/
theorem splitScalar_mul_splitScalar (hP : P.remainder = 0) (hQ : Q.remainder = 0)
    (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction (C s)) (hlet : ∀ s ∈ S, ∃ i, C s i ≠ 0)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ¬ IsGaugeRelated (C s) (C t)) (s : {s // s ∈ S}) :
    P.splitScalar Q s * Q.splitScalar P s = 1 := by
  have : NeZero (D s.val) := ⟨(dim_pos_of_exists_ne_zero (hlet _ s.property)).ne'⟩
  have h := Q.left_mul_right_self s
  rw [left_eq_smul_of_split_of_pairwise_not_isGaugeRelated hP hQ hirr hlet hsep s,
    right_eq_splitScalar_smul hP hQ hirr hlet hsep s, Matrix.smul_mul, Matrix.mul_smul,
    P.left_mul_right_self s, smul_smul] at h
  exact smul_left_injective ℂ one_ne_zero (h.trans (one_smul ℂ _).symm)

/-- The scalar $\lambda_s$ of a block slot is nonzero. -/
theorem splitScalar_ne_zero (hP : P.remainder = 0) (hQ : Q.remainder = 0)
    (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction (C s)) (hlet : ∀ s ∈ S, ∃ i, C s i ≠ 0)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ¬ IsGaugeRelated (C s) (C t)) (s : {s // s ∈ S}) :
    P.splitScalar Q s ≠ 0 :=
  left_ne_zero_of_mul_eq_one (splitScalar_mul_splitScalar hP hQ hirr hlet hsep s)

/-- **The injections of split reductions without repeated blocks** (blueprint
`prop:asym_uniq_split`, *Uniqueness of split compressions, bare form*, last sentence). If no two
blocks of the family are gauge related, then $\widetilde V_s = \lambda_s^{-1} V_s$ as matrices, with
no words attached. -/
theorem right_eq_smul_of_split_of_pairwise_not_isGaugeRelated (hP : P.remainder = 0)
    (hQ : Q.remainder = 0) (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction (C s)) (hlet : ∀ s ∈ S,
    ∃ i, C s i ≠ 0)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ¬ IsGaugeRelated (C s) (C t)) (s : {s // s ∈ S}) :
    Q.right s = (P.splitScalar Q s)⁻¹ • P.right s := by
  rw [right_eq_splitScalar_smul hP hQ hirr hlet hsep s,
    ← eq_inv_of_mul_eq_one_right (splitScalar_mul_splitScalar hP hQ hirr hlet hsep s)]

/-- **Uniqueness of split reductions without repeated blocks** (blueprint `prop:asym_uniq_split`,
*Uniqueness of split compressions, bare form*). Two split reductions of the same tensor onto the
same family of nonzero irreducible blocks, no two of which are gauge
related, have reading maps and injections that agree up to one nonzero scalar per block: $\widetilde
W_s = \lambda_s W_s$ and $\widetilde V_s = \lambda_s^{-1} V_s$. -/
theorem exists_left_eq_smul_and_right_eq_inv_smul_of_split (hP : P.remainder = 0)
    (hQ : Q.remainder = 0) (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction (C s)) (hlet : ∀ s ∈ S,
    ∃ i, C s i ≠ 0)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ¬ IsGaugeRelated (C s) (C t)) :
    ∃ c : {s // s ∈ S} → ℂ, ∀ s, c s ≠ 0 ∧ Q.left s = c s • P.left s ∧
      Q.right s = (c s)⁻¹ • P.right s :=
  ⟨P.splitScalar Q, fun s => ⟨splitScalar_ne_zero hP hQ hirr hlet hsep s,
    left_eq_smul_of_split_of_pairwise_not_isGaugeRelated hP hQ hirr hlet hsep s,
    right_eq_smul_of_split_of_pairwise_not_isGaugeRelated hP hQ hirr hlet hsep s⟩⟩

/-- **Split reductions, subspace form** (*The asymmetric fundamental theorem of matrix product
states*, Proposition 6.12). For two split reductions onto the same family of nonzero irreducible
blocks, repeated blocks allowed, the range of `V_b` lies in the sum of
the ranges of the `V_tilde_{b'}` over the slots `b'` whose diagonal block is gauge equivalent to
that of `b` (zero slots are gauge equivalent to each other). Indeed
`V_b = ∑_{b'} V_tilde_{b'} h_{b'b}` with `h = g_tilde g⁻¹`, and by Schur's lemma `h_{b'b} = 0`
unless the two diagonal blocks are gauge equivalent. -/
theorem range_rightCol_le_iSup_range_rightCol (hP : P.remainder = 0) (hQ : Q.remainder = 0)
    (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction (C s)) (hlet : ∀ s ∈ S, ∃ i, C s i ≠ 0)
    (b : BlockIndex S P.z) :
    LinearMap.range (P.rightCol b).mulVecLin ≤
      ⨆ (b' : BlockIndex S Q.z) (_ : IsGaugeRelated (slotTensor C b) (slotTensor C b')),
        LinearMap.range (Q.rightCol b').mulVecLin := by
  have hirr : ∀ {z : ℕ} (c : BlockIndex S z), Matrix.IsIrreducibleAction (slotTensor C c) :=
    fun c => ((isIrreducibleAction_and_pos_iff_isSimpleModule _).2
      (isSimpleModule_slotTensor hirr hlet c)).1
  have hV : P.rightCol b = ∑ b', Q.rightCol b' * blockEntry (P.relativeGauge Q) b' b := by
    rw [rightCol, MultiBlockCompression.gaugeMatrixInv_eq_mul_relativeGauge Q P, Matrix.mul_assoc,
      mul_blockEmbed_eq_sum, Matrix.mul_sum]
    simp only [rightCol, Matrix.mul_assoc]
  rintro _ ⟨u, rfl⟩
  rw [Matrix.mulVecLin_apply, hV, Matrix.sum_mulVec]
  refine Submodule.sum_mem _ fun b' _ => ?_
  by_cases hrel : IsGaugeRelated (slotTensor C b) (slotTensor C b')
  · refine Submodule.mem_iSup_of_mem b' (Submodule.mem_iSup_of_mem hrel ?_)
    exact ⟨blockEntry (P.relativeGauge Q) b' b *ᵥ u, by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩
  · have h0 := eq_zero_of_intertwines_of_not_isGaugeRelated (hirr b) (hirr b')
      (fun i => blockEntry_intertwines hP hQ i b' b) hrel
    rw [h0, Matrix.mul_zero, Matrix.zero_mulVec]
    exact zero_mem _

end MultiBlockCompression

end MPSTensor
