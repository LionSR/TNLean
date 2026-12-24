/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Unitary.MatrixIsometryEntries
public import QICLean.Channel.KrausMap.KrausRepresentation
public import QICLean.Kraus.MixedMap.Basic
public import QICLean.Kraus.Transfer
public import TNLean.MPS.Tensor.Physical.PhysicalRotation
public import TNLean.MPS.Tensor.Gauge.FiniteLength
public import TNLean.MPS.Transfer.Irreducible.Periodic
public import QICLean.Algebra.Combinatorics.FinSumPermutation

/-!
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Periodic applications of the fundamental theorem

This module contains the physical-rotation preservation lemmas used by the
applications in arXiv:1708.00029, Section 4: unitary rotation of the physical
index preserves transfer maps, rectangular mixed transfer maps, left-canonical
normalization, irreducibility, periodicity, and irreducible form II structure.

The symmetry corollary of arXiv:1708.00029, Section 4.2, lines 834--845, is
`exists_diagonal_unitary_of_irreducibleForm_physical_symmetry` in
`TNLean/MPS/FundamentalTheorem/Refinement/PhysicalSymmetry.lean`.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

noncomputable section

variable {α : Type*} [Fintype α] {d D : ℕ}

/-! ### Transfer map preservation under rotation -/

/-- The transfer map is invariant under unitary rotation of the physical index:
`E_{rotatePhysical u A} = E_A` when `u * uᴴ = 1`.

This follows from unitary freedom of the Kraus representation (Theorem 2.1(4),
Wolf *Quantum Channels & Operations*). -/
theorem transferMap_rotatePhysical [DecidableEq α] (A : MPTensor α (Fin D)) (u : Matrix α α ℂ)
    (hu : u * uᴴ = 1) :
    Kraus.mapLM (rotatePhysical u A) = Kraus.mapLM A := by
  ext X : 1
  simp only [Kraus.transferMap_apply, rotatePhysical_apply]
  exact kraus_same_map_of_isometry_combination _ A u (mul_eq_one_comm.mp hu) (fun _ => rfl) X

/-- A common unitary rotation of the physical index leaves the rectangular
mixed transfer map unchanged. -/
theorem mixedMapLM_rotatePhysical [DecidableEq α] {D₁ D₂ : ℕ}
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (u : Matrix α α ℂ) (hu : u * uᴴ = 1) :
    Kraus.mixedMapLM (rotatePhysical u A) (rotatePhysical u B) =
      Kraus.mixedMapLM A B := by
  ext X : 1
  simp only [Kraus.mixedMapLM_apply, rotatePhysical_apply]
  have hu' : uᴴ * u = 1 := mul_eq_one_comm.mp hu
  have hU : ∀ j k : α,
      ∑ i : α, starRingEnd ℂ (u i j) * u i k = if j = k then 1 else 0 := by
    intro j k
    exact Matrix.sum_star_mul_eq_ite_of_conjTranspose_mul_eq_one u hu' j k
  have star_eq : ∀ (c : ℂ), star c = starRingEnd ℂ c := fun _ => rfl
  simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_eq,
    Matrix.sum_mul, Matrix.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  have factor : ∀ k : α,
      ∑ i : α, (u i j * starRingEnd ℂ (u i k)) •
          (A j * X * (B k)ᴴ) =
        (if k = j then (1 : ℂ) else 0) • (A j * X * (B k)ᴴ) := by
    intro k
    rw [← Finset.sum_smul]
    convert congrArg (fun c : ℂ => c • (A j * X * (B k)ᴴ)) (hU k j) using 1
    simp [mul_comm]
  have hExpand :
      (∑ k : α, ∑ i : α,
        u i j • A j * X * starRingEnd ℂ (u i k) • (B k)ᴴ) =
      ∑ k : α, ∑ i : α,
        (u i j * starRingEnd ℂ (u i k)) • (A j * X * (B k)ᴴ) := by
    refine Finset.sum_congr₂ fun k _ i _ ↦ ?_
    ext a b
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hExpand]
  simp only [factor, ite_smul, one_smul, zero_smul]
  simp [Finset.mem_univ]

/-! ### Left-canonical preservation under rotation -/

/-- Left-canonical normalization is preserved by unitary rotation of the physical
index. The proof mirrors `kraus_same_map_of_isometry_combination` for the adjoint
channel: expand, swap sums, apply orthogonality, collapse. -/
theorem isLeftCanonical_rotatePhysical [DecidableEq α]
    (A : MPTensor α (Fin D)) (u : Matrix α α ℂ)
    (hu : u * uᴴ = 1) (hA : IsLeftCanonical A) :
    IsLeftCanonical (rotatePhysical u A) := by
  unfold IsLeftCanonical Kraus.IsTP at *
  simp only [rotatePhysical_apply]
  have hu' : uᴴ * u = 1 := mul_eq_one_comm.mp hu
  have hU : ∀ j k : α,
      ∑ i : α, starRingEnd ℂ (u i j) * u i k = if j = k then 1 else 0 := by
    intro j k
    exact Matrix.sum_star_mul_eq_ite_of_conjTranspose_mul_eq_one u hu' j k
  have star_eq : ∀ (c : ℂ), star c = starRingEnd ℂ c := fun _ => rfl
  -- Suffices: show the expanded sum equals ∑_j A_j† A_j
  suffices h : ∑ i : α, (∑ j : α, u i j • A j)ᴴ * (∑ k : α, u i k • A k) =
      ∑ j : α, (A j)ᴴ * A j by rw [h, hA]
  -- Expand to triple sum: ∑_i ∑_j ∑_k (conj u_{ij} * u_{ik}) • (A_j† * A_k)
  simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_eq,
    Matrix.sum_mul, Matrix.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  -- Rearrange sums, apply orthogonality, collapse
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm]
  have factor : ∀ y : α,
      ∑ x : α, ((starRingEnd ℂ) (u x j) * u x y) • ((A j)ᴴ * A y) =
      (if j = y then (1 : ℂ) else 0) • ((A j)ᴴ * A y) := by
    intro y; rw [← Finset.sum_smul, hU j y]
  simp only [factor, ite_smul, one_smul, zero_smul]
  simp [Finset.mem_univ]

/-! ### Irreducibility preservation under rotation -/

/-- `Kraus.IsIrreducibleFamily` is preserved by unitary rotation of the physical index.

If `P` were a nontrivial invariant projection for `rotatePhysical u A`, then
multiplying the invariance condition by `conj(u_{ik})` and summing over `i`
yields `(1-P) A_k P = 0` via the orthogonality `uᴴ u = 1`, so `P` would also
be invariant for `A`, contradicting irreducibility. -/
theorem isIrreducibleFamily_rotatePhysical [DecidableEq α]
    (A : MPTensor α (Fin D)) (u : Matrix α α ℂ)
    (hu : u * uᴴ = 1) (hA : Kraus.IsIrreducibleFamily A) :
    Kraus.IsIrreducibleFamily (rotatePhysical u A) := by
  intro ⟨P, hProj, hNe0, hNe1, hInv⟩
  apply hA
  refine ⟨P, hProj, hNe0, hNe1, ?_⟩
  intro k
  have hu' : uᴴ * u = 1 := mul_eq_one_comm.mp hu
  have hU : ∀ j k : α,
      ∑ i : α, starRingEnd ℂ (u i j) * u i k = if j = k then 1 else 0 := by
    intro j k
    exact Matrix.sum_star_mul_eq_ite_of_conjTranspose_mul_eq_one u hu' j k
  -- Distribute (1-P)*_*P through the sum in the invariance condition
  have hInv' : ∀ i : α, ∑ j : α, u i j • ((1 - P) * A j * P) = 0 := by
    intro i
    have hi := hInv i
    simp only [rotatePhysical_apply] at hi
    rw [show (1 - P) * (∑ j : α, u i j • A j) * P =
        ∑ j : α, u i j • ((1 - P) * A j * P) from by
      simp_rw [Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc]] at hi
    exact hi
  -- Express (1-P) A_k P via orthogonality as a weighted sum that vanishes
  calc (1 - P) * A k * P
      = ∑ j : α, (if k = j then (1 : ℂ) else 0) • ((1 - P) * A j * P) := by
        simp [ite_smul, Finset.mem_univ]
    _ = ∑ j : α, (∑ i : α, (starRingEnd ℂ) (u i k) * u i j) •
          ((1 - P) * A j * P) := by
        apply Finset.sum_congr rfl; intro j _; congr 1; exact (hU k j).symm
    _ = ∑ i : α, (starRingEnd ℂ) (u i k) •
          (∑ j : α, u i j • ((1 - P) * A j * P)) := by
        simp only [Finset.sum_smul, smul_smul, Finset.smul_sum]; exact Finset.sum_comm
    _ = 0 := by simp_rw [hInv', smul_zero, Finset.sum_const_zero]

/-! ### Periodicity preservation under rotation -/

/-- `IsPeriodic m A` is preserved by unitary rotation: the transfer map (hence
its peripheral spectrum) is unchanged, left-canonical is preserved, and
irreducibility is preserved. -/
theorem isPeriodic_rotatePhysical [DecidableEq α] (m : ℕ) (A : MPTensor α (Fin D))
    (u : Matrix α α ℂ)
    (hu : u * uᴴ = 1) (hA : IsPeriodic m A) :
    IsPeriodic m (rotatePhysical u A) where
  irreducible := isIrreducibleFamily_rotatePhysical A u hu hA.irreducible
  leftCanonical := isLeftCanonical_rotatePhysical A u hu hA.leftCanonical
  period_pos := hA.period_pos
  peripheral_eq := by rw [transferMap_rotatePhysical A u hu]; exact hA.peripheral_eq

/-! ### SameMPV preservation under rotation -/

/-- Strengthened induction: for any prefix word `p`, the trace of
`Kraus.evalWord A p * Kraus.evalWord (rotatePhysical M A) w` equals the corresponding
expression with `B`. This generalises the `coeff` equality needed for
`sameMPV_rotatePhysical`. -/
private lemma trace_evalWord_rotatePhysical_prefix {D₁ D₂ : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ)
    (A : MPSTensor d D₁) (B : MPSTensor d D₂)
    (h : ∀ w : List (Fin d), coeff A w = coeff B w)
    (p : List (Fin d)) :
    ∀ w : List (Fin d),
      Matrix.trace (Kraus.evalWord A p * Kraus.evalWord (rotatePhysical M A) w) =
      Matrix.trace (Kraus.evalWord B p * Kraus.evalWord (rotatePhysical M B) w) := by
  intro w
  induction w generalizing p with
  | nil => simp only [Kraus.evalWord_nil, mul_one, coeff_eq] at *; exact h p
  | cons i w ih =>
    simp only [Kraus.evalWord_cons, rotatePhysical_apply]
    -- Auxiliary: expand trace(prefix * (∑ j, M i j • C j) * tail) as
    -- ∑ j, M i j * trace(Kraus.evalWord C (p ++ [j]) * tail)
    have expand : ∀ {D' : ℕ} (C : MPSTensor d D'),
        Matrix.trace (Kraus.evalWord C p * ((∑ j : Fin d, M i j • C j) *
          Kraus.evalWord (rotatePhysical M C) w)) =
        ∑ j : Fin d, M i j * Matrix.trace (Kraus.evalWord C (p ++ [j]) *
          Kraus.evalWord (rotatePhysical M C) w) := by
      intro D' C
      rw [← Matrix.mul_assoc, Matrix.mul_sum]
      simp_rw [mul_smul_comm, Matrix.sum_mul, smul_mul_assoc,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      congr 1; funext j; congr 1; congr 1
      rw [Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil, mul_one]
    rw [expand A, expand B]
    congr 1; funext j; congr 1
    exact ih (p ++ [j])

/-- If `A` and `B` generate the same MPV family, so do their physical-index
rotations `rotatePhysical M A` and `rotatePhysical M B`.

The proof uses a strengthened induction with an arbitrary prefix word,
reducing each step to the `SameMPV` hypothesis via word concatenation. -/
theorem sameMPV_rotatePhysical {D₁ D₂ : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (A : MPSTensor d D₁) (B : MPSTensor d D₂) (h : SameMPV A B) :
    SameMPV (rotatePhysical M A) (rotatePhysical M B) := by
  -- Convert SameMPV to coeff-level equality for all words
  have hcoeff : ∀ w : List (Fin d), coeff A w = coeff B w := by
    intro w
    have := h w.length w.get
    simp only [mpv_eq] at this
    rwa [List.ofFn_get] at this
  intro N σ
  simp only [mpv_eq, coeff_eq]
  -- Apply the prefix lemma with empty prefix
  have := trace_evalWord_rotatePhysical_prefix M A B hcoeff [] (List.ofFn σ)
  simpa [Kraus.evalWord_nil] using this

/-! ### Irreducible form preservation under rotation -/

/-- Physical-index rotation distributes over the block-diagonal sum:
`rotatePhysical M (toTensorFromBlocks μ A) =
  toTensorFromBlocks μ (fun k => rotatePhysical M (A k))`.

This follows from linearity of `blockDiagonal'` and `smul` through finite
sums. -/
theorem rotatePhysical_toTensorFromBlocks {r : ℕ} {dim : Fin r → ℕ}
    (M : Matrix α α ℂ) (μ : Fin r → ℂ)
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) :
    rotatePhysical M (toTensorFromBlocks (α := α) μ A) =
    toTensorFromBlocks (α := α) μ (fun k => rotatePhysical M (A k)) := by
  funext i; ext a b
  simp only [rotatePhysical_apply, toTensorFromBlocks, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.blockDiagonal'_apply, smul_eq_mul]
  split
  next h =>
    rw [Finset.mul_sum]; congr 1; funext j; ring
  next h =>
    simp [mul_zero, Finset.sum_const_zero]

/-- `IsIrreducibleForm` is preserved by unitary rotation of the physical index.

The rotated tensor uses the same block structure (r, dim, μ, period) with
rotated blocks `fun k => rotatePhysical u (hA.blocks k)`. Each block remains
periodic by `isPeriodic_rotatePhysical`, and the `SameMPV` condition transfers
via `sameMPV_rotatePhysical` and `rotatePhysical_toTensorFromBlocks`. -/
noncomputable def isIrreducibleForm_rotatePhysical (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ) (hu : u * uᴴ = 1) (hA : IsIrreducibleForm A) :
    IsIrreducibleForm (rotatePhysical u A) where
  r := hA.r
  dim := hA.dim
  blocks := fun k => rotatePhysical u (hA.blocks k)
  μ := hA.μ
  period := hA.period
  periodic := fun k => isPeriodic_rotatePhysical _ _ u hu (hA.periodic k)
  weight_pos := hA.weight_pos
  sameMPV := by
    have h1 := sameMPV_rotatePhysical u A (toTensorFromBlocks hA.μ hA.blocks) hA.sameMPV
    have h2 := rotatePhysical_toTensorFromBlocks u hA.μ hA.blocks
    intro N σ; rw [h1 N σ, ← h2]

end

end MPSTensor
