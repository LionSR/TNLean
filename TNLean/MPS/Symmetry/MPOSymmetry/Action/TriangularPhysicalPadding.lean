/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.BoundaryTransport

/-!
# Triangular physical padding of operator and state tensors

An operator tensor occupies the upper-left physical corner of an alphabet
with one additional letter. A state tensor occupies the upper-right physical
column. These embeddings preserve the virtual bonds and turn operator
multiplication and operator action into multiplication of operator tensors.
Every product with a state tensor on the left vanishes.

This is an auxiliary coordinate construction for the fusion and action
tensors of Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, `rawrels`,
`eq:F_symbol2`, and `coupledpent`. It imposes no additional tensor equations.

## Exact decompositions under triangular physical padding

Padding every physical letter of an exact biorthogonal decomposition in the
same upper-left corner or upper-right column preserves the decomposition.
Its index type, multiplicities, analysis matrices, and synthesis matrices are
unchanged. The assertion also includes an empty target index type.

These are coordinate transports of the fusion and action decompositions in
Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, `fusiontensors`,
`eq:orthoW`, `fusiontensors2`, and `eq:orthoV`.
-/

@[expose] public section

section

open scoped Matrix BigOperators Kronecker

namespace MPOTensor

variable {d D D₁ D₂ : ℕ}

/-- Place an operator tensor in the upper-left physical corner, with a zero
last physical row and column. The virtual bond dimension is unchanged. -/
def operatorPhysicalPadding (O : MPOTensor d D) : MPOTensor (d + 1) D :=
  fun (i, j) ↦ Fin.lastCases 0 (fun i ↦ Fin.lastCases 0 (fun j ↦ O (i, j)) j) i

/-- Place a state tensor in the last physical column, above a zero last row.
The virtual bond dimension is unchanged. -/
def statePhysicalPadding (A : MPSTensor d D) : MPOTensor (d + 1) D :=
  fun (i, j) ↦ Fin.lastCases 0 (fun i ↦ Fin.lastCases (A i) (fun _ ↦ 0) j) i

/-- The retained physical corner is the original operator tensor. -/
@[simp] theorem operatorPhysicalPadding_castSucc_castSucc (O : MPOTensor d D)
    (i j : Fin d) : operatorPhysicalPadding O (i.castSucc, j.castSucc) = O (i, j) := by
  simp [operatorPhysicalPadding]

/-- The last physical row of a padded operator vanishes. -/
@[simp] theorem operatorPhysicalPadding_last (O : MPOTensor d D) (j : Fin (d + 1)) :
    operatorPhysicalPadding O (Fin.last d, j) = 0 := by
  simp [operatorPhysicalPadding]

/-- The last physical column of a padded operator vanishes. -/
@[simp] theorem operatorPhysicalPadding_last_right (O : MPOTensor d D)
    (i : Fin (d + 1)) : operatorPhysicalPadding O (i, Fin.last d) = 0 := by
  cases i using Fin.lastCases <;> simp [operatorPhysicalPadding]

/-- The retained part of the last physical column is the original state tensor. -/
@[simp] theorem statePhysicalPadding_castSucc_last (A : MPSTensor d D) (i : Fin d) :
    statePhysicalPadding A (i.castSucc, Fin.last d) = A i := by
  simp [statePhysicalPadding]

/-- Every original physical column of a padded state vanishes. -/
@[simp] theorem statePhysicalPadding_castSucc_right (A : MPSTensor d D)
    (i : Fin (d + 1)) (j : Fin d) : statePhysicalPadding A (i, j.castSucc) = 0 := by
  cases i using Fin.lastCases <;> simp [statePhysicalPadding]

/-- The last physical row of a padded state vanishes. -/
@[simp] theorem statePhysicalPadding_last (A : MPSTensor d D) (j : Fin (d + 1)) :
    statePhysicalPadding A (Fin.last d, j) = 0 := by
  simp [statePhysicalPadding]

/-- Upper-left physical padding preserves operator multiplication, including
the original flattening of the product virtual bond. -/
theorem mulTensor_operatorPhysicalPadding (O : MPOTensor d D₁) (P : MPOTensor d D₂) :
    mulTensor (operatorPhysicalPadding O) (operatorPhysicalPadding P) =
      operatorPhysicalPadding (mulTensor O P) := by
  funext ⟨i, k⟩
  cases i using Fin.lastCases <;> cases k using Fin.lastCases <;>
    simp [mulTensor, Fin.sum_univ_castSucc]

/-- Multiplying a padded operator by a padded state is the padded action
tensor, with the original operator-state virtual bond. -/
theorem mulTensor_operatorPhysicalPadding_statePhysicalPadding
    (O : MPOTensor d D₁) (A : MPSTensor d D₂) :
    mulTensor (operatorPhysicalPadding O) (statePhysicalPadding A) =
      statePhysicalPadding (actTensor O A) := by
  funext ⟨i, k⟩
  cases i using Fin.lastCases <;> cases k using Fin.lastCases <;>
    simp [mulTensor, actTensor, Fin.sum_univ_castSucc]

/-- A padded state followed by a padded operator has no matching physical
contraction index and therefore vanishes. -/
theorem mulTensor_statePhysicalPadding_operatorPhysicalPadding
    (A : MPSTensor d D₁) (O : MPOTensor d D₂) :
    mulTensor (statePhysicalPadding A) (operatorPhysicalPadding O) = 0 := by
  funext i k
  simp [mulTensor, Fin.sum_univ_castSucc]

/-- Two padded states have no matching physical contraction index, so their
operator product vanishes. -/
theorem mulTensor_statePhysicalPadding_statePhysicalPadding
    (A : MPSTensor d D₁) (B : MPSTensor d D₂) :
    mulTensor (statePhysicalPadding A) (statePhysicalPadding B) = 0 := by
  funext i k
  simp [mulTensor, Fin.sum_univ_castSucc]

private theorem isNormal_of_forall_letter {α β : Type*} {A : MPTensor α (Fin D)}
    {B : MPTensor β (Fin D)} (f : α → β) (hB : ∀ i, B (f i) = A i) (hA : Kraus.IsNormal A) :
    Kraus.IsNormal B := by
  obtain rfl : Kraus.reindexPhysical f B = A := funext hB
  obtain ⟨L, hL, hSpan⟩ := hA
  refine ⟨L, hL, top_unique (hSpan.ge.trans (Submodule.span_mono ?_))⟩
  rintro _ ⟨w, rfl⟩
  refine ⟨f ∘ w, ?_⟩
  simp [Kraus.evalWord_reindexPhysical, List.map_ofFn, Function.comp_def]

/-- Retaining every original operator letter preserves normality. -/
theorem isNormal_operatorPhysicalPadding {O : MPOTensor d D} (hO : Kraus.IsNormal O) :
    Kraus.IsNormal (operatorPhysicalPadding O) :=
  isNormal_of_forall_letter (fun q ↦ (q.1.castSucc, q.2.castSucc)) (by simp) hO

/-- Retaining every original state letter preserves normality. -/
theorem isNormal_statePhysicalPadding {A : MPSTensor d D} (hA : Kraus.IsNormal A) :
    Kraus.IsNormal (statePhysicalPadding A) :=
  isNormal_of_forall_letter (fun i ↦ (i.castSucc, Fin.last d)) (by simp) hA

end MPOTensor

end

section

open scoped Matrix BigOperators

namespace MPSTensor.IsBiorthogonalDecomposition

variable {ι : Type*} [Fintype ι] {d D : ℕ} {δ : ι → ℕ}
  {V : ∀ c : ι, Matrix (Fin (δ c)) (Fin D) ℂ}
  {W : ∀ c : ι, Matrix (Fin D) (Fin (δ c)) ℂ}

/-- Upper-left physical padding transports an exact operator decomposition
with precisely the same rectangular analysis and synthesis matrices. -/
theorem operatorPhysicalPadding {O : MPOTensor d D}
    {T : ∀ c : ι, MPOTensor d (δ c)}
    (h : IsBiorthogonalDecomposition O T V W) :
    IsBiorthogonalDecomposition (MPOTensor.operatorPhysicalPadding O)
      (fun c ↦ MPOTensor.operatorPhysicalPadding (T c)) V W where
  retract := h.retract
  orthogonal := h.orthogonal
  letter q := by
    obtain ⟨i, j⟩ := q
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      cases j using Fin.lastCases with
      | last => simp
      | cast j =>
        simpa using h.letter (i, j)

/-- Upper-right physical padding transports an exact state decomposition
with precisely the same rectangular analysis and synthesis matrices. -/
theorem statePhysicalPadding {B : MPSTensor d D}
    {A : ∀ c : ι, MPSTensor d (δ c)}
    (h : IsBiorthogonalDecomposition B A V W) :
    IsBiorthogonalDecomposition (MPOTensor.statePhysicalPadding B)
      (fun c ↦ MPOTensor.statePhysicalPadding (A c)) V W where
  retract := h.retract
  orthogonal := h.orthogonal
  letter q := by
    obtain ⟨i, j⟩ := q
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa using h.letter i
      | cast j => simp

end MPSTensor.IsBiorthogonalDecomposition

end
