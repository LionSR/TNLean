/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Irreducible.InvariantProjection
public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
import TNLean.MPS.Tensor.DirectSum.InvariantSubspaceDecomp
import Mathlib.Analysis.CStarAlgebra.Classes
import QICLean.Kraus.IrreducibleAction
import Mathlib.Analysis.Matrix.Order

/-!
# Iterated invariant-projection splitting: irreducible block decomposition

This module implements the "iterate until all blocks are irreducible" step from
Cirac–Pérez-García–Schuch–Verstraete, arXiv:1606.00608, lines 201–219
(the display labelled eq:II_Aiplusk1 is at lines 214–218).
It also corresponds to the invariant-subspace splitting used inside
Pérez-García, Verstraete, Wolf, and Cirac, Theorem Th:TIcanonical,
lines 765–833.
The source proof is ordered as follows: lines 765–770 handle spectral-radius
normalization and the full-rank fixed-point gauge; lines 771–783 derive the
invariant support from a singular positive fixed point; lines 785–815 split the
finite-ring trace over that support and its orthogonal complement; lines 816–826
iterate the split and use a non-scalar fixed point to force uniqueness of the
identity fixed point.  This file formalizes only the abstract splitting once an
invariant projection is available; a faithful proof of the full theorem must
also derive that projection from the singular positive fixed-point argument in
lines 771–783 and then compose the dual fixed-point diagonalization in
lines 827–832.

Starting from an arbitrary MPS tensor `A : MPTensor α (Fin D)`, we iteratively apply
`MPSTensor.exists_twoBlock_decomp_of_lowerZero_strict` — which produces two blocks each with
*strictly smaller* bond dimension — until every block is irreducible with respect to invariant
orthogonal projections. Strong induction on `D` guarantees termination.

## Main result

* `MPSTensor.exists_irreducible_blockDecomp`: every tensor is `SameMPV`-equivalent to a
  block-diagonal tensor `toTensorFromBlocks (μ ≡ 1) blocks` whose blocks are all irreducible.

## What is **not** done here

* Periodicity removal / Perron–Frobenius normalization.
* Gauge normalization (CFII, left-canonical gauge).
* Blocking to remove periodicity.
* The positive weights, unital block orientation, diagonal full-rank dual fixed
  points, uniqueness of the identity fixed point, and total bond-dimension bound
  in Pérez-García, Verstraete, Wolf, and Cirac, Theorem Th:TIcanonical,
  lines 742–763.
These are separate steps in the canonical-form construction.

## References

* Cirac–Pérez-García–Schuch–Verstraete, arXiv:1606.00608, lines 201–219,
  with eq:II_Aiplusk1 at lines 214–218.
* Pérez-García, Verstraete, Wolf, and Cirac, Theorem Th:TIcanonical,
  proof lines 765–833.
-/

@[expose] public section

open MPTensor
open scoped Matrix ComplexOrder MatrixOrder BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-! ## Irreducibility definitions

`HasInvariantProj` and `Kraus.IsIrreducibleFamily` are the MPS forms of the finite-family
predicates in `Kraus`. -/

/-- **Irreducibility along an intertwining isomorphism.** If `B` is irreducible and a linear
isomorphism `e` of the bond spaces satisfies `e (A i v) = c • B i (e v)` with `c ≠ 0`, then `A` is
irreducible: `e` carries the subspaces invariant under `A` to subspaces invariant under `B`. -/
theorem isIrreducibleFamily_of_linearEquiv {α : Type*} {n m : ℕ}
    {A : MPTensor α (Fin n)} {B : MPTensor α (Fin m)} (hB : Kraus.IsIrreducibleFamily B)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin m → ℂ)) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ i v, e (A i *ᵥ v) = c • B i *ᵥ e v) : Kraus.IsIrreducibleFamily A := by
  rw [← Kraus.isIrreducibleAction_iff_isIrreducibleFamily] at hB ⊢
  intro W hW
  refine (hB (W.map e.toLinearMap) ?_).imp Submodule.map_eq_bot_iff.mp Submodule.map_eq_top_iff.mp
  rintro i _ ⟨v, hv, rfl⟩
  refine ⟨c⁻¹ • A i *ᵥ v, W.smul_mem _ (hW i v hv), ?_⟩
  change e (c⁻¹ • A i *ᵥ v) = _
  rw [map_smul, h, inv_smul_smul₀ hc]
  rfl

/-- Nonzero scalar rescaling preserves tensor irreducibility. -/
theorem isIrreducibleFamily_smul
    {c : ℂ} (hc : c ≠ 0) {α : Type*} (A : MPTensor α (Fin D))
    (hIrr : Kraus.IsIrreducibleFamily A) :
    Kraus.IsIrreducibleFamily (fun i => c • A i) :=
  isIrreducibleFamily_of_linearEquiv hIrr (.refl ℂ _) hc fun i v ↦ Matrix.smul_mulVec c (A i) v

/-- **Rescaled conjugation preserves tensor irreducibility.** If `B` admits
no nontrivial invariant orthogonal projection, neither does
`c • (X⁻¹ * B v * X)` for an invertible `X` and a nonzero scalar `c`: the matrix `X`
intertwines the two tensors.

This is the normalization step of arXiv:1606.00608, lines 224--225, for the
corner tensors: the rescaled unital gauge of an irreducible corner is again
irreducible. -/
theorem isIrreducibleFamily_smul_conj {α : Type*} (B : MPTensor α (Fin D))
    (hIrr : Kraus.IsIrreducibleFamily B) {X : Matrix (Fin D) (Fin D) ℂ} (hX : IsUnit X)
    {c : ℂ} (hc : c ≠ 0) :
    Kraus.IsIrreducibleFamily (fun v => c • (X⁻¹ * B v * X)) := by
  have hXdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  refine isIrreducibleFamily_of_linearEquiv hIrr
    (Matrix.toLinearEquiv' X (X.invertibleOfIsUnitDet hXdet)) hc fun i v ↦ ?_
  change X *ᵥ (c • (X⁻¹ * B i * X)) *ᵥ v = c • B i *ᵥ X *ᵥ v
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hXdet]

/-! ## Main theorem: iterated irreducible block decomposition -/

omit [Fintype α] in
/-- **Iterated invariant-projection splitting**
(Cirac–Pérez-García–Schuch–Verstraete, arXiv:1606.00608, lines 201–219).

Every MPS tensor `A : MPTensor α (Fin D)` is `SameMPV`-equivalent to a block-diagonal tensor
`toTensorFromBlocks (μ ≡ 1) blocks` whose every block is irreducible (has no nontrivial invariant
orthogonal projection).  The direct-sum construction also gives the structural
dimension identity `∑ k, dim k = D`.

The proof proceeds by strong induction on `D`: in the inductive step, `HasInvariantProj A` gives a
nontrivial invariant projection `P`, which we use via
`exists_twoBlock_decomp_of_lowerZero_strict` to split `A` into two blocks of *strictly smaller*
bond dimension, then apply the induction hypothesis to each block.

**Scope restriction (translation-invariant canonical-form proof step):** This
theorem proves only the recursive invariant-projection splitting from the proof of
Pérez-García, Verstraete, Wolf, and Cirac, Theorem Th:TIcanonical,
lines 771–826. It does not prove the full
source theorem's positive weights, unital normalization, diagonal full-rank dual
fixed points, or final bond-dimension bound; it also does not perform the
dual-map diagonalization of lines 827–832. The remaining source boundary is
recorded in
`docs/paper-gaps/pgvwc07_ti_canonical_form_scope.tex`.
-/
theorem exists_irreducible_blockDecomp [Finite α] (A : MPTensor α (Fin D)) :
    ∃ r : ℕ, ∃ dim : Fin r → ℕ,
    ∃ blocks : (k : Fin r) → MPTensor α (Fin (dim k)),
      (∀ k, Kraus.IsIrreducibleFamily (blocks k)) ∧
      SameMPV A (toTensorFromBlocks (α := α) (μ := fun _ : Fin r => (1 : ℂ)) blocks) ∧
      ∑ k : Fin r, dim k = D := by
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  by_cases hirr : Kraus.IsIrreducibleFamily A
  · refine ⟨1, fun _ => D, fun _ => A, fun _ => hirr, fun N σ => ?_, by simp⟩
    rw [mpv_toTensorFromBlocks_eq_sum]
    simp
  rw [Kraus.IsIrreducibleFamily, not_not] at hirr
  obtain ⟨P, hP, hP0, hP1, hLower⟩ := hirr
  obtain ⟨n, m, hnm, hn, hm, A₁, A₂, hA⟩ :=
    exists_twoBlock_decomp_of_lowerZero_strict A P hP hLower hP0 hP1
  obtain ⟨r₁, dim₁, blocks₁, hirr₁, hA₁, hdim₁⟩ := ih n hn A₁
  obtain ⟨r₂, dim₂, blocks₂, hirr₂, hA₂, hdim₂⟩ := ih m hm A₂
  -- Index the blocks of both summands by the disjoint union of the two index sets.
  let blocks : (s : Fin r₁ ⊕ Fin r₂) → MPTensor α (Fin (Sum.elim dim₁ dim₂ s)) :=
    Sum.rec blocks₁ blocks₂
  let e : Fin (r₁ + r₂) ≃ Fin r₁ ⊕ Fin r₂ := finSumFinEquiv.symm
  refine ⟨r₁ + r₂, fun k => Sum.elim dim₁ dim₂ (e k), fun k => blocks (e k),
    fun k => ?_, fun N σ => ?_, ?_⟩
  · exact Sum.rec (motive := fun s => Kraus.IsIrreducibleFamily (blocks s)) hirr₁ hirr₂ (e k)
  · rw [hA N σ, mpv_twoBlockTensor_eq, hA₁ N σ, hA₂ N σ]
    simp only [mpv_toTensorFromBlocks_eq_sum]
    rw [e.sum_comp fun s => (1 : ℂ) ^ N • mpv (blocks s) σ, Fintype.sum_sum_type]
    rfl
  · rw [e.sum_comp (Sum.elim dim₁ dim₂), Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hdim₁, hdim₂, hnm]

end MPSTensor
