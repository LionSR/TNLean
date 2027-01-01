/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.ComplexPower
public import QICLean.ManyBody.Sites.RegionState

/-!
# Recovering one band from its two neighbours

Write the channel adjoining a band in the form `Y ↦ K (Y ⊗ 1) Kᴴ`. Its
trace preservation is the partial-trace identity for `Kᴴ K`. The rotated
Petz formula below produces just such a matrix, and the placement lemma
expresses it as two factors in the interpolation product.
-/

@[expose] public section

open Matrix Complex ManyBody ManyBody.GlobalMarkov
open scoped Kronecker ComplexOrder

namespace TNLean.PEPS.TorusCover

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {S B : Finset V}

/-- Adjoining `B` to a state on `S` by tensoring with the identity and
conjugating by this matrix preserves trace. -/
def IsInsertion (h : Disjoint S B)
    (K : Matrix (RegionConfig X (S ∪ B)) (RegionConfig X (S ∪ B)) ℂ) : Prop :=
  restrictLeft h (Kᴴ * K) = 1

/-- Rotated Petz matrix for the map from `S` to `S ∪ B`.
The input dimension does not change when extra spectator sites are present. -/
noncomputable def insertion (h : Disjoint S B)
    (ρ : Matrix (RegionConfig X (S ∪ B)) (RegionConfig X (S ∪ B)) ℂ)
    (ν : Matrix (RegionConfig X S) (RegionConfig X S) ℂ) (z : ℂ) :
    Matrix (RegionConfig X (S ∪ B)) (RegionConfig X (S ∪ B)) ℂ :=
  let e := regionUnionEquiv (β := X) h
  posDefPow ρ (z * (1 / 2)) * reindex e.symm e.symm
    (posDefPow ν (z * (-(1 / 2))) ⊗ₖ (1 : Matrix (RegionConfig X B) (RegionConfig X B) ℂ))

variable {ρ : Matrix (RegionConfig X (S ∪ B)) (RegionConfig X (S ∪ B)) ℂ}
  {ν : Matrix (RegionConfig X S) (RegionConfig X S) ℂ}

private theorem half_add_star {z : ℂ} (hz : z.re = 1) :
    star (z * (1 / 2)) + z * (1 / 2) = 1 := by
  apply Complex.ext <;> simp [hz]
  norm_num

private theorem normalize {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hm : M.PosDef) {z : ℂ} (hz : z.re = 1) :
    (posDefPow M (z * (-(1 / 2))))ᴴ * M * posDefPow M (z * (-(1 / 2))) = 1 := by
  nth_rw 2 [← posDefPow_one hm]
  rw [posDefPow_conjTranspose, ← posDefPow_add, ← posDefPow_add,
    mul_neg, star_neg, show -(star (z * (1 / 2))) + 1 + -(z * (1 / 2)) = 0 by
      have he := half_add_star hz
      grind, posDefPow_zero]

theorem isInsertion_insertion (h : Disjoint S B) (hρ : ρ.PosDef) (hν : ν.PosDef)
    (hc : restrictLeft h ρ = ν) {z : ℂ} (hz : z.re = 1) :
    IsInsertion h (insertion h ρ ν z) := by
  let e := regionUnionEquiv (β := X) h
  let A := posDefPow ν (z * (-(1 / 2)))
  let I' := (1 : Matrix (RegionConfig X B) (RegionConfig X B) ℂ)
  have he : (posDefPow ρ (z * (1 / 2)))ᴴ * posDefPow ρ (z * (1 / 2)) = ρ := by
    rw [posDefPow_conjTranspose, ← posDefPow_add, half_add_star hz, posDefPow_one hρ]
  unfold IsInsertion
  change restrictLeft h ((posDefPow ρ (z * (1 / 2)) * reindex e.symm e.symm (A ⊗ₖ I'))ᴴ *
    (posDefPow ρ (z * (1 / 2)) * reindex e.symm e.symm (A ⊗ₖ I'))) = 1
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (posDefPow _ _)ᴴ, he,
    ← Matrix.mul_assoc, restrictLeft]
  change partialTraceRight ((_ * ρ * _).submatrix e.symm e.symm) = 1
  rw [← submatrix_mul_equiv _ _ _ e.symm, ← submatrix_mul_equiv _ _ _ e.symm,
    ← conjTranspose_submatrix, reindex_apply, submatrix_submatrix]
  simp only [Equiv.symm_symm, Equiv.self_comp_symm, submatrix_id_id, conjTranspose_kronecker,
    I', conjTranspose_one]
  rw [partialTraceRight_mul_kronecker_one, partialTraceRight_kronecker_one_mul]
  change Aᴴ * restrictLeft h ρ * A = 1
  rw [hc]
  exact normalize hν hz

theorem place_insertion (h : Disjoint S B) (hρ : ρ.IsHermitian) (hν : ν.IsHermitian) (z : ℂ) :
    place (S ∪ B) (insertion h ρ ν z) =
      posDefPow (place (S ∪ B) ρ) (z * (1 / 2)) * posDefPow (place S ν) (z * (-(1 / 2))) := by
  unfold insertion
  rw [place_mul, place_union_kronecker h, place_one, Matrix.mul_one, place_posDefPow _ hρ,
    place_posDefPow _ hν]

end TNLean.PEPS.TorusCover
