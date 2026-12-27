/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Spectrum.Restriction.DirectSum
public import QICLean.ManyBody.Sites.CutMatrix
public import QICLean.Algebra.Matrix.MatrixRankBaseChange

/-!
# Flattening ranks are points of the asymptotic spectrum

A point of Strassen's asymptotic spectrum is a real function of the vectors of the parties `V`
that is monotone under restriction, multiplicative under the tensor product, additive under
the direct sum, and equal to one at the unit vector and to zero at the zero vector. For a set
`D` of parties with `D` and its complement nonempty, the flattening rank across `D`, the rank
`ManyBody.cutRank D ψ` of the coefficient matrix of `ψ` across the cut, is such a point.

Monotonicity holds because a product of maps of the parties is, in the coordinates of the cut,
the Kronecker product of the product over `D` and the product over the other parties.
Multiplicativity is `ManyBody.cutRank_tensor`. Additivity holds because the coefficient matrix
of `ψ ⊕ η` is the sum of the coefficient matrices of `ψ` and of `η`, placed on rows and columns
that do not meet; this uses a party on each side of the cut.

## Main definitions

* `TNLean.Spectrum.IsSpectralPoint` — the points of the asymptotic spectrum.

## Main results

* `TNLean.Spectrum.Restricts.cutRank_le` — the flattening rank is monotone under restriction.
* `TNLean.Spectrum.cutRank_directSum` — the flattening rank is additive under the direct sum.
* `TNLean.Spectrum.cutRank_add_le` — the flattening rank is subadditive.
* `TNLean.Spectrum.isSpectralPoint_cutRank` — the flattening rank across a cut with a party on
  each side is a point of the asymptotic spectrum.
* `TNLean.Spectrum.IsSpectralPoint.map_add_le` — points of the spectrum are subadditive.

## References

* V. Strassen, *The asymptotic spectrum of tensors*, J. reine angew. Math. 384 (1988),
  102–152, §2 and §4 (the spectrum; the flattening ranks as its points).
* M. Christandl, P. Vrana, J. Zuiddam, *Universal points in the asymptotic spectrum of
  tensors*, arXiv:1709.07851, §1.1 (the asymptotic spectrum of `k`-tensors, the flattening
  ranks as gauge points).
-/

@[expose] public section

open Matrix ManyBody
open scoped Kronecker

namespace TNLean.Spectrum

/-! ### Ranks of sums of matrices on separated rows and columns -/

section Rank

variable {m n m₁ m₂ n₁ n₂ : Type*} [Fintype m] [Fintype n] [Fintype m₁] [Fintype m₂]
  [Fintype n₁] [Fintype n₂]

/-- If `U P = P`, `U Q = 0`, `P W = P` and `Q W = 0`, then the rank of `P + Q` is the sum of
the ranks of `P` and `Q`: the two matrices have independent ranges, and `W` separates their
inputs. -/
theorem rank_add_of_mul_eq {P Q : Matrix m n ℂ} (U : Matrix m m ℂ) (W : Matrix n n ℂ)
    (hUP : U * P = P) (hUQ : U * Q = 0) (hPW : P * W = P) (hQW : Q * W = 0) :
    (P + Q).rank = P.rank + Q.rank := by
  have hP : LinearMap.range P.mulVecLin ≤ LinearMap.range (P + Q).mulVecLin := by
    rintro _ ⟨x, rfl⟩
    exact ⟨W *ᵥ x, by simp [mulVec_mulVec, hPW, hQW]⟩
  have hQ : LinearMap.range Q.mulVecLin ≤ LinearMap.range (P + Q).mulVecLin := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x - W *ᵥ x, by simp [mulVec_sub, mulVec_mulVec, hPW, hQW]⟩
  have hle : LinearMap.range (P + Q).mulVecLin ≤
      LinearMap.range P.mulVecLin ⊔ LinearMap.range Q.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, add_mulVec]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hdisj : LinearMap.range P.mulVecLin ⊓ LinearMap.range Q.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨⟨u, rfl⟩, ⟨w, hw⟩⟩
    simp only [mulVecLin_apply] at hw ⊢
    calc P *ᵥ u = U *ᵥ (Q *ᵥ w) := by rw [hw, mulVec_mulVec, hUP]
      _ = 0 := by rw [mulVec_mulVec, hUQ, zero_mulVec]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range P.mulVecLin)
    (LinearMap.range Q.mulVecLin)
  rw [hdisj, finrank_bot, add_zero, ← le_antisymm hle (sup_le hP hQ)] at h
  rw [← finrank_range_mulVecLin (P + Q), ← finrank_range_mulVecLin P,
    ← finrank_range_mulVecLin Q]
  exact h

variable [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n₁] [DecidableEq n₂]

/-- **Ranks add on separated rows and columns.** If `L₁`, `L₂` embed two row spaces
orthogonally and `R₁`, `R₂` embed two column spaces orthogonally, the rank of
`L₁ A R₁ᵀ + L₂ B R₂ᵀ` is the sum of the ranks of `A` and `B`. -/
theorem rank_add_of_orthogonal_embeddings (A : Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ)
    {L₁ : Matrix m m₁ ℂ} {L₂ : Matrix m m₂ ℂ} {R₁ : Matrix n n₁ ℂ} {R₂ : Matrix n n₂ ℂ}
    (hL₁ : L₁ᵀ * L₁ = 1) (hL₂ : L₂ᵀ * L₂ = 1) (hL : L₁ᵀ * L₂ = 0)
    (hR₁ : R₁ᵀ * R₁ = 1) (hR₂ : R₂ᵀ * R₂ = 1) (hR : R₂ᵀ * R₁ = 0) :
    (L₁ * A * R₁ᵀ + L₂ * B * R₂ᵀ).rank = A.rank + B.rank := by
  rw [rank_add_of_mul_eq (L₁ * L₁ᵀ) (R₁ * R₁ᵀ),
    rank_mul_mul_eq_of_mul_eq_one hL₁ hR₁ A, rank_mul_mul_eq_of_mul_eq_one hL₂ hR₂ B]
  · calc L₁ * L₁ᵀ * (L₁ * A * R₁ᵀ) = L₁ * (L₁ᵀ * L₁) * A * R₁ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = L₁ * A * R₁ᵀ := by rw [hL₁, Matrix.mul_one]
  · calc L₁ * L₁ᵀ * (L₂ * B * R₂ᵀ) = L₁ * (L₁ᵀ * L₂) * B * R₂ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hL, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  · calc L₁ * A * R₁ᵀ * (R₁ * R₁ᵀ) = L₁ * A * (R₁ᵀ * R₁) * R₁ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = L₁ * A * R₁ᵀ := by rw [hR₁, Matrix.mul_one]
  · calc L₂ * B * R₂ᵀ * (R₁ * R₁ᵀ) = L₂ * B * (R₂ᵀ * R₁) * R₁ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hR, Matrix.mul_zero, Matrix.zero_mul]

end Rank

variable {V : Type*} [DecidableEq V]

/-- **The flattening rank is subadditive.** -/
theorem cutRank_add_le [Finite V] {X : V → Type*} [∀ v, Finite (X v)] (D : Finset V)
    (ψ η : Config X → ℂ) : cutRank D (ψ + η) ≤ cutRank D ψ + cutRank D η := by
  rw [cutRank, cutMatrix_add]
  exact Matrix.rank_add_le _ _

/-- The unit vector, with a one-point basis at every party, has flattening rank one. -/
theorem cutRank_unit [Finite V] {X : V → Type*} [∀ v, Unique (X v)] (D : Finset V) :
    cutRank D (fun _ : Config X ↦ (1 : ℂ)) = 1 := by
  refine le_antisymm ((cutRank_le_prod_card _).trans_eq ?_) (cutRank_pos fun h ↦ ?_)
  · simp
  · exact one_ne_zero (congrFun h default)

variable [Fintype V]

/-! ### Monotonicity -/

/-- **The flattening rank is monotone under restriction.** A restriction of `ψ` has cut rank
at most that of `ψ` across every set of parties.
Source: Strassen, *The asymptotic spectrum of tensors*, §4; arXiv:1709.07851, §1.1. -/
theorem Restricts.cutRank_le {X Y : V → Type*} [∀ v, Fintype (X v)] [∀ v, Finite (Y v)]
    {ψ : Config X → ℂ} {φ : Config Y → ℂ} (h : Restricts ψ φ) (D : Finset V) :
    cutRank D φ ≤ cutRank D ψ := by
  obtain ⟨A, rfl⟩ := h
  exact cutRank_mulVec_le_of_cutOperator_eq_kronecker (reindex_cutEquiv_piKronecker A) ψ

/-! ### Additivity -/

section DirectSum

variable {X E : V → Type*}

/-- The transposes of the two inclusions of the summands, over the sites of a subtype. -/
private theorem transpose_piKronecker_fromRows_mul {S : Type*} [Fintype S] [DecidableEq S]
    {X E : S → Type*} [∀ s, Fintype (X s)] [∀ s, Fintype (E s)] [∀ s, DecidableEq (X s)]
    [∀ s, DecidableEq (E s)] :
    (piKronecker fun s ↦ (fromRows 1 0 : Matrix (X s ⊕ E s) (X s) ℂ))ᵀ *
        (piKronecker fun s ↦ (fromRows 1 0 : Matrix (X s ⊕ E s) (X s) ℂ)) = 1 ∧
      (piKronecker fun s ↦ (fromRows 0 1 : Matrix (X s ⊕ E s) (E s) ℂ))ᵀ *
        (piKronecker fun s ↦ (fromRows 0 1 : Matrix (X s ⊕ E s) (E s) ℂ)) = 1 ∧
      (Nonempty S → (piKronecker fun s ↦ (fromRows 1 0 : Matrix (X s ⊕ E s) (X s) ℂ))ᵀ *
        (piKronecker fun s ↦ (fromRows 0 1 : Matrix (X s ⊕ E s) (E s) ℂ)) = 0) ∧
      (Nonempty S → (piKronecker fun s ↦ (fromRows 0 1 : Matrix (X s ⊕ E s) (E s) ℂ))ᵀ *
        (piKronecker fun s ↦ (fromRows 1 0 : Matrix (X s ⊕ E s) (X s) ℂ)) = 0) := by
  simp only [transpose_piKronecker, piKronecker_mul, transpose_fromRows, transpose_one,
    transpose_zero, fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add,
    piKronecker_one, true_and]
  exact ⟨fun h ↦ (piKronecker_eq_zero_iff _).mpr ⟨Classical.arbitrary S, rfl⟩,
    fun h ↦ (piKronecker_eq_zero_iff _).mpr ⟨Classical.arbitrary S, rfl⟩⟩

/-- **The flattening rank is additive under the direct sum** across a cut with a party on each
side: the coefficient matrix of `ψ ⊕ η` is block diagonal in the coefficient matrices of `ψ`
and `η`, with further zero rows and columns.
Source: Strassen, *The asymptotic spectrum of tensors*, §4; arXiv:1709.07851, §1.1. -/
theorem cutRank_directSum [∀ v, Finite (X v)] [∀ v, Finite (E v)] {D : Finset V}
    (hD : D.Nonempty) (hD' : Dᶜ.Nonempty) (ψ : Config X → ℂ) (η : Config E → ℂ) :
    cutRank D (directSum ψ η) = cutRank D ψ + cutRank D η := by
  classical
  let _ (v : V) : Fintype (X v) := Fintype.ofFinite (X v)
  let _ (v : V) : Fintype (E v) := Fintype.ofFinite (E v)
  have : Nonempty {v // v ∈ D} := hD.to_subtype
  have : Nonempty {v // v ∉ D} := by
    obtain ⟨v, hv⟩ := hD'
    exact ⟨⟨v, Finset.mem_compl.mp hv⟩⟩
  obtain ⟨hL₁, hL₂, hL, -⟩ := transpose_piKronecker_fromRows_mul (S := {v // v ∈ D})
    (X := fun s ↦ X s.val) (E := fun s ↦ E s.val)
  obtain ⟨hR₁, hR₂, -, hR⟩ := transpose_piKronecker_fromRows_mul (S := {v // v ∉ D})
    (X := fun s ↦ X s.val) (E := fun s ↦ E s.val)
  rw [cutRank, directSum_eq_piKronecker_mulVec, cutMatrix_add,
    cutMatrix_mulVec_of_cutOperator_eq_kronecker (reindex_cutEquiv_piKronecker _),
    cutMatrix_mulVec_of_cutOperator_eq_kronecker (reindex_cutEquiv_piKronecker _)]
  exact rank_add_of_orthogonal_embeddings _ _ hL₁ hL₂ (hL ‹_›) hR₁ hR₂ (hR ‹_›)

end DirectSum

/-! ### Points of the asymptotic spectrum -/

universe u

/-- **A point of the asymptotic spectrum** of the vectors of the parties `V`: a real function
of the vectors on all finite basis types that is monotone under restriction, multiplicative
under the tensor product, additive under the direct sum, equal to one at the unit vector with
a one-point basis at every party, and zero at the zero vector.
Source: Strassen, *The asymptotic spectrum of tensors*, §2; arXiv:1709.07851, §1.1. -/
structure IsSpectralPoint
    (F : ∀ {X : V → Type u} [∀ v, Fintype (X v)], (Config X → ℂ) → ℝ) : Prop where
  /-- A restriction has a smaller value. -/
  mono {X Y : V → Type u} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {ψ : Config X → ℂ}
    {φ : Config Y → ℂ} : Restricts ψ φ → F φ ≤ F ψ
  /-- The value of a tensor product is the product of the values. -/
  map_tensor {X E : V → Type u} [∀ v, Fintype (X v)] [∀ v, Fintype (E v)] (ψ : Config X → ℂ)
    (η : Config E → ℂ) : F (tensor ψ η) = F ψ * F η
  /-- The value of a direct sum is the sum of the values. -/
  map_directSum {X E : V → Type u} [∀ v, Fintype (X v)] [∀ v, Fintype (E v)]
    (ψ : Config X → ℂ) (η : Config E → ℂ) : F (directSum ψ η) = F ψ + F η
  /-- The unit vector has value one. -/
  map_unit : F (fun _ : Config (fun _ : V ↦ PUnit.{u + 1}) ↦ (1 : ℂ)) = 1
  /-- The zero vector has value zero. -/
  map_zero {X : V → Type u} [∀ v, Fintype (X v)] : F (0 : Config X → ℂ) = 0

/-- **Points of the spectrum are subadditive**: the sum of two vectors of the same space is a
restriction of their direct sum. -/
theorem IsSpectralPoint.map_add_le
    {F : ∀ {X : V → Type u} [∀ v, Fintype (X v)], (Config X → ℂ) → ℝ} (hF : IsSpectralPoint F)
    {X : V → Type u} [∀ v, Fintype (X v)] (ψ η : Config X → ℂ) : F (ψ + η) ≤ F ψ + F η :=
  (hF.mono (restricts_directSum_add ψ η)).trans_eq (hF.map_directSum ψ η)

/-- The value of a point of the spectrum at a tensor product of restrictions. -/
theorem IsSpectralPoint.le_mul_of_restricts_tensor
    {F : ∀ {X : V → Type u} [∀ v, Fintype (X v)], (Config X → ℂ) → ℝ} (hF : IsSpectralPoint F)
    {X E Y : V → Type u} [∀ v, Fintype (X v)] [∀ v, Fintype (E v)] [∀ v, Fintype (Y v)]
    {ψ : Config X → ℂ} {η : Config E → ℂ} {φ : Config Y → ℂ}
    (h : Restricts (tensor ψ η) φ) : F φ ≤ F ψ * F η :=
  (hF.mono h).trans_eq (hF.map_tensor ψ η)

/-- **The flattening rank is a point of the asymptotic spectrum**, for a cut with a party on
each side. Source: Strassen, *The asymptotic spectrum of tensors*, §4; arXiv:1709.07851,
§1.1. -/
theorem isSpectralPoint_cutRank {D : Finset V} (hD : D.Nonempty) (hD' : Dᶜ.Nonempty) :
    IsSpectralPoint (V := V) (fun {X : V → Type u} [∀ v, Fintype (X v)] (ψ : Config X → ℂ) ↦
      (cutRank D ψ : ℝ)) where
  mono h := Nat.cast_le.mpr (h.cutRank_le D)
  map_tensor ψ η := by
    rw [← Nat.cast_mul, ← cutRank_tensor]
    rfl
  map_directSum ψ η := by rw [cutRank_directSum hD hD', Nat.cast_add]
  map_unit := by rw [cutRank_unit, Nat.cast_one]
  map_zero := by
    intro X _
    rw [cutRank_eq_zero_iff.mpr rfl, Nat.cast_zero]

end TNLean.Spectrum
