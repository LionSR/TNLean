/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Spectrum.Restriction.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The direct sum of vectors of several parties

The direct sum `ψ ⊕ η` of a vector `ψ ∈ ⊗_v ℂ^{X v}` and a vector `η ∈ ⊗_v ℂ^{E v}` is the
vector of `⊗_v ℂ^{X v ⊕ E v}` whose coefficient at a configuration with all entries in the
first summands is the coefficient of `ψ`, whose coefficient at a configuration with all entries
in the second summands is the coefficient of `η`, and which vanishes at every mixed
configuration. It is the sum of the images of `ψ` and `η` under the products of the inclusions
`ℂ^{X v} → ℂ^{X v ⊕ E v}` and `ℂ^{E v} → ℂ^{X v ⊕ E v}`.

Restriction is compatible with the direct sum, each summand is a restriction of the direct
sum, and the sum of two vectors of the same space is a restriction of their direct sum.

With no party there is one configuration, which has all its entries in the first summands and
all its entries in the second; the direct sum is then the sum of the two coefficients. The
statements that fail for this convention assume a party.

## Main definitions

* `TNLean.Spectrum.directSum` — the direct sum of two vectors.

## Main results

* `TNLean.Spectrum.directSum_eq_piKronecker_mulVec` — the direct sum through the inclusions.
* `TNLean.Spectrum.Restricts.directSum` — restriction is compatible with the direct sum.
* `TNLean.Spectrum.restricts_directSum_left`, `TNLean.Spectrum.restricts_directSum_right` —
  the summands are restrictions of the direct sum.
* `TNLean.Spectrum.restricts_directSum_add` — a sum is a restriction of the direct sum.

## References

* V. Strassen, *The asymptotic spectrum of tensors*, J. reine angew. Math. 384 (1988),
  102–152, §2 (restriction, direct sum and tensor product of tensors).
* M. Christandl, P. Vrana, J. Zuiddam, *Universal points in the asymptotic spectrum of
  tensors*, arXiv:1709.07851, §1.1.
-/

@[expose] public section

open Matrix ManyBody

namespace TNLean.Spectrum

variable {V : Type*} [Fintype V] [DecidableEq V] {X E Y F : V → Type*}

/-- **Direct sum.** The vector `ψ ⊕ η` on the basis types `X v ⊕ E v`: the coefficient of `ψ`
at a configuration in the first summands, the coefficient of `η` at a configuration in the
second summands, and zero at a mixed configuration. With no party it is the sum of the two
coefficients. Source: Strassen, *The asymptotic spectrum of tensors*, §2. -/
def directSum (ψ : Config X → ℂ) (η : Config E → ℂ) : Config (fun v ↦ X v ⊕ E v) → ℂ :=
  fun w ↦ (if h : ∀ v, (w v).isLeft then ψ (fun v ↦ (w v).getLeft (h v)) else 0) +
    (if h : ∀ v, (w v).isRight then η (fun v ↦ (w v).getRight (h v)) else 0)

omit [DecidableEq V] in
/-- The direct sum at a configuration in the first summands. -/
@[simp] theorem directSum_inl [Nonempty V] (ψ : Config X → ℂ) (η : Config E → ℂ)
    (x : Config X) : directSum ψ η (fun v ↦ Sum.inl (x v)) = ψ x := by
  simp [directSum]

omit [DecidableEq V] in
/-- The direct sum at a configuration in the second summands. -/
@[simp] theorem directSum_inr [Nonempty V] (ψ : Config X → ℂ) (η : Config E → ℂ)
    (e : Config E) : directSum ψ η (fun v ↦ Sum.inr (e v)) = η e := by
  simp [directSum]

omit [DecidableEq V] in
/-- The direct sum vanishes at a mixed configuration. -/
theorem directSum_apply_of_mixed (ψ : Config X → ℂ) (η : Config E → ℂ)
    {w : Config fun v ↦ X v ⊕ E v} {a b : V} (ha : (w a).isLeft) (hb : (w b).isRight) :
    directSum ψ η w = 0 := by
  have h₁ : ¬ ∀ v, (w v).isLeft := fun h ↦ by
    have hb' := h b
    cases hw : w b <;> simp [hw] at hb hb'
  have h₂ : ¬ ∀ v, (w v).isRight := fun h ↦ by
    have ha' := h a
    cases hw : w a <;> simp [hw] at ha ha'
  simp [directSum, h₁, h₂]

omit [DecidableEq V] in
@[simp] theorem directSum_zero_zero :
    directSum (0 : Config X → ℂ) (0 : Config E → ℂ) = 0 := by
  funext w
  simp [directSum]

/-! ### The direct sum through the inclusions of the summands -/

variable [∀ v, Fintype (X v)] [∀ v, Fintype (E v)]

/-- A product of maps into the first summands, applied to a vector, is the image of the vector
under the product of the maps, placed on the configurations in the first summands. -/
theorem piKronecker_fromRows_zero_right_mulVec (A : ∀ v, Matrix (Y v) (X v) ℂ)
    (ψ : Config X → ℂ) (w : Config fun v ↦ Y v ⊕ F v) :
    (piKronecker (fun v ↦ (fromRows (A v) 0 : Matrix (Y v ⊕ F v) (X v) ℂ)) *ᵥ ψ) w =
      if h : ∀ v, (w v).isLeft then (piKronecker A *ᵥ ψ) (fun v ↦ (w v).getLeft (h v))
      else 0 := by
  simp only [mulVec, dotProduct, piKronecker_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun x _ ↦ congrArg (· * ψ x) ?_
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    obtain ⟨y, hy⟩ := Sum.isLeft_iff.mp (h v)
    simp [hy]
  · obtain ⟨v, hv⟩ := not_forall.mp h
    obtain ⟨e, he⟩ := Sum.isRight_iff.mp (by simpa using hv)
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ v), zero_mul]
    simp [he]

/-- A product of maps into the second summands, applied to a vector, is the image of the vector
under the product of the maps, placed on the configurations in the second summands. -/
theorem piKronecker_fromRows_zero_left_mulVec (B : ∀ v, Matrix (F v) (E v) ℂ)
    (η : Config E → ℂ) (w : Config fun v ↦ Y v ⊕ F v) :
    (piKronecker (fun v ↦ (fromRows 0 (B v) : Matrix (Y v ⊕ F v) (E v) ℂ)) *ᵥ η) w =
      if h : ∀ v, (w v).isRight then (piKronecker B *ᵥ η) (fun v ↦ (w v).getRight (h v))
      else 0 := by
  simp only [mulVec, dotProduct, piKronecker_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun x _ ↦ congrArg (· * η x) ?_
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    obtain ⟨y, hy⟩ := Sum.isRight_iff.mp (h v)
    simp [hy]
  · obtain ⟨v, hv⟩ := not_forall.mp h
    obtain ⟨e, he⟩ := Sum.isLeft_iff.mp (by simpa using hv)
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ v), zero_mul]
    simp [he]

/-- The direct sum of the images of two vectors under products of maps is the sum of their
images under the products of the maps into the two summands. -/
theorem directSum_piKronecker_mulVec (A : ∀ v, Matrix (Y v) (X v) ℂ)
    (B : ∀ v, Matrix (F v) (E v) ℂ) (ψ : Config X → ℂ) (η : Config E → ℂ) :
    directSum (piKronecker A *ᵥ ψ) (piKronecker B *ᵥ η) =
      piKronecker (fun v ↦ (fromRows (A v) 0 : Matrix (Y v ⊕ F v) (X v) ℂ)) *ᵥ ψ +
        piKronecker (fun v ↦ (fromRows 0 (B v) : Matrix (Y v ⊕ F v) (E v) ℂ)) *ᵥ η := by
  funext w
  rw [Pi.add_apply, piKronecker_fromRows_zero_right_mulVec,
    piKronecker_fromRows_zero_left_mulVec]
  rfl

/-- The direct sum is the sum of the images of the two vectors under the products of the
inclusions of the summands. -/
theorem directSum_eq_piKronecker_mulVec [∀ v, DecidableEq (X v)] [∀ v, DecidableEq (E v)]
    (ψ : Config X → ℂ) (η : Config E → ℂ) :
    directSum ψ η =
      piKronecker (fun v ↦ (fromRows 1 0 : Matrix (X v ⊕ E v) (X v) ℂ)) *ᵥ ψ +
        piKronecker (fun v ↦ (fromRows 0 1 : Matrix (X v ⊕ E v) (E v) ℂ)) *ᵥ η := by
  rw [← directSum_piKronecker_mulVec, piKronecker_one, piKronecker_one, one_mulVec, one_mulVec]

/-- A product of maps of the summands applied to a direct sum: each vector is sent by the
product of the restrictions of the maps to its summands. -/
theorem piKronecker_mulVec_directSum [∀ v, DecidableEq (X v)] [∀ v, DecidableEq (E v)]
    (C : ∀ v, Matrix (Y v) (X v ⊕ E v) ℂ) (ψ : Config X → ℂ) (η : Config E → ℂ) :
    piKronecker C *ᵥ directSum ψ η =
      piKronecker (fun v ↦ C v * fromRows 1 0) *ᵥ ψ +
        piKronecker (fun v ↦ C v * fromRows 0 1) *ᵥ η := by
  rw [directSum_eq_piKronecker_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec,
    piKronecker_mul, piKronecker_mul]

/-! ### Restriction and the direct sum -/

/-- **Restriction is compatible with the direct sum.** If `φ` is a restriction of `ψ` and `χ`
of `η`, then `φ ⊕ χ` is a restriction of `ψ ⊕ η`.
Source: Strassen, *The asymptotic spectrum of tensors*, §2. -/
protected theorem Restricts.directSum {ψ : Config X → ℂ} {φ : Config Y → ℂ}
    {η : Config E → ℂ} {χ : Config F → ℂ} (h : Restricts ψ φ) (h' : Restricts η χ) :
    Restricts (directSum ψ η) (directSum φ χ) := by
  classical
  obtain ⟨A, rfl⟩ := h
  obtain ⟨B, rfl⟩ := h'
  refine ⟨fun v ↦ fromBlocks (A v) 0 0 (B v), ?_⟩
  rw [piKronecker_mulVec_directSum, directSum_piKronecker_mulVec]
  simp [fromBlocks_mul_fromRows]

/-- The first summand is a restriction of the direct sum, when there is a party. -/
theorem restricts_directSum_left [Nonempty V] (ψ : Config X → ℂ) (η : Config E → ℂ) :
    Restricts (directSum ψ η) ψ := by
  classical
  refine ⟨fun v ↦ fromCols 1 0, ?_⟩
  rw [piKronecker_mulVec_directSum]
  simp only [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero,
    piKronecker_one, one_mulVec]
  rw [(piKronecker_eq_zero_iff _).mpr ⟨Classical.arbitrary V, rfl⟩, zero_mulVec, add_zero]

/-- The second summand is a restriction of the direct sum, when there is a party. -/
theorem restricts_directSum_right [Nonempty V] (ψ : Config X → ℂ) (η : Config E → ℂ) :
    Restricts (directSum ψ η) η := by
  classical
  refine ⟨fun v ↦ fromCols 0 1, ?_⟩
  rw [piKronecker_mulVec_directSum]
  simp only [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, zero_add,
    piKronecker_one, one_mulVec]
  rw [(piKronecker_eq_zero_iff _).mpr ⟨Classical.arbitrary V, rfl⟩, zero_mulVec, zero_add]

/-- **A sum is a restriction of the direct sum.** For two vectors of the same space, `ψ + η`
is the image of `ψ ⊕ η` under the product of the maps adding the two summands.
Source: Strassen, *The asymptotic spectrum of tensors*, §2. -/
theorem restricts_directSum_add (ψ η : Config X → ℂ) :
    Restricts (directSum ψ η) (ψ + η) := by
  classical
  refine ⟨fun v ↦ fromCols 1 1, ?_⟩
  rw [piKronecker_mulVec_directSum]
  simp only [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add,
    piKronecker_one, one_mulVec]

end TNLean.Spectrum
