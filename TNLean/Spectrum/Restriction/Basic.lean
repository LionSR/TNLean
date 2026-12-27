/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Kronecker.PiKronecker
public import QICLean.ManyBody.Sites.Config

/-!
# Strassen's restriction preorder for vectors of several parties

A vector of the parties `V` with basis types `X` is a function `ψ : ManyBody.Config X → ℂ`, an
element of `⊗_v ℂ^{X v}`. A vector `φ` on the basis types `Y` is a *restriction* of `ψ` when
there are linear maps `A v : ℂ^{X v} → ℂ^{Y v}`, one for each party, with `(⊗_v A v) ψ = φ`.
Restriction is reflexive and transitive, and it is compatible with the tensor product of
vectors taken party by party.

The parties form an arbitrary finite type. With no party the space `⊗_v ℂ^{X v}` is `ℂ` and
the only product map is the identity, so a vector restricts only to itself; the statements
about the zero vector and about scalar multiples therefore assume a party.

## Main definitions

* `TNLean.Spectrum.Restricts` — `Restricts ψ φ`: the vector `φ` is a restriction of `ψ`;
  scoped notation `φ ≤ᵣ ψ`.
* `TNLean.Spectrum.tensor` — the tensor product of two vectors, party by party.

## Main results

* `TNLean.Spectrum.Restricts.refl`, `TNLean.Spectrum.Restricts.trans` — restriction is a
  preorder.
* `TNLean.Spectrum.Restricts.zero`, `TNLean.Spectrum.Restricts.smul_right`,
  `TNLean.Spectrum.Restricts.smul_left` — the zero vector and scalar multiples.
* `TNLean.Spectrum.Restricts.tensor` — restriction is compatible with the tensor product.

## References

* V. Strassen, *The asymptotic spectrum of tensors*, J. reine angew. Math. 384 (1988),
  102–152, §2 (restriction, direct sum and tensor product of tensors).
* M. Christandl, P. Vrana, J. Zuiddam, *Universal points in the asymptotic spectrum of
  tensors*, arXiv:1709.07851, §1.1 (restriction of `k`-tensors).
-/

@[expose] public section

open Matrix ManyBody
open scoped Kronecker

namespace TNLean.Spectrum

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X Y Z X' Y' : V → Type*}

/-- **Restriction.** The vector `φ` is a restriction of `ψ` when a product `⊗_v A v` of linear
maps, one for each party, sends `ψ` to `φ`.
Source: Strassen, *The asymptotic spectrum of tensors*, §2; arXiv:1709.07851, §1.1. -/
def Restricts [∀ v, Fintype (X v)] (ψ : Config X → ℂ) (φ : Config Y → ℂ) : Prop :=
  ∃ A : ∀ v, Matrix (Y v) (X v) ℂ, piKronecker A *ᵥ ψ = φ

/-- `φ ≤ᵣ ψ`: the vector `φ` is a restriction of `ψ`. -/
scoped notation:50 φ:51 " ≤ᵣ " ψ:51 => Restricts ψ φ

/-- The tensor product `ψ ⊗ η` of two vectors of the same parties, taken party by party: the
party `v` holds the basis `X v × E v`. -/
def tensor {E : V → Type*} (ψ : Config X → ℂ) (η : Config E → ℂ) :
    Config (fun v ↦ X v × E v) → ℂ :=
  fun w ↦ ψ (fun v ↦ (w v).1) * η (fun v ↦ (w v).2)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem tensor_apply {E : V → Type*} (ψ : Config X → ℂ) (η : Config E → ℂ)
    (w : Config fun v ↦ X v × E v) :
    tensor ψ η w = ψ (fun v ↦ (w v).1) * η (fun v ↦ (w v).2) :=
  rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem tensor_zero_left {E : V → Type*} (η : Config E → ℂ) :
    tensor (0 : Config X → ℂ) η = 0 :=
  funext fun _ ↦ zero_mul _

omit [Fintype V] [DecidableEq V] in
@[simp] theorem tensor_zero_right {E : V → Type*} (ψ : Config X → ℂ) :
    tensor ψ (0 : Config E → ℂ) = 0 :=
  funext fun _ ↦ mul_zero _

/-- A product of linear maps acts on a tensor product factor by factor. -/
theorem piKronecker_kronecker_mulVec_tensor [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
    (A : ∀ v, Matrix (Y v) (X v) ℂ) (B : ∀ v, Matrix (Y' v) (X' v) ℂ)
    (ψ : Config X → ℂ) (ψ' : Config X' → ℂ) :
    piKronecker (fun v ↦ A v ⊗ₖ B v) *ᵥ tensor ψ ψ' =
      tensor (piKronecker A *ᵥ ψ) (piKronecker B *ᵥ ψ') := by
  funext w
  simp only [mulVec, dotProduct, tensor_apply, piKronecker_apply, kroneckerMap_apply]
  rw [← (Equiv.arrowProdEquivProdArrow V X X').symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
  simp only [Equiv.arrowProdEquivProdArrow_symm_apply, Finset.prod_mul_distrib]
  ring

namespace Restricts

variable [∀ v, Fintype (X v)]

/-- Every vector is a restriction of itself. -/
@[refl] protected theorem refl (ψ : Config X → ℂ) : Restricts ψ ψ := by
  classical
  exact ⟨fun _ ↦ 1, by rw [piKronecker_one, one_mulVec]⟩

/-- Equal vectors restrict to each other. -/
protected theorem of_eq {ψ φ : Config X → ℂ} (h : ψ = φ) : Restricts ψ φ :=
  h ▸ Restricts.refl ψ

/-- A restriction of a restriction is a restriction. -/
@[trans] protected theorem trans [∀ v, Fintype (Y v)] {ψ : Config X → ℂ} {φ : Config Y → ℂ}
    {χ : Config Z → ℂ} (h₁ : Restricts ψ φ) (h₂ : Restricts φ χ) : Restricts ψ χ := by
  obtain ⟨A, rfl⟩ := h₁
  obtain ⟨B, rfl⟩ := h₂
  exact ⟨fun v ↦ B v * A v, by rw [mulVec_mulVec, piKronecker_mul]⟩

/-- A scalar multiple of a vector of at least one party is a restriction of it: rescale the
map of one party. -/
protected theorem smul_self [Nonempty V] (c : ℂ) (ψ : Config X → ℂ) :
    Restricts ψ (c • ψ) := by
  classical
  refine ⟨Function.update (fun _ ↦ 1) (Classical.arbitrary V) (c • 1), ?_⟩
  have h := piKronecker_update_smul (fun v ↦ (1 : Matrix (X v) (X v) ℂ))
    (Classical.arbitrary V) c
  rw [h, piKronecker_one, smul_mulVec, one_mulVec]

/-- A scalar multiple of a restriction is a restriction, when there is a party. -/
protected theorem smul_right [Nonempty V] [∀ v, Finite (Y v)] {ψ : Config X → ℂ}
    {φ : Config Y → ℂ} (h : Restricts ψ φ) (c : ℂ) : Restricts ψ (c • φ) :=
  let _ (v : V) : Fintype (Y v) := Fintype.ofFinite (Y v)
  h.trans (Restricts.smul_self c φ)

/-- Rescaling a vector by a nonzero scalar keeps its restrictions, when there is a party. -/
protected theorem smul_left [Nonempty V] {ψ : Config X → ℂ} {φ : Config Y → ℂ}
    (h : Restricts ψ φ) {c : ℂ} (hc : c ≠ 0) : Restricts (c • ψ) φ := by
  have h' : Restricts (c • ψ) ψ := by
    simpa [smul_smul, inv_mul_cancel₀ hc] using Restricts.smul_self c⁻¹ (c • ψ)
  exact h'.trans h

/-- The zero vector is a restriction of every vector of at least one party. -/
protected theorem zero [Nonempty V] (ψ : Config X → ℂ) : Restricts ψ (0 : Config Y → ℂ) :=
  ⟨fun _ ↦ 0, by
    rw [(piKronecker_eq_zero_iff _).mpr ⟨Classical.arbitrary V, rfl⟩, zero_mulVec]⟩

/-- The zero vector restricts only to the zero vector. -/
theorem eq_zero_of_zero {φ : Config Y → ℂ} (h : Restricts (0 : Config X → ℂ) φ) : φ = 0 := by
  obtain ⟨A, rfl⟩ := h
  exact mulVec_zero _

/-- **Restriction is compatible with the tensor product.** If `φ` is a restriction of `ψ` and
`φ'` of `ψ'`, then `φ ⊗ φ'` is a restriction of `ψ ⊗ ψ'`.
Source: Strassen, *The asymptotic spectrum of tensors*, §2. -/
protected theorem tensor [∀ v, Fintype (X' v)] {ψ : Config X → ℂ} {φ : Config Y → ℂ}
    {ψ' : Config X' → ℂ} {φ' : Config Y' → ℂ} (h : Restricts ψ φ) (h' : Restricts ψ' φ') :
    Restricts (tensor ψ ψ') (tensor φ φ') := by
  obtain ⟨A, rfl⟩ := h
  obtain ⟨B, rfl⟩ := h'
  exact ⟨fun v ↦ A v ⊗ₖ B v, piKronecker_kronecker_mulVec_tensor A B ψ ψ'⟩

end Restricts

end TNLean.Spectrum
