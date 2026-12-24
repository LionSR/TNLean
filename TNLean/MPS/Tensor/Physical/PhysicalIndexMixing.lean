/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Unitary.MatrixIsometryEntries
public import QICLean.Algebra.Kronecker.PiKroneckerProducts
public import QICLean.Channel.KrausMap.KrausMap
public import QICLean.Channel.KrausMap.KrausRepresentation
public import QICLean.Kraus.Transfer
public import TNLean.MPS.Tensor.Defs
public import TNLean.MPS.Tensor.Physical.Blocking

/-!
# Physical-index mixing of MPS tensors

This module collects generic facts about replacing a finite family of MPS
matrices by fixed linear combinations of that family.  Isometric mixing
preserves the transfer map and left-canonical normalization, while arbitrary
mixing preserves a common virtual gauge.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {α β : Type*} [Fintype α] [Fintype β] {D : ℕ}

/-! ### Isometric Kraus mixing -/

/-- For a possibly rectangular isometry `W`, the family
`C τ = ∑ σ, W τ σ • B σ` has the same transfer map as `B`. -/
theorem transferMap_kraus_isometry
    [DecidableEq α] (B : MPTensor α (Fin D))
    (W : Matrix β α ℂ) (hW : Wᴴ * W = 1) :
    Kraus.mapLM (fun τ : β ↦ ∑ σ : α, W τ σ • B σ) = Kraus.mapLM B := by
  ext X : 1
  simpa [Kraus.transferMap_apply] using
    kraus_same_map_of_isometry_combination
      (K := fun τ : β ↦ ∑ σ : α, W τ σ • B σ)
      (K' := B) W hW (fun _ ↦ rfl) X

/-- A physical-index isometry preserves left-canonicality. -/
theorem isLeftCanonical_kraus_isometry
    [DecidableEq α] (B : MPTensor α (Fin D))
    (W : Matrix β α ℂ) (hW : Wᴴ * W = 1)
    (hB : IsLeftCanonical B) :
    IsLeftCanonical (fun τ : β ↦ ∑ σ : α, W τ σ • B σ) := by
  let C : MPTensor β (Fin D) := fun τ ↦ ∑ σ : α, W τ σ • B σ
  have hmap (X : Matrix (Fin D) (Fin D) ℂ) :=
    kraus_same_map_of_isometry_combination (K := C) (K' := B) W hW (fun _ ↦ rfl) X
  change ∑ τ, (C τ)ᴴ * C τ = 1
  refine Matrix.ext_iff_trace_mul_right.2 fun X ↦ ?_
  have hB' : ∑ σ, (B σ)ᴴ * B σ = 1 := hB
  have hC : ((∑ τ, (C τ)ᴴ * C τ) * X).trace = (∑ τ, C τ * X * (C τ)ᴴ).trace := by
    rw [Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun τ _ ↦ by rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  have hB'' : ((∑ σ, (B σ)ᴴ * B σ) * X).trace = (∑ σ, B σ * X * (B σ)ᴴ).trace := by
    rw [Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  rw [hC, hmap, ← hB'', hB']

/-- An isometric physical-index mixing of an injective matrix family remains
injective.

This is project-derived coordinate algebra used for the normal-block
construction surrounding arXiv:1606.00608, lines 217--246 and 1628--1665;
the paper does not state this lemma. -/
theorem isInjective_kraus_isometry
    [DecidableEq α] (B : MPTensor α (Fin D))
    (W : Matrix β α ℂ) (hW : Wᴴ * W = 1)
    (hB : Kraus.IsInjective B) :
    Kraus.IsInjective (fun τ : β ↦ ∑ σ : α, W τ σ • B σ) := by
  let C : MPTensor β (Fin D) := fun τ ↦ ∑ σ : α, W τ σ • B σ
  have hrecover (sigma : α) :
      ∑ tau : β, star (W tau sigma) • C tau = B sigma := by
    ext i j
    simp only [C, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      ∑ tau : β, star (W tau sigma) * ∑ rho : α, W tau rho * B rho i j =
          ∑ tau : β, ∑ rho : α,
            (star (W tau sigma) * W tau rho) * B rho i j := by
              apply Finset.sum_congr rfl
              intro tau _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro rho _
              ring
      _ = ∑ rho : α, ∑ tau : β,
          (star (W tau sigma) * W tau rho) * B rho i j := Finset.sum_comm
      _ = ∑ rho : α,
          (∑ tau : β, star (W tau sigma) * W tau rho) * B rho i j := by
            apply Finset.sum_congr rfl
            intro rho _
            rw [Finset.sum_mul]
      _ = B sigma i j := by
        have hentry (rho : α) :
            (∑ tau : β, star (W tau sigma) * W tau rho) =
              if sigma = rho then 1 else 0 := by
          exact Matrix.sum_star_mul_eq_ite_of_conjTranspose_mul_eq_one
            W hW sigma rho
        simp_rw [hentry]
        simp
  rw [Kraus.IsInjective, eq_top_iff]
  intro X _
  have hle : Submodule.span ℂ (Set.range B) ≤
      Submodule.span ℂ (Set.range C) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨sigma, rfl⟩
    rw [← hrecover sigma]
    apply Submodule.sum_mem
    intro tau _
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨tau, rfl⟩)
  apply hle
  rw [hB]
  exact Submodule.mem_top

/-- An isometric change of the physical basis preserves normality.

Source: arXiv:2203.12563v3, Section 5; arXiv:1010.3732, Section II.F.2. -/
theorem isNormal_rotatePhysical_isometry {d₀ d D : ℕ} {A : MPSTensor d₀ D}
    {E : Matrix (Fin d) (Fin d₀) ℂ} (hE : Eᴴ * E = 1) (hA : Kraus.IsNormal A) :
    Kraus.IsNormal (rotatePhysical E A) := by
  obtain ⟨L, hL, hInj⟩ := hA
  refine ⟨L, hL, ?_⟩
  rw [Kraus.isNBlkInjective_iff_isInjective_block] at hInj ⊢
  rw [block_rotatePhysical]
  exact isInjective_kraus_isometry _ (Matrix.piKronecker fun _ : Fin L ↦ E)
    (Matrix.piKronecker_const_isometry E hE L) hInj

omit [Fintype β] in
/-- A linearly mixed family can be injective only if the original family is
injective.  No isometry hypothesis is needed.

This is project-derived coordinate algebra used for the normal-block
construction surrounding arXiv:1606.00608, lines 217--246 and 1628--1665;
the paper does not state this lemma. -/
theorem isInjective_of_kraus_mixing_isInjective
    (B : MPTensor α (Fin D)) (W : Matrix β α ℂ)
    (hC : Kraus.IsInjective
      (fun τ : β ↦ ∑ σ : α, W τ σ • B σ)) :
    Kraus.IsInjective B := by
  let C : MPTensor β (Fin D) := fun τ ↦ ∑ σ : α, W τ σ • B σ
  rw [Kraus.IsInjective, eq_top_iff]
  intro X _
  have hle : Submodule.span ℂ (Set.range C) ≤
      Submodule.span ℂ (Set.range B) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨tau, rfl⟩
    apply Submodule.sum_mem
    intro sigma _
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨sigma, rfl⟩)
  apply hle
  rw [show Kraus.IsInjective C from hC]
  exact Submodule.mem_top

/-- Isometric physical-index mixing preserves and reflects one-site
injectivity.

This is project-derived coordinate algebra used for the normal-block
construction surrounding arXiv:1606.00608, lines 217--246 and 1628--1665;
the paper does not state this equivalence. -/
theorem isInjective_kraus_isometry_iff
    [DecidableEq α] (B : MPTensor α (Fin D))
    (W : Matrix β α ℂ) (hW : Wᴴ * W = 1) :
    Kraus.IsInjective (fun τ : β ↦ ∑ σ : α, W τ σ • B σ) ↔
      Kraus.IsInjective B := by
  constructor
  · exact isInjective_of_kraus_mixing_isInjective B W
  · exact isInjective_kraus_isometry B W hW

/-! ### Gauge covariance -/

omit [Fintype β] in
/-- Applying the same physical-index mixing to two gauge-equivalent tensors
preserves their virtual gauge.  No isometry hypothesis is needed.

This is project-derived coordinate algebra used for the normal-block
construction surrounding arXiv:1606.00608, lines 217--246 and 1628--1665;
the paper does not state this lemma. -/
theorem _root_.MPTensor.GaugeEquiv.sum_smul
    {A B : MPTensor α (Fin D)}
    (hAB : GaugeEquiv A B) (W : Matrix β α ℂ) :
    GaugeEquiv
      (fun τ : β ↦ ∑ σ : α, W τ σ • A σ)
      (fun τ : β ↦ ∑ σ : α, W τ σ • B σ) := by
  obtain ⟨X, hX⟩ := hAB
  refine ⟨X, fun τ ↦ ?_⟩
  simp_rw [hX]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  simp

end MPSTensor
