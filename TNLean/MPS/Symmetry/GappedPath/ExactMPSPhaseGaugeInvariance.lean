/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.GappedPath.ExactMPSGappedPhase
import TNLean.MPS.Tensor.Physical.PhysicalIndexMixing
import TNLean.MPS.CanonicalForm.NormalBlocks.Blocking
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic
import TNLean.MPS.Tensor.Words.ScaledNormality

/-!
# Gauge invariance of the independent exact MPS phase condition

A nonzero scalar rescaling and an invertible change of bond basis preserve
the canonical parent interactions and the positive-length periodic vector
rays. Consequently endpoint gauge preparation preserves the independent
physical phase condition, with the same blocking, endpoint characters,
orthogonal physical inclusions, interaction path, and ground-state family.

Source context: Schuch–Pérez-García–Cirac, arXiv:1010.3732, Section II.B,
standard form and parent Hamiltonians, lines 325–380; Section II.C.2,
lines 440–466; and Section II.F.2, lines 886–929. The conclusion concerns
the independently defined physical relation, rather than equality of
virtual factor systems.
-/

@[expose] public section

open MPTensor

open scoped Matrix

namespace MPSTensor

/-- Blocking a scalar rescaling raises the scalar to the block length.
Source context: arXiv:1010.3732, Section II.B, lines 325–355. -/
theorem block_smul {α : Type*} {D : ℕ} (c : ℂ) (A : MPTensor α (Fin D)) (k : ℕ) :
    Kraus.block (c • A) k = c ^ k • Kraus.block A k := by
  funext i
  have h := Kraus.evalWord_smul c A (List.ofFn i)
  rw [List.length_ofFn] at h
  exact h

/-- Physical inclusion preserves an invertible bond gauge. Source context:
arXiv:1010.3732, Section II.C.2, lines 440–466. -/
theorem _root_.MPTensor.GaugeEquiv.rotatePhysical {α : Type*} [Fintype α] {m D : ℕ}
    {A B : MPTensor α (Fin D)} (h : GaugeEquiv A B) (E : Matrix (Fin m) α ℂ) :
    GaugeEquiv (rotatePhysical E A) (rotatePhysical E B) := by
  exact h.sum_smul E

/-- Physical inclusion commutes with scalar rescaling of a tensor. Source
context: arXiv:1010.3732, Section II.C.2, lines 440–466. -/
theorem rotatePhysical_smul {α : Type*} [Fintype α] {m D : ℕ} (E : Matrix (Fin m) α ℂ)
    (c : ℂ) (A : MPTensor α (Fin D)) : rotatePhysical E (c • A) = c • rotatePhysical E A := by
  funext i
  simp only [rotatePhysical, Pi.smul_apply, Finset.smul_sum, smul_comm c]

/-- Nonzero rescaling and a bond gauge preserve every positive-length
periodic vector ray. Source context: arXiv:1010.3732, Section II.B,
lines 325–380. -/
theorem samePositiveMpvRay_of_smul_gaugeEquiv {d D : ℕ} {A B : MPSTensor d D}
    (c : ℂ) (hc : c ≠ 0) (h : GaugeEquiv (c • A) B) : SamePositiveMpvRay A B := by
  intro N _hN
  have hmpv : (mpv B : (Fin N → Fin d) → ℂ) = c ^ N • mpv A :=
    funext fun σ => (h.sameMPV N σ).symm.trans (mpv_smul c A σ)
  simpa only [hmpv] using
    (Submodule.span_singleton_smul_eq (pow_ne_zero N hc).isUnit (mpv A)).symm

/-- The canonical parent interaction is unchanged by nonzero scalar rescaling and an invertible bond
gauge. Source context: arXiv:1010.3732, Section II.B, lines 325–380. -/
theorem parentInteraction_matrix_eq_of_smul_gaugeEquiv {d D : ℕ} {A B : MPSTensor d D}
    {c : ℂ} (hc : c ≠ 0) (h : GaugeEquiv (c • A) B) (L : ℕ) :
    LinearMap.toMatrix' (parentInteraction A L) = LinearMap.toMatrix' (parentInteraction B L) := by
  rw [parentInteraction_eq_of_groundSpace_eq
    ((groundSpace_smul_eq _ c hc L).symm.trans (h.groundSpace_eq L))]

/-- A tensor is injective if a nonzero multiple of it is gauge equivalent to an injective tensor. -/
theorem isInjective_of_smul_gaugeEquiv {d D : ℕ} {A B : MPSTensor d D} {c : ℂ} (hc : c ≠ 0)
    (h : GaugeEquiv (c • A) B) (hB : Kraus.IsInjective B) : Kraus.IsInjective A := by
  have h1 := (isInjective_of_gaugeEquiv hB h.symm).smul (inv_ne_zero hc)
  simpa only [Pi.smul_apply, inv_smul_smul₀ hc] using h1

/-- **Gauge invariance of a relation in a common physical space.** If `R` does not change when the
two tensors are replaced by nonzero multiples in another bond gauge, then neither does the relation
in a common physical space. The same blocking, characters and inclusions serve for both pairs.
Source context: arXiv:1010.3732, Sections II.B and II.C.2, lines 325–380 and 440–466. -/
theorem RelatedInCommonPhysicalSpace.of_smul_gaugeEquiv
    {G : Type} [Group G] {d₀ d₁ D₀ D₁ : ℕ}
    {R : ∀ ⦃m : ℕ⦄, (G →* Matrix.unitaryGroup (Fin m) ℂ) →
      MPSTensor m D₀ → MPSTensor m D₁ → Prop}
    (hR : ∀ ⦃m : ℕ⦄ (U : G →* Matrix.unitaryGroup (Fin m) ℂ) ⦃A₀ B₀ : MPSTensor m D₀⦄
      ⦃A₁ B₁ : MPSTensor m D₁⦄ ⦃c₀ c₁ : ℂ⦄, c₀ ≠ 0 → c₁ ≠ 0 →
      GaugeEquiv (c₀ • A₀) B₀ → GaugeEquiv (c₁ • A₁) B₁ → R U B₀ B₁ → R U A₀ A₁)
    {A₀ B₀ : MPSTensor d₀ D₀} {A₁ B₁ : MPSTensor d₁ D₁}
    {U₀ : G →* Matrix.unitaryGroup (Fin d₀) ℂ}
    {U₁ : G →* Matrix.unitaryGroup (Fin d₁) ℂ}
    (h : RelatedInCommonPhysicalSpace R B₀ B₁ U₀ U₁)
    {c₀ c₁ : ℂ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (h₀ : GaugeEquiv (c₀ • A₀) B₀) (h₁ : GaugeEquiv (c₁ • A₁) B₁) :
    RelatedInCommonPhysicalSpace R A₀ A₁ U₀ U₁ := by
  have hrot {d D m k : ℕ} {A B : MPSTensor d D} {c : ℂ} (hAB : GaugeEquiv (c • A) B)
      (E : Matrix (Fin m) (Fin k → Fin d) ℂ) :
      GaugeEquiv (c ^ k • rotatePhysical E (Kraus.block A k))
        (rotatePhysical E (Kraus.block B k)) := by
    simpa only [block_smul, rotatePhysical_smul] using (hAB.block k).rotatePhysical E
  obtain ⟨k, hk, m, U, χ₀, χ₁, hχ₀, hχ₁, E₀, E₁, hE₀, hE₁, hE, hCov₀, hCov₁, h⟩ := h
  exact ⟨k, hk, m, U, χ₀, χ₁, hχ₀, hχ₁, E₀, E₁, hE₀, hE₁, hE, hCov₀, hCov₁,
    hR U (pow_ne_zero k hc₀) (pow_ne_zero k hc₁) (hrot h₀ E₀) (hrot h₁ E₁) h⟩

end MPSTensor
