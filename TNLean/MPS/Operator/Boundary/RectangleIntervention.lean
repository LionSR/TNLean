/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.RectangleCoproduct

/-!
# Which physical insertions can be read after stacking?

Let `δ` split each word at the intermediate physical index, with counit `ε`.
At a fixed length the boundary operator of `ε` acts as the identity on all
boundary operators. This idempotent `P` need not be the ambient identity.

For an arbitrary physical operation `X` between two layers, every inserted
coefficient belongs to the range of `δ` exactly when `P * X * P` commutes with
the full boundary family at that length. In particular this applies to the
coproduct reconstructed from open rectangles whenever it has a counit.
-/

@[expose] public section

noncomputable section

open Module
open scoped TensorProduct

namespace MPOTensor.Rectangle

variable {d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Product of linear boundary labels induced by the stacking rule. -/
def stack (δ : V →ₗ[ℂ] V ⊗[ℂ] V) (f g : Dual ℂ V) : Dual ℂ V :=
  (TensorProduct.dualDistrib ℂ V V (f ⊗ₜ[ℂ] g)).comp δ

/-- An identity for the product of boundary labels. -/
def IsStackUnit (δ : V →ₗ[ℂ] V ⊗[ℂ] V) (ε : Dual ℂ V) : Prop :=
  ∀ f, stack δ ε f = f ∧ stack δ f ε = f

/-- The physical operator read by a boundary label on `i + 1` sites. -/
def readout (u : ∀ i, Site d i → V) (i : ℕ) (f : Dual ℂ V) :
    Matrix (Fin (i + 1) → Fin d) (Fin (i + 1) → Fin d) ℂ :=
  Matrix.of fun σ τ ↦ f (u i (σ, τ))

/-- The two-layer coefficient with the physical operation `X` at the seam. -/
def inserted (u : ∀ i, Site d i → V) (i : ℕ)
    (X : Matrix (Fin (i + 1) → Fin d) (Fin (i + 1) → Fin d) ℂ)
    (σ τ : Fin (i + 1) → Fin d) : V ⊗[ℂ] V :=
  ∑ ρ : Fin (i + 1) → Fin d, ∑ η : Fin (i + 1) → Fin d,
    X ρ η • (u i (σ, ρ) ⊗ₜ[ℂ] u i (η, τ))

variable {u : ∀ i, Site d i → V} {δ : V →ₗ[ℂ] V ⊗[ℂ] V} {ε : Dual ℂ V}

/-- Stacking labels represents the product on every positive physical interval. -/
theorem IsStackCoproduct.readout_stack (hδ : IsStackCoproduct u δ)
    (i : ℕ) (f g : Dual ℂ V) :
    readout u i (stack δ f g) = readout u i f * readout u i g := by
  ext σ τ
  simp [readout, stack, hδ i σ τ, Matrix.mul_apply]

private theorem pair_inserted (i : ℕ) (f g : Dual ℂ V)
    (X : Matrix (Fin (i + 1) → Fin d) (Fin (i + 1) → Fin d) ℂ)
    (σ τ : Fin (i + 1) → Fin d) :
    TensorProduct.dualDistrib ℂ V V (f ⊗ₜ[ℂ] g) (inserted u i X σ τ) =
      (readout u i f * (X * readout u i g)) σ τ := by
  simp only [inserted, map_sum, map_smul, TensorProduct.dualDistrib_apply,
    smul_eq_mul, Matrix.mul_apply, readout, Matrix.of_apply, Finset.mul_sum, mul_left_comm]

private theorem pair_ext {x y : V ⊗[ℂ] V}
    (h : ∀ f g : Dual ℂ V, TensorProduct.dualDistrib ℂ V V (f ⊗ₜ[ℂ] g) x =
      TensorProduct.dualDistrib ℂ V V (f ⊗ₜ[ℂ] g) y) : x = y := by
  apply sub_eq_zero.mp
  have sep (z : V) : (∀ f : Dual ℂ V, f z = 0) → z = 0 :=
    (Module.forall_dual_apply_eq_zero_iff ℂ z).mp
  refine eq_zero_of_boundary_pairs (f := id) (g := id) sep sep ?_
  intro f g
  rw [map_sub, h, sub_self]

/-- The obstruction is already visible by evaluating the unit on opposite sides. -/
theorem IsStackCoproduct.inserted_mem_range_iff
    (hδ : IsStackCoproduct u δ) (hε : IsStackUnit δ ε) (i : ℕ)
    (X : Matrix (Fin (i + 1) → Fin d) (Fin (i + 1) → Fin d) ℂ) :
    (∀ σ τ, inserted u i X σ τ ∈ LinearMap.range δ) ↔
      ∀ f : Dual ℂ V, Commute (readout u i ε * X * readout u i ε) (readout u i f) := by
  let P := readout u i ε
  have left (f : Dual ℂ V) : P * readout u i f = readout u i f := by
    rw [← hδ.readout_stack, (hε f).1]
  have right (f : Dual ℂ V) : readout u i f * P = readout u i f := by
    rw [← hδ.readout_stack, (hε f).2]
  have reduce (f : Dual ℂ V) :
      Commute (P * X * P) (readout u i f) ↔
        P * (X * readout u i f) = readout u i f * (X * P) := by
    rw [commute_iff_eq, mul_assoc (P * X), left, ← mul_assoc (readout u i f),
      ← mul_assoc (readout u i f) P, right, mul_assoc, mul_assoc]
  constructor
  · intro hx f
    apply (reduce f).mpr
    ext σ τ
    obtain ⟨z, hz⟩ := hx σ τ
    rw [← pair_inserted, ← pair_inserted, ← hz]
    change stack δ ε f z = stack δ f ε z
    rw [(hε f).1, (hε f).2]
  · intro hc σ τ
    refine ⟨∑ ρ : Fin (i + 1) → Fin d, (P * X) σ ρ • u i (ρ, τ), ?_⟩
    apply pair_ext
    intro f g
    rw [pair_inserted]
    change stack δ f g _ = _
    calc
      _ = (P * X * readout u i (stack δ f g)) σ τ := by
        simp only [map_sum, map_smul, smul_eq_mul, Matrix.mul_apply, readout, Matrix.of_apply]
      _ = _ := by
        rw [hδ.readout_stack, ← mul_assoc, mul_assoc P X, (reduce f).mp (hc f),
          mul_assoc, mul_assoc, left]

/-- A single matrix unit exposes an arbitrary simple tensor of two word
coefficients with the same length. -/
theorem inserted_single (i : ℕ) (σ τ ρ η : Fin (i + 1) → Fin d) :
    inserted u i (Matrix.single ρ η 1) σ τ = u i (σ, ρ) ⊗ₜ[ℂ] u i (η, τ) := by
  classical
  simp [inserted, Matrix.single_apply, ite_and]

/-- **All insertions after fusion.** Reading every physical intervention
from the fused coefficient alone is possible precisely when each boundary
operator is scalar on the support of the unit. -/
theorem IsStackCoproduct.all_insertions_iff
    (hδ : IsStackCoproduct u δ) (hε : IsStackUnit δ ε) (i : ℕ) :
    (∀ X σ τ, inserted u i X σ τ ∈ LinearMap.range δ) ↔
      ∀ f : Dual ℂ V, ∃ c : ℂ, readout u i f = c • readout u i ε := by
  constructor
  · intro h f
    by_cases hP : readout u i ε = 0
    · refine ⟨0, ?_⟩
      rw [← (hε f).1, hδ.readout_stack, hP, zero_mul, zero_smul]
    obtain ⟨σ, ρ, hσ⟩ : ∃ σ ρ, ε (u i (σ, ρ)) ≠ 0 := by
      by_contra! hn
      exact hP (Matrix.ext hn)
    refine ⟨f (u i (σ, ρ)) / ε (u i (σ, ρ)), ?_⟩
    ext η τ
    have hx := h (Matrix.single ρ η 1) σ τ
    rw [inserted_single] at hx
    obtain ⟨w, hw⟩ := hx
    have hs : stack δ ε f w = stack δ f ε w := by rw [(hε f).1, (hε f).2]
    simp only [stack, LinearMap.comp_apply, hw, TensorProduct.dualDistrib_apply] at hs
    change f (u i (η, τ)) = _ * ε (u i (η, τ))
    rw [div_mul_eq_mul_div, eq_div_iff hσ, mul_comm]
    exact hs
  · intro h X
    apply (hδ.inserted_mem_range_iff hε i X).mpr
    intro f
    obtain ⟨c, hc⟩ := h f
    have hp : readout u i ε * readout u i ε = readout u i ε := by
      rw [← hδ.readout_stack, (hε ε).1]
    rw [hc, commute_iff_eq, mul_smul_comm, smul_mul_assoc, mul_assoc (_ * X), hp,
      ← mul_assoc _ (_ * X), ← mul_assoc _ _ X, hp]

end MPOTensor.Rectangle
