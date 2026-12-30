/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.RankTwoPowers
import QICLean.Kraus.Wielandt.KrausRectangularComposition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Module

/-!
# Normalizing the two-letter algebra

The second word space of \(X,JX\) contains \(X^2,JX^2,XJX\).
If its dimension is only two, conjugation by the invertible letter
preserves the plane spanned by \(I,J\). For \(J^2\) scalar this
forces \(XJ=bJX\). If \(J\) is invertible then \(b=\pm 1\).
-/

@[expose] public section

open Matrix Channel Module

namespace MPSTensor.LayerCut

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation:max "space " K:max => Submodule.span ℂ (Set.range K)

private theorem affine_normalizer {X J : Mat} (hx : IsUnit X)
    (hj : ∀ c : ℂ, J ≠ c • (1 : Mat))
    (hr : choiRank (Kraus.mapLM ![X, J * X] ^ 2) = 2) :
    ∃ a b : ℂ, X * J = (a • (1 : Mat) + b • J) * X := by
  let K := ![X, J * X]
  let L := fun z : Fin 2 × Fin 2 ↦ K z.1 * K z.2
  change choiRank (Kraus.mapLM K ^ 2) = 2 at hr
  rw [pow_two, Module.End.mul_eq_comp, Kraus.mapLM_comp, choiRank_mapLM_eq_finrank_span] at hr
  change finrank ℂ (space L) = 2 at hr
  have hX : X * X ∈ space L := Submodule.subset_span ⟨(0, 0), rfl⟩
  have hY : J * (X * X) ∈ space L :=
    Submodule.subset_span ⟨(1, 0), Matrix.mul_assoc J X X⟩
  have hZ : X * (J * X) ∈ space L := Submodule.subset_span ⟨(0, 1), rfl⟩
  let : Nontrivial Mat := ⟨J, 0, by simpa using hj 0⟩
  have hi : LinearIndependent ℂ ![X * X, J * (X * X)] := by
    refine (LinearIndependent.pair_iff' (hx.mul hx).ne_zero).mpr fun c hc ↦ hj c ?_
    apply (hx.mul hx).mul_left_inj.mp
    rw [Matrix.smul_mul, Matrix.one_mul, hc]
  have hs : Submodule.span ℂ {X * X, J * (X * X)} = space L := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
    · intro Z hz
      rcases Set.mem_insert_iff.mp hz with rfl | h
      · exact hX
      · rw [Set.mem_singleton_iff.mp h]
        exact hY
    · have he : Set.range ![X * X, J * (X * X)] = {X * X, J * (X * X)} := by
        simp [Matrix.range_cons, Set.pair_comm]
      rw [← he, finrank_span_eq_card hi, Fintype.card_fin, hr]
  rw [← hs, Submodule.mem_span_pair] at hZ
  obtain ⟨a, b, hab⟩ := hZ
  refine ⟨a, b, hx.mul_left_inj.mp ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.one_mul, hab]

private theorem zero_offset {X J : Mat} {μ a b : ℂ} (hx : IsUnit X)
    (hj : ∀ c : ℂ, J ≠ c • (1 : Mat)) (hj₂ : J ^ 2 = μ • (1 : Mat))
    (he : X * J = (a • (1 : Mat) + b • J) * X) : b ≠ 0 ∧ a = 0 := by
  have hb : b ≠ 0 := by
    intro h0
    apply hj a
    apply hx.mul_right_inj.mp
    rw [he, h0, zero_smul, add_zero, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one]
  refine ⟨hb, ?_⟩
  let L := a • (1 : Mat) + b • J
  have hsq : L * L = μ • (1 : Mat) := by
    apply hx.mul_left_inj.mp
    change X * J = L * X at he
    rw [Matrix.mul_assoc, ← he, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc,
      ← pow_two, hj₂, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  have hlin : (2 * a * b) • J = (μ - a ^ 2 - b ^ 2 * μ) • (1 : Mat) := by
    calc
      _ = L * L - (a ^ 2 + b ^ 2 * μ) • (1 : Mat) := by
        unfold L
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, ← pow_two J, hj₂]
        module
      _ = _ := by rw [hsq]; module
  by_contra hn
  apply hj ((2 * a * b)⁻¹ * (μ - a ^ 2 - b ^ 2 * μ))
  rw [← smul_smul, ← hlin, inv_smul_smul₀ (by positivity : 2 * a * b ≠ 0)]

/-- A square-scalar Kraus pair with rank-two square is normalized
by its first letter. The ratio is an eigenoperator of conjugation. -/
theorem exists_pencil_scale {X J : Mat} {μ : ℂ} (hx : IsUnit X)
    (hj : ∀ c : ℂ, J ≠ c • (1 : Mat)) (hj₂ : J ^ 2 = μ • (1 : Mat))
    (hr : choiRank (Kraus.mapLM ![X, J * X] ^ 2) = 2) :
    ∃ b : ℂ, b ≠ 0 ∧ X * J = b • (J * X) := by
  obtain ⟨a, b, he⟩ := affine_normalizer hx hj hr
  obtain ⟨hb, rfl⟩ := zero_offset hx hj hj₂ he
  exact ⟨b, hb, by simpa only [zero_smul, zero_add, Matrix.smul_mul] using he⟩

end MPSTensor.LayerCut
