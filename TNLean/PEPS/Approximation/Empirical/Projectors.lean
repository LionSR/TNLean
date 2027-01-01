/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.FilteredColumn
public import TNLean.PEPS.Approximation.Empirical.PatchVariance

/-!
# Empirical observables on a concrete path partition

Each path carries one orthogonal projector, possibly zero. We use
the same scaling for all colors, including the incomplete colors
at a boundary, so their sums reproduce the unweighted spatial average.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Empirical

variable {W : Type} [Fintype W] [LinearOrder W]
  {G : SimpleGraph W} {q R m : ℕ}

/-- A disjoint family of projectors measured simultaneously on short paths. -/
structure Layer (G : SimpleGraph W) (q R : ℕ) where
  /-- One index per path. -/
  K : Type
  [finite : Fintype K]
  /-- Partition of the graph. -/
  paths : PathPartition G K
  size : ∀ i, paths.size i ≤ R
  /-- The zero projector marks an unused path. -/
  proj : Blocks paths q
  orthogonal : ∀ i, IsStarProjection (proj i)

attribute [instance] Layer.finite

namespace Layer

variable (L : Layer G q R)

/-- Lift every block projector to the full measurement domain. -/
noncomputable def data :
    Interaction (Qudits W q) (fun i ↦ Finset.univ.map (block L.paths i)) where
  term := term L.paths L.proj
  mem i := placeAlong_mem_supportedOperators (X := Qudits W q) (block L.paths i) (L.proj i)

theorem measurement : Measurement L.data where
  disjoint i j hij := by
    simpa [← Finset.disjoint_coe] using block_disjoint L.paths hij
  hermitian i := isHermitian_placeAlong (X := Qudits W q) (block L.paths i)
    (L.orthogonal i).isSelfAdjoint.isHermitian
  norm i := (norm_placeAlong_le (X := Qudits W q) (block L.paths i) (L.proj i)).trans
    (L.orthogonal i).norm_le

omit [LinearOrder W] in
theorem card : Fintype.card L.K ≤ Fintype.card W := blocks_card L.paths

omit [Fintype W] [LinearOrder W] in
theorem support (i : L.K) : (Finset.univ.map (block L.paths i)).card ≤ R := by
  simpa using L.size i

/-- Half a count per unit area leaves room to subtract the expectation. -/
noncomputable def rate (m : ℕ) : ℝ := 1 / (2 * (m : ℝ) ^ 2)

theorem rate_nonneg (m : ℕ) : 0 ≤ rate m := by unfold rate; positivity

theorem rate_le (m : ℕ) : |rate m| ≤ 1 / (m : ℝ) ^ 2 := by
  rw [abs_of_nonneg (rate_nonneg m)]
  by_cases h : m = 0
  · simp [h, rate]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- The sample expectation being tested, with the same scaling for every color. -/
noncomputable def center (m : ℕ) (ρ : Matrix (W → Fin q) (W → Fin q) ℂ) :=
  ((rate m • L.data.hamiltonian) * ρ).trace.re

/-- Centered observable seen by the filter. -/
noncomputable def test (m : ℕ) (ρ : Matrix (W → Fin q) (W → Fin q) ℂ) :=
  centered L.data (rate m) (L.center m ρ)

theorem isLayer (m : ℕ) (ρ : Matrix (W → Fin q) (W → Fin q) ℂ) :
    IsLayer G R (L.test m ρ) := by
  refine ⟨L.K, L.finite, L.paths, L.proj, rate m, L.center m ρ, L.size,
    fun i ↦ (L.orthogonal i).isIdempotentElem.eq, ?_⟩
  rw [Complex.coe_smul, Complex.coe_smul]
  rfl

end Layer

end TNLean.PEPS.Approximation.Empirical
