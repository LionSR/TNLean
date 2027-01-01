/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusInformation.Interaction

/-!
# Preserving a finite-volume gap at every parity

Only the labeling of the sites changes. The side, physical alphabet
and full-system gap stay the same. In particular no assumption on
the gap of a subregion is used.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusInformation

variable {n : ℕ} [NeZero n]

open Approximation

variable {q R : ℕ} {J Δ : ℝ}
  {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)}

variable {ι : Type} [Fintype ι] {S : ι → Finset (TorusVertex n n)}
  {Φ : Interaction (Qudits (TorusVertex n n) q) S}

/-- A unique normalized ground line for a bounded finite-range
interaction on a square torus. The bound `J` is sitewise. -/
def IsTorusGround (R : ℕ) (J Δ : ℝ) (Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → Finset (TorusVertex n n))
    (Φ : Interaction (Qudits (TorusVertex n n) q) S) (E : ℝ),
    LocalTerms Φ R J ∧ ‖Ω‖ = 1 ∧ IsGapped Φ.hamiltonian E Δ ∧
    groundSpace Φ.hamiltonian E = ℂ ∙ Ω

theorem LocalTerms.ground (h : LocalTerms Φ R J) (hu : ‖Ω‖ = 1) {E : ℝ}
    (hg : IsGapped Φ.hamiltonian E Δ) (hl : groundSpace Φ.hamiltonian E = ℂ ∙ Ω) :
    IsTorusGround R J Δ Ω := ⟨ι, inferInstance, S, Φ, E, h, hu, hg, hl⟩

theorem IsTorusGround.norm (h : IsTorusGround R J Δ Ω) : ‖Ω‖ = 1 := by
  obtain ⟨_, _, _, _, _, _, hu, -⟩ := h
  exact hu

/-- For every choice of a rectangle, opening the torus about its
center gives an actual open-square ground state of range `4 R`. -/
theorem IsTorusGround.open_square (h : IsTorusGround R J Δ Ω) (V : Box n n) :
    IsRangeSquareGroundState q (4 * R) J Δ n (V.vector Ω) := by
  obtain ⟨_, _, _, _, E, ht, hu, hg, hl⟩ := h
  refine ⟨ht.collect V, ht.collect_hermitian V, ht.collect_norm V, E,
    (norm_rectangleAreaLawState _).trans ((V.vector_norm Ω).trans hu), ?_⟩
  rw [ht.collect_sum, V.vector_plane]
  exact ⟨(isGapped_reindex_iff _).mpr hg, groundSpace_reindex_eq_span _ hl⟩

end TNLean.PEPS.TorusInformation
