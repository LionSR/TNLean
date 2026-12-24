/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.SquareAreaLawSpecialization
public import QICLean.ManyBody.Sites.Lattice.NestedPatches
public import QICLean.ManyBody.Hamiltonian.RectangleInteraction

/-!
# Original-state entropy on the selected nested squares

The square-grid entropy area law implies one bound `C_S * (1 + u)` for every
selected square of every original gapped ground state. The constant is chosen
before the lattice size, Hamiltonian, vector, center and scale. For a square
area law at a given constant `C_A`, the bound holds with the explicit constant
`C_S = max 1 (16 * C_A)`.

The theorem takes the square entropy area law as the hypothesis `harea`; it is a
conditional step, not the source statement. That law is proved as
`TNLean.PEPS.AreaLaw.squareEntropyAreaLaw`, and the unconditional Proposition 4.1 is
`adaptivePatchConstraint` in `TNLean.PEPS.Approximation.PolynomialPEPSTheorem`
(`docs/paper-gaps/arealaw2d_rectangular_specialization_scope.tex`, resolved).

The state is the original ground vector in integer-domain coordinates.

Source: OpenAI, *Polynomial PEPS approximation of gapped square-grid ground
states*, September 24, 2026, `03-patches.tex`, lines 362–374
with the selected radii of lines 60–66 and the boundary count of lines 323–326;
revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized from the manuscript; no upstream Lean text is reused.
-/

@[expose] public section

open ManyBody (Config Qudits SquareLatticeVertex)
open ManyBody (edgeBoundary planeDomainGraph)

namespace TNLean.PEPS.Approximation

/-- The square entropy area law supplies a constant at each admissible `q`, `J`
and `Δ` (`01-preliminaries.tex`, lines 39–52). -/
theorem SquareEntropyAreaLaw.exists_squareEntropyAreaLawAt
    (harea : SquareEntropyAreaLaw) {q : ℕ} (hq : 2 ≤ q)
    {J Δ : ℝ} (hJ : 0 < J) (hΔ : 0 < Δ) :
    ∃ C_A : ℝ, SquareEntropyAreaLawAt q (IsSquareGroundState q J Δ) C_A :=
  harea q hq J Δ hJ hΔ

/-- The original-state entropy of every sampled closed square of radius `0 ≤ r ≤ 2 u` is at
most `C_S * (1 + u)` with `C_S = max 1 (16 * C_A)`, for every state of a family `G` obeying the
square entropy area law at the constant `C_A`. This is the common estimate behind the selected
squares of every nested family whose radii lie in `[u, 2 u]`; empty sampled squares are included.

Source: polynomial-PEPS manuscript, `03-patches.tex`, lines 362–368 with the boundary count of
lines 323–326; the square entropy area law at `C_A` is the explicit premise supplied by
Proposition 2.1. -/
theorem SquareEntropyAreaLawAt.closedSquareSample_entropy_le
    {q : ℕ} {G : ∀ L : ℕ, EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q)) → Prop}
    {C_A : ℝ}
    (hA : SquareEntropyAreaLawAt q G C_A) :
    ∀ (L : ℕ) (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))), G L Ω →
      ∀ (z : ℝ × ℝ) (u r : ℝ), 0 ≤ r → r ≤ 2 * u →
        ManyBody.regionEntropy
          (ManyBody.rectangleAreaLawState Ω)
          (ManyBody.closedSquareSample (ManyBody.rectangularDomain L L) z r) ≤ max 1
              (16 * C_A) * (1 + u) := by
  intro L Ω hΩ z u r hr hru
  obtain ⟨hCA, hA⟩ := hA
  let D := ManyBody.closedSquareSample (ManyBody.rectangularDomain L L) z r
  have hcut := hA L Ω hΩ
    (D.map (ManyBody.rectangleSiteEquiv L L).symm.toEmbedding)
  rw [← finiteProductEntropy_relabel (ManyBody.rectangleSiteEquiv L L) q Ω,
    ← card_edgeBoundary_rectangle] at hcut
  simp only [Finset.map_map, Function.Embedding.mk_trans_mk, Equiv.self_comp_symm,
    Function.Embedding.mk_id, Finset.map_refl] at hcut
  have hbound : ManyBody.regionEntropy (ManyBody.rectangleAreaLawState Ω) D ≤
      C_A * (edgeBoundary (planeDomainGraph (ManyBody.rectangularDomain L L)) D).card := by
    simpa only [ManyBody.regionEntropy,
      ManyBody.rectangleAreaLawState, ManyBody.rectangleConfigurationEquiv] using hcut
  have hu : 0 ≤ u := by linarith
  have hedge : ((edgeBoundary (planeDomainGraph (ManyBody.rectangularDomain L L)) D).card : ℝ) ≤
      16 * u + 4 := by
    linarith [ManyBody.card_edgeBoundary_closedSquareSample_le
      (ManyBody.rectangularDomain L L) z hr]
  refine (hbound.trans (mul_le_mul_of_nonneg_left hedge hCA)).trans ?_
  linarith [mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (16 * C_A))
    (show 0 ≤ 1 + u by positivity)]

/-- The original-state entropy of every selected nested square is at most
`C_S * (1 + u)` with `C_S = max 1 (16 * C_A)`, for every state of a family `G` obeying the
square entropy area law at the constant `C_A`. Empty sampled squares, repeated samples, zero
lattice size, and `u = 0` are included.

Source: polynomial-PEPS manuscript, `03-patches.tex`, lines 362–368; the square
entropy area law at `C_A` is the explicit premise supplied by Proposition 2.1. -/
theorem SquareEntropyAreaLawAt.nestedPatch_entropy_le
    {q : ℕ} {G : ∀ L : ℕ, EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q)) → Prop}
    {C_A : ℝ}
    (hA : SquareEntropyAreaLawAt q G C_A) :
    ∀ (L : ℕ) (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))), G L Ω →
      ∀ (z : ℝ × ℝ) (u : ℝ), 0 ≤ u →
        ∀ j : Fin (ManyBody.nestedPatchCount u),
          ManyBody.regionEntropy
            (ManyBody.rectangleAreaLawState Ω)
            (ManyBody.nestedPatch (ManyBody.rectangularDomain L L) z u j.val) ≤ max 1
                (16 * C_A) * (1 + u) := fun L Ω hΩ z u hu j ↦
  hA.closedSquareSample_entropy_le L Ω hΩ z u _
    (hu.trans (ManyBody.le_nestedPatchRadius u j.val))
    (ManyBody.nestedPatchRadius_le_two_mul hu j.isLt)

/-- The original-state entropy of every selected nested square is at most
`C_S * (1 + u)`, for one `C_S ≥ 1` independent of the physical instance and the
center and scale. The choice from an area-law constant `C_A` is
`C_S = max 1 (16 * C_A)`, as in `SquareEntropyAreaLawAt.nestedPatch_entropy_le`.

Source: polynomial-PEPS manuscript, `03-patches.tex`, lines 362–374; the square
entropy area law is the explicit premise supplied by Proposition 2.1. -/
theorem SquareEntropyAreaLaw.exists_nestedPatch_entropy_le
    (harea : SquareEntropyAreaLaw) {q : ℕ} (hq : 2 ≤ q)
    {J Δ : ℝ} (hJ : 0 < J) (hΔ : 0 < Δ) :
    ∃ C_S : ℝ, 1 ≤ C_S ∧
      ∀ (L : ℕ) (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))),
          IsSquareGroundState q J Δ L Ω →
        ∀ (z : ℝ × ℝ) (u : ℝ), 0 ≤ u →
          ∀ j : Fin (ManyBody.nestedPatchCount u),
            ManyBody.regionEntropy
              (ManyBody.rectangleAreaLawState Ω)
              (ManyBody.nestedPatch (ManyBody.rectangularDomain L L) z u j.val) ≤ C_S *
                  (1 + u) := by
  obtain ⟨C_A, hA⟩ := harea.exists_squareEntropyAreaLawAt hq hJ hΔ
  exact ⟨max 1 (16 * C_A), le_max_left _ _, hA.nestedPatch_entropy_le⟩

end TNLean.PEPS.Approximation
