/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Entropy.MovementEtaRegional
public import QICLean.ManyBody.Sites.Relabel
public import QICLean.ManyBody.Entropy.SupportedMarginalTails
public import QICLean.Entropy.Surprisal.FilterMoment
public import QICLean.ManyBody.Sites.RegionState
public import QICLean.ManyBody.Hamiltonian.RectangleInteraction
public import TNLean.PEPS.Tensor.SquareLattice.Basic
public import QICLean.ManyBody.Sites.Template.AmbientBoundary
public import TNLean.PEPS.AreaLaw.RegionalStates.Regions.TheoremStatements
public import QICLean.ManyBody.Entropy.PlaneBoundaryEntropy
public import TNLean.PEPS.AreaLaw.Collar.Scales.Exponents
public import QICLean.ManyBody.Entropy.Template.TwoFamilies
public import TNLean.PEPS.Tensor.Region.RegionBlock
public import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# The square-grid entropy area law at range one

The polynomial-PEPS argument imports the companion area law only for the
original open square with site and nearest-neighbor interactions. This module
states that specialization on the original grid, with regional entropy taken
in the original configuration coordinates and the boundary counted on the
original edges, and proves that regional entropies and crossing edges are
unchanged under the coordinate bijection to the integer rectangle. The
specialization itself is proved as `TNLean.PEPS.AreaLaw.squareEntropyAreaLaw`.

## Main definitions and results

* `finiteProductEntropy_relabel`: regional entropy is unchanged by relabeling sites.
* `card_edgeBoundary_rectangle`: original crossing edges and integer-domain
  crossing edges have the same number.
* `SquareEntropyAreaLawAt`: the square-grid area law for a family of states at a given
  constant.
* `SquareEntropyAreaLaw`: the range-one square-grid area law, as a proposition: some
  constant works for the ground states at every admissible `q`, `J` and `Δ`.

## References

* OpenAI, *Polynomial PEPS approximation of gapped square-grid ground states*,
  September 24, 2026, `01-preliminaries.tex`, lines 39–58, Proposition 2.1
  (`prop:area-law`); `00-introduction.tex`, lines 36–49, `eq:model` and
  `eq:global-gap`.
* OpenAI, *A two-dimensional area law from a global spectral gap*,
  September 24, 2026, Theorem 1.1 and Corollary 1.2.
  Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

Independently formalized from the manuscripts; no upstream Lean proof text is reused.
-/

@[expose] public section

open ManyBody (Config Qudits)
open scoped Matrix.Norms.L2Operator

open ManyBody (Edge SquareLatticeVertex squareLatticeGraph SquareLatticeSiteOrEdge SquareInteraction
  PlaneInteraction)

open scoped BigOperators ComplexOrder

noncomputable section

open ManyBody (IsGapped groundSpace)

namespace TNLean.PEPS.Approximation

section Relabel

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Relabeling the sites of a finite product state along a bijection leaves the
entropy of every region unchanged, once the region is relabeled as well. This is
the constant-dimension case of `ManyBody.regionEntropy_relabel`, with identity
basis maps. Source: polynomial-PEPS `01-preliminaries.tex`, lines 23–31,
definition of `S_ω(A)`. -/
theorem finiteProductEntropy_relabel (σ : V ≃ W) (q : ℕ)
    (Ω : EuclideanSpace ℂ (V → Fin q)) (A : Finset V) :
    ManyBody.regionEntropy
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (σ.arrowCongr (Equiv.refl (Fin q))) Ω)
        (A.map σ.toEmbedding) =
      ManyBody.regionEntropy Ω A := by
  have h := ManyBody.regionEntropy_relabel (X := fun _ : V ↦ Fin q) (X' := fun _ : W ↦ Fin q)
    A (A.map σ.toEmbedding) σ (by simp) (fun _ ↦ Equiv.refl _) Ω
  convert h using 2
  ext x
  rfl

end Relabel

/-- The original crossing edges of a cut correspond bijectively to the crossing
edges of the transported cut in the integer rectangle. Source: polynomial-PEPS
`01-preliminaries.tex`, lines 47–50, definition of `∂_Λ A`, and area-law
Section 1. -/
theorem card_edgeBoundary_rectangle {L : ℕ} (A : Finset (SquareLatticeVertex L L)) :
    (ManyBody.edgeBoundary (ManyBody.planeDomainGraph (ManyBody.rectangularDomain L L))
        (A.map (ManyBody.rectangleSiteEquiv L L).toEmbedding)).card =
      Fintype.card {e : Edge (squareLatticeGraph L L) // ManyBody.IsRegionBoundaryEdge A e} := by
  classical
  let σ := ManyBody.rectangleSiteEquiv L L
  have hadj : ∀ a b : SquareLatticeVertex L L,
      (ManyBody.planeDomainGraph (ManyBody.rectangularDomain L L)).Adj (σ a) (σ b) ↔
        (squareLatticeGraph L L).Adj a b :=
    fun a b ↦ (ManyBody.rectangleGraphIso L L).map_rel_iff
  have hmem : ∀ a : SquareLatticeVertex L L, σ a ∈ A.map σ.toEmbedding ↔ a ∈ A :=
    fun a ↦ by simp [σ]
  rw [Fintype.card_subtype]
  symm
  refine Finset.card_bij (fun e _ ↦ s(σ e.val.1, σ e.val.2)) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he
    rw [ManyBody.mk_mem_edgeBoundary_iff, hadj, hmem, hmem]
    refine ⟨e.property.2, ?_⟩
    rcases he.2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.2, h.1⟩
  · intro e _ f _ hef
    rcases Sym2.eq_iff.mp hef with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Subtype.ext (Prod.ext (σ.injective h₁) (σ.injective h₂))
    · have h₁ := σ.injective h₁
      have h₂ := σ.injective h₂
      have he := e.property.1
      have hf := f.property.1
      rw [h₁, h₂] at he
      exact (@lt_asymm (SquareLatticeVertex L L)
        instDistribLatticeOfLinearOrder.toSemilatticeInf.toPartialOrder.toPreorder _ _
        he hf).elim
  · intro z hz
    induction z using Sym2.ind with
    | mk x y =>
      rw [ManyBody.mk_mem_edgeBoundary_iff] at hz
      obtain ⟨hxy, hcut⟩ := hz
      obtain ⟨a, rfl⟩ := σ.surjective x
      obtain ⟨b, rfl⟩ := σ.surjective y
      rw [hadj] at hxy
      rw [hmem, hmem] at hcut
      refine ⟨ManyBody.Edge.ofAdj hxy, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold ManyBody.IsRegionBoundaryEdge ManyBody.Edge.ofAdj
        split_ifs <;> tauto
      · unfold ManyBody.Edge.ofAdj
        split_ifs
        · rfl
        · exact Sym2.eq_swap

/-- The square-grid entropy area law at fixed local dimension `q` for the family of states `G`,
with the given constant `C_A ≥ 0`: the entropy of every region of every state of the family `G`
is at most `C_A` times the number of original edges crossing the cut. Proposition 2.1
concerns the family `IsSquareGroundState q J Δ` of unit gapped ground vectors.
`SquareEntropyAreaLaw` asserts that some such constant exists for that family for all
`q ≥ 2` and `J, Δ > 0`.

Source: polynomial-PEPS Proposition 2.1 (`prop:area-law`),
`01-preliminaries.tex`, lines 39–52. -/
def SquareEntropyAreaLawAt (q : ℕ)
    (G : ∀ L : ℕ, EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q)) → Prop) (C_A : ℝ) :
    Prop :=
  0 ≤ C_A ∧
    ∀ L : ℕ, ∀ Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q)), G L Ω →
      ∀ A : Finset (SquareLatticeVertex L L),
        ManyBody.regionEntropy Ω A ≤
          C_A * Fintype.card {e : Edge (squareLatticeGraph L L) //
            ManyBody.IsRegionBoundaryEdge A e}

/-- The square-grid entropy area law of the polynomial-PEPS paper: for fixed
`q ≥ 2` and `J, Δ > 0`, one constant `C_A ≥ 0` bounds the entropy of every
region of every unit gapped ground vector of every open-square Hamiltonian of
the model, by `C_A` times the number of original edges crossing the cut.
The constant is chosen before the grid size, Hamiltonian, ground vector, and cut.
Source: polynomial-PEPS Proposition 2.1 (`prop:area-law`),
`01-preliminaries.tex`, lines 39–52, under `eq:model` and `eq:global-gap`
(`00-introduction.tex`, lines 36–49). This proposition is a theorem statement,
not a proof of that theorem. -/
def SquareEntropyAreaLaw : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ J Δ : ℝ, 0 < J → 0 < Δ →
    ∃ C_A : ℝ, SquareEntropyAreaLawAt q (IsSquareGroundState q J Δ) C_A

end TNLean.PEPS.Approximation
