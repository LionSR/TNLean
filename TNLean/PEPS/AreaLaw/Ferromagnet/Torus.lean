/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Ferromagnet.Spin
public import QICLean.ManyBody.Sites.Lattice.RectangularTorus

/-!
# Transverse ferromagnets with periodic boundaries

Apply the graph area law to a rectangular discrete torus. All periods
are allowed, including periods one and two. The proof uses the polynomial
ball estimate on the torus to deduce a support size bound from the range.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder InnerProductSpace Matrix.Norms.L2Operator
open Matrix Real Finset

namespace ManyBody.Ferromagnet

/-- Uniform edge area law on periodic boxes, independent of all side lengths. -/
theorem torus_area_law {δ : ℝ} (hδ : 0 < δ) (d R q : ℕ) (b₀ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (P : Fin d → ℕ) [∀ i, NeZero (P i)]
      (X : (∀ i, ZMod (P i)) → Type) [∀ v, LinearOrder (X v)] [∀ v, Fintype (X v)],
      (∀ i, Fintype.card (X i) ≤ q) →
      ∀ {L : Type} [Fintype L] {D : L → Finset (∀ i, ZMod (P i))} {Φ : Interaction X D},
      (∀ l, (D l).Nonempty) →
      (∀ l, ∀ x ∈ D l, ∀ y ∈ D l, (rectangularTorusGraph P).edist x y ≤ R) →
      (∀ x, ∑ l with x ∈ D l, ‖Φ.term l‖ ≤ b₀) →
      (∀ l, (Φ.term l).IsHermitian) → IsTransverseFerromagnet Φ.hamiltonian →
      ∀ {E : ℝ} {ψ : EuclideanSpace ℂ (Config X)}, ‖ψ‖ = 1 →
      IsGapped Φ.hamiltonian E δ → groundSpace Φ.hamiltonian E = Submodule.span ℂ {ψ} →
      ∀ A : Finset (∀ i, ZMod (P i)), regionEntropy ψ A / log 2 ≤
        K * (edgeBoundary (rectangularTorusGraph P) A).card := by
  obtain ⟨K, hK, H⟩ := uniform_area_law hδ R ((2 * R + 1) ^ d) q d b₀ (2 ^ d)
  refine ⟨K, hK, ?_⟩
  intro P _ X _ _ hsize L _ D Φ hD hr hs
  apply H X hsize (rectangularTorusGraph.connected P)
  refine ⟨hD, hr, fun l ↦ ?_, hs, rectangularTorusGraph.card_sphere_le⟩
  obtain ⟨x, hx⟩ := hD l
  exact (card_le_card fun y hy ↦ mem_graphBall.mpr (hr l x hx y hy)).trans
    (rectangularTorusGraph.card_graphBall_le x R)

end ManyBody.Ferromagnet
