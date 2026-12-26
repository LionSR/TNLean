/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Ferromagnet.Spin
public import TNLean.PEPS.AreaLaw.Ferromagnet.Interaction
public import QICLean.ManyBody.Sites.Lattice.IntegerBoxGraph

/-!
# Transverse ferromagnets on finite lattice boxes

The proof specializes the uniform graph theorem to boxes in any fixed
dimension, in particular dimension three. The bound assumes only a range
and an incident norm bound for the interaction, together with the model
class, Hermiticity and the unique gapped ground state.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder InnerProductSpace Matrix.Norms.L2Operator
open Matrix Real Finset

namespace ManyBody.Ferromagnet

/-- **Uniform edge area law on boxes in dimension `d`**, including `d = 3`.
The size of the box and all data of the cut are quantified after `K`. -/
theorem box_area_law {δ : ℝ} (hδ : 0 < δ) (d R q : ℕ) (b₀ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (a b : Fin d → ℤ), (integerBox a b).Nonempty →
    ∀ (X : integerBox a b → Type) [∀ v, LinearOrder (X v)] [∀ v, Fintype (X v)],
      (∀ i, Fintype.card (X i) ≤ q) →
      ∀ {L : Type} [Fintype L] {D : L → Finset (integerBox a b)} {Φ : Interaction X D},
      (∀ l, (D l).Nonempty) →
      (∀ l, ∀ x ∈ D l, ∀ y ∈ D l, l1Dist x.val y.val ≤ R) →
      (∀ x, ∑ l with x ∈ D l, ‖Φ.term l‖ ≤ b₀) →
      (∀ l, (Φ.term l).IsHermitian) → IsTransverseFerromagnet Φ.hamiltonian →
      ∀ {E : ℝ} {ψ : EuclideanSpace ℂ (Config X)}, ‖ψ‖ = 1 →
      IsGapped Φ.hamiltonian E δ → groundSpace Φ.hamiltonian E = Submodule.span ℂ {ψ} →
      ∀ A : Finset (integerBox a b), regionEntropy ψ A / log 2 ≤
        K * (edgeBoundary (integerBoxGraph a b) A).card := by
  obtain ⟨K, hK, H⟩ := uniform_area_law hδ R ((2 * R + 1) ^ d) q d b₀ (2 ^ d)
  refine ⟨K, hK, ?_⟩
  intro a b hne X _ _ hsize L _ D Φ hD hr hs
  apply H X hsize (integerBoxGraph.connected hne)
  exact ⟨hD, fun l x hx y hy ↦ by
    rw [integerBoxGraph.edist]
    exact Nat.cast_le.mpr (hr l x hx y hy),
    fun l ↦ card_subset_le_of_diam_le (hr l), hs, integerBoxGraph.card_sphere_le⟩

/-- **Edge area law for the explicit pair Hamiltonian**. This applies in
particular to `SpinModel.ising` and `SpinModel.spinS`. There is no separate
positivity, Hermiticity, graph growth or correlation hypothesis. -/
theorem SpinModel.box_area_law {δ : ℝ} (hδ : 0 < δ) (d R q : ℕ) (b₀ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (a b : Fin d → ℤ), (integerBox a b).Nonempty →
    ∀ (n : integerBox a b → ℕ), (∀ i, n i ≤ q) →
    ∀ {I : Type} [Fintype I] (M : SpinModel n I),
      (∀ k, l1Dist (M.left k).val (M.right k).val ≤ R) →
      (∀ x, ∑ l with x ∈ M.support l, ‖M.interaction.term l‖ ≤ b₀) →
      ∀ {E : ℝ} {ψ : EuclideanSpace ℂ (Config (fun i ↦ Fin (n i)))}, ‖ψ‖ = 1 →
      IsGapped M.interaction.hamiltonian E δ →
      groundSpace M.interaction.hamiltonian E = Submodule.span ℂ {ψ} →
      ∀ A : Finset (integerBox a b), regionEntropy ψ A / log 2 ≤
        K * (edgeBoundary (integerBoxGraph a b) A).card := by
  obtain ⟨K, hK, H⟩ := Ferromagnet.box_area_law hδ d R q b₀
  refine ⟨K, hK, ?_⟩
  intro a b hne n hsize I _ M hr hs
  refine H a b hne (fun i ↦ Fin (n i)) (by simpa using hsize) M.support_nonempty ?_ hs
    M.hermitian M.isTransverseFerromagnet
  rintro (i | k) x hx y hy
  · simp only [SpinModel.support, mem_singleton] at hx hy
    simp [hx, hy]
  · simp only [SpinModel.support, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp
    · exact hr k
    · rw [l1Dist_comm]
      exact hr k
    · simp

end ManyBody.Ferromagnet
