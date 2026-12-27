/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Ferromagnet.Cylinder
public import TNLean.PEPS.AreaLaw.Ferromagnet.SimpleGround

/-!
# A comparison theorem for inhomogeneous transverse Ising models

Two explicit finite-cylinder inequalities and a free-boundary reference
estimate are inputs. Lean passes to the two limits, identifies the Born law,
converts Pauli to threshold covariances, and bounds the entropy of every cut.
The external results supplying these inputs and the transfer-matrix
identification are discussed in `docs/new-results/ordered-spin-refinements.md`.
-/

@[expose] public section

open Finset Real

noncomputable section

namespace ManyBody.Ferromagnet

open SpinModel

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

/-- Untruncated longitudinal Pauli two-point function. -/
def pauliPair (p : (V → Fin 2) → ℝ) (i j : V) : ℝ :=
  ∑ x, p x * isingSpin (x i) * isingSpin (x j)

/-- Ding–Song–Sun, Corollary 1.3, specialized to the finite time circle.
The shifts multiply each transfer matrix by a scalar. -/
def IsCylinderFieldComparison (s t : I → V) : Prop :=
  ∀ (J : I → ℝ) (hJ : ∀ k, 0 ≤ J k) (h g : V → ℝ) (hg : ∀ i, 0 < g i)
    (E E' τ : ℝ), 0 < τ → ∀ N : ℕ, 3 ≤ N → ∀ i j, i ≠ j →
    pauliCov ((ising s t J hJ h g fun i ↦ (hg i).le).cylinder E τ N) i j ≤
      pauliPair ((ising s t J hJ 0 g fun i ↦ (hg i).le).cylinder E' τ N) i j

/-- Zero-field Griffiths monotonicity on the finite time circle. Increasing
a transverse rate decreases the corresponding vertical coupling. -/
def IsCylinderCouplingComparison (s t : I → V) : Prop :=
  ∀ (J R : I → ℝ) (hJ : ∀ k, 0 ≤ J k) (hR : ∀ k, 0 ≤ R k), J ≤ R →
    ∀ (g r : V → ℝ) (hg : ∀ i, 0 < g i) (hr : ∀ i, 0 < r i), r ≤ g →
    ∀ E E' τ : ℝ, 0 < τ → ∀ N : ℕ, 3 ≤ N → ∀ i j, i ≠ j →
    pauliPair ((ising s t J hJ 0 g fun i ↦ (hg i).le).cylinder E τ N) i j ≤
      pauliPair ((ising s t R hR 0 r fun i ↦ (hr i).le).cylinder E' τ N) i j

/-- The signed-field comparison at zero temperature, even with ground
degeneracy when the state is the normalized ground projection. -/
theorem ising_ground_comparison {s t : I → V}
    (hd : IsCylinderFieldComparison s t) (hk : IsCylinderCouplingComparison s t)
    {J R : I → ℝ} (hJ : ∀ k, 0 ≤ J k) (hR : ∀ k, 0 ≤ R k) (hJR : J ≤ R)
    (h : V → ℝ) {g r : V → ℝ} (hr : ∀ i, 0 < r i) (hrg : r ≤ g)
    (i j : V) (hne : i ≠ j) :
    pauliCov (ising s t J hJ h g (fun i ↦ (hr i).le.trans (hrg i))).groundLaw i j ≤
      pauliPair (ising s t R hR 0 r (fun i ↦ (hr i).le)).groundLaw i j := by
  have hg : ∀ i, 0 < g i := fun i ↦ (hr i).trans_le (hrg i)
  refine compare_ground _ _ (fun p ↦ pauliCov p i j) (fun p ↦ pauliPair p i j)
    (by unfold pauliCov; fun_prop) (by unfold pauliPair; fun_prop) ?_
  intro E E' τ hτ N hN
  exact (hd J hJ h g hg E 0 τ hτ N hN i j hne).trans
    (hk J R hJ hR hJR g r hg hr hrg 0 E' τ hτ N hN i j hne)

/-- **Strict edge law by reference comparison.** The same constant works for all
boxes, coupling disorder below the reference, arbitrary longitudinal fields,
and transverse rates above the reference. The reference can itself be
inhomogeneous if its two-point estimate is known. -/
theorem ising_cylinder_area (d : ℕ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a b : Fin d → ℤ) {I : Type} [Fintype I]
      (s t : I → integerBox a b), IsCylinderFieldComparison s t →
      IsCylinderCouplingComparison s t →
      ∀ (J R : I → ℝ) (hJ : ∀ k, 0 ≤ J k) (hR : ∀ k, 0 ≤ R k), J ≤ R →
      ∀ (h g r : integerBox a b → ℝ) (hr : ∀ i, 0 < r i) (hrg : r ≤ g),
      (∀ i j, i ≠ j →
        pauliPair (ising s t R hR 0 r fun i ↦ (hr i).le).groundLaw i j ≤
          C * exp (-(c * l1Dist i.val j.val))) →
      let M := ising s t J hJ h g fun i ↦ (hr i).le.trans (hrg i)
      ∀ {E : ℝ} {ψ : EuclideanSpace ℂ (↥(integerBox a b) → Fin 2)},
      ‖ψ‖ = 1 → IsLeast (spectrum ℝ M.interaction.hamiltonian) E →
      ψ ∈ groundSpace M.interaction.hamiltonian E →
      ∀ A, regionEntropy ψ A / log 2 ≤ K * (edgeBoundary (integerBoxGraph a b) A).card := by
  obtain ⟨K, hK, ha⟩ := ising_comparison_area d hC hc
  refine ⟨K, hK, ?_⟩
  intro a b I _ s t hd hk J R hJ hR hJR h g r hr hrg hdecay M E ψ hψ hE hm
  have hl := M.simple_ground (fun i ↦ (hr i).trans_le (hrg i)) hE hψ hm
  refine ha a b M hψ hE hl _ ?_ hdecay
  rw [← M.groundLaw_eq hψ hE hl]
  exact ising_ground_comparison hd hk hJ hR hJR h hr hrg

end ManyBody.Ferromagnet
