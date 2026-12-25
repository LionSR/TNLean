/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Cohomology.CocycleCohomology
public import TNLean.MPS.Symmetry.QuasiLocalFlow.GroundStateClass

/-!
# The class in `H²(G, ℂˣ)` of a gapped symmetric ground state

A gapped symmetric interaction with a unique ground state on long rings has a class in `H²(G, ℂˣ)`,
whether or not the ground states are matrix product states. It is the class of the factor system of
the operators at the end of an arc by which the symmetry of the arc acts on the ground states. It is
constant along continuous paths of gapped symmetric interactions.

The class is defined along an arc sequence and an ultrafilter. For the periodic states of a normal
matrix product tensor the factor system is that of the virtual representation, whatever the arc
sequence and the ultrafilter (`MPSTensor.exists_isApproxEdgeFamily`). For other ground states this
independence is not proved here. For split states of the infinite chain and finite groups the class
is due to Ogata, arXiv:1810.01045.

## Main definitions

* `MPSTensor.IsEdgeClass`: the class of approximate edge operators of a sequence of states.

## Main results

* `MPSTensor.IsArcSequence.existsUnique_isEdgeClass`: gapped symmetric ground states have exactly
  one class.
* `MPSTensor.IsArcSequence.isEdgeClass_eq_of_continuousOn`: the class is constant along continuous
  gapped symmetric paths.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, Section II.F, lines 949--956, for the
  expectation that classes in `H²` label gapped phases beyond matrix product states.
* Ogata, arXiv:1810.01045.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open Matrix ManyBody Set Filter groupCohomology ScalarCohomology

namespace MPSTensor

variable {d : ℕ} {ι : Type*} {N : ι → ℕ} {G : Type} [Group G]

/-- The class `x` in `H²(G, ℂˣ)` is the class of a factor system of approximate edge operators of
the states `ψ`, on the arcs `[a n, b n]` with radii `r n`, along the ultrafilter `𝒰`. -/
def IsEdgeClass (𝒰 : Ultrafilter ι) (a b : ∀ n, Fin (N n)) (r : ι → ℕ)
    (u : G →* unitaryGroup (Fin d) ℂ) (ψ : ∀ n, EuclideanSpace ℂ (Fin (N n) → Fin d))
    (x : H2 (Rep.ofMulDistribMulAction G ℂˣ)) : Prop :=
  ∃ (ω : ScalarCocycle G) (hω : IsMulCocycle₂ ω)
    (L R : G → ∀ n, MPVSpace (Fin d) (N n) →L[ℂ] MPVSpace (Fin d) (N n)),
    IsApproxEdgeFamily (𝒰 : Filter ι) ψ (fun n ↦ ballAlgebra d (a n) (r n))
      (fun n ↦ ballAlgebra d (b n) (r n)) (fun g n ↦ arcSymmetry u (a n) (b n) g)
      (fun g k ↦ (ω (g, k) : ℂ)) L R ∧
    H2π _ (cocyclesOfIsMulCocycle₂ hω) = x

/-- Cocycles that satisfy the coboundary relation have the same class. -/
private theorem H2π_eq_of_mul_eq {ω ω' : ScalarCocycle G} (hω : IsMulCocycle₂ ω)
    (hω' : IsMulCocycle₂ ω') (h : ∃ c : G → ℂ, (∀ g, c g ≠ 0) ∧
      ∀ g k, c g * c k * (ω (g, k) : ℂ) = (ω' (g, k) : ℂ) * c (g * k)) :
    H2π _ (cocyclesOfIsMulCocycle₂ hω) = H2π _ (cocyclesOfIsMulCocycle₂ hω') := by
  obtain ⟨c, hc, h⟩ := h
  refine (H2π_eq_iff_isMulCoboundary₂_div _ _).mpr ((isMulCoboundary₂_div_iff _ _).mpr
    ⟨fun g ↦ (Units.mk0 (c g) (hc g))⁻¹, fun g k ↦ Units.val_injective ?_⟩)
  have h1 := hc g
  have h2 := hc k
  have h3 := hc (g * k)
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
  field_simp
  linear_combination h g k

namespace IsArcSequence

variable [∀ n, NeZero (N n)] [NeZero d] {𝒰 : Ultrafilter ι} {J δ : ℝ} {a b : ∀ n, Fin (N n)}
  {r : ι → ℕ} {u : G →* unitaryGroup (Fin d) ℂ}

/-- **The class of a gapped symmetric ground state.** The unique ground states on long rings of a
gapped interaction with an on-site symmetry have exactly one class in `H²(G, ℂˣ)`. They need not be
matrix product states. -/
theorem existsUnique_isEdgeClass (h : IsArcSequence (𝒰 : Filter ι) a b r) (hδ : 0 < δ)
    {k : MPOTensor.ChainOperator d 2} {ψ : ∀ n, EuclideanSpace ℂ (Fin (N n) → Fin d)}
    (hψ1 : ∀ n, ‖ψ n‖ = 1) (hψ : ∀ᶠ n in (𝒰 : Filter ι), IsGappedRingState J δ k (ψ n))
    (hu : IsSymmetricInteraction u k) : ∃! x, IsEdgeClass 𝒰 a b r u ψ x := by
  have hcl := h.isClusteringFamily hδ hψ1 hψ
  have hunit := fun (g : G) n ↦ arcSymmetry_mem_unitary u (a n) (b n) g
  have hconj := fun (g : G) n P (hP : P ∈ ballAlgebra d (a n) (r n)) ↦
    arcSymmetry_conj_mem_ballAlgebra u (a n) (b n) (a n) (r n) g hP
  obtain ⟨ω, hω1, L, R, hLR⟩ := h.exists_isApproxEdgeFamily hδ hψ1 hψ hu
  have hω0 (g g' : G) : ω g g' ≠ 0 := norm_ne_zero_iff.mp (by rw [hω1]; exact one_ne_zero)
  have hcoc : IsMulCocycle₂ (fun p : G × G ↦ Units.mk0 (ω p.1 p.2) (hω0 _ _)) := fun g g' j ↦
    Units.val_injective (hLR.factor_mul_eq hcl hunit
      (fun g g' n ↦ arcSymmetry_mul u (a n) (b n) g g') hconj g g' j)
  refine ⟨_, ⟨_, hcoc, L, R, hLR, rfl⟩, ?_⟩
  rintro _ ⟨ω', hω', L', R', hLR', rfl⟩
  exact H2π_eq_of_mul_eq _ _ (hLR'.exists_factor_eq hcl hunit hconj hLR)

/-- **The class is constant along a continuous gapped symmetric path.** Let `k s`, `0 ≤ s ≤ 1`, be a
continuous path of two-site interactions whose Hamiltonians commute with the on-site symmetry and
have a gap at least `δ` on long rings. If the ground states at its two ends are unique, their
classes agree. -/
theorem isEdgeClass_eq_of_continuousOn (h : IsArcSequence (𝒰 : Filter ι) a b r) (hδ : 0 < δ)
    {k : ℝ → MPOTensor.ChainOperator d 2} (hk : ContinuousOn k (Icc 0 1))
    (hherm : ∀ s ∈ Icc (0 : ℝ) 1, (k s).IsHermitian) (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ‖k s‖ ≤ J)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, IsSymmetricInteraction u (k s))
    (hgap : ∀ᶠ n in (𝒰 : Filter ι), ∀ s ∈ Icc (0 : ℝ) 1, ∃ E,
      IsGapped (Interaction.translationInvariant (N n) (k s)).hamiltonian E δ)
    {ψ ψ' : ∀ n, EuclideanSpace ℂ (Fin (N n) → Fin d)} (hψ1 : ∀ n, ‖ψ n‖ = 1)
    (hψ1' : ∀ n, ‖ψ' n‖ = 1) (hψ : ∀ᶠ n in (𝒰 : Filter ι), IsGappedRingState J δ (k 0) (ψ n))
    (hψ' : ∀ᶠ n in (𝒰 : Filter ι), IsGappedRingState J δ (k 1) (ψ' n))
    {x x' : H2 (Rep.ofMulDistribMulAction G ℂˣ)} (hx : IsEdgeClass 𝒰 a b r u ψ x)
    (hx' : IsEdgeClass 𝒰 a b r u ψ' x') : x = x' := by
  obtain ⟨ω, hω, L, R, hLR, rfl⟩ := hx
  obtain ⟨ω', hω', L', R', hLR', rfl⟩ := hx'
  exact H2π_eq_of_mul_eq _ _
    (h.exists_factor_eq_of_continuousOn hδ hk hherm hJ hu hgap hψ1 hψ1' hψ hψ' hLR hLR')

end IsArcSequence

end MPSTensor
