/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Stability.CommutingTQO
public import TNLean.MPS.ParentHamiltonian.Commuting.Defs
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport

/-!
# Commuting Hamiltonians have zero correlation length

Let `P` be the projection onto the ground space of a frustration-free Hamiltonian with commuting
terms. If no term meets the supports of both `A` and `B`, then `P A B P = P A P B P`. So in every
ground state the correlation `⟨A B⟩ - ⟨A P B⟩` vanishes. If moreover the ground space does not
distinguish the values of `A`, the correlation `⟨A B⟩ - ⟨A⟩ ⟨B⟩` vanishes. This applies to the
parent Hamiltonians of renormalization fixed points.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, lines 876--880 and line 1020](https://arxiv.org/abs/2011.12127)
-/

public section

open Matrix
open scoped ComplexOrder

namespace ManyBody.Interaction

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset V} {Φ : Interaction X T}

local notation "P₀" => Φ.regionGroundProjection Finset.univ

/-- **Commuting terms give zero correlation length.** Let the terms be commuting and positive
semidefinite, and let no term meet both `D` and `E`. Then `P A B P = P A P B P` for all operators
`A` on `D` and `B` on `E`, where `P` is the projection onto the ground space.
Source: arXiv:2011.12127, lines 876--880 and line 1020. -/
theorem regionGroundProjection_mul_mul_mul_of_commute (hΦ : ∀ i, (Φ.term i).PosSemidef)
    (hc : ∀ i j, Commute (Φ.term i) (Φ.term j)) {D E : Finset V}
    (hDE : ∀ i, Disjoint (T i) D ∨ Disjoint (T i) E) {A B : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X D) (hB : B ∈ supportedOperators X E) :
    P₀ * (A * B) * P₀ = P₀ * (A * P₀ * B) * P₀ := by
  classical
  -- the terms that meet `D` lie in the region `C`, which does not meet `E`
  let C := (Finset.univ.filter fun i ↦ ¬ Disjoint (T i) D).biUnion T
  have hC (i) : T i ⊆ C ∨ Disjoint (T i) D := by
    by_cases h : Disjoint (T i) D
    · exact .inr h
    · exact .inl (Finset.subset_biUnion_of_mem T (by simpa using h))
  have hCE : Disjoint C E := by
    simp only [C, Finset.disjoint_biUnion_left, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun i hi ↦ (hDE i).resolve_left hi
  have h1 : P₀ * A * Φ.regionGroundProjection C = P₀ * A * P₀ := by
    have h2 := congrArg star (regionGroundProjection_mul_mul_univ hΦ hc hC (star_mem hA))
    simpa only [star_mul, star_star, ← mul_assoc,
      (Φ.isStarProjection_regionGroundProjection _).isSelfAdjoint.star_eq] using h2
  have h3 := (commute_of_mem_supportedOperators_of_disjoint
    (Φ.regionGroundProjection_mem_supportedOperators C) hB hCE).eq
  calc P₀ * (A * B) * P₀ = P₀ * A * (B * (Φ.regionGroundProjection C * P₀)) := by
        rw [regionGroundProjection_mul_of_subset hΦ (Finset.subset_univ C)]
        simp only [mul_assoc]
    _ = P₀ * A * Φ.regionGroundProjection C * (B * P₀) := by
        rw [← mul_assoc B, ← h3]
        simp only [mul_assoc]
    _ = _ := by
        rw [h1]
        simp only [mul_assoc]

/-- A ground state is invariant under the projection, so only compressed operators matter. -/
private lemma dotProduct_mulVec_eq_compress (hΦ : ∀ i, (Φ.term i).PosSemidef) {ψ : Config X → ℂ}
    (hψ : Φ.hamiltonian *ᵥ ψ = 0) (M : Matrix (Config X) (Config X) ℂ) :
    star ψ ⬝ᵥ M *ᵥ ψ = star ψ ⬝ᵥ (P₀ * M * P₀) *ᵥ ψ := by
  have h1 : P₀ *ᵥ ψ = ψ := (regionGroundProjection_mulVec_eq_self_iff hΦ).mpr fun i _ ↦
    (hamiltonian_mulVec_eq_zero_iff hΦ).mp hψ i
  have h2 : star ψ ᵥ* P₀ = star ψ := by
    have h3 := congrArg star h1
    rwa [star_mulVec, (Φ.isStarProjection_regionGroundProjection _).isSelfAdjoint.isHermitian.eq]
      at h3
  rw [← mulVec_mulVec, h1, ← mulVec_mulVec, dotProduct_mulVec (star ψ) P₀, h2]

/-- **Connected correlations vanish in every ground state.** For a ground state `ψ` of a
frustration-free Hamiltonian with commuting terms, `⟨ψ, A B ψ⟩ - ⟨ψ, A P B ψ⟩ = 0` if no term meets
the supports of both `A` and `B`. Source: arXiv:2011.12127, lines 876--880. -/
theorem dotProduct_mul_mulVec_eq_of_commute (hΦ : ∀ i, (Φ.term i).PosSemidef)
    (hc : ∀ i j, Commute (Φ.term i) (Φ.term j)) {D E : Finset V}
    (hDE : ∀ i, Disjoint (T i) D ∨ Disjoint (T i) E) {A B : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X D) (hB : B ∈ supportedOperators X E) {ψ : Config X → ℂ}
    (hψ : Φ.hamiltonian *ᵥ ψ = 0) :
    star ψ ⬝ᵥ (A * B) *ᵥ ψ = star ψ ⬝ᵥ (A * P₀ * B) *ᵥ ψ := by
  rw [dotProduct_mulVec_eq_compress hΦ hψ, dotProduct_mulVec_eq_compress hΦ hψ (A * P₀ * B),
    regionGroundProjection_mul_mul_mul_of_commute hΦ hc hDE hA hB]

/-- If the ground space does not distinguish the values of `A`, that is `P A P = z P`, the
expectation values in a normalized ground state factorize: `⟨A B⟩ = ⟨A⟩ ⟨B⟩`. The models with
topological quantum order are examples. Source: arXiv:2011.12127, line 1020. -/
theorem dotProduct_mul_mulVec_eq_mul_of_commute (hΦ : ∀ i, (Φ.term i).PosSemidef)
    (hc : ∀ i j, Commute (Φ.term i) (Φ.term j)) {D E : Finset V}
    (hDE : ∀ i, Disjoint (T i) D ∨ Disjoint (T i) E) {A B : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X D) (hB : B ∈ supportedOperators X E) {z : ℂ}
    (hz : P₀ * A * P₀ = z • P₀) {ψ : Config X → ℂ} (hψ : Φ.hamiltonian *ᵥ ψ = 0)
    (hψ1 : star ψ ⬝ᵥ ψ = 1) :
    star ψ ⬝ᵥ (A * B) *ᵥ ψ = (star ψ ⬝ᵥ A *ᵥ ψ) * (star ψ ⬝ᵥ B *ᵥ ψ) := by
  have hP := (Φ.isStarProjection_regionGroundProjection Finset.univ).isIdempotentElem.eq
  have h1 : star ψ ⬝ᵥ P₀ *ᵥ ψ = 1 := by
    have h := dotProduct_mulVec_eq_compress hΦ hψ 1
    rw [one_mulVec, hψ1, Matrix.mul_one, hP] at h
    exact h.symm
  have h2 : star ψ ⬝ᵥ A *ᵥ ψ = z := by
    rw [dotProduct_mulVec_eq_compress hΦ hψ, hz, smul_mulVec, dotProduct_smul, h1, smul_eq_mul,
      mul_one]
  have h3 : P₀ * (A * P₀ * B) * P₀ = z • (P₀ * B * P₀) := by
    calc _ = P₀ * A * P₀ * B * P₀ := by simp only [mul_assoc]
      _ = _ := by rw [hz, smul_mul_assoc, smul_mul_assoc]
  rw [dotProduct_mulVec_eq_compress hΦ hψ,
    regionGroundProjection_mul_mul_mul_of_commute hΦ hc hDE hA hB, h3, smul_mulVec,
    dotProduct_smul, ← dotProduct_mulVec_eq_compress hΦ hψ, h2, smul_eq_mul]

end ManyBody.Interaction

namespace MPSTensor

open MPTensor
open scoped Fin.NatCast

variable {d D : ℕ}

/-- **Zero correlation length of a commuting parent Hamiltonian.** Let the terms of the parent
Hamiltonian of a matrix product state on a ring commute, as for a renormalization fixed point. In
every ground state `ψ` and for operators `A` on `D₁` and `B` on `D₂` the correlation
`⟨A B⟩ - ⟨A P B⟩` vanishes if no window of `L` sites meets both regions, where `P` is the
projection onto the ground space. Source: arXiv:2011.12127, lines 876--880. -/
theorem IsCommutingParentHam.dotProduct_mul_mulVec_eq {M : MPSTensor d D} {L N : ℕ} [NeZero N]
    (h : IsCommutingParentHam M L N) {D₁ D₂ : Finset (Fin N)}
    (hD : ∀ i : Fin N, Disjoint ((Finset.range L).image fun j : ℕ ↦ i + (j : Fin N)) D₁ ∨
      Disjoint ((Finset.range L).image fun j : ℕ ↦ i + (j : Fin N)) D₂)
    {A B : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    (hA : A ∈ ManyBody.supportedOperators (fun _ ↦ Fin d) D₁)
    (hB : B ∈ ManyBody.supportedOperators (fun _ ↦ Fin d) D₂) {ψ : (Fin N → Fin d) → ℂ}
    (hψ : (parentRingInteraction M L N).hamiltonian *ᵥ ψ = 0) :
    star ψ ⬝ᵥ (A * B) *ᵥ ψ =
      star ψ ⬝ᵥ
        (A * (parentRingInteraction M L N).regionGroundProjection Finset.univ * B) *ᵥ ψ :=
  ManyBody.Interaction.dotProduct_mul_mulVec_eq_of_commute
    (fun i ↦ posSemidef_parentRingInteraction_term M L i)
    (fun i j ↦ Matrix.toLinAlgEquiv'.injective (by rw [map_mul, map_mul]; exact h i j)) hD hA hB hψ

end MPSTensor
