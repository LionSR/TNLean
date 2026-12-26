/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Stability.CommutingTQO
public import QICLean.ManyBody.Sites.Product.ProductVector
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

If the terms `hᵢ` are projections, `P` is the product of the local projections `1 - hᵢ`. So the
local projections map product states to ground states, these span the ground space, and a unique
ground state is, up to a factor, the image of a product state.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, lines 876--880 and line 1020](https://arxiv.org/abs/2011.12127)
-/

public section

open Matrix
open QuantumCircuit (productVector productVector_single)
open scoped ComplexOrder MatrixOrder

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

/-- **The ground projection of commuting projections.** If the terms `hᵢ` are commuting projections,
the projection onto the ground space is the product of the projections `1 - hᵢ`.
Source: arXiv:2011.12127, line 1020. -/
theorem regionGroundProjection_univ_eq_noncommProd (hp : ∀ i, IsStarProjection (Φ.term i))
    (hc : ∀ i j, Commute (Φ.term i) (Φ.term j)) :
    P₀ = Finset.univ.noncommProd (fun i ↦ 1 - Φ.term i) fun i _ j _ _ ↦
      (Commute.one_right _).sub_right ((Commute.one_left _).sub_left (hc i j)) := by
  classical
  have hΦ i : (Φ.term i).PosSemidef := nonneg_iff_posSemidef.mp (hp i).nonneg
  have h0 (i) : Φ.term i * P₀ = 0 := by
    refine Matrix.ext_of_mulVec_single fun σ ↦ ?_
    rw [← mulVec_mulVec, zero_mulVec]
    refine (regionGroundProjection_mulVec_eq_self_iff hΦ).mp ?_ i (Finset.subset_univ _)
    rw [mulVec_mulVec, (Φ.isStarProjection_regionGroundProjection _).isIdempotentElem.eq]
  have h0' (i) : P₀ * (1 - Φ.term i) = P₀ := by
    have h := congrArg star (h0 i)
    rw [star_mul, (Φ.isStarProjection_regionGroundProjection _).isSelfAdjoint.star_eq,
      (hp i).isSelfAdjoint.star_eq, star_zero] at h
    rw [mul_sub, mul_one, h, sub_zero]
  have hcc : ((Finset.univ : Finset ι) : Set ι).Pairwise
      (Function.onFun Commute fun i ↦ 1 - Φ.term i) := fun i _ j _ _ ↦
    (Commute.one_right _).sub_right ((Commute.one_left _).sub_left (hc i j))
  -- `P` absorbs the product `Q`, and the columns of `Q` are ground states.
  have h1 : P₀ * Finset.univ.noncommProd (fun i ↦ 1 - Φ.term i) hcc = P₀ :=
    Finset.noncommProd_induction _ _ hcc (fun M ↦ P₀ * M = P₀)
      (fun M N hM hN ↦ by rw [← mul_assoc, hM, hN]) (mul_one _) fun i _ ↦ h0' i
  refine h1.symm.trans (Matrix.ext_of_mulVec_single fun σ ↦ ?_)
  rw [← mulVec_mulVec, regionGroundProjection_mulVec_eq_self_iff hΦ]
  intro i _
  rw [mulVec_mulVec, ← Finset.mul_noncommProd_erase _ (Finset.mem_univ i), ← mul_assoc, mul_sub,
    mul_one, (hp i).isIdempotentElem.eq, sub_self, zero_mul, zero_mulVec]

/-- **Projected product states span the ground space.** The vectors `P (⨂ᵥ φᵥ)`, where `P` is the
projection onto the ground space, span the ground space. For commuting projections `hᵢ` they are
`∏ᵢ (1 - hᵢ) (⨂ᵥ φᵥ)` by `regionGroundProjection_univ_eq_noncommProd`.
Source: arXiv:2011.12127, line 1020. -/
theorem span_range_regionGroundProjection_mulVec_productVector
    (hΦ : ∀ i, (Φ.term i).PosSemidef) :
    Submodule.span ℂ (Set.range fun φ : (v : V) → X v → ℂ ↦ P₀ *ᵥ productVector φ) =
      Φ.hamiltonian.mulVecLin.ker := by
  classical
  refine le_antisymm (Submodule.span_le.mpr ?_) fun ψ hψ ↦ ?_
  · rintro _ ⟨φ, rfl⟩
    refine (hamiltonian_mulVec_eq_zero_iff hΦ).mpr fun i ↦
      (regionGroundProjection_mulVec_eq_self_iff hΦ).mp ?_ i (Finset.subset_univ _)
    rw [mulVec_mulVec, (Φ.isStarProjection_regionGroundProjection _).isIdempotentElem.eq]
  · have h1 : P₀ *ᵥ ψ = ψ := (regionGroundProjection_mulVec_eq_self_iff hΦ).mpr fun i _ ↦
      (hamiltonian_mulVec_eq_zero_iff hΦ).mp hψ i
    have h2 : ψ = ∑ σ, ψ σ • Pi.single σ (1 : ℂ) := pi_eq_sum_univ' ψ
    rw [← h1, h2, mulVec_sum]
    refine Submodule.sum_mem _ fun σ _ ↦ ?_
    rw [mulVec_smul, ← productVector_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- **A unique ground state is a projected product state.** If the ground space is spanned by
`ψ ≠ 0`, the ground projection maps some product vector to a nonzero multiple of `ψ`.
Source: arXiv:2011.12127, line 1020. -/
theorem exists_regionGroundProjection_mulVec_productVector_eq_smul
    (hΦ : ∀ i, (Φ.term i).PosSemidef) {ψ : Config X → ℂ} (hψ0 : ψ ≠ 0)
    (hψ : Φ.hamiltonian.mulVecLin.ker = Submodule.span ℂ {ψ}) :
    ∃ (φ : (v : V) → X v → ℂ) (c : ℂ), c ≠ 0 ∧ P₀ *ᵥ productVector φ = c • ψ := by
  have h1 := span_range_regionGroundProjection_mulVec_productVector hΦ
  rw [hψ] at h1
  by_contra! h
  refine hψ0 ?_
  have h2 : Submodule.span ℂ {ψ} = ⊥ := by
    rw [← h1, Submodule.span_eq_bot]
    rintro _ ⟨φ, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h1.le (Submodule.subset_span ⟨φ, rfl⟩))
    by_cases hc0 : c = 0
    · exact hc.symm.trans (by rw [hc0, zero_smul])
    · exact absurd hc.symm (h φ c hc0)
  simpa using h2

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
