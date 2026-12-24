/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.TensorProduct.EuclideanFiberwiseMap
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Analysis.CStarAlgebra.Classes
import QICLean.Spectral.Gap.WeightedPositiveKernel

/-!
# The parent Hamiltonian of an open chain

The sites of the chain may have different finite physical alphabets and the bonds different
dimensions, as happens after grouping consecutive spins into blocks. For two adjacent sites with
matrices \(A_x\) and \(B_y\), the local term is the orthogonal projection onto the complement of
\(\{(x,y)\mapsto\operatorname{tr}(XA_xB_y)\}\), acting as the identity on the other sites. The
parent Hamiltonian is the sum of these terms over the adjacent pairs.

A vector is annihilated by the local term at a pair exactly when its coefficients have the form
\(\operatorname{tr}(X_\sigma A_{\sigma_i}B_{\sigma_j})\) with \(X_\sigma\) independent of the
letters at the pair. By positivity a vector is annihilated by the Hamiltonian exactly when this
holds at every adjacent pair.

Source: PGVWC07, arXiv:quant-ph/0608197, Theorem 9 and the first step of its proof,
`Papers/quant-ph_0608197/MPSarchive.tex`, lines 1195–1220.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

section Pair

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]

/-- Separate the coordinates at two sites from the coordinates at all other sites.
Source: PGVWC07, equation unique-OBC, lines 1213–1220. -/
def pairConfigurationEquiv (β : ι → Type*) (i j : ι) (hji : j ≠ i) :
    ((k : ι) → β k) ≃ (β i × β j) ×
      ((k : {k : {k : ι // k ≠ i} // k ≠ ⟨j, hji⟩}) → β k.val.val) :=
  (Equiv.piSplitAt i β).trans
    (((Equiv.refl (β i)).prodCongr
      (Equiv.piSplitAt ⟨j, hji⟩ (fun k : {k : ι // k ≠ i} ↦ β k.val))).trans
      (Equiv.prodAssoc _ _ _).symm)

/-- The separation of a pair of sites as an isometry of Euclidean spaces.
Source: PGVWC07, equation unique-OBC, lines 1213–1220. -/
noncomputable def pairConfigurationReindex (β : ι → Type*) [∀ k, Fintype (β k)]
    (i j : ι) (hji : j ≠ i) :
    EuclideanSpace ℂ ((k : ι) → β k) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((β i × β j) ×
        ((k : {k : {k : ι // k ≠ i} // k ≠ ⟨j, hji⟩}) → β k.val.val)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (pairConfigurationEquiv β i j hji)

/-- The boundary map \(X\mapsto(\operatorname{tr}(XA_xB_y))_{x,y}\) of two adjacent sites.
Source: PGVWC07, Theorem 9, lines 1201–1205. -/
noncomputable def rectangularPairBoundary {I K : Type*} [Fintype I] [Fintype K]
    (A : I → Matrix a b ℂ) (B : K → Matrix b c ℂ) :
    Matrix c a ℂ →ₗ[ℂ] EuclideanSpace ℂ (I × K) :=
  (WithLp.linearEquiv 2 ℂ ((I × K) → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi fun ik ↦ (Matrix.traceLinearMap c ℂ ℂ).comp
      (_root_.mulRightLinearMap c ℂ (A ik.1 * B ik.2)))

/-- The orthogonal projection onto the complement of the boundary range of a pair of sites,
acting as the identity on the other sites. Source: PGVWC07, Theorem 9, lines 1201–1217. -/
noncomputable def physicalPairParentTerm (β : ι → Type*) [∀ k, Fintype (β k)]
    (i j : ι) (hji : j ≠ i) (A : β i → Matrix a b ℂ) (B : β j → Matrix b c ℂ) :
    EuclideanSpace ℂ ((k : ι) → β k) →ₗ[ℂ] EuclideanSpace ℂ ((k : ι) → β k) :=
  (pairConfigurationReindex β i j hji).symm.toLinearEquiv.conj
    (ContinuousLinearMap.rightFiberwiseMap
      (S := (k : {k : {k : ι // k ≠ i} // k ≠ ⟨j, hji⟩}) → β k.val.val)
      (LinearMap.range (rectangularPairBoundary A B))ᗮ.starProjection).toLinearMap

variable (β : ι → Type*) [∀ k, Fintype (β k)] (i j : ι) (hji : j ≠ i)
  (A : β i → Matrix a b ℂ) (B : β j → Matrix b c ℂ)

/-- Every local parent term is positive.
Source: PGVWC07, Theorem 9 proof, lines 1213–1217. -/
theorem physicalPairParentTerm_isPositive :
    (physicalPairParentTerm β i j hji A B).IsPositive := by
  rw [physicalPairParentTerm, LinearEquiv.conj_apply, LinearMap.comp_assoc]
  exact (LinearMap.isPositive_linearIsometryEquiv_conj_iff
    (pairConfigurationReindex β i j hji).symm).mpr
    (ContinuousLinearMap.isSymmetricProjection_rightFiberwiseMap _
      (Submodule.isSymmetricProjection_starProjection _)).isPositive

/-- A vector is annihilated by the local term at a pair of sites exactly when its coefficients
are \(\operatorname{tr}(X_\sigma A_{\sigma_i}B_{\sigma_j})\) for matrices \(X_\sigma\) that do
not depend on the letters at the pair.
Source: PGVWC07, equation unique-OBC, lines 1213–1220. -/
theorem physicalPairParentTerm_apply_eq_zero_iff (ψ : EuclideanSpace ℂ ((k : ι) → β k)) :
    physicalPairParentTerm β i j hji A B ψ = 0 ↔
      ∃ X : ((k : ι) → β k) → Matrix c a ℂ,
        (∀ σ τ, (∀ k, k ≠ i → k ≠ j → σ k = τ k) → X σ = X τ) ∧
          ∀ σ, ψ σ = Matrix.trace (X σ * A (σ i) * B (σ j)) := by
  let Q := pairConfigurationEquiv β i j hji
  let U := pairConfigurationReindex β i j hji
  let G := LinearMap.range (rectangularPairBoundary A B)
  have hfiber : physicalPairParentTerm β i j hji A B ψ = 0 ↔
      ∀ η, ∃ X : Matrix c a ℂ, ∀ x y,
        ψ (Q.symm ((x, y), η)) = Matrix.trace (X * A x * B y) := by
    rw [← U.map_eq_zero_iff, show U (physicalPairParentTerm β i j hji A B ψ) =
      ContinuousLinearMap.rightFiberwiseMap Gᗮ.starProjection (U ψ) from U.apply_symm_apply _]
    refine (ContinuousLinearMap.mem_ker_rightFiberwiseMap_iff _ _).trans (forall_congr' fun η ↦ ?_)
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal,
      LinearMap.mem_range]
    refine exists_congr fun X ↦ ⟨fun h x y ↦ ?_, fun h ↦ PiLp.ext fun xy ↦ ?_⟩
    · rw [Matrix.mul_assoc]
      exact (congrArg (fun v ↦ v (x, y)) h).symm
    · have := h xy.1 xy.2
      rw [Matrix.mul_assoc] at this
      exact this.symm
  rw [hfiber]
  constructor
  · intro h
    choose X hX using h
    refine ⟨fun σ ↦ X (Q σ).2, fun σ τ h ↦ congrArg X (funext fun k ↦ ?_), fun σ ↦ ?_⟩
    · exact h _ k.val.property fun hk ↦ k.property (Subtype.ext hk)
    · have h := hX (Q σ).2 (σ i) (σ j)
      rwa [show (((σ i, σ j), (Q σ).2) : (β i × β j) × _) = Q σ from rfl,
        Q.symm_apply_apply] at h
  · rintro ⟨X, hindep, hX⟩ η
    by_cases hne : Nonempty (β i × β j)
    · obtain ⟨xy⟩ := hne
      refine ⟨X (Q.symm (xy, η)), fun x y ↦ ?_⟩
      have hQ := Q.apply_symm_apply ((x, y), η)
      have hQ' := Q.apply_symm_apply (xy, η)
      rw [hX, hindep (Q.symm ((x, y), η)) (Q.symm (xy, η)) fun k hi hj ↦
        congrFun ((congrArg Prod.snd hQ).trans (congrArg Prod.snd hQ').symm)
          ⟨⟨k, hi⟩, fun h ↦ hj (congrArg Subtype.val h)⟩,
        show Q.symm ((x, y), η) i = x from congrArg (fun p ↦ p.1.1) hQ,
        show Q.symm ((x, y), η) j = y from congrArg (fun p ↦ p.1.2) hQ]
    · exact ⟨0, fun x y ↦ (hne ⟨(x, y)⟩).elim⟩

end Pair

/-- The parent Hamiltonian of an open chain: the sum over adjacent pairs of the complementary
projections of the pair boundary ranges. Source: PGVWC07, Theorem 9, lines 1195–1217. -/
noncomputable def varyingPhysicalParentHamiltonian {N : ℕ}
    (β : Fin N → Type*) [∀ k, Fintype (β k)] (D : ℕ → ℕ)
    (A : ∀ k : Fin N, β k → Matrix (Fin (D k.val)) (Fin (D (k.val + 1))) ℂ) :
    EuclideanSpace ℂ ((k : Fin N) → β k) →ₗ[ℂ]
      EuclideanSpace ℂ ((k : Fin N) → β k) :=
  ∑ p : Fin (N - 1), physicalPairParentTerm β
    ⟨p.val, by omega⟩ ⟨p.val + 1, by omega⟩
    (fun h ↦ Nat.succ_ne_self p.val (congrArg Fin.val h))
    (A ⟨p.val, by omega⟩) (A ⟨p.val + 1, by omega⟩)

variable {N : ℕ} (β : Fin N → Type*) [∀ k, Fintype (β k)] (D : ℕ → ℕ)
  (A : ∀ k : Fin N, β k → Matrix (Fin (D k.val)) (Fin (D (k.val + 1))) ℂ)

/-- The open parent Hamiltonian is positive.
Source: PGVWC07, Theorem 9 proof, lines 1213–1217. -/
theorem varyingPhysicalParentHamiltonian_isPositive :
    (varyingPhysicalParentHamiltonian β D A).IsPositive :=
  LinearMap.isPositive_sum Finset.univ fun _ _ ↦ physicalPairParentTerm_isPositive β _ _ _ _ _

/-- A vector is annihilated by the open parent Hamiltonian exactly when, at every adjacent pair,
its coefficients are traces of the pair of matrices against a boundary matrix that does not
depend on the letters at the pair. Neither a spanning condition nor a normalization is needed.
Source: PGVWC07, equation unique-OBC, lines 1213–1220. -/
theorem varyingPhysicalParentHamiltonian_apply_eq_zero_iff
    (ψ : EuclideanSpace ℂ ((k : Fin N) → β k)) :
    varyingPhysicalParentHamiltonian β D A ψ = 0 ↔
      ∀ (p : ℕ) (hp : p + 1 < N),
        ∃ X : ((k : Fin N) → β k) → Matrix (Fin (D (p + 2))) (Fin (D p)) ℂ,
          (∀ σ τ, (∀ k : Fin N, k.val ≠ p → k.val ≠ p + 1 → σ k = τ k) → X σ = X τ) ∧
            ∀ σ, ψ σ = Matrix.trace (X σ * A ⟨p, by omega⟩ (σ ⟨p, by omega⟩) *
              A ⟨p + 1, hp⟩ (σ ⟨p + 1, hp⟩)) := by
  refine (WeightedPositiveKernel.apply_sum_eq_zero_iff
    (fun _ ↦ physicalPairParentTerm_isPositive β _ _ _ _ _) ψ).trans ?_
  simp only [physicalPairParentTerm_apply_eq_zero_iff, ne_eq, Fin.ext_iff]
  exact ⟨fun h p hp ↦ h ⟨p, by omega⟩, fun h p ↦ h p.val (by omega)⟩

end Matrix
