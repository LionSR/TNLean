/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusInformation.Relabel
import QICLean.Analysis.Norm.L2OpNormReindex

/-!
# Opening an arbitrary finite-range torus interaction

Transport the terms by a permutation and sum those having the
same support. The incident norm sum bounds each resulting plane
term. The full Hamiltonian changes only by a permutation of its
configuration basis.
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

/-- Range measured in the sup metric, with a bound on the incident
sum of norms. Repeated supports are allowed. -/
structure LocalTerms {ι : Type} [Fintype ι] {S : ι → Finset (TorusVertex n n)}
    (Φ : Interaction (Qudits (TorusVertex n n) q) S) (R : ℕ) (J : ℝ) : Prop where
  hermitian : ∀ i, (Φ.term i).IsHermitian
  nonempty : ∀ i, (S i).Nonempty
  diameter : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, boxGap x y ≤ R
  incident : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J

namespace LocalTerms

variable (h : LocalTerms Φ R J) (V : Box n n)

/-- The actual integer support of each transported term. -/
noncomputable def support (i : ι) : AdmissibleSupport (rectangularDomain n n) (4 * R) :=
  ⟨_, V.admissible (h.nonempty i) (h.diameter i)⟩

/-- One plane term per support, allowing multiple original terms on it. -/
noncomputable def collect : PlaneInteraction (rectangularDomain n n) q (4 * R) where
  term X := ∑ i : ι with h.support V i = X, reindex (V.config q) (V.config q) (Φ.term i)
  mem X := by
    apply Subalgebra.sum_mem
    intro i hi
    rw [← (Finset.mem_filter.mp hi).2]
    exact reindex_siteConfigurationEquiv_mem_supportedOperators (X := Qudits _ q)
      (X' := Qudits _ q) V.plane (fun _ ↦ Equiv.refl _)
      (fun _ ↦ (Finset.mem_map' V.plane.toEmbedding).symm) (Φ.mem i)

theorem collect_hermitian (X : AdmissibleSupport (rectangularDomain n n) (4 * R)) :
    ((h.collect V).term X).IsHermitian := by
  apply IsSelfAdjoint.isHermitian
  apply isSelfAdjoint_sum
  exact fun i _ ↦ ((h.hermitian i).reindex _).isSelfAdjoint

theorem collect_sum :
    (h.collect V).hamiltonian = reindex (V.config q) (V.config q) Φ.hamiltonian := by
  unfold LocalInteraction.hamiltonian
  rw [← coe_reindexLinearEquiv ℂ ℂ, map_sum]
  exact Finset.sum_fiberwise Finset.univ (h.support V)
    (fun i ↦ reindex (V.config q) (V.config q) (Φ.term i))

theorem collect_norm (X : AdmissibleSupport (rectangularDomain n n) (4 * R)) :
    ‖(h.collect V).term X‖ ≤ J := by
  obtain ⟨x, hx⟩ := X.property.1
  have hsub : (Finset.univ.filter fun i ↦ h.support V i = X) ⊆
      Finset.univ.filter fun i ↦ V.plane.symm x ∈ S i := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_map_equiv.mp ?_⟩
    change x ∈ (h.support V i).val
    rwa [(Finset.mem_filter.mp hi).2]
  unfold collect
  refine (norm_sum_le _ _).trans ?_
  simp only [l2_opNorm_reindex]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ norm_nonneg _)).trans
    (h.incident _)

end LocalTerms

end TNLean.PEPS.TorusInformation
