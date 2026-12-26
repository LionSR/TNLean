/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.QCA.QuasiLocal.QuasiLocalBlocking
public import TNLean.QCA.State.StateSpace

/-!
# State and purity transport under site grouping

A star-algebra equivalence of quasi-local observable algebras induces a
continuous linear equivalence of their functional spaces by inverse
precomposition. This equivalence preserves the functional norm and maps the
entire normalized positive state space onto the entire state space. Hence it
preserves pure states, understood as extreme points among all states.

Applying this construction to the existing site-blocking equivalence transports
states from the blocked lattice to the original lattice. No translation
invariance is assumed. These are consequences of the observable-algebra
identification; they do not identify a particular periodic GVBS presentation
or its finite-interval support spaces.

## References

* Nachtergaele, *The spectral gap for some spin chains with discrete symmetry breaking*, Commun.
  Math. Phys. 175 (1996), arXiv:cond-mat/9410110, lines 825--836 (regrouping of sites) and
  1469--1482 (states and purity).
* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2308 and
  2313--2320: site grouping.
-/

@[expose] public section

open scoped ComplexOrder

namespace SpinChain

variable {α₁ α₂ : Type*} [Fintype α₁] [DecidableEq α₁] [Nonempty α₁]
  [Fintype α₂] [DecidableEq α₂] [Nonempty α₂]

/-- A star-algebra equivalence transports continuous state functionals by
inverse precomposition. This is the abstract state transport for the grouping
of sites in Nachtergaele, arXiv:cond-mat/9410110, lines 825--836. -/
noncomputable def quasiLocalFunctionalCongr
    (e : QuasiLocalAlgebra α₁ ≃⋆ₐ[ℂ] QuasiLocalAlgebra α₂) :
    (QuasiLocalAlgebra α₁ →L[ℂ] ℂ) ≃L[ℂ] (QuasiLocalAlgebra α₂ →L[ℂ] ℂ) :=
  let E : QuasiLocalAlgebra α₁ ≃L[ℂ] QuasiLocalAlgebra α₂ :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := map_add e
      map_smul' := map_smul e
      continuous_toFun := (StarAlgEquiv.isometry e).continuous
      continuous_invFun := (StarAlgEquiv.isometry e.symm).continuous }
  ContinuousLinearEquiv.arrowCongr E (ContinuousLinearEquiv.refl ℂ ℂ)

/-- Evaluation of inverse precomposition.
Source: Nachtergaele, arXiv:cond-mat/9410110, lines 825--836. -/
@[simp] theorem quasiLocalFunctionalCongr_apply
    (e : QuasiLocalAlgebra α₁ ≃⋆ₐ[ℂ] QuasiLocalAlgebra α₂)
    (ω : QuasiLocalAlgebra α₁ →L[ℂ] ℂ) (X : QuasiLocalAlgebra α₂) :
    quasiLocalFunctionalCongr e ω X = ω (e.symm X) := rfl

private theorem norm_eq_of_forall_apply_symm {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) {ω : A →L[ℂ] ℂ} {ψ : B →L[ℂ] ℂ} (h : ∀ X, ψ X = ω (e.symm X)) :
    ‖ψ‖ = ‖ω‖ := by
  refine le_antisymm (ψ.opNorm_le_bound (norm_nonneg ω) fun X => ?_)
    (ω.opNorm_le_bound (norm_nonneg ψ) fun X => ?_)
  · rw [h, ← StarAlgEquiv.norm_map e.symm X]
    exact ω.le_opNorm _
  · rw [← StarAlgEquiv.norm_map e X, ← e.symm_apply_apply X, ← h, e.symm_apply_apply]
    exact ψ.le_opNorm _

private theorem forall_nonneg_star_mul_self_iff {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (ω : A →L[ℂ] ℂ) :
    (∀ X, 0 ≤ ω (e.symm (star X * X))) ↔ ∀ X, 0 ≤ ω (star X * X) := by
  refine ⟨fun h X => ?_, fun h X => ?_⟩
  · simpa only [map_mul, map_star, e.symm_apply_apply] using h (e X)
  · rw [map_mul, map_star]
    exact h _

private theorem apply_mem_extremePoints_image_iff {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] (E : V ≃L[ℂ] W) (s : Set V) (x : V) :
    E x ∈ (E '' s).extremePoints ℝ ↔ x ∈ s.extremePoints ℝ := by
  have h : E '' s.extremePoints ℝ = (E '' s).extremePoints ℝ :=
    image_extremePoints (E.toLinearEquiv.restrictScalars ℝ) s
  rw [← h, E.injective.mem_set_image]

/-- Inverse precomposition by a star-algebra equivalence preserves the
functional norm. Source: Nachtergaele, arXiv:cond-mat/9410110, lines 825--836. -/
theorem norm_quasiLocalFunctionalCongr
    (e : QuasiLocalAlgebra α₁ ≃⋆ₐ[ℂ] QuasiLocalAlgebra α₂)
    (ω : QuasiLocalAlgebra α₁ →L[ℂ] ℂ) :
    ‖quasiLocalFunctionalCongr e ω‖ = ‖ω‖ :=
  norm_eq_of_forall_apply_symm e (quasiLocalFunctionalCongr_apply e ω)

/-- A star-algebra equivalence preserves normalization and positivity of states.
Source: Nachtergaele, arXiv:cond-mat/9410110, lines 825--836 and 854--887. -/
@[simp] theorem quasiLocalFunctionalCongr_mem_stateSpace_iff
    (e : QuasiLocalAlgebra α₁ ≃⋆ₐ[ℂ] QuasiLocalAlgebra α₂)
    (ω : QuasiLocalAlgebra α₁ →L[ℂ] ℂ) :
    quasiLocalFunctionalCongr e ω ∈ quasiLocalStateSpace α₂ ↔
      ω ∈ quasiLocalStateSpace α₁ := by
  change ‖quasiLocalFunctionalCongr e ω‖ = 1 ∧ ω (e.symm 1) = 1 ∧
      (∀ X, 0 ≤ ω (e.symm (star X * X))) ↔
    ‖ω‖ = 1 ∧ ω 1 = 1 ∧ ∀ X, 0 ≤ ω (star X * X)
  rw [norm_quasiLocalFunctionalCongr, forall_nonneg_star_mul_self_iff,
    show e.symm 1 = 1 from e.symm.toAlgEquiv.map_one]

/-- The induced functional equivalence maps the entire state space onto
the entire state space. Source: Nachtergaele, arXiv:cond-mat/9410110,
lines 825--836 and 854--887. -/
theorem quasiLocalFunctionalCongr_image_stateSpace
    (e : QuasiLocalAlgebra α₁ ≃⋆ₐ[ℂ] QuasiLocalAlgebra α₂) :
    quasiLocalFunctionalCongr e '' quasiLocalStateSpace α₁ = quasiLocalStateSpace α₂ := by
  ext ω
  obtain ⟨ω, rfl⟩ := EquivLike.surjective (quasiLocalFunctionalCongr e) ω
  simp only [(EquivLike.injective (quasiLocalFunctionalCongr e)).mem_set_image,
    quasiLocalFunctionalCongr_mem_stateSpace_iff]

/-- Purity, defined by extremality among all states, is invariant under
star-algebra equivalence. No translation invariance is assumed.
Source: Nachtergaele, arXiv:cond-mat/9410110, lines 825--836 and 1469--1482. -/
@[simp] theorem isPureQuasiLocalState_quasiLocalFunctionalCongr_iff
    (e : QuasiLocalAlgebra α₁ ≃⋆ₐ[ℂ] QuasiLocalAlgebra α₂)
    (ω : QuasiLocalAlgebra α₁ →L[ℂ] ℂ) :
    IsPureQuasiLocalState α₂ (quasiLocalFunctionalCongr e ω) ↔
      IsPureQuasiLocalState α₁ ω := by
  rw [IsPureQuasiLocalState, IsPureQuasiLocalState, ← quasiLocalFunctionalCongr_image_stateSpace e]
  exact apply_mem_extremePoints_image_iff (quasiLocalFunctionalCongr e) (quasiLocalStateSpace α₁) ω

/-- A functional on the blocked chain becomes a functional on the original
chain by inverse blocking of observables. Source: Nachtergaele,
arXiv:cond-mat/9410110, lines 825--836; the completed observable identification
is the one in arXiv:1703.09188, Appendix, lines 2308 and 2313--2320. -/
noncomputable def quasiLocalBlockingFunctional (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (L : ℕ) [NeZero L] :
    (QuasiLocalAlgebra (Fin L → α) →L[ℂ] ℂ) ≃L[ℂ] (QuasiLocalAlgebra α →L[ℂ] ℂ) :=
  quasiLocalFunctionalCongr (quasiLocalBlocking α L)

/-- Evaluation of the transported functional on an original observable.
Source: Nachtergaele, arXiv:cond-mat/9410110, lines 825--836. -/
@[simp] theorem quasiLocalBlockingFunctional_apply (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (L : ℕ) [NeZero L]
    (ω : QuasiLocalAlgebra (Fin L → α) →L[ℂ] ℂ) (X : QuasiLocalAlgebra α) :
    quasiLocalBlockingFunctional α L ω X = ω ((quasiLocalBlocking α L).symm X) := rfl

/-- Site grouping preserves the norm of a continuous functional.
Source: Nachtergaele, arXiv:cond-mat/9410110, lines 825--836. -/
theorem norm_quasiLocalBlockingFunctional (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (L : ℕ) [NeZero L] (ω : QuasiLocalAlgebra (Fin L → α) →L[ℂ] ℂ) :
    ‖quasiLocalBlockingFunctional α L ω‖ = ‖ω‖ :=
  norm_quasiLocalFunctionalCongr (quasiLocalBlocking α L) ω

/-- States on the blocked chain correspond to states on the original chain.
Source: Nachtergaele, arXiv:cond-mat/9410110, lines 825--836 and 854--887. -/
@[simp] theorem quasiLocalBlockingFunctional_mem_stateSpace_iff
    (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (L : ℕ) [NeZero L]
    (ω : QuasiLocalAlgebra (Fin L → α) →L[ℂ] ℂ) :
    quasiLocalBlockingFunctional α L ω ∈ quasiLocalStateSpace α ↔
      ω ∈ quasiLocalStateSpace (Fin L → α) :=
  quasiLocalFunctionalCongr_mem_stateSpace_iff (quasiLocalBlocking α L) ω

/-- A pure state on the blocked chain is pure on the original lattice, and
conversely. Purity is tested against all state decompositions. Source:
Nachtergaele, arXiv:cond-mat/9410110, lines 825--836 and 1469--1482. -/
@[simp] theorem isPureQuasiLocalState_quasiLocalBlockingFunctional_iff
    (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (L : ℕ) [NeZero L]
    (ω : QuasiLocalAlgebra (Fin L → α) →L[ℂ] ℂ) :
    IsPureQuasiLocalState α (quasiLocalBlockingFunctional α L ω) ↔
      IsPureQuasiLocalState (Fin L → α) ω :=
  isPureQuasiLocalState_quasiLocalFunctionalCongr_iff (quasiLocalBlocking α L) ω

end SpinChain
