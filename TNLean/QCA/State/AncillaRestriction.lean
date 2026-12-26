/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.QCA.QuasiLocal.QuasiLocalInterval
public import TNLean.QCA.State.StateSpace
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import TNLean.QCA.State.CompatibleLocalState
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

/-!
# Restriction of a state to a part of every site

Let every site of a chain carry a system with basis `α` and an ancilla with basis `κ`. A state
of the chain restricts to a state of the systems, whose values are those of the observables
`X ⊗ 1`. If the restriction is pure, it does not change when the ancillas of an interval are found
in a basis configuration `c` that occurs with nonzero probability.
-/

@[expose] public section

open scoped ComplexOrder Kronecker

namespace SpinChain

open SpinSystem

attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

section PositiveFunctional

variable {𝔐 : Type*} [CStarAlgebra 𝔐] (φ : 𝔐 →ₗ[ℂ] ℂ) (hφ : ∀ x, 0 ≤ φ (star x * x))
include hφ

/-- A linear functional that is nonnegative on adjoint squares and equal to one at the unit is a
contraction. -/
private lemma norm_apply_le_of_nonneg (h1 : φ 1 = 1) (x : 𝔐) : ‖φ x‖ ≤ ‖x‖ := by
  let : PartialOrder 𝔐 := CStarAlgebra.spectralOrder 𝔐
  have : StarOrderedRing 𝔐 := CStarAlgebra.spectralOrderedRing 𝔐
  let f : 𝔐 →ₚ[ℂ] ℂ :=
    { toLinearMap := φ
      monotone' := (monotone_iff_map_nonneg φ).mpr fun x hx ↦ by
        obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
        exact hφ y }
  let F : 𝔐 →P[ℂ] ℂ := PositiveContinuousLinearMap.ofClass f
  have hF : ‖(F : 𝔐 →L[ℂ] ℂ)‖ = 1 := by
    apply Complex.ofReal_injective
    rw [PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one, Complex.ofReal_one]
    exact h1
  have := (F : 𝔐 →L[ℂ] ℂ).le_opNorm x
  rwa [hF, one_mul] at this

/-- If a positive functional vanishes at `p† p`, then it vanishes at every `p† x`. -/
private lemma apply_star_mul_eq_zero {p : 𝔐} (hp : φ (star p * p) = 0) (x : 𝔐) :
    φ (star p * x) = 0 := by
  let : PartialOrder 𝔐 := CStarAlgebra.spectralOrder 𝔐
  have : StarOrderedRing 𝔐 := CStarAlgebra.spectralOrderedRing 𝔐
  let f : 𝔐 →ₚ[ℂ] ℂ :=
    { toLinearMap := φ
      monotone' := (monotone_iff_map_nonneg φ).mpr fun x hx ↦ by
        obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
        exact hφ y }
  have h := PositiveLinearMap.norm_map_star_mul_le f p x
  rw [show f (star p * p) = 0 from hp, norm_zero, Real.sqrt_zero, zero_mul] at h
  exact norm_le_zero_iff.mp h

end PositiveFunctional

/-- The observable `X ⊗ diag g` of `N` sites, where `X` acts on the systems and `g` is a function of
the basis configurations of the ancillas. -/
noncomputable def ancillaObservable {I : Type*} [Fintype I] [DecidableEq I]
    (X : Matrix (I → α) (I → α) ℂ) (g : (I → κ) → ℂ) :
    Matrix (I → α × κ) (I → α × κ) ℂ :=
  (X ⊗ₖ Matrix.diagonal g).submatrix (Equiv.arrowProdEquivProdArrow I (fun _ ↦ α) fun _ ↦ κ)
    (Equiv.arrowProdEquivProdArrow I (fun _ ↦ α) fun _ ↦ κ)

section Algebra

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype α] [DecidableEq α] [Fintype κ] in
private lemma ancillaObservable_apply (X : Matrix (I → α) (I → α) ℂ) (g : (I → κ) → ℂ)
    (x y : I → α × κ) :
    ancillaObservable X g x y =
      X (fun i ↦ (x i).1) (fun i ↦ (y i).1) *
        if (fun i ↦ (x i).2) = fun i ↦ (y i).2 then g fun i ↦ (x i).2 else 0 :=
  rfl

omit [DecidableEq α] in
private lemma ancillaObservable_mul (X Y : Matrix (I → α) (I → α) ℂ) (g h : (I → κ) → ℂ) :
    ancillaObservable X g * ancillaObservable Y h = ancillaObservable (X * Y) (g * h) := by
  rw [ancillaObservable, ancillaObservable, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.diagonal_mul_diagonal]
  rfl

omit [Fintype α] [DecidableEq α] [Fintype κ] in
private lemma star_ancillaObservable (X : Matrix (I → α) (I → α) ℂ) (g : (I → κ) → ℂ) :
    star (ancillaObservable X g) = ancillaObservable (star X) (star g) := by
  rw [ancillaObservable, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_kronecker, Matrix.diagonal_conjTranspose]
  rfl

omit [Fintype α] [Fintype κ] in
private lemma ancillaObservable_one : ancillaObservable (1 : Matrix (I → α) (I → α) ℂ)
    (1 : (I → κ) → ℂ) = 1 := by
  rw [ancillaObservable, show (Matrix.diagonal (1 : (I → κ) → ℂ)) = 1 from Matrix.diagonal_one,
    Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

omit [Fintype α] [DecidableEq α] [Fintype κ] in
private lemma sum_ancillaObservable {ι : Type*} (s : Finset ι) (X : Matrix (I → α) (I → α) ℂ)
    (g : ι → (I → κ) → ℂ) :
    ∑ i ∈ s, ancillaObservable X (g i) = ancillaObservable X (∑ i ∈ s, g i) := by
  ext x y
  simp only [Matrix.sum_apply, ancillaObservable_apply, ← Finset.mul_sum, Finset.sum_apply]
  split_ifs <;> simp

end Algebra

/-- The observable `X ⊗ diag g` of a region. -/
private noncomputable def loc {Λ : Finset ℤ} (X : LocalAlgebra α Λ) (g : Config κ Λ → ℂ) :
    LocalAlgebra (α × κ) Λ :=
  CStarMatrix.ofMatrix (ancillaObservable (CStarMatrix.ofMatrix.symm X) g)

omit [DecidableEq α] in
private lemma loc_mul {Λ : Finset ℤ} (X Y : LocalAlgebra α Λ) (g h : Config κ Λ → ℂ) :
    loc X g * loc Y h = loc (X * Y) (g * h) :=
  congrArg CStarMatrix.ofMatrix (ancillaObservable_mul _ _ g h)

omit [Fintype α] [DecidableEq α] [Fintype κ] in
private lemma star_loc {Λ : Finset ℤ} (X : LocalAlgebra α Λ) (g : Config κ Λ → ℂ) :
    star (loc X g) = loc (star X) (star g) :=
  congrArg CStarMatrix.ofMatrix (star_ancillaObservable _ g)

omit [Fintype α] [Fintype κ] in
private lemma loc_one {Λ : Finset ℤ} : loc (1 : LocalAlgebra α Λ) (1 : Config κ Λ → ℂ) = 1 :=
  congrArg CStarMatrix.ofMatrix ancillaObservable_one

private lemma splitEquiv_snd_eq_iff {β : Type*} {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) (u v : Config β Γ) :
    (Config.splitEquiv h u).2 = (Config.splitEquiv h v).2 ↔ ∀ i, i.val ∉ Λ → u i = v i :=
  ⟨fun e i hi ↦ congrFun e ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩,
    fun e ↦ funext fun i ↦ e _ (Finset.mem_sdiff.mp i.property).2⟩

private lemma localInclusion_loc {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) (X : LocalAlgebra α Λ)
    (g : Config κ Λ → ℂ) :
    localInclusion h (loc X g) = loc (localInclusion h X) fun c ↦ g (Config.restrict h c) := by
  apply CStarMatrix.ext
  intro x y
  rw [localInclusion_apply]
  change ancillaObservable _ g _ _ * _ = ancillaObservable _ _ x y
  rw [ancillaObservable_apply, ancillaObservable_apply]
  change _ = localInclusion h X _ _ * _
  rw [localInclusion_apply]
  have h1 : ((fun i ↦ (Config.restrict h x i).2) = (fun i ↦ (Config.restrict h y i).2) ∧
      (Config.splitEquiv h x).2 = (Config.splitEquiv h y).2) ↔
      (Config.splitEquiv h fun i ↦ (x i).1).2 = (Config.splitEquiv h fun i ↦ (y i).1).2 ∧
        (fun i ↦ (x i).2) = fun i ↦ (y i).2 := by
    rw [splitEquiv_snd_eq_iff h x y, splitEquiv_snd_eq_iff, funext_iff, funext_iff]
    refine ⟨fun ⟨h2, h3⟩ ↦ ⟨fun i hi ↦ congrArg Prod.fst (h3 i hi), fun i ↦ ?_⟩,
      fun ⟨h2, h3⟩ ↦ ⟨fun i ↦ h3 ⟨i.val, h i.property⟩, fun i hi ↦ Prod.ext (h2 i hi) (h3 i)⟩⟩
    by_cases hi : i.val ∈ Λ
    · exact h2 ⟨i.val, hi⟩
    · exact congrArg Prod.snd (h3 i hi)
  rw [mul_assoc, mul_assoc]
  refine congrArg₂ _ rfl ?_
  rw [mul_ite, mul_one, mul_zero, ← ite_and, ite_mul, one_mul, zero_mul, ← ite_and]
  exact if_congr (and_comm.trans h1) rfl rfl

private lemma quasiLocalIntervalObservable_ancillaObservable [Nonempty α] [Nonempty κ] (a : ℤ)
    {N : ℕ} (X : Matrix (Fin N → α) (Fin N → α) ℂ) (g : (Fin N → κ) → ℂ) :
    quasiLocalIntervalObservable (α × κ) a N (ancillaObservable X g) =
      quasiLocalObservable (α × κ) (finiteChainRegion a N)
        (loc ((intervalCoordinates α a N).symm X)
          fun c ↦ g ((finiteChainConfigEquiv κ N a).symm c)) := by
  rw [quasiLocalIntervalObservable_apply]
  congr 1
  apply (intervalCoordinates (α × κ) a N).injective
  refine ((intervalCoordinates (α × κ) a N).apply_symm_apply _).trans ?_
  ext x y
  change _ = ancillaObservable _ _ _ _
  rw [ancillaObservable_apply, ancillaObservable_apply]
  let E := finiteChainSiteEquiv a N
  have hx (z : Fin N → κ) : (finiteChainConfigEquiv κ N a).symm (z ∘ E.symm) = z :=
    (finiteChainConfigEquiv κ N a).symm_apply_apply z
  refine congrArg₂ _ ?_ (if_congr ?_ (congrArg g (hx _).symm) rfl)
  · exact (congrFun₂ ((intervalCoordinates α a N).apply_symm_apply X) _ _).symm
  · exact (E.symm.surjective.injective_comp_right.eq_iff
      (a := fun i ↦ (x i).2) (b := fun i ↦ (y i).2)).symm

variable [Nonempty α] [Nonempty κ]

/-- The state of the systems when a projection `P` of the ancillas is found. -/
private noncomputable def conditionedState (φ : QuasiLocalAlgebra (α × κ) →L[ℂ] ℂ)
    (hφ : φ ∈ quasiLocalStateSpace (α × κ)) (P : QuasiLocalAlgebra (α × κ))
    (hP : IsStarProjection P)
    (hc : ∀ (Λ : Finset ℤ) (X : LocalAlgebra α Λ),
      Commute P (quasiLocalObservable (α × κ) Λ (loc X 1))) (h0 : φ P ≠ 0) :
    CompatibleLocalState α := by
  let f (Λ : Finset ℤ) : LocalAlgebra α Λ →ₗ[ℂ] ℂ :=
    { toFun := fun X ↦ (φ P)⁻¹ * φ (P * quasiLocalObservable (α × κ) Λ (loc X 1))
      map_add' := fun X Y ↦ by
        rw [show loc (X + Y) (1 : Config κ Λ → ℂ) = loc X 1 + loc Y 1 from ?_, map_add, mul_add,
          map_add, mul_add]
        apply CStarMatrix.ext
        intro x y
        exact add_mul _ _ _
      map_smul' := fun c X ↦ by
        rw [show loc (c • X) (1 : Config κ Λ → ℂ) = c • loc X 1 from ?_, map_smul, mul_smul_comm,
          map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]
        · ring
        apply CStarMatrix.ext
        intro x y
        exact mul_assoc _ _ _ }
  have hpos (Λ : Finset ℤ) (X : LocalAlgebra α Λ) : 0 ≤ f Λ (star X * X) := by
    have h : P * quasiLocalObservable (α × κ) Λ (loc (star X * X) 1) =
        star (quasiLocalObservable (α × κ) Λ (loc X 1) * P) *
          (quasiLocalObservable (α × κ) Λ (loc X 1) * P) := by
      have h1 : loc (star X * X) (1 : Config κ Λ → ℂ) = star (loc X 1) * loc X 1 := by
        rw [star_loc, loc_mul, star_one, one_mul]
      rw [star_mul, hP.isSelfAdjoint.star_eq, ← map_star, mul_assoc, ← mul_assoc _ _ P, ← map_mul,
        ← h1, ← (hc Λ _).eq, ← mul_assoc, hP.isIdempotentElem.eq]
    have hP0 : 0 ≤ φ P := by
      have := hφ.2.2 P
      rwa [hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq] at this
    change 0 ≤ (φ P)⁻¹ * φ _
    rw [h]
    exact mul_nonneg (inv_nonneg.mpr hP0) (hφ.2.2 _)
  have hone (Λ : Finset ℤ) : f Λ 1 = 1 := by
    change (φ P)⁻¹ * φ _ = 1
    rw [loc_one, map_one, mul_one, inv_mul_cancel₀ h0]
  exact
    { functional := f
      compatible := fun Λ Γ h X ↦ by
        change (φ P)⁻¹ * φ _ = (φ P)⁻¹ * φ _
        rw [← quasiLocalObservable_localInclusion _ h, localInclusion_loc]
        rfl
      norm_le := fun Λ X ↦ norm_apply_le_of_nonneg (f Λ) (hpos Λ) (hone Λ) X
      map_one := hone
      nonneg_star_mul_self := hpos }

private lemma conditionedState_apply (φ : QuasiLocalAlgebra (α × κ) →L[ℂ] ℂ)
    (hφ : φ ∈ quasiLocalStateSpace (α × κ)) (P : QuasiLocalAlgebra (α × κ))
    (hP : IsStarProjection P)
    (hc : ∀ (Λ : Finset ℤ) (X : LocalAlgebra α Λ),
      Commute P (quasiLocalObservable (α × κ) Λ (loc X 1))) (h0 : φ P ≠ 0) (Λ : Finset ℤ)
    (X : LocalAlgebra α Λ) :
    (conditionedState φ hφ P hP hc h0).quasiLocalFunctional (quasiLocalObservable α Λ X) =
      (φ P)⁻¹ * φ (P * quasiLocalObservable (α × κ) Λ (loc X 1)) :=
  CompatibleLocalState.quasiLocalFunctional_quasiLocalObservable _ Λ X

private lemma mem_quasiLocalStateSpace (f : CompatibleLocalState α) :
    f.quasiLocalFunctional ∈ quasiLocalStateSpace α :=
  ⟨f.norm_quasiLocalFunctional, f.quasiLocalFunctional_one,
    f.quasiLocalFunctional_nonneg_star_mul_self⟩

/-- **Restriction of a state to the systems.** For every state `φ` of a chain whose sites carry a
system and an ancilla there is a state of the chain of systems with the values `φ(X ⊗ 1)`. -/
theorem exists_restriction_of_ancillas (φ : QuasiLocalAlgebra (α × κ) →L[ℂ] ℂ)
    (hφ : φ ∈ quasiLocalStateSpace (α × κ)) :
    ∃ ω ∈ quasiLocalStateSpace α, ∀ (a : ℤ) (N : ℕ) (X : Matrix (Fin N → α) (Fin N → α) ℂ),
      ω (quasiLocalIntervalObservable α a N X) =
        φ (quasiLocalIntervalObservable (α × κ) a N (ancillaObservable X 1)) := by
  refine ⟨_, mem_quasiLocalStateSpace (conditionedState φ hφ 1 (.one _)
    (fun _ _ ↦ Commute.one_left _) (by rw [hφ.2.1]; exact one_ne_zero)), fun a N X ↦ ?_⟩
  rw [quasiLocalIntervalObservable_apply, conditionedState_apply, hφ.2.1, inv_one, one_mul, one_mul,
    quasiLocalIntervalObservable_ancillaObservable]
  rfl

/-- **A pure restriction does not depend on the ancillas.** Let the restriction `ω` of `φ` to the
systems be pure. For every interval some basis configuration `c` of its ancillas has a nonzero
probability `q`, and `φ(X ⊗ |c⟩⟨c|) = q ω(X)` for every observable `X` of the interval. -/
theorem exists_ancilla_configuration_of_isPure {φ : QuasiLocalAlgebra (α × κ) →L[ℂ] ℂ}
    (hφ : φ ∈ quasiLocalStateSpace (α × κ)) {ω : QuasiLocalAlgebra α →L[ℂ] ℂ}
    (hω : IsPureQuasiLocalState α ω)
    (h : ∀ (a : ℤ) (N : ℕ) (X : Matrix (Fin N → α) (Fin N → α) ℂ),
      ω (quasiLocalIntervalObservable α a N X) =
        φ (quasiLocalIntervalObservable (α × κ) a N (ancillaObservable X 1)))
    (a : ℤ) (N : ℕ) :
    ∃ (c : Fin N → κ) (q : ℂ), q ≠ 0 ∧ ∀ X : Matrix (Fin N → α) (Fin N → α) ℂ,
      φ (quasiLocalIntervalObservable (α × κ) a N (ancillaObservable X (Pi.single c 1))) =
        q * ω (quasiLocalIntervalObservable α a N X) := by
  let Λ₀ := finiteChainRegion a N
  let P (c : Config κ Λ₀) : QuasiLocalAlgebra (α × κ) :=
    quasiLocalObservable (α × κ) Λ₀ (loc 1 (Pi.single c 1))
  have hP (c) : IsStarProjection (P c) := by
    refine IsStarProjection.map (f := quasiLocalObservable (α × κ) Λ₀) ⟨?_, ?_⟩
    · change _ * _ = _
      rw [loc_mul, one_mul]
      congr 1
      ext x
      by_cases hx : x = c <;> simp [hx]
    · change star _ = _
      rw [star_loc, star_one]
      congr 1
      ext x
      by_cases hx : x = c <;> simp [hx]
  have hsum : ∑ c, P c = 1 := by
    rw [← map_sum, ← map_one (quasiLocalObservable (α × κ) Λ₀), ← loc_one]
    congr 1
    refine (congrArg CStarMatrix.ofMatrix (sum_ancillaObservable _ _ _)).trans ?_
    refine congrArg (ancillaObservable _) (funext fun x ↦ ?_)
    simp [Finset.sum_apply, Pi.single_apply]
  have hc (c) (Λ : Finset ℤ) (X : LocalAlgebra α Λ) :
      Commute (P c) (quasiLocalObservable (α × κ) Λ (loc X 1)) := by
    change quasiLocalObservable (α × κ) Λ₀ _ * _ = _ * quasiLocalObservable (α × κ) Λ₀ _
    rw [← quasiLocalObservable_localInclusion _ (Finset.subset_union_left : Λ₀ ⊆ Λ₀ ∪ Λ),
      ← quasiLocalObservable_localInclusion _ (Finset.subset_union_right : Λ ⊆ Λ₀ ∪ Λ), ← map_mul,
      ← map_mul, localInclusion_loc, localInclusion_loc, loc_mul, loc_mul, map_one, one_mul,
      mul_one, mul_comm]
  have hloc (Λ : Finset ℤ) (X : LocalAlgebra α Λ) :
      ω (quasiLocalObservable α Λ X) = φ (quasiLocalObservable (α × κ) Λ (loc X 1)) := by
    obtain ⟨b, M, hΛ⟩ := exists_subset_finiteChainRegion Λ
    have := h b M (intervalCoordinates α b M (localInclusion hΛ X))
    rw [quasiLocalIntervalObservable_apply, quasiLocalIntervalObservable_ancillaObservable,
      StarAlgEquiv.symm_apply_apply, quasiLocalObservable_localInclusion] at this
    rw [this, ← quasiLocalObservable_localInclusion _ hΛ (loc X 1), localInclusion_loc]
    rfl
  let J := {c : Config κ Λ₀ // φ (P c) ≠ 0}
  let ψ (c : J) := (conditionedState φ hφ (P c) (hP c) (hc c) c.property).quasiLocalFunctional
  have hnonneg (c) : 0 ≤ φ (P c) := by
    have := hφ.2.2 (P c)
    rwa [(hP c).isSelfAdjoint.star_eq, (hP c).isIdempotentElem.eq] at this
  have hre (c) : ((φ (P c)).re : ℂ) = φ (P c) := Complex.ext rfl (hnonneg c).2
  have hJ (x : QuasiLocalAlgebra (α × κ)) : ∑ c : J, φ (P c * x) = φ x := by
    have h1 : φ x = ∑ c, φ (P c * x) := by rw [← map_sum, ← Finset.sum_mul, hsum, one_mul]
    rw [h1, ← Finset.sum_filter_of_ne (p := fun c ↦ φ (P c) ≠ 0) (fun c _ hcx h2 ↦ hcx ?_)]
    · exact (Finset.sum_subtype (Finset.univ.filter fun c ↦ φ (P c) ≠ 0) (p := fun c ↦ φ (P c) ≠ 0)
        (fun c ↦ by rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _))
        fun c ↦ φ (P c * x)).symm
    · have := apply_star_mul_eq_zero φ.toLinearMap hφ.2.2 (p := P c) (by
        rw [(hP c).isSelfAdjoint.star_eq, (hP c).isIdempotentElem.eq]; exact h2) x
      rwa [(hP c).isSelfAdjoint.star_eq] at this
  have hdecomp : ω = ∑ c : J, (φ (P c)).re • ψ c := by
    let f : CompatibleLocalState α := conditionedState φ hφ 1 (.one _)
      (fun _ _ ↦ Commute.one_left _) (by rw [hφ.2.1]; exact one_ne_zero)
    have hf (η : QuasiLocalAlgebra α →L[ℂ] ℂ) (hη : ∀ (Λ : Finset ℤ) (X : LocalAlgebra α Λ),
        η (quasiLocalObservable α Λ X) = φ (quasiLocalObservable (α × κ) Λ (loc X 1))) :
        η = f.quasiLocalFunctional :=
      f.quasiLocalFunctional_unique η fun Λ X ↦ by
        rw [hη]
        change _ = (φ 1)⁻¹ * φ (1 * _)
        rw [hφ.2.1, inv_one, one_mul, one_mul]
    refine (hf ω hloc).trans (hf _ fun Λ X ↦ ?_).symm
    rw [sum_apply, ← hJ]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [smul_apply, conditionedState_apply, Complex.real_smul, hre,
      mul_inv_cancel_left₀ c.property]
  obtain ⟨c, hcω⟩ := exists_eq_of_isPureQuasiLocalState_of_finite_decomposition ω hω ψ
    (fun c ↦ mem_quasiLocalStateSpace _) (fun c ↦ (φ (P c)).re) (fun c ↦ (hnonneg c).1)
    (by
      apply Complex.ofReal_injective
      have := hJ 1
      simp only [mul_one, hφ.2.1] at this
      push_cast
      simpa only [hre] using this) hdecomp
  refine ⟨(finiteChainConfigEquiv κ N a).symm c, φ (P c), c.property, fun X ↦ ?_⟩
  rw [quasiLocalIntervalObservable_apply (α := α), hcω]
  change _ = _ * (conditionedState φ hφ (P c) (hP c) (hc c) c.property).quasiLocalFunctional _
  rw [conditionedState_apply, mul_inv_cancel_left₀ c.property,
    quasiLocalIntervalObservable_ancillaObservable, ← map_mul, loc_mul, one_mul, mul_one]
  congr 3
  ext x
  simp [Pi.single_apply]

end SpinChain
