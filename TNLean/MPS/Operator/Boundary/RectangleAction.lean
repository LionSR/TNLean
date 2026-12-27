/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.RectangleCoproduct
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Minimal state coefficients for repeated MPO action

A bare state assigns a vector to each physical word. To retain the bare state
together with every positive stack acting on it, it suffices to keep the pair
of that vector and its one-step action with the operator coefficient left open.
The span of these pairs is the least linear space with a state readout and a
compatible action. Projection to the first coordinate is injective precisely
when the original state coefficients already support the action.

Compare Garre-Rubio, Lootens and Molnár, arXiv:2203.12563, the compatibility
equation (7) in Section 3 and the simultaneous boundary maps in Appendix A.
-/

@[expose] public section

noncomputable section

open Module Submodule
open scoped TensorProduct

namespace MPOTensor.Rectangle

variable {d : ℕ} {B V Y : Type}
  [AddCommGroup B] [Module ℂ B] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Y] [Module ℂ Y]

/-- A state coefficient for each positive word. An MPS takes its matrix
product here, allowing all open endpoints as linear functionals. -/
abbrev StateWords (d : ℕ) (V : Type) := ∀ i : ℕ, (Fin (i + 1) → Fin d) → V

variable (u : ∀ i, Site d i → B) (x : StateWords d V)

/-- Apply one MPO with its linear boundary still open. -/
def acted : StateWords d (B ⊗[ℂ] V) :=
  fun i σ ↦ ∑ τ : Fin (i + 1) → Fin d, u i (σ, τ) ⊗ₜ[ℂ] x i τ

private theorem acted_eq (i : ℕ) (σ : Fin (i + 1) → Fin d) :
    acted u x i σ = ∑ τ : Fin (i + 1) → Fin d, u i (σ, τ) ⊗ₜ[ℂ] x i τ := rfl

/-- Word formula for an MPO coaction, with no counit assumed. -/
def IsWordAction (α : V →ₗ[ℂ] B ⊗[ℂ] V) : Prop :=
  ∀ i σ, α (x i σ) = acted u x i σ

/-- The state coefficients and one open application, read jointly. -/
def actionSpace : Submodule ℂ (V × (B ⊗[ℂ] V)) :=
  span ℂ (Set.range fun p : (i : ℕ) × (Fin (i + 1) → Fin d) ↦
    (x p.1 p.2, acted u x p.1 p.2))

/-- The original state carries the action exactly when all pairs of
boundary labels admit a simultaneous state readout. -/
theorem exists_wordAction_iff :
    (∃ α, IsWordAction u x α) ↔
      ∀ (f : Dual ℂ B) (g : Dual ℂ V), ∃ h : Dual ℂ V,
        ∀ i σ, h (x i σ) =
          ∑ τ : Fin (i + 1) → Fin d, f (u i (σ, τ)) * g (x i τ) := by
  simpa only [IsWordAction, acted, Sigma.forall, id_eq, map_sum,
    TensorProduct.dualDistrib_apply] using
    exists_tensorMap_iff_boundary_pairs
      (fun p : (i : ℕ) × (Fin (i + 1) → Fin d) ↦ x p.1 p.2)
      (fun p ↦ acted u x p.1 p.2) (f := id) (g := id)
      (fun v ↦ (Module.forall_dual_apply_eq_zero_iff ℂ v).mp)
      (fun w ↦ (Module.forall_dual_apply_eq_zero_iff ℂ w).mp)

/-- The extra coefficients can be discarded exactly when the bare state
separates the span of the pairs. -/
theorem exists_wordAction_iff_injective :
    (∃ α, IsWordAction u x α) ↔
    Function.Injective ((LinearMap.fst ℂ V (B ⊗[ℂ] V)).domRestrict (actionSpace u x)) := by
  simpa only [IsWordAction, actionSpace, Sigma.forall] using!
    exists_map_iff_fst_injective
      (fun p : (i : ℕ) × (Fin (i + 1) → Fin d) ↦ x p.1 p.2)
      (fun p ↦ acted u x p.1 p.2)

/-- The size of the augmented state is bounded by the bare dimension
times one plus the operator coefficient dimension. -/
theorem actionSpace_finrank_le [FiniteDimensional ℂ B] [FiniteDimensional ℂ V] :
    finrank ℂ (actionSpace u x) ≤ finrank ℂ V + finrank ℂ B * finrank ℂ V := by
  simpa only [Module.finrank_prod, Module.finrank_tensorProduct] using
    (actionSpace u x).finrank_le

/-- The marked state in the span of pairs. -/
def actionMark : StateWords d (actionSpace u x) :=
  fun i σ ↦ ⟨(x i σ, acted u x i σ), subset_span ⟨⟨i, σ⟩, rfl⟩⟩

/-- The action marks span the augmented state space, as required to
extend coassociativity from state words to arbitrary inputs. -/
theorem actionMark_span :
    span ℂ (Set.range fun p : (i : ℕ) × (Fin (i + 1) → Fin d) ↦
      actionMark u x p.1 p.2) = ⊤ := by
  apply Submodule.map_injective_of_injective (actionSpace u x).injective_subtype
  rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
  rfl

variable {u x} {δ : B →ₗ[ℂ] B ⊗[ℂ] B}

/-- The paired state is a quotient on word generators of every realization
of the bare readout and repeated action, including infinite ones. -/
theorem IsWordAction.exists_quotient
    {y : StateWords d Y} {α : Y →ₗ[ℂ] B ⊗[ℂ] Y} (ha : IsWordAction u y α)
    (p : Y →ₗ[ℂ] V) (hp : ∀ i σ, p (y i σ) = x i σ) :
    ∃ q : Y →ₗ[ℂ] actionSpace u x,
      Function.Surjective q ∧ ∀ i σ, q (y i σ) = actionMark u x i σ := by
  let G := actionSpace u x
  obtain ⟨s, hs⟩ := G.subtype.exists_leftInverse_of_injective G.ker_subtype
  let q := s ∘ₗ p.prod (p.lTensor B ∘ₗ α)
  have hq (i : ℕ) (σ : Fin (i + 1) → Fin d) : q (y i σ) = actionMark u x i σ := by
    have h : p.lTensor B (α (y i σ)) = acted u x i σ := by
      rw [ha]
      simp only [acted, map_sum, LinearMap.lTensor_tmul, hp]
    change s (p (y i σ), p.lTensor B (α (y i σ))) = _
    rw [hp, h]
    exact LinearMap.congr_fun hs (actionMark u x i σ)
  refine ⟨q, ?_, hq⟩
  rw [← LinearMap.range_eq_top, eq_top_iff, ← actionMark_span u x]
  refine span_le.mpr ?_
  rintro _ ⟨⟨i, σ⟩, rfl⟩
  exact ⟨y i σ, hq i σ⟩

/-- Every comparison preserving a spanning family of words intertwines
the two actions, regardless of the chosen linear realizations. -/
theorem IsWordAction.intertwines
    {y : StateWords d Y} {α : Y →ₗ[ℂ] B ⊗[ℂ] Y} (ha : IsWordAction u y α)
    {β : V →ₗ[ℂ] B ⊗[ℂ] V} (hb : IsWordAction u x β)
    (p : Y →ₗ[ℂ] V) (hp : ∀ i σ, p (y i σ) = x i σ)
    (hs : span ℂ (Set.range fun t : (i : ℕ) × (Fin (i + 1) → Fin d) ↦ y t.1 t.2) = ⊤) :
    p.lTensor B ∘ₗ α = β ∘ₗ p := by
  apply LinearMap.ext_on_range hs
  rintro ⟨i, σ⟩
  simp only [LinearMap.comp_apply, hp, ha i σ, hb i σ, acted, map_sum,
    LinearMap.lTensor_tmul]

/-- Any state realization retaining the bare state through `p` and
splitting off one more layer has at least this many coefficients. -/
theorem IsWordAction.finrank_le [FiniteDimensional ℂ Y]
    {y : StateWords d Y} {α : Y →ₗ[ℂ] B ⊗[ℂ] Y} (ha : IsWordAction u y α)
    (p : Y →ₗ[ℂ] V) (hp : ∀ i σ, p (y i σ) = x i σ) :
    finrank ℂ (actionSpace u x) ≤ finrank ℂ Y := by
  obtain ⟨q, hq, _⟩ := ha.exists_quotient p hp
  exact LinearMap.finrank_le_finrank_of_surjective hq


/-- Acting twice only requires splitting the operator coefficient of the
first application. This is the coassociativity identity on state words. -/
theorem IsStackCoproduct.split_acted (hδ : IsStackCoproduct u δ)
    (x : StateWords d V) (i : ℕ) (σ : Fin (i + 1) → Fin d) :
    TensorProduct.assoc ℂ B B V (δ.rTensor V (acted u x i σ)) =
      acted u (acted u x) i σ := by
  unfold IsStackCoproduct at hδ
  simp only [acted, map_sum, LinearMap.rTensor_tmul, hδ, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, TensorProduct.assoc_tmul]
  rw [Finset.sum_comm]

/-- The lower bound is attained. A bare readout and one open action retain
all further actions, even if the original state has no compatible coaction. -/
theorem IsStackCoproduct.exists_minimal_action (hδ : IsStackCoproduct u δ)
    (x : StateWords d V) :
    ∃ (p : actionSpace u x →ₗ[ℂ] V)
      (α : actionSpace u x →ₗ[ℂ] B ⊗[ℂ] actionSpace u x),
      (∀ i σ, p (actionMark u x i σ) = x i σ) ∧ IsWordAction u (actionMark u x) α := by
  let G := actionSpace u x
  obtain ⟨s, hs⟩ := G.subtype.exists_leftInverse_of_injective G.ker_subtype
  let a := s ∘ₗ LinearMap.inl ℂ V (B ⊗[ℂ] V)
  let b := s ∘ₗ LinearMap.inr ℂ V (B ⊗[ℂ] V)
  have hab (i : ℕ) (σ : Fin (i + 1) → Fin d) :
      a (x i σ) + b (acted u x i σ) = actionMark u x i σ := by
    change s (x i σ, 0) + s (0, acted u x i σ) = _
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact LinearMap.congr_fun hs (actionMark u x i σ)
  let t := (TensorProduct.assoc ℂ B B V).toLinearMap ∘ₗ δ.rTensor V
  let second := (LinearMap.snd ℂ V (B ⊗[ℂ] V)).domRestrict G
  refine ⟨(LinearMap.fst ℂ V _).domRestrict G,
    (a.lTensor B + b.lTensor B ∘ₗ t) ∘ₗ second, fun _ _ ↦ rfl, ?_⟩
  intro i σ
  change a.lTensor B (acted u x i σ) +
    b.lTensor B (TensorProduct.assoc ℂ B B V (δ.rTensor V (acted u x i σ))) = _
  rw [hδ.split_acted, acted_eq u x i σ, acted_eq u (acted u x), acted_eq u (actionMark u x)]
  simp only [map_sum, LinearMap.lTensor_tmul, ← Finset.sum_add_distrib,
    ← TensorProduct.tmul_add, hab]

/-- On a spanning label family the word formula forces coassociativity
on the whole state space. -/
theorem IsWordAction.coassoc (hδ : IsStackCoproduct u δ)
    {α : V →ₗ[ℂ] B ⊗[ℂ] V} (hα : IsWordAction u x α)
    (hs : span ℂ (Set.range fun p : (i : ℕ) × (Fin (i + 1) → Fin d) ↦ x p.1 p.2) = ⊤) :
    (TensorProduct.assoc ℂ B B V).toLinearMap ∘ₗ δ.rTensor V ∘ₗ α = α.lTensor B ∘ₗ α := by
  apply LinearMap.ext_on_range hs
  rintro ⟨i, σ⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hα i σ, hδ.split_acted]
  rw [acted_eq u (acted u x), acted_eq u x i σ]
  unfold IsWordAction at hα
  simp only [map_sum, LinearMap.lTensor_tmul, hα]

end MPOTensor.Rectangle
