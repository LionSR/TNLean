/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Linear maps from boundary measurements

If two families of scalar readings separate the vectors on the two sides
of a cut, their products separate the algebraic tensor product. Therefore
a proposed tensor-valued assignment extends linearly exactly when every
pair of readings extends linearly. This works also for an unbounded family
of open stacks, whose coefficient space may be infinite-dimensional.
-/

@[expose] public section

noncomputable section

open Module Submodule
open scoped TensorProduct

namespace MPOTensor

variable {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] {ι κ τ : Type}

private theorem pair_left (f : Dual ℂ V) (g : Dual ℂ W) (z : V ⊗[ℂ] W) :
    g (TensorProduct.lid ℂ W (f.rTensor W z)) =
      TensorProduct.dualDistrib ℂ V W (f ⊗ₜ[ℂ] g) z := by
  induction z <;> simp_all

private theorem pair_right (f : Dual ℂ V) (g : Dual ℂ W) (z : V ⊗[ℂ] W) :
    f (TensorProduct.rid ℂ V (g.lTensor V z)) =
      TensorProduct.dualDistrib ℂ V W (f ⊗ₜ[ℂ] g) z := by
  induction z <;> simp_all [mul_comm]

/-- Products of separating boundary labels detect every algebraic tensor. -/
theorem eq_zero_of_boundary_pairs {f : ι → Dual ℂ V} {g : κ → Dual ℂ W}
    (hf : ∀ x, (∀ i, f i x = 0) → x = 0) (hg : ∀ y, (∀ j, g j y = 0) → y = 0)
    {z : V ⊗[ℂ] W}
    (hz : ∀ i j, TensorProduct.dualDistrib ℂ V W (f i ⊗ₜ[ℂ] g j) z = 0) :
    z = 0 := by
  classical
  let b := Basis.ofVectorSpace ℂ V
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  rw [map_zero]
  ext k
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, zero_apply]
  apply hg
  intro j
  have h : TensorProduct.rid ℂ V ((g j).lTensor V z) = 0 :=
    hf _ fun i ↦ by rw [pair_right, hz]
  rw [pair_left, ← pair_right, h, map_zero]

/-- Linear relations among the inputs must be preserved by the assigned
outputs. Equivalently, the span of the pairs must project injectively onto
the input space. -/
theorem exists_map_iff_fst_injective (u : τ → U) (v : τ → V) :
    (∃ L : U →ₗ[ℂ] V, ∀ i, L (u i) = v i) ↔
      Function.Injective ((LinearMap.fst ℂ U V).domRestrict
        (span ℂ (Set.range fun i ↦ (u i, v i)))) := by
  let G := span ℂ (Set.range fun i ↦ (u i, v i))
  let p := (LinearMap.fst ℂ U V).domRestrict G
  constructor
  · rintro ⟨L, hL⟩
    have agree (x : U × V) (hx : x ∈ G) : L x.1 = x.2 := by
      refine LinearMap.eqOn_span (f := L ∘ₗ LinearMap.fst ℂ U V)
        (g := LinearMap.snd ℂ U V) ?_ hx
      rintro _ ⟨i, rfl⟩
      exact hL i
    intro a b hab
    change a.val.1 = b.val.1 at hab
    exact Subtype.ext (Prod.ext hab (by rw [← agree _ a.property, ← agree _ b.property, hab]))
  · intro hi
    obtain ⟨s, hs⟩ := p.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    refine ⟨(LinearMap.snd ℂ U V) ∘ₗ G.subtype ∘ₗ s, ?_⟩
    intro i
    let x : G := ⟨(u i, v i), subset_span ⟨i, rfl⟩⟩
    have hx : s (u i) = x := LinearMap.congr_fun hs x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hx]
    rfl

/-- A separating family of readouts detects whether a prescription on
generators extends linearly. The target need not be finite-dimensional. -/
theorem exists_map_iff_readouts (u : τ → U) (v : τ → V)
    {f : ι → V →ₗ[ℂ] W} (hf : ∀ x, (∀ i, f i x = 0) → x = 0) :
    (∃ L : U →ₗ[ℂ] V, ∀ a, L (u a) = v a) ↔
      ∀ i, ∃ h : U →ₗ[ℂ] W, ∀ a, h (u a) = f i (v a) := by
  constructor
  · rintro ⟨L, hL⟩ i
    exact ⟨(f i).comp L, fun a ↦ by rw [LinearMap.comp_apply, hL]⟩
  · intro h
    have hk : LinearMap.ker (LinearMap.pi f) = ⊥ :=
      eq_bot_iff.mpr fun x hx ↦ hf x fun i ↦ congrFun (LinearMap.mem_ker.mp hx) i
    obtain ⟨s, hs⟩ := (LinearMap.pi f).exists_leftInverse_of_injective hk
    choose g hg using h
    refine ⟨s ∘ₗ LinearMap.pi g, fun a ↦ ?_⟩
    have he : LinearMap.pi g (u a) = LinearMap.pi f (v a) := funext fun i ↦ hg i a
    rw [LinearMap.comp_apply, he]
    exact LinearMap.congr_fun hs (v a)

/-- A rule assigning two-leg coefficients extends linearly precisely when
each pair of separating boundary measurements does. -/
theorem exists_tensorMap_iff_boundary_pairs (u : τ → U) (t : τ → V ⊗[ℂ] W)
    {f : ι → Dual ℂ V} {g : κ → Dual ℂ W}
    (hf : ∀ x, (∀ i, f i x = 0) → x = 0) (hg : ∀ y, (∀ j, g j y = 0) → y = 0) :
    (∃ L : U →ₗ[ℂ] V ⊗[ℂ] W, ∀ a, L (u a) = t a) ↔
      ∀ i j, ∃ h : Dual ℂ U, ∀ a,
        h (u a) = TensorProduct.dualDistrib ℂ V W (f i ⊗ₜ[ℂ] g j) (t a) := by
  let F := fun p : ι × κ ↦ TensorProduct.dualDistrib ℂ V W (f p.1 ⊗ₜ[ℂ] g p.2)
  have hF : ∀ x, (∀ p, F p x = 0) → x = 0 :=
    fun _ h ↦ eq_zero_of_boundary_pairs hf hg fun i j ↦ h (i, j)
  simpa only [Prod.forall, F] using exists_map_iff_readouts u t hF

end MPOTensor
