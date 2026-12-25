/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.QCA.State.StateSpace
public import TNLean.QCA.QuasiLocal.QuasiLocalTranslation
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.RCLike.Extend
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Marginals of translation-invariant states

The marginals on a fixed region of the translation-invariant states of the spin chain form a convex
set. A translation-invariant state whose marginal is an extreme point of this set is a ground state
of a translation-invariant local Hamiltonian: it minimizes the energy density `ω(h)` of a
self-adjoint observable `h` of the region, the tangent plane at the marginal, and `h` is not trivial
if the set has another point.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, Section II, line 194]
-/

@[expose] public section

open scoped ComplexOrder ComplexConjugate

/-- A convex set with an extreme point `x` and another point has a tangent plane at `x` that does
not contain the set. -/
private theorem Convex.exists_dual_of_mem_extremePoints {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {K : Set V} (hK : Convex ℝ K) {x : V} (hx : x ∈ K.extremePoints ℝ)
    (hne : ∃ y ∈ K, y ≠ x) :
    ∃ f : V →ₗ[ℝ] ℝ, (∀ y ∈ K, f x ≤ f y) ∧ ∃ y ∈ K, f x < f y := by
  classical
  let W := Submodule.span ℝ ((fun y ↦ y - x) '' K)
  let e : W ≃ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ) := (Module.finBasis ℝ W).equivFun
  let g : (Fin (Module.finrank ℝ W) → ℝ) →ᵃ[ℝ] V :=
    (W.subtype ∘ₗ e.symm.toLinearMap).toAffineMap + AffineMap.const ℝ _ x
  have hg (v) : g v = (e.symm v : V) + x := rfl
  have hginj : Function.Injective g := fun v w h ↦ by
    rw [hg, hg, add_left_inj] at h
    exact e.symm.injective (Subtype.ext h)
  let C := g ⁻¹' K
  have hC : Convex ℝ C := hK.affine_preimage g
  have hCK (y : V) (hy : y ∈ K) : ∃ v ∈ C, g v = y := by
    let w : W := ⟨y - x, Submodule.subset_span ⟨y, hy, rfl⟩⟩
    have : g (e w) = y := by rw [hg, e.symm_apply_apply]; exact sub_add_cancel y x
    exact ⟨e w, show g (e w) ∈ K from this ▸ hy, this⟩
  have hg0 : g 0 = x := by rw [hg, map_zero]; exact zero_add x
  have h0 : (0 : Fin (Module.finrank ℝ W) → ℝ) ∈ C := show g 0 ∈ K from hg0 ▸ hx.1
  have hext : (0 : Fin (Module.finrank ℝ W) → ℝ) ∈ C.extremePoints ℝ := by
    refine ⟨h0, fun v hv w hw hvw ↦ ?_⟩
    have hs : x ∈ openSegment ℝ (g v) (g w) := by
      rw [← hg0, ← image_openSegment]
      exact ⟨0, hvw, rfl⟩
    have := hx.2 hv hw hs
    exact hginj (this.trans hg0.symm)
  have hspan : Submodule.span ℝ C = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have key : ∀ w ∈ W, ∀ hw : w ∈ W, e ⟨w, hw⟩ ∈ Submodule.span ℝ C := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w h =>
        intro hw
        obtain ⟨y, hy, rfl⟩ := h
        refine Submodule.subset_span ?_
        change g (e ⟨y - x, hw⟩) ∈ K
        rw [hg, e.symm_apply_apply]
        exact (sub_add_cancel y x).symm ▸ hy
      | zero =>
        intro hw
        rw [show (⟨0, hw⟩ : W) = 0 from rfl, map_zero]
        exact Submodule.zero_mem _
      | add a b ha hb iha ihb =>
        intro hw
        rw [show (⟨a + b, hw⟩ : W) = ⟨a, ha⟩ + ⟨b, hb⟩ from rfl, map_add]
        exact Submodule.add_mem _ (iha ha) (ihb hb)
      | smul c a ha iha =>
        intro hw
        rw [show (⟨c • a, hw⟩ : W) = c • ⟨a, ha⟩ from rfl, map_smul]
        exact Submodule.smul_mem _ _ (iha ha)
    simpa using key _ (e.symm v).property (e.symm v).property
  have haff : affineSpan ℝ C = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ ⟨0, h0⟩,
      vectorSpan_eq_span_vsub_set_right ℝ h0]
    simpa using hspan
  have hint : (interior C).Nonempty := (hC.interior_nonempty_iff_affineSpan_eq_top).mpr haff
  obtain ⟨y, hy, hyx⟩ := hne
  obtain ⟨v, hv, hvy⟩ := hCK y hy
  have hv0 : v ≠ 0 := by rintro rfl; exact hyx (hvy.symm.trans hg0)
  have : Nontrivial (Fin (Module.finrank ℝ W) → ℝ) := ⟨v, 0, hv0⟩
  have hnot : (0 : Fin (Module.finrank ℝ W) → ℝ) ∉ interior C := fun h ↦
    Set.disjoint_left.mp (disjoint_interior_extremePoints C) h hext
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC.interior isOpen_interior hnot
  obtain ⟨F, hF⟩ := LinearMap.exists_extend (f.toLinearMap ∘ₗ e.toLinearMap)
  have hFg (w) : F (g w) - F x = f w := by
    rw [hg, map_add, add_sub_cancel_right]
    have := LinearMap.congr_fun hF (e.symm w)
    simpa using this
  have hle (w) (hw : w ∈ C) : f w ≤ 0 := by
    have hcl : w ∈ closure (interior C) := by
      rw [hC.closure_interior_eq_closure_of_nonempty_interior hint]; exact subset_closure hw
    refine closure_minimal (t := {w | f w ≤ 0}) (fun u hu ↦ ?_)
      (isClosed_le f.continuous continuous_const) hcl
    simpa using (hf u hu).le
  refine ⟨-F, fun z hz ↦ ?_, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hCK z hz
    have := hFg w
    have := hle w hw
    simp only [LinearMap.neg_apply]; linarith
  · obtain ⟨w, hw⟩ := hint
    refine ⟨g w, show w ∈ C from interior_subset hw, ?_⟩
    have := hFg w
    have h2 := hf w hw
    rw [map_zero] at h2
    simp only [LinearMap.neg_apply]; linarith

namespace SpinChain

open SpinSystem

variable (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]

/-- The translation-invariant states of the spin chain. -/
def translationInvariantStateSpace : Set (QuasiLocalAlgebra α →L[ℂ] ℂ) :=
  {ω | ω ∈ quasiLocalStateSpace α ∧ ∀ X, ω (quasiLocalTranslation ℤ α 1 X) = ω X}

variable {α}

/-- The marginal of a functional on a finite region. -/
noncomputable def marginal (Λ : Finset ℤ) :
    (QuasiLocalAlgebra α →L[ℂ] ℂ) →ₗ[ℝ] (LocalAlgebra α Λ →ₗ[ℂ] ℂ) where
  toFun ω := ω.toLinearMap ∘ₗ (quasiLocalObservable α Λ).toAlgHom.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem marginal_apply (Λ : Finset ℤ) (ω : QuasiLocalAlgebra α →L[ℂ] ℂ)
    (A : LocalAlgebra α Λ) : marginal Λ ω A = ω (quasiLocalObservable α Λ A) := rfl

/-- The marginals of the translation-invariant states form a convex set.
Source: CPGSV21, line 194. -/
theorem convex_marginal_image_translationInvariantStateSpace (Λ : Finset ℤ) :
    Convex ℝ (marginal Λ '' translationInvariantStateSpace α) := by
  refine Convex.linear_image (s := translationInvariantStateSpace α) ?_ (marginal Λ)
  refine fun φ hφ ψ hψ a b ha hb hab ↦
    ⟨convex_quasiLocalStateSpace hφ.1 hψ.1 ha hb hab, fun X ↦ ?_⟩
  simp only [add_apply, smul_apply, hφ.2 X, hψ.2 X]

private theorem apply_star {ω : QuasiLocalAlgebra α →L[ℂ] ℂ} (hω : ω ∈ quasiLocalStateSpace α)
    (X : QuasiLocalAlgebra α) : ω (star X) = conj (ω X) := by
  have h1 := hω.2.2 (X + 1)
  have h2 := hω.2.2 (X + Complex.I • (1 : QuasiLocalAlgebra α))
  have h3 := hω.2.2 X
  have e1 : star (X + 1) * (X + 1) = star X * X + star X + X + 1 := by
    rw [star_add, star_one]; noncomm_ring
  have e2 : star (X + Complex.I • (1 : QuasiLocalAlgebra α)) *
      (X + Complex.I • (1 : QuasiLocalAlgebra α)) =
        star X * X + Complex.I • star X - Complex.I • X + 1 := by
    rw [star_add, star_smul, star_one, add_mul, mul_add, mul_add]
    have hI : (Complex.I • (1 : QuasiLocalAlgebra α)) * (Complex.I • 1) = -1 := by
      rw [smul_mul_smul_comm, Complex.I_mul_I, mul_one, neg_smul, one_smul]
    rw [Complex.star_def, Complex.conj_I, neg_smul, neg_mul, neg_mul, hI, mul_smul_comm, mul_one,
      smul_mul_assoc, one_mul]
    abel
  rw [e1] at h1
  rw [e2] at h2
  simp only [map_add, map_sub, map_smul, hω.2.1, smul_eq_mul] at h1 h2
  have i1 := (Complex.le_def.mp h1).2
  have i2 := (Complex.le_def.mp h2).2
  have i3 := (Complex.le_def.mp h3).2
  apply Complex.ext <;> simp at i1 i2 i3 ⊢ <;> linarith

/-- **Extremal marginals belong to ground states.** Let `ω` be a translation-invariant state whose
marginal on `Λ` is an extreme point of the set of the marginals of translation-invariant states, and
suppose this set has another point. Then there is a self-adjoint observable `h` of `Λ` such that `ω`
has the smallest energy `ω(h)` among all translation-invariant states, and not all of them have this
energy. So `ω` is a ground state of the Hamiltonian that is the sum of the translates of `h`.
Source: CPGSV21, line 194. -/
theorem exists_hamiltonian_of_marginal_mem_extremePoints {Λ : Finset ℤ}
    {ω : QuasiLocalAlgebra α →L[ℂ] ℂ}
    (hω : marginal Λ ω ∈
      (marginal Λ '' translationInvariantStateSpace α).extremePoints ℝ)
    (hne : ∃ φ ∈ translationInvariantStateSpace α, marginal Λ φ ≠ marginal Λ ω) :
    ∃ h : LocalAlgebra α Λ, star h = h ∧
      (∀ φ ∈ translationInvariantStateSpace α,
        (ω (quasiLocalObservable α Λ h)).re ≤ (φ (quasiLocalObservable α Λ h)).re) ∧
      ∃ φ ∈ translationInvariantStateSpace α,
        (ω (quasiLocalObservable α Λ h)).re < (φ (quasiLocalObservable α Λ h)).re := by
  obtain ⟨φ₀, hφ₀, hφ₀ω⟩ := hne
  have : Module.Finite ℂ (LocalAlgebra α Λ) :=
    Module.Finite.equiv (CStarMatrix.ofMatrixₗ (R := ℂ))
  have : FiniteDimensional ℝ (LocalAlgebra α Λ →ₗ[ℂ] ℂ) := Module.Finite.trans ℂ _
  obtain ⟨f, hf, _, ⟨φ₁, hφ₁, rfl⟩, hlt⟩ :=
    (convex_marginal_image_translationInvariantStateSpace Λ).exists_dual_of_mem_extremePoints hω
      ⟨_, ⟨φ₀, hφ₀, rfl⟩, hφ₀ω⟩
  obtain ⟨a, ha⟩ : ∃ a : LocalAlgebra α Λ, ∀ ψ : LocalAlgebra α Λ →ₗ[ℂ] ℂ, f ψ = (ψ a).re := by
    obtain ⟨a, ha⟩ := (Module.evalEquiv ℂ (LocalAlgebra α Λ)).surjective
      (Module.Dual.extendRCLike (𝕜 := ℂ) f)
    refine ⟨a, fun ψ ↦ ?_⟩
    rw [← Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) f ψ, ← ha]
    rfl
  have hre (φ) (hφ : φ ∈ translationInvariantStateSpace α) :
      (φ (quasiLocalObservable α Λ (a + star a))).re = 2 * f (marginal Λ φ) := by
    rw [ha, marginal_apply, map_add, map_star, map_add, apply_star hφ.1, Complex.add_re,
      Complex.conj_re, two_mul]
  obtain ⟨ω', hω', hωω'⟩ := hω.1
  have hω2 : (ω (quasiLocalObservable α Λ (a + star a))).re = 2 * f (marginal Λ ω) := by
    rw [← hωω', ← hre ω' hω', ← marginal_apply, ← marginal_apply, hωω']
  refine ⟨a + star a, by rw [star_add, star_star, add_comm], fun φ hφ ↦ ?_, φ₁, hφ₁, ?_⟩
  · rw [hω2, hre φ hφ]
    linarith [hf _ ⟨φ, hφ, rfl⟩]
  · rw [hω2, hre φ₁ hφ₁]
    linarith

end SpinChain
