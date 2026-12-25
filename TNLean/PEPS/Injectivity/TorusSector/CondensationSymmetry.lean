/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Tensor.Torus.TorusOperatorString
public import QICLean.Algebra.Kronecker.FiniteKroneckerProduct
import TNLean.PEPS.Injectivity.GInjective.GInjectiveRangeEquivalence
import TNLean.PEPS.Injectivity.GInjective.GIsometricConcatenation

/-!
# The global symmetry that appears when a tensor is restricted to a normal subgroup

Let `H` be a normal subgroup of a finite group `G`, let `ρ` be a representation of `G` on the
virtual legs of a site, and let the tensor `T` be `H`-injective for the restriction of `ρ` to `H`.
The action of `g ∈ H` on the virtual legs is absorbed by the tensor. The action of any other
`g ∈ G` is equal to an operator on the physical system, `σ(gH) T = T ρ(g)`, and these operators
form a representation `σ` of `G ⧸ H`. If `T` is `H`-isometric and `ρ` is unitary, then `σ` can be
chosen unitary.

On the torus the virtual actions cancel on every bond. Hence the state of an `H`-injective tensor is
invariant under `σ(q)` on all sites: condensing the anyons of `G` that are not in `H` gives a model
with a global symmetry `G ⧸ H`.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, Section III.B, line 1703](https://arxiv.org/abs/2011.12127)
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

namespace TNLean.PEPS

attribute [local instance] Representation.invertibleFintypeCardComplex

section Representation

variable {G W P : Type*} [Group G] [Finite G] [AddCommGroup W] [Module ℂ W] [AddCommGroup P]
  [Module ℂ P] {ρ : Representation ℂ G W} {H : Subgroup G} [H.Normal] {T : W →ₗ[ℂ] P}

private theorem exists_quotient_representation_of_projection
    (hT : IsGInjective (ρ.comp H.subtype) T) (π : P →ₗ[ℂ] P) (hπ : ∀ p, π p ∈ LinearMap.range T)
    (hπT : ∀ p ∈ LinearMap.range T, π p = p) :
    ∃ σ : Representation ℂ (G ⧸ H) P, (∀ g : G, σ g ∘ₗ T = T ∘ₗ ρ g) ∧
      ∀ q p, π p = 0 → σ q p = p := by
  classical
  have := Fintype.ofFinite H
  let e := hT.invariantsRangeEquiv
  let R := ρ.quotientToInvariants H
  let r : P →ₗ[ℂ] LinearMap.range T := π.codRestrict _ hπ
  have hr : ∀ t : LinearMap.range T, r t = t := fun t => Subtype.ext (hπT t t.property)
  let σ : G ⧸ H → P →ₗ[ℂ] P := fun q =>
    (LinearMap.range T).subtype ∘ₗ e.toLinearMap ∘ₗ R q ∘ₗ e.symm.toLinearMap ∘ₗ r +
      (LinearMap.id - (LinearMap.range T).subtype ∘ₗ r)
  have hσ : ∀ q p, σ q p = (e (R q (e.symm (r p))) : P) + (p - r p) := fun _ _ => rfl
  have hrσ : ∀ q p, r (σ q p) = e (R q (e.symm (r p))) := fun q p => by
    rw [hσ, map_add, map_sub, hr, hr, sub_self, add_zero]
  refine ⟨{ toFun := σ
            map_one' := LinearMap.ext fun p => ?_
            map_mul' := fun q q' => LinearMap.ext fun p => ?_ }, fun g => LinearMap.ext fun x => ?_,
    fun q p hp => ?_⟩
  · rw [hσ, map_one, one_apply_eq_self, e.apply_symm_apply, one_apply_eq_self]
    abel
  · rw [mul_apply_eq_comp, hσ q (σ q' p), hrσ, hσ (q * q'), e.symm_apply_apply, map_mul,
      mul_apply_eq_comp, hσ q']
    abel
  · let τ : Representation ℂ H W := ρ.comp H.subtype
    let y : τ.invariants := ⟨τ.averageMap x, τ.averageMap_invariant x⟩
    have hy : (e y : P) = T x := apply_averageMap_of_forall_comp_eq hT.invariant x
    have hx : r (T x) = e y := Subtype.ext ((hπT _ ⟨x, rfl⟩).trans hy.symm)
    have hg : ∀ h : H, (T ∘ₗ ρ g) ∘ₗ τ h = T ∘ₗ ρ g := fun h => by
      have h1 : ρ g ∘ₗ τ h = 
          τ ⟨g * h * g⁻¹, ‹H.Normal›.conj_mem h h.property g⟩ ∘ₗ ρ g := by
        change ρ g * ρ h = ρ (g * h * g⁻¹) * ρ g
        rw [← map_mul, ← map_mul, inv_mul_cancel_right]
      rw [LinearMap.comp_assoc, h1, ← LinearMap.comp_assoc, hT.invariant]
    change σ g (T x) = T (ρ g x)
    rw [hσ, hx, e.symm_apply_apply, hy, sub_self, add_zero]
    exact apply_averageMap_of_forall_comp_eq hg x
  · have h0 : r p = 0 := Subtype.ext hp
    change σ q p = p
    rw [hσ, h0]
    simp

/-- **The physical action of the quotient group.** If `T` is injective for the restriction of `ρ` to
a normal subgroup `H`, there is a representation `σ` of `G ⧸ H` on the physical system with
`σ(gH) T = T ρ(g)` for every `g`. Source: arXiv:2011.12127, line 1703. -/
theorem IsGInjective.exists_quotient_representation (hT : IsGInjective (ρ.comp H.subtype) T) :
    ∃ σ : Representation ℂ (G ⧸ H) P, ∀ g : G, σ g ∘ₗ T = T ∘ₗ ρ g := by
  obtain ⟨f, hf⟩ := (LinearMap.range T).exists_isCompl
  obtain ⟨σ, hσ, -⟩ := exists_quotient_representation_of_projection hT
    ((LinearMap.range T).subtype ∘ₗ Submodule.projectionOnto _ f hf) (fun p => Subtype.property _)
    fun p hp => congrArg Subtype.val (Submodule.projectionOnto_apply_left hf ⟨p, hp⟩)
  exact ⟨σ, hσ⟩

end Representation

section Isometric

variable {G ι κ : Type*} [Group G] [Finite G] [Fintype ι] [Fintype κ]
  {ρ : Representation ℂ G (ι → ℂ)} {H : Subgroup G} [H.Normal] {T : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}

/-- **The physical action of the quotient group is unitary** if `T` is isometric for the restriction
of a unitary representation `ρ` to `H`. Source: arXiv:2011.12127, line 1703. -/
theorem IsGIsometric.exists_unitary_quotient_representation
    (hT : IsGIsometric (ρ.comp H.subtype) T)
    (hρ : ∀ g x y, star (ρ g x) ⬝ᵥ ρ g y = star x ⬝ᵥ y) :
    ∃ σ : Representation ℂ (G ⧸ H) (κ → ℂ), (∀ g : G, σ g ∘ₗ T = T ∘ₗ ρ g) ∧
      ∀ q x y, star (σ q x) ⬝ᵥ σ q y = star x ⬝ᵥ y := by
  classical
  have := Fintype.ofFinite H
  let τ : Representation ℂ H (ι → ℂ) := ρ.comp H.subtype
  obtain ⟨c, hc, hA⟩ := hT.exists_coordinateAdjoint_comp
    (averageMap_dotProduct_of_unitary τ fun h => hρ h)
  let A := coordinateAdjoint T
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hAT : ∀ x, A (T x) = (c : ℂ) • τ.averageMap x := LinearMap.congr_fun hA
  have hadj : ∀ x p, star (T x) ⬝ᵥ p = star x ⬝ᵥ A p := fun x p =>
    (coordinateAdjoint_dotProduct T x p).symm
  have havg : ∀ x, T (τ.averageMap x) = T x := apply_averageMap_of_forall_comp_eq hT.invariant
  have hinner : ∀ x, ∀ y ∈ τ.invariants, star (T x) ⬝ᵥ T y = c * (star x ⬝ᵥ y) := fun x y hy => by
    rw [hadj, hAT, τ.averageMap_id y hy, dotProduct_smul, smul_eq_mul]
  let π : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) := T ∘ₗ ((c : ℂ)⁻¹ • A)
  have hπT : ∀ x, π (T x) = T x := fun x => by
    change T ((c : ℂ)⁻¹ • A (T x)) = T x
    rw [hAT, smul_smul, inv_mul_cancel₀ hc0, one_smul, havg]
  obtain ⟨σ, hσ, hσ0⟩ := exists_quotient_representation_of_projection hT.toIsGInjective π
    (fun p => ⟨_, rfl⟩) (by rintro _ ⟨x, rfl⟩; exact hπT x)
  have hσT : ∀ (g : G) x, σ (g : G ⧸ H) (T x) = T (ρ g x) := fun g x => LinearMap.congr_fun (hσ g) x
  -- the kernel of the projection is orthogonal to the range
  have hker : ∀ p, π p = 0 → ∀ x, star (T x) ⬝ᵥ p = 0 := fun p hp x => by
    have h1 : T (A p) = 0 := by
      have h2 : T ((c : ℂ)⁻¹ • A p) = 0 := hp
      rw [map_smul] at h2
      exact (smul_eq_zero.mp h2).resolve_left (inv_ne_zero hc0)
    have h3 : A p = 0 := dotProduct_star_self_eq_zero.mp (by rw [← hadj, h1]; simp)
    rw [hadj, h3, dotProduct_zero]
  have hker' : ∀ p, π p = 0 → ∀ x, star p ⬝ᵥ T x = 0 := fun p hp x => by
    rw [← star_star (T x), Matrix.star_dotProduct_star, hker p hp, star_zero]
  have hdec : ∀ p, ∃ x ∈ τ.invariants, ∃ p₀, π p₀ = 0 ∧ p = T x + p₀ := fun p =>
    ⟨τ.averageMap ((c : ℂ)⁻¹ • A p), τ.averageMap_invariant _, p - π p,
      by rw [map_sub, sub_eq_zero]; exact (hπT _).symm,
      by rw [havg]; exact (add_sub_cancel _ _).symm⟩
  refine ⟨σ, hσ, fun q p p' => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨x, -, p₀, hp₀, rfl⟩ := hdec p
  obtain ⟨y, hy, p₁, hp₁, rfl⟩ := hdec p'
  have hgx : ∀ z ∈ τ.invariants, ρ g z ∈ τ.invariants := fun z hz =>
    Representation.le_comap_invariants ρ H g hz
  simp only [map_add, hσT, hσ0 _ _ hp₀, hσ0 _ _ hp₁, star_add, add_dotProduct, dotProduct_add,
    hker _ hp₁, hker' _ hp₀, hinner _ _ (hgx y hy), hinner _ _ hy, hρ]

end Isometric

section Torus

variable {G V Phys : Type*} [Group G] [Fintype V] [DecidableEq V] [Fintype Phys] [DecidableEq Phys]
  {width height : ℕ} [NeZero width] [NeZero height]

omit [DecidableEq Phys] in
/-- **A physical action that equals a virtual action leaves the torus state invariant.** If the
operator `S` on the physical system of one site satisfies `S T = T U_g` for the action of `g` on the
four virtual legs, then `S` on all sites leaves the state of the torus invariant: `U_g` and
`U_g⁻¹` cancel on every bond. Source: arXiv:2011.12127, line 1703. -/
theorem piKronecker_mulVec_torusBondNetwork_of_comp_eq (U : G →* Matrix V V ℂ)
    (a : V → V → V → V → Phys → ℂ) {g : G} {M : Matrix Phys Phys ℂ}
    (hM : M.mulVecLin ∘ₗ siteMap a = siteMap a ∘ₗ torusLegRep U g) :
    (Matrix.piKronecker fun _ : TorusVertex width height => M) *ᵥ
        (fun s => torusBondNetwork (fun v c => a c.1 c.2.1 c.2.2.1 c.2.2.2 (s v)) 1 1) =
      fun s => torusBondNetwork (fun v c => a c.1 c.2.1 c.2.2.1 c.2.2.2 (s v)) 1 1 := by
  have h1 : ∀ s : Phys, (fun c : V × V × V × V => ∑ s', M s s' * a c.1 c.2.1 c.2.2.1 c.2.2.2 s') =
      torusDress (U g) (U g⁻¹) fun c => a c.1 c.2.1 c.2.2.1 c.2.2.2 s := fun s => by
    funext c₀
    have h := congrFun (LinearMap.congr_fun hM (Pi.single c₀ 1)) s
    simpa [siteMap_apply, torusLegRep_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
      Matrix.vecMul, Finset.mul_sum, torusDress, torusLegMatrix] using h
  have h2 : (1 : TorusVertex width height → Matrix V V ℂ) = fun _ => U g * 1 * U g⁻¹ := by
    funext v
    simp [← map_mul]
  funext s
  calc _ = torusBondNetwork (fun v c => ∑ s', M (s v) s' * a c.1 c.2.1 c.2.2.1 c.2.2.2 s') 1 1 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.piKronecker_apply, torusBondNetwork,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Fintype.prod_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.prod_mul_distrib (f := fun v => M (s v) (s' v))]
        ring
    _ = _ := by
        rw [funext fun v => h1 (s v), ← torusBondNetwork_gauge _ 1 1 (fun _ => U g) fun _ => U g⁻¹]
        exact congrArg₂ _ h2.symm h2.symm

/-- **The global symmetry of the restricted tensor.** If a site tensor is injective for the action
of a normal subgroup `H` of `G` on its legs, there is a representation `σ` of `G ⧸ H` on the
physical system of one site that implements the action of `G` on the legs and leaves the state on
every torus invariant. Source: arXiv:2011.12127, line 1703. -/
theorem IsGInjective.exists_quotient_symmetry [Finite G] (U : G →* Matrix V V ℂ) {H : Subgroup G}
    [H.Normal] {a : V → V → V → V → Phys → ℂ}
    (ha : IsGInjective ((torusLegRep U).comp H.subtype) (siteMap a)) :
    ∃ σ : Representation ℂ (G ⧸ H) (Phys → ℂ),
      (∀ g : G, σ g ∘ₗ siteMap a = siteMap a ∘ₗ torusLegRep U g) ∧
      ∀ (q : G ⧸ H) (width height : ℕ) [NeZero width] [NeZero height],
        (Matrix.piKronecker fun _ : TorusVertex width height => LinearMap.toMatrix' (σ q)) *ᵥ
            (fun s => torusBondNetwork (fun v c => a c.1 c.2.1 c.2.2.1 c.2.2.2 (s v)) 1 1) =
          fun s => torusBondNetwork (fun v c => a c.1 c.2.1 c.2.2.1 c.2.2.2 (s v)) 1 1 := by
  obtain ⟨σ, hσ⟩ := ha.exists_quotient_representation
  refine ⟨σ, hσ, fun q width height _ _ => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine piKronecker_mulVec_torusBondNetwork_of_comp_eq U a (g := g) ?_
  rw [← hσ g, LinearMap.mulVecLin_toMatrix']

end Torus

end TNLean.PEPS
