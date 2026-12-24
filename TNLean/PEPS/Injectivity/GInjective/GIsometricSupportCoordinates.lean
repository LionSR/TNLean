/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.GInjective.GIsometricConcatenation
public import QICLean.Analysis.Real.ComplexSqrt
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Normalized adjoints on the physical support of G-isometric tensors

The normalized adjoint is isometric on the actual physical range and recovers
the invariant averaging projector with its exact positive square-root factor.
This is the coordinate form of the physical support restriction in SCP10,
arXiv:1001.3807, Observation 6.4, source lines 1765–1820. Surjectivity onto an
ambient physical space is not required.

## Canonical averaging tensors and the full physical support

A G-isometric physical tensor is, after its positive scalar normalization,
isometrically equivalent to the canonical averaging tensor on their actual
physical supports. Unused ambient physical directions need not be absent.
Permuting orthonormal virtual and physical basis labels also preserves
G-isometry whenever the virtual permutation intertwines the representations
(`IsGIsometric.of_coordinateEquiv`).
Source: SCP10, arXiv:1001.3807, Definition 6.1, Observation 6.4, and
Observations 6.5–6.6, lines 1692–1700, 1765–1820, and 1825–1920.
-/

@[expose] public section

section

open scoped Matrix
namespace TNLean.PEPS

variable {G ι κ : Type*} [Group G] [Fintype G] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
attribute [local instance] Representation.invertibleFintypeCardComplex

/-- The explicitly normalized adjoint restricts to a physical-support
isometry and exposes the invariant virtual coordinates. Source: SCP10,
Observation 6.4, lines 1765–1820. -/
theorem IsGIsometric.exists_accessibleCoordinates
    {ρ : Representation ℂ G (ι → ℂ)} {T : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hT : IsGIsometric ρ T)
    (hU : ∀ g x y, star (ρ g x) ⬝ᵥ ρ g y = star x ⬝ᵥ y) :
    ∃ c : ℝ, 0 < c ∧
      let J := (Real.sqrt c : ℂ)⁻¹ • coordinateAdjoint T
      J ∘ₗ T = (Real.sqrt c : ℂ) • ρ.averageMap ∧
        ∀ x ∈ T.range, ∀ y ∈ T.range, star (J x) ⬝ᵥ J y = star x ⬝ᵥ y := by
  have hAvg := averageMap_dotProduct_of_unitary ρ hU
  obtain ⟨c, hc, h⟩ := hT.exists_coordinateAdjoint_comp hAvg
  have hs : (Real.sqrt c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hc)
  have hscalar : (Real.sqrt c : ℂ)⁻¹ * (c : ℂ) = (Real.sqrt c : ℂ) := by
    rw [← Complex.ofReal_sqrt_sq c hc.le, pow_two, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  let J := (Real.sqrt c : ℂ)⁻¹ • coordinateAdjoint T
  have hJT : J ∘ₗ T = (Real.sqrt c : ℂ) • ρ.averageMap := by
    rw [LinearMap.smul_comp, h, smul_smul, hscalar]
  refine ⟨c, hc, hJT, ?_⟩
  intro x hx y hy
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  have hJu := LinearMap.congr_fun hJT u
  have hJv := LinearMap.congr_fun hJT v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hJu hJv
  rw [hJu, hJv]
  simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal]
  rw [← mul_assoc, ← pow_two, Complex.ofReal_sqrt_sq c hc.le,
    hAvg, ρ.averageMap_id _ (ρ.averageMap_invariant v)]
  have hv := LinearMap.congr_fun h v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hv
  rw [← coordinateAdjoint_dotProduct T u (T v), hv, dotProduct_smul, smul_eq_mul]

variable {ν : Type*} [Fintype ν]

/-- A coordinate map preserving inner products on an actual physical range
is a Hilbert-space isometry after restriction to that range.
Source: SCP10, Observation 6.4, lines 1765–1820. -/
noncomputable def coordinateSupportIsometry (T : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (J : (κ → ℂ) →ₗ[ℂ] (ν → ℂ))
    (hJ : ∀ x ∈ T.range, ∀ y ∈ T.range, star (J x) ⬝ᵥ J y = star x ⬝ᵥ y) :
    (Matrix.toEuclideanLin (LinearMap.toMatrix' T)).range →ₗᵢ[ℂ] EuclideanSpace ℂ ν := by
  let TE := Matrix.toEuclideanLin (LinearMap.toMatrix' T)
  let JE := Matrix.toEuclideanLin (LinearMap.toMatrix' J)
  refine (JE ∘ₗ TE.range.subtype).isometryOfInner ?_
  intro x y
  have hmem (z : TE.range) : z.val.ofLp ∈ T.range := by
    obtain ⟨u, hu⟩ := z.property
    refine ⟨u.ofLp, ?_⟩
    have h := congrArg WithLp.ofLp hu
    simpa only [TE, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, LinearMap.toMatrix'_mulVec] using h
  change inner ℂ (JE x.val) (JE y.val) = inner ℂ x.val y.val
  simp only [JE, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, LinearMap.toMatrix'_mulVec]
  simpa only [dotProduct_comm] using hJ _ (hmem x) _ (hmem y)

/-- The support isometry acts by the original coordinate map, with no choice
of a different physical operation. Source: SCP10, Observation 6.4. -/
theorem coordinateSupportIsometry_apply (T : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (J : (κ → ℂ) →ₗ[ℂ] (ν → ℂ))
    (hJ : ∀ x ∈ T.range, ∀ y ∈ T.range, star (J x) ⬝ᵥ J y = star x ⬝ᵥ y)
    (x : (Matrix.toEuclideanLin (LinearMap.toMatrix' T)).range) :
    (coordinateSupportIsometry T J hJ x).ofLp = J x.val.ofLp := by
  change LinearMap.toMatrix' J *ᵥ x.val.ofLp = J x.val.ofLp
  exact LinearMap.toMatrix'_mulVec J _

omit [DecidableEq κ] in
/-- The support isometry on the range of a matrix `M`, stated for `M` itself rather than for
the matrix of `M.mulVecLin`. Source: SCP10, Observation 6.4. -/
theorem exists_supportIsometry_mulVecLin (M : Matrix κ ι ℂ) (J : (κ → ℂ) →ₗ[ℂ] (ν → ℂ))
    (hJ : ∀ x ∈ M.mulVecLin.range, ∀ y ∈ M.mulVecLin.range, star (J x) ⬝ᵥ J y = star x ⬝ᵥ y) :
    ∃ I : (Matrix.toEuclideanLin M).range →ₗᵢ[ℂ] EuclideanSpace ℂ ν,
      ∀ x, (I x).ofLp = J x.val.ofLp := by
  classical
  rw [show Matrix.toEuclideanLin M = Matrix.toEuclideanLin (LinearMap.toMatrix' M.mulVecLin) by
    rw [Matrix.toMatrix'_mulVecLin]]
  exact ⟨coordinateSupportIsometry M.mulVecLin J hJ, coordinateSupportIsometry_apply _ _ hJ⟩

end TNLean.PEPS

end

section

noncomputable section
open scoped Matrix
namespace TNLean.PEPS
variable {G ι κ : Type*} [Group G] [Fintype G] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
attribute [local instance] Representation.invertibleFintypeCardComplex

/-- The normalized adjoint is an isometric equivalence between the original
physical support and the canonical averaging tensor's support. Its action is
explicit and no ambient physical surjectivity is assumed.
Source: SCP10, Observations 6.4 and 6.6, lines 1765–1820 and 1896–1906. -/
theorem IsGIsometric.exists_canonicalSupportEquiv
    {ρ : Representation ℂ G (ι → ℂ)} {T : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hT : IsGIsometric ρ T)
    (hU : ∀ g x y, star (ρ g x) ⬝ᵥ ρ g y = star x ⬝ᵥ y) :
    ∃ c : ℝ, 0 < c ∧
      ∃ I : (Matrix.toEuclideanLin (LinearMap.toMatrix' T)).range ≃ₗᵢ[ℂ]
          (Matrix.toEuclideanLin (LinearMap.toMatrix' ρ.averageMap)).range,
        (∀ x, (I x).val.ofLp =
          ((Real.sqrt c : ℂ)⁻¹ • coordinateAdjoint T) x.val.ofLp) ∧
        ((Real.sqrt c : ℂ)⁻¹ • coordinateAdjoint T) ∘ₗ T =
          (Real.sqrt c : ℂ) • ρ.averageMap := by
  obtain ⟨c, hc, hJT, hJ⟩ := hT.exists_accessibleCoordinates hU
  let J := (Real.sqrt c : ℂ)⁻¹ • coordinateAdjoint T
  let TE := Matrix.toEuclideanLin (LinearMap.toMatrix' T)
  let AE := Matrix.toEuclideanLin (LinearMap.toMatrix' ρ.averageMap)
  let I := coordinateSupportIsometry T J hJ
  have hTE (u : EuclideanSpace ℂ ι) : (TE u).ofLp = T u.ofLp :=
    LinearMap.toMatrix'_mulVec T _
  have hAE (u : EuclideanSpace ℂ ι) : (AE u).ofLp = ρ.averageMap u.ofLp :=
    LinearMap.toMatrix'_mulVec ρ.averageMap _
  have hI (z : TE.range) : (I z).ofLp = J z.val.ofLp :=
    coordinateSupportIsometry_apply T J hJ z
  have hs : (Real.sqrt c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hc)
  have hrange : I.range = AE.range := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨u, hu⟩ := z.property
      refine ⟨(Real.sqrt c : ℂ) • u, ?_⟩
      apply WithLp.ofLp_injective 2
      change (AE ((Real.sqrt c : ℂ) • u)).ofLp = (I z).ofLp
      rw [hAE, hI, ← hu, hTE]
      have h := LinearMap.congr_fun hJT u.ofLp
      simpa only [J, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
        WithLp.ofLp_smul] using h.symm
    · rintro ⟨u, rfl⟩
      let z : TE.range := ⟨TE ((Real.sqrt c : ℂ)⁻¹ • u), ⟨_, rfl⟩⟩
      refine ⟨z, ?_⟩
      apply WithLp.ofLp_injective 2
      change (I z).ofLp = (AE u).ofLp
      rw [hI, hAE]
      change J (TE ((Real.sqrt c : ℂ)⁻¹ • u)).ofLp = _
      rw [hTE]
      have h := LinearMap.congr_fun hJT ((Real.sqrt c : ℂ)⁻¹ • u.ofLp)
      simpa only [J, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
        WithLp.ofLp_smul, smul_smul, mul_inv_cancel₀ hs, inv_mul_cancel₀ hs, one_smul] using h
  refine ⟨c, hc, I.equivRange.trans (LinearIsometryEquiv.ofEq _ _ hrange), ?_, hJT⟩
  intro x
  exact hI x

omit [Fintype G] [DecidableEq ι] [DecidableEq κ] in
/-- The normalized second tensor composed with the normalized adjoint of the
first transports their physical supports isometrically. Both positive factors
remain explicit. Source: SCP10, Observations 6.4 and 6.6. -/
theorem IsGIsometric.exists_physicalSupportTransport {ν : Type*} [Fintype ν] [Finite G]
    {ρ : Representation ℂ G (ι → ℂ)}
    {A : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)} {B : (ι → ℂ) →ₗ[ℂ] (ν → ℂ)}
    (hA : IsGIsometric ρ A) (hB : IsGIsometric ρ B)
    (hU : ∀ g x y, star (ρ g x) ⬝ᵥ ρ g y = star x ⬝ᵥ y) :
    ∃ ca cb : ℝ, 0 < ca ∧ 0 < cb ∧
      ∃ F : (κ → ℂ) →ₗ[ℂ] (ν → ℂ),
        F ∘ₗ A = ((Real.sqrt ca : ℂ) / (Real.sqrt cb : ℂ)) • B ∧
        ∀ x ∈ A.range, ∀ y ∈ A.range, star (F x) ⬝ᵥ F y = star x ⬝ᵥ y := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨ca, hca, hJA, hJ⟩ := hA.exists_accessibleCoordinates hU
  obtain ⟨cb, hcb, hBinner⟩ := hB.exists_inner_eq
  let J := (Real.sqrt ca : ℂ)⁻¹ • coordinateAdjoint A
  let F := (Real.sqrt cb : ℂ)⁻¹ • B ∘ₗ J
  have hBP : B ∘ₗ ρ.averageMap = B :=
    LinearMap.ext (apply_averageMap_of_forall_comp_eq hB.invariant)
  change J ∘ₗ A = (Real.sqrt ca : ℂ) • ρ.averageMap at hJA
  have hFA : F ∘ₗ A = ((Real.sqrt ca : ℂ) / (Real.sqrt cb : ℂ)) • B := by
    simp only [F, LinearMap.comp_assoc, hJA, LinearMap.comp_smul, LinearMap.smul_comp,
      hBP, smul_smul, div_eq_mul_inv, mul_comm]
  have hmem (x : κ → ℂ) (hx : x ∈ A.range) : J x ∈ ρ.invariants := by
    obtain ⟨u, rfl⟩ := hx
    have h := LinearMap.congr_fun hJA u
    change J (A u) = _ at h
    rw [h]
    exact ρ.invariants.smul_mem _ (ρ.averageMap_invariant u)
  have hs : (Real.sqrt cb : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hcb)
  refine ⟨ca, cb, hca, hcb, F, hFA, ?_⟩
  intro x hx y hy
  change star ((Real.sqrt cb : ℂ)⁻¹ • B (J x)) ⬝ᵥ
    ((Real.sqrt cb : ℂ)⁻¹ • B (J y)) = _
  rw [star_smul, smul_dotProduct, dotProduct_smul, hBinner _ (hmem x hx) _ (hmem y hy)]
  simp only [smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  rw [← Complex.ofReal_sqrt_sq cb hcb.le, pow_two]
  have hscalar : (Real.sqrt cb : ℂ)⁻¹ *
      ((Real.sqrt cb : ℂ)⁻¹ * ((Real.sqrt cb : ℂ) * (Real.sqrt cb : ℂ) *
        (star (J x) ⬝ᵥ J y))) = star (J x) ⬝ᵥ J y := by field_simp
  rw [hscalar]
  exact hJ x hx y hy

end TNLean.PEPS
end

end

section

open scoped BigOperators Matrix

namespace TNLean.PEPS

variable {G : Type*} [Group G]
variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

/-- G-isometry is unchanged by coordinate-label bijections intertwining the
virtual actions. Source: SCP10, Definition 6.1 and Observations 6.5–6.6. -/
theorem IsGIsometric.of_coordinateEquiv
    {ρ : Representation ℂ G (ι → ℂ)} {ρ' : Representation ℂ G (ι' → ℂ)}
    {T : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)} {T' : (ι' → ℂ) →ₗ[ℂ] (κ' → ℂ)}
    (hT : IsGIsometric ρ T) (e : ι' ≃ ι) (f : κ' ≃ κ)
    (hρ : ∀ g x, (ρ' g x) ∘ e.symm = ρ g (x ∘ e.symm))
    (hmap : ∀ x, (T' x) ∘ f.symm = T (x ∘ e.symm)) :
    IsGIsometric ρ' T' := by
  have hmem (x : ι' → ℂ) (hx : x ∈ ρ'.invariants) :
      x ∘ e.symm ∈ ρ.invariants := by
    intro g
    rw [← hρ, hx g]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro g
    apply LinearMap.ext
    intro x
    apply f.symm.surjective.injective_comp_right
    simp only [LinearMap.comp_apply, hmap, hρ]
    exact LinearMap.congr_fun (hT.invariant g) (x ∘ e.symm)
  · intro x hx hz
    have hzero : T (x ∘ e.symm) = 0 := by rw [← hmap, hz]; rfl
    have h := hT.injOn_invariants _ (hmem x hx) hzero
    exact e.symm.surjective.injective_comp_right h
  · obtain ⟨c, hc, hinner⟩ := hT.exists_inner_eq
    refine ⟨c, hc, fun x hx y hy => ?_⟩
    have hv : star (x ∘ e.symm) ⬝ᵥ (y ∘ e.symm) = star x ⬝ᵥ y :=
      Equiv.sum_comp e.symm (fun i => star (x i) * y i)
    have hp : star ((T' x) ∘ f.symm) ⬝ᵥ ((T' y) ∘ f.symm) =
        star (T' x) ⬝ᵥ T' y :=
      Equiv.sum_comp f.symm (fun i => star (T' x i) * T' y i)
    rw [← hp, hmap, hmap, hinner _ (hmem x hx) _ (hmem y hy), hv]

end TNLean.PEPS

end
