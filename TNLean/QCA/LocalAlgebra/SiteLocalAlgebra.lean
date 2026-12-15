/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import QICLean.Algebra.Kronecker.CommutingDecomposition
import QICLean.Algebra.Matrix.KroneckerEmbed
import QICLean.Analysis.Norm.CStarMatrixKronecker
import QICLean.ManyBody.Sites.Subregion

/-!
# Finite-region local observable algebras for general spin systems

For a site type `V` with site-dependent finite on-site alphabets `X : V → Type*`, this file
defines the finite-region observable C⋆-algebra `SpinSystem.LocalAlgebra X Λ` on each finite
region `Λ : Finset V`, its canonical identity-tensor inclusions `SpinSystem.localInclusion`,
bipartite and tripartite matrix coordinate equivalences on disjoint unions, and site/alphabet
relabeling equivalences.

Both homogeneous spin chains (`V = ℤ`, `X = fun _ ↦ α`), site-dependent spin chains (`V = ℤ`,
`X = fun y ↦ Fin (d y)`), multi-dimensional spin lattices, and split-register subcell systems
specialize this unified layer.

## Main definitions

* `SpinSystem.LocalAlgebra` — the operator-norm C⋆-matrix algebra on a finite region.
* `SpinSystem.restrictConfig`, `SpinSystem.splitConfigEquiv` — restriction and complementary split
  of finite-region configurations.
* `SpinSystem.localInclusion` — canonical identity-tensor inclusion `Λ ⊆ Γ`.
* `SpinSystem.bipartiteLocalAlgebraEquiv`, `SpinSystem.tripartiteLocalAlgebraEquiv` — ordered
  matrix coordinates on disjoint unions of two or three regions.
* `SpinSystem.relabelLocalEquiv`, `SpinSystem.siteBijectionLocalEquiv` — finite-region
  equivalences induced by on-site alphabet relabelings and site bijections.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2285--2300.
* Schumacher--Werner, quant-ph/0405174, Definition 1.
* Gross--Nesme--Vogts--Werner, arXiv:0910.3675v2, Sections 5.2 and 7.2.
-/

open scoped BigOperators ComplexOrder Kronecker

namespace SpinSystem

attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing

/-! ### Finite-region algebras and configuration splitting -/

/-- The local observable C⋆-algebra on a finite region `Λ` for site-dependent alphabets `X`.

Its norm is the `CStarMatrix` operator norm rather than an entrywise matrix norm.
Sources: arXiv:1703.09188, Appendix, lines 2285--2292; GNVW, arXiv:0910.3675v2, lines 570--584. -/
abbrev LocalAlgebra {V : Type*} (X : V → Type*) (Λ : Finset V) :=
  CStarMatrix (ManyBody.RegionConfig X Λ) (ManyBody.RegionConfig X Λ) ℂ

/-- The cardinality of finite-region configurations is the product of on-site cardinalities. -/
theorem card_regionConfig {V : Type*} [DecidableEq V] (X : V → Type*) [∀ v, Fintype (X v)]
    (Λ : Finset V) :
    Fintype.card (ManyBody.RegionConfig X Λ) = ∏ v ∈ Λ, Fintype.card (X v) := by
  rw [Fintype.card_pi]
  exact Finset.prod_coe_sort Λ (fun v ↦ Fintype.card (X v))

/-- Restrict a finite-region configuration to a subregion. -/
def restrictConfig {V : Type*} {X : V → Type*} {Λ Γ : Finset V} (h : Λ ⊆ Γ)
    (x : ManyBody.RegionConfig X Γ) : ManyBody.RegionConfig X Λ :=
  fun i ↦ x ⟨i.val, h i.property⟩

@[simp]
lemma restrictConfig_refl {V : Type*} {X : V → Type*} {Λ : Finset V}
    (x : ManyBody.RegionConfig X Λ) : restrictConfig (le_rfl : Λ ⊆ Λ) x = x :=
  rfl

lemma restrictConfig_trans {V : Type*} {X : V → Type*} {Λ Γ Δ : Finset V}
    (hΛΓ : Λ ⊆ Γ) (hΓΔ : Γ ⊆ Δ) (x : ManyBody.RegionConfig X Δ) :
    restrictConfig hΛΓ (restrictConfig hΓΔ x) = restrictConfig (hΛΓ.trans hΓΔ) x :=
  rfl

/-- Split a configuration on `Γ` into its restrictions to `Λ` and `Γ \ Λ`. -/
def splitConfigEquiv {V : Type*} [DecidableEq V] {X : V → Type*} {Λ Γ : Finset V} (h : Λ ⊆ Γ) :
    ManyBody.RegionConfig X Γ ≃
      ManyBody.RegionConfig X Λ × ManyBody.RegionConfig X (Γ \ Λ) where
  toFun x :=
    (restrictConfig h x, fun i ↦ x ⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩)
  invFun p i :=
    if hi : i.val ∈ Λ then p.1 ⟨i.val, hi⟩
    else p.2 ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩
  left_inv x := by
    funext i
    dsimp only [restrictConfig]
    split_ifs <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [restrictConfig, i.property]
    · funext i
      simp [(Finset.mem_sdiff.mp i.property).2]

@[simp]
lemma restrictConfig_splitConfigEquiv_symm {V : Type*} [DecidableEq V] {X : V → Type*}
    {Λ Γ : Finset V} (h : Λ ⊆ Γ)
    (p : ManyBody.RegionConfig X Λ × ManyBody.RegionConfig X (Γ \ Λ)) :
    restrictConfig h ((splitConfigEquiv h).symm p) = p.1 :=
  congrArg Prod.fst ((splitConfigEquiv h).apply_symm_apply p)

@[simp]
lemma restrictConfig_sdiff_splitConfigEquiv_symm {V : Type*} [DecidableEq V] {X : V → Type*}
    {Λ Γ : Finset V} (h : Λ ⊆ Γ)
    (p : ManyBody.RegionConfig X Λ × ManyBody.RegionConfig X (Γ \ Λ)) :
    restrictConfig (Finset.sdiff_subset : Γ \ Λ ⊆ Γ) ((splitConfigEquiv h).symm p) = p.2 :=
  congrArg Prod.snd ((splitConfigEquiv h).apply_symm_apply p)

lemma splitConfigEquiv_snd_eq_iff_restrict_sdiff {V : Type*} [DecidableEq V] {X : V → Type*}
    {Λ Γ : Finset V} (h : Λ ⊆ Γ) (x y : ManyBody.RegionConfig X Γ) :
    (splitConfigEquiv h x).2 = (splitConfigEquiv h y).2 ↔
      restrictConfig (Finset.sdiff_subset : Γ \ Λ ⊆ Γ) x =
        restrictConfig (Finset.sdiff_subset : Γ \ Λ ⊆ Γ) y :=
  Iff.rfl

lemma splitConfigEquiv_sdiff_snd_eq_iff_restrict {V : Type*} [DecidableEq V] {X : V → Type*}
    {Λ Γ : Finset V} (h : Λ ⊆ Γ) (x y : ManyBody.RegionConfig X Γ) :
    (splitConfigEquiv (Finset.sdiff_subset : Γ \ Λ ⊆ Γ) x).2 =
        (splitConfigEquiv (Finset.sdiff_subset : Γ \ Λ ⊆ Γ) y).2 ↔
      restrictConfig h x = restrictConfig h y := by
  constructor
  · intro hxy
    funext i
    exact congrFun hxy ⟨i.val, Finset.mem_sdiff.mpr ⟨h i.property, by simp [i.property]⟩⟩
  · intro hxy
    funext i
    have hiΛ : i.val ∈ Λ := by
      by_contra hi
      exact (Finset.mem_sdiff.mp i.property).2
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp i.property).1, hi⟩)
    exact congrFun hxy ⟨i.val, hiΛ⟩

lemma splitConfigEquiv_snd_eq_iff_restrict_right {V : Type*} [DecidableEq V] {X : V → Type*}
    {Λ Γ : Finset V} (hΛΓ : Disjoint Λ Γ) (x y : ManyBody.RegionConfig X (Λ ∪ Γ)) :
    (splitConfigEquiv (Finset.subset_union_left : Λ ⊆ Λ ∪ Γ) x).2 =
        (splitConfigEquiv (Finset.subset_union_left : Λ ⊆ Λ ∪ Γ) y).2 ↔
      restrictConfig (Finset.subset_union_right : Γ ⊆ Λ ∪ Γ) x =
        restrictConfig (Finset.subset_union_right : Γ ⊆ Λ ∪ Γ) y := by
  constructor
  · intro hxy
    funext i
    exact congrFun hxy ⟨i.val, Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_right Λ i.property, hΛΓ.notMem_of_mem_right_finset i.property⟩⟩
  · intro hxy
    funext i
    exact congrFun hxy ⟨i.val,
      (Finset.mem_union.mp (Finset.mem_sdiff.mp i.property).1).resolve_left
        (Finset.mem_sdiff.mp i.property).2⟩

lemma splitConfigEquiv_snd_eq_iff_restrict_left {V : Type*} [DecidableEq V] {X : V → Type*}
    {Λ Γ : Finset V} (hΛΓ : Disjoint Λ Γ) (x y : ManyBody.RegionConfig X (Λ ∪ Γ)) :
    (splitConfigEquiv (Finset.subset_union_right : Γ ⊆ Λ ∪ Γ) x).2 =
        (splitConfigEquiv (Finset.subset_union_right : Γ ⊆ Λ ∪ Γ) y).2 ↔
      restrictConfig (Finset.subset_union_left : Λ ⊆ Λ ∪ Γ) x =
        restrictConfig (Finset.subset_union_left : Λ ⊆ Λ ∪ Γ) y := by
  constructor
  · intro hxy
    funext i
    exact congrFun hxy ⟨i.val, Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_left Γ i.property, hΛΓ.notMem_of_mem_left_finset i.property⟩⟩
  · intro hxy
    funext i
    exact congrFun hxy ⟨i.val,
      (Finset.mem_union.mp (Finset.mem_sdiff.mp i.property).1).resolve_right
        (Finset.mem_sdiff.mp i.property).2⟩

/-! ### Canonical identity-tensor inclusions -/

section Inclusion

variable {V : Type*} [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- The canonical identity-tensor inclusion `LocalAlgebra X Λ →⋆ₐ[ℂ] LocalAlgebra X Γ` for `Λ ⊆ Γ`.

Sources: arXiv:1703.09188, Appendix, lines 2285--2292; GNVW, arXiv:0910.3675v2, lines 580--584. -/
noncomputable def localInclusion {Λ Γ : Finset V} (h : Λ ⊆ Γ) :
    LocalAlgebra X Λ →⋆ₐ[ℂ] LocalAlgebra X Γ :=
  (CStarMatrix.ofMatrixStarAlgEquiv :
      Matrix (ManyBody.RegionConfig X Γ) (ManyBody.RegionConfig X Γ) ℂ ≃⋆ₐ[ℂ]
        LocalAlgebra X Γ).toStarAlgHom.comp
    ((ManyBody.subregionPlaceHom (X := X) Λ Γ h :
        Matrix (ManyBody.RegionConfig X Λ) (ManyBody.RegionConfig X Λ) ℂ →⋆ₐ[ℂ]
          Matrix (ManyBody.RegionConfig X Γ) (ManyBody.RegionConfig X Γ) ℂ).comp
      (CStarMatrix.ofMatrixStarAlgEquiv :
        Matrix (ManyBody.RegionConfig X Λ) (ManyBody.RegionConfig X Λ) ℂ ≃⋆ₐ[ℂ]
          LocalAlgebra X Λ).symm.toStarAlgHom)

/-- Entrywise formula for `localInclusion` in terms of complementary agreement. -/
lemma localInclusion_apply {Λ Γ : Finset V} (h : Λ ⊆ Γ) (A : LocalAlgebra X Λ)
    (x y : ManyBody.RegionConfig X Γ) :
    CStarMatrix.ofMatrix.symm (localInclusion h A) x y =
      if ∀ w : {v // v ∈ Γ}, w.val ∉ Λ → x w = y w then
        CStarMatrix.ofMatrix.symm A (restrictConfig h x) (restrictConfig h y)
      else 0 :=
  ManyBody.subregionPlace_apply (X := X) h A x y

/-- Entrywise formula for `localInclusion` in terms of `splitConfigEquiv`. -/
lemma localInclusion_apply_split {Λ Γ : Finset V} (h : Λ ⊆ Γ) (A : LocalAlgebra X Λ)
    (x y : ManyBody.RegionConfig X Γ) :
    CStarMatrix.ofMatrix.symm (localInclusion h A) x y =
      CStarMatrix.ofMatrix.symm A (restrictConfig h x) (restrictConfig h y) *
        if (splitConfigEquiv h x).2 = (splitConfigEquiv h y).2 then 1 else 0 := by
  rw [localInclusion_apply, mul_ite, mul_one, mul_zero]
  have hiff : (∀ w : {v // v ∈ Γ}, w.val ∉ Λ → x w = y w) ↔
      (splitConfigEquiv h x).2 = (splitConfigEquiv h y).2 := by
    constructor
    · intro hxy
      funext i
      exact hxy ⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩ (Finset.mem_sdiff.mp i.property).2
    · intro hxy w hw
      exact congrFun hxy ⟨w.val, Finset.mem_sdiff.mpr ⟨w.property, hw⟩⟩
  by_cases hc : (splitConfigEquiv h x).2 = (splitConfigEquiv h y).2
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]

/-- Every canonical finite-region inclusion is injective when all on-site alphabets are nonempty. -/
theorem localInclusion_injective [∀ v, Nonempty (X v)] {Λ Γ : Finset V} (h : Λ ⊆ Γ) :
    Function.Injective (localInclusion (X := X) h) :=
  fun _ _ hAB ↦ ManyBody.subregionPlace_injective (X := X) h hAB

/-- Every canonical finite-region inclusion preserves the C⋆ operator norm. -/
theorem localInclusion_norm [∀ v, Nonempty (X v)] {Λ Γ : Finset V} (h : Λ ⊆ Γ)
    (A : LocalAlgebra X Λ) : ‖localInclusion h A‖ = ‖A‖ :=
  NonUnitalStarAlgHom.norm_map (localInclusion h) (localInclusion_injective h) A

/-- Every canonical finite-region inclusion is an operator-norm isometry. -/
theorem localInclusion_isometry [∀ v, Nonempty (X v)] {Λ Γ : Finset V} (h : Λ ⊆ Γ) :
    Isometry (localInclusion (X := X) h) :=
  NonUnitalStarAlgHom.isometry (localInclusion h) (localInclusion_injective h)

/-- Self-inclusion is the identity star-homomorphism. -/
@[simp]
theorem localInclusion_refl (Λ : Finset V) :
    localInclusion (X := X) (le_rfl : Λ ⊆ Λ) = StarAlgHom.id ℂ (LocalAlgebra X Λ) := by
  ext A : 1
  exact ManyBody.subregionPlace_self (X := X) (R := Λ) A

/-- Canonical finite-region inclusions compose functorially. -/
theorem localInclusion_trans {Λ Γ Δ : Finset V} (hΛΓ : Λ ⊆ Γ) (hΓΔ : Γ ⊆ Δ) :
    (localInclusion (X := X) hΓΔ).comp (localInclusion hΛΓ) =
      localInclusion (hΛΓ.trans hΓΔ) := by
  ext A : 1
  exact ManyBody.subregionPlace_subregionPlace (X := X) hΛΓ hΓΔ A

/-- Observables on disjoint finite regions commute inside the union algebra. -/
theorem localInclusion_commute_of_disjoint {Λ Γ : Finset V} (hΛΓ : Disjoint Λ Γ)
    (A : LocalAlgebra X Λ) (B : LocalAlgebra X Γ) :
    Commute (localInclusion (X := X) Finset.subset_union_left A)
      (localInclusion Finset.subset_union_right B) :=
  ManyBody.commute_of_mem_supportedOperators_of_disjoint
    (ManyBody.subregionPlace_mem_supportedOperators (X := X)
      (Finset.subset_union_left : Λ ⊆ Λ ∪ Γ) A)
    (ManyBody.subregionPlace_mem_supportedOperators (X := X)
      (Finset.subset_union_right : Γ ⊆ Λ ∪ Γ) B)
    (Finset.disjoint_left.mpr fun _ hwΛ hwΓ ↦
      Finset.disjoint_left.mp hΛΓ (Finset.mem_subtype.mp hwΛ) (Finset.mem_subtype.mp hwΓ))

/-! ### Ordered bipartite and tripartite matrix coordinates -/

/-- Bipartite matrix coordinates on a disjoint union `Λ ∪ Γ`. -/
noncomputable def bipartiteLocalAlgebraEquiv {Λ Γ : Finset V} (hΛΓ : Disjoint Λ Γ) :
    LocalAlgebra X (Λ ∪ Γ) ≃⋆ₐ[ℂ]
      Matrix (ManyBody.RegionConfig X Λ × ManyBody.RegionConfig X Γ)
        (ManyBody.RegionConfig X Λ × ManyBody.RegionConfig X Γ) ℂ :=
  (CStarMatrix.reindexₐ ℂ ℂ (ManyBody.regionUnionEquiv hΛΓ)).trans
    CStarMatrix.ofMatrixStarAlgEquiv.symm

omit [∀ v, DecidableEq (X v)] in
@[simp]
lemma bipartiteLocalAlgebraEquiv_apply {Λ Γ : Finset V} (hΛΓ : Disjoint Λ Γ)
    (A : LocalAlgebra X (Λ ∪ Γ))
    (x y : ManyBody.RegionConfig X Λ × ManyBody.RegionConfig X Γ) :
    bipartiteLocalAlgebraEquiv hΛΓ A x y =
      CStarMatrix.ofMatrix.symm A ((ManyBody.regionUnionEquiv hΛΓ).symm x)
        ((ManyBody.regionUnionEquiv hΛΓ).symm y) :=
  rfl

/-- In bipartite coordinates, inclusion from the left region is `Matrix.leftKroneckerEmbed`. -/
theorem bipartiteLocalAlgebraEquiv_localInclusion_left {Λ Γ : Finset V} (hΛΓ : Disjoint Λ Γ)
    (A : LocalAlgebra X Λ) :
    bipartiteLocalAlgebraEquiv hΛΓ (localInclusion (X := X) Finset.subset_union_left A) =
      Matrix.leftKroneckerEmbed (n := ManyBody.RegionConfig X Γ)
        (CStarMatrix.ofMatrix.symm A) := by
  ext x y
  rw [bipartiteLocalAlgebraEquiv_apply, localInclusion_apply, Matrix.leftKroneckerEmbed_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  refine if_congr ⟨fun h ↦ funext fun j ↦ ?_,
      fun h w hw ↦ by simp [ManyBody.regionUnionEquiv, hw, h]⟩
    (congrArg₂ (CStarMatrix.ofMatrix.symm A)
      (funext fun i ↦ by simp [restrictConfig, ManyBody.regionUnionEquiv, i.property])
      (funext fun i ↦ by simp [restrictConfig, ManyBody.regionUnionEquiv, i.property])) rfl
  have hj := hΛΓ.notMem_of_mem_right_finset j.property
  simpa [ManyBody.regionUnionEquiv, hj] using h ⟨j.val, Finset.mem_union_right Λ j.property⟩ hj

/-- In bipartite coordinates, inclusion from the right region is `Matrix.rightKroneckerEmbed`. -/
theorem bipartiteLocalAlgebraEquiv_localInclusion_right {Λ Γ : Finset V} (hΛΓ : Disjoint Λ Γ)
    (B : LocalAlgebra X Γ) :
    bipartiteLocalAlgebraEquiv hΛΓ (localInclusion (X := X) Finset.subset_union_right B) =
      Matrix.rightKroneckerEmbed (m := ManyBody.RegionConfig X Λ)
        (CStarMatrix.ofMatrix.symm B) := by
  ext x y
  rw [bipartiteLocalAlgebraEquiv_apply, localInclusion_apply, Matrix.rightKroneckerEmbed_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h ↦ funext fun i ↦ ?_, fun h w hw ↦ by
      simp [ManyBody.regionUnionEquiv, (Finset.mem_union.mp w.property).resolve_right hw, h]⟩
    (congrArg₂ (CStarMatrix.ofMatrix.symm B)
      (funext fun j ↦ by
        simp [restrictConfig, ManyBody.regionUnionEquiv,
          hΛΓ.notMem_of_mem_right_finset j.property])
      (funext fun j ↦ by
        simp [restrictConfig, ManyBody.regionUnionEquiv,
          hΛΓ.notMem_of_mem_right_finset j.property])) rfl
  simpa [ManyBody.regionUnionEquiv, i.property] using
    h ⟨i.val, Finset.mem_union_left Γ i.property⟩ (hΛΓ.notMem_of_mem_left_finset i.property)

/-- Ordered triple configuration equivalence on three pairwise disjoint finite regions. -/
def disjointTripleConfigEquiv {Λ Γ Δ : Finset V}
    (hΛΓ : Disjoint Λ Γ) (hΛΓΔ : Disjoint (Λ ∪ Γ) Δ) :
    ManyBody.RegionConfig X ((Λ ∪ Γ) ∪ Δ) ≃
      (ManyBody.RegionConfig X Λ × ManyBody.RegionConfig X Γ) × ManyBody.RegionConfig X Δ :=
  (ManyBody.regionUnionEquiv hΛΓΔ).trans
    ((ManyBody.regionUnionEquiv hΛΓ).prodCongr (Equiv.refl (ManyBody.RegionConfig X Δ)))

/-- Ordered left--middle--right matrix coordinates on three pairwise disjoint finite regions. -/
noncomputable def tripartiteLocalAlgebraEquiv {Λ Γ Δ : Finset V}
    (hΛΓ : Disjoint Λ Γ) (hΛΓΔ : Disjoint (Λ ∪ Γ) Δ) :
    LocalAlgebra X ((Λ ∪ Γ) ∪ Δ) ≃⋆ₐ[ℂ]
      Matrix ((ManyBody.RegionConfig X Λ × ManyBody.RegionConfig X Γ) × ManyBody.RegionConfig X Δ)
        ((ManyBody.RegionConfig X Λ × ManyBody.RegionConfig X Γ) × ManyBody.RegionConfig X Δ) ℂ :=
  (CStarMatrix.reindexₐ ℂ ℂ (disjointTripleConfigEquiv (X := X) hΛΓ hΛΓΔ)).trans
    CStarMatrix.ofMatrixStarAlgEquiv.symm

/-- Inclusion from the first two regions is `Matrix.leftOverlappingLift` in tripartite
coordinates. -/
theorem tripartiteLocalAlgebraEquiv_localInclusion_left {Λ Γ Δ : Finset V}
    (hΛΓ : Disjoint Λ Γ) (hΛΓΔ : Disjoint (Λ ∪ Γ) Δ) (A : LocalAlgebra X (Λ ∪ Γ)) :
    tripartiteLocalAlgebraEquiv hΛΓ hΛΓΔ
        (localInclusion (X := X) Finset.subset_union_left A) =
      Matrix.leftOverlappingLift (bipartiteLocalAlgebraEquiv hΛΓ A) := by
  ext x y
  change CStarMatrix.ofMatrix.symm (localInclusion (X := X) Finset.subset_union_left A)
      ((disjointTripleConfigEquiv hΛΓ hΛΓΔ).symm x)
      ((disjointTripleConfigEquiv hΛΓ hΛΓΔ).symm y) =
    CStarMatrix.ofMatrix.symm A ((ManyBody.regionUnionEquiv hΛΓ).symm x.1)
      ((ManyBody.regionUnionEquiv hΛΓ).symm y.1) *
      (1 : Matrix (ManyBody.RegionConfig X Δ) (ManyBody.RegionConfig X Δ) ℂ) x.2 y.2
  rw [localInclusion_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  have hAB : ∀ (z : (ManyBody.RegionConfig X Λ × ManyBody.RegionConfig X Γ) ×
      ManyBody.RegionConfig X Δ) (i : {v // v ∈ Λ ∪ Γ}),
      restrictConfig (Finset.subset_union_left : Λ ∪ Γ ⊆ (Λ ∪ Γ) ∪ Δ)
          ((disjointTripleConfigEquiv hΛΓ hΛΓΔ).symm z) i =
        (ManyBody.regionUnionEquiv hΛΓ).symm z.1 i := fun z i ↦ by
    rcases Finset.mem_union.mp i.property with hi | hi <;>
      simp [restrictConfig, disjointTripleConfigEquiv, ManyBody.regionUnionEquiv, hi]
  refine if_congr ⟨fun h ↦ funext fun k ↦ ?_, fun h w hw ↦ ?_⟩
    (congrArg₂ (CStarMatrix.ofMatrix.symm A) (funext (hAB x)) (funext (hAB y))) rfl
  · have hk := hΛΓΔ.notMem_of_mem_right_finset k.property
    have h1 : k.val ∉ Λ := fun hm ↦ hk (Finset.mem_union_left Γ hm)
    have h2 : k.val ∉ Γ := fun hm ↦ hk (Finset.mem_union_right Λ hm)
    simpa [disjointTripleConfigEquiv, ManyBody.regionUnionEquiv, h1, h2] using
      h ⟨k.val, Finset.mem_union_right (Λ ∪ Γ) k.property⟩ hk
  · have h1 : w.val ∉ Λ := fun hm ↦ hw (Finset.mem_union_left Γ hm)
    have h2 : w.val ∉ Γ := fun hm ↦ hw (Finset.mem_union_right Λ hm)
    simp [disjointTripleConfigEquiv, ManyBody.regionUnionEquiv, h1, h2, h]

/-- Inclusion from the last two regions is `Matrix.rightOverlappingLift` in tripartite
coordinates. -/
theorem tripartiteLocalAlgebraEquiv_localInclusion_right {Λ Γ Δ : Finset V}
    (hΛΓ : Disjoint Λ Γ) (hΛΓΔ : Disjoint (Λ ∪ Γ) Δ) (B : LocalAlgebra X (Γ ∪ Δ)) :
    tripartiteLocalAlgebraEquiv hΛΓ hΛΓΔ
        (localInclusion (X := X)
          (by intro i hi; simp only [Finset.mem_union] at hi ⊢; tauto) B) =
      Matrix.rightOverlappingLift (bipartiteLocalAlgebraEquiv
        (hΛΓΔ.mono Finset.subset_union_right (fun _ h ↦ h)) B) := by
  let hΓΔ : Disjoint Γ Δ := hΛΓΔ.mono Finset.subset_union_right (fun _ h ↦ h)
  ext x y
  change CStarMatrix.ofMatrix.symm (localInclusion (X := X) _ B)
      ((disjointTripleConfigEquiv hΛΓ hΛΓΔ).symm x)
      ((disjointTripleConfigEquiv hΛΓ hΛΓΔ).symm y) =
    (1 : Matrix (ManyBody.RegionConfig X Λ) (ManyBody.RegionConfig X Λ) ℂ) x.1.1 y.1.1 *
      CStarMatrix.ofMatrix.symm B ((ManyBody.regionUnionEquiv hΓΔ).symm (x.1.2, x.2))
        ((ManyBody.regionUnionEquiv hΓΔ).symm (y.1.2, y.2))
  rw [localInclusion_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  have hL : ∀ (z : (ManyBody.RegionConfig X Λ × ManyBody.RegionConfig X Γ) ×
      ManyBody.RegionConfig X Δ) (i : {v // v ∈ Λ}),
      (disjointTripleConfigEquiv hΛΓ hΛΓΔ).symm z ⟨i.val, Finset.mem_union_left Δ
        (Finset.mem_union_left Γ i.property)⟩ = z.1.1 i := fun z i ↦ by
    simp [disjointTripleConfigEquiv, ManyBody.regionUnionEquiv, i.property]
  have hGD : ∀ (z : (ManyBody.RegionConfig X Λ × ManyBody.RegionConfig X Γ) ×
      ManyBody.RegionConfig X Δ) (w : {v // v ∈ Γ ∪ Δ}),
      restrictConfig (by intro i hi; simp only [Finset.mem_union] at hi ⊢; tauto)
          ((disjointTripleConfigEquiv hΛΓ hΛΓΔ).symm z) w =
        (ManyBody.regionUnionEquiv hΓΔ).symm (z.1.2, z.2) w := fun z w ↦ by
    by_cases hwΓ : w.val ∈ Γ
    · simp [restrictConfig, disjointTripleConfigEquiv, ManyBody.regionUnionEquiv, hwΓ,
        hΛΓ.notMem_of_mem_right_finset hwΓ]
    · have hwΔ : w.val ∈ Δ := (Finset.mem_union.mp w.property).resolve_left hwΓ
      have hwΛ : w.val ∉ Λ := fun hm ↦
        hΛΓΔ.notMem_of_mem_right_finset hwΔ (Finset.mem_union_left Γ hm)
      simp [restrictConfig, disjointTripleConfigEquiv, ManyBody.regionUnionEquiv, hwΓ, hwΛ]
  refine if_congr ⟨fun h ↦ funext fun i ↦ ?_, fun h w hw ↦ ?_⟩
    (congrArg₂ (CStarMatrix.ofMatrix.symm B) (funext (hGD x)) (funext (hGD y))) rfl
  · have hiΓΔ : i.val ∉ Γ ∪ Δ := fun hm ↦
      (Finset.mem_union.mp hm).elim (hΛΓ.notMem_of_mem_left_finset i.property)
        (hΛΓΔ.notMem_of_mem_left_finset (Finset.mem_union_left Γ i.property))
    simpa only [hL] using
      h ⟨i.val, Finset.mem_union_left Δ (Finset.mem_union_left Γ i.property)⟩ hiΓΔ
  · have hwΛ : w.val ∈ Λ := by
      have hw2 := w.property; simp only [Finset.mem_union] at hw2 hw; tauto
    simpa only [hL x ⟨w.val, hwΛ⟩, hL y ⟨w.val, hwΛ⟩] using congrFun h ⟨w.val, hwΛ⟩

end Inclusion

/-! ### On-site alphabet relabeling and site-bijection equivalences -/

section Relabel

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {X : V → Type*} {Y : W → Type*}

/-- Configuration equivalence induced by a site bijection `σ : V ≃ W` and local equivalences
`e v : X v ≃ Y (σ v)`. -/
def siteBijectionConfigEquiv (σ : V ≃ W) (e : ∀ v, X v ≃ Y (σ v)) (Λ : Finset V) :
    ManyBody.RegionConfig X Λ ≃ ManyBody.RegionConfig Y (Λ.map σ.toEmbedding) where
  toFun cfg t :=
    let s : {v // v ∈ Λ} := ⟨σ.symm t.val, by
      obtain ⟨v, hv, hvt⟩ := Finset.mem_map.mp t.property
      rwa [← hvt, Equiv.coe_toEmbedding, σ.symm_apply_apply]⟩
    cast (congrArg Y (σ.apply_symm_apply t.val)) (e s.val (cfg s))
  invFun cfg s := (e s.val).symm (cfg ⟨σ s.val, Finset.mem_map.mpr ⟨s.val, s.property, rfl⟩⟩)
  left_inv cfg := by
    funext s
    dsimp only
    have hs :
        (⟨σ.symm (σ s.val), by rw [σ.symm_apply_apply]; exact s.property⟩ : {v // v ∈ Λ}) = s :=
      Subtype.ext (σ.symm_apply_apply s.val)
    have hcast : ∀ (v : V) (hv : v = s.val) (x : X v),
        (e s.val).symm (cast (congrArg Y (by rw [hv])) (e v x)) = cast (congrArg X hv) x := by
      rintro _ rfl x
      exact (e s.val).symm_apply_apply x
    rw [hcast (σ.symm (σ s.val)) (σ.symm_apply_apply s.val)
      (cfg ⟨σ.symm (σ s.val), by rw [σ.symm_apply_apply]; exact s.property⟩)]
    have h2 : ∀ (a b : {v // v ∈ Λ}) (hab : a = b),
        cast (congrArg X (congrArg Subtype.val hab)) (cfg a) = cfg b := by
      rintro _ _ rfl; rfl
    exact h2 _ s hs
  right_inv cfg := by
    funext t
    dsimp only
    have ht : (⟨σ (σ.symm t.val), by rw [σ.apply_symm_apply]; exact t.property⟩ :
        {w // w ∈ Λ.map σ.toEmbedding}) = t :=
      Subtype.ext (σ.apply_symm_apply t.val)
    have h2 : ∀ (a b : {w // w ∈ Λ.map σ.toEmbedding}) (hab : a = b),
        cast (congrArg Y (congrArg Subtype.val hab)) (cfg a) = cfg b := by
      rintro _ _ rfl; rfl
    exact (congrArg (cast (congrArg Y (σ.apply_symm_apply t.val)))
      ((e (σ.symm t.val)).apply_symm_apply _)).trans (h2 _ t ht)

/-- Finite-region local-algebra equivalence induced by a site bijection and local alphabet
equivalences. -/
noncomputable def siteBijectionLocalEquiv [∀ v, Fintype (X v)] [∀ w, Fintype (Y w)]
    (σ : V ≃ W) (e : ∀ v, X v ≃ Y (σ v)) (Λ : Finset V) :
    LocalAlgebra X Λ ≃⋆ₐ[ℂ] LocalAlgebra Y (Λ.map σ.toEmbedding) :=
  CStarMatrix.reindexₐ ℂ ℂ (siteBijectionConfigEquiv σ e Λ)

/-- Site-bijection local equivalences commute with canonical local inclusions. -/
theorem siteBijectionLocalEquiv_localInclusion
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ w, Fintype (Y w)] [∀ w, DecidableEq (Y w)]
    (σ : V ≃ W) (e : ∀ v, X v ≃ Y (σ v)) {Λ Γ : Finset V} (hΛΓ : Λ ⊆ Γ) (A : LocalAlgebra X Λ) :
    siteBijectionLocalEquiv σ e Γ (localInclusion hΛΓ A) =
      localInclusion (Finset.map_subset_map.mpr hΛΓ) (siteBijectionLocalEquiv σ e Λ A) := by
  apply CStarMatrix.ext
  intro x y
  change CStarMatrix.ofMatrix.symm (localInclusion hΛΓ A)
      ((siteBijectionConfigEquiv σ e Γ).symm x) ((siteBijectionConfigEquiv σ e Γ).symm y) =
    CStarMatrix.ofMatrix.symm
      (localInclusion (Finset.map_subset_map.mpr hΛΓ) (siteBijectionLocalEquiv σ e Λ A)) x y
  rw [localInclusion_apply, localInclusion_apply]
  refine if_congr ⟨fun hxy t ht ↦ ?_, fun hxy s hs ↦ ?_⟩
    (congrArg₂ (CStarMatrix.ofMatrix.symm A) (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)) rfl
  · obtain ⟨s, hsΓ, hst⟩ := Finset.mem_map.mp t.property
    have hsΛ : s ∉ Λ := fun hm ↦ ht (Finset.mem_map.mpr ⟨s, hm, hst⟩)
    have htEq : t = ⟨σ s, Finset.mem_map.mpr ⟨s, hsΓ, rfl⟩⟩ := Subtype.ext hst.symm
    subst htEq
    exact (e s).symm.injective (hxy ⟨s, hsΓ⟩ hsΛ)
  · have ht : σ s.val ∉ Λ.map σ.toEmbedding := by
      intro hm
      obtain ⟨s', hs', hss'⟩ := Finset.mem_map.mp hm
      exact hs (σ.injective hss' ▸ hs')
    exact congrArg (e s.val).symm
      (hxy ⟨σ s.val, Finset.mem_map.mpr ⟨s.val, s.property, rfl⟩⟩ ht)

/-- Configuration equivalence induced by sitewise alphabet relabelings `e v : X v ≃ Y' v`. -/
def relabelConfigEquiv {Y' : V → Type*} (e : ∀ v, X v ≃ Y' v) (Λ : Finset V) :
    ManyBody.RegionConfig X Λ ≃ ManyBody.RegionConfig Y' Λ :=
  Equiv.piCongrRight fun v ↦ e v.val

/-- Finite-region local-algebra equivalence induced by sitewise alphabet relabelings. -/
noncomputable def relabelLocalEquiv {Y' : V → Type*} [∀ v, Fintype (X v)] [∀ v, Fintype (Y' v)]
    (e : ∀ v, X v ≃ Y' v) (Λ : Finset V) :
    LocalAlgebra X Λ ≃⋆ₐ[ℂ] LocalAlgebra Y' Λ :=
  CStarMatrix.reindexₐ ℂ ℂ (relabelConfigEquiv e Λ)

/-- Sitewise alphabet relabelings commute with canonical local inclusions. -/
theorem relabelLocalEquiv_localInclusion {Y' : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Fintype (Y' v)] [∀ v, DecidableEq (Y' v)]
    (e : ∀ v, X v ≃ Y' v) {Λ Γ : Finset V} (hΛΓ : Λ ⊆ Γ) (A : LocalAlgebra X Λ) :
    relabelLocalEquiv e Γ (localInclusion hΛΓ A) =
      localInclusion hΛΓ (relabelLocalEquiv e Λ A) := by
  apply CStarMatrix.ext
  intro x y
  change CStarMatrix.ofMatrix.symm (localInclusion hΛΓ A)
      ((relabelConfigEquiv e Γ).symm x) ((relabelConfigEquiv e Γ).symm y) =
    CStarMatrix.ofMatrix.symm (localInclusion hΛΓ (relabelLocalEquiv e Λ A)) x y
  rw [localInclusion_apply, localInclusion_apply]
  refine if_congr ⟨fun hxy w hw ↦ (e w.val).symm.injective (hxy w hw),
    fun hxy w hw ↦ congrArg (e w.val).symm (hxy w hw)⟩ rfl rfl

end Relabel

end SpinSystem
