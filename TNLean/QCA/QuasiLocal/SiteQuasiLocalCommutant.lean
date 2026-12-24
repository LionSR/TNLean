/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.Central.Basic
public import QICLean.Algebra.Kronecker.SupportAlgebraCommutant
public import QICLean.Algebra.MatrixAlgebra.ScalarCommutant
public import QICLean.Channel.Twirl.ComplementaryWeylTwirl
public import TNLean.QCA.QuasiLocal.SiteQuasiLocal

/-!
# Finite generation, relative commutants, and scalar center for general spin systems

For a site type `V` with site-dependent finite on-site alphabets `X : V → Type*`, this file proves:

* finite-region relative commutants (`SpinSystem.mem_range_localInclusion_iff_commute_complement`,
  `SpinSystem.supportedIn_iff_commute_disjoint`);
* disjoint-union and single-site generation (`SpinSystem.range_localObservable_union`,
  `SpinSystem.range_quasiLocalObservable_union`,
  `SpinSystem.range_localObservable_le_of_singletons`,
  `SpinSystem.commute_map_localObservable_of_singletons`);
* the quasi-local outside-commutant characterization of finite support
  (`SpinSystem.quasiLocalSupportedIn_iff_commute_disjoint`), scalar center
  (`SpinSystem.existsUnique_eq_smul_one_of_commute`, `SpinSystem.instIsCentralQuasiLocalAlgebra`,
  `SpinSystem.quasiLocalAlgebra_center_eq_bot`), and support intersection
  (`SpinSystem.QuasiLocalSupportedIn.inter`).

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2285--2306.
* Schumacher--Werner, quant-ph/0405174, Lemma `lem:localrule`, lines 341--364.
* Gross--Nesme--Vogts--Werner, arXiv:0910.3675v2, Sections 5.2 and 7.2 (line 1279).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Kronecker
open Matrix

namespace SpinSystem

attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing

/-! ### Finite-region relative commutants -/

section RelativeCommutant

variable {V : Type*} [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

private lemma reindex_localInclusion {Λ Γ : Finset V} (h : Λ ⊆ Γ) (A : LocalAlgebra X Λ) :
    CStarMatrix.reindexₐ ℂ ℂ (splitConfigEquiv h) (localInclusion h A) =
      CStarMatrix.leftKroneckerEmbed (n := ManyBody.RegionConfig X (Γ \ Λ)) A := by
  ext p q
  rw [CStarMatrix.reindexₐ_apply, CStarMatrix.leftKroneckerEmbed_apply_apply]
  change CStarMatrix.ofMatrix.symm (localInclusion h A)
      ((splitConfigEquiv h).symm p) ((splitConfigEquiv h).symm q) = _
  rw [localInclusion_apply_split]
  simp

private lemma reindex_localInclusion_sdiff {Λ Γ : Finset V} (h : Λ ⊆ Γ)
    (B : LocalAlgebra X (Γ \ Λ)) :
    CStarMatrix.reindexₐ ℂ ℂ (splitConfigEquiv h)
        (localInclusion (Finset.sdiff_subset : Γ \ Λ ⊆ Γ) B) =
      CStarMatrix.ofMatrix
        (Matrix.rightKroneckerEmbed (m := ManyBody.RegionConfig X Λ)
          (CStarMatrix.ofMatrix.symm B)) := by
  ext p q
  rw [CStarMatrix.reindexₐ_apply]
  change CStarMatrix.ofMatrix.symm (localInclusion (Finset.sdiff_subset : Γ \ Λ ⊆ Γ) B)
      ((splitConfigEquiv h).symm p) ((splitConfigEquiv h).symm q) = _
  rw [localInclusion_apply_split, restrictConfig_sdiff_splitConfigEquiv_symm h,
    restrictConfig_sdiff_splitConfigEquiv_symm h]
  simp only [CStarMatrix.ofMatrix_apply, Matrix.rightKroneckerEmbed_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  have heq :
      (splitConfigEquiv (Finset.sdiff_subset : Γ \ Λ ⊆ Γ) ((splitConfigEquiv h).symm p)).2 =
        (splitConfigEquiv (Finset.sdiff_subset : Γ \ Λ ⊆ Γ) ((splitConfigEquiv h).symm q)).2 ↔
      p.1 = q.1 := by
    simpa only [restrictConfig_splitConfigEquiv_symm] using
      splitConfigEquiv_sdiff_snd_eq_iff_restrict (X := X) h
        ((splitConfigEquiv h).symm p) ((splitConfigEquiv h).symm q)
  by_cases hpq : p.1 = q.1
  · have hsnd := heq.mpr hpq
    simp [hpq, hsnd]
  · have hsnd := mt heq.mp hpq
    simp [hpq, hsnd]

/-- Inside a finite-region observable algebra, the commutant of the full algebra on the complement
of a retained subregion is exactly the image of the retained-subregion inclusion. -/
theorem mem_range_localInclusion_iff_commute_complement {Λ Γ : Finset V} (h : Λ ⊆ Γ)
    (A : LocalAlgebra X Γ) :
    A ∈ Set.range (localInclusion (X := X) h) ↔
      ∀ B : LocalAlgebra X (Γ \ Λ),
        Commute A (localInclusion (Finset.sdiff_subset : Γ \ Λ ⊆ Γ) B) := by
  constructor
  · rintro ⟨AΛ, rfl⟩ B
    rw [commute_iff_eq]
    let e := CStarMatrix.reindexₐ ℂ ℂ (splitConfigEquiv (X := X) h)
    apply e.injective
    rw [map_mul, map_mul]
    have hleft : e.toAlgEquiv (localInclusion h AΛ) =
        CStarMatrix.leftKroneckerEmbed (n := ManyBody.RegionConfig X (Γ \ Λ)) AΛ :=
      reindex_localInclusion h AΛ
    have hright : e.toAlgEquiv (localInclusion (Finset.sdiff_subset : Γ \ Λ ⊆ Γ) B) =
        CStarMatrix.ofMatrix
          (Matrix.rightKroneckerEmbed (m := ManyBody.RegionConfig X Λ)
            (CStarMatrix.ofMatrix.symm B)) :=
      reindex_localInclusion_sdiff h B
    rw [hleft, hright]
    apply CStarMatrix.ext
    intro p q
    change ((CStarMatrix.ofMatrix.symm AΛ ⊗ₖ
        (1 : Matrix (ManyBody.RegionConfig X (Γ \ Λ)) (ManyBody.RegionConfig X (Γ \ Λ)) ℂ)) *
      ((1 : Matrix (ManyBody.RegionConfig X Λ) (ManyBody.RegionConfig X Λ) ℂ) ⊗ₖ
        CStarMatrix.ofMatrix.symm B)) p q =
      (((1 : Matrix (ManyBody.RegionConfig X Λ) (ManyBody.RegionConfig X Λ) ℂ) ⊗ₖ
        CStarMatrix.ofMatrix.symm B) *
      (CStarMatrix.ofMatrix.symm AΛ ⊗ₖ
        (1 : Matrix (ManyBody.RegionConfig X (Γ \ Λ)) (ManyBody.RegionConfig X (Γ \ Λ)) ℂ))) p q
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  · intro hcomm
    let e := CStarMatrix.reindexₐ ℂ ℂ (splitConfigEquiv (X := X) h)
    let C : Matrix (ManyBody.RegionConfig X Λ × ManyBody.RegionConfig X (Γ \ Λ))
        (ManyBody.RegionConfig X Λ × ManyBody.RegionConfig X (Γ \ Λ)) ℂ :=
      CStarMatrix.ofMatrix.symm (e A)
    have hC (B : Matrix (ManyBody.RegionConfig X (Γ \ Λ)) (ManyBody.RegionConfig X (Γ \ Λ)) ℂ) :
        ((1 : Matrix (ManyBody.RegionConfig X Λ) (ManyBody.RegionConfig X Λ) ℂ) ⊗ₖ B) * C =
          C * ((1 : Matrix (ManyBody.RegionConfig X Λ) (ManyBody.RegionConfig X Λ) ℂ) ⊗ₖ B) := by
      let B' : LocalAlgebra X (Γ \ Λ) := CStarMatrix.ofMatrix B
      have hmapped := (hcomm B').map e
      rw [reindex_localInclusion_sdiff] at hmapped
      exact hmapped.eq.symm
    obtain ⟨AΛ, hAΛ⟩ :=
      Matrix.exists_eq_kronecker_one_of_intertwines_span_eq_top
        (A := fun B : Matrix (ManyBody.RegionConfig X (Γ \ Λ))
          (ManyBody.RegionConfig X (Γ \ Λ)) ℂ ↦ B)
        (C := C)
        (by rw [Set.range_id', Submodule.span_univ])
        hC
    refine ⟨CStarMatrix.ofMatrix AΛ, ?_⟩
    apply e.injective
    change CStarMatrix.reindexₐ ℂ ℂ (splitConfigEquiv h)
        (localInclusion h (CStarMatrix.ofMatrix AΛ)) = e A
    rw [reindex_localInclusion]
    exact congrArg CStarMatrix.ofMatrix hAΛ.symm

/-- An algebraic local observable is supported in `Λ` if and only if it commutes with every
algebraic local observable supported in a finite region disjoint from `Λ`. -/
theorem supportedIn_iff_commute_disjoint [∀ v, Nonempty (X v)]
    {x : AlgebraicLocalAlgebra X} {Λ : Finset V} :
    SupportedIn x Λ ↔
      ∀ Γ, Disjoint Γ Λ → ∀ y, SupportedIn y Γ → Commute x y := by
  constructor
  · intro hx Γ hΓΛ y hy
    exact hx.commute_of_disjoint hy hΓΛ.symm
  · intro hcomm
    obtain ⟨Δ, AΔ, rfl⟩ := exists_supportedIn x
    let A := localInclusion (X := X) (Finset.subset_union_right : Δ ⊆ Λ ∪ Δ) AΔ
    have hA : localObservable X (Λ ∪ Δ) A = localObservable X Δ AΔ :=
      localObservable_localInclusion X Finset.subset_union_right AΔ
    rw [← hA] at hcomm ⊢
    let hΛ : Λ ⊆ Λ ∪ Δ := Finset.subset_union_left
    rw [show SupportedIn (localObservable X (Λ ∪ Δ) A) Λ ↔
        A ∈ Set.range (localInclusion (X := X) hΛ) by
      constructor
      · rintro ⟨AΛ, hAΛ⟩
        refine ⟨AΛ, (localObservable_injective X (Λ ∪ Δ)) ?_⟩
        rw [localObservable_localInclusion]
        exact hAΛ
      · rintro ⟨AΛ, hAΛ⟩
        refine ⟨AΛ, ?_⟩
        rw [← hAΛ, localObservable_localInclusion]]
    rw [mem_range_localInclusion_iff_commute_complement]
    intro B
    rw [commute_iff_eq]
    apply localObservable_injective X (Λ ∪ Δ)
    rw [map_mul, map_mul]
    have hB := localObservable_localInclusion X
      (Finset.sdiff_subset : (Λ ∪ Δ) \ Λ ⊆ Λ ∪ Δ) B
    rw [hB]
    exact (hcomm ((Λ ∪ Δ) \ Λ) Finset.sdiff_disjoint
      (localObservable X ((Λ ∪ Δ) \ Λ) B) ⟨B, rfl⟩).eq

end RelativeCommutant

/-! ### Disjoint-union and single-site generation -/

section SingletonGeneration

variable {V : Type*} [DecidableEq V]

theorem range_localObservable_mono (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {Λ Γ : Finset V} (hΛΓ : Λ ⊆ Γ) :
    (localObservable X Λ).range ≤ (localObservable X Γ).range := by
  rintro _ ⟨a, rfl⟩
  exact ⟨localInclusion hΛΓ a, localObservable_localInclusion X hΛΓ a⟩

private theorem kroneckerEmbed_sup_eq_top {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] :
    (⊤ : StarSubalgebra ℂ (Matrix m m ℂ)).map (Matrix.leftKroneckerEmbed (n := n)) ⊔
      (⊤ : StarSubalgebra ℂ (Matrix n n ℂ)).map (Matrix.rightKroneckerEmbed (m := m)) = ⊤ := by
  refine eq_top_iff.mpr fun M _ ↦ ?_
  have hmem : M ∈ Matrix.kroneckerSubmodule
      (⊤ : StarSubalgebra ℂ (Matrix m m ℂ)).toSubmodule
      (⊤ : StarSubalgebra ℂ (Matrix n n ℂ)).toSubmodule := by
    rw [Matrix.mem_kroneckerSubmodule_iff]
    exact ⟨fun _ _ ↦ StarSubalgebra.mem_top (R := ℂ), fun _ _ ↦ StarSubalgebra.mem_top (R := ℂ)⟩
  rwa [← Matrix.leftKroneckerEmbed_sup_rightKroneckerEmbed_toSubmodule] at hmem

/-- Disjoint finite-region observable algebras generate the observable algebra of their union. -/
theorem range_localObservable_union (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {Λ Γ : Finset V} (hΛΓ : Disjoint Λ Γ) :
    (localObservable X (Λ ∪ Γ)).range =
      (localObservable X Λ).range ⊔ (localObservable X Γ).range := by
  refine le_antisymm ?_
    (sup_le (range_localObservable_mono X Finset.subset_union_left)
      (range_localObservable_mono X Finset.subset_union_right))
  rintro _ ⟨a, rfl⟩
  set U : StarSubalgebra ℂ (LocalAlgebra X (Λ ∪ Γ)) :=
    ((localObservable X Λ).range ⊔ (localObservable X Γ).range).comap
      (localObservable X (Λ ∪ Γ)) with hU
  have hleft :
      (⊤ : StarSubalgebra ℂ (Matrix (ManyBody.RegionConfig X Λ) (ManyBody.RegionConfig X Λ) ℂ)).map
        (Matrix.leftKroneckerEmbed (n := ManyBody.RegionConfig X Γ)) ≤
      U.map (bipartiteLocalAlgebraEquiv hΛΓ).toStarAlgHom := by
    rw [StarSubalgebra.map_le_iff_le_comap]
    intro A _
    rw [StarSubalgebra.mem_comap]
    refine StarSubalgebra.mem_map.mpr
      ⟨localInclusion (X := X) Finset.subset_union_left (CStarMatrix.ofMatrix A), ?_,
        bipartiteLocalAlgebraEquiv_localInclusion_left hΛΓ (CStarMatrix.ofMatrix A)⟩
    rw [hU, StarSubalgebra.mem_comap, localObservable_localInclusion]
    exact (show (localObservable X Λ).range ≤ _ from le_sup_left) ⟨CStarMatrix.ofMatrix A, rfl⟩
  have hright :
      (⊤ : StarSubalgebra ℂ (Matrix (ManyBody.RegionConfig X Γ) (ManyBody.RegionConfig X Γ) ℂ)).map
        (Matrix.rightKroneckerEmbed (m := ManyBody.RegionConfig X Λ)) ≤
      U.map (bipartiteLocalAlgebraEquiv hΛΓ).toStarAlgHom := by
    rw [StarSubalgebra.map_le_iff_le_comap]
    intro B _
    rw [StarSubalgebra.mem_comap]
    refine StarSubalgebra.mem_map.mpr
      ⟨localInclusion (X := X) Finset.subset_union_right (CStarMatrix.ofMatrix B), ?_,
        bipartiteLocalAlgebraEquiv_localInclusion_right hΛΓ (CStarMatrix.ofMatrix B)⟩
    rw [hU, StarSubalgebra.mem_comap, localObservable_localInclusion]
    exact (show (localObservable X Γ).range ≤ _ from le_sup_right) ⟨CStarMatrix.ofMatrix B, rfl⟩
  have hea : bipartiteLocalAlgebraEquiv hΛΓ a ∈
      (⊤ : StarSubalgebra ℂ (Matrix (ManyBody.RegionConfig X Λ) (ManyBody.RegionConfig X Λ) ℂ)).map
        (Matrix.leftKroneckerEmbed (n := ManyBody.RegionConfig X Γ)) ⊔
      (⊤ : StarSubalgebra ℂ (Matrix (ManyBody.RegionConfig X Γ) (ManyBody.RegionConfig X Γ) ℂ)).map
        (Matrix.rightKroneckerEmbed (m := ManyBody.RegionConfig X Λ)) := by
    rw [kroneckerEmbed_sup_eq_top]
    exact StarSubalgebra.mem_top
  obtain ⟨b, hbU, hb⟩ := StarSubalgebra.mem_map.mp (sup_le hleft hright hea)
  rw [hU, StarSubalgebra.mem_comap] at hbU
  rwa [(bipartiteLocalAlgebraEquiv hΛΓ).injective hb] at hbU

/-- In the quasi-local algebra, disjoint finite-region ranges generate the union range. -/
theorem range_quasiLocalObservable_union (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {Λ Γ : Finset V} (hΛΓ : Disjoint Λ Γ) :
    (quasiLocalObservable X (Λ ∪ Γ)).range =
      (quasiLocalObservable X Λ).range ⊔ (quasiLocalObservable X Γ).range := by
  have hmap (R : Finset V) :
      (quasiLocalObservable X R).range =
        (localObservable X R).range.map (algebraicToQuasiLocal X) := by
    rw [quasiLocalObservable, StarAlgHom.range_eq_map_top, ← StarSubalgebra.map_map,
      ← StarAlgHom.range_eq_map_top]
  rw [hmap, hmap, hmap, range_localObservable_union X hΛΓ, StarSubalgebra.map_sup]

theorem range_localObservable_empty_le {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] (S : StarSubalgebra ℂ (AlgebraicLocalAlgebra X)) :
    (localObservable X ∅).range ≤ S := by
  let _ : Subsingleton (ManyBody.RegionConfig X ∅) := ⟨fun f g ↦ by
    funext x
    exact False.elim (Finset.notMem_empty x.val x.property)⟩
  let x₀ : ManyBody.RegionConfig X ∅ := fun x ↦ False.elim (Finset.notMem_empty x.val x.property)
  rintro _ ⟨A, rfl⟩
  have hA : A = algebraMap ℂ (LocalAlgebra X ∅) (CStarMatrix.ofMatrix.symm A x₀ x₀) := by
    apply CStarMatrix.ext
    intro i j
    rw [Subsingleton.elim i x₀, Subsingleton.elim j x₀]
    simp [CStarMatrix.algebraMap_apply]
  have h := (congrArg (localObservable X ∅) hA).trans
    ((localObservable X ∅).commutes (CStarMatrix.ofMatrix.symm A x₀ x₀))
  exact h.symm ▸ S.algebraMap_mem (CStarMatrix.ofMatrix.symm A x₀ x₀)

theorem range_localObservable_le_of_singletons {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] (Λ : Finset V) (S : StarSubalgebra ℂ (AlgebraicLocalAlgebra X))
    (hS : ∀ x ∈ Λ, (localObservable X {x}).range ≤ S) :
    (localObservable X Λ).range ≤ S := by
  revert hS
  induction Λ using Finset.induction_on with
  | empty => intro _; exact range_localObservable_empty_le S
  | @insert x Λ hx ih =>
    intro hS
    rw [show insert x Λ = {x} ∪ Λ by simp, range_localObservable_union X (by simpa using hx)]
    exact sup_le (hS x (Finset.mem_insert_self x Λ))
      (ih (fun y hy ↦ hS y (Finset.mem_insert_of_mem hy)))

theorem commute_map_localObservable_of_singletons {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (f : AlgebraicLocalAlgebra X →⋆ₐ[ℂ] A) (Λ : Finset V) (z : A)
    (hcomm : ∀ x ∈ Λ, ∀ C : LocalAlgebra X {x}, Commute z (f (localObservable X {x} C)))
    (B : LocalAlgebra X Λ) :
    Commute z (f (localObservable X Λ B)) := by
  let T := StarSubalgebra.centralizer ℂ ({z} : Set A)
  let S := T.comap f
  have hS : ∀ x ∈ Λ, (localObservable X {x}).range ≤ S := by
    intro x hx C hC
    obtain ⟨C, rfl⟩ := hC
    change f (localObservable X {x} C) ∈ T
    rw [StarSubalgebra.mem_centralizer_iff]
    intro y hy
    obtain rfl : y = z := Set.mem_singleton_iff.mp hy
    refine ⟨(hcomm x hx C).eq, ?_⟩
    have hstar := (hcomm x hx (star C)).star_star
    simpa only [map_star, star_star] using! hstar.eq
  have hB : f (localObservable X Λ B) ∈ T :=
    range_localObservable_le_of_singletons Λ S hS ⟨B, rfl⟩
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp hB z (Set.mem_singleton z)).1

theorem commute_localObservable_of_singletons {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] (Λ : Finset V) (z : AlgebraicLocalAlgebra X)
    (hcomm : ∀ x ∈ Λ, ∀ C : LocalAlgebra X {x}, Commute z (localObservable X {x} C))
    (B : LocalAlgebra X Λ) : Commute z (localObservable X Λ B) :=
  commute_map_localObservable_of_singletons (StarAlgHom.id ℂ _) Λ z hcomm B

theorem mem_range_localInclusion_iff_commute_outside_singletons {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {K Γ : Finset V}
    (hK : K ⊆ Γ) (A : LocalAlgebra X Γ) :
    A ∈ Set.range (localInclusion (X := X) hK) ↔
      ∀ (x : V) (hx : x ∈ Γ \ K) (C : LocalAlgebra X {x}),
        Commute A (localInclusion
          (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hx).1) C) := by
  constructor
  · intro hA x hx C
    have hFull := (mem_range_localInclusion_iff_commute_complement hK A).mp hA
    let hxK : ({x} : Finset V) ⊆ Γ \ K := Finset.singleton_subset_iff.mpr hx
    have h := hFull (localInclusion hxK C)
    simpa only [localInclusion_localInclusion] using h
  · intro hSites
    apply (mem_range_localInclusion_iff_commute_complement hK A).mpr
    intro B
    rw [commute_iff_eq]
    apply localObservable_injective X Γ
    rw [map_mul, map_mul]
    have hAll := commute_localObservable_of_singletons (Γ \ K) (localObservable X Γ A)
      (fun x hx C ↦ by
        have hc := (hSites x hx C).map (localObservable X Γ)
        simpa only [localObservable_localInclusion] using hc) B
    simpa only [localObservable_localInclusion] using hAll.eq

end SingletonGeneration

section FiniteInverseLocality

variable {V : Type*} [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]

/-- Forward commutation with every outside one-site algebra implies exact
finite support of the inverse image. This is commutator reflection through
the actual finite automorphism, followed by the finite relative commutant.
Source context: arXiv:1703.09188, Appendix, lines 2292–2306. -/
theorem inverse_mem_range_localInclusion_of_forward_commute
    {K Γ : Finset V} (hK : K ⊆ Γ)
    (e : LocalAlgebra X Γ ≃⋆ₐ[ℂ] LocalAlgebra X Γ) (B : LocalAlgebra X Γ)
    (hForward : ∀ (x : V) (hx : x ∈ Γ \ K) (C : LocalAlgebra X {x}),
      Commute B (e (localInclusion
        (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hx).1) C))) :
    e.symm B ∈ Set.range (localInclusion (X := X) hK) := by
  apply (mem_range_localInclusion_iff_commute_outside_singletons hK (e.symm B)).mpr
  intro x hx C
  simpa only [StarAlgEquiv.symm_apply_apply] using (hForward x hx C).map e.symm

/-- Forward support disjointness derives the inverse support bound in the
actual finite algebra. Only the forward images of outside single-site
observables are used. No inverse-locality or inverse-compatibility premise
is supplied. Source context: arXiv:1703.09188, Appendix, lines 2292–2306. -/
theorem inverse_mem_range_localInclusion_of_forward_support
    {J K Γ : Finset V} (hJ : J ⊆ Γ) (hK : K ⊆ Γ)
    (e : LocalAlgebra X Γ ≃⋆ₐ[ℂ] LocalAlgebra X Γ) (B : LocalAlgebra X J)
    (hForward : ∀ (x : V) (hx : x ∈ Γ \ K) (C : LocalAlgebra X {x}),
      ∃ (Δ : Finset V) (hΔ : Δ ⊆ Γ), Disjoint Δ J ∧
        e (localInclusion
          (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hx).1) C) ∈
            Set.range (localInclusion (X := X) hΔ)) :
    e.symm (localInclusion hJ B) ∈ Set.range (localInclusion (X := X) hK) := by
  apply inverse_mem_range_localInclusion_of_forward_commute hK e
    (localInclusion hJ B)
  intro x hx C
  obtain ⟨Δ, hΔ, hDisjoint, A, hA⟩ := hForward x hx C
  rw [← hA]
  rw [commute_iff_eq]
  apply localObservable_injective X Γ
  rw [map_mul, map_mul, localObservable_localInclusion, localObservable_localInclusion]
  exact (localObservable_commute_of_disjoint hDisjoint A B).symm.eq

end FiniteInverseLocality

/-! ### Quasi-local outside commutants, scalar center, and support intersection -/

section QuasiLocalCommutant

variable {V : Type*} [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]

omit [∀ v, Nonempty (X v)] in
private lemma reindex_one_kronecker_eq_localInclusion_sdiff {Λ Δ : Finset V} (h : Λ ⊆ Δ)
    (B : LocalAlgebra X (Δ \ Λ)) :
    CStarMatrix.ofMatrix (Matrix.reindex (splitConfigEquiv h).symm (splitConfigEquiv h).symm
      ((1 : Matrix (ManyBody.RegionConfig X Λ) (ManyBody.RegionConfig X Λ) ℂ) ⊗ₖ
        CStarMatrix.ofMatrix.symm B)) =
      localInclusion (X := X) (Finset.sdiff_subset : Δ \ Λ ⊆ Δ) B := by
  apply CStarMatrix.ext
  intro x y
  change (if (splitConfigEquiv h x).1 = (splitConfigEquiv h y).1 then 1 else 0) *
      CStarMatrix.ofMatrix.symm B (splitConfigEquiv h x).2 (splitConfigEquiv h y).2 =
    CStarMatrix.ofMatrix.symm (localInclusion (Finset.sdiff_subset : Δ \ Λ ⊆ Δ) B) x y
  rw [localInclusion_apply_split, mul_comm]
  have hrx : restrictConfig (Finset.sdiff_subset : Δ \ Λ ⊆ Δ) x = (splitConfigEquiv h x).2 := rfl
  have hry : restrictConfig (Finset.sdiff_subset : Δ \ Λ ⊆ Δ) y = (splitConfigEquiv h y).2 := rfl
  rw [hrx, hry]
  have hp : (splitConfigEquiv h x).1 = (splitConfigEquiv h y).1 ↔
      (splitConfigEquiv (Finset.sdiff_subset : Δ \ Λ ⊆ Δ) x).2 =
        (splitConfigEquiv (Finset.sdiff_subset : Δ \ Λ ⊆ Δ) y).2 :=
    (splitConfigEquiv_sdiff_snd_eq_iff_restrict (X := X) h x y).symm
  exact congrArg (fun z : ℂ ↦
    CStarMatrix.ofMatrix.symm B (splitConfigEquiv h x).2 (splitConfigEquiv h y).2 * z)
    (if_congr hp rfl rfl)

omit [∀ v, Nonempty (X v)] in
private lemma reindex_kronecker_one_eq_localInclusion {Λ Δ : Finset V} (h : Λ ⊆ Δ)
    (B : LocalAlgebra X Λ) :
    CStarMatrix.ofMatrix (Matrix.reindex (splitConfigEquiv h).symm (splitConfigEquiv h).symm
      (CStarMatrix.ofMatrix.symm B ⊗ₖ
        (1 : Matrix (ManyBody.RegionConfig X (Δ \ Λ)) (ManyBody.RegionConfig X (Δ \ Λ)) ℂ))) =
      localInclusion (X := X) h B := by
  apply CStarMatrix.ext
  intro x y
  change CStarMatrix.ofMatrix.symm B (restrictConfig h x) (restrictConfig h y) *
      (1 : Matrix (ManyBody.RegionConfig X (Δ \ Λ)) (ManyBody.RegionConfig X (Δ \ Λ)) ℂ)
        (splitConfigEquiv h x).2 (splitConfigEquiv h y).2 = _
  rw [Matrix.one_apply]
  exact (localInclusion_apply_split h B x y).symm

/-- A quasi-local observable has exact support in `Λ` if and only if it commutes with every
observable supported in a finite region disjoint from `Λ`. -/
theorem quasiLocalSupportedIn_iff_commute_disjoint (x : QuasiLocalAlgebra X) (Λ : Finset V) :
    QuasiLocalSupportedIn x Λ ↔
      ∀ Γ, Disjoint Γ Λ → ∀ y, QuasiLocalSupportedIn y Γ → Commute x y := by
  constructor
  · intro hx Γ hΓΛ y hy
    exact hx.commute_of_disjoint hy hΓΛ.symm
  · intro hout
    change x ∈ Set.range (quasiLocalObservable X Λ)
    have hclosed : IsClosed (Set.range (quasiLocalObservable X Λ)) :=
      (quasiLocalObservable_isometry X Λ).isClosedEmbedding.isClosed_range
    rw [← hclosed.closure_eq]
    apply Metric.mem_closure_iff.2
    intro ε hε
    obtain ⟨z, hz, hxz⟩ := (dense_iUnion_range_quasiLocalObservable X).exists_dist_lt x hε
    simp only [Set.mem_iUnion] at hz
    obtain ⟨Γ, A, rfl⟩ := hz
    let Δ := Γ ∪ Λ
    have hΓΔ : Γ ⊆ Δ := Finset.subset_union_left
    have hΛΔ : Λ ⊆ Δ := Finset.subset_union_right
    let M : LocalAlgebra X Δ := localInclusion hΓΔ A
    let S := ManyBody.RegionConfig X Λ
    let C := ManyBody.RegionConfig X (Δ \ Λ)
    let dC := Fintype.card C
    let : NeZero dC := ⟨Fintype.card_ne_zero⟩
    let eC : C ≃ ZMod dC := (Fintype.equivFin C).trans (ZMod.finEquiv dC).toEquiv
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / dC)
    have hζ : IsPrimitiveRoot ζ dC := Complex.isPrimitiveRoot_exp dC (NeZero.ne dC)
    let e : ManyBody.RegionConfig X Δ ≃ S × C := splitConfigEquiv hΛΔ
    let Msplit : Matrix (S × C) (S × C) ℂ :=
      Matrix.reindex e e (CStarMatrix.ofMatrix.symm M)
    let Tsplit : Matrix (S × C) (S × C) ℂ := Matrix.complementaryWeylTwirl eC ζ Msplit
    let T : LocalAlgebra X Δ := CStarMatrix.ofMatrix (Matrix.reindex e.symm e.symm Tsplit)
    let B : LocalAlgebra X Λ := CStarMatrix.ofMatrix ((dC : ℂ)⁻¹ • Matrix.partialTraceRight Msplit)
    have hT : T = localInclusion hΛΔ B := by
      dsimp only [T, Tsplit, B]
      rw [Matrix.complementaryWeylTwirl_eq_smul_partialTraceRight_kronecker_one eC hζ]
      exact reindex_kronecker_one_eq_localInclusion hΛΔ _
    refine ⟨quasiLocalObservable X Λ B, ⟨B, rfl⟩, ?_⟩
    rw [← quasiLocalObservable_localInclusion X hΛΔ B, ← hT]
    let W (a b : ZMod dC) : LocalAlgebra X (Δ \ Λ) :=
      CStarMatrix.ofMatrixStarAlgEquiv (Matrix.reindexedWeyl eC ζ a b)
    let U (a b : ZMod dC) : LocalAlgebra X Δ :=
      CStarMatrix.ofMatrix (Matrix.reindex e.symm e.symm
        ((1 : Matrix S S ℂ) ⊗ₖ Matrix.reindexedWeyl eC ζ a b))
    have hUlocal (a b : ZMod dC) :
        U a b = localInclusion (Finset.sdiff_subset : Δ \ Λ ⊆ Δ) (W a b) :=
      reindex_one_kronecker_eq_localInclusion_sdiff hΛΔ (W a b)
    have hWunitary (a b : ZMod dC) : W a b ∈ unitary (LocalAlgebra X (Δ \ Λ)) := by
      have hM := Unitary.mem_iff.mp
        (Matrix.reindex_mem_unitaryGroup eC.symm _ (Matrix.weyl_mem_unitary hζ a b))
      rw [Unitary.mem_iff]
      refine ⟨?_, ?_⟩
      · rw [← map_star, ← map_mul]
        exact (congrArg CStarMatrix.ofMatrixStarAlgEquiv hM.1).trans (map_one _)
      · rw [← map_star, ← map_mul]
        exact (congrArg CStarMatrix.ofMatrixStarAlgEquiv hM.2).trans (map_one _)
    have hUunitary (a b : ZMod dC) :
        quasiLocalObservable X Δ (U a b) ∈ unitary (QuasiLocalAlgebra X) := by
      have hWu := hWunitary a b
      rw [Unitary.mem_iff] at hWu ⊢
      rw [hUlocal, quasiLocalObservable_localInclusion X (Finset.sdiff_subset : Δ \ Λ ⊆ Δ)]
      exact ⟨by rw [← map_star, ← map_mul, hWu.1, map_one],
        by rw [← map_star, ← map_mul, hWu.2, map_one]⟩
    have hUfix (a b : ZMod dC) :
        quasiLocalObservable X Δ (U a b) * x * star (quasiLocalObservable X Δ (U a b)) = x := by
      have hcomm := hout (Δ \ Λ) Finset.sdiff_disjoint
        (quasiLocalObservable X (Δ \ Λ) (W a b))
        (QuasiLocalSupportedIn.quasiLocalObservable (W a b))
      rw [hUlocal, quasiLocalObservable_localInclusion X (Finset.sdiff_subset : Δ \ Λ ⊆ Δ)]
      have hunit := hUunitary a b
      rw [hUlocal, quasiLocalObservable_localInclusion X
        (Finset.sdiff_subset : Δ \ Λ ⊆ Δ)] at hunit
      rw [hcomm.eq.symm, mul_assoc, (Unitary.mem_iff.mp hunit).2, mul_one]
    have hUnorm (a b : ZMod dC) : ‖quasiLocalObservable X Δ (U a b)‖ = 1 := by
      rw [norm_quasiLocalObservable, hUlocal, localInclusion_norm]
      exact CStarRing.norm_of_mem_unitary (hWunitary a b)
    have hterm (a b : ZMod dC) :
        ‖quasiLocalObservable X Δ (U a b * M * star (U a b)) - x‖ ≤
          ‖quasiLocalObservable X Δ M - x‖ := by
      have heq : quasiLocalObservable X Δ (U a b * M * star (U a b)) - x =
          quasiLocalObservable X Δ (U a b) * (quasiLocalObservable X Δ M - x) *
            star (quasiLocalObservable X Δ (U a b)) := by
        rw [map_mul, map_mul, map_star, mul_sub, sub_mul, hUfix]
      rw [heq]
      calc
        _ ≤ ‖quasiLocalObservable X Δ (U a b)‖ * ‖quasiLocalObservable X Δ M - x‖ *
              ‖star (quasiLocalObservable X Δ (U a b))‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ = _ := by rw [hUnorm, norm_star, hUnorm, one_mul, mul_one]
    have havg : quasiLocalObservable X Δ T - x =
        ((dC : ℂ) ^ 2)⁻¹ • ∑ a : ZMod dC, ∑ b : ZMod dC,
          (quasiLocalObservable X Δ (U a b * M * star (U a b)) - x) := by
      dsimp only [T, Tsplit, Matrix.complementaryWeylTwirl, Msplit]
      let K (a b : ZMod dC) : Matrix (S × C) (S × C) ℂ :=
        (1 : Matrix S S ℂ) ⊗ₖ Matrix.reindexedWeyl eC ζ a b
      have hreindex (a b : ZMod dC) :
          CStarMatrix.ofMatrixStarAlgEquiv ((Matrix.reindexAlgEquiv ℂ ℂ e.symm)
              (K a b * Matrix.reindex e e (CStarMatrix.ofMatrix.symm M) * (K a b)ᴴ)) =
            U a b * M * star (U a b) := by
        apply CStarMatrix.ofMatrix.injective
        change (Matrix.reindexAlgEquiv ℂ ℂ e.symm)
              (K a b * Matrix.reindex e e (CStarMatrix.ofMatrix.symm M) * (K a b)ᴴ) =
            Matrix.reindex e.symm e.symm (K a b) * CStarMatrix.ofMatrix.symm M *
              (Matrix.reindex e.symm e.symm (K a b))ᴴ
        rw [map_mul, map_mul]
        change Matrix.reindex e.symm e.symm (K a b) *
              Matrix.reindex e.symm e.symm (Matrix.reindex e e (CStarMatrix.ofMatrix.symm M)) *
              Matrix.reindex e.symm e.symm (K a b)ᴴ = _
        have hinv :
            Matrix.reindex e.symm e.symm (Matrix.reindex e e (CStarMatrix.ofMatrix.symm M)) =
              CStarMatrix.ofMatrix.symm M :=
          (Matrix.reindex e e).symm_apply_apply (CStarMatrix.ofMatrix.symm M)
        rw [hinv]
        congr 1
      have hlocalavg :
          CStarMatrix.ofMatrix (Matrix.reindex e.symm e.symm
            (((dC : ℂ) ^ 2)⁻¹ • ∑ a : ZMod dC, ∑ b : ZMod dC,
              K a b * Matrix.reindex e e (CStarMatrix.ofMatrix.symm M) * (K a b)ᴴ)) =
            ((dC : ℂ) ^ 2)⁻¹ • ∑ a : ZMod dC, ∑ b : ZMod dC, (U a b * M * star (U a b)) := by
        change CStarMatrix.ofMatrixStarAlgEquiv ((Matrix.reindexAlgEquiv ℂ ℂ e.symm)
            (((dC : ℂ) ^ 2)⁻¹ • ∑ a : ZMod dC, ∑ b : ZMod dC,
              K a b * Matrix.reindex e e (CStarMatrix.ofMatrix.symm M) * (K a b)ᴴ)) = _
        simp only [map_smul, map_sum]
        simp_rw [hreindex]
      rw [hlocalavg, map_smul]
      simp only [map_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ZMod.card, smul_sub]
      rw [← Nat.cast_smul_eq_nsmul ℂ dC, ← Nat.cast_smul_eq_nsmul ℂ dC, smul_smul, smul_smul]
      have hdC : (dC : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne dC
      congr 1
      field_simp
      simp
    have hdist : dist x (quasiLocalObservable X Δ T) ≤ dist x (quasiLocalObservable X Δ M) := by
      rw [dist_comm, dist_eq_norm, dist_eq_norm, havg, norm_smul]
      calc
        _ ≤ ‖((dC : ℂ) ^ 2)⁻¹‖ *
            ∑ _a : ZMod dC, ∑ _b : ZMod dC, ‖quasiLocalObservable X Δ M - x‖ := by
          gcongr
          exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun a _ ↦
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun b _ ↦ hterm a b
        _ = _ := by
          simp only [norm_inv, norm_pow, Complex.norm_natCast, Finset.sum_const,
            Finset.card_univ, ZMod.card, nsmul_eq_mul]
          have hdC : (dC : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne dC
          field_simp
          exact norm_sub_rev _ _
    exact hdist.trans_lt (by rw [quasiLocalObservable_localInclusion X hΓΔ A]; exact hxz)

/-- A quasi-local observable commuting with every embedded finite-region observable is a unique
complex scalar multiple of the identity. -/
theorem existsUnique_eq_smul_one_of_commute_quasiLocalObservable (z : QuasiLocalAlgebra X)
    (hz : ∀ (Γ : Finset V) (A : LocalAlgebra X Γ), Commute z (quasiLocalObservable X Γ A)) :
    ∃! c : ℂ, z = c • 1 := by
  have hz_empty : QuasiLocalSupportedIn z ∅ := by
    rw [quasiLocalSupportedIn_iff_commute_disjoint]
    rintro Γ _ _ ⟨A, rfl⟩
    exact hz Γ A
  obtain ⟨A, hA⟩ := QuasiLocalSupportedIn.iff_exists.mp hz_empty
  have : Unique (ManyBody.RegionConfig X ∅) := by
    change Unique ((v : {v // v ∈ (∅ : Finset V)}) → X v.val)
    infer_instance
  let c : ℂ := CStarMatrix.ofMatrix.symm A default default
  have hAc : A = c • (1 : LocalAlgebra X ∅) := by
    apply CStarMatrix.ext
    intro i j
    rw [Subsingleton.elim i default, Subsingleton.elim j default]
    simp [c]
  refine ⟨c, by rw [← hA, hAc, map_smul, map_one], fun c' hc' ↦ ?_⟩
  have hlocal : c' • (1 : LocalAlgebra X ∅) = c • (1 : LocalAlgebra X ∅) :=
    quasiLocalObservable_injective X ∅ <| by
      rw [map_smul, map_one, map_smul, map_one, ← hc', ← hA, hAc, map_smul, map_one]
  simpa using congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm hlocal) default) default

/-- Every central observable of `QuasiLocalAlgebra X` is a unique complex scalar multiple of `1`. -/
theorem existsUnique_eq_smul_one_of_commute (z : QuasiLocalAlgebra X)
    (hz : ∀ a : QuasiLocalAlgebra X, Commute z a) :
    ∃! c : ℂ, z = c • (1 : QuasiLocalAlgebra X) :=
  existsUnique_eq_smul_one_of_commute_quasiLocalObservable z fun Γ A ↦
    hz (quasiLocalObservable X Γ A)

/-- The quasi-local C⋆-algebra `QuasiLocalAlgebra X` is central over `ℂ`. -/
instance instIsCentralQuasiLocalAlgebra (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] :
    Algebra.IsCentral ℂ (QuasiLocalAlgebra X) where
  out z hz := by
    rw [Algebra.mem_bot]
    obtain ⟨c, hc, _⟩ := existsUnique_eq_smul_one_of_commute z fun a ↦
      (Subalgebra.mem_center_iff.mp hz a).symm
    exact ⟨c, by simpa only [Algebra.algebraMap_eq_smul_one] using hc.symm⟩

/-- The center of `QuasiLocalAlgebra X` is its scalar subalgebra. -/
@[simp]
theorem quasiLocalAlgebra_center_eq_bot (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] :
    Subalgebra.center ℂ (QuasiLocalAlgebra X) = ⊥ :=
  Algebra.IsCentral.center_eq_bot ℂ (QuasiLocalAlgebra X)

/-- Finite support in `QuasiLocalAlgebra X` is preserved under intersection of regions. -/
theorem QuasiLocalSupportedIn.inter {x : QuasiLocalAlgebra X} {Λ Γ : Finset V}
    (hΛ : QuasiLocalSupportedIn x Λ) (hΓ : QuasiLocalSupportedIn x Γ) :
    QuasiLocalSupportedIn x (Λ ∩ Γ) := by
  rw [quasiLocalSupportedIn_iff_commute_disjoint]
  intro Δ hΔ y hy
  obtain ⟨B, rfl⟩ := hy
  change Commute x (algebraicToQuasiLocal X (localObservable X Δ B))
  apply commute_map_localObservable_of_singletons (algebraicToQuasiLocal X) Δ x ?_ B
  intro v hv C
  have hout : v ∉ Λ ∨ v ∉ Γ := by
    by_contra h
    push Not at h
    exact Finset.disjoint_left.mp hΔ hv (Finset.mem_inter.mpr h)
  rcases hout with hvΛ | hvΓ
  · exact (quasiLocalSupportedIn_iff_commute_disjoint x Λ).mp hΛ {v} (by simpa using hvΛ)
      (SpinSystem.quasiLocalObservable X {v} C) ⟨C, rfl⟩
  · exact (quasiLocalSupportedIn_iff_commute_disjoint x Γ).mp hΓ {v} (by simpa using hvΓ)
      (SpinSystem.quasiLocalObservable X {v} C) ⟨C, rfl⟩

end QuasiLocalCommutant

end SpinSystem
