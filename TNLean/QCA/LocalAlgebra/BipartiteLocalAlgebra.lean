/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.QCA.LocalAlgebra.LocalAlgebra

/-!
# Bipartite coordinates for finite-region observable algebras

Specializes `ManyBody.regionUnionEquiv` and `SpinSystem.bipartiteLocalAlgebraEquiv` to the
one-dimensional homogeneous spin chain `SpinChain`.

## Main definitions

* `SpinChain.Config.disjointUnionEquiv` — configurations on a disjoint union as pairs.
* `SpinChain.bipartiteLocalAlgebraEquiv` — the associated matrix star-algebra equivalence.
* `SpinChain.StarSubalgebra.bipartiteReindex` — a local star-subalgebra in bipartite coordinates.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2292--2298.
* Schumacher--Werner, quant-ph/0405174, lines 270--293 and Definition 1.
* Gross--Nesme--Vogts--Werner, arXiv:0910.3675v2, lines 1249--1266.
-/

open scoped Kronecker

namespace SpinChain

namespace Config

/-- Splitting configurations on a union of disjoint regions into the two restrictions.
Source context: GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1249--1266. -/
abbrev disjointUnionEquiv {α : Type*} {Λ Γ : Finset ℤ} (hΛΓ : Disjoint Λ Γ) :
    Config α (Λ ∪ Γ) ≃ Config α Λ × Config α Γ :=
  ManyBody.regionUnionEquiv (β := fun _ : ℤ ↦ α) hΛΓ

@[simp]
lemma disjointUnionEquiv_apply_fst {α : Type*} {Λ Γ : Finset ℤ} (hΛΓ : Disjoint Λ Γ)
    (x : Config α (Λ ∪ Γ)) :
    (disjointUnionEquiv hΛΓ x).1 = restrict Finset.subset_union_left x :=
  rfl

@[simp]
lemma disjointUnionEquiv_apply_snd {α : Type*} {Λ Γ : Finset ℤ} (hΛΓ : Disjoint Λ Γ)
    (x : Config α (Λ ∪ Γ)) :
    (disjointUnionEquiv hΛΓ x).2 = restrict Finset.subset_union_right x :=
  rfl

@[simp]
lemma restrict_disjointUnionEquiv_symm_left {α : Type*} {Λ Γ : Finset ℤ}
    (hΛΓ : Disjoint Λ Γ) (x : Config α Λ × Config α Γ) :
    restrict Finset.subset_union_left ((disjointUnionEquiv hΛΓ).symm x) = x.1 := by
  simpa only [disjointUnionEquiv_apply_fst] using
    congrArg Prod.fst ((disjointUnionEquiv hΛΓ).apply_symm_apply x)

@[simp]
lemma restrict_disjointUnionEquiv_symm_right {α : Type*} {Λ Γ : Finset ℤ}
    (hΛΓ : Disjoint Λ Γ) (x : Config α Λ × Config α Γ) :
    restrict Finset.subset_union_right ((disjointUnionEquiv hΛΓ).symm x) = x.2 := by
  simpa only [disjointUnionEquiv_apply_snd] using
    congrArg Prod.snd ((disjointUnionEquiv hΛΓ).apply_symm_apply x)

lemma splitEquiv_snd_eq_iff_restrict_right {α : Type*} {Λ Γ : Finset ℤ}
    (hΛΓ : Disjoint Λ Γ) (x y : Config α (Λ ∪ Γ)) :
    (splitEquiv Finset.subset_union_left x).2 =
        (splitEquiv Finset.subset_union_left y).2 ↔
      restrict Finset.subset_union_right x = restrict Finset.subset_union_right y :=
  SpinSystem.splitConfigEquiv_snd_eq_iff_restrict_right (X := fun _ : ℤ ↦ α) hΛΓ x y

lemma splitEquiv_snd_eq_iff_restrict_left {α : Type*} {Λ Γ : Finset ℤ}
    (hΛΓ : Disjoint Λ Γ) (x y : Config α (Λ ∪ Γ)) :
    (splitEquiv Finset.subset_union_right x).2 =
        (splitEquiv Finset.subset_union_right y).2 ↔
      restrict Finset.subset_union_left x = restrict Finset.subset_union_left y :=
  SpinSystem.splitConfigEquiv_snd_eq_iff_restrict_left (X := fun _ : ℤ ↦ α) hΛΓ x y

end Config

variable {α : Type*} [Fintype α] [DecidableEq α] {Λ Γ : Finset ℤ}

/-- Bipartite matrix coordinates for the observable algebra on a disjoint union.
Source context: GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1249--1266. -/
noncomputable abbrev bipartiteLocalAlgebraEquiv (hΛΓ : Disjoint Λ Γ) :
    LocalAlgebra α (Λ ∪ Γ) ≃⋆ₐ[ℂ]
      Matrix (Config α Λ × Config α Γ) (Config α Λ × Config α Γ) ℂ :=
  SpinSystem.bipartiteLocalAlgebraEquiv (X := fun _ : ℤ ↦ α) hΛΓ

omit [DecidableEq α] in
@[simp]
lemma bipartiteLocalAlgebraEquiv_apply (hΛΓ : Disjoint Λ Γ)
    (A : LocalAlgebra α (Λ ∪ Γ)) (x y : Config α Λ × Config α Γ) :
    bipartiteLocalAlgebraEquiv hΛΓ A x y =
      A ((Config.disjointUnionEquiv hΛΓ).symm x)
        ((Config.disjointUnionEquiv hΛΓ).symm y) :=
  rfl

/-- In bipartite coordinates, inclusion from the left region is tensoring on the right by `1`.
Source context: GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1249--1266. -/
theorem bipartiteLocalAlgebraEquiv_localInclusion_left (hΛΓ : Disjoint Λ Γ)
    (A : LocalAlgebra α Λ) :
    bipartiteLocalAlgebraEquiv hΛΓ
        (localInclusion (α := α) Finset.subset_union_left A) =
      Matrix.leftKroneckerEmbed (n := Config α Γ) (CStarMatrix.ofMatrix.symm A) :=
  SpinSystem.bipartiteLocalAlgebraEquiv_localInclusion_left (X := fun _ : ℤ ↦ α) hΛΓ A

/-- In bipartite coordinates, inclusion from the right region is tensoring on the left by `1`.
Source context: GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1249--1266. -/
theorem bipartiteLocalAlgebraEquiv_localInclusion_right (hΛΓ : Disjoint Λ Γ)
    (B : LocalAlgebra α Γ) :
    bipartiteLocalAlgebraEquiv hΛΓ
        (localInclusion (α := α) Finset.subset_union_right B) =
      Matrix.rightKroneckerEmbed (m := Config α Λ) (CStarMatrix.ofMatrix.symm B) :=
  SpinSystem.bipartiteLocalAlgebraEquiv_localInclusion_right (X := fun _ : ℤ ↦ α) hΛΓ B

/-- A finite-region star-subalgebra written in bipartite matrix coordinates of two disjoint
regions. Source context: GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1249--1266. -/
noncomputable def StarSubalgebra.bipartiteReindex (hΛΓ : Disjoint Λ Γ)
    (S : StarSubalgebra ℂ (LocalAlgebra α (Λ ∪ Γ))) :
    StarSubalgebra ℂ
      (Matrix (Config α Λ × Config α Γ) (Config α Λ × Config α Γ) ℂ) :=
  S.map (bipartiteLocalAlgebraEquiv hΛΓ).toStarAlgHom

end SpinChain
