/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Lean.Elab.Tactic.Omega
public import TNLean.QCA.LocalAlgebra.SiteLocalAlgebra

/-!
# Finite-region observable algebras for one-dimensional spin chains

For a finite region \(\Lambda \subset \mathbb Z\) and on-site alphabet \(\alpha\), this file
names the local observable C⋆-algebras of `SpinSystem` for `V = ℤ` and
`X = fun _ ↦ α`, the one-dimensional homogeneous spin chain. The general lemmas apply to them.

## Main definitions

* `SpinChain.Config` — spin configurations on a finite region.
* `SpinChain.LocalAlgebra` — the operator-norm C⋆-matrix algebra of local observables.
* `SpinSystem.localInclusion` — the identity-tensor inclusion for nested finite regions.
* `SpinChain.consecutivePairConfigEquiv` — ordered physical coordinates of consecutive pairs.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2285--2300.
* Schumacher--Werner, quant-ph/0405174, Definition 1.
-/

@[expose] public section

section LocalAlgebra

open scoped ComplexOrder

namespace SpinChain

open SpinSystem

/-- Configurations of spins with on-site alphabet `α` on the finite region \(\Lambda\): reducibly
equal to `ManyBody.RegionConfig (fun _ : ℤ ↦ α) Λ`, written as a nondependent function type so
rewriting a site under a configuration needs no dependent motive.

Source: arXiv:1703.09188, Appendix, lines 2285--2292. -/
abbrev Config (α : Type*) (Λ : Finset ℤ) := Λ → α

/-- The local observable C⋆-algebra on a finite region \(\Lambda\).

Source: arXiv:1703.09188, Appendix, lines 2285--2292. -/
abbrev LocalAlgebra (α : Type*) (Λ : Finset ℤ) :=
  SpinSystem.LocalAlgebra (fun _ : ℤ ↦ α) Λ

/-- A finite region has one independent physical coordinate per site, so its configuration
cardinality is the corresponding power of the on-site size. Source: GNVW, arXiv:0910.3675v2,
finite cell products in lines 1251--1258. -/
theorem card_config (α : Type*) [Fintype α] (Λ : Finset ℤ) :
    Fintype.card (Config α Λ) = (Fintype.card α) ^ Λ.card := by
  simp

namespace Config

/-- Restrict a configuration to a smaller region. -/
abbrev restrict {α : Type*} {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) (x : Config α Γ) : Config α Λ :=
  SpinSystem.restrictConfig (X := fun _ : ℤ ↦ α) h x

/-- Split a configuration on \(\Gamma\) into its restrictions to \(\Lambda\) and
\(\Gamma \setminus \Lambda\). Source: arXiv:1703.09188, Appendix, lines 2285--2292. -/
abbrev splitEquiv {α : Type*} {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) :
    Config α Γ ≃ Config α Λ × Config α (Γ \ Λ) :=
  SpinSystem.splitConfigEquiv (X := fun _ : ℤ ↦ α) h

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

end Config

section Inclusion

variable {α : Type*} [Fintype α] [DecidableEq α]

@[simp]
lemma localInclusion_apply {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) (A : LocalAlgebra α Λ)
    (x y : Config α Γ) :
    localInclusion h A x y =
      A (Config.restrict h x) (Config.restrict h y) *
        if (Config.splitEquiv h x).2 = (Config.splitEquiv h y).2 then 1 else 0 :=
  SpinSystem.localInclusion_apply_split (X := fun _ : ℤ ↦ α) h A x y

end Inclusion

end SpinChain

end LocalAlgebra

section ConsecutivePairCoordinates

/-!
## Ordered physical coordinates of consecutive pairs

The two physical coordinates occur in increasing site order. This is the common finite-coordinate
identification for the two-cell matrix algebras in GNVW, arXiv:0910.3675v2, RR2x, lines 1251--1266,
and the physical input/output spaces of Schumacher--Werner bruleU/bruleV, quant-ph/0405174,
lines 980--1001.
-/

namespace SpinChain

open SpinSystem

/-- The ordered coordinates at sites `a` and `a + 1` identify the physical pair with two one-site
coordinate spaces, in that order. Source: GNVW RR2x, lines 1251--1266; Schumacher--Werner
bruleU/bruleV. -/
def consecutivePairConfigEquiv (α : Type*) (a : ℤ) :
    (α × α) ≃ Config α ({a, a + 1} : Finset ℤ) where
  toFun c x := if x.val = a then c.1 else c.2
  invFun f := (f ⟨a, by simp⟩, f ⟨a + 1, by simp⟩)
  left_inv c := by
    apply Prod.ext
    · exact ite_eq_left rfl
    · exact ite_eq_right (by omega : a + 1 ≠ a)
  right_inv f := by
    funext x
    rcases x with ⟨x, hx⟩
    have hx' : x = a ∨ x = a + 1 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
    rcases hx' with rfl | rfl
    · exact ite_eq_left rfl
    · exact ite_eq_right (by omega : a + 1 ≠ a)

end SpinChain

end ConsecutivePairCoordinates
