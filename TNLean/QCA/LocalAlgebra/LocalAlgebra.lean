/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Lean.Elab.Tactic.Omega
import TNLean.QCA.LocalAlgebra.SiteLocalAlgebra

/-!
# Finite-region observable algebras for one-dimensional spin chains

For a finite region \(\Lambda \subset \mathbb Z\) and on-site alphabet \(\alpha\), this file
specializes the unified `SpinSystem` local observable C⋆-algebra layer (`V = ℤ`,
`X = fun _ ↦ α`) to the one-dimensional homogeneous spin chain.

## Main definitions

* `SpinChain.Config` — spin configurations on a finite region.
* `SpinChain.LocalAlgebra` — the operator-norm C⋆-matrix algebra of local observables.
* `SpinChain.localInclusion` — the identity-tensor inclusion for nested finite regions.
* `SpinChain.consecutivePairConfigEquiv` — ordered physical coordinates of consecutive pairs.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2285--2300.
* Schumacher--Werner, quant-ph/0405174, Definition 1.
-/

section LocalAlgebra

open scoped ComplexOrder

namespace SpinChain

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

@[simp]
lemma restrict_refl {α : Type*} {Λ : Finset ℤ} (x : Config α Λ) : restrict (by rfl) x = x :=
  rfl

lemma restrict_trans {α : Type*} {Λ Γ Δ : Finset ℤ} (hΛΓ : Λ ⊆ Γ) (hΓΔ : Γ ⊆ Δ)
    (x : Config α Δ) : restrict hΛΓ (restrict hΓΔ x) = restrict (hΛΓ.trans hΓΔ) x :=
  rfl

/-- Split a configuration on \(\Gamma\) into its restrictions to \(\Lambda\) and
\(\Gamma \setminus \Lambda\). Source: arXiv:1703.09188, Appendix, lines 2285--2292. -/
abbrev splitEquiv {α : Type*} {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) :
    Config α Γ ≃ Config α Λ × Config α (Γ \ Λ) :=
  SpinSystem.splitConfigEquiv (X := fun _ : ℤ ↦ α) h

@[simp]
lemma restrict_splitEquiv_symm {α : Type*} {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ)
    (p : Config α Λ × Config α (Γ \ Λ)) :
    restrict h ((splitEquiv h).symm p) = p.1 :=
  SpinSystem.restrictConfig_splitConfigEquiv_symm (X := fun _ : ℤ ↦ α) h p

@[simp]
lemma restrict_sdiff_splitEquiv_symm {α : Type*} {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ)
    (p : Config α Λ × Config α (Γ \ Λ)) :
    restrict (Finset.sdiff_subset : Γ \ Λ ⊆ Γ) ((splitEquiv h).symm p) = p.2 :=
  SpinSystem.restrictConfig_sdiff_splitConfigEquiv_symm (X := fun _ : ℤ ↦ α) h p

lemma splitEquiv_snd_eq_iff_restrict_sdiff {α : Type*} {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ)
    (x y : Config α Γ) :
    (splitEquiv h x).2 = (splitEquiv h y).2 ↔
      restrict (Finset.sdiff_subset : Γ \ Λ ⊆ Γ) x =
        restrict (Finset.sdiff_subset : Γ \ Λ ⊆ Γ) y :=
  SpinSystem.splitConfigEquiv_snd_eq_iff_restrict_sdiff (X := fun _ : ℤ ↦ α) h x y

lemma splitEquiv_sdiff_snd_eq_iff_restrict {α : Type*} {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ)
    (x y : Config α Γ) :
    (splitEquiv (Finset.sdiff_subset : Γ \ Λ ⊆ Γ) x).2 =
        (splitEquiv (Finset.sdiff_subset : Γ \ Λ ⊆ Γ) y).2 ↔
      restrict h x = restrict h y :=
  SpinSystem.splitConfigEquiv_sdiff_snd_eq_iff_restrict (X := fun _ : ℤ ↦ α) h x y

end Config

section Inclusion

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The canonical inclusion of local observables for \(\Lambda \subseteq \Gamma\).
Source: arXiv:1703.09188, Appendix, lines 2285--2292. -/
noncomputable abbrev localInclusion {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) :
    LocalAlgebra α Λ →⋆ₐ[ℂ] LocalAlgebra α Γ :=
  SpinSystem.localInclusion (X := fun _ : ℤ ↦ α) h

@[simp]
lemma localInclusion_apply {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) (A : LocalAlgebra α Λ)
    (x y : Config α Γ) :
    localInclusion h A x y =
      A (Config.restrict h x) (Config.restrict h y) *
        if (Config.splitEquiv h x).2 = (Config.splitEquiv h y).2 then 1 else 0 :=
  SpinSystem.localInclusion_apply_split (X := fun _ : ℤ ↦ α) h A x y

/-- The local identity-tensor inclusion is injective.
Source: arXiv:1703.09188, Appendix, lines 2285--2292. -/
lemma localInclusion_injective [Nonempty α] {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) :
    Function.Injective (localInclusion (α := α) h) :=
  SpinSystem.localInclusion_injective (X := fun _ : ℤ ↦ α) h

/-- The local identity-tensor inclusion preserves the C⋆ operator norm.
Source: arXiv:1703.09188, Appendix, lines 2285--2300. -/
lemma localInclusion_norm [Nonempty α] {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ)
    (A : LocalAlgebra α Λ) :
    ‖localInclusion h A‖ = ‖A‖ :=
  SpinSystem.localInclusion_norm (X := fun _ : ℤ ↦ α) h A

/-- The local identity-tensor inclusion is an operator-norm isometry.
Source: arXiv:1703.09188, Appendix, lines 2285--2300. -/
lemma localInclusion_isometry [Nonempty α] {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) :
    Isometry (localInclusion (α := α) h) :=
  SpinSystem.localInclusion_isometry (X := fun _ : ℤ ↦ α) h

/-- Inclusion of a finite region into itself is the identity map.
Source: arXiv:1703.09188, Appendix, lines 2285--2292. -/
@[simp]
lemma localInclusion_refl (Λ : Finset ℤ) :
    localInclusion (α := α) (show Λ ⊆ Λ from by rfl) =
      StarAlgHom.id ℂ (LocalAlgebra α Λ) :=
  SpinSystem.localInclusion_refl (X := fun _ : ℤ ↦ α) Λ

/-- Canonical local inclusions compose for nested finite regions.
Source: arXiv:1703.09188, Appendix, lines 2285--2292. -/
lemma localInclusion_trans {Λ Γ Δ : Finset ℤ} (hΛΓ : Λ ⊆ Γ) (hΓΔ : Γ ⊆ Δ) :
    (localInclusion (α := α) hΓΔ).comp (localInclusion hΛΓ) =
      localInclusion (hΛΓ.trans hΓΔ) :=
  SpinSystem.localInclusion_trans (X := fun _ : ℤ ↦ α) hΛΓ hΓΔ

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
