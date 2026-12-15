/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.QCA.LocalAlgebra.BipartiteLocalAlgebra
import TNLean.QCA.Automorphism.FinitePropagation
import TNLean.QCA.Automorphism.TranslationCovariance

/-!
# Finite-region restrictions of finite-propagation automorphisms

If a quasi-local star-automorphism \(\omega\) on a one-dimensional spin system (`X : ℤ → Type*`)
propagates within a finite neighborhood \(\mathcal N\), the inclusion
\(\omega(\mathcal A_\Lambda) \subseteq \mathcal A_{\Lambda+\mathcal N}\) determines a unique
injective star-algebra homomorphism
\(\omega_{\Lambda,\mathcal N} \colon \mathcal A_\Lambda \to \mathcal A_{\Lambda+\mathcal N}\).

These finite-region restrictions commute with enlargement of the source region, and for a
translation-covariant automorphism on a homogeneous spin chain their canonical quasi-local images
commute with every lattice translation.

## Main definitions

* `SpinSystem.PropagatesWithin.localRestriction` — the finite-region restriction of `ω`.
* `SpinSystem.PropagatesWithin.localRestrictionTo` — the restriction into a rewritten target region.
* `SpinSystem.PropagatesWithin.localRestrictionRange` — its range as a star-subalgebra.
* `SpinSystem.PropagatesWithin.bipartiteLocalRestrictionRange` — that range in bipartite
  coordinates when the target is a disjoint union.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2292--2298.
* Schumacher--Werner, quant-ph/0405174, Definition 1 and Lemma `lem:localrule`.
* Gross--Nesme--Vogts--Werner, arXiv:0910.3675v2, lines 589--600 and 1251--1266.
-/

namespace SpinSystem

namespace PropagatesWithin

variable {X : ℤ → Type*} [∀ y, Fintype (X y)] [∀ y, DecidableEq (X y)] [∀ y, Nonempty (X y)]
  {ω : QuasiLocalAlgebra X ≃⋆ₐ[ℂ] QuasiLocalAlgebra X} {𝓝 : Finset ℤ}

/-- The finite-region restriction of an automorphism with propagation neighborhood \(\mathcal N\).

Source context: arXiv:1703.09188, Appendix, line 2298; Schumacher--Werner,
quant-ph/0405174, Definition 1, lines 309--318; GNVW, arXiv:0910.3675v2, lines 589--598. -/
noncomputable def localRestriction (hω : PropagatesWithin ω 𝓝) (Λ : Finset ℤ) :
    LocalAlgebra X Λ →⋆ₐ[ℂ] LocalAlgebra X (SpinChain.regionSumset Λ 𝓝) :=
  (StarAlgEquiv.ofInjective (quasiLocalObservable X (SpinChain.regionSumset Λ 𝓝))
    (quasiLocalObservable_injective X _)).symm.toStarAlgHom.comp
    ((ω.toStarAlgHom.comp (quasiLocalObservable X Λ)).codRestrict
      (quasiLocalObservable X (SpinChain.regionSumset Λ 𝓝)).range
      fun A ↦ hω Λ _ ⟨A, rfl⟩)

/-- The defining equality for the finite-region restriction after the canonical quasi-local
embeddings.

Source context: arXiv:1703.09188, Appendix, line 2298. -/
theorem quasiLocalObservable_localRestriction (hω : PropagatesWithin ω 𝓝)
    (Λ : Finset ℤ) (A : LocalAlgebra X Λ) :
    quasiLocalObservable X (SpinChain.regionSumset Λ 𝓝) (hω.localRestriction Λ A) =
      ω (quasiLocalObservable X Λ A) :=
  congrArg Subtype.val <|
    (StarAlgEquiv.ofInjective (quasiLocalObservable X (SpinChain.regionSumset Λ 𝓝))
      (quasiLocalObservable_injective X _)).apply_symm_apply
      ⟨ω (quasiLocalObservable X Λ A), hω Λ _ ⟨A, rfl⟩⟩

/-- Finite-region restriction into an explicitly rewritten target region, avoiding `Eq.rec`
transports on the codomain algebra. -/
noncomputable def localRestrictionTo (hω : PropagatesWithin ω 𝓝) {Λ T : Finset ℤ}
    (hT : SpinChain.regionSumset Λ 𝓝 = T) : LocalAlgebra X Λ →⋆ₐ[ℂ] LocalAlgebra X T :=
  (StarAlgEquiv.ofInjective (quasiLocalObservable X T)
    (quasiLocalObservable_injective X T)).symm.toStarAlgHom.comp
    ((ω.toStarAlgHom.comp (quasiLocalObservable X Λ)).codRestrict
      (quasiLocalObservable X T).range fun A ↦ hT ▸ hω Λ _ ⟨A, rfl⟩)

/-- The defining quasi-local identity for `localRestrictionTo`. -/
theorem quasiLocalObservable_localRestrictionTo (hω : PropagatesWithin ω 𝓝)
    {Λ T : Finset ℤ} (hT : SpinChain.regionSumset Λ 𝓝 = T) (A : LocalAlgebra X Λ) :
    quasiLocalObservable X T (hω.localRestrictionTo hT A) = ω (quasiLocalObservable X Λ A) :=
  congrArg Subtype.val <|
    (StarAlgEquiv.ofInjective (quasiLocalObservable X T)
      (quasiLocalObservable_injective X T)).apply_symm_apply
      ⟨ω (quasiLocalObservable X Λ A), hT ▸ hω Λ _ ⟨A, rfl⟩⟩

/-- Every finite-region restriction of a star-automorphism is injective. -/
theorem localRestriction_injective (hω : PropagatesWithin ω 𝓝) (Λ : Finset ℤ) :
    Function.Injective (hω.localRestriction Λ) := by
  intro A B hAB
  apply quasiLocalObservable_injective X Λ
  apply ω.injective
  change ω (quasiLocalObservable X Λ A) = ω (quasiLocalObservable X Λ B)
  rw [← hω.quasiLocalObservable_localRestriction Λ A,
    ← hω.quasiLocalObservable_localRestriction Λ B, hAB]

/-- Finite-region restrictions commute with canonical inclusions under enlargement of the source
region. -/
theorem localRestriction_localInclusion (hω : PropagatesWithin ω 𝓝)
    {Λ Γ : Finset ℤ} (hΛΓ : Λ ⊆ Γ) (A : LocalAlgebra X Λ) :
    hω.localRestriction Γ (localInclusion hΛΓ A) =
      localInclusion (SpinChain.regionSumset_mono_left 𝓝 hΛΓ) (hω.localRestriction Λ A) := by
  apply quasiLocalObservable_injective X (SpinChain.regionSumset Γ 𝓝)
  rw [hω.quasiLocalObservable_localRestriction,
    quasiLocalObservable_localInclusion,
    quasiLocalObservable_localInclusion,
    hω.quasiLocalObservable_localRestriction]

/-- The range of a finite-region restriction as a star-subalgebra of
\(\mathcal A_{\Lambda+\mathcal N}\). -/
noncomputable def localRestrictionRange (hω : PropagatesWithin ω 𝓝) (Λ : Finset ℤ) :
    StarSubalgebra ℂ (LocalAlgebra X (SpinChain.regionSumset Λ 𝓝)) :=
  (hω.localRestriction Λ).range

/-- The defining finite-restriction equality after rewriting the target region along an
identity for it. -/
lemma quasiLocalObservable_transport_localRestriction
    {Λ T : Finset ℤ} (hω : PropagatesWithin ω 𝓝)
    (hT : SpinChain.regionSumset Λ 𝓝 = T) (A : LocalAlgebra X Λ) :
    quasiLocalObservable X T (hT ▸ hω.localRestriction Λ A) =
      ω (quasiLocalObservable X Λ A) := by
  subst T
  exact hω.quasiLocalObservable_localRestriction Λ A

/-- Membership in a finite local image whose target region has been rewritten along an identity
for it. -/
lemma mem_transport_localRestrictionRange_iff
    {Λ T : Finset ℤ} (hω : PropagatesWithin ω 𝓝)
    (hT : SpinChain.regionSumset Λ 𝓝 = T) (A : LocalAlgebra X T) :
    A ∈ hT ▸ hω.localRestrictionRange Λ ↔
      ∃ A₀, A = hT ▸ hω.localRestriction Λ A₀ := by
  subst T
  change (∃ A₀, hω.localRestriction Λ A₀ = A) ↔
    ∃ A₀, A = hω.localRestriction Λ A₀
  constructor <;> rintro ⟨A₀, hA₀⟩ <;> exact ⟨A₀, hA₀.symm⟩

/-- The source local algebra is star-algebra equivalent to the range of its finite-region
restriction. -/
noncomputable def localRestrictionRangeEquiv (hω : PropagatesWithin ω 𝓝)
    (Λ : Finset ℤ) :
    LocalAlgebra X Λ ≃⋆ₐ[ℂ] hω.localRestrictionRange Λ :=
  StarAlgEquiv.ofInjective (hω.localRestriction Λ) (hω.localRestriction_injective Λ)

/-- The finite local image written in fixed left/right matrix coordinates whenever its target
region is presented as a disjoint union.

Source context: GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1249--1266; the finite local image
comes from arXiv:1703.09188, Appendix, line 2298. -/
noncomputable def bipartiteLocalRestrictionRange (hω : PropagatesWithin ω 𝓝)
    (Λ Γ Δ : Finset ℤ) (hΓΔ : Disjoint Γ Δ)
    (htarget : SpinChain.regionSumset Λ 𝓝 = Γ ∪ Δ) :
    StarSubalgebra ℂ
      (Matrix (ManyBody.RegionConfig X Γ × ManyBody.RegionConfig X Δ)
        (ManyBody.RegionConfig X Γ × ManyBody.RegionConfig X Δ) ℂ) :=
  (hω.localRestrictionTo htarget).range.map (bipartiteLocalAlgebraEquiv hΓΔ).toStarAlgHom

end PropagatesWithin

end SpinSystem

namespace SpinChain

namespace PropagatesWithin

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  {ω : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α} {𝓝 : Finset ℤ}

/-- Translation covariance makes the finite-region restrictions natural under lattice
translations, expressed after the canonical embeddings of their propositionally equal target
regions.

Source context: arXiv:1703.09188, Appendix, line 2298; Schumacher--Werner,
quant-ph/0405174, Lemma `lem:localrule`, lines 331--365. -/
theorem localRestriction_translation (hω : PropagatesWithin ω 𝓝)
    (hcov : TranslationCovariant ω) (a : ℤ) (Λ : Finset ℤ) (A : LocalAlgebra α Λ) :
    quasiLocalObservable α (regionSumset (translateRegion a Λ) 𝓝)
        (hω.localRestriction (translateRegion a Λ) (localTranslation α a Λ A)) =
      quasiLocalObservable α (translateRegion a (regionSumset Λ 𝓝))
        (localTranslation α a (regionSumset Λ 𝓝) (hω.localRestriction Λ A)) := by
  rw [hω.quasiLocalObservable_localRestriction]
  rw [← quasiLocalTranslation_quasiLocalObservable,
    ← quasiLocalTranslation_quasiLocalObservable,
    hω.quasiLocalObservable_localRestriction]
  exact (translationCovariant_iff ω).mp hcov a (quasiLocalObservable α Λ A)

end PropagatesWithin

end SpinChain
