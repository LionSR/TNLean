/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.QCA.Automorphism.FinitePropagation
public import TNLean.QCA.QuasiLocal.SiteQuasiLocalCommutant
public import TNLean.QCA.Automorphism.TranslationCovariance

/-!
# Inverse propagation of quasi-local automorphisms

Finite forward propagation of a quasi-local star-automorphism implies finite forward propagation
of its inverse. At the neighborhood level, a bound by \(\mathcal N\) for the automorphism gives a
bound by the reflected neighborhood \(-\mathcal N\) for its inverse.

The QCA definitions in both cited sources are forward-only. Schumacher--Werner derive inverse
locality through Lemma 5, Theorem 6, and Corollary 7. Here the proof instead uses the exact
characterization of finite support by commutation with all observables outside the region.

## Main results

* `SpinSystem.PropagatesWithin.symm` — a forward propagation bound gives the reflected bound for
  the inverse.
* `SpinSystem.HasFinitePropagation.symm` — finite propagation is preserved by inversion.
* `SpinChain.TranslationCovariant.symm` — translation covariance is preserved by inversion.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, line 2298.
* Schumacher--Werner, quant-ph/0405174, Lemma 5, Theorem 6, and Corollary 7.
-/

@[expose] public section

open scoped Pointwise

namespace SpinSystem

variable {X : ℤ → Type*} [∀ y, Fintype (X y)] [∀ y, DecidableEq (X y)] [∀ y, Nonempty (X y)]
  {ω : QuasiLocalAlgebra X ≃⋆ₐ[ℂ] QuasiLocalAlgebra X} {𝓝 : Finset ℤ}

namespace PropagatesWithin

/-- If an automorphism propagates within \(\mathcal N\), then its inverse propagates within the
reflected neighborhood \(-\mathcal N\).

The source definitions are forward-only. Schumacher--Werner derive inverse locality from their
Lemma 5, Theorem 6, and Corollary 7. This proof uses the exact outside-commutant characterization
of finite support. -/
theorem symm (hω : PropagatesWithin ω 𝓝) : PropagatesWithin ω.symm (-𝓝) := by
  intro Λ x hx
  rw [quasiLocalSupportedIn_iff_commute_disjoint]
  intro Γ hΓ y hy
  have hωy := hω Γ y hy
  have hregions := SpinChain.disjoint_regionSumset_neg_iff.mp hΓ
  have hcomm : Commute x (ω y) :=
    (quasiLocalSupportedIn_iff_commute_disjoint x Λ).mp hx
      (SpinChain.regionSumset Γ 𝓝) hregions (ω y) hωy
  simpa only [StarAlgEquiv.symm_apply_apply] using hcomm.map ω.symm

end PropagatesWithin

namespace HasFinitePropagation

/-- Finite forward propagation is preserved by inversion.

This is derived from the forward-only locality condition. Source route: Schumacher--Werner,
Lemma 5, Theorem 6, and Corollary 7. -/
theorem symm (hω : HasFinitePropagation ω) : HasFinitePropagation ω.symm := by
  obtain ⟨𝓝, h𝓝⟩ := hω
  exact ⟨-𝓝, h𝓝.symm⟩

end HasFinitePropagation

end SpinSystem

namespace SpinChain

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  {ω : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α}

namespace TranslationCovariant

/-- The inverse of a translation-covariant automorphism is translation covariant.

Source context: arXiv:1703.09188, Appendix, line 2298. -/
theorem symm (hω : TranslationCovariant ω) : TranslationCovariant ω.symm := by
  intro a
  rw [← StarAlgEquiv.aut_inv]
  exact (hω a).inv_left

end TranslationCovariant

end SpinChain
