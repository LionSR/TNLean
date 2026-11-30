/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval
import TNLean.QCA.QuasiLocal.QuasiLocal
import TNLean.QCA.LocalAlgebra.RegionSumset

/-!
# Finite propagation on the quasi-local algebra

A quasi-local observable is supported in a finite region when it lies in the range of that
region's canonical embedding (`SpinChain.QuasiLocalSupportedIn`, defined beside the quasi-local
algebra). A quasi-local star-automorphism propagates within a finite neighborhood when it sends
every observable supported in \(\Lambda\) to one supported in \(\Lambda + \mathcal N\), uniformly
over finite regions \(\Lambda\).

This file records equivalent support, range-inclusion, and finite-region witness formulations of
that condition, together with neighborhood monotonicity, forward-composition closure, and
normalization to a symmetric interval.

## Main definitions

* `SpinChain.PropagatesWithin` — propagation bounded by a fixed finite neighborhood.
* `SpinChain.HasFinitePropagation` — existence of a finite propagation neighborhood.

## Main results

* `SpinChain.propagatesWithin_iff_quasiLocalObservable` — the universal pointwise formulation.
* `SpinChain.propagatesWithin_iff_range_subset` — the range-inclusion formulation.
* `SpinChain.propagatesWithin_iff_exists_local` — the finite-region witness formulation.
* `SpinChain.exists_subset_symmetric_Icc` — every finite integer region lies in some
  symmetric interval.
* `SpinChain.PropagatesWithin.mono` — propagation is monotone under neighborhood enlargement.
* `SpinChain.PropagatesWithin.trans` — forward propagation bounds compose by region sumset.
* `SpinChain.PropagatesWithin.exists_symmetric_Icc` — a propagation neighborhood can be enlarged
  to a symmetric interval.
* `SpinChain.HasFinitePropagation.exists_superset` — valid neighborhoods can contain any finite set.
* `SpinChain.HasFinitePropagation.trans` — finite forward propagation is closed under composition.
* `SpinChain.HasFinitePropagation.exists_symmetric_Icc` — finite propagation admits a symmetric
  interval witness.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, line 2298.
* Schumacher--Werner, quant-ph/0405174, Definition 1.
-/

open scoped Pointwise

namespace SpinChain

/-- A quasi-local star-automorphism propagates within the finite neighborhood \(\mathcal N\) when
it sends observables supported in every finite region \(\Lambda\) to observables supported in
\(\Lambda + \mathcal N\).

Source: arXiv:1703.09188, Appendix, line 2298. -/
def PropagatesWithin {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (ω : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α) (𝓝 : Finset ℤ) : Prop :=
  ∀ (Λ : Finset ℤ) (x : QuasiLocalAlgebra α), QuasiLocalSupportedIn x Λ →
    QuasiLocalSupportedIn (ω x) (regionSumset Λ 𝓝)

/-- A quasi-local star-automorphism has finite forward propagation when it propagates within some
finite neighborhood.

Source: arXiv:1703.09188, Appendix, line 2298. -/
def HasFinitePropagation {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (ω : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α) : Prop :=
  ∃ 𝓝 : Finset ℤ, PropagatesWithin ω 𝓝

/-- Every finite set of integers is contained in a symmetric interval
\([-R,R] \cap \mathbb Z\).

Source: arXiv:1703.09188, Appendix, line 2298. -/
lemma exists_subset_symmetric_Icc (𝓝 : Finset ℤ) :
    ∃ R : ℕ, 𝓝 ⊆ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
  refine ⟨𝓝.sup Int.natAbs, ?_⟩
  intro n hn
  rw [Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs]
  exact_mod_cast Finset.le_sup hn

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  {ω η : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α} {𝓝 𝓜 : Finset ℤ}

namespace PropagatesWithin

/-- Propagation is preserved when the finite neighborhood is enlarged.

Source: arXiv:1703.09188, Appendix, line 2298. -/
lemma mono (hω : PropagatesWithin ω 𝓝) (h𝓝𝓜 : 𝓝 ⊆ 𝓜) :
    PropagatesWithin ω 𝓜 := by
  intro Λ x hx
  exact (hω Λ x hx).mono (regionSumset_mono_right Λ h𝓝𝓜)

/-- Forward propagation bounds compose: applying first `ω` and then `η` enlarges support by
`𝓝` and then by `𝓜`, hence by their region sumset.

Source: arXiv:1703.09188, Appendix, line 2298. -/
lemma trans (hω : PropagatesWithin ω 𝓝) (hη : PropagatesWithin η 𝓜) :
    PropagatesWithin (ω.trans η) (regionSumset 𝓝 𝓜) := by
  intro Λ x hx
  rw [← regionSumset_assoc]
  exact hη (regionSumset Λ 𝓝) (ω x) (hω Λ x hx)

/-- A finite propagation neighborhood can be enlarged to a symmetric interval
\([-R,R] \cap \mathbb Z\).

Source: arXiv:1703.09188, Appendix, line 2298. -/
lemma exists_symmetric_Icc (hω : PropagatesWithin ω 𝓝) :
    ∃ R : ℕ, 𝓝 ⊆ Finset.Icc (-(R : ℤ)) (R : ℤ) ∧
      PropagatesWithin ω (Finset.Icc (-(R : ℤ)) (R : ℤ)) := by
  obtain ⟨R, h𝓝R⟩ := exists_subset_symmetric_Icc 𝓝
  exact ⟨R, h𝓝R, hω.mono h𝓝R⟩

end PropagatesWithin

namespace HasFinitePropagation

/-- Any prescribed finite set is contained in some propagation neighborhood of an automorphism
with finite forward propagation.

Source: arXiv:1703.09188, Appendix, line 2298. -/
lemma exists_superset (hω : HasFinitePropagation ω) (𝓢 : Finset ℤ) :
    ∃ 𝓜 : Finset ℤ, 𝓢 ⊆ 𝓜 ∧ PropagatesWithin ω 𝓜 := by
  obtain ⟨𝓚, h𝓚⟩ := hω
  exact ⟨𝓚 ∪ 𝓢, Finset.subset_union_right, h𝓚.mono Finset.subset_union_left⟩

/-- Finite forward propagation is closed under composition, with the first automorphism applied
before the second.

Source: arXiv:1703.09188, Appendix, line 2298. -/
lemma trans (hω : HasFinitePropagation ω) (hη : HasFinitePropagation η) :
    HasFinitePropagation (ω.trans η) := by
  obtain ⟨𝓝, h𝓝⟩ := hω
  obtain ⟨𝓜, h𝓜⟩ := hη
  exact ⟨regionSumset 𝓝 𝓜, h𝓝.trans h𝓜⟩

/-- Finite forward propagation admits a symmetric-interval witness
\([-R,R] \cap \mathbb Z\).

Source: arXiv:1703.09188, Appendix, line 2298. -/
lemma exists_symmetric_Icc (hω : HasFinitePropagation ω) :
    ∃ R : ℕ, PropagatesWithin ω (Finset.Icc (-(R : ℤ)) (R : ℤ)) := by
  obtain ⟨𝓝, h𝓝⟩ := hω
  obtain ⟨R, _, hR⟩ := h𝓝.exists_symmetric_Icc
  exact ⟨R, hR⟩

end HasFinitePropagation

/-- Propagation within \(\mathcal N\) can be checked pointwise on the canonical image of each
finite-region observable algebra.

Source: arXiv:1703.09188, Appendix, line 2298. -/
lemma propagatesWithin_iff_quasiLocalObservable :
    PropagatesWithin ω 𝓝 ↔
      ∀ (Λ : Finset ℤ) (A : LocalAlgebra α Λ),
        QuasiLocalSupportedIn (ω (quasiLocalObservable α Λ A)) (regionSumset Λ 𝓝) := by
  constructor
  · intro h Λ A
    exact h Λ _ (QuasiLocalSupportedIn.quasiLocalObservable A)
  · intro h Λ x hx
    obtain ⟨A, rfl⟩ := hx
    exact h Λ A

/-- Propagation within \(\mathcal N\) is equivalent to inclusion of the image range of every
finite-region observable algebra in the range for \(\Lambda + \mathcal N\).

Source: arXiv:1703.09188, Appendix, line 2298. -/
lemma propagatesWithin_iff_range_subset :
    PropagatesWithin ω 𝓝 ↔
      ∀ Λ : Finset ℤ,
        Set.range (ω ∘ quasiLocalObservable α Λ) ⊆
          Set.range (quasiLocalObservable α (regionSumset Λ 𝓝)) := by
  rw [propagatesWithin_iff_quasiLocalObservable]
  apply forall_congr'
  intro Λ
  rw [Set.range_subset_iff]
  rfl

/-- Propagation within \(\mathcal N\) is equivalent to the existence, for every finite-region
observable, of a representative on \(\Lambda + \mathcal N\) for its image.

Source: arXiv:1703.09188, Appendix, line 2298. -/
lemma propagatesWithin_iff_exists_local :
    PropagatesWithin ω 𝓝 ↔
      ∀ (Λ : Finset ℤ) (A : LocalAlgebra α Λ),
        ∃ B : LocalAlgebra α (regionSumset Λ 𝓝),
          ω (quasiLocalObservable α Λ A) =
            quasiLocalObservable α (regionSumset Λ 𝓝) B := by
  rw [propagatesWithin_iff_quasiLocalObservable]
  constructor
  · intro h Λ A
    obtain ⟨B, hB⟩ := h Λ A
    exact ⟨B, hB.symm⟩
  · intro h Λ A
    obtain ⟨B, hB⟩ := h Λ A
    exact ⟨B, hB.symm⟩

end SpinChain
