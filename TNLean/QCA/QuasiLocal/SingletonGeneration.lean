/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.QCA.QuasiLocal.DisjointSupport
import TNLean.QCA.QuasiLocal.SiteQuasiLocalCommutant

/-!
# Single-site generation and finite outside commutants

Specializes the finite relative-commutant and single-site generation theorems of `SpinSystem`
(`SiteQuasiLocalCommutant.lean`) to the one-dimensional homogeneous spin chain `SpinChain`.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2292--2306.
* Schumacher--Werner, quant-ph/0405174, Lemma `lem:localrule`, lines 341--364.
-/

namespace SpinChain

section RelativeCommutant

variable {α : Type*} [Fintype α] [DecidableEq α] {Λ Γ : Finset ℤ}

theorem mem_range_localInclusion_iff_commute_complement (h : Λ ⊆ Γ)
    (A : LocalAlgebra α Γ) :
    A ∈ Set.range (localInclusion (α := α) h) ↔
      ∀ B : LocalAlgebra α (Γ \ Λ),
        Commute A (localInclusion (Finset.sdiff_subset : Γ \ Λ ⊆ Γ) B) :=
  SpinSystem.mem_range_localInclusion_iff_commute_complement (X := fun _ : ℤ ↦ α) h A

theorem supportedIn_iff_commute_disjoint [Nonempty α] {x : AlgebraicLocalAlgebra α} :
    SupportedIn x Λ ↔
      ∀ Γ, Disjoint Γ Λ → ∀ y, SupportedIn y Γ → Commute x y :=
  SpinSystem.supportedIn_iff_commute_disjoint (X := fun _ : ℤ ↦ α)

end RelativeCommutant

section SingletonGeneration

theorem range_localObservable_mono (α : Type*) [Fintype α] [DecidableEq α]
    {Λ Γ : Finset ℤ} (hΛΓ : Λ ⊆ Γ) :
    (localObservable α Λ).range ≤ (localObservable α Γ).range :=
  SpinSystem.range_localObservable_mono (fun _ : ℤ ↦ α) hΛΓ

theorem range_localObservable_union (α : Type*) [Fintype α] [DecidableEq α] {Λ Γ : Finset ℤ}
    (hΛΓ : Disjoint Λ Γ) :
    (localObservable α (Λ ∪ Γ)).range =
      (localObservable α Λ).range ⊔ (localObservable α Γ).range :=
  SpinSystem.range_localObservable_union (fun _ : ℤ ↦ α) hΛΓ

theorem range_localObservable_empty_le {α : Type*} [Fintype α] [DecidableEq α]
    (S : StarSubalgebra ℂ (AlgebraicLocalAlgebra α)) :
    (localObservable α ∅).range ≤ S :=
  SpinSystem.range_localObservable_empty_le (X := fun _ : ℤ ↦ α) S

theorem range_localObservable_le_of_singletons {α : Type*} [Fintype α] [DecidableEq α]
    (Λ : Finset ℤ) (S : StarSubalgebra ℂ (AlgebraicLocalAlgebra α))
    (hS : ∀ x ∈ Λ, (localObservable α {x}).range ≤ S) :
    (localObservable α Λ).range ≤ S :=
  SpinSystem.range_localObservable_le_of_singletons (X := fun _ : ℤ ↦ α) Λ S hS

theorem commute_map_localObservable_of_singletons
    {α : Type*} [Fintype α] [DecidableEq α] {A : Type*} [Ring A] [Algebra ℂ A]
    [StarRing A] [StarModule ℂ A]
    (f : AlgebraicLocalAlgebra α →⋆ₐ[ℂ] A) (Λ : Finset ℤ) (z : A)
    (hcomm : ∀ x ∈ Λ, ∀ C : LocalAlgebra α {x},
      Commute z (f (localObservable α {x} C))) (B : LocalAlgebra α Λ) :
    Commute z (f (localObservable α Λ B)) :=
  SpinSystem.commute_map_localObservable_of_singletons (X := fun _ : ℤ ↦ α) f Λ z hcomm B

theorem commute_localObservable_of_singletons {α : Type*} [Fintype α] [DecidableEq α]
    (Λ : Finset ℤ) (z : AlgebraicLocalAlgebra α)
    (hcomm : ∀ x ∈ Λ, ∀ C : LocalAlgebra α {x}, Commute z (localObservable α {x} C))
    (B : LocalAlgebra α Λ) : Commute z (localObservable α Λ B) :=
  SpinSystem.commute_localObservable_of_singletons (X := fun _ : ℤ ↦ α) Λ z hcomm B

theorem mem_range_localInclusion_iff_commute_outside_singletons
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {K Γ : Finset ℤ}
    (hK : K ⊆ Γ) (A : LocalAlgebra α Γ) :
    A ∈ Set.range (localInclusion (α := α) hK) ↔
      ∀ (x : ℤ) (hx : x ∈ Γ \ K) (C : LocalAlgebra α {x}),
        Commute A (localInclusion
          (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hx).1) C) :=
  SpinSystem.mem_range_localInclusion_iff_commute_outside_singletons (X := fun _ : ℤ ↦ α) hK A

end SingletonGeneration

end SpinChain
