/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.QCA.LocalAlgebra.BipartiteLocalAlgebra
import TNLean.QCA.QuasiLocal.QuasiLocal

/-!
# Commutation of observables with disjoint finite supports

Specializes the disjoint-support commutation theorems of `SpinSystem` (`SiteLocalAlgebra.lean` and
`SiteQuasiLocal.lean`) to the one-dimensional homogeneous spin chain `SpinChain`.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2292--2300.
-/

namespace SpinChain

section Local

variable {α : Type*} [Fintype α] [DecidableEq α] {Λ Γ : Finset ℤ}

theorem localInclusion_commute_of_disjoint (hΛΓ : Disjoint Λ Γ)
    (A : LocalAlgebra α Λ) (B : LocalAlgebra α Γ) :
    Commute (localInclusion (α := α) Finset.subset_union_left A)
      (localInclusion Finset.subset_union_right B) :=
  SpinSystem.localInclusion_commute_of_disjoint (X := fun _ : ℤ ↦ α) hΛΓ A B

theorem localObservable_commute_of_disjoint (hΛΓ : Disjoint Λ Γ)
    (A : LocalAlgebra α Λ) (B : LocalAlgebra α Γ) :
    Commute (localObservable α Λ A) (localObservable α Γ B) :=
  SpinSystem.localObservable_commute_of_disjoint (X := fun _ : ℤ ↦ α) hΛΓ A B

theorem SupportedIn.commute_of_disjoint {X Y : AlgebraicLocalAlgebra α}
    (hX : SupportedIn X Λ) (hY : SupportedIn Y Γ) (hΛΓ : Disjoint Λ Γ) :
    Commute X Y :=
  SpinSystem.SupportedIn.commute_of_disjoint (X := fun _ : ℤ ↦ α) hX hY hΛΓ

theorem quasiLocalObservable_commute_of_disjoint [Nonempty α] (hΛΓ : Disjoint Λ Γ)
    (A : LocalAlgebra α Λ) (B : LocalAlgebra α Γ) :
    Commute (quasiLocalObservable α Λ A) (quasiLocalObservable α Γ B) :=
  SpinSystem.quasiLocalObservable_commute_of_disjoint (X := fun _ : ℤ ↦ α) hΛΓ A B

theorem QuasiLocalSupportedIn.commute_of_disjoint [Nonempty α]
    {X Y : QuasiLocalAlgebra α} (hX : QuasiLocalSupportedIn X Λ)
    (hY : QuasiLocalSupportedIn Y Γ) (hΛΓ : Disjoint Λ Γ) :
    Commute X Y :=
  SpinSystem.QuasiLocalSupportedIn.commute_of_disjoint (X := fun _ : ℤ ↦ α) hX hY hΛΓ

end Local

end SpinChain
