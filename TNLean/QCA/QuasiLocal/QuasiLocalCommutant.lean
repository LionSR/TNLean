/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.QCA.QuasiLocal.SingletonGeneration

/-!
# Exact finite support from outside commutation

Specializes the quasi-local outside-commutant, scalar-center, and support-intersection theorems of
`SpinSystem` (`SiteQuasiLocalCommutant.lean`) to the one-dimensional homogeneous spin chain
`SpinChain`. The global `Algebra.IsCentral` instance lives on `SpinSystem.QuasiLocalAlgebra`.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2285--2306.
* Gross--Nesme--Vogts--Werner, arXiv:0910.3675v2, line 1279.
-/

namespace SpinChain

theorem quasiLocalSupportedIn_iff_commute_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (x : QuasiLocalAlgebra α) (Λ : Finset ℤ) :
    QuasiLocalSupportedIn x Λ ↔
      ∀ Γ, Disjoint Γ Λ → ∀ y, QuasiLocalSupportedIn y Γ → Commute x y :=
  SpinSystem.quasiLocalSupportedIn_iff_commute_disjoint (X := fun _ : ℤ ↦ α) x Λ

theorem existsUnique_eq_smul_one_of_commute_quasiLocalObservable {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] (z : QuasiLocalAlgebra α)
    (hz : ∀ (Γ : Finset ℤ) (A : LocalAlgebra α Γ),
      Commute z (quasiLocalObservable α Γ A)) :
    ∃! c : ℂ, z = c • 1 :=
  SpinSystem.existsUnique_eq_smul_one_of_commute_quasiLocalObservable (X := fun _ : ℤ ↦ α) z hz

theorem existsUnique_eq_smul_one_of_commute {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (z : QuasiLocalAlgebra α) (hz : ∀ a, Commute z a) :
    ∃! c : ℂ, z = c • 1 :=
  SpinSystem.existsUnique_eq_smul_one_of_commute (X := fun _ : ℤ ↦ α) z hz

@[simp]
theorem quasiLocalAlgebra_center_eq_bot (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    Subalgebra.center ℂ (QuasiLocalAlgebra α) = ⊥ :=
  SpinSystem.quasiLocalAlgebra_center_eq_bot (fun _ : ℤ ↦ α)

theorem QuasiLocalSupportedIn.inter {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {X : QuasiLocalAlgebra α} {Λ Γ : Finset ℤ}
    (hΛ : QuasiLocalSupportedIn X Λ) (hΓ : QuasiLocalSupportedIn X Γ) :
    QuasiLocalSupportedIn X (Λ ∩ Γ) :=
  SpinSystem.QuasiLocalSupportedIn.inter (X := fun _ : ℤ ↦ α) hΛ hΓ

end SpinChain
