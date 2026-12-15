/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.QCA.QuasiLocal.SiteQuasiLocalCommutant
import TNLean.QCA.SupportAlgebra.SupportAlgebraCommutation
import TNLean.QCA.SupportAlgebra.SupportAlgebraGeneration

/-!
# Site-dependent spin-chain local and quasi-local observable algebras

For an arbitrary family of positive local matrix sizes \(d \colon \mathbb Z \to \mathbb N\)
(`∀ y, NeZero (d y)`), this file specializes the unified `SpinSystem` local and quasi-local
C⋆-algebra layer (`V = ℤ`, `X y = Fin (d y)`) to the site-dependent spin chain, and proves the
1D even-pair generation and commutation criteria.

## References

* Gross--Nesme--Vogts--Werner, arXiv:0910.3675v2, Section 5.2 (lines 557--608) and
  Section 7.2 (lines 1225--1287).
-/

open scoped BigOperators ComplexOrder Kronecker

namespace SiteDependentChain

attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing

/-! ### Site-dependent specialization of `SpinSystem` -/

/-- Spin configurations on \(\Lambda \subset \mathbb Z\) with site-dependent sizes \(d(y)\)
(GNVW, arXiv:0910.3675v2, lines 557--580 and 602--608). -/
abbrev Config (d : ℤ → ℕ) (Λ : Finset ℤ) :=
  ManyBody.RegionConfig (fun y : ℤ ↦ Fin (d y)) Λ

/-- Finite-region observable C⋆-algebra \(\mathcal A_\Lambda\) for site-dependent dimensions
\(d(y)\) (GNVW, arXiv:0910.3675v2, lines 570--584 and 602--608). -/
abbrev LocalAlgebra (d : ℤ → ℕ) (Λ : Finset ℤ) :=
  SpinSystem.LocalAlgebra (fun y : ℤ ↦ Fin (d y)) Λ

/-- Finite-region Hilbert-space dimension \(\prod_{y \in \Lambda} d(y)\)
(GNVW, arXiv:0910.3675v2, lines 605--607). -/
theorem card_config (d : ℤ → ℕ) (Λ : Finset ℤ) :
    Fintype.card (Config d Λ) = ∏ y ∈ Λ, d y := by
  simpa only [Fintype.card_fin] using
    SpinSystem.card_regionConfig (fun y : ℤ ↦ Fin (d y)) Λ

/-- Two-site configuration count \(d(a) d(b)\) for distinct sites \(a \ne b\)
(GNVW, arXiv:0910.3675v2, lines 605--607 and 1254--1258). -/
theorem card_config_pair (d : ℤ → ℕ) {a b : ℤ} (hab : a ≠ b) :
    Fintype.card (Config d ({a, b} : Finset ℤ)) = d a * d b := by
  rw [card_config, Finset.prod_pair hab]

/-- Algebraic local observable algebra \(\mathcal A_{\mathrm{loc}}(d)\)
(GNVW, arXiv:0910.3675v2, lines 570--588). -/
abbrev AlgebraicLocalAlgebra (d : ℤ → ℕ) :=
  SpinSystem.AlgebraicLocalAlgebra (fun y : ℤ ↦ Fin (d y))

/-- Canonical inclusion \(\mathcal A_\Lambda \hookrightarrow \mathcal A_{\mathrm{loc}}(d)\). -/
noncomputable abbrev localObservable (d : ℤ → ℕ) (Λ : Finset ℤ) :
    LocalAlgebra d Λ →⋆ₐ[ℂ] AlgebraicLocalAlgebra d :=
  SpinSystem.localObservable (fun y : ℤ ↦ Fin (d y)) Λ

/-- Quasi-local C⋆-algebra \(\mathcal A(d)\) with site-dependent cell dimensions \(d(y)\)
(GNVW, arXiv:0910.3675v2, Section 5.2, lines 570--608). -/
abbrev QuasiLocalAlgebra (d : ℤ → ℕ) [∀ y, NeZero (d y)] :=
  SpinSystem.QuasiLocalAlgebra (fun y : ℤ ↦ Fin (d y))

/-- Canonical isometric inclusion \(\mathcal A_\Lambda \hookrightarrow \mathcal A(d)\). -/
noncomputable abbrev quasiLocalObservable (d : ℤ → ℕ) [∀ y, NeZero (d y)] (Λ : Finset ℤ) :
    LocalAlgebra d Λ →⋆ₐ[ℂ] QuasiLocalAlgebra d :=
  SpinSystem.quasiLocalObservable (fun y : ℤ ↦ Fin (d y)) Λ

/-- Canonical embedding of plain finite-region matrices into \(\mathcal A(d)\). -/
noncomputable abbrev matrixToQuasiLocalObservable (d : ℤ → ℕ) [∀ y, NeZero (d y)] (Λ : Finset ℤ) :
    Matrix (Config d Λ) (Config d Λ) ℂ →⋆ₐ[ℂ] QuasiLocalAlgebra d :=
  SpinSystem.matrixToQuasiLocalObservable (fun y : ℤ ↦ Fin (d y)) Λ

/-! ### Even-pair generation and commutation criteria on \(\mathbb Z\) -/

/-- The even-pair algebras \(\mathcal A_{E_x}\) generate \(\mathcal A_{\mathrm{loc}}(d)\)
(GNVW, arXiv:0910.3675v2, lines 592--596 and 1252--1256). -/
theorem iSup_range_localObservable_evenPair (d : ℤ → ℕ) :
    (⨆ x : ℤ, (localObservable d (SpinChain.evenPair x)).range) = ⊤ := by
  have hbiUnion : ∀ X : Finset ℤ, (localObservable d (X.biUnion SpinChain.evenPair)).range ≤
      ⨆ x : ℤ, (localObservable d (SpinChain.evenPair x)).range := fun X ↦ by
    classical
    induction X using Finset.induction_on with
    | empty =>
      rw [Finset.biUnion_empty]
      exact (SpinSystem.range_localObservable_mono (fun y : ℤ ↦ Fin (d y))
          (Finset.empty_subset (SpinChain.evenPair 0))).trans
        (le_iSup (fun x : ℤ ↦ (localObservable d (SpinChain.evenPair x)).range) 0)
    | @insert x₀ X' hx₀ ih =>
      have hdisj : Disjoint (SpinChain.evenPair x₀) (X'.biUnion SpinChain.evenPair) := by
        rw [Finset.disjoint_biUnion_right]
        exact fun y hy ↦ SpinChain.disjoint_evenPair_of_ne (by rintro rfl; exact hx₀ hy)
      rw [Finset.biUnion_insert,
        SpinSystem.range_localObservable_union (fun y : ℤ ↦ Fin (d y)) hdisj]
      exact sup_le (le_iSup (fun x : ℤ ↦ (localObservable d (SpinChain.evenPair x)).range) x₀) ih
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨Λ, a, rfl⟩ := DirectLimit.exists_eq_mk
    (SpinSystem.localAlgebraMap (fun y : ℤ ↦ Fin (d y))) z
  exact hbiUnion _ (SpinSystem.range_localObservable_mono (fun y : ℤ ↦ Fin (d y))
    (SpinChain.subset_biUnion_evenPair Λ) ⟨a, rfl⟩)

/-- Commutation with the automorphic images of all even-pair algebras implies global commutation
(GNVW, arXiv:0910.3675v2, Section 7.2, lines 1276--1287). -/
theorem commute_of_forall_commute_image_evenPair {d : ℤ → ℕ} [∀ y, NeZero (d y)]
    (ω : QuasiLocalAlgebra d ≃⋆ₐ[ℂ] QuasiLocalAlgebra d) {z : QuasiLocalAlgebra d}
    (hz : ∀ x : ℤ, ∀ A : LocalAlgebra d (SpinChain.evenPair x),
      Commute z (ω (quasiLocalObservable d (SpinChain.evenPair x) A)))
    (a : QuasiLocalAlgebra d) : Commute z a := by
  let C := StarSubalgebra.centralizer ℂ ({z} : Set (QuasiLocalAlgebra d))
  have hle : (⨆ x : ℤ, (localObservable d (SpinChain.evenPair x)).range) ≤
      C.comap (ω.toStarAlgHom.comp (SpinSystem.algebraicToQuasiLocal (fun y : ℤ ↦ Fin (d y)))) := by
    refine iSup_le fun x _ ⟨A, hA⟩ ↦ ?_
    rw [← hA]; change ω (quasiLocalObservable d (SpinChain.evenPair x) A) ∈ C
    rw [StarSubalgebra.mem_centralizer_iff]; rintro g rfl
    have hstar := congrArg star (hz x (star A)).eq
    simp only [map_star, star_mul, star_star] at hstar
    exact ⟨(hz x A).eq, hstar.symm⟩
  have hlocal (A : AlgebraicLocalAlgebra d) :
      ω (SpinSystem.algebraicToQuasiLocal (fun y : ℤ ↦ Fin (d y)) A) ∈ C :=
    hle (by rw [iSup_range_localObservable_evenPair]; exact StarSubalgebra.mem_top)
  have hclosedC : IsClosed (C : Set (QuasiLocalAlgebra d)) := by
    rw [show C = StarSubalgebra.centralizer ℂ ({z} : Set (QuasiLocalAlgebra d)) from rfl,
      StarSubalgebra.coe_centralizer]
    exact Set.isClosed_centralizer _
  have hcont : Continuous (ω : QuasiLocalAlgebra d → QuasiLocalAlgebra d) :=
    (NonUnitalStarAlgHom.isometry ω.toStarAlgHom ω.injective).continuous
  have ha : a ∈ C := by
    simpa only [StarAlgEquiv.apply_symm_apply] using
      isClosed_property UniformSpace.Completion.denseRange_toComplStarAlgHom
        (p := fun x ↦ ω x ∈ C) (hclosedC.preimage hcont) hlocal (ω.symm a)
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp ha z rfl).1

end SiteDependentChain
