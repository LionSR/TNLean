/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import QICLean.Algebra.Kronecker.SupportAlgebraCommutant
import QICLean.Analysis.Norm.CStarCompletion
import QICLean.Channel.Twirl.ComplementaryWeylTwirl
import QICLean.ManyBody.Sites.Subregion
import TNLean.QCA.SupportAlgebra.SupportAlgebraCommutation
import TNLean.QCA.SupportAlgebra.SupportAlgebraGeneration

/-!
# Site-dependent spin-chain local and quasi-local observable algebras

For an arbitrary family of positive local matrix sizes \(d \colon \mathbb Z \to \mathbb N\)
(`∀ y, NeZero (d y)`), each site \(y \in \mathbb Z\) carries the cell algebra
\(\mathcal A_y = M_{d(y)}(\mathbb C)\), and each finite region \(\Lambda \subset \mathbb Z\)
carries the finite-region observable C⋆-algebra
\(\mathcal A_\Lambda = M_{\prod_{y \in \Lambda} \mathrm{Fin}\, d(y)}(\mathbb C)\).
Canonical identity-tensor inclusions \(\iota_{\Lambda \subseteq \Gamma}\) form a directed
system whose direct limit \(\mathcal A_{\mathrm{loc}}(d)\) carries the induced C⋆-norm, and its
norm completion is the site-dependent quasi-local C⋆-algebra \(\mathcal A(d)\).

We construct ordered bipartite and tripartite finite-region matrix coordinates, prove that the
even-pair algebras generate \(\mathcal A_{\mathrm{loc}}(d)\), and prove by a finite-region Weyl
twirl that the center of \(\mathcal A(d)\) consists only of complex scalar multiples of the
identity.

## References

* Gross--Nesme--Vogts--Werner, arXiv:0910.3675v2, Section 5.2 (lines 557--608) and
  Section 7.2 (lines 1225--1287).
-/

open scoped BigOperators ComplexOrder Kronecker

namespace SiteDependentChain

attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing

/-! ### Finite-region configurations, local algebras, and canonical inclusions -/

/-- Spin configurations on \(\Lambda \subset \mathbb Z\) with site-dependent sizes \(d(y)\)
(GNVW, arXiv:0910.3675v2, lines 557--580 and 602--608). -/
abbrev Config (d : ℤ → ℕ) (Λ : Finset ℤ) :=
  ManyBody.RegionConfig (fun y : ℤ ↦ Fin (d y)) Λ

/-- Finite-region observable C⋆-algebra \(\mathcal A_\Lambda\) for site-dependent dimensions
\(d(y)\) (GNVW, arXiv:0910.3675v2, lines 570--584 and 602--608). -/
abbrev LocalAlgebra (d : ℤ → ℕ) (Λ : Finset ℤ) :=
  CStarMatrix (Config d Λ) (Config d Λ) ℂ

instance instFintypeConfig (d : ℤ → ℕ) (Λ : Finset ℤ) : Fintype (Config d Λ) :=
  inferInstanceAs (Fintype ((y : {y // y ∈ Λ}) → Fin (d y.1)))

instance instDecidableEqConfig (d : ℤ → ℕ) (Λ : Finset ℤ) : DecidableEq (Config d Λ) :=
  inferInstanceAs (DecidableEq ((y : {y // y ∈ Λ}) → Fin (d y.1)))

/-- Finite-region Hilbert-space dimension \(\prod_{y \in \Lambda} d(y)\)
(GNVW, arXiv:0910.3675v2, lines 605--607). -/
theorem card_config (d : ℤ → ℕ) (Λ : Finset ℤ) :
    Fintype.card (Config d Λ) = ∏ y ∈ Λ, d y := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact Finset.prod_coe_sort Λ d

/-- Two-site configuration count \(d(a) d(b)\) for distinct sites \(a \ne b\)
(GNVW, arXiv:0910.3675v2, lines 605--607 and 1254--1258). -/
theorem card_config_pair (d : ℤ → ℕ) {a b : ℤ} (hab : a ≠ b) :
    Fintype.card (Config d ({a, b} : Finset ℤ)) = d a * d b := by
  rw [card_config, Finset.prod_pair hab]

/-- Canonical identity-tensor inclusion \(\mathcal A_\Lambda \hookrightarrow \mathcal A_\Gamma\)
(GNVW, arXiv:0910.3675v2, lines 580--584). -/
noncomputable def localInclusion {d : ℤ → ℕ} {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) :
    LocalAlgebra d Λ →⋆ₐ[ℂ] LocalAlgebra d Γ :=
  (CStarMatrix.ofMatrixStarAlgEquiv :
      Matrix (Config d Γ) (Config d Γ) ℂ ≃⋆ₐ[ℂ] LocalAlgebra d Γ).toStarAlgHom.comp
    ((ManyBody.subregionPlaceHom (X := fun y : ℤ ↦ Fin (d y)) Λ Γ h :
        Matrix (Config d Λ) (Config d Λ) ℂ →⋆ₐ[ℂ]
          Matrix (Config d Γ) (Config d Γ) ℂ).comp
      (CStarMatrix.ofMatrixStarAlgEquiv :
        Matrix (Config d Λ) (Config d Λ) ℂ ≃⋆ₐ[ℂ] LocalAlgebra d Λ).symm.toStarAlgHom)

private lemma localInclusion_apply {d : ℤ → ℕ} {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ)
    (A : LocalAlgebra d Λ) (x y : Config d Γ) :
    CStarMatrix.ofMatrix.symm (localInclusion h A) x y =
      if ∀ w : {v // v ∈ Γ}, w.1 ∉ Λ → x w = y w then
        CStarMatrix.ofMatrix.symm A (fun w ↦ x ⟨w.1, h w.2⟩) (fun w ↦ y ⟨w.1, h w.2⟩)
      else 0 :=
  ManyBody.subregionPlace_apply (X := fun y : ℤ ↦ Fin (d y)) h A x y

/-- Every canonical finite-region inclusion is injective for positive site dimensions. -/
theorem localInclusion_injective {d : ℤ → ℕ} [∀ y, NeZero (d y)] {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) :
    Function.Injective (localInclusion (d := d) h) :=
  fun _ _ hAB ↦ ManyBody.subregionPlace_injective (X := fun y : ℤ ↦ Fin (d y)) h hAB

/-- Every canonical finite-region inclusion preserves the C⋆-operator norm. -/
theorem localInclusion_norm {d : ℤ → ℕ} [∀ y, NeZero (d y)] {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ)
    (A : LocalAlgebra d Λ) : ‖localInclusion h A‖ = ‖A‖ :=
  NonUnitalStarAlgHom.norm_map (localInclusion h) (localInclusion_injective h) A

/-- Self-inclusion is the identity star-homomorphism. -/
@[simp]
theorem localInclusion_refl (d : ℤ → ℕ) (Λ : Finset ℤ) :
    localInclusion (d := d) (show Λ ⊆ Λ from le_rfl) = StarAlgHom.id ℂ (LocalAlgebra d Λ) := by
  ext A : 1
  exact ManyBody.subregionPlace_self (X := fun y : ℤ ↦ Fin (d y)) (R := Λ) A

/-- Canonical finite-region inclusions compose functorially. -/
theorem localInclusion_trans {d : ℤ → ℕ} {Λ Γ Δ : Finset ℤ} (hΛΓ : Λ ⊆ Γ) (hΓΔ : Γ ⊆ Δ) :
    (localInclusion (d := d) hΓΔ).comp (localInclusion hΛΓ) =
      localInclusion (hΛΓ.trans hΓΔ) := by
  ext A : 1
  exact ManyBody.subregionPlace_subregionPlace (X := fun y : ℤ ↦ Fin (d y)) hΛΓ hΓΔ A

/-- Observables on disjoint finite regions commute inside the union algebra
(GNVW, arXiv:0910.3675v2, lines 578--584). -/
theorem localInclusion_commute_of_disjoint {d : ℤ → ℕ} {Λ Γ : Finset ℤ} (hΛΓ : Disjoint Λ Γ)
    (A : LocalAlgebra d Λ) (B : LocalAlgebra d Γ) :
    Commute (localInclusion (d := d) Finset.subset_union_left A)
      (localInclusion Finset.subset_union_right B) :=
  ManyBody.commute_of_mem_supportedOperators_of_disjoint
    (ManyBody.subregionPlace_mem_supportedOperators (X := fun y : ℤ ↦ Fin (d y))
      (Finset.subset_union_left : Λ ⊆ Λ ∪ Γ) A)
    (ManyBody.subregionPlace_mem_supportedOperators (X := fun y : ℤ ↦ Fin (d y))
      (Finset.subset_union_right : Γ ⊆ Λ ∪ Γ) B)
    (Finset.disjoint_left.mpr fun _ hwΛ hwΓ ↦
      Finset.disjoint_left.mp hΛΓ (Finset.mem_subtype.mp hwΛ) (Finset.mem_subtype.mp hwΓ))

/-! ### Ordered bipartite and tripartite matrix coordinates -/

/-- Ordered bipartite matrix coordinates on a disjoint union
(GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1254--1266). -/
noncomputable def bipartiteLocalAlgebraEquiv {d : ℤ → ℕ} {Λ Γ : Finset ℤ} (hΛΓ : Disjoint Λ Γ) :
    LocalAlgebra d (Λ ∪ Γ) ≃⋆ₐ[ℂ]
      Matrix (Config d Λ × Config d Γ) (Config d Λ × Config d Γ) ℂ :=
  (CStarMatrix.reindexₐ ℂ ℂ (ManyBody.regionUnionEquiv hΛΓ)).trans
    CStarMatrix.ofMatrixStarAlgEquiv.symm

/-- Inclusion from the left region is the left Kronecker embedding \(A \mapsto A \otimes I\). -/
theorem bipartiteLocalAlgebraEquiv_localInclusion_left {d : ℤ → ℕ} {Λ Γ : Finset ℤ}
    (hΛΓ : Disjoint Λ Γ) (A : LocalAlgebra d Λ) :
    bipartiteLocalAlgebraEquiv hΛΓ
        (localInclusion (d := d) Finset.subset_union_left A) =
      Matrix.leftKroneckerEmbed (n := Config d Γ) (CStarMatrix.ofMatrix.symm A) := by
  ext x y
  change CStarMatrix.ofMatrix.symm (localInclusion (d := d) Finset.subset_union_left A)
      ((ManyBody.regionUnionEquiv hΛΓ).symm x) ((ManyBody.regionUnionEquiv hΛΓ).symm y) = _
  rw [localInclusion_apply, Matrix.leftKroneckerEmbed_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero]
  refine if_congr ⟨fun h ↦ funext fun j ↦ ?_,
      fun h w hw ↦ by simp [ManyBody.regionUnionEquiv, hw, h]⟩
    (congrArg₂ (CStarMatrix.ofMatrix.symm A)
      (funext fun i ↦ by simp [ManyBody.regionUnionEquiv, i.2])
      (funext fun i ↦ by simp [ManyBody.regionUnionEquiv, i.2])) rfl
  have hj := hΛΓ.notMem_of_mem_right_finset j.2
  simpa [ManyBody.regionUnionEquiv, hj] using h ⟨j.1, Finset.mem_union_right Λ j.2⟩ hj

/-- Inclusion from the right region is the right Kronecker embedding \(B \mapsto I \otimes B\). -/
theorem bipartiteLocalAlgebraEquiv_localInclusion_right {d : ℤ → ℕ} {Λ Γ : Finset ℤ}
    (hΛΓ : Disjoint Λ Γ) (B : LocalAlgebra d Γ) :
    bipartiteLocalAlgebraEquiv hΛΓ
        (localInclusion (d := d) Finset.subset_union_right B) =
      Matrix.rightKroneckerEmbed (m := Config d Λ) (CStarMatrix.ofMatrix.symm B) := by
  ext x y
  change CStarMatrix.ofMatrix.symm (localInclusion (d := d) Finset.subset_union_right B)
      ((ManyBody.regionUnionEquiv hΛΓ).symm x) ((ManyBody.regionUnionEquiv hΛΓ).symm y) = _
  rw [localInclusion_apply, Matrix.rightKroneckerEmbed_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h ↦ funext fun i ↦ ?_, fun h w hw ↦ by
      simp [ManyBody.regionUnionEquiv, (Finset.mem_union.mp w.2).resolve_right hw, h]⟩
    (congrArg₂ (CStarMatrix.ofMatrix.symm B)
      (funext fun j ↦ by simp [ManyBody.regionUnionEquiv, hΛΓ.notMem_of_mem_right_finset j.2])
      (funext fun j ↦ by simp [ManyBody.regionUnionEquiv, hΛΓ.notMem_of_mem_right_finset j.2])) rfl
  simpa [ManyBody.regionUnionEquiv, i.2] using
    h ⟨i.1, Finset.mem_union_left Γ i.2⟩ (hΛΓ.notMem_of_mem_left_finset i.2)

private def disjointTripleEquiv {d : ℤ → ℕ} {Λ Γ Δ : Finset ℤ}
    (hΛΓ : Disjoint Λ Γ) (hΛΓΔ : Disjoint (Λ ∪ Γ) Δ) :
    Config d ((Λ ∪ Γ) ∪ Δ) ≃ (Config d Λ × Config d Γ) × Config d Δ :=
  (ManyBody.regionUnionEquiv hΛΓΔ).trans
    ((ManyBody.regionUnionEquiv hΛΓ).prodCongr (Equiv.refl (Config d Δ)))

/-- Ordered left--middle--right matrix coordinates on three pairwise disjoint finite regions
(GNVW, arXiv:0910.3675v2, Lemma `sppcomm` and lines 1270--1274). -/
noncomputable def tripartiteLocalAlgebraEquiv {d : ℤ → ℕ} {Λ Γ Δ : Finset ℤ}
    (hΛΓ : Disjoint Λ Γ) (hΛΓΔ : Disjoint (Λ ∪ Γ) Δ) :
    LocalAlgebra d ((Λ ∪ Γ) ∪ Δ) ≃⋆ₐ[ℂ]
      Matrix ((Config d Λ × Config d Γ) × Config d Δ)
        ((Config d Λ × Config d Γ) × Config d Δ) ℂ :=
  (CStarMatrix.reindexₐ ℂ ℂ (disjointTripleEquiv hΛΓ hΛΓΔ)).trans
    CStarMatrix.ofMatrixStarAlgEquiv.symm

/-- Inclusion from the first two regions is `Matrix.leftOverlappingLift` in tripartite
coordinates (GNVW, arXiv:0910.3675v2, Lemma `sppcomm`, lines 1225--1230 and 1270--1274). -/
theorem tripartiteLocalAlgebraEquiv_localInclusion_left {d : ℤ → ℕ} {Λ Γ Δ : Finset ℤ}
    (hΛΓ : Disjoint Λ Γ) (hΛΓΔ : Disjoint (Λ ∪ Γ) Δ) (A : LocalAlgebra d (Λ ∪ Γ)) :
    tripartiteLocalAlgebraEquiv hΛΓ hΛΓΔ
        (localInclusion (d := d) Finset.subset_union_left A) =
      Matrix.leftOverlappingLift (bipartiteLocalAlgebraEquiv hΛΓ A) := by
  ext x y
  change CStarMatrix.ofMatrix.symm (localInclusion (d := d) Finset.subset_union_left A)
      ((disjointTripleEquiv hΛΓ hΛΓΔ).symm x) ((disjointTripleEquiv hΛΓ hΛΓΔ).symm y) =
    CStarMatrix.ofMatrix.symm A ((ManyBody.regionUnionEquiv hΛΓ).symm x.1)
      ((ManyBody.regionUnionEquiv hΛΓ).symm y.1) *
      (1 : Matrix (Config d Δ) (Config d Δ) ℂ) x.2 y.2
  rw [localInclusion_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  have hAB : ∀ (z : (Config d Λ × Config d Γ) × Config d Δ) (i : {v // v ∈ Λ ∪ Γ}),
      (disjointTripleEquiv hΛΓ hΛΓΔ).symm z ⟨i.1, Finset.mem_union_left Δ i.2⟩ =
        (ManyBody.regionUnionEquiv hΛΓ).symm z.1 i := fun z i ↦ by
    rcases Finset.mem_union.mp i.2 with hi | hi <;>
      simp [disjointTripleEquiv, ManyBody.regionUnionEquiv, hi]
  refine if_congr ⟨fun h ↦ funext fun k ↦ ?_, fun h w hw ↦ ?_⟩
    (congrArg₂ (CStarMatrix.ofMatrix.symm A) (funext (hAB x)) (funext (hAB y))) rfl
  · have hk := hΛΓΔ.notMem_of_mem_right_finset k.2
    have h1 : k.1 ∉ Λ := fun hm ↦ hk (Finset.mem_union_left Γ hm)
    have h2 : k.1 ∉ Γ := fun hm ↦ hk (Finset.mem_union_right Λ hm)
    simpa [disjointTripleEquiv, ManyBody.regionUnionEquiv, h1, h2] using
      h ⟨k.1, Finset.mem_union_right (Λ ∪ Γ) k.2⟩ hk
  · have h1 : w.1 ∉ Λ := fun hm ↦ hw (Finset.mem_union_left Γ hm)
    have h2 : w.1 ∉ Γ := fun hm ↦ hw (Finset.mem_union_right Λ hm)
    simp [disjointTripleEquiv, ManyBody.regionUnionEquiv, h1, h2, h]

/-- Inclusion from the last two regions is `Matrix.rightOverlappingLift` in tripartite
coordinates (GNVW, arXiv:0910.3675v2, Lemma `sppcomm`, lines 1225--1230 and 1270--1274). -/
theorem tripartiteLocalAlgebraEquiv_localInclusion_right {d : ℤ → ℕ} {Λ Γ Δ : Finset ℤ}
    (hΛΓ : Disjoint Λ Γ) (hΛΓΔ : Disjoint (Λ ∪ Γ) Δ) (B : LocalAlgebra d (Γ ∪ Δ)) :
    tripartiteLocalAlgebraEquiv hΛΓ hΛΓΔ
        (localInclusion (d := d)
          (by intro i hi; simp only [Finset.mem_union] at hi ⊢; tauto) B) =
      Matrix.rightOverlappingLift (bipartiteLocalAlgebraEquiv
        (hΛΓΔ.mono Finset.subset_union_right (fun _ h ↦ h)) B) := by
  let hΓΔ : Disjoint Γ Δ := hΛΓΔ.mono Finset.subset_union_right (fun _ h ↦ h)
  ext x y
  change CStarMatrix.ofMatrix.symm (localInclusion (d := d) _ B)
      ((disjointTripleEquiv hΛΓ hΛΓΔ).symm x) ((disjointTripleEquiv hΛΓ hΛΓΔ).symm y) =
    (1 : Matrix (Config d Λ) (Config d Λ) ℂ) x.1.1 y.1.1 *
      CStarMatrix.ofMatrix.symm B ((ManyBody.regionUnionEquiv hΓΔ).symm (x.1.2, x.2))
        ((ManyBody.regionUnionEquiv hΓΔ).symm (y.1.2, y.2))
  rw [localInclusion_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  have hL : ∀ (z : (Config d Λ × Config d Γ) × Config d Δ) (i : {v // v ∈ Λ}),
      (disjointTripleEquiv hΛΓ hΛΓΔ).symm z ⟨i.1, Finset.mem_union_left Δ
        (Finset.mem_union_left Γ i.2)⟩ = z.1.1 i := fun z i ↦ by
    simp [disjointTripleEquiv, ManyBody.regionUnionEquiv, i.2]
  have hGD : ∀ (z : (Config d Λ × Config d Γ) × Config d Δ) (w : {v // v ∈ Γ ∪ Δ}),
      (disjointTripleEquiv hΛΓ hΛΓΔ).symm z
          ⟨w.1, by have := w.2; simp only [Finset.mem_union] at this ⊢; tauto⟩ =
        (ManyBody.regionUnionEquiv hΓΔ).symm (z.1.2, z.2) w := fun z w ↦ by
    by_cases hwΓ : w.1 ∈ Γ
    · simp [disjointTripleEquiv, ManyBody.regionUnionEquiv, hwΓ,
        hΛΓ.notMem_of_mem_right_finset hwΓ]
    · have hwΔ : w.1 ∈ Δ := (Finset.mem_union.mp w.2).resolve_left hwΓ
      have hwΛ : w.1 ∉ Λ := fun hm ↦
        hΛΓΔ.notMem_of_mem_right_finset hwΔ (Finset.mem_union_left Γ hm)
      simp [disjointTripleEquiv, ManyBody.regionUnionEquiv, hwΓ, hwΛ]
  refine if_congr ⟨fun h ↦ funext fun i ↦ ?_, fun h w hw ↦ ?_⟩
    (congrArg₂ (CStarMatrix.ofMatrix.symm B) (funext (hGD x)) (funext (hGD y))) rfl
  · have hiΓΔ : i.1 ∉ Γ ∪ Δ := fun hm ↦
      (Finset.mem_union.mp hm).elim (hΛΓ.notMem_of_mem_left_finset i.2)
        (hΛΓΔ.notMem_of_mem_left_finset (Finset.mem_union_left Γ i.2))
    simpa only [hL] using h ⟨i.1, Finset.mem_union_left Δ (Finset.mem_union_left Γ i.2)⟩ hiΓΔ
  · have hwΛ : w.1 ∈ Λ := by
      have hw2 := w.2; simp only [Finset.mem_union] at hw2 hw; tauto
    simpa only [hL x ⟨w.1, hwΛ⟩, hL y ⟨w.1, hwΛ⟩] using congrFun h ⟨w.1, hwΛ⟩

/-! ### Direct-limit local algebra and quasi-local C⋆-algebra -/

private noncomputable abbrev localAlgebraMap (d : ℤ → ℕ) (Λ Γ : Finset ℤ) (h : Λ ⊆ Γ) :
    LocalAlgebra d Λ →⋆ₐ[ℂ] LocalAlgebra d Γ := localInclusion h

instance instDirectedSystemLocalAlgebra (d : ℤ → ℕ) :
    DirectedSystem (LocalAlgebra d) (localAlgebraMap d · · ·) where
  map_self {Λ} A := ManyBody.subregionPlace_self (X := fun y : ℤ ↦ Fin (d y)) (R := Λ) A
  map_map {_} {_} {_} hΛΓ hΓΔ A :=
    ManyBody.subregionPlace_subregionPlace (X := fun y : ℤ ↦ Fin (d y)) hΛΓ hΓΔ A

/-- The algebraic local observable algebra \(\mathcal A_{\mathrm{loc}}(d)\)
(GNVW, arXiv:0910.3675v2, lines 578--588). -/
abbrev AlgebraicLocalAlgebra (d : ℤ → ℕ) :=
  DirectLimit (LocalAlgebra d) (localAlgebraMap d)

/-- Canonical inclusion \(\mathcal A_\Lambda \hookrightarrow \mathcal A_{\mathrm{loc}}(d)\)
(GNVW, arXiv:0910.3675v2, lines 578--588). -/
noncomputable def localObservable (d : ℤ → ℕ) (Λ : Finset ℤ) :
    LocalAlgebra d Λ →⋆ₐ[ℂ] AlgebraicLocalAlgebra d where
  __ := DirectLimit.Algebra.of (LocalAlgebra d) (localAlgebraMap d) Λ
  map_star' A := (DirectLimit.star_def Λ A).symm

@[simp]
theorem localObservable_localInclusion (d : ℤ → ℕ) {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ)
    (A : LocalAlgebra d Λ) :
    localObservable d Γ (localInclusion h A) = localObservable d Λ A :=
  DirectLimit.Algebra.of_f h A

/-- Every finite-region inclusion into \(\mathcal A_{\mathrm{loc}}(d)\) is injective. -/
theorem localObservable_injective (d : ℤ → ℕ) [∀ y, NeZero (d y)] (Λ : Finset ℤ) :
    Function.Injective (localObservable d Λ) :=
  DirectLimit.mk_injective (f := localAlgebraMap d) (fun _ _ h ↦ localInclusion_injective h) Λ

/-- Universal star-algebra homomorphism out of \(\mathcal A_{\mathrm{loc}}(d)\). -/
noncomputable def algebraicLocalAlgebraLift {d : ℤ → ℕ}
    {B : Type*} [Semiring B] [Star B] [Algebra ℂ B]
    (g : (Λ : Finset ℤ) → LocalAlgebra d Λ →⋆ₐ[ℂ] B)
    (hg : ∀ (Λ Γ : Finset ℤ) (h : Λ ⊆ Γ) (A : LocalAlgebra d Λ),
      g Γ (localInclusion h A) = g Λ A) :
    AlgebraicLocalAlgebra d →⋆ₐ[ℂ] B where
  __ := DirectLimit.Algebra.lift (LocalAlgebra d) (localAlgebraMap d) B
    (fun Λ ↦ (g Λ).toAlgHom) hg
  map_star' := DirectLimit.lift_star g fun _ _ h A ↦ (hg _ _ h A).symm

@[simp]
theorem algebraicLocalAlgebraLift_localObservable {d : ℤ → ℕ}
    {B : Type*} [Semiring B] [Star B] [Algebra ℂ B]
    (g : (Λ : Finset ℤ) → LocalAlgebra d Λ →⋆ₐ[ℂ] B)
    (hg : ∀ (Λ Γ : Finset ℤ) (h : Λ ⊆ Γ) (A : LocalAlgebra d Λ),
      g Γ (localInclusion h A) = g Λ A)
    (Λ : Finset ℤ) (A : LocalAlgebra d Λ) :
    algebraicLocalAlgebraLift g hg (localObservable d Λ A) = g Λ A := rfl

/-- Star-algebra homomorphisms from \(\mathcal A_{\mathrm{loc}}(d)\) are determined on finite
regions. -/
theorem algebraicLocalAlgebra_starAlgHom_ext {d : ℤ → ℕ}
    {B : Type*} [Semiring B] [Star B] [Algebra ℂ B]
    {f g : AlgebraicLocalAlgebra d →⋆ₐ[ℂ] B}
    (h : ∀ Λ, f.comp (localObservable d Λ) = g.comp (localObservable d Λ)) : f = g := by
  ext x; induction x using DirectLimit.induction with | _ Λ A => exact DFunLike.congr_fun (h Λ) A

noncomputable instance instNormAlgebraicLocalAlgebra (d : ℤ → ℕ) [∀ y, NeZero (d y)] :
    Norm (AlgebraicLocalAlgebra d) where
  norm := DirectLimit.lift (localAlgebraMap d) (fun _ A ↦ ‖A‖)
    (fun _ _ h A ↦ (localInclusion_norm h A).symm)

noncomputable instance instNormedAddCommGroupAlgebraicLocalAlgebra (d : ℤ → ℕ)
    [∀ y, NeZero (d y)] : NormedAddCommGroup (AlgebraicLocalAlgebra d) :=
  NormedAddCommGroup.ofCore (𝕜 := ℂ)
    { norm_nonneg A := A.induction _ fun _ A ↦ norm_nonneg (E := LocalAlgebra d _) A
      norm_smul c A := A.induction _ fun _ A ↦
        norm_smul (α := ℂ) (β := LocalAlgebra d _) c A
      norm_triangle A B := by
        induction A, B using DirectLimit.induction₂ with
        | _ _ A B => rw [DirectLimit.add_def]; exact norm_add_le (E := LocalAlgebra d _) A B
      norm_eq_zero_iff A := A.induction _ fun Λ A ↦ by
        change ‖A‖ = 0 ↔ localObservable d Λ A = 0
        refine ⟨fun h ↦ by rw [norm_eq_zero.mp h, map_zero], fun h ↦ ?_⟩
        rw [show ‖A‖ = ‖localObservable d Λ A‖ from rfl, h, ← map_zero (localObservable d Λ)]
        exact norm_zero (E := LocalAlgebra d Λ) }

noncomputable instance instNormedRingAlgebraicLocalAlgebra (d : ℤ → ℕ) [∀ y, NeZero (d y)] :
    NormedRing (AlgebraicLocalAlgebra d) where
  dist_eq _ _ := rfl
  norm_mul_le A B := by
    induction A, B using DirectLimit.induction₂ with
    | _ _ A B => rw [DirectLimit.mul_def]; exact norm_mul_le (α := LocalAlgebra d _) A B

noncomputable instance instNormedAlgebraAlgebraicLocalAlgebra (d : ℤ → ℕ) [∀ y, NeZero (d y)] :
    NormedAlgebra ℂ (AlgebraicLocalAlgebra d) where
  norm_smul_le c A := A.induction _ fun _ A ↦ by
    rw [DirectLimit.smul_def]; exact (norm_smul (α := ℂ) (β := LocalAlgebra d _) c A).le

instance instCStarRingAlgebraicLocalAlgebra (d : ℤ → ℕ) [∀ y, NeZero (d y)] :
    CStarRing (AlgebraicLocalAlgebra d) where
  norm_mul_self_le A := A.induction _ fun _ A ↦ by
    rw [DirectLimit.star_def, DirectLimit.mul_def]
    exact (CStarRing.norm_star_mul_self (x := A)).ge

/-- The site-dependent quasi-local C⋆-algebra \(\mathcal A(d)\), the C⋆-norm completion of
\(\mathcal A_{\mathrm{loc}}(d)\) (GNVW, arXiv:0910.3675v2, lines 584--588). -/
abbrev QuasiLocalAlgebra (d : ℤ → ℕ) [∀ y, NeZero (d y)] :=
  UniformSpace.Completion (AlgebraicLocalAlgebra d)

/-- Canonical dense embedding \(\mathcal A_{\mathrm{loc}}(d) \hookrightarrow \mathcal A(d)\). -/
noncomputable def algebraicToQuasiLocal (d : ℤ → ℕ) [∀ y, NeZero (d y)] :
    AlgebraicLocalAlgebra d →⋆ₐ[ℂ] QuasiLocalAlgebra d :=
  UniformSpace.Completion.toComplStarAlgHom

/-- Canonical embedding \(\mathcal A_\Lambda \hookrightarrow \mathcal A(d)\)
(GNVW, arXiv:0910.3675v2, lines 578--588). -/
noncomputable def quasiLocalObservable (d : ℤ → ℕ) [∀ y, NeZero (d y)] (Λ : Finset ℤ) :
    LocalAlgebra d Λ →⋆ₐ[ℂ] QuasiLocalAlgebra d :=
  (algebraicToQuasiLocal d).comp (localObservable d Λ)

/-- Canonical embedding of plain finite-region matrices into \(\mathcal A(d)\). -/
noncomputable def matrixToQuasiLocalObservable (d : ℤ → ℕ) [∀ y, NeZero (d y)] (Λ : Finset ℤ) :
    Matrix (Config d Λ) (Config d Λ) ℂ →⋆ₐ[ℂ] QuasiLocalAlgebra d :=
  (quasiLocalObservable d Λ).comp CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom

/-- Canonical embedding of bipartite finite-region matrices into \(\mathcal A(d)\). -/
noncomputable def bipartiteMatrixToQuasiLocalObservable {d : ℤ → ℕ} [∀ y, NeZero (d y)]
    {Λ Γ : Finset ℤ} (hΛΓ : Disjoint Λ Γ) :
    Matrix (Config d Λ × Config d Γ) (Config d Λ × Config d Γ) ℂ →⋆ₐ[ℂ] QuasiLocalAlgebra d :=
  (quasiLocalObservable d (Λ ∪ Γ)).comp (bipartiteLocalAlgebraEquiv hΛΓ).symm.toStarAlgHom

/-- A quasi-local observable is supported in \(\Lambda\) when it belongs to the range of
\(\mathcal A_\Lambda \hookrightarrow \mathcal A(d)\). -/
def QuasiLocalSupportedIn {d : ℤ → ℕ} [∀ y, NeZero (d y)]
    (x : QuasiLocalAlgebra d) (Λ : Finset ℤ) : Prop :=
  x ∈ Set.range (quasiLocalObservable d Λ)

section QuasiLocalProperties

variable {d : ℤ → ℕ} [∀ y, NeZero (d y)]

@[simp]
theorem norm_quasiLocalObservable (d : ℤ → ℕ) [∀ y, NeZero (d y)] (Λ : Finset ℤ)
    (A : LocalAlgebra d Λ) : ‖quasiLocalObservable d Λ A‖ = ‖A‖ :=
  UniformSpace.Completion.norm_coe (localObservable d Λ A)

/-- Every finite-region embedding into \(\mathcal A(d)\) is an isometry. -/
theorem quasiLocalObservable_isometry (d : ℤ → ℕ) [∀ y, NeZero (d y)] (Λ : Finset ℤ) :
    Isometry (quasiLocalObservable d Λ) :=
  AddMonoidHomClass.isometry_of_norm (quasiLocalObservable d Λ) (norm_quasiLocalObservable d Λ)

/-- Every finite-region embedding into \(\mathcal A(d)\) is injective. -/
theorem quasiLocalObservable_injective (d : ℤ → ℕ) [∀ y, NeZero (d y)] (Λ : Finset ℤ) :
    Function.Injective (quasiLocalObservable d Λ) :=
  (quasiLocalObservable_isometry d Λ).injective

@[simp]
theorem quasiLocalObservable_localInclusion (d : ℤ → ℕ) [∀ y, NeZero (d y)]
    {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) (A : LocalAlgebra d Λ) :
    quasiLocalObservable d Γ (localInclusion h A) = quasiLocalObservable d Λ A := by
  simp only [quasiLocalObservable, StarAlgHom.comp_apply, localObservable_localInclusion]

/-- The union of all finite-region observable algebras is norm dense in \(\mathcal A(d)\). -/
theorem dense_iUnion_range_quasiLocalObservable (d : ℤ → ℕ) [∀ y, NeZero (d y)] :
    Dense (⋃ Λ : Finset ℤ, Set.range (quasiLocalObservable d Λ)) := by
  apply Dense.mono _ UniformSpace.Completion.denseRange_toComplStarAlgHom
  rintro x ⟨A, rfl⟩
  obtain ⟨Λ, a, rfl⟩ := DirectLimit.exists_eq_mk (localAlgebraMap d) A
  exact Set.mem_iUnion.2 ⟨Λ, ⟨a, rfl⟩⟩

theorem quasiLocalObservable_commute_of_disjoint {Λ Γ : Finset ℤ} (hΛΓ : Disjoint Λ Γ)
    (A : LocalAlgebra d Λ) (B : LocalAlgebra d Γ) :
    Commute (quasiLocalObservable d Λ A) (quasiLocalObservable d Γ B) := by
  rw [commute_iff_eq, ← quasiLocalObservable_localInclusion d Finset.subset_union_left A,
    ← quasiLocalObservable_localInclusion d Finset.subset_union_right B, ← map_mul,
    (localInclusion_commute_of_disjoint hΛΓ A B).eq, map_mul]

/-- Quasi-local observables supported on disjoint finite regions commute. -/
theorem QuasiLocalSupportedIn.commute_of_disjoint {x y : QuasiLocalAlgebra d} {Λ Γ : Finset ℤ}
    (hx : QuasiLocalSupportedIn x Λ) (hy : QuasiLocalSupportedIn y Γ) (hΛΓ : Disjoint Λ Γ) :
    Commute x y := by
  obtain ⟨A, rfl⟩ := hx; obtain ⟨B, rfl⟩ := hy
  exact quasiLocalObservable_commute_of_disjoint hΛΓ A B

/-- Left Kronecker embeddings map to canonical left-region embeddings in \(\mathcal A(d)\). -/
theorem bipartiteMatrixToQuasiLocalObservable_leftKroneckerEmbed {Λ Γ : Finset ℤ}
    (hΛΓ : Disjoint Λ Γ) (A : Matrix (Config d Λ) (Config d Λ) ℂ) :
    bipartiteMatrixToQuasiLocalObservable hΛΓ (Matrix.leftKroneckerEmbed A) =
      matrixToQuasiLocalObservable d Λ A := by
  have hi := bipartiteLocalAlgebraEquiv_localInclusion_left hΛΓ (CStarMatrix.ofMatrix A)
  simp only [Equiv.symm_apply_apply] at hi
  change quasiLocalObservable d (Λ ∪ Γ)
    ((bipartiteLocalAlgebraEquiv hΛΓ).symm (Matrix.leftKroneckerEmbed A)) = _
  rw [← hi, StarAlgEquiv.symm_apply_apply, quasiLocalObservable_localInclusion]; rfl

/-- Right Kronecker embeddings map to canonical right-region embeddings in \(\mathcal A(d)\). -/
theorem bipartiteMatrixToQuasiLocalObservable_rightKroneckerEmbed {Λ Γ : Finset ℤ}
    (hΛΓ : Disjoint Λ Γ) (B : Matrix (Config d Γ) (Config d Γ) ℂ) :
    bipartiteMatrixToQuasiLocalObservable hΛΓ (Matrix.rightKroneckerEmbed B) =
      matrixToQuasiLocalObservable d Γ B := by
  have hi := bipartiteLocalAlgebraEquiv_localInclusion_right hΛΓ (CStarMatrix.ofMatrix B)
  simp only [Equiv.symm_apply_apply] at hi
  change quasiLocalObservable d (Λ ∪ Γ)
    ((bipartiteLocalAlgebraEquiv hΛΓ).symm (Matrix.rightKroneckerEmbed B)) = _
  rw [← hi, StarAlgEquiv.symm_apply_apply, quasiLocalObservable_localInclusion]; rfl

/-! ### Even-pair generation and scalar center of \(\mathcal A(d)\) -/

private theorem range_localObservable_mono (d : ℤ → ℕ) {Λ Γ : Finset ℤ} (hΛΓ : Λ ⊆ Γ) :
    (localObservable d Λ).range ≤ (localObservable d Γ).range := by
  rintro _ ⟨a, rfl⟩; exact ⟨localInclusion hΛΓ a, localObservable_localInclusion d hΛΓ a⟩

/-- Disjoint finite-region observable algebras generate the algebra of their union
(GNVW, arXiv:0910.3675v2, lines 592--596). -/
theorem range_localObservable_union (d : ℤ → ℕ) {Λ Γ : Finset ℤ} (hΛΓ : Disjoint Λ Γ) :
    (localObservable d (Λ ∪ Γ)).range =
      (localObservable d Λ).range ⊔ (localObservable d Γ).range := by
  refine le_antisymm ?_ (sup_le (range_localObservable_mono d Finset.subset_union_left)
    (range_localObservable_mono d Finset.subset_union_right))
  rintro _ ⟨a, rfl⟩
  set V : StarSubalgebra ℂ (LocalAlgebra d (Λ ∪ Γ)) :=
    ((localObservable d Λ).range ⊔ (localObservable d Γ).range).comap
      (localObservable d (Λ ∪ Γ)) with hV
  have hleft : (⊤ : StarSubalgebra ℂ (Matrix (Config d Λ) (Config d Λ) ℂ)).map
      (Matrix.leftKroneckerEmbed (n := Config d Γ)) ≤
      V.map (bipartiteLocalAlgebraEquiv hΛΓ).toStarAlgHom := by
    rw [StarSubalgebra.map_le_iff_le_comap]; intro A _
    refine StarSubalgebra.mem_map.mpr
      ⟨localInclusion (d := d) Finset.subset_union_left (CStarMatrix.ofMatrix A), ?_,
        bipartiteLocalAlgebraEquiv_localInclusion_left hΛΓ (CStarMatrix.ofMatrix A)⟩
    rw [hV, StarSubalgebra.mem_comap, localObservable_localInclusion]
    exact (show (localObservable d Λ).range ≤ _ from le_sup_left) ⟨CStarMatrix.ofMatrix A, rfl⟩
  have hright : (⊤ : StarSubalgebra ℂ (Matrix (Config d Γ) (Config d Γ) ℂ)).map
      (Matrix.rightKroneckerEmbed (m := Config d Λ)) ≤
      V.map (bipartiteLocalAlgebraEquiv hΛΓ).toStarAlgHom := by
    rw [StarSubalgebra.map_le_iff_le_comap]; intro B _
    refine StarSubalgebra.mem_map.mpr
      ⟨localInclusion (d := d) Finset.subset_union_right (CStarMatrix.ofMatrix B), ?_,
        bipartiteLocalAlgebraEquiv_localInclusion_right hΛΓ (CStarMatrix.ofMatrix B)⟩
    rw [hV, StarSubalgebra.mem_comap, localObservable_localInclusion]
    exact (show (localObservable d Γ).range ≤ _ from le_sup_right) ⟨CStarMatrix.ofMatrix B, rfl⟩
  have htop : bipartiteLocalAlgebraEquiv hΛΓ a ∈
      (⊤ : StarSubalgebra ℂ (Matrix (Config d Λ) (Config d Λ) ℂ)).map
        (Matrix.leftKroneckerEmbed (n := Config d Γ)) ⊔
      (⊤ : StarSubalgebra ℂ (Matrix (Config d Γ) (Config d Γ) ℂ)).map
        (Matrix.rightKroneckerEmbed (m := Config d Λ)) := by
    have hmem : bipartiteLocalAlgebraEquiv hΛΓ a ∈ Matrix.kroneckerSubmodule
        (⊤ : StarSubalgebra ℂ (Matrix (Config d Λ) (Config d Λ) ℂ)).toSubmodule
        (⊤ : StarSubalgebra ℂ (Matrix (Config d Γ) (Config d Γ) ℂ)).toSubmodule := by
      rw [Matrix.mem_kroneckerSubmodule_iff]
      exact ⟨fun _ _ ↦ StarSubalgebra.mem_top (R := ℂ), fun _ _ ↦ StarSubalgebra.mem_top (R := ℂ)⟩
    rwa [← Matrix.leftKroneckerEmbed_sup_rightKroneckerEmbed_toSubmodule] at hmem
  obtain ⟨b, hbV, hb⟩ := StarSubalgebra.mem_map.mp (sup_le hleft hright htop)
  rw [hV, StarSubalgebra.mem_comap] at hbV
  rwa [(bipartiteLocalAlgebraEquiv hΛΓ).injective hb] at hbV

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
      exact (range_localObservable_mono d (Finset.empty_subset (SpinChain.evenPair 0))).trans
        (le_iSup (fun x : ℤ ↦ (localObservable d (SpinChain.evenPair x)).range) 0)
    | @insert x₀ X' hx₀ ih =>
      have hdisj : Disjoint (SpinChain.evenPair x₀) (X'.biUnion SpinChain.evenPair) := by
        rw [Finset.disjoint_biUnion_right]
        exact fun y hy ↦ SpinChain.disjoint_evenPair_of_ne (by rintro rfl; exact hx₀ hy)
      rw [Finset.biUnion_insert, range_localObservable_union d hdisj]
      exact sup_le (le_iSup (fun x : ℤ ↦ (localObservable d (SpinChain.evenPair x)).range) x₀) ih
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨Λ, a, rfl⟩ := DirectLimit.exists_eq_mk (localAlgebraMap d) z
  exact hbiUnion _ (range_localObservable_mono d (SpinChain.subset_biUnion_evenPair Λ) ⟨a, rfl⟩)

/-- Every central observable of the site-dependent quasi-local C⋆-algebra \(\mathcal A(d)\) is a
unique complex scalar multiple of the identity (GNVW, arXiv:0910.3675v2, Section 7.2, line 1279).
-/
theorem existsUnique_eq_smul_one_of_commute (z : QuasiLocalAlgebra d)
    (hz : ∀ a : QuasiLocalAlgebra d, Commute z a) :
    ∃! c : ℂ, z = c • (1 : QuasiLocalAlgebra d) := by
  classical
  have : Nontrivial (QuasiLocalAlgebra d) := (quasiLocalObservable_injective d ∅).nontrivial
  have hclosed : IsClosed (Set.range (quasiLocalObservable d ∅)) :=
    (quasiLocalObservable_isometry d ∅).isClosedEmbedding.isClosed_range
  have hz_mem : z ∈ Set.range (quasiLocalObservable d ∅) := by
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨w, hw, hzw⟩ := (dense_iUnion_range_quasiLocalObservable d).exists_dist_lt z hε
    obtain ⟨Γ, M, rfl⟩ := Set.mem_iUnion.mp hw
    let dC := Fintype.card (Config d Γ)
    have : NeZero dC := ⟨Fintype.card_ne_zero⟩
    let eC : Config d Γ ≃ ZMod dC :=
      (Fintype.equivFin (Config d Γ)).trans (ZMod.finEquiv dC).toEquiv
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / dC)
    have hζ : IsPrimitiveRoot ζ dC := Complex.isPrimitiveRoot_exp dC (NeZero.ne dC)
    let eMat : Matrix (ZMod dC) (ZMod dC) ℂ ≃⋆ₐ[ℂ] LocalAlgebra d Γ :=
      (Matrix.matrixReindexStarAlgEquiv eC.symm).trans CStarMatrix.ofMatrixStarAlgEquiv
    let φ := (quasiLocalObservable d Γ).comp eMat.toStarAlgHom
    let M₀ := eMat.symm M
    let c : ℂ := M₀.trace / dC
    have htwirl : c • (1 : QuasiLocalAlgebra d) =
        ((dC : ℂ) ^ 2)⁻¹ • ∑ a : ZMod dC, ∑ b : ZMod dC,
          φ (Matrix.weyl ζ a b) * quasiLocalObservable d Γ M * star (φ (Matrix.weyl ζ a b)) := by
      rw [show c • (1 : QuasiLocalAlgebra d) = φ (c • 1) by rw [map_smul, map_one],
        ← Matrix.sum_weyl_conj hζ M₀, map_smul, map_sum]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hM₀ : φ M₀ = quasiLocalObservable d Γ M := by
        change quasiLocalObservable d Γ (eMat (eMat.symm M)) = _
        rw [StarAlgEquiv.apply_symm_apply]
      rw [map_mul, map_mul, ← Matrix.star_eq_conjTranspose, map_star, hM₀]
    have hUunit (a b : ZMod dC) : φ (Matrix.weyl ζ a b) ∈ unitary (QuasiLocalAlgebra d) := by
      have hW := Unitary.mem_iff.mp (Matrix.weyl_mem_unitary hζ a b)
      rw [Unitary.mem_iff]
      exact ⟨by rw [← map_star, ← map_mul, hW.1, map_one],
        by rw [← map_star, ← map_mul, hW.2, map_one]⟩
    have hUnorm (a b : ZMod dC) : ‖φ (Matrix.weyl ζ a b)‖ = 1 :=
      CStarRing.norm_of_mem_unitary (hUunit a b)
    have hUfix (a b : ZMod dC) :
        φ (Matrix.weyl ζ a b) * z * star (φ (Matrix.weyl ζ a b)) = z := by
      rw [(hz (φ (Matrix.weyl ζ a b))).eq.symm, mul_assoc,
        (Unitary.mem_iff.mp (hUunit a b)).2, mul_one]
    have havg : c • (1 : QuasiLocalAlgebra d) - z =
        ((dC : ℂ) ^ 2)⁻¹ • ∑ a : ZMod dC, ∑ b : ZMod dC,
          φ (Matrix.weyl ζ a b) * (quasiLocalObservable d Γ M - z) *
            star (φ (Matrix.weyl ζ a b)) := by
      rw [htwirl]
      have hdC : (dC : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne dC
      have hsumz : ((dC : ℂ) ^ 2)⁻¹ • ∑ _a : ZMod dC, ∑ _b : ZMod dC, z = z := by
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ dC,
          smul_smul]
        rw [show ((dC : ℂ) ^ 2)⁻¹ * ((dC : ℂ) * (dC : ℂ)) = 1 by field_simp, one_smul]
      conv_lhs => rw [← hsumz]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [mul_sub, sub_mul, hUfix]
    refine ⟨quasiLocalObservable d ∅ (c • (1 : LocalAlgebra d ∅)), ⟨_, rfl⟩, ?_⟩
    rw [map_smul, map_one, dist_comm, dist_eq_norm, havg, norm_smul]
    calc
      ‖((dC : ℂ) ^ 2)⁻¹‖ *
          ‖∑ a : ZMod dC, ∑ b : ZMod dC,
            φ (Matrix.weyl ζ a b) * (quasiLocalObservable d Γ M - z) *
              star (φ (Matrix.weyl ζ a b))‖
        ≤ ‖((dC : ℂ) ^ 2)⁻¹‖ *
            ∑ _a : ZMod dC, ∑ _b : ZMod dC, ‖quasiLocalObservable d Γ M - z‖ := by
          gcongr
          refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun a _ ↦
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun b _ ↦ ?_
          calc
            ‖φ (Matrix.weyl ζ a b) * (quasiLocalObservable d Γ M - z) *
                star (φ (Matrix.weyl ζ a b))‖
              ≤ ‖φ (Matrix.weyl ζ a b)‖ * ‖quasiLocalObservable d Γ M - z‖ *
                  ‖star (φ (Matrix.weyl ζ a b))‖ :=
                (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                  (norm_nonneg _))
            _ = ‖quasiLocalObservable d Γ M - z‖ := by rw [norm_star, hUnorm, one_mul, mul_one]
      _ = dist z (quasiLocalObservable d Γ M) := by
          simp only [norm_inv, norm_pow, Complex.norm_natCast, Finset.sum_const,
            Finset.card_univ, ZMod.card, nsmul_eq_mul]
          have hdC : (dC : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne dC
          rw [dist_eq_norm, norm_sub_rev]; field_simp
      _ < ε := hzw
  obtain ⟨A, hA⟩ := hz_mem
  have : Unique (Config d ∅) := by
    change Unique ((y : {y // y ∈ (∅ : Finset ℤ)}) → Fin (d y.1)); infer_instance
  let c : ℂ := CStarMatrix.ofMatrix.symm A default default
  have hAc : A = c • (1 : LocalAlgebra d ∅) := by
    apply CStarMatrix.ext; intro i j
    rw [Subsingleton.elim i default, Subsingleton.elim j default]
    simp [c]
  refine ⟨c, by rw [← hA, hAc, map_smul, map_one], fun c' hc' ↦ ?_⟩
  have hlocal : c' • (1 : LocalAlgebra d ∅) = c • (1 : LocalAlgebra d ∅) :=
    quasiLocalObservable_injective d ∅ <| by
      rw [map_smul, map_one, map_smul, map_one, ← hc', ← hA, hAc, map_smul, map_one]
  simpa using congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm hlocal) default) default

/-- The site-dependent quasi-local C⋆-algebra \(\mathcal A(d)\) is central over \(\mathbb C\)
(GNVW, arXiv:0910.3675v2, line 1279). -/
instance instIsCentralQuasiLocalAlgebra (d : ℤ → ℕ) [∀ y, NeZero (d y)] :
    Algebra.IsCentral ℂ (QuasiLocalAlgebra d) where
  out z hz := by
    rw [Algebra.mem_bot]
    obtain ⟨c, hc, _⟩ := existsUnique_eq_smul_one_of_commute z fun a ↦
      (Subalgebra.mem_center_iff.mp hz a).symm
    exact ⟨c, by simpa only [Algebra.algebraMap_eq_smul_one] using hc.symm⟩

/-- The center of \(\mathcal A(d)\) is its scalar subalgebra (GNVW, arXiv:0910.3675v2, line 1279).
-/
@[simp]
theorem quasiLocalAlgebra_center_eq_bot (d : ℤ → ℕ) [∀ y, NeZero (d y)] :
    Subalgebra.center ℂ (QuasiLocalAlgebra d) = ⊥ :=
  Algebra.IsCentral.center_eq_bot ℂ (QuasiLocalAlgebra d)

/-- Commutation with the automorphic images of all even-pair algebras implies global commutation
(GNVW, arXiv:0910.3675v2, Section 7.2, lines 1276--1287). -/
theorem commute_of_forall_commute_image_evenPair
    (ω : QuasiLocalAlgebra d ≃⋆ₐ[ℂ] QuasiLocalAlgebra d) {z : QuasiLocalAlgebra d}
    (hz : ∀ x : ℤ, ∀ A : LocalAlgebra d (SpinChain.evenPair x),
      Commute z (ω (quasiLocalObservable d (SpinChain.evenPair x) A)))
    (a : QuasiLocalAlgebra d) : Commute z a := by
  let C := StarSubalgebra.centralizer ℂ ({z} : Set (QuasiLocalAlgebra d))
  have hle : (⨆ x : ℤ, (localObservable d (SpinChain.evenPair x)).range) ≤
      C.comap (ω.toStarAlgHom.comp (algebraicToQuasiLocal d)) := by
    refine iSup_le fun x _ ⟨A, hA⟩ ↦ ?_
    rw [← hA]; change ω (quasiLocalObservable d (SpinChain.evenPair x) A) ∈ C
    rw [StarSubalgebra.mem_centralizer_iff]; rintro g rfl
    have hstar := congrArg star (hz x (star A)).eq
    simp only [map_star, star_mul, star_star] at hstar
    exact ⟨(hz x A).eq, hstar.symm⟩
  have hlocal (A : AlgebraicLocalAlgebra d) : ω (algebraicToQuasiLocal d A) ∈ C :=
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

end QuasiLocalProperties

end SiteDependentChain
