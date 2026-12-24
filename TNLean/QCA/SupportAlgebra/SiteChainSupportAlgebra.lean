/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.StarSubalgebra.CommutingProduct
public import QICLean.Algebra.StarSubalgebra.Equiv
public import TNLean.QCA.SupportAlgebra.ChainPairGeometry
public import QICLean.Algebra.Kronecker.SupportAlgebra
public import TNLean.QCA.Automorphism.FiniteLocalRestriction
public import QICLean.Algebra.Matrix.KroneckerEmbed
import QICLean.Algebra.MatrixAlgebra.MatrixAlgHomCentralizer
import QICLean.Algebra.StarSubalgebra.Factor
import QICLean.Algebra.Kronecker.SupportAlgebraCommutant
import TNLean.QCA.QuasiLocal.SiteQuasiLocalCommutant
import Mathlib.Analysis.CStarAlgebra.Hom
import QICLean.Algebra.MatrixAlgebra.SkolemNoether

/-!
# Site-dependent QCA support algebras, factor classification, and adjacent generation

For any nearest-neighbour star-automorphism \(\omega\) of the quasi-local C⋆-algebra
`SpinSystem.QuasiLocalAlgebra X` on \(\mathbb Z\) with arbitrary nonempty finite site alphabets
`X : ℤ → Type*` (subsuming both homogeneous `SpinChain` with `X _ = α` and site-dependent
`SiteDependentChain` with `X y = Fin (d y)`), this file defines the ordered \(L_x \times P_x\)
support algebras
\[
  \mathcal R_{2x} = \operatorname{Spp}_{\mathrm L}(\omega(\mathcal A_{E_x})), \qquad
  \mathcal R_{2x+1} = \operatorname{Spp}_{\mathrm R}(\omega(\mathcal A_{E_x})),
\]
and proves without assuming constant cell dimensions or translation covariance:

1. Pairwise commutation of distinct embedded support algebras \(\mathcal R_y\) and \(\mathcal R_z\).
2. Norm-closed generation of \(\mathcal A(X)\) by the support-algebra family.
3. Scalar centers and positive full-matrix presentations \(\mathcal R_y \cong M_{r(y)}(\mathbb C)\).
4. Both adjacent-generation equalities
   \(\omega(\mathcal A_{E_x}) = \mathcal R_{2x} \vee \mathcal R_{2x+1}\) and
   \(\mathcal R_{2x+1} \vee \mathcal R_{2x+2} = \mathcal A_{P_x}\) (both in the quasi-local
   algebra and in canonical finite matrix coordinates).
5. Both site-dependent matrix-size identities
   \(r(2x) r(2x+1) = |X(2x)| |X(2x+1)|\) and \(r(2x+1) r(2x+2) = |X(2x+1)| |X(2x+2)|\).

## References

* Gross--Nesme--Vogts--Werner, arXiv:0910.3675v2, Section 7.2, equations `a2Supp`, `RR2x`,
  `AARReven`, `AARRodd`, Lemma `sppcomm`, lines 1211--1318.
* Schumacher--Werner, quant-ph/0405174, Section 4.3, lines 1137--1194.
* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2292--2329.
-/

@[expose] public section

open scoped Kronecker

namespace SpinSystem

namespace PropagatesWithin

variable {X : ℤ → Type*} [∀ y, Fintype (X y)] [∀ y, DecidableEq (X y)] [∀ y, Nonempty (X y)]
  {ω : QuasiLocalAlgebra X ≃⋆ₐ[ℂ] QuasiLocalAlgebra X}

/-! ### Finite support algebras and canonical embeddings -/

/-- The finite image \(S_x = \omega(\mathcal A_{E_x})\) in ordered \(L_x \times P_x\) matrix
coordinates (GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1254--1266). -/
noncomputable def evenPairLocalImage
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    StarSubalgebra ℂ
      (Matrix (ManyBody.RegionConfig X (SpinChain.leftPair x) ×
          ManyBody.RegionConfig X (SpinChain.rightPair x))
        (ManyBody.RegionConfig X (SpinChain.leftPair x) ×
          ManyBody.RegionConfig X (SpinChain.rightPair x)) ℂ) :=
  hω.bipartiteLocalRestrictionRange (SpinChain.evenPair x) (SpinChain.leftPair x)
    (SpinChain.rightPair x) (SpinChain.disjoint_leftPair_rightPair x)
    (SpinChain.regionSumset_evenPair x)

/-- Even support algebra
\(\mathcal R_{2x} = \operatorname{Spp}_{\mathrm L}(\omega(\mathcal A_{E_x})) \subseteq
\mathcal A_{L_x}\) (GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1261--1266). -/
noncomputable def evenSupportAlgebra
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    StarSubalgebra ℂ
      (Matrix (ManyBody.RegionConfig X (SpinChain.leftPair x))
        (ManyBody.RegionConfig X (SpinChain.leftPair x)) ℂ) :=
  Matrix.leftSupportAlgebra (evenPairLocalImage hω x)

/-- Odd support algebra
\(\mathcal R_{2x+1} = \operatorname{Spp}_{\mathrm R}(\omega(\mathcal A_{E_x})) \subseteq
\mathcal A_{P_x}\) (GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1261--1266). -/
noncomputable def oddSupportAlgebra
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    StarSubalgebra ℂ
      (Matrix (ManyBody.RegionConfig X (SpinChain.rightPair x))
        (ManyBody.RegionConfig X (SpinChain.rightPair x)) ℂ) :=
  Matrix.rightSupportAlgebra (evenPairLocalImage hω x)

/-- Two-sided support containment
\(\omega(\mathcal A_{E_x}) \subseteq \mathcal R_{2x} \boxtimes \mathcal R_{2x+1}\)
(GNVW, arXiv:0910.3675v2, equation `a2Supp`, lines 1216--1219 and 1276--1278). -/
theorem evenPairLocalImage_le_support_kroneckerSubmodule
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    (evenPairLocalImage hω x).toSubmodule ≤
      Matrix.kroneckerSubmodule (evenSupportAlgebra hω x).toSubmodule
        (oddSupportAlgebra hω x).toSubmodule :=
  Matrix.le_support_kroneckerSubmodule (evenPairLocalImage hω x)

/-- Canonical quasi-local embedding of \(\mathcal R_{2x} \subseteq \mathcal A_{L_x}\). -/
noncomputable def embeddedEvenSupportAlgebra
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    StarSubalgebra ℂ (QuasiLocalAlgebra X) :=
  (evenSupportAlgebra hω x).map (matrixToQuasiLocalObservable X (SpinChain.leftPair x))

/-- Canonical quasi-local embedding of \(\mathcal R_{2x+1} \subseteq \mathcal A_{P_x}\). -/
noncomputable def embeddedOddSupportAlgebra
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    StarSubalgebra ℂ (QuasiLocalAlgebra X) :=
  (oddSupportAlgebra hω x).map (matrixToQuasiLocalObservable X (SpinChain.rightPair x))

/-- Unified site-indexed embedded support-algebra family \((\mathcal R_y)_{y \in \mathbb Z}\)
(GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1261--1274). -/
noncomputable def embeddedSupportAlgebra
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (y : ℤ) :
    StarSubalgebra ℂ (QuasiLocalAlgebra X) :=
  if y % 2 = 0 then embeddedEvenSupportAlgebra hω (y / 2)
  else embeddedOddSupportAlgebra hω (y / 2)

@[simp]
theorem embeddedSupportAlgebra_even (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    embeddedSupportAlgebra hω (2 * x) = embeddedEvenSupportAlgebra hω x := by
  simp [embeddedSupportAlgebra]

@[simp]
theorem embeddedSupportAlgebra_odd (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    embeddedSupportAlgebra hω (2 * x + 1) = embeddedOddSupportAlgebra hω x := by
  rw [embeddedSupportAlgebra]
  simp only [Int.mul_add_emod_self_left, Int.one_emod_two, one_ne_zero, ↓reduceIte]
  congr 1; omega

/-- Every element of \(\mathcal R_{2x}\) is supported in \(L_x\). -/
theorem embeddedSupportAlgebra_even_supportedIn
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ)
    {r : QuasiLocalAlgebra X} (hr : r ∈ embeddedSupportAlgebra hω (2 * x)) :
    QuasiLocalSupportedIn r (SpinChain.leftPair x) := by
  rw [embeddedSupportAlgebra_even, embeddedEvenSupportAlgebra, StarSubalgebra.mem_map] at hr
  rcases hr with ⟨a, _, rfl⟩
  exact ⟨CStarMatrix.ofMatrixStarAlgEquiv a, rfl⟩

/-- Every element of \(\mathcal R_{2x+1}\) is supported in \(P_x\). -/
theorem embeddedSupportAlgebra_odd_supportedIn
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ)
    {r : QuasiLocalAlgebra X} (hr : r ∈ embeddedSupportAlgebra hω (2 * x + 1)) :
    QuasiLocalSupportedIn r (SpinChain.rightPair x) := by
  rw [embeddedSupportAlgebra_odd, embeddedOddSupportAlgebra, StarSubalgebra.mem_map] at hr
  rcases hr with ⟨a, _, rfl⟩
  exact ⟨CStarMatrix.ofMatrixStarAlgEquiv a, rfl⟩

/-- Every element of \(\mathcal R_y\) is supported in its physical two-site region
(GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1261--1274). -/
theorem embeddedSupportAlgebra_supportedIn
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (y : ℤ)
    {r : QuasiLocalAlgebra X} (hr : r ∈ embeddedSupportAlgebra hω y) :
    QuasiLocalSupportedIn r (SpinChain.supportRegion y) := by
  by_cases hy : y % 2 = 0
  · have hrepl : y = 2 * (y / 2) := by omega
    rw [hrepl, SpinChain.supportRegion_even]
    exact embeddedSupportAlgebra_even_supportedIn hω (y / 2) (hrepl ▸ hr)
  · have hrepl : y = 2 * (y / 2) + 1 := by omega
    rw [hrepl, SpinChain.supportRegion_odd]
    exact embeddedSupportAlgebra_odd_supportedIn hω (y / 2) (hrepl ▸ hr)

/-! ### Pairwise commutation and norm-closed generation -/

private lemma transport_bipartiteRange_left
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) {Λ Γ Γ' Δ : Finset ℤ} (q : Γ = Γ')
    (hΓΔ : Disjoint Γ Δ) (hΓ'Δ : Disjoint Γ' Δ)
    (hT : SpinChain.regionSumset Λ (Finset.Icc (-1) 1) = Γ ∪ Δ)
    (hT' : SpinChain.regionSumset Λ (Finset.Icc (-1) 1) = Γ' ∪ Δ) :
    q.symm ▸ (hω.bipartiteLocalRestrictionRange Λ Γ' Δ hΓ'Δ hT') =
      hω.bipartiteLocalRestrictionRange Λ Γ Δ hΓΔ hT := by
  subst Γ'; rfl

omit [∀ y, Nonempty (X y)] in
private lemma transport_leftSupportAlgebra {Γ Γ' Δ : Finset ℤ} (q : Γ = Γ')
    (S : StarSubalgebra ℂ (Matrix (ManyBody.RegionConfig X Γ' × ManyBody.RegionConfig X Δ)
      (ManyBody.RegionConfig X Γ' × ManyBody.RegionConfig X Δ) ℂ)) :
    q.symm ▸ Matrix.leftSupportAlgebra S = Matrix.leftSupportAlgebra (q.symm ▸ S) := by
  subst Γ'; rfl

omit [∀ y, Nonempty (X y)] in
private lemma transport_matrix_mem {Γ Γ' : Finset ℤ} (q : Γ = Γ')
    (S : StarSubalgebra ℂ (Matrix (ManyBody.RegionConfig X Γ') (ManyBody.RegionConfig X Γ') ℂ))
    {M : Matrix (ManyBody.RegionConfig X Γ') (ManyBody.RegionConfig X Γ') ℂ} (hM : M ∈ S) :
    q.symm ▸ M ∈ q.symm ▸ S := by
  subst Γ'; exact hM

private lemma matrixToQuasiLocalObservable_transport {Γ Γ' : Finset ℤ} (q : Γ = Γ')
    (M : Matrix (ManyBody.RegionConfig X Γ') (ManyBody.RegionConfig X Γ') ℂ) :
    matrixToQuasiLocalObservable X Γ (q.symm ▸ M) = matrixToQuasiLocalObservable X Γ' M := by
  subst Γ'; rfl

private lemma map_transport_matrixSubalgebra {Λ Γ : Finset ℤ} (h : Λ = Γ)
    (S : StarSubalgebra ℂ (Matrix (ManyBody.RegionConfig X Γ) (ManyBody.RegionConfig X Γ) ℂ)) :
    (h.symm ▸ S).map (matrixToQuasiLocalObservable X Λ) =
      S.map (matrixToQuasiLocalObservable X Γ) := by
  subst Γ; rfl

/-- Adjacent odd and next-even embedded support algebras commute elementwise
(GNVW, arXiv:0910.3675v2, Lemma `sppcomm`). -/
theorem embeddedOddSupport_commute_embeddedEvenSupport_add_one
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    ∀ A ∈ embeddedOddSupportAlgebra hω x,
      ∀ B ∈ embeddedEvenSupportAlgebra hω (x + 1), Commute A B := by
  let hLP := SpinChain.disjoint_leftPair_rightPair x
  let hT := SpinChain.disjoint_leftPair_union_rightPair_rightPair_add_one x
  let hPR : Disjoint (SpinChain.rightPair x) (SpinChain.rightPair (x + 1)) :=
    hT.mono Finset.subset_union_right (fun _ h ↦ h)
  have hNext : SpinChain.regionSumset (SpinChain.evenPair (x + 1)) (Finset.Icc (-1) 1) =
      SpinChain.rightPair x ∪ SpinChain.rightPair (x + 1) := by
    rw [SpinChain.regionSumset_evenPair, ← SpinChain.rightPair_eq_leftPair_add_one x]
  let S₂ := hω.bipartiteLocalRestrictionRange (SpinChain.evenPair (x + 1))
    (SpinChain.rightPair x) (SpinChain.rightPair (x + 1)) hPR hNext
  have hOverlap : ∀ ⦃A⦄, A ∈ evenPairLocalImage hω x → ∀ ⦃B⦄, B ∈ S₂ →
      Matrix.leftOverlappingLift A * Matrix.rightOverlappingLift B =
        Matrix.rightOverlappingLift B * Matrix.leftOverlappingLift A := by
    rintro _ ⟨_, ⟨A₀, rfl⟩, rfl⟩ _ ⟨_, ⟨B₀, rfl⟩, rfl⟩
    change Matrix.leftOverlappingLift
        (bipartiteLocalAlgebraEquiv hLP
          (hω.localRestrictionTo (SpinChain.regionSumset_evenPair x) A₀)) *
      Matrix.rightOverlappingLift
        (bipartiteLocalAlgebraEquiv hPR (hω.localRestrictionTo hNext B₀)) =
      Matrix.rightOverlappingLift
        (bipartiteLocalAlgebraEquiv hPR (hω.localRestrictionTo hNext B₀)) *
      Matrix.leftOverlappingLift
        (bipartiteLocalAlgebraEquiv hLP
          (hω.localRestrictionTo (SpinChain.regionSumset_evenPair x) A₀))
    rw [← tripartiteLocalAlgebraEquiv_localInclusion_left (X := X) hLP hT,
      ← tripartiteLocalAlgebraEquiv_localInclusion_right (X := X) hLP hT,
      ← map_mul, ← map_mul]
    refine congrArg _ (quasiLocalObservable_injective X _ ?_)
    rw [map_mul, map_mul, quasiLocalObservable_localInclusion, quasiLocalObservable_localInclusion,
      hω.quasiLocalObservable_localRestrictionTo, hω.quasiLocalObservable_localRestrictionTo,
      ← map_mul, ← map_mul]
    exact congrArg ω (quasiLocalObservable_commute_of_disjoint
      (SpinChain.disjoint_evenPair_of_ne (by omega : x ≠ x + 1)) A₀ B₀).eq
  rintro _ ⟨R, hR, rfl⟩ _ ⟨L, hL, rfl⟩
  have hLcast : (SpinChain.rightPair_eq_leftPair_add_one x).symm ▸ L ∈
      Matrix.leftSupportAlgebra S₂ := by
    have h1 := transport_matrix_mem (X := X) (SpinChain.rightPair_eq_leftPair_add_one x)
      (evenSupportAlgebra hω (x + 1)) hL
    rw [evenSupportAlgebra,
      transport_leftSupportAlgebra (X := X) (SpinChain.rightPair_eq_leftPair_add_one x),
      evenPairLocalImage, transport_bipartiteRange_left hω
        (SpinChain.rightPair_eq_leftPair_add_one x) hPR
        (SpinChain.disjoint_leftPair_rightPair (x + 1)) hNext
        (SpinChain.regionSumset_evenPair (x + 1))] at h1
    exact h1
  have hComm : Commute R ((SpinChain.rightPair_eq_leftPair_add_one x).symm ▸ L) :=
    Matrix.supportAlgebras_commute_of_overlappingLifts_commute
      (evenPairLocalImage hω x) S₂ hOverlap R hR _ hLcast
  change Commute (matrixToQuasiLocalObservable X (SpinChain.rightPair x) R)
    (matrixToQuasiLocalObservable X (SpinChain.leftPair (x + 1)) L)
  rw [← matrixToQuasiLocalObservable_transport (SpinChain.rightPair_eq_leftPair_add_one x) L]
  exact hComm.map (matrixToQuasiLocalObservable X (SpinChain.rightPair x))

/-- Distinct members of the site-indexed support-algebra family commute elementwise
(GNVW, arXiv:0910.3675v2, Lemma `sppcomm` and lines 1270--1274). -/
theorem embeddedSupportAlgebra_pairwise_commute
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) :
    Pairwise fun y z : ℤ ↦
      ∀ A ∈ embeddedSupportAlgebra hω y,
        ∀ B ∈ embeddedSupportAlgebra hω z, Commute A B := by
  intro y z hyz A hA B hB
  rcases SpinChain.supportRegion_disjoint_or_consecutive hyz with
    hdisj | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  · exact (embeddedSupportAlgebra_supportedIn hω y hA).commute_of_disjoint
      (embeddedSupportAlgebra_supportedIn hω z hB) hdisj
  · rw [embeddedSupportAlgebra_odd] at hA
    rw [show 2 * x + 2 = 2 * (x + 1) by ring, embeddedSupportAlgebra_even] at hB
    exact embeddedOddSupport_commute_embeddedEvenSupport_add_one hω x A hA B hB
  · rw [show 2 * x + 2 = 2 * (x + 1) by ring, embeddedSupportAlgebra_even] at hA
    rw [embeddedSupportAlgebra_odd] at hB
    exact (embeddedOddSupport_commute_embeddedEvenSupport_add_one hω x B hB A hA).symm

/-- Algebraic join \(\bigvee_{y \in \mathbb Z} \mathcal R_y\) inside \(\mathcal A(X)\)
(GNVW, arXiv:0910.3675v2, lines 1276--1279). -/
noncomputable def supportAlgebraJoin (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) :
    StarSubalgebra ℂ (QuasiLocalAlgebra X) :=
  ⨆ y : ℤ, embeddedSupportAlgebra hω y

theorem embeddedEvenSupportAlgebra_le_supportAlgebraJoin
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    embeddedEvenSupportAlgebra hω x ≤ supportAlgebraJoin hω := by
  rw [supportAlgebraJoin, ← embeddedSupportAlgebra_even hω x]
  exact le_iSup (fun y : ℤ ↦ embeddedSupportAlgebra hω y) (2 * x)

theorem embeddedOddSupportAlgebra_le_supportAlgebraJoin
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    embeddedOddSupportAlgebra hω x ≤ supportAlgebraJoin hω := by
  rw [supportAlgebraJoin, ← embeddedSupportAlgebra_odd hω x]
  exact le_iSup (fun y : ℤ ↦ embeddedSupportAlgebra hω y) (2 * x + 1)

/-- Every automorphic even-pair image \(\omega(\mathcal A_{E_x})\) lies in
\(\mathcal R_{2x} \vee \mathcal R_{2x+1}\) (GNVW, arXiv:0910.3675v2, lines 1276--1278). -/
theorem quasiLocalObservable_evenPair_mem_adjacentSupportJoin
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ)
    (A : LocalAlgebra X (SpinChain.evenPair x)) :
    ω (quasiLocalObservable X (SpinChain.evenPair x) A) ∈
      embeddedEvenSupportAlgebra hω x ⊔ embeddedOddSupportAlgebra hω x := by
  let hLP := SpinChain.disjoint_leftPair_rightPair x
  let b := hω.localRestrictionTo (SpinChain.regionSumset_evenPair x) A
  let M := bipartiteLocalAlgebraEquiv hLP b
  have hMjoin : M ∈ (evenSupportAlgebra hω x).map
        (Matrix.leftKroneckerEmbed (n := ManyBody.RegionConfig X (SpinChain.rightPair x))) ⊔
      (oddSupportAlgebra hω x).map
        (Matrix.rightKroneckerEmbed (m := ManyBody.RegionConfig X (SpinChain.leftPair x))) := by
    have hcontain := evenPairLocalImage_le_support_kroneckerSubmodule hω x ⟨b, ⟨A, rfl⟩, rfl⟩
    rwa [← Matrix.leftKroneckerEmbed_sup_rightKroneckerEmbed_toSubmodule] at hcontain
  let J := embeddedEvenSupportAlgebra hω x ⊔ embeddedOddSupportAlgebra hω x
  let φ := bipartiteMatrixToQuasiLocalObservable (X := X) hLP
  have hleft : (evenSupportAlgebra hω x).map
      (Matrix.leftKroneckerEmbed (n := ManyBody.RegionConfig X (SpinChain.rightPair x))) ≤
      J.comap φ := by
    rw [StarSubalgebra.map_le_iff_le_comap]; intro a ha
    change φ (Matrix.leftKroneckerEmbed a) ∈ J
    rw [bipartiteMatrixToQuasiLocalObservable_leftKroneckerEmbed]
    exact (show embeddedEvenSupportAlgebra hω x ≤ J from le_sup_left) ⟨a, ha, rfl⟩
  have hright : (oddSupportAlgebra hω x).map
      (Matrix.rightKroneckerEmbed (m := ManyBody.RegionConfig X (SpinChain.leftPair x))) ≤
      J.comap φ := by
    rw [StarSubalgebra.map_le_iff_le_comap]; intro a ha
    change φ (Matrix.rightKroneckerEmbed a) ∈ J
    rw [bipartiteMatrixToQuasiLocalObservable_rightKroneckerEmbed]
    exact (show embeddedOddSupportAlgebra hω x ≤ J from le_sup_right) ⟨a, ha, rfl⟩
  have hφM : φ M = ω (quasiLocalObservable X (SpinChain.evenPair x) A) := by
    change quasiLocalObservable X (SpinChain.leftPair x ∪ SpinChain.rightPair x)
      ((bipartiteLocalAlgebraEquiv hLP).symm (bipartiteLocalAlgebraEquiv hLP b)) = _
    rw [StarAlgEquiv.symm_apply_apply]
    exact hω.quasiLocalObservable_localRestrictionTo (SpinChain.regionSumset_evenPair x) A
  rw [← hφM]
  exact sup_le hleft hright hMjoin

theorem quasiLocalObservable_evenPair_mem_supportAlgebraJoin
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ)
    (A : LocalAlgebra X (SpinChain.evenPair x)) :
    ω (quasiLocalObservable X (SpinChain.evenPair x) A) ∈ supportAlgebraJoin hω :=
  (sup_le (embeddedEvenSupportAlgebra_le_supportAlgebraJoin hω x)
    (embeddedOddSupportAlgebra_le_supportAlgebraJoin hω x))
    (quasiLocalObservable_evenPair_mem_adjacentSupportJoin hω x A)

theorem algebraicToQuasiLocal_mem_supportAlgebraJoin
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (A : AlgebraicLocalAlgebra X) :
    ω (algebraicToQuasiLocal X A) ∈ supportAlgebraJoin hω := by
  have hle : (⨆ x : ℤ, (localObservable X (SpinChain.evenPair x)).range) ≤
      (supportAlgebraJoin hω).comap (ω.toStarAlgHom.comp (algebraicToQuasiLocal X)) := by
    refine iSup_le fun x _ ⟨a, ha⟩ ↦ ?_
    rw [← ha]
    exact quasiLocalObservable_evenPair_mem_supportAlgebraJoin hω x a
  exact hle (by rw [iSup_range_localObservable_evenPair]; exact StarSubalgebra.mem_top)

/-- Norm-closed generation: the support algebras generate \(\mathcal A(X)\)
(GNVW, arXiv:0910.3675v2, lines 1276--1279). -/
theorem supportAlgebraJoin_topologicalClosure_eq_top
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) :
    (supportAlgebraJoin hω).topologicalClosure = ⊤ := by
  have hcont : Continuous (ω : QuasiLocalAlgebra X → QuasiLocalAlgebra X) :=
    (NonUnitalStarAlgHom.isometry ω.toStarAlgHom ω.injective).continuous
  refine SetLike.coe_injective ?_
  rw [StarSubalgebra.topologicalClosure_coe, StarSubalgebra.coe_top]
  refine Set.eq_univ_of_univ_subset fun z _ ↦ ?_
  simpa only [StarAlgEquiv.apply_symm_apply] using
    isClosed_property (denseRange_algebraicToQuasiLocal X)
      (p := fun x ↦ ω x ∈ closure (supportAlgebraJoin hω : Set (QuasiLocalAlgebra X)))
      (isClosed_closure.preimage hcont)
      (fun A ↦ subset_closure (algebraicToQuasiLocal_mem_supportAlgebraJoin hω A)) (ω.symm z)

/-- An observable commuting with every site-indexed support algebra commutes globally
(GNVW, arXiv:0910.3675v2, lines 1279--1282). -/
theorem commute_of_forall_commute_embeddedSupportAlgebra
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) {z : QuasiLocalAlgebra X}
    (hz : ∀ y : ℤ, ∀ r ∈ embeddedSupportAlgebra hω y, Commute z r)
    (a : QuasiLocalAlgebra X) : Commute z a := by
  have hle : supportAlgebraJoin hω ≤
      StarSubalgebra.centralizer ℂ ({z} : Set (QuasiLocalAlgebra X)) := by
    rw [supportAlgebraJoin]
    refine iSup_le fun y r hr ↦ ?_
    rw [StarSubalgebra.mem_centralizer_iff]; rintro g rfl
    have hstar := congrArg star (hz y (star r) (star_mem hr)).eq
    simp only [star_mul, star_star] at hstar
    exact ⟨(hz y r hr).eq, hstar.symm⟩
  have hclosed : IsClosed
      ((StarSubalgebra.centralizer ℂ ({z} : Set (QuasiLocalAlgebra X)) :
        Set (QuasiLocalAlgebra X))) := by
    rw [StarSubalgebra.coe_centralizer]; exact Set.isClosed_centralizer _
  have hall := StarSubalgebra.topologicalClosure_minimal hle hclosed
  rw [supportAlgebraJoin_topologicalClosure_eq_top hω] at hall
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp (hall (StarSubalgebra.mem_top (x := a))) z
    rfl).1

/-! ### Scalar centers and positive full-matrix factor classification -/

private theorem commute_of_mem_sup {S T : StarSubalgebra ℂ (QuasiLocalAlgebra X)}
    {z w : QuasiLocalAlgebra X}
    (hS : ∀ r ∈ S, Commute z r) (hT : ∀ r ∈ T, Commute z r) (hw : w ∈ S ⊔ T) :
    Commute z w := by
  have hle (U : StarSubalgebra ℂ (QuasiLocalAlgebra X)) (hU : ∀ r ∈ U, Commute z r) :
      U ≤ StarSubalgebra.centralizer ℂ ({z} : Set (QuasiLocalAlgebra X)) := by
    intro r hr; rw [StarSubalgebra.mem_centralizer_iff]; rintro g rfl
    have hstar := congrArg star (hU (star r) (star_mem hr)).eq
    simp only [star_mul, star_star] at hstar
    exact ⟨(hU r hr).eq, hstar.symm⟩
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp ((sup_le (hle S hS) (hle T hT)) hw) z rfl).1

/-- Distinct adjacent support joins \(\mathcal R_{2x} \vee \mathcal R_{2x+1}\) and
\(\mathcal R_{2y} \vee \mathcal R_{2y+1}\) commute (GNVW, arXiv:0910.3675v2, lines 1276--1287). -/
theorem adjacentSupportJoin_commute
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x y : ℤ) (hxy : x ≠ y)
    {z w : QuasiLocalAlgebra X}
    (hz : z ∈ embeddedEvenSupportAlgebra hω x ⊔ embeddedOddSupportAlgebra hω x)
    (hw : w ∈ embeddedEvenSupportAlgebra hω y ⊔ embeddedOddSupportAlgebra hω y) :
    Commute z w := by
  have hz' : z ∈ embeddedSupportAlgebra hω (2 * x) ⊔ embeddedSupportAlgebra hω (2 * x + 1) := by
    simpa only [embeddedSupportAlgebra_even, embeddedSupportAlgebra_odd] using hz
  have hw' : w ∈ embeddedSupportAlgebra hω (2 * y) ⊔ embeddedSupportAlgebra hω (2 * y + 1) := by
    simpa only [embeddedSupportAlgebra_even, embeddedSupportAlgebra_odd] using hw
  apply commute_of_mem_sup (hw := hw') <;>
  · intro r hr; apply Commute.symm; apply commute_of_mem_sup (hw := hz')
    · exact fun s hs ↦ (embeddedSupportAlgebra_pairwise_commute hω (by omega) s hs r hr).symm
    · exact fun s hs ↦ (embeddedSupportAlgebra_pairwise_commute hω (by omega) s hs r hr).symm

/-- An element of \(\mathcal R_{2x} \vee \mathcal R_{2x+1}\) commuting with
\(\omega(\mathcal A_{E_x})\) is scalar (GNVW, arXiv:0910.3675v2, lines 1276--1287). -/
theorem existsUnique_eq_smul_one_of_mem_adjacentSupportJoin_commute_image
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) (z : QuasiLocalAlgebra X)
    (hz : z ∈ embeddedEvenSupportAlgebra hω x ⊔ embeddedOddSupportAlgebra hω x)
    (hcomm : ∀ A : LocalAlgebra X (SpinChain.evenPair x),
      Commute z (ω (quasiLocalObservable X (SpinChain.evenPair x) A))) :
    ∃! c : ℂ, z = c • (1 : QuasiLocalAlgebra X) :=
  existsUnique_eq_smul_one_of_commute z <|
    commute_of_forall_commute_image_evenPair ω fun y A ↦ by
      by_cases hyx : y = x
      · subst y; exact hcomm A
      · exact adjacentSupportJoin_commute hω x y (Ne.symm hyx) hz
          (quasiLocalObservable_evenPair_mem_adjacentSupportJoin hω y A)

/-- An observable supported in \(P_x\) commuting with both \(\mathcal R_{2x+1}\) and
\(\mathcal R_{2x+2}\) is scalar (GNVW, arXiv:0910.3675v2, lines 1306--1315). -/
theorem existsUnique_eq_smul_one_of_supported_rightPair_commute_supports
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) (z : QuasiLocalAlgebra X)
    (hz : QuasiLocalSupportedIn z (SpinChain.rightPair x))
    (hO : ∀ r ∈ embeddedOddSupportAlgebra hω x, Commute z r)
    (hE : ∀ r ∈ embeddedEvenSupportAlgebra hω (x + 1), Commute z r) :
    ∃! c : ℂ, z = c • (1 : QuasiLocalAlgebra X) :=
  existsUnique_eq_smul_one_of_commute z <|
    commute_of_forall_commute_embeddedSupportAlgebra hω fun y u hu ↦ by
      by_cases hyO : y = 2 * x + 1
      · subst y; exact hO u (by simpa only [embeddedSupportAlgebra_odd] using hu)
      by_cases hyE : y = 2 * (x + 1)
      · subst y; exact hE u (by simpa only [embeddedSupportAlgebra_even] using hu)
      have hdisj : Disjoint (SpinChain.rightPair x) (SpinChain.supportRegion y) := by
        rcases SpinChain.supportRegion_disjoint_or_consecutive (Ne.symm hyO)
          with h | ⟨u', hu', huy⟩ | ⟨u', huy, hu'⟩
        · simpa only [SpinChain.supportRegion_odd] using h
        · omega
        · omega
      exact hz.commute_of_disjoint (embeddedSupportAlgebra_supportedIn hω y hu) hdisj

/-- Every embedded support algebra \(\mathcal R_y\) has scalar center
(GNVW, arXiv:0910.3675v2, lines 1276--1282). -/
theorem embeddedSupportAlgebra_isCentral
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (y : ℤ) :
    Algebra.IsCentral ℂ ↥(embeddedSupportAlgebra hω y) where
  out z hz := by
    have hcomm (a : QuasiLocalAlgebra X) : Commute (z : QuasiLocalAlgebra X) a := by
      apply commute_of_forall_commute_embeddedSupportAlgebra hω
      intro t r hr
      by_cases hty : t = y
      · subst t
        exact congrArg Subtype.val ((Subalgebra.mem_center_iff.mp hz) ⟨r, hr⟩).symm
      · exact embeddedSupportAlgebra_pairwise_commute hω (Ne.symm hty) z z.property r hr
    obtain ⟨c, hc, _⟩ := existsUnique_eq_smul_one_of_commute (z : QuasiLocalAlgebra X) hcomm
    rw [Algebra.mem_bot]
    refine ⟨c, Subtype.ext ?_⟩
    change algebraMap ℂ (QuasiLocalAlgebra X) c = (z : QuasiLocalAlgebra X)
    simpa only [Algebra.algebraMap_eq_smul_one] using hc.symm

private theorem finiteSupportAlgebra_isCentral
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1))
    (Λ : Finset ℤ)
    (S : StarSubalgebra ℂ (Matrix (ManyBody.RegionConfig X Λ) (ManyBody.RegionConfig X Λ) ℂ))
    (y : ℤ) (hS : S.map (matrixToQuasiLocalObservable X Λ) = embeddedSupportAlgebra hω y) :
    Algebra.IsCentral ℂ ↥S := by
  let f := matrixToQuasiLocalObservable X Λ
  have hf : Function.Injective f :=
    (quasiLocalObservable_injective X Λ).comp CStarMatrix.ofMatrixStarAlgEquiv.injective
  let e := S.toSubalgebra.equivMapOfInjective f.toAlgHom hf
  let : Algebra.IsCentral ℂ ↥(S.toSubalgebra.map f.toAlgHom) := by
    change Algebra.IsCentral ℂ ↥(S.map f); rw [hS]; exact embeddedSupportAlgebra_isCentral hω y
  exact Algebra.IsCentral.of_algEquiv ℂ _ _ e.symm

/-- The finite even support algebra \(\mathcal R_{2x}\) has scalar center
(GNVW, arXiv:0910.3675v2, lines 1278--1282). -/
theorem evenSupportAlgebra_isCentral
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    Algebra.IsCentral ℂ ↥(evenSupportAlgebra hω x) :=
  finiteSupportAlgebra_isCentral hω (SpinChain.leftPair x) (evenSupportAlgebra hω x) (2 * x)
    (embeddedSupportAlgebra_even hω x).symm

/-- The finite odd support algebra \(\mathcal R_{2x+1}\) has scalar center
(GNVW, arXiv:0910.3675v2, lines 1278--1282). -/
theorem oddSupportAlgebra_isCentral
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    Algebra.IsCentral ℂ ↥(oddSupportAlgebra hω x) :=
  finiteSupportAlgebra_isCentral hω (SpinChain.rightPair x) (oddSupportAlgebra hω x) (2 * x + 1)
    (embeddedSupportAlgebra_odd hω x).symm

/-- Each even support factor \(\mathcal R_{2x}\) is star-isomorphic to a full matrix algebra
\(M_r(\mathbb C)\) of positive size \(r \ge 1\) (GNVW, arXiv:0910.3675v2, lines 1278--1282). -/
theorem exists_evenSupportAlgebra_matrix
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    ∃ (r : ℕ) (_ : NeZero r),
      Nonempty (↥(evenSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ) := by
  let : Algebra.IsCentral ℂ ↥(evenSupportAlgebra hω x) := evenSupportAlgebra_isCentral hω x
  exact StarSubalgebra.exists_starAlgEquiv_matrix_of_isCentral (evenSupportAlgebra hω x)

/-- Each odd support factor \(\mathcal R_{2x+1}\) is star-isomorphic to a full matrix algebra
\(M_r(\mathbb C)\) of positive size \(r \ge 1\) (GNVW, arXiv:0910.3675v2, lines 1278--1282). -/
theorem exists_oddSupportAlgebra_matrix
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    ∃ (r : ℕ) (_ : NeZero r),
      Nonempty (↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ) := by
  let : Algebra.IsCentral ℂ ↥(oddSupportAlgebra hω x) := oddSupportAlgebra_isCentral hω x
  exact StarSubalgebra.exists_starAlgEquiv_matrix_of_isCentral (oddSupportAlgebra hω x)

/-- Coherent positive site-indexed full-matrix presentations for all support factors
(GNVW, arXiv:0910.3675v2, lines 1278--1282). -/
theorem exists_supportAlgebra_matrixSizes
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) :
    ∃ r : ℤ → ℕ, (∀ y, NeZero (r y)) ∧
      (∀ x, Nonempty (↥(evenSupportAlgebra hω x) ≃⋆ₐ[ℂ]
        Matrix (Fin (r (2 * x))) (Fin (r (2 * x))) ℂ)) ∧
      (∀ x, Nonempty (↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ]
        Matrix (Fin (r (2 * x + 1))) (Fin (r (2 * x + 1))) ℂ)) := by
  classical
  choose rE hE eE using exists_evenSupportAlgebra_matrix hω
  choose rO hO eO using exists_oddSupportAlgebra_matrix hω
  let r : ℤ → ℕ := fun y ↦ if y % 2 = 0 then rE (y / 2) else rO (y / 2)
  have hr : ∀ y, NeZero (r y) := fun y ↦ by dsimp only [r]; split_ifs; exacts [hE _, hO _]
  have hrE (x : ℤ) : r (2 * x) = rE x := by simp [r]
  have hrO (x : ℤ) : r (2 * x + 1) = rO x := by
    dsimp only [r]; split_ifs with h
    · omega
    · congr 1; omega
  refine ⟨r, hr, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hrE]; exact eE x
  · rw [hrO]; exact eO x

/-! ### Both adjacent-generation equalities and matrix-size identities -/

private noncomputable def localAlgebraMatrixEquiv (X : ℤ → Type*) [∀ y, Fintype (X y)]
    [∀ y, DecidableEq (X y)] (Λ : Finset ℤ) :
    LocalAlgebra X Λ ≃⋆ₐ[ℂ]
      Matrix (Fin (Fintype.card (ManyBody.RegionConfig X Λ)))
        (Fin (Fintype.card (ManyBody.RegionConfig X Λ))) ℂ :=
  CStarMatrix.ofMatrixStarAlgEquiv.symm.trans
    (Matrix.reindexStarAlgEquiv ℂ ℂ (Fintype.equivFin (ManyBody.RegionConfig X Λ)))

/-- Star-algebra equivalence identifying a finite-region matrix star-subalgebra with its embedded
image in `QuasiLocalAlgebra X`. -/
noncomputable def supportEmbeddingEquiv (Λ : Finset ℤ)
    (S : StarSubalgebra ℂ (Matrix (ManyBody.RegionConfig X Λ) (ManyBody.RegionConfig X Λ) ℂ)) :
    ↥S ≃⋆ₐ[ℂ] ↥(S.map (matrixToQuasiLocalObservable X Λ)) :=
  S.equivMapOfInjective (matrixToQuasiLocalObservable X Λ)
    ((quasiLocalObservable_injective X Λ).comp CStarMatrix.ofMatrixStarAlgEquiv.injective)

/-- Full-matrix presentation of \(\mathcal R_{2x} \vee \mathcal R_{2x+1}\) of size \(r s\)
(GNVW, arXiv:0910.3675v2, equation `AARReven`, lines 1276--1287). -/
noncomputable def adjacentSupportJoinMatrixEquiv
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) {r s : ℕ} [NeZero r] [NeZero s]
    (eR : ↥(evenSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (eS : ↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ) :
    ↥(embeddedEvenSupportAlgebra hω x ⊔ embeddedOddSupportAlgebra hω x) ≃⋆ₐ[ℂ]
      Matrix (Fin (r * s)) (Fin (r * s)) ℂ := by
  let : Nontrivial (QuasiLocalAlgebra X) := (quasiLocalObservable_injective X ∅).nontrivial
  let eE := (supportEmbeddingEquiv (SpinChain.leftPair x) (evenSupportAlgebra hω x)).symm.trans eR
  let eO := (supportEmbeddingEquiv (SpinChain.rightPair x) (oddSupportAlgebra hω x)).symm.trans eS
  exact StarSubalgebra.commutingSupEquivMatrix _ _ (fun a b ↦
    embeddedSupportAlgebra_pairwise_commute hω (show 2 * x ≠ 2 * x + 1 by omega) a
      (by simpa only [embeddedSupportAlgebra_even] using a.property) b
      (by simpa only [embeddedSupportAlgebra_odd] using b.property)) eE eO

/-- The even and odd support presentations send a product to the Kronecker product of factor
coordinates (Schumacher--Werner, `bruleU`/`bruleV`, lines 980--1001). -/
theorem adjacentSupportJoinMatrixEquiv_apply_product
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) {r s : ℕ} [NeZero r] [NeZero s]
    (eR : ↥(evenSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (eS : ↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ)
    (a : evenSupportAlgebra hω x) (b : oddSupportAlgebra hω x) :
    adjacentSupportJoinMatrixEquiv hω x eR eS
      ⟨matrixToQuasiLocalObservable X (SpinChain.leftPair x) a *
          matrixToQuasiLocalObservable X (SpinChain.rightPair x) b,
        (embeddedEvenSupportAlgebra hω x ⊔ embeddedOddSupportAlgebra hω x).mul_mem
          (StarSubalgebra.mem_sup_left (StarSubalgebra.mem_map.mpr ⟨a, a.property, rfl⟩))
          (StarSubalgebra.mem_sup_right (StarSubalgebra.mem_map.mpr ⟨b, b.property, rfl⟩))⟩ =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (eR a ⊗ₖ eS b) := by
  let : Nontrivial (QuasiLocalAlgebra X) := (quasiLocalObservable_injective X ∅).nontrivial
  unfold adjacentSupportJoinMatrixEquiv
  exact (StarSubalgebra.commutingSupEquivMatrix_apply_mul _ _ _ _ _
    (supportEmbeddingEquiv (SpinChain.leftPair x) (evenSupportAlgebra hω x) a)
    (supportEmbeddingEquiv (SpinChain.rightPair x) (oddSupportAlgebra hω x) b)).trans
    (by simp only [StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_apply])

/-- The join \(\mathcal R_{2x} \vee \mathcal R_{2x+1}\) is a full matrix algebra of positive size
(GNVW, arXiv:0910.3675v2, lines 1276--1282). -/
theorem exists_adjacentSupportJoin_matrix
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    ∃ (q : ℕ) (_ : NeZero q),
      Nonempty (↥(embeddedEvenSupportAlgebra hω x ⊔ embeddedOddSupportAlgebra hω x)
        ≃⋆ₐ[ℂ] Matrix (Fin q) (Fin q) ℂ) := by
  obtain ⟨r, hr, ⟨eR⟩⟩ := exists_evenSupportAlgebra_matrix hω x
  obtain ⟨s, hs, ⟨eS⟩⟩ := exists_oddSupportAlgebra_matrix hω x
  let : NeZero r := hr; let : NeZero s := hs
  exact ⟨r * s, inferInstance, ⟨adjacentSupportJoinMatrixEquiv hω x eR eS⟩⟩

/-- Full-matrix presentation of \(\mathcal R_{2x+1} \vee \mathcal R_{2x+2}\) of size \(r s\)
(GNVW, arXiv:0910.3675v2, equation `AARRodd`, lines 1306--1315). -/
noncomputable def physicalPairSupportJoinMatrixEquiv
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) {r s : ℕ} [NeZero r] [NeZero s]
    (eR : ↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (eS : ↥(evenSupportAlgebra hω (x + 1)) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ) :
    ↥(embeddedOddSupportAlgebra hω x ⊔ embeddedEvenSupportAlgebra hω (x + 1)) ≃⋆ₐ[ℂ]
      Matrix (Fin (r * s)) (Fin (r * s)) ℂ := by
  let : Nontrivial (QuasiLocalAlgebra X) := (quasiLocalObservable_injective X ∅).nontrivial
  let eO := (supportEmbeddingEquiv (SpinChain.rightPair x) (oddSupportAlgebra hω x)).symm.trans eR
  let eE := (supportEmbeddingEquiv (SpinChain.leftPair (x + 1))
    (evenSupportAlgebra hω (x + 1))).symm.trans eS
  exact StarSubalgebra.commutingSupEquivMatrix _ _ (fun a b ↦
    embeddedSupportAlgebra_pairwise_commute hω (show 2 * x + 1 ≠ 2 * (x + 1) by omega) a
      (by simpa only [embeddedSupportAlgebra_odd] using a.property) b
      (by simpa only [embeddedSupportAlgebra_even] using b.property)) eO eE

/-- The odd and next-even support presentations send a product to the Kronecker product of factor
coordinates (Schumacher--Werner, `bruleU`/`bruleV`, lines 980--1001). -/
theorem physicalPairSupportJoinMatrixEquiv_apply_product
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) {r s : ℕ} [NeZero r] [NeZero s]
    (eR : ↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (eS : ↥(evenSupportAlgebra hω (x + 1)) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ)
    (a : oddSupportAlgebra hω x) (b : evenSupportAlgebra hω (x + 1)) :
    physicalPairSupportJoinMatrixEquiv hω x eR eS
      ⟨matrixToQuasiLocalObservable X (SpinChain.rightPair x) a *
          matrixToQuasiLocalObservable X (SpinChain.leftPair (x + 1)) b,
        (embeddedOddSupportAlgebra hω x ⊔ embeddedEvenSupportAlgebra hω (x + 1)).mul_mem
          (StarSubalgebra.mem_sup_left (StarSubalgebra.mem_map.mpr ⟨a, a.property, rfl⟩))
          (StarSubalgebra.mem_sup_right (StarSubalgebra.mem_map.mpr ⟨b, b.property, rfl⟩))⟩ =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (eR a ⊗ₖ eS b) := by
  let : Nontrivial (QuasiLocalAlgebra X) := (quasiLocalObservable_injective X ∅).nontrivial
  unfold physicalPairSupportJoinMatrixEquiv
  exact (StarSubalgebra.commutingSupEquivMatrix_apply_mul _ _ _ _ _
    (supportEmbeddingEquiv (SpinChain.rightPair x) (oddSupportAlgebra hω x) a)
    (supportEmbeddingEquiv (SpinChain.leftPair (x + 1)) (evenSupportAlgebra hω (x + 1)) b)).trans
    (by simp only [StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_apply])

/-- First adjacent-generation equality:
\(\omega(\mathcal A_{E_x}) = \mathcal R_{2x} \vee \mathcal R_{2x+1}\)
(GNVW, arXiv:0910.3675v2, equation `AARReven`, lines 1276--1287). -/
theorem range_image_evenPair_eq_adjacentSupportJoin
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    (ω.toStarAlgHom.comp (quasiLocalObservable X (SpinChain.evenPair x))).range =
      embeddedEvenSupportAlgebra hω x ⊔ embeddedOddSupportAlgebra hω x := by
  classical
  let J := embeddedEvenSupportAlgebra hω x ⊔ embeddedOddSupportAlgebra hω x
  obtain ⟨q, hq, ⟨eJ⟩⟩ := exists_adjacentSupportJoin_matrix hω x
  let : NeZero q := hq
  let p := Fintype.card (ManyBody.RegionConfig X (SpinChain.evenPair x))
  have : NeZero p := ⟨Fintype.card_ne_zero⟩
  let eA := localAlgebraMatrixEquiv X (SpinChain.evenPair x)
  let f := (ω.toStarAlgHom.comp (quasiLocalObservable X (SpinChain.evenPair x))).codRestrict J
    (quasiLocalObservable_evenPair_mem_adjacentSupportJoin hω x)
  let Φ := eJ.toStarAlgHom.comp (f.comp eA.symm.toStarAlgHom)
  have hcentral : Subalgebra.centralizer ℂ (Set.range Φ) = ⊥ := by
    refine le_antisymm ?_ bot_le; intro T hT
    let z : J := eJ.symm T
    have hcomm (A : LocalAlgebra X (SpinChain.evenPair x)) :
        Commute (z : QuasiLocalAlgebra X)
          (ω (quasiLocalObservable X (SpinChain.evenPair x) A)) := by
      have hΦA : Φ (eA A) = eJ (f A) := by
        change eJ (f (eA.symm (eA A))) = eJ (f A); rw [StarAlgEquiv.symm_apply_apply]
      have hc := ((Subalgebra.mem_centralizer_iff ℂ).mp hT (Φ (eA A)) ⟨eA A, rfl⟩).symm
      rw [hΦA] at hc
      have hsub : z * f A = f A * z := eJ.injective <| by
        rw [map_mul, map_mul]
        change eJ (eJ.symm T) * eJ (f A) = eJ (f A) * eJ (eJ.symm T)
        rw [StarAlgEquiv.apply_symm_apply]; exact hc
      exact congrArg Subtype.val hsub
    obtain ⟨c, hc, _⟩ :=
      existsUnique_eq_smul_one_of_mem_adjacentSupportJoin_commute_image hω x z z.property hcomm
    have hTc : T = c • (1 : Matrix (Fin q) (Fin q) ℂ) := by
      simpa only [z, StarAlgEquiv.apply_symm_apply, map_smul, map_one] using
        congrArg eJ (Subtype.ext hc : z = c • (1 : J))
    rw [Algebra.mem_bot]
    exact ⟨c, by simpa only [Algebra.algebraMap_eq_smul_one] using hTc.symm⟩
  have hΦ := Matrix.StarAlgHom.surjective_of_centralizer_range_eq_bot Φ hcentral
  apply le_antisymm
  · rintro _ ⟨A, rfl⟩; exact quasiLocalObservable_evenPair_mem_adjacentSupportJoin hω x A
  · intro z hz
    obtain ⟨M, hM⟩ := hΦ (eJ ⟨z, hz⟩)
    exact ⟨eA.symm M, congrArg Subtype.val (eJ.injective hM)⟩

/-- Second adjacent-generation equality on physical right pairs:
\(\mathcal R_{2x+1} \vee \mathcal R_{2x+2} = \mathcal A_{P_x}\)
(GNVW, arXiv:0910.3675v2, equation `AARRodd`, lines 1306--1315). -/
theorem adjacentSupportJoin_eq_range_rightPair
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    embeddedOddSupportAlgebra hω x ⊔ embeddedEvenSupportAlgebra hω (x + 1) =
      (quasiLocalObservable X (SpinChain.rightPair x)).range := by
  classical
  let J := embeddedOddSupportAlgebra hω x ⊔ embeddedEvenSupportAlgebra hω (x + 1)
  let P := (quasiLocalObservable X (SpinChain.rightPair x)).range
  have hJP : J ≤ P := sup_le
    (fun z hz ↦ embeddedSupportAlgebra_odd_supportedIn hω x
      (by simpa only [embeddedSupportAlgebra_odd] using hz))
    (fun z hz ↦ by
      have hs := embeddedSupportAlgebra_even_supportedIn hω (x + 1)
        (by simpa only [embeddedSupportAlgebra_even] using hz)
      rwa [← SpinChain.rightPair_eq_leftPair_add_one x] at hs)
  obtain ⟨r, hr, ⟨eR⟩⟩ := exists_oddSupportAlgebra_matrix hω x
  obtain ⟨s, hs, ⟨eS⟩⟩ := exists_evenSupportAlgebra_matrix hω (x + 1)
  let : NeZero r := hr; let : NeZero s := hs
  let eJ := physicalPairSupportJoinMatrixEquiv hω x eR eS
  let eP := StarAlgEquiv.ofInjective (quasiLocalObservable X (SpinChain.rightPair x))
    (quasiLocalObservable_injective X (SpinChain.rightPair x))
  let p := Fintype.card (ManyBody.RegionConfig X (SpinChain.rightPair x))
  have : NeZero p := ⟨Fintype.card_ne_zero⟩
  let eAmbient : ↥P ≃⋆ₐ[ℂ] Matrix (Fin p) (Fin p) ℂ :=
    eP.symm.trans (localAlgebraMatrixEquiv X (SpinChain.rightPair x))
  let j := J.subtype.codRestrict P fun z ↦ hJP z.property
  let Φ := eAmbient.toStarAlgHom.comp (j.comp eJ.symm.toStarAlgHom)
  have hcentral : Subalgebra.centralizer ℂ (Set.range Φ) = ⊥ := by
    refine le_antisymm ?_ bot_le; intro T hT
    let z : P := eAmbient.symm T
    have hcomm (w : J) : Commute (z : QuasiLocalAlgebra X) (w : QuasiLocalAlgebra X) := by
      have hΦw : Φ (eJ w) = eAmbient (j w) := by
        change eAmbient (j (eJ.symm (eJ w))) = eAmbient (j w); rw [StarAlgEquiv.symm_apply_apply]
      have hc := ((Subalgebra.mem_centralizer_iff ℂ).mp hT (Φ (eJ w)) ⟨eJ w, rfl⟩).symm
      rw [hΦw] at hc
      have hsub : z * j w = j w * z := eAmbient.injective <| by
        rw [map_mul, map_mul]
        change eAmbient (eAmbient.symm T) * eAmbient (j w) =
          eAmbient (j w) * eAmbient (eAmbient.symm T)
        rw [StarAlgEquiv.apply_symm_apply]; exact hc
      exact congrArg Subtype.val hsub
    obtain ⟨c, hc, _⟩ := existsUnique_eq_smul_one_of_supported_rightPair_commute_supports hω x z
      z.property
      (fun w hw ↦ hcomm ⟨w, (show embeddedOddSupportAlgebra hω x ≤ J from le_sup_left) hw⟩)
      (fun w hw ↦ hcomm ⟨w, (show embeddedEvenSupportAlgebra hω (x + 1) ≤ J from le_sup_right) hw⟩)
    have hTc : T = c • (1 : Matrix (Fin p) (Fin p) ℂ) := by
      simpa only [z, StarAlgEquiv.apply_symm_apply, map_smul, map_one] using
        congrArg eAmbient (Subtype.ext hc : z = c • (1 : P))
    rw [Algebra.mem_bot]
    exact ⟨c, by simpa only [Algebra.algebraMap_eq_smul_one] using hTc.symm⟩
  have hΦ := Matrix.StarAlgHom.surjective_of_centralizer_range_eq_bot Φ hcentral
  apply le_antisymm hJP
  intro z hz
  obtain ⟨M, hM⟩ := hΦ (eAmbient ⟨z, hz⟩)
  have hval : (eJ.symm M : QuasiLocalAlgebra X) = z := congrArg Subtype.val (eAmbient.injective hM)
  exact hval ▸ (eJ.symm M).property

/-- Second adjacent-generation equality stated on physical left pairs:
\(\mathcal R_{2x-1} \vee \mathcal R_{2x} = \mathcal A_{L_x}\)
(GNVW, arXiv:0910.3675v2, equation `AARRodd`, lines 1306--1315). -/
theorem adjacentSupportJoin_eq_range_leftPair
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    embeddedOddSupportAlgebra hω (x - 1) ⊔ embeddedEvenSupportAlgebra hω x =
      (quasiLocalObservable X (SpinChain.leftPair x)).range := by
  have h := adjacentSupportJoin_eq_range_rightPair hω (x - 1)
  rwa [sub_add_cancel, SpinChain.rightPair_eq_leftPair_add_one, sub_add_cancel] at h

/-! ### Canonical finite-coordinate adjacent generation -/

/-- The odd and next-even support algebras fill the physical-pair matrix algebra
(GNVW, arXiv:0910.3675v2, equation `AARRodd`, lines 1306--1315). -/
theorem oddSupportAlgebra_sup_evenSupportAlgebra_eq_top
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    oddSupportAlgebra hω x ⊔
      ((SpinChain.rightPair_eq_leftPair_add_one x).symm ▸ evenSupportAlgebra hω (x + 1)) = ⊤ := by
  let f := matrixToQuasiLocalObservable X (SpinChain.rightPair x)
  have hf : Function.Injective f :=
    (quasiLocalObservable_injective X (SpinChain.rightPair x)).comp
      CStarMatrix.ofMatrixStarAlgEquiv.injective
  apply StarSubalgebra.map_injective hf
  rw [StarSubalgebra.map_sup,
    map_transport_matrixSubalgebra (SpinChain.rightPair_eq_leftPair_add_one x)]
  change embeddedOddSupportAlgebra hω x ⊔ embeddedEvenSupportAlgebra hω (x + 1) =
    (⊤ : StarSubalgebra ℂ (Matrix (ManyBody.RegionConfig X (SpinChain.rightPair x))
      (ManyBody.RegionConfig X (SpinChain.rightPair x)) ℂ)).map f
  rw [adjacentSupportJoin_eq_range_rightPair hω x, ← StarAlgHom.range_eq_map_top]
  ext z
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨CStarMatrix.ofMatrixStarAlgEquiv.symm A, by
      change quasiLocalObservable X (SpinChain.rightPair x)
        (CStarMatrix.ofMatrixStarAlgEquiv (CStarMatrix.ofMatrixStarAlgEquiv.symm A)) = _
      rw [StarAlgEquiv.apply_symm_apply]; rfl⟩
  · rintro ⟨A, rfl⟩
    exact ⟨CStarMatrix.ofMatrixStarAlgEquiv A, rfl⟩

/-- The finite local image maps to the automorphic image of \(E_x\) under the canonical
bipartite embedding (GNVW, arXiv:0910.3675v2, lines 1251--1287). -/
theorem evenPairLocalImage_map_bipartiteMatrixToQuasiLocalObservable
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    (evenPairLocalImage hω x).map
      (bipartiteMatrixToQuasiLocalObservable (X := X) (SpinChain.disjoint_leftPair_rightPair x)) =
        (ω.toStarAlgHom.comp (quasiLocalObservable X (SpinChain.evenPair x))).range := by
  let hdisj := SpinChain.disjoint_leftPair_rightPair x
  let e := bipartiteLocalAlgebraEquiv (X := X) hdisj
  ext z
  constructor
  · rintro ⟨_, ⟨_, ⟨A, rfl⟩, rfl⟩, rfl⟩
    refine ⟨A, ?_⟩
    change ω (quasiLocalObservable X (SpinChain.evenPair x) A) =
      quasiLocalObservable X (SpinChain.leftPair x ∪ SpinChain.rightPair x)
        (e.symm (e (hω.localRestrictionTo (SpinChain.regionSumset_evenPair x) A)))
    rw [StarAlgEquiv.symm_apply_apply]
    exact (hω.quasiLocalObservable_localRestrictionTo (SpinChain.regionSumset_evenPair x) A).symm
  · rintro ⟨A, rfl⟩
    let b := hω.localRestrictionTo (SpinChain.regionSumset_evenPair x) A
    refine ⟨e b, ⟨b, ⟨A, rfl⟩, rfl⟩, ?_⟩
    change quasiLocalObservable X (SpinChain.leftPair x ∪ SpinChain.rightPair x) (e.symm (e b)) = _
    rw [StarAlgEquiv.symm_apply_apply]
    exact hω.quasiLocalObservable_localRestrictionTo (SpinChain.regionSumset_evenPair x) A

/-- The finite local image equals the join of its left and right support factors in canonical
bipartite coordinates (GNVW, arXiv:0910.3675v2, equation `AARReven`, lines 1276--1287). -/
theorem evenPairLocalImage_eq_sup_supportAlgebra
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    evenPairLocalImage hω x =
      (evenSupportAlgebra hω x).map
        (Matrix.leftKroneckerEmbed (n := ManyBody.RegionConfig X (SpinChain.rightPair x))) ⊔
      (oddSupportAlgebra hω x).map
        (Matrix.rightKroneckerEmbed (m := ManyBody.RegionConfig X (SpinChain.leftPair x))) := by
  classical
  let hdisj := SpinChain.disjoint_leftPair_rightPair x
  let φ := bipartiteMatrixToQuasiLocalObservable (X := X) hdisj
  have hφ : Function.Injective φ := bipartiteMatrixToQuasiLocalObservable_injective hdisj
  have hleft : φ.comp (Matrix.leftKroneckerEmbed
      (n := ManyBody.RegionConfig X (SpinChain.rightPair x))) =
      matrixToQuasiLocalObservable X (SpinChain.leftPair x) :=
    StarAlgHom.ext (bipartiteMatrixToQuasiLocalObservable_leftKroneckerEmbed hdisj)
  have hright : φ.comp (Matrix.rightKroneckerEmbed
      (m := ManyBody.RegionConfig X (SpinChain.leftPair x))) =
      matrixToQuasiLocalObservable X (SpinChain.rightPair x) :=
    StarAlgHom.ext (bipartiteMatrixToQuasiLocalObservable_rightKroneckerEmbed hdisj)
  apply StarSubalgebra.map_injective hφ
  rw [StarSubalgebra.map_sup, StarSubalgebra.map_map, StarSubalgebra.map_map, hleft, hright,
    evenPairLocalImage_map_bipartiteMatrixToQuasiLocalObservable hω x,
    range_image_evenPair_eq_adjacentSupportJoin hω x]
  rfl

/-! ### Site-dependent matrix-size identities -/

/-- First site-dependent matrix-size identity:
\(r(2x) r(2x+1) = |X(2x)| |X(2x+1)|\) (GNVW, arXiv:0910.3675v2, lines 1285--1290). -/
theorem evenSupportAlgebra_matrixSize_mul_odd
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) {r s : ℕ} [NeZero r] [NeZero s]
    (eR : ↥(evenSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (eS : ↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ) :
    r * s = Fintype.card (X (2 * x)) * Fintype.card (X (2 * x + 1)) := by
  classical
  let eJ := adjacentSupportJoinMatrixEquiv hω x eR eS
  let f := ω.toStarAlgHom.comp (quasiLocalObservable X (SpinChain.evenPair x))
  let eImage : LocalAlgebra X (SpinChain.evenPair x) ≃⋆ₐ[ℂ]
      ↥(embeddedEvenSupportAlgebra hω x ⊔ embeddedOddSupportAlgebra hω x) := by
    rw [← range_image_evenPair_eq_adjacentSupportJoin hω x]
    exact StarAlgEquiv.ofInjective f
      (ω.injective.comp (quasiLocalObservable_injective X (SpinChain.evenPair x)))
  have hsize := Matrix.matrixAlgEquiv_fin_eq
    ((localAlgebraMatrixEquiv X (SpinChain.evenPair x)).symm.trans (eImage.trans eJ)).toAlgEquiv
  exact hsize.symm.trans (card_regionConfig_pair X (by omega : 2 * x ≠ 2 * x + 1))

/-- Second site-dependent matrix-size identity on \(P_x\):
\(r(2x+1) r(2x+2) = |X(2x+1)| |X(2x+2)|\) (GNVW, arXiv:0910.3675v2, lines 1313--1318). -/
theorem oddSupportAlgebra_matrixSize_mul_even_add_one
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) {r s : ℕ} [NeZero r] [NeZero s]
    (eR : ↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (eS : ↥(evenSupportAlgebra hω (x + 1)) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ) :
    r * s = Fintype.card (X (2 * x + 1)) * Fintype.card (X (2 * x + 2)) := by
  classical
  let eJ := physicalPairSupportJoinMatrixEquiv hω x eR eS
  let eImage : LocalAlgebra X (SpinChain.rightPair x) ≃⋆ₐ[ℂ]
      ↥(embeddedOddSupportAlgebra hω x ⊔ embeddedEvenSupportAlgebra hω (x + 1)) := by
    rw [adjacentSupportJoin_eq_range_rightPair hω x]
    exact StarAlgEquiv.ofInjective (quasiLocalObservable X (SpinChain.rightPair x))
      (quasiLocalObservable_injective X (SpinChain.rightPair x))
  have hsize := Matrix.matrixAlgEquiv_fin_eq
    ((localAlgebraMatrixEquiv X (SpinChain.rightPair x)).symm.trans (eImage.trans eJ)).toAlgEquiv
  exact hsize.symm.trans (card_regionConfig_pair X (by omega : 2 * x + 1 ≠ 2 * x + 2))

/-- Second site-dependent matrix-size identity on \(L_x\):
\(r(2x-1) r(2x) = |X(2x-1)| |X(2x)|\) (GNVW, arXiv:0910.3675v2, lines 1313--1318). -/
theorem oddSupportAlgebra_sub_one_matrixSize_mul_even
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) {r s : ℕ} [NeZero r] [NeZero s]
    (eR : ↥(oddSupportAlgebra hω (x - 1)) ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (eS : ↥(evenSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ) :
    r * s = Fintype.card (X (2 * x - 1)) * Fintype.card (X (2 * x)) := by
  have h := oddSupportAlgebra_matrixSize_mul_even_add_one hω (x - 1) eR
    (by rwa [sub_add_cancel])
  rwa [show 2 * (x - 1) + 1 = 2 * x - 1 by ring, show 2 * (x - 1) + 2 = 2 * x by ring] at h

/-- Coherent positive site-indexed matrix sizes satisfying the first GNVW dimension identity
(GNVW, arXiv:0910.3675v2, lines 1287--1290). -/
theorem exists_supportAlgebra_matrixSizes_even_mul
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) :
    ∃ r : ℤ → ℕ, (∀ y, NeZero (r y)) ∧
      (∀ x, Nonempty (↥(evenSupportAlgebra hω x) ≃⋆ₐ[ℂ]
        Matrix (Fin (r (2 * x))) (Fin (r (2 * x))) ℂ)) ∧
      (∀ x, Nonempty (↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ]
        Matrix (Fin (r (2 * x + 1))) (Fin (r (2 * x + 1))) ℂ)) ∧
      (∀ x, r (2 * x) * r (2 * x + 1) =
        Fintype.card (X (2 * x)) * Fintype.card (X (2 * x + 1))) := by
  obtain ⟨r, hr, eE, eO⟩ := exists_supportAlgebra_matrixSizes hω
  refine ⟨r, hr, eE, eO, fun x ↦ ?_⟩
  let : NeZero (r (2 * x)) := hr (2 * x); let : NeZero (r (2 * x + 1)) := hr (2 * x + 1)
  obtain ⟨e1⟩ := eE x; obtain ⟨e2⟩ := eO x
  exact evenSupportAlgebra_matrixSize_mul_odd hω x e1 e2

/-- Coherent positive site-indexed matrix sizes satisfying both site-dependent GNVW dimension
identities (GNVW, arXiv:0910.3675v2, equations `AARReven` and `AARRodd`, lines 1276--1318). -/
theorem exists_supportAlgebra_matrixSizes_mul
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) :
    ∃ r : ℤ → ℕ, (∀ y, NeZero (r y)) ∧
      (∀ x, Nonempty (↥(evenSupportAlgebra hω x) ≃⋆ₐ[ℂ]
        Matrix (Fin (r (2 * x))) (Fin (r (2 * x))) ℂ)) ∧
      (∀ x, Nonempty (↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ]
        Matrix (Fin (r (2 * x + 1))) (Fin (r (2 * x + 1))) ℂ)) ∧
      (∀ x, r (2 * x) * r (2 * x + 1) =
        Fintype.card (X (2 * x)) * Fintype.card (X (2 * x + 1))) ∧
      (∀ x, r (2 * x + 1) * r (2 * x + 2) =
        Fintype.card (X (2 * x + 1)) * Fintype.card (X (2 * x + 2))) := by
  obtain ⟨r, hr, eE, eO, hEven⟩ := exists_supportAlgebra_matrixSizes_even_mul hω
  refine ⟨r, hr, eE, eO, hEven, fun x ↦ ?_⟩
  let : NeZero (r (2 * x + 1)) := hr (2 * x + 1); let : NeZero (r (2 * x + 2)) := hr (2 * x + 2)
  obtain ⟨e1⟩ := eO x
  have h2 := eE (x + 1); rw [show 2 * (x + 1) = 2 * x + 2 by ring] at h2
  obtain ⟨e2⟩ := h2
  exact oddSupportAlgebra_matrixSize_mul_even_add_one hω x e1 e2

end PropagatesWithin

end SpinSystem
