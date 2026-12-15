/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.MatrixAlgebra.MatrixAlgHomCentralizer
import QICLean.Algebra.StarSubalgebra.CommutingProduct
import QICLean.Algebra.StarSubalgebra.Equiv
import QICLean.Algebra.StarSubalgebra.Factor
import TNLean.QCA.SupportAlgebra.SiteDependentQuasiLocal

/-!
# Site-dependent QCA support algebras, factor classification, and adjacent generation

For any nearest-neighbour star-automorphism \(\omega\) of the site-dependent quasi-local
C⋆-algebra \(\mathcal A(d)\) (with arbitrary positive local dimensions \(d \colon \mathbb Z \to
\mathbb N\)), this file defines the ordered \(L_x \times P_x\) support algebras
\(\mathcal R_{2x} = \operatorname{Spp}_{\mathrm L}(\omega(\mathcal A_{E_x}))\) and
\(\mathcal R_{2x+1} = \operatorname{Spp}_{\mathrm R}(\omega(\mathcal A_{E_x}))\), and proves
without assuming constant cell dimensions or translation covariance:

1. Pairwise commutation of distinct embedded support algebras \(\mathcal R_y\) and \(\mathcal R_z\).
2. Norm-closed generation of \(\mathcal A(d)\) by the support-algebra family.
3. Scalar centers and positive full-matrix presentations \(\mathcal R_y \cong M_{r(y)}(\mathbb C)\).
4. Both adjacent-generation equalities
   \(\omega(\mathcal A_{E_x}) = \mathcal R_{2x} \vee \mathcal R_{2x+1}\) and
   \(\mathcal R_{2x+1} \vee \mathcal R_{2x+2} = \mathcal A_{P_x}\) (equivalently
   \(\mathcal R_{2x-1} \vee \mathcal R_{2x} = \mathcal A_{L_x}\)).
5. Both site-dependent matrix-size identities
   \(r(2x) r(2x+1) = d(2x) d(2x+1)\) and \(r(2x+1) r(2x+2) = d(2x+1) d(2x+2)\).

## References

* Gross--Nesme--Vogts--Werner, arXiv:0910.3675v2, Section 7.2, equations `a2Supp`, `RR2x`,
  `AARReven`, `AARRodd`, Lemma `sppcomm`, lines 1211--1318.
-/

open scoped Kronecker
open SpinSystem hiding LocalAlgebra AlgebraicLocalAlgebra QuasiLocalAlgebra
  localObservable quasiLocalObservable matrixToQuasiLocalObservable

namespace SiteDependentChain

/-! ### Finite propagation and site-dependent support algebras -/

/-- Finite-range causal propagation of a star-automorphism on \(\mathcal A(d)\)
(GNVW, arXiv:0910.3675v2, lines 589--600 and 1251--1258). -/
def PropagatesWithin {d : ℤ → ℕ} [∀ y, NeZero (d y)]
    (ω : QuasiLocalAlgebra d ≃⋆ₐ[ℂ] QuasiLocalAlgebra d) (𝓝 : Finset ℤ) : Prop :=
  ∀ (Λ : Finset ℤ) (x : QuasiLocalAlgebra d), QuasiLocalSupportedIn x Λ →
    QuasiLocalSupportedIn (ω x) (SpinChain.regionSumset Λ 𝓝)

namespace PropagatesWithin

variable {d : ℤ → ℕ} [∀ y, NeZero (d y)]
  {ω : QuasiLocalAlgebra d ≃⋆ₐ[ℂ] QuasiLocalAlgebra d} {𝓝 : Finset ℤ}

/-- Canonical finite-region restriction
\(\omega_{\Lambda, \mathcal N} \colon \mathcal A_\Lambda \to \mathcal A_{\Lambda + \mathcal N}\)
(GNVW, arXiv:0910.3675v2, lines 589--598 and 1251--1266). -/
noncomputable def localRestriction (hω : PropagatesWithin ω 𝓝) (Λ : Finset ℤ) :
    LocalAlgebra d Λ →⋆ₐ[ℂ] LocalAlgebra d (SpinChain.regionSumset Λ 𝓝) :=
  (StarAlgEquiv.ofInjective (quasiLocalObservable d (SpinChain.regionSumset Λ 𝓝))
    (quasiLocalObservable_injective _ _)).symm.toStarAlgHom.comp
    ((ω.toStarAlgHom.comp (quasiLocalObservable d Λ)).codRestrict
      (quasiLocalObservable d (SpinChain.regionSumset Λ 𝓝)).range
      fun A ↦ hω Λ _ ⟨A, rfl⟩)

/-- Defining quasi-local identity for `localRestriction`. -/
theorem quasiLocalObservable_localRestriction (hω : PropagatesWithin ω 𝓝)
    (Λ : Finset ℤ) (A : LocalAlgebra d Λ) :
    quasiLocalObservable d (SpinChain.regionSumset Λ 𝓝) (hω.localRestriction Λ A) =
      ω (quasiLocalObservable d Λ A) :=
  congrArg Subtype.val <|
    (StarAlgEquiv.ofInjective (quasiLocalObservable d (SpinChain.regionSumset Λ 𝓝))
      (quasiLocalObservable_injective _ _)).apply_symm_apply
      ⟨ω (quasiLocalObservable d Λ A), hω Λ _ ⟨A, rfl⟩⟩

/-- Finite-region restriction into an explicitly rewritten target region. -/
noncomputable def localRestrictionTo (hω : PropagatesWithin ω 𝓝) {Λ T : Finset ℤ}
    (hT : SpinChain.regionSumset Λ 𝓝 = T) : LocalAlgebra d Λ →⋆ₐ[ℂ] LocalAlgebra d T :=
  (StarAlgEquiv.ofInjective (quasiLocalObservable d T)
    (quasiLocalObservable_injective _ T)).symm.toStarAlgHom.comp
    ((ω.toStarAlgHom.comp (quasiLocalObservable d Λ)).codRestrict
      (quasiLocalObservable d T).range fun A ↦ hT ▸ hω Λ _ ⟨A, rfl⟩)

theorem quasiLocalObservable_localRestrictionTo (hω : PropagatesWithin ω 𝓝)
    {Λ T : Finset ℤ} (hT : SpinChain.regionSumset Λ 𝓝 = T) (A : LocalAlgebra d Λ) :
    quasiLocalObservable d T (hω.localRestrictionTo hT A) = ω (quasiLocalObservable d Λ A) :=
  congrArg Subtype.val <|
    (StarAlgEquiv.ofInjective (quasiLocalObservable d T)
      (quasiLocalObservable_injective _ T)).apply_symm_apply
      ⟨ω (quasiLocalObservable d Λ A), hT ▸ hω Λ _ ⟨A, rfl⟩⟩

/-- The finite image \(S_x = \omega(\mathcal A_{E_x})\) in ordered \(L_x \times P_x\) matrix
coordinates (GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1254--1266). -/
noncomputable def evenPairLocalImage
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    StarSubalgebra ℂ
      (Matrix (Config d (SpinChain.leftPair x) × Config d (SpinChain.rightPair x))
        (Config d (SpinChain.leftPair x) × Config d (SpinChain.rightPair x)) ℂ) :=
  ((hω.localRestrictionTo (SpinChain.regionSumset_evenPair x)).range).map
    (bipartiteLocalAlgebraEquiv (SpinChain.disjoint_leftPair_rightPair x)).toStarAlgHom

/-- Site-dependent even support algebra
\(\mathcal R_{2x} = \operatorname{Spp}_{\mathrm L}(\omega(\mathcal A_{E_x}))
\subseteq \mathcal A_{L_x}\) (GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1261--1266). -/
noncomputable def evenSupportAlgebra
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    StarSubalgebra ℂ
      (Matrix (Config d (SpinChain.leftPair x)) (Config d (SpinChain.leftPair x)) ℂ) :=
  Matrix.leftSupportAlgebra (evenPairLocalImage hω x)

/-- Site-dependent odd support algebra
\(\mathcal R_{2x+1} = \operatorname{Spp}_{\mathrm R}(\omega(\mathcal A_{E_x}))
\subseteq \mathcal A_{P_x}\) (GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1261--1266). -/
noncomputable def oddSupportAlgebra
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    StarSubalgebra ℂ
      (Matrix (Config d (SpinChain.rightPair x)) (Config d (SpinChain.rightPair x)) ℂ) :=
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
    StarSubalgebra ℂ (QuasiLocalAlgebra d) :=
  (evenSupportAlgebra hω x).map (matrixToQuasiLocalObservable d (SpinChain.leftPair x))

/-- Canonical quasi-local embedding of \(\mathcal R_{2x+1} \subseteq \mathcal A_{P_x}\). -/
noncomputable def embeddedOddSupportAlgebra
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    StarSubalgebra ℂ (QuasiLocalAlgebra d) :=
  (oddSupportAlgebra hω x).map (matrixToQuasiLocalObservable d (SpinChain.rightPair x))

/-- Unified site-indexed embedded support-algebra family \((\mathcal R_y)_{y \in \mathbb Z}\)
(GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1261--1274). -/
noncomputable def embeddedSupportAlgebra
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (y : ℤ) :
    StarSubalgebra ℂ (QuasiLocalAlgebra d) :=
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

/-- Every element of \(\mathcal R_y\) is supported in its physical two-site region
(GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1261--1274). -/
theorem embeddedSupportAlgebra_supportedIn
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (y : ℤ)
    {r : QuasiLocalAlgebra d} (hr : r ∈ embeddedSupportAlgebra hω y) :
    QuasiLocalSupportedIn r (SpinChain.supportRegion y) := by
  by_cases hy : y % 2 = 0
  · have hrepl : y = 2 * (y / 2) := by omega
    rw [hrepl, SpinChain.supportRegion_even]
    rw [hrepl, embeddedSupportAlgebra_even, embeddedEvenSupportAlgebra,
      StarSubalgebra.mem_map] at hr
    rcases hr with ⟨a, _, rfl⟩; exact ⟨CStarMatrix.ofMatrixStarAlgEquiv a, rfl⟩
  · have hrepl : y = 2 * (y / 2) + 1 := by omega
    rw [hrepl, SpinChain.supportRegion_odd]
    rw [hrepl, embeddedSupportAlgebra_odd, embeddedOddSupportAlgebra,
      StarSubalgebra.mem_map] at hr
    rcases hr with ⟨a, _, rfl⟩; exact ⟨CStarMatrix.ofMatrixStarAlgEquiv a, rfl⟩

/-! ### Pairwise commutation and norm-closed generation -/

private lemma transport_bipartiteRange_left
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) {Λ Γ Γ' Δ : Finset ℤ} (q : Γ = Γ')
    (hΓΔ : Disjoint Γ Δ) (hΓ'Δ : Disjoint Γ' Δ)
    (hT : SpinChain.regionSumset Λ (Finset.Icc (-1) 1) = Γ ∪ Δ)
    (hT' : SpinChain.regionSumset Λ (Finset.Icc (-1) 1) = Γ' ∪ Δ) :
    q.symm ▸ ((hω.localRestrictionTo hT').range.map
        (bipartiteLocalAlgebraEquiv hΓ'Δ).toStarAlgHom) =
      (hω.localRestrictionTo hT).range.map (bipartiteLocalAlgebraEquiv hΓΔ).toStarAlgHom := by
  subst Γ'; rfl

omit [∀ y, NeZero (d y)] in
private lemma transport_leftSupportAlgebra {Γ Γ' Δ : Finset ℤ} (q : Γ = Γ')
    (S : StarSubalgebra ℂ (Matrix (Config d Γ' × Config d Δ) (Config d Γ' × Config d Δ) ℂ)) :
    q.symm ▸ Matrix.leftSupportAlgebra S = Matrix.leftSupportAlgebra (q.symm ▸ S) := by
  subst Γ'; rfl

omit [∀ y, NeZero (d y)] in
private lemma transport_matrix_mem {Γ Γ' : Finset ℤ} (q : Γ = Γ')
    (S : StarSubalgebra ℂ (Matrix (Config d Γ') (Config d Γ') ℂ))
    {M : Matrix (Config d Γ') (Config d Γ') ℂ} (hM : M ∈ S) :
    q.symm ▸ M ∈ q.symm ▸ S := by
  subst Γ'; exact hM

private lemma matrixToQuasiLocalObservable_transport {Γ Γ' : Finset ℤ} (q : Γ = Γ')
    (M : Matrix (Config d Γ') (Config d Γ') ℂ) :
    matrixToQuasiLocalObservable d Γ (q.symm ▸ M) = matrixToQuasiLocalObservable d Γ' M := by
  subst Γ'; rfl

private theorem embeddedOddSupport_commute_embeddedEvenSupport_add_one
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    ∀ X ∈ embeddedOddSupportAlgebra hω x,
      ∀ Y ∈ embeddedEvenSupportAlgebra hω (x + 1), Commute X Y := by
  let hLP := SpinChain.disjoint_leftPair_rightPair x
  let hT := SpinChain.disjoint_leftPair_union_rightPair_rightPair_add_one x
  let hPR : Disjoint (SpinChain.rightPair x) (SpinChain.rightPair (x + 1)) :=
    hT.mono Finset.subset_union_right (fun _ h ↦ h)
  have hNext : SpinChain.regionSumset (SpinChain.evenPair (x + 1)) (Finset.Icc (-1) 1) =
      SpinChain.rightPair x ∪ SpinChain.rightPair (x + 1) := by
    rw [SpinChain.regionSumset_evenPair, ← SpinChain.rightPair_eq_leftPair_add_one x]
  let S₂ := (hω.localRestrictionTo hNext).range.map (bipartiteLocalAlgebraEquiv hPR).toStarAlgHom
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
    rw [← tripartiteLocalAlgebraEquiv_localInclusion_left (X := fun y : ℤ ↦ Fin (d y)) hLP hT,
      ← tripartiteLocalAlgebraEquiv_localInclusion_right (X := fun y : ℤ ↦ Fin (d y)) hLP hT,
      ← map_mul, ← map_mul]
    refine congrArg _ (quasiLocalObservable_injective (fun y : ℤ ↦ Fin (d y)) _ ?_)
    rw [map_mul, map_mul, quasiLocalObservable_localInclusion, quasiLocalObservable_localInclusion,
      hω.quasiLocalObservable_localRestrictionTo, hω.quasiLocalObservable_localRestrictionTo,
      ← map_mul, ← map_mul]
    exact congrArg ω (quasiLocalObservable_commute_of_disjoint
      (SpinChain.disjoint_evenPair_of_ne (by omega : x ≠ x + 1)) A₀ B₀).eq
  rintro _ ⟨R, hR, rfl⟩ _ ⟨L, hL, rfl⟩
  have hLcast : (SpinChain.rightPair_eq_leftPair_add_one x).symm ▸ L ∈
      Matrix.leftSupportAlgebra S₂ := by
    have h1 := transport_matrix_mem (SpinChain.rightPair_eq_leftPair_add_one x)
      (evenSupportAlgebra hω (x + 1)) hL
    rw [evenSupportAlgebra,
      transport_leftSupportAlgebra (SpinChain.rightPair_eq_leftPair_add_one x),
      evenPairLocalImage, transport_bipartiteRange_left hω
        (SpinChain.rightPair_eq_leftPair_add_one x) hPR
        (SpinChain.disjoint_leftPair_rightPair (x + 1)) hNext
        (SpinChain.regionSumset_evenPair (x + 1))] at h1
    exact h1
  have hComm : Commute R ((SpinChain.rightPair_eq_leftPair_add_one x).symm ▸ L) :=
    Matrix.supportAlgebras_commute_of_overlappingLifts_commute
      (evenPairLocalImage hω x) S₂ hOverlap R hR _ hLcast
  change Commute (matrixToQuasiLocalObservable d (SpinChain.rightPair x) R)
    (matrixToQuasiLocalObservable d (SpinChain.leftPair (x + 1)) L)
  rw [← matrixToQuasiLocalObservable_transport (SpinChain.rightPair_eq_leftPair_add_one x) L]
  exact hComm.map (matrixToQuasiLocalObservable d (SpinChain.rightPair x))

/-- Distinct members of the site-dependent support-algebra family commute elementwise
(GNVW, arXiv:0910.3675v2, Lemma `sppcomm` and lines 1270--1274). -/
theorem embeddedSupportAlgebra_pairwise_commute
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) :
    Pairwise fun y z : ℤ ↦
      ∀ X ∈ embeddedSupportAlgebra hω y,
        ∀ Y ∈ embeddedSupportAlgebra hω z, Commute X Y := by
  intro y z hyz X hX Y hY
  rcases SpinChain.PropagatesWithin.supportRegion_disjoint_or_consecutive hyz with
    hdisj | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  · exact (embeddedSupportAlgebra_supportedIn hω y hX).commute_of_disjoint
      (embeddedSupportAlgebra_supportedIn hω z hY) hdisj
  · rw [embeddedSupportAlgebra_odd] at hX
    rw [show 2 * x + 2 = 2 * (x + 1) by ring, embeddedSupportAlgebra_even] at hY
    exact embeddedOddSupport_commute_embeddedEvenSupport_add_one hω x X hX Y hY
  · rw [show 2 * x + 2 = 2 * (x + 1) by ring, embeddedSupportAlgebra_even] at hX
    rw [embeddedSupportAlgebra_odd] at hY
    exact (embeddedOddSupport_commute_embeddedEvenSupport_add_one hω x Y hY X hX).symm

/-- Algebraic join \(\bigvee_{y \in \mathbb Z} \mathcal R_y\) inside \(\mathcal A(d)\)
(GNVW, arXiv:0910.3675v2, lines 1276--1279). -/
noncomputable def supportAlgebraJoin (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) :
    StarSubalgebra ℂ (QuasiLocalAlgebra d) :=
  ⨆ y : ℤ, embeddedSupportAlgebra hω y

/-- Every automorphic even-pair image \(\omega(\mathcal A_{E_x})\) lies in
\(\mathcal R_{2x} \vee \mathcal R_{2x+1}\) (GNVW, arXiv:0910.3675v2, lines 1276--1278). -/
theorem quasiLocalObservable_evenPair_mem_adjacentSupportJoin
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ)
    (A : LocalAlgebra d (SpinChain.evenPair x)) :
    ω (quasiLocalObservable d (SpinChain.evenPair x) A) ∈
      embeddedEvenSupportAlgebra hω x ⊔ embeddedOddSupportAlgebra hω x := by
  let hLP := SpinChain.disjoint_leftPair_rightPair x
  let b := hω.localRestrictionTo (SpinChain.regionSumset_evenPair x) A
  let X := bipartiteLocalAlgebraEquiv hLP b
  have hXjoin : X ∈ (evenSupportAlgebra hω x).map
        (Matrix.leftKroneckerEmbed (n := Config d (SpinChain.rightPair x))) ⊔
      (oddSupportAlgebra hω x).map
        (Matrix.rightKroneckerEmbed (m := Config d (SpinChain.leftPair x))) := by
    have hcontain := evenPairLocalImage_le_support_kroneckerSubmodule hω x ⟨b, ⟨A, rfl⟩, rfl⟩
    rwa [← Matrix.leftKroneckerEmbed_sup_rightKroneckerEmbed_toSubmodule] at hcontain
  let J := embeddedEvenSupportAlgebra hω x ⊔ embeddedOddSupportAlgebra hω x
  let φ := bipartiteMatrixToQuasiLocalObservable (X := fun y : ℤ ↦ Fin (d y)) hLP
  have hleft : (evenSupportAlgebra hω x).map
      (Matrix.leftKroneckerEmbed (n := Config d (SpinChain.rightPair x))) ≤ J.comap φ := by
    rw [StarSubalgebra.map_le_iff_le_comap]; intro a ha
    change φ (Matrix.leftKroneckerEmbed a) ∈ J
    rw [bipartiteMatrixToQuasiLocalObservable_leftKroneckerEmbed]
    exact (show embeddedEvenSupportAlgebra hω x ≤ J from le_sup_left) ⟨a, ha, rfl⟩
  have hright : (oddSupportAlgebra hω x).map
      (Matrix.rightKroneckerEmbed (m := Config d (SpinChain.leftPair x))) ≤ J.comap φ := by
    rw [StarSubalgebra.map_le_iff_le_comap]; intro a ha
    change φ (Matrix.rightKroneckerEmbed a) ∈ J
    rw [bipartiteMatrixToQuasiLocalObservable_rightKroneckerEmbed]
    exact (show embeddedOddSupportAlgebra hω x ≤ J from le_sup_right) ⟨a, ha, rfl⟩
  have hφX : φ X = ω (quasiLocalObservable d (SpinChain.evenPair x) A) := by
    change quasiLocalObservable d (SpinChain.leftPair x ∪ SpinChain.rightPair x)
      ((bipartiteLocalAlgebraEquiv hLP).symm (bipartiteLocalAlgebraEquiv hLP b)) = _
    rw [StarAlgEquiv.symm_apply_apply]
    exact hω.quasiLocalObservable_localRestrictionTo (SpinChain.regionSumset_evenPair x) A
  rw [← hφX]
  exact sup_le hleft hright hXjoin

/-- Norm-closed generation: the site-dependent support algebras generate \(\mathcal A(d)\)
(GNVW, arXiv:0910.3675v2, lines 1276--1279). -/
theorem supportAlgebraJoin_topologicalClosure_eq_top
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) :
    (supportAlgebraJoin hω).topologicalClosure = ⊤ := by
  have hlocal (A : AlgebraicLocalAlgebra d) :
      ω (algebraicToQuasiLocal (fun y : ℤ ↦ Fin (d y)) A) ∈ supportAlgebraJoin hω := by
    have hle : (⨆ x : ℤ, (localObservable d (SpinChain.evenPair x)).range) ≤
        (supportAlgebraJoin hω).comap
          (ω.toStarAlgHom.comp (algebraicToQuasiLocal (fun y : ℤ ↦ Fin (d y)))) := by
      refine iSup_le fun x _ ⟨a, ha⟩ ↦ ?_
      rw [← ha]
      have hE : embeddedEvenSupportAlgebra hω x ≤ supportAlgebraJoin hω := by
        rw [supportAlgebraJoin, ← embeddedSupportAlgebra_even hω x]
        exact le_iSup (fun y : ℤ ↦ embeddedSupportAlgebra hω y) (2 * x)
      have hO : embeddedOddSupportAlgebra hω x ≤ supportAlgebraJoin hω := by
        rw [supportAlgebraJoin, ← embeddedSupportAlgebra_odd hω x]
        exact le_iSup (fun y : ℤ ↦ embeddedSupportAlgebra hω y) (2 * x + 1)
      exact sup_le hE hO (quasiLocalObservable_evenPair_mem_adjacentSupportJoin hω x a)
    exact hle (by rw [iSup_range_localObservable_evenPair]; exact StarSubalgebra.mem_top)
  have hcont : Continuous (ω : QuasiLocalAlgebra d → QuasiLocalAlgebra d) :=
    (NonUnitalStarAlgHom.isometry ω.toStarAlgHom ω.injective).continuous
  refine SetLike.coe_injective ?_
  rw [StarSubalgebra.topologicalClosure_coe, StarSubalgebra.coe_top]
  refine Set.eq_univ_of_univ_subset fun z _ ↦ ?_
  simpa only [StarAlgEquiv.apply_symm_apply] using
    isClosed_property UniformSpace.Completion.denseRange_toComplStarAlgHom
      (p := fun x ↦ ω x ∈ closure (supportAlgebraJoin hω : Set (QuasiLocalAlgebra d)))
      (isClosed_closure.preimage hcont) (fun A ↦ subset_closure (hlocal A)) (ω.symm z)

/-- An observable commuting with every site-indexed support algebra commutes globally
(GNVW, arXiv:0910.3675v2, lines 1279--1282). -/
theorem commute_of_forall_commute_embeddedSupportAlgebra
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) {z : QuasiLocalAlgebra d}
    (hz : ∀ y : ℤ, ∀ r ∈ embeddedSupportAlgebra hω y, Commute z r)
    (a : QuasiLocalAlgebra d) : Commute z a := by
  have hle : supportAlgebraJoin hω ≤
      StarSubalgebra.centralizer ℂ ({z} : Set (QuasiLocalAlgebra d)) := by
    rw [supportAlgebraJoin]
    refine iSup_le fun y r hr ↦ ?_
    rw [StarSubalgebra.mem_centralizer_iff]; rintro g rfl
    have hstar := congrArg star (hz y (star r) (star_mem hr)).eq
    simp only [star_mul, star_star] at hstar
    exact ⟨(hz y r hr).eq, hstar.symm⟩
  have hclosed : IsClosed
      ((StarSubalgebra.centralizer ℂ ({z} : Set (QuasiLocalAlgebra d)) :
        Set (QuasiLocalAlgebra d))) := by
    rw [StarSubalgebra.coe_centralizer]; exact Set.isClosed_centralizer _
  have hall := StarSubalgebra.topologicalClosure_minimal hle hclosed
  rw [supportAlgebraJoin_topologicalClosure_eq_top hω] at hall
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp (hall (StarSubalgebra.mem_top (x := a))) z
    rfl).1

/-! ### Scalar centers and positive full-matrix factor classification -/

private theorem commute_of_mem_sup {S T : StarSubalgebra ℂ (QuasiLocalAlgebra d)}
    {z w : QuasiLocalAlgebra d}
    (hS : ∀ r ∈ S, Commute z r) (hT : ∀ r ∈ T, Commute z r) (hw : w ∈ S ⊔ T) :
    Commute z w := by
  have hle (U : StarSubalgebra ℂ (QuasiLocalAlgebra d)) (hU : ∀ r ∈ U, Commute z r) :
      U ≤ StarSubalgebra.centralizer ℂ ({z} : Set (QuasiLocalAlgebra d)) := by
    intro r hr; rw [StarSubalgebra.mem_centralizer_iff]; rintro g rfl
    have hstar := congrArg star (hU (star r) (star_mem hr)).eq
    simp only [star_mul, star_star] at hstar
    exact ⟨(hU r hr).eq, hstar.symm⟩
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp ((sup_le (hle S hS) (hle T hT)) hw) z rfl).1

/-- Distinct adjacent support joins \(\mathcal R_{2x} \vee \mathcal R_{2x+1}\) and
\(\mathcal R_{2y} \vee \mathcal R_{2y+1}\) commute (GNVW, arXiv:0910.3675v2, lines 1276--1287). -/
theorem adjacentSupportJoin_commute
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x y : ℤ) (hxy : x ≠ y)
    {z w : QuasiLocalAlgebra d}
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

/-- Every site-dependent embedded support algebra \(\mathcal R_y\) has scalar center
(GNVW, arXiv:0910.3675v2, lines 1276--1282). -/
theorem embeddedSupportAlgebra_isCentral
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (y : ℤ) :
    Algebra.IsCentral ℂ ↥(embeddedSupportAlgebra hω y) where
  out z hz := by
    have hcomm (a : QuasiLocalAlgebra d) : Commute (z : QuasiLocalAlgebra d) a := by
      apply commute_of_forall_commute_embeddedSupportAlgebra hω
      intro t r hr
      by_cases hty : t = y
      · subst t
        exact congrArg Subtype.val ((Subalgebra.mem_center_iff.mp hz) ⟨r, hr⟩).symm
      · exact embeddedSupportAlgebra_pairwise_commute hω (Ne.symm hty) z z.property r hr
    obtain ⟨c, hc, _⟩ := existsUnique_eq_smul_one_of_commute (z : QuasiLocalAlgebra d) hcomm
    rw [Algebra.mem_bot]
    refine ⟨c, Subtype.ext ?_⟩
    change algebraMap ℂ (QuasiLocalAlgebra d) c = (z : QuasiLocalAlgebra d)
    simpa only [Algebra.algebraMap_eq_smul_one] using hc.symm

private theorem finiteSupportAlgebra_isCentral
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1))
    (Λ : Finset ℤ) (S : StarSubalgebra ℂ (Matrix (Config d Λ) (Config d Λ) ℂ)) (y : ℤ)
    (hS : S.map (matrixToQuasiLocalObservable d Λ) = embeddedSupportAlgebra hω y) :
    Algebra.IsCentral ℂ ↥S := by
  let f := matrixToQuasiLocalObservable d Λ
  have hf : Function.Injective f :=
    (quasiLocalObservable_injective (fun y : ℤ ↦ Fin (d y)) Λ).comp
      CStarMatrix.ofMatrixStarAlgEquiv.injective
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
\(M_{r}(\mathbb C)\) of positive size \(r \ge 1\) (GNVW, arXiv:0910.3675v2, lines 1278--1282). -/
theorem exists_evenSupportAlgebra_matrix
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    ∃ (r : ℕ) (_ : NeZero r),
      Nonempty (↥(evenSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ) := by
  let : Algebra.IsCentral ℂ ↥(evenSupportAlgebra hω x) := evenSupportAlgebra_isCentral hω x
  exact StarSubalgebra.exists_starAlgEquiv_matrix_of_isCentral (evenSupportAlgebra hω x)

/-- Each odd support factor \(\mathcal R_{2x+1}\) is star-isomorphic to a full matrix algebra
\(M_{r}(\mathbb C)\) of positive size \(r \ge 1\) (GNVW, arXiv:0910.3675v2, lines 1278--1282). -/
theorem exists_oddSupportAlgebra_matrix
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    ∃ (r : ℕ) (_ : NeZero r),
      Nonempty (↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ) := by
  let : Algebra.IsCentral ℂ ↥(oddSupportAlgebra hω x) := oddSupportAlgebra_isCentral hω x
  exact StarSubalgebra.exists_starAlgEquiv_matrix_of_isCentral (oddSupportAlgebra hω x)

/-! ### Both adjacent-generation equalities and site-dependent dimension identities -/

private noncomputable def localAlgebraMatrixEquiv (d : ℤ → ℕ) (Λ : Finset ℤ) :
    LocalAlgebra d Λ ≃⋆ₐ[ℂ]
      Matrix (Fin (Fintype.card (Config d Λ))) (Fin (Fintype.card (Config d Λ))) ℂ :=
  CStarMatrix.ofMatrixStarAlgEquiv.symm.trans
    (Matrix.matrixReindexStarAlgEquiv (Fintype.equivFin (Config d Λ)))

/-- Star-algebra equivalence identifying a finite-region matrix star-subalgebra with its embedded
image in `QuasiLocalAlgebra d`. -/
noncomputable def supportEmbeddingEquiv (Λ : Finset ℤ)
    (S : StarSubalgebra ℂ (Matrix (Config d Λ) (Config d Λ) ℂ)) :
    ↥S ≃⋆ₐ[ℂ] ↥(S.map (matrixToQuasiLocalObservable d Λ)) :=
  S.equivMapOfInjective (matrixToQuasiLocalObservable d Λ)
    ((quasiLocalObservable_injective (fun y : ℤ ↦ Fin (d y)) Λ).comp
      CStarMatrix.ofMatrixStarAlgEquiv.injective)

/-- Full-matrix presentation of \(\mathcal R_{2x} \vee \mathcal R_{2x+1}\) of size \(r s\)
(GNVW, arXiv:0910.3675v2, equation `AARReven`, lines 1276--1287). -/
noncomputable def adjacentSupportJoinMatrixEquiv
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) {r s : ℕ} [NeZero r] [NeZero s]
    (eR : ↥(evenSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (eS : ↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ) :
    ↥(embeddedEvenSupportAlgebra hω x ⊔ embeddedOddSupportAlgebra hω x) ≃⋆ₐ[ℂ]
      Matrix (Fin (r * s)) (Fin (r * s)) ℂ := by
  let : Nontrivial (QuasiLocalAlgebra d) :=
    (quasiLocalObservable_injective (fun y : ℤ ↦ Fin (d y)) ∅).nontrivial
  let eE := (supportEmbeddingEquiv (SpinChain.leftPair x) (evenSupportAlgebra hω x)).symm.trans eR
  let eO := (supportEmbeddingEquiv (SpinChain.rightPair x) (oddSupportAlgebra hω x)).symm.trans eS
  exact StarSubalgebra.commutingSupEquivMatrix _ _ (fun a b ↦
    embeddedSupportAlgebra_pairwise_commute hω (show 2 * x ≠ 2 * x + 1 by omega) a
      (by simpa only [embeddedSupportAlgebra_even] using a.property) b
      (by simpa only [embeddedSupportAlgebra_odd] using b.property)) eE eO

/-- Full-matrix presentation of \(\mathcal R_{2x+1} \vee \mathcal R_{2x+2}\) of size \(r s\)
(GNVW, arXiv:0910.3675v2, equation `AARRodd`, lines 1306--1315). -/
noncomputable def physicalPairSupportJoinMatrixEquiv
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) {r s : ℕ} [NeZero r] [NeZero s]
    (eR : ↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (eS : ↥(evenSupportAlgebra hω (x + 1)) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ) :
    ↥(embeddedOddSupportAlgebra hω x ⊔ embeddedEvenSupportAlgebra hω (x + 1)) ≃⋆ₐ[ℂ]
      Matrix (Fin (r * s)) (Fin (r * s)) ℂ := by
  let : Nontrivial (QuasiLocalAlgebra d) :=
    (quasiLocalObservable_injective (fun y : ℤ ↦ Fin (d y)) ∅).nontrivial
  let eO := (supportEmbeddingEquiv (SpinChain.rightPair x) (oddSupportAlgebra hω x)).symm.trans eR
  let eE := (supportEmbeddingEquiv (SpinChain.leftPair (x + 1))
    (evenSupportAlgebra hω (x + 1))).symm.trans eS
  exact StarSubalgebra.commutingSupEquivMatrix _ _ (fun a b ↦
    embeddedSupportAlgebra_pairwise_commute hω (show 2 * x + 1 ≠ 2 * (x + 1) by omega) a
      (by simpa only [embeddedSupportAlgebra_odd] using a.property) b
      (by simpa only [embeddedSupportAlgebra_even] using b.property)) eO eE

/-- First adjacent-generation equality for site-dependent dimensions:
\(\omega(\mathcal A_{E_x}) = \mathcal R_{2x} \vee \mathcal R_{2x+1}\)
(GNVW, arXiv:0910.3675v2, equation `AARReven`, lines 1276--1287). -/
theorem range_image_evenPair_eq_adjacentSupportJoin
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    (ω.toStarAlgHom.comp (quasiLocalObservable d (SpinChain.evenPair x))).range =
      embeddedEvenSupportAlgebra hω x ⊔ embeddedOddSupportAlgebra hω x := by
  classical
  let J := embeddedEvenSupportAlgebra hω x ⊔ embeddedOddSupportAlgebra hω x
  obtain ⟨r, hr, ⟨eR⟩⟩ := exists_evenSupportAlgebra_matrix hω x
  obtain ⟨s, hs, ⟨eS⟩⟩ := exists_oddSupportAlgebra_matrix hω x
  let : NeZero r := hr; let : NeZero s := hs
  let eJ := adjacentSupportJoinMatrixEquiv hω x eR eS
  let p := Fintype.card (Config d (SpinChain.evenPair x))
  have : NeZero p := ⟨Fintype.card_ne_zero⟩
  let eA := localAlgebraMatrixEquiv d (SpinChain.evenPair x)
  let f := (ω.toStarAlgHom.comp (quasiLocalObservable d (SpinChain.evenPair x))).codRestrict J
    (quasiLocalObservable_evenPair_mem_adjacentSupportJoin hω x)
  let Φ := eJ.toStarAlgHom.comp (f.comp eA.symm.toStarAlgHom)
  have hcentral : Subalgebra.centralizer ℂ (Set.range Φ) = ⊥ := by
    refine le_antisymm ?_ bot_le; intro T hT
    let z : J := eJ.symm T
    have hcomm (A : LocalAlgebra d (SpinChain.evenPair x)) :
        Commute (z : QuasiLocalAlgebra d)
          (ω (quasiLocalObservable d (SpinChain.evenPair x) A)) := by
      have hΦA : Φ (eA A) = eJ (f A) := by
        change eJ (f (eA.symm (eA A))) = eJ (f A); rw [StarAlgEquiv.symm_apply_apply]
      have hc := ((Subalgebra.mem_centralizer_iff ℂ).mp hT (Φ (eA A)) ⟨eA A, rfl⟩).symm
      rw [hΦA] at hc
      have hsub : z * f A = f A * z := eJ.injective <| by
        rw [map_mul, map_mul]
        change eJ (eJ.symm T) * eJ (f A) = eJ (f A) * eJ (eJ.symm T)
        rw [StarAlgEquiv.apply_symm_apply]; exact hc
      exact congrArg Subtype.val hsub
    obtain ⟨c, hc, _⟩ := existsUnique_eq_smul_one_of_commute (z : QuasiLocalAlgebra d)
      (commute_of_forall_commute_image_evenPair ω fun y A ↦ by
        by_cases hyx : y = x
        · subst y; exact hcomm A
        · exact adjacentSupportJoin_commute hω x y (Ne.symm hyx) z.property
            (quasiLocalObservable_evenPair_mem_adjacentSupportJoin hω y A))
    have hTc : T = c • (1 : Matrix (Fin (r * s)) (Fin (r * s)) ℂ) := by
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
      (quasiLocalObservable d (SpinChain.rightPair x)).range := by
  classical
  let J := embeddedOddSupportAlgebra hω x ⊔ embeddedEvenSupportAlgebra hω (x + 1)
  let P := (quasiLocalObservable d (SpinChain.rightPair x)).range
  have hJP : J ≤ P := sup_le
    (fun z hz ↦ by
      have hs := embeddedSupportAlgebra_supportedIn hω (2 * x + 1)
        (by simpa only [embeddedSupportAlgebra_odd] using hz)
      rw [SpinChain.supportRegion_odd] at hs
      exact hs)
    (fun z hz ↦ by
      have hs := embeddedSupportAlgebra_supportedIn hω (2 * (x + 1))
        (by simpa only [embeddedSupportAlgebra_even] using hz)
      rw [SpinChain.supportRegion_even, ← SpinChain.rightPair_eq_leftPair_add_one x] at hs
      exact hs)
  obtain ⟨r, hr, ⟨eR⟩⟩ := exists_oddSupportAlgebra_matrix hω x
  obtain ⟨s, hs, ⟨eS⟩⟩ := exists_evenSupportAlgebra_matrix hω (x + 1)
  let : NeZero r := hr; let : NeZero s := hs
  let eJ := physicalPairSupportJoinMatrixEquiv hω x eR eS
  let eP := StarAlgEquiv.ofInjective (quasiLocalObservable d (SpinChain.rightPair x))
    (quasiLocalObservable_injective (fun y : ℤ ↦ Fin (d y)) (SpinChain.rightPair x))
  let p := Fintype.card (Config d (SpinChain.rightPair x))
  have : NeZero p := ⟨Fintype.card_ne_zero⟩
  let eAmbient : ↥P ≃⋆ₐ[ℂ] Matrix (Fin p) (Fin p) ℂ :=
    eP.symm.trans (localAlgebraMatrixEquiv d (SpinChain.rightPair x))
  let j := J.subtype.codRestrict P fun z ↦ hJP z.property
  let Φ := eAmbient.toStarAlgHom.comp (j.comp eJ.symm.toStarAlgHom)
  have hcentral : Subalgebra.centralizer ℂ (Set.range Φ) = ⊥ := by
    refine le_antisymm ?_ bot_le; intro T hT
    let z : P := eAmbient.symm T
    have hcomm (w : J) : Commute (z : QuasiLocalAlgebra d) (w : QuasiLocalAlgebra d) := by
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
    obtain ⟨c, hc, _⟩ := existsUnique_eq_smul_one_of_commute (z : QuasiLocalAlgebra d)
      (commute_of_forall_commute_embeddedSupportAlgebra hω fun y u hu ↦ by
        by_cases hyO : y = 2 * x + 1
        · subst y
          exact hcomm ⟨u, (show embeddedOddSupportAlgebra hω x ≤ J from le_sup_left)
            (by simpa only [embeddedSupportAlgebra_odd] using hu)⟩
        by_cases hyE : y = 2 * (x + 1)
        · subst y
          exact hcomm ⟨u, (show embeddedEvenSupportAlgebra hω (x + 1) ≤ J from le_sup_right)
            (by simpa only [embeddedSupportAlgebra_even] using hu)⟩
        have hdisj : Disjoint (SpinChain.rightPair x) (SpinChain.supportRegion y) := by
          rcases SpinChain.PropagatesWithin.supportRegion_disjoint_or_consecutive (Ne.symm hyO)
            with h | ⟨u', hu', huy⟩ | ⟨u', huy, hu'⟩
          · simpa only [SpinChain.supportRegion_odd] using h
          · omega
          · omega
        exact QuasiLocalSupportedIn.commute_of_disjoint z.property
          (embeddedSupportAlgebra_supportedIn hω y hu) hdisj)
    have hTc : T = c • (1 : Matrix (Fin p) (Fin p) ℂ) := by
      simpa only [z, StarAlgEquiv.apply_symm_apply, map_smul, map_one] using
        congrArg eAmbient (Subtype.ext hc : z = c • (1 : P))
    rw [Algebra.mem_bot]
    exact ⟨c, by simpa only [Algebra.algebraMap_eq_smul_one] using hTc.symm⟩
  have hΦ := Matrix.StarAlgHom.surjective_of_centralizer_range_eq_bot Φ hcentral
  apply le_antisymm hJP
  intro z hz
  obtain ⟨M, hM⟩ := hΦ (eAmbient ⟨z, hz⟩)
  have hval : (eJ.symm M : QuasiLocalAlgebra d) = z :=
    congrArg Subtype.val (eAmbient.injective hM)
  exact hval ▸ (eJ.symm M).property

/-- Second adjacent-generation equality stated on physical left pairs:
\(\mathcal R_{2x-1} \vee \mathcal R_{2x} = \mathcal A_{L_x}\)
(GNVW, arXiv:0910.3675v2, equation `AARRodd`, lines 1306--1315). -/
theorem adjacentSupportJoin_eq_range_leftPair
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    embeddedOddSupportAlgebra hω (x - 1) ⊔ embeddedEvenSupportAlgebra hω x =
      (quasiLocalObservable d (SpinChain.leftPair x)).range := by
  have h := adjacentSupportJoin_eq_range_rightPair hω (x - 1)
  rwa [sub_add_cancel, SpinChain.rightPair_eq_leftPair_add_one, sub_add_cancel] at h

/-- First site-dependent matrix-size identity:
\(r(2x) r(2x+1) = d(2x) d(2x+1)\)
(GNVW, arXiv:0910.3675v2, lines 1285--1287). -/
theorem evenSupportAlgebra_matrixSize_mul_odd
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) {r s : ℕ} [NeZero r] [NeZero s]
    (eR : ↥(evenSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (eS : ↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ) :
    r * s = d (2 * x) * d (2 * x + 1) := by
  classical
  let eJ := adjacentSupportJoinMatrixEquiv hω x eR eS
  let f := ω.toStarAlgHom.comp (quasiLocalObservable d (SpinChain.evenPair x))
  let eImage : LocalAlgebra d (SpinChain.evenPair x) ≃⋆ₐ[ℂ]
      ↥(embeddedEvenSupportAlgebra hω x ⊔ embeddedOddSupportAlgebra hω x) := by
    rw [← range_image_evenPair_eq_adjacentSupportJoin hω x]
    exact StarAlgEquiv.ofInjective f
      (ω.injective.comp
        (quasiLocalObservable_injective (fun y : ℤ ↦ Fin (d y)) (SpinChain.evenPair x)))
  have hsize := Matrix.matrixAlgEquiv_fin_eq
    ((localAlgebraMatrixEquiv d (SpinChain.evenPair x)).symm.trans (eImage.trans eJ)).toAlgEquiv
  exact hsize.symm.trans (card_config_pair d (by omega : 2 * x ≠ 2 * x + 1))

/-- Second site-dependent matrix-size identity on \(P_x\):
\(r(2x+1) r(2x+2) = d(2x+1) d(2x+2)\)
(GNVW, arXiv:0910.3675v2, lines 1313--1315). -/
theorem oddSupportAlgebra_matrixSize_mul_even_add_one
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) {r s : ℕ} [NeZero r] [NeZero s]
    (eR : ↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (eS : ↥(evenSupportAlgebra hω (x + 1)) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ) :
    r * s = d (2 * x + 1) * d (2 * x + 2) := by
  classical
  let eJ := physicalPairSupportJoinMatrixEquiv hω x eR eS
  let eImage : LocalAlgebra d (SpinChain.rightPair x) ≃⋆ₐ[ℂ]
      ↥(embeddedOddSupportAlgebra hω x ⊔ embeddedEvenSupportAlgebra hω (x + 1)) := by
    rw [adjacentSupportJoin_eq_range_rightPair hω x]
    exact StarAlgEquiv.ofInjective (quasiLocalObservable d (SpinChain.rightPair x))
      (quasiLocalObservable_injective (fun y : ℤ ↦ Fin (d y)) (SpinChain.rightPair x))
  have hsize := Matrix.matrixAlgEquiv_fin_eq
    ((localAlgebraMatrixEquiv d (SpinChain.rightPair x)).symm.trans (eImage.trans eJ)).toAlgEquiv
  exact hsize.symm.trans (card_config_pair d (by omega : 2 * x + 1 ≠ 2 * x + 2))

/-- Second site-dependent matrix-size identity on \(L_x\):
\(r(2x-1) r(2x) = d(2x-1) d(2x)\)
(GNVW, arXiv:0910.3675v2, lines 1313--1315). -/
theorem oddSupportAlgebra_sub_one_matrixSize_mul_even
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) {r s : ℕ} [NeZero r] [NeZero s]
    (eR : ↥(oddSupportAlgebra hω (x - 1)) ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (eS : ↥(evenSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ) :
    r * s = d (2 * x - 1) * d (2 * x) := by
  have h := oddSupportAlgebra_matrixSize_mul_even_add_one hω (x - 1) eR
    (by rwa [sub_add_cancel])
  rwa [show 2 * (x - 1) + 1 = 2 * x - 1 by ring, show 2 * (x - 1) + 2 = 2 * x by ring] at h

/-- Coherent positive site-indexed matrix sizes satisfying both site-dependent GNVW dimension
identities (GNVW, arXiv:0910.3675v2, equations `AARReven` and `AARRodd`, lines 1276--1318). -/
theorem exists_supportAlgebra_matrixSizes_mul
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) :
    ∃ r : ℤ → ℕ, (∀ y, NeZero (r y)) ∧
      (∀ x, Nonempty (↥(evenSupportAlgebra hω x) ≃⋆ₐ[ℂ]
        Matrix (Fin (r (2 * x))) (Fin (r (2 * x))) ℂ)) ∧
      (∀ x, Nonempty (↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ]
        Matrix (Fin (r (2 * x + 1))) (Fin (r (2 * x + 1))) ℂ)) ∧
      (∀ x, r (2 * x) * r (2 * x + 1) = d (2 * x) * d (2 * x + 1)) ∧
      (∀ x, r (2 * x + 1) * r (2 * x + 2) = d (2 * x + 1) * d (2 * x + 2)) := by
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
  have heE (x : ℤ) : Nonempty (↥(evenSupportAlgebra hω x) ≃⋆ₐ[ℂ]
      Matrix (Fin (r (2 * x))) (Fin (r (2 * x))) ℂ) := by rw [hrE]; exact eE x
  have heO (x : ℤ) : Nonempty (↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ]
      Matrix (Fin (r (2 * x + 1))) (Fin (r (2 * x + 1))) ℂ) := by rw [hrO]; exact eO x
  refine ⟨r, hr, heE, heO, fun x ↦ ?_, fun x ↦ ?_⟩
  · let : NeZero (r (2 * x)) := hr (2 * x)
    let : NeZero (r (2 * x + 1)) := hr (2 * x + 1)
    obtain ⟨e1⟩ := heE x; obtain ⟨e2⟩ := heO x
    exact evenSupportAlgebra_matrixSize_mul_odd hω x e1 e2
  · let : NeZero (r (2 * x + 1)) := hr (2 * x + 1)
    let : NeZero (r (2 * x + 2)) := hr (2 * x + 2)
    obtain ⟨e1⟩ := heO x
    have h2 := heE (x + 1); rw [show 2 * (x + 1) = 2 * x + 2 by ring] at h2
    obtain ⟨e2⟩ := h2
    exact oddSupportAlgebra_matrixSize_mul_even_add_one hω x e1 e2

end PropagatesWithin

end SiteDependentChain
