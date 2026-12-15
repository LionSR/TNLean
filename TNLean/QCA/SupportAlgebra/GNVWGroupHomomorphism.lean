/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.QCA.Automorphism.CompatibleLocalAutomorphism
import TNLean.QCA.SupportAlgebra.GNVWRegroupingInvariance

/-!
# Group homomorphism and tensor-product multiplicativity of the GNVW index

Defines the canonical positive-rational GNVW index for finite-propagation star-automorphisms of a
homogeneous spin chain and proves the identity, composition, inverse, bundled group homomorphism,
and stacked-chain (tensor-product) multiplicativity laws (GNVW `arXiv:0910.3675v2`, Thm 6, §7.2;
CPSV `arXiv:1703.09188`, Appendix, lines 2292--2334).
-/

open scoped BigOperators ComplexOrder Kronecker Pointwise TensorProduct
open UniformSpace (Completion)
open StarSubalgebra (map_map map_mono map_id mem_map mem_comap)
open StarAlgEquiv (toStarAlgHom_apply apply_symm_apply symm_apply_apply trans_apply)
open StarAlgHom (comp_apply range_eq_map_top)
open CStarMatrix (ofMatrixStarAlgEquiv)

/-! ### Site-dependent identity, composition, and intertwined tensor laws -/

namespace SiteDependentChain

open SpinSystem hiding LocalAlgebra AlgebraicLocalAlgebra QuasiLocalAlgebra
  localObservable quasiLocalObservable matrixToQuasiLocalObservable PropagatesWithin

section RangeAux
variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T] [Algebra ℂ R] [Algebra ℂ S]
  [Algebra ℂ T] [StarRing R] [StarRing S] [StarRing T]
private lemma range_comp_equiv [StarModule ℂ T] (f : S →⋆ₐ[ℂ] T) (e : R ≃⋆ₐ[ℂ] S) :
    (f.comp e.toStarAlgHom).range = f.range :=
  le_antisymm (fun _ ⟨a, h⟩ ↦ ⟨e a, h⟩) fun _ ⟨b, h⟩ ↦
    ⟨e.symm b, by change f (e (e.symm b)) = _; rw [e.apply_symm_apply]; exact h⟩
private lemma starAlgEquiv_continuous {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) : Continuous e :=
  (NonUnitalStarAlgHom.isometry e.toStarAlgHom e.injective).continuous
end RangeAux

section SiteDependentLaws
open SpinSystem.PropagatesWithin
variable {d : ℤ → ℕ} [∀ y, NeZero (d y)]
  {ω ω₁ ω₂ : QuasiLocalAlgebra d ≃⋆ₐ[ℂ] QuasiLocalAlgebra d}
private lemma gnvwIndex_tensor_of_intertwined {d₁ d₂ d₁₂ : ℤ → ℕ}
    [∀ y, NeZero (d₁ y)] [∀ y, NeZero (d₂ y)] [∀ y, NeZero (d₁₂ y)]
    {η₁ : QuasiLocalAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalAlgebra d₁}
    {η₂ : QuasiLocalAlgebra d₂ ≃⋆ₐ[ℂ] QuasiLocalAlgebra d₂}
    {η₁₂ : QuasiLocalAlgebra d₁₂ ≃⋆ₐ[ℂ] QuasiLocalAlgebra d₁₂}
    (h₁ : PropagatesWithin η₁ (Finset.Icc (-1) 1)) (h₂ : PropagatesWithin η₂ (Finset.Icc (-1) 1))
    (h₁₂ : PropagatesWithin η₁₂ (Finset.Icc (-1) 1))
    (jL : QuasiLocalAlgebra d₁ →⋆ₐ[ℂ] QuasiLocalAlgebra d₁₂)
    (jR : QuasiLocalAlgebra d₂ →⋆ₐ[ℂ] QuasiLocalAlgebra d₁₂)
    (hjL : Function.Injective jL) (hjR : Function.Injective jR) (hjC : ∀ x y, Commute (jL x) (jR y))
    (hjRng : ∀ Λ, (quasiLocalObservable d₁₂ Λ).range =
      ((quasiLocalObservable d₁ Λ).range).map jL ⊔ ((quasiLocalObservable d₂ Λ).range).map jR)
    (hJL : (complHom η₁₂).comp jL = jL.comp (complHom η₁))
    (hJR : (complHom η₁₂).comp jR = jR.comp (complHom η₂)) (hd0 : d₁₂ 0 = d₁ 0 * d₂ 0) :
    gnvwIndex h₁₂ = gnvwIndex h₁ * gnvwIndex h₂ := by
  let _ : Nontrivial (QuasiLocalAlgebra d₁₂) :=
    (quasiLocalObservable_injective (fun y : ℤ ↦ Fin (d₁₂ y)) ∅).nontrivial
  have hL' {U Λ} (h : U ≤ (quasiLocalObservable d₁ Λ).range) :=
    (map_mono h).trans (le_sup_left.trans_eq (hjRng Λ).symm)
  have hR' {U Λ} (h : U ≤ (quasiLocalObservable d₂ Λ).range) :=
    (map_mono h).trans (le_sup_right.trans_eq (hjRng Λ).symm)
  have hEven : embeddedEvenSupportAlgebra h₁₂ 0 =
      (embeddedEvenSupportAlgebra h₁ 0).map jL ⊔ (embeddedEvenSupportAlgebra h₂ 0).map jR :=
    embeddedEvenSupportAlgebra_eq_of_split h₁₂ 0
      (sup_le (hL' (evenSupport_le_leftPair h₁ 0)) (hR' (evenSupport_le_leftPair h₂ 0)))
      (sup_le (hL' (oddSupport_le_rightPair h₁ 0)) (hR' (oddSupport_le_rightPair h₂ 0)))
      (by rw [starRange_comp, hjRng (SpinChain.evenPair 0), StarSubalgebra.map_sup, map_map,
            map_map, hJL, hJR, ← map_map, ← map_map, ← starRange_comp (complHom η₁),
            ← starRange_comp (complHom η₂), show complHom η₁ = η₁.toStarAlgHom from rfl,
            show complHom η₂ = η₂.toStarAlgHom from rfl,
            h₁.range_image_evenPair_eq_adjacentSupportJoin 0,
            h₂.range_image_evenPair_eq_adjacentSupportJoin 0, StarSubalgebra.map_sup,
            StarSubalgebra.map_sup]; exact sup_sup_sup_comm _ _ _ _)
  obtain ⟨e₁⟩ := (supportAlgebraMatrixSize_spec h₁).2.1 0
  obtain ⟨e₂⟩ := (supportAlgebraMatrixSize_spec h₂).2.1 0
  let s := supportAlgebraMatrixSize h₁ (2 * 0) * supportAlgebraMatrixSize h₂ (2 * 0)
  let eF : ↥(embeddedEvenSupportAlgebra h₁₂ 0) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ := by
    rw [hEven]; exact StarSubalgebra.commutingSupEquivMatrix _ _
      (fun ⟨_, ⟨x, _, rfl⟩⟩ ⟨_, ⟨y, _, rfl⟩⟩ ↦ hjC x y)
      (((embeddedEvenSupportAlgebra h₁ 0).equivMapOfInjective jL hjL).symm.trans
        ((supportEmbeddingEquiv (SpinChain.leftPair 0) (evenSupportAlgebra h₁ 0)).symm.trans e₁))
      (((embeddedEvenSupportAlgebra h₂ 0).equivMapOfInjective jR hjR).symm.trans
        ((supportEmbeddingEquiv (SpinChain.leftPair 0) (evenSupportAlgebra h₂ 0)).symm.trans e₂))
  apply Subtype.ext; change (gnvwIndex h₁₂ : ℚ) = (gnvwIndex h₁ : ℚ) * (gnvwIndex h₂ : ℚ)
  rw [coe_gnvwIndex_eq_of_evenSupportAlgebra_equiv h₁₂ 0
      ((supportEmbeddingEquiv (SpinChain.leftPair 0) (evenSupportAlgebra h₁₂ 0)).trans eF),
    coe_gnvwIndex_eq_even h₁ 0, coe_gnvwIndex_eq_even h₂ 0, mul_zero,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hd0]
  simp only [s, mul_zero]; push_cast; rw [mul_div_mul_comm]
/-- Two-site pairing map \(n \mapsto 2n\) (GNVW, arXiv:0910.3675v2, Section 7.2). -/
def doubleSite (n : ℤ) : ℤ := 2 * n
/-- `doubleSite` is strictly increasing. -/
theorem strictMono_doubleSite : StrictMono doubleSite := fun _ _ h ↦ by unfold doubleSite; omega
/-- After two-site pairing \(n \mapsto 2n\), the composition of two nearest-neighbour
site-dependent automorphisms propagates within \(\{-1, 0, 1\}\) (GNVW, arXiv:0910.3675v2, §7.2). -/
theorem PropagatesWithin.trans_regroupDouble (hω₁ : PropagatesWithin ω₁ (Finset.Icc (-1) 1))
    (hω₂ : PropagatesWithin ω₂ (Finset.Icc (-1) 1)) :
    PropagatesWithin (regroupAut strictMono_doubleSite (ω₁.trans ω₂)) (Finset.Icc (-1) 1) := by
  let Φ := regroupQuasiLocalEquiv d strictMono_doubleSite
  have hsub Λ : SpinChain.regionSumset (SpinChain.regionSumset
      (regroupExpand doubleSite Λ) (Finset.Icc (-1) 1)) (Finset.Icc (-1) 1) ⊆
      regroupExpand doubleSite (SpinChain.regionSumset Λ (Finset.Icc (-1) 1)) := fun z hz ↦ by
    obtain ⟨w, hw, b, hb, rfl⟩ := (SpinChain.mem_regionSumset z _ _).mp hz
    obtain ⟨y, hy, a, ha, rfl⟩ := (SpinChain.mem_regionSumset w _ _).mp hw
    simp only [regroupExpand, Finset.mem_biUnion, regroupCell, doubleSite, Finset.mem_Ico] at hy ⊢
    obtain ⟨n, hn, _, _⟩ := hy; rw [Finset.mem_Icc] at ha hb
    refine ⟨(y + a + b) / 2, (SpinChain.mem_regionSumset _ _ _).mpr ⟨n, hn, (y + a + b) / 2 - n,
      by rw [Finset.mem_Icc]; omega, by ring⟩, by omega, by omega⟩
  rintro Λ _ ⟨A, rfl⟩
  refine mem_starRange_iff.mp <| (show ((complHom (regroupAut strictMono_doubleSite
      (ω₁.trans ω₂))).comp (quasiLocalObservable _ Λ)).range ≤
        (quasiLocalObservable _ (SpinChain.regionSumset Λ (Finset.Icc (-1) 1))).range by
    rw [← map_complHom_symm_map Φ ((complHom _).comp _).range,
      regroup_range_image strictMono_doubleSite (ω₁.trans ω₂) Λ,
      ← map_complHom_symm_map Φ (quasiLocalObservable _ _).range,
      regroupQuasiLocalEquiv_map d strictMono_doubleSite _]
    exact map_mono fun _ hz ↦ by
      obtain ⟨B, rfl⟩ := mem_starRange_iff.mp hz
      exact range_quasiLocalObservable_mono _ (hsub Λ) (hω₂ _ _ (hω₁ _ _ ⟨B, rfl⟩))) ⟨A, rfl⟩

/-- Multiplicativity of the site-dependent GNVW index under composition of two nearest-neighbour
automorphisms after two-site pairing (GNVW, arXiv:0910.3675v2, Theorem 6 and Section 7.2). -/
theorem PropagatesWithin.gnvwIndex_trans_regroupDouble
    (hω₁ : PropagatesWithin ω₁ (Finset.Icc (-1) 1))
    (hω₂ : PropagatesWithin ω₂ (Finset.Icc (-1) 1)) :
    gnvwIndex (hω₁.trans_regroupDouble hω₂) = gnvwIndex hω₁ * gnvwIndex hω₂ := by
  let _ : Nontrivial (QuasiLocalAlgebra d) :=
    (quasiLocalObservable_injective (fun y : ℤ ↦ Fin (d y)) ∅).nontrivial
  let q := quasiLocalObservable d; let h12 := hω₁.trans_regroupDouble hω₂
  let hω₂' := hω₂.regroup strictMono_shiftOne
  let Φ := regroupQuasiLocalEquiv d strictMono_doubleSite
  let Φ₁ := regroupQuasiLocalEquiv d strictMono_shiftOne
  let R0 := embeddedEvenSupportAlgebra hω₁ 0; let R3 := embeddedOddSupportAlgebra hω₁ 1
  let S0 := (embeddedEvenSupportAlgebra hω₂' 0).map (complHom Φ₁)
  let S1 := (embeddedOddSupportAlgebra hω₂' 0).map (complHom Φ₁)
  let FL := R0.map (complHom ω₂) ⊔ S0; let FR := S1 ⊔ R3.map (complHom ω₂)
  have hShift0 : ((complHom ω₂).comp (q (SpinChain.rightPair 0))).range = S0 ⊔ S1 := by
    rw [show SpinChain.rightPair 0 = regroupExpand shiftOne (SpinChain.evenPair 0) by
        ext y; simp [SpinChain.rightPair, SpinChain.evenPair, regroupExpand, regroupCell,
          shiftOne]; omega, ← regroup_range_image strictMono_shiftOne ω₂,
      show complHom (regroupAut strictMono_shiftOne ω₂) =
        (regroupAut strictMono_shiftOne ω₂).toStarAlgHom from rfl,
      hω₂'.range_image_evenPair_eq_adjacentSupportJoin 0, StarSubalgebra.map_sup]
  have hSplit : ((complHom (ω₁.trans ω₂)).comp
      (q (regroupExpand doubleSite (SpinChain.evenPair 0)))).range = FL ⊔ FR := by
    rw [starRange_trans ω₁ ω₂, show ((complHom ω₁).comp
        (q (regroupExpand doubleSite (SpinChain.evenPair 0)))).range =
        R0 ⊔ (q (SpinChain.rightPair 0)).range ⊔ R3 by
      rw [show regroupExpand doubleSite (SpinChain.evenPair 0) =
            SpinChain.evenPair 0 ∪ SpinChain.evenPair 1 by
              ext y; simp [SpinChain.evenPair, regroupExpand, regroupCell, doubleSite]; omega,
        starRange_comp,
        range_quasiLocalObservable_union _ (Finset.disjoint_left.mpr fun y h1 h2 ↦ by
          simp [SpinChain.evenPair] at h1 h2; omega), StarSubalgebra.map_sup, ← starRange_comp,
        ← starRange_comp, show complHom ω₁ = ω₁.toStarAlgHom from rfl,
        hω₁.range_image_evenPair_eq_adjacentSupportJoin 0,
        hω₁.range_image_evenPair_eq_adjacentSupportJoin 1,
        ← hω₁.adjacentSupportJoin_eq_range_rightPair 0, zero_add]; simp only [R0, R3, sup_assoc],
      StarSubalgebra.map_sup, StarSubalgebra.map_sup, ← starRange_comp, hShift0]
    simp only [FL, FR, sup_assoc]
  have hmapSymm Λ : ((q (regroupExpand doubleSite Λ)).range).map (complHom Φ.symm) =
      (quasiLocalObservable (regroupDim d doubleSite) Λ).range := by
    rw [← regroupQuasiLocalEquiv_map d strictMono_doubleSite Λ, map_complHom_symm_map Φ]
  have hω₂B {U Λ Γ} (hU : U ≤ (q Λ).range) (h : SpinChain.regionSumset Λ (Finset.Icc (-1) 1) ⊆ Γ) :
      U.map (complHom ω₂) ≤ (q Γ).range := fun _ hz ↦ by
    obtain ⟨_, hx, rfl⟩ := (mem_map (f := complHom ω₂)).mp hz
    exact range_quasiLocalObservable_mono _ h (hω₂ _ _ (hU hx))
  have hSh {U Λ Γ} (hU : U ≤ (quasiLocalObservable (regroupDim d shiftOne) Λ).range)
      (h : regroupExpand shiftOne Λ ⊆ Γ) : U.map (complHom Φ₁) ≤ (q Γ).range :=
    ((map_mono hU).trans_eq (regroupQuasiLocalEquiv_map d strictMono_shiftOne _)).trans
      (range_quasiLocalObservable_mono _ h)
  have hEven12 : embeddedEvenSupportAlgebra h12 0 = FL.map (complHom Φ.symm) :=
    embeddedEvenSupportAlgebra_eq_of_split h12 0
      ((map_mono (sup_le (hω₂B (evenSupport_le_leftPair hω₁ 0) fun z hz ↦ by
          obtain ⟨_, hy, _, ha, rfl⟩ := (SpinChain.mem_regionSumset z _ _).mp hz
          simp [regroupExpand, regroupCell, doubleSite, SpinChain.leftPair] at hy ha ⊢; omega)
        (hSh (evenSupport_le_leftPair hω₂' 0) fun _ h ↦ by
          simp [regroupExpand, regroupCell, doubleSite, shiftOne, SpinChain.leftPair] at h ⊢
          omega))).trans_eq (hmapSymm _))
      ((map_mono (sup_le
        (hSh (oddSupport_le_rightPair hω₂' 0) fun _ h ↦ by
          simp [regroupExpand, regroupCell, doubleSite, shiftOne, SpinChain.rightPair] at h ⊢
          omega)
        (hω₂B (oddSupport_le_rightPair hω₁ 1) fun z hz ↦ by
          obtain ⟨_, hy, _, ha, rfl⟩ := (SpinChain.mem_regionSumset z _ _).mp hz
          simp [regroupExpand, regroupCell, doubleSite, SpinChain.rightPair] at hy ha ⊢
          omega))).trans_eq (hmapSymm _))
      (by rw [← StarSubalgebra.map_sup, ← hSplit,
            ← regroup_range_image strictMono_doubleSite (ω₁.trans ω₂), map_complHom_symm_map Φ])
  have hComm : ∀ a : ↥(R0.map (complHom ω₂)), ∀ b : ↥S0,
      Commute (a : QuasiLocalAlgebra d) (b : QuasiLocalAlgebra d) := by
    rintro ⟨_, ha⟩ ⟨b, hb⟩
    obtain ⟨x, hx, rfl⟩ := (mem_map (f := complHom ω₂)).mp ha
    obtain ⟨B, hB⟩ := mem_starRange_iff.mp (hShift0 ▸ StarSubalgebra.mem_sup_left hb)
    change Commute (ω₂ x) b; rw [← hB]
    exact (QuasiLocalSupportedIn.commute_of_disjoint (evenSupport_le_leftPair hω₁ 0 hx)
      ⟨B, rfl⟩ (SpinChain.disjoint_leftPair_rightPair 0)).map ω₂
  obtain ⟨eR0⟩ := (supportAlgebraMatrixSize_spec hω₁).2.1 0
  obtain ⟨eS0⟩ := (supportAlgebraMatrixSize_spec hω₂').2.1 0
  let s := supportAlgebraMatrixSize hω₁ (2 * 0) * supportAlgebraMatrixSize hω₂' (2 * 0)
  let e12 : ↥(embeddedEvenSupportAlgebra h12 0) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ := by
    rw [hEven12]; exact (complEquivMap Φ.symm FL).symm.trans
      (StarSubalgebra.commutingSupEquivMatrix _ _ hComm
        ((complEquivMap ω₂ R0).symm.trans
          ((supportEmbeddingEquiv (SpinChain.leftPair 0) (evenSupportAlgebra hω₁ 0)).symm.trans
            eR0))
        ((complEquivMap Φ₁ _).symm.trans
          ((supportEmbeddingEquiv (SpinChain.leftPair 0) (evenSupportAlgebra hω₂' 0)).symm.trans
            eS0)))
  apply Subtype.ext; change (gnvwIndex h12 : ℚ) = (gnvwIndex hω₁ : ℚ) * (gnvwIndex hω₂ : ℚ)
  rw [← hω₂.gnvwIndex_shiftOne,
    coe_gnvwIndex_eq_of_evenSupportAlgebra_equiv h12 0
      ((supportEmbeddingEquiv (SpinChain.leftPair 0) (evenSupportAlgebra h12 0)).trans e12),
    coe_gnvwIndex_eq_even hω₁ 0, coe_gnvwIndex_eq_even hω₂' 0, mul_zero,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    show regroupDim d doubleSite 0 = d 0 * d 1 by rw [regroupDim, show regroupCell doubleSite 0 =
      {0, 1} by ext y; simp [regroupCell, doubleSite]; omega, Finset.prod_pair (by omega)],
    show regroupDim d shiftOne 0 = d 1 by rw [regroupDim, show regroupCell shiftOne 0 = {1} by
      ext y; simp [regroupCell, shiftOne]; omega, Finset.prod_singleton]]
  simp only [s, mul_zero]; push_cast; rw [mul_div_mul_comm]
end SiteDependentLaws
end SiteDependentChain

/-! ### Canonical finite-propagation GNVW index and group homomorphism laws -/

namespace SpinChain

open SiteDependentChain (complHom complHom_eq mem_starRange_iff starRange_comp starRange_trans
  map_complHom_symm_map range_comp_equiv starAlgEquiv_continuous homogQuasiLocalEquiv
  homogQuasiLocalEquiv_range regroupQuasiLocalEquiv regroupQuasiLocalEquiv_map regroupAut
  propagatesWithin_homogConjugate gnvwIndex_homogConjugate_eq gnvwIndex_eq_of_regionPreservingEquiv
  gnvwIndex_tensor_of_intertwined doubleSite strictMono_doubleSite)

private lemma homogQuasiLocalEquiv_symm_map (γ : Type*) [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (Δ : Finset ℤ) :
    ((SiteDependentChain.quasiLocalObservable (fun _ ↦ Fintype.card γ) Δ).range).map
        (complHom (homogQuasiLocalEquiv γ).symm) = (quasiLocalObservable γ Δ).range := by
  rw [← homogQuasiLocalEquiv_range γ Δ, ← complHom_eq (homogQuasiLocalEquiv γ),
    map_complHom_symm_map]

section GroupHomomorphism
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  {ω ω₁ ω₂ : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α}
/-- Canonical positive-rational GNVW index (GNVW, arXiv:0910.3675v2, Thm 6, §7.2). -/
noncomputable def HasFinitePropagation.gnvwIndex (hω : HasFinitePropagation ω) :
    {q : ℚ // 0 < q} := Classical.choose hω.existsUnique_blocked_gnvwIndex
/-- Agreement with the blocked nearest-neighbour index (GNVW, arXiv:0910.3675v2, §7.2). -/
theorem HasFinitePropagation.gnvwIndex_eq_blocked (hω : HasFinitePropagation ω) (k : ℕ) [NeZero k]
    (hk : PropagatesWithin (blockedAutomorphism α k ω) (Finset.Icc (-1) 1)) :
    hω.gnvwIndex = SpinSystem.PropagatesWithin.gnvwIndex hk :=
  ((Classical.choose_spec hω.existsUnique_blocked_gnvwIndex).1 k hk).symm
/-- Uniqueness characterization of `HasFinitePropagation.gnvwIndex`. -/
theorem HasFinitePropagation.gnvwIndex_unique (hω : HasFinitePropagation ω) {q : {q : ℚ // 0 < q}}
    (hq : ∀ (k : ℕ) [NeZero k]
      (hk : PropagatesWithin (blockedAutomorphism α k ω) (Finset.Icc (-1) 1)),
      SpinSystem.PropagatesWithin.gnvwIndex hk = q) : hω.gnvwIndex = q :=
  ((Classical.choose_spec hω.existsUnique_blocked_gnvwIndex).2 q hq).symm
/-- Agreement with `SpinSystem.PropagatesWithin.gnvwIndex` (GNVW, arXiv:0910.3675v2, §7.2). -/
theorem HasFinitePropagation.gnvwIndex_eq_of_propagatesWithin (hω : HasFinitePropagation ω)
    (hnn : PropagatesWithin ω (Finset.Icc (-1) 1)) :
    hω.gnvwIndex = SpinSystem.PropagatesWithin.gnvwIndex hnn :=
  (hω.gnvwIndex_eq_blocked 1 (hnn.blockedNearestNeighbor 1)).trans (hnn.gnvwIndex_blocked 1)
/-- Strict positivity of `HasFinitePropagation.gnvwIndex`. -/
theorem HasFinitePropagation.gnvwIndex_pos (hω : HasFinitePropagation ω) :
    (0 : ℚ) < hω.gnvwIndex := hω.gnvwIndex.property
/-- Nonvanishing of `HasFinitePropagation.gnvwIndex`. -/
theorem HasFinitePropagation.gnvwIndex_ne_zero (hω : HasFinitePropagation ω) :
    (hω.gnvwIndex : ℚ) ≠ 0 := ne_of_gt hω.gnvwIndex.property
private lemma gnvwIndex_congr {η₁ η₂ : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α}
    (h : η₁ = η₂) (h₁ : HasFinitePropagation η₁) (h₂ : HasFinitePropagation η₂) :
    h₁.gnvwIndex = h₂.gnvwIndex := by subst h; rfl
/-- The identity propagates within \(\{-1, 0, 1\}\) (GNVW, arXiv:0910.3675v2, Thm 6). -/
theorem propagatesWithin_refl (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    PropagatesWithin (StarAlgEquiv.refl ℂ (QuasiLocalAlgebra α)) (Finset.Icc (-1) 1) :=
  fun _ _ hx ↦ hx.mono fun y hy ↦ (mem_regionSumset y _ _).mpr ⟨y, hy, 0, by simp, by ring⟩
/-- The identity has finite propagation (GNVW, arXiv:0910.3675v2, Thm 6). -/
theorem hasFinitePropagation_refl (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    HasFinitePropagation (StarAlgEquiv.refl ℂ (QuasiLocalAlgebra α)) :=
  ⟨Finset.Icc (-1) 1, propagatesWithin_refl α⟩
/-- Composition homomorphism law: \(\operatorname{ind}(\omega_1 \circ \omega_2) =
\operatorname{ind}(\omega_1)\operatorname{ind}(\omega_2)\) (GNVW, arXiv:0910.3675v2, Thm 6). -/
theorem HasFinitePropagation.gnvwIndex_trans (hω₁ : HasFinitePropagation ω₁)
    (hω₂ : HasFinitePropagation ω₂) :
    HasFinitePropagation.gnvwIndex (hω₁.trans hω₂) = hω₁.gnvwIndex * hω₂.gnvwIndex := by
  obtain ⟨R₁, hR₁⟩ := hω₁.exists_symmetric_Icc; obtain ⟨R₂, hR₂⟩ := hω₂.exists_symmetric_Icc
  obtain ⟨B, _, h1B, h2B⟩ : ∃ B : ℕ, NeZero B ∧ R₁ ≤ B ∧ R₂ ≤ B :=
    ⟨max R₁ R₂ + 1, ⟨Nat.succ_ne_zero _⟩, le_trans (le_max_left _ _) (Nat.le_succ _),
      le_trans (le_max_right _ _) (Nat.le_succ _)⟩
  have : NeZero (2 * B) := ⟨mul_ne_zero (by decide) (NeZero.ne B)⟩
  have hb₁ := (PropagatesWithin.blocked hR₁).mono (blockedNeighborhood_symmetric_Icc_subset h1B)
  have hb₂ := (PropagatesWithin.blocked hR₂).mono (blockedNeighborhood_symmetric_Icc_subset h2B)
  have hb₁₂ : PropagatesWithin (blockedAutomorphism α (2 * B) (ω₁.trans ω₂)) (Finset.Icc (-1) 1) :=
    (PropagatesWithin.blocked ((hR₁.trans hR₂).mono fun z hz ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := (mem_regionSumset z _ _).mp hz
      rw [Finset.mem_Icc] at ha hb ⊢; push_cast; constructor <;> omega)).mono
      (blockedNeighborhood_symmetric_Icc_subset le_rfl)
  let hS₁ := propagatesWithin_homogConjugate hb₁; let hS₂ := propagatesWithin_homogConjugate hb₂
  let HB := homogQuasiLocalEquiv (Fin B → α); let H2B := homogQuasiLocalEquiv (Fin (2 * B) → α)
  let KB := quasiLocalBlocking α B; let K2B := quasiLocalBlocking α (2 * B)
  let Φ := regroupQuasiLocalEquiv (fun _ ↦ Fintype.card (Fin B → α)) strictMono_doubleSite
  have hexp Λ : expandedRegion B (SiteDependentChain.regroupExpand doubleSite Λ) =
      expandedRegion (2 * B) Λ := by
    have hB : (0 : ℤ) < B := by exact_mod_cast NeZero.pos B
    have h2B' : (0 : ℤ) < 2 * B := by omega
    ext z; simp only [mem_expandedRegion, Int.divModEquiv_apply, SiteDependentChain.regroupExpand,
      Finset.mem_biUnion, SiteDependentChain.regroupCell, doubleSite, Finset.mem_Ico]
    have := Int.emod_add_mul_ediv z (B : ℤ); have := Int.emod_nonneg z hB.ne'
    have := Int.emod_lt_of_pos z hB; have := Int.emod_add_mul_ediv z (2 * (B : ℤ))
    have := Int.emod_nonneg z h2B'.ne'; have := Int.emod_lt_of_pos z h2B'; push_cast
    exact ⟨fun ⟨n, hn, _, _⟩ ↦ by rwa [show z / (2 * (B : ℤ)) = n by nlinarith],
      fun hz ↦ ⟨z / (2 * (B : ℤ)), hz, by nlinarith, by nlinarith⟩⟩
  have hEq := gnvwIndex_eq_of_regionPreservingEquiv (hS₁.trans_regroupDouble hS₂)
    (propagatesWithin_homogConjugate hb₁₂) ((((Φ.trans HB.symm).trans KB).trans K2B.symm).trans H2B)
    (by rw [SiteDependentChain.regroupDim,
          show SiteDependentChain.regroupCell doubleSite 0 = {0, 1} by
            ext y; simp [SiteDependentChain.regroupCell, doubleSite]; omega,
          Finset.prod_pair (by omega)]; simp [← pow_add, two_mul])
    (fun Λ ↦ by rw [starRange_trans _ H2B, starRange_trans _ K2B.symm, starRange_trans _ KB,
      starRange_trans Φ HB.symm, starRange_comp (complHom Φ),
      regroupQuasiLocalEquiv_map _ strictMono_doubleSite Λ,
      homogQuasiLocalEquiv_symm_map (Fin B → α) _, complHom_eq KB,
      quasiLocalBlocking_range α B _, hexp Λ, ← quasiLocalBlocking_range α (2 * B) Λ,
      ← complHom_eq K2B, map_complHom_symm_map K2B, complHom_eq H2B,
      homogQuasiLocalEquiv_range (Fin (2 * B) → α) Λ])
    fun x ↦ by simp only [Φ, HB, H2B, KB, K2B, regroupAut, blockedAutomorphism, trans_apply,
      apply_symm_apply, symm_apply_apply]
  rw [HasFinitePropagation.gnvwIndex_eq_blocked (hω₁.trans hω₂) (2 * B) hb₁₂,
    hω₁.gnvwIndex_eq_blocked B hb₁, hω₂.gnvwIndex_eq_blocked B hb₂,
    ← gnvwIndex_homogConjugate_eq hb₁₂, ← gnvwIndex_homogConjugate_eq hb₁,
    ← gnvwIndex_homogConjugate_eq hb₂, ← hEq, hS₁.gnvwIndex_trans_regroupDouble hS₂]
/-- Identity law: \(\operatorname{ind}(\mathrm{id}) = 1\) (GNVW, arXiv:0910.3675v2, Thm 6). -/
theorem HasFinitePropagation.gnvwIndex_refl (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    (hasFinitePropagation_refl α).gnvwIndex = 1 :=
  mul_left_cancel (a := (hasFinitePropagation_refl α).gnvwIndex)
    ((HasFinitePropagation.gnvwIndex_trans (hasFinitePropagation_refl α) _).symm.trans
      ((gnvwIndex_congr (by ext x; rfl) _ _).trans (mul_one _).symm))
/-- Nearest-neighbour identity law (GNVW, arXiv:0910.3675v2, Thm 6). -/
theorem PropagatesWithin.gnvwIndex_refl (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    SpinSystem.PropagatesWithin.gnvwIndex (propagatesWithin_refl α) = 1 :=
  ((hasFinitePropagation_refl α).gnvwIndex_eq_of_propagatesWithin _).symm.trans
    (HasFinitePropagation.gnvwIndex_refl α)
/-- Inverse law: \(\operatorname{ind}(\omega^{-1}) = \operatorname{ind}(\omega)^{-1}\) (GNVW). -/
theorem HasFinitePropagation.gnvwIndex_symm (hω : HasFinitePropagation ω) :
    HasFinitePropagation.gnvwIndex hω.symm = (hω.gnvwIndex)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right; rw [← HasFinitePropagation.gnvwIndex_trans hω hω.symm]
  exact (gnvwIndex_congr (by ext x; exact ω.symm_apply_apply x) _
    (hasFinitePropagation_refl α)).trans (HasFinitePropagation.gnvwIndex_refl α)
/-- Subgroup of finite-propagation star-automorphisms (GNVW, arXiv:0910.3675v2, Thm 6). -/
def finitePropagationSubgroup (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    Subgroup (QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α) where
  carrier := {ω | HasFinitePropagation ω}; mul_mem' {_ _} h₁ h₂ := h₂.trans h₁
  one_mem' := hasFinitePropagation_refl α; inv_mem' {_} h := h.symm
/-- Subgroup of one-dimensional QCAs (GNVW, arXiv:0910.3675v2, Thm 6). -/
def qcaSubgroup (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    Subgroup (QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α) where
  carrier := {ω | IsQCA ω}; mul_mem' {_ _} h₁ h₂ := h₂.trans h₁
  one_mem' := isQCA_refl; inv_mem' {_} h := h.symm
/-- Group homomorphism on finite-propagation automorphisms into \(\mathbb Q_{>0}\) (GNVW, Thm 6). -/
noncomputable def gnvwIndexHom (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    finitePropagationSubgroup α →* {q : ℚ // 0 < q} where
  toFun ω := ω.property.gnvwIndex; map_one' := HasFinitePropagation.gnvwIndex_refl α
  map_mul' ω₁ ω₂ :=
    (HasFinitePropagation.gnvwIndex_trans ω₂.property ω₁.property).trans (mul_comm _ _)
/-- Evaluation of `gnvwIndexHom`. -/
@[simp] theorem gnvwIndexHom_apply (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (ω : finitePropagationSubgroup α) : gnvwIndexHom α ω = ω.property.gnvwIndex := rfl
/-- Group homomorphism from one-dimensional QCAs into \(\mathbb Q_{>0}\) (GNVW, Thm 6). -/
noncomputable def qcaGnvwIndexHom (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    qcaSubgroup α →* {q : ℚ // 0 < q} :=
  (gnvwIndexHom α).comp (Subgroup.inclusion fun _ h ↦ h.hasFinitePropagation)
/-- Evaluation of `qcaGnvwIndexHom`. -/
@[simp] theorem qcaGnvwIndexHom_apply (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (ω : qcaSubgroup α) : qcaGnvwIndexHom α ω = ω.property.hasFinitePropagation.gnvwIndex := rfl
end GroupHomomorphism

/-! ### Stacked chains and tensor-product multiplicativity -/

section TensorProduct
attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing
private abbrev Mat (m : Type*) := Matrix m m ℂ
section KroneckerAux
variable {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
private lemma sup_range_kroneckerEmbed_eq_top :
    (Matrix.leftKroneckerEmbed (m := m₁) (n := m₂)).range ⊔
      (Matrix.rightKroneckerEmbed (m := m₁) (n := m₂)).range = ⊤ := by
  have htop : (⊤ : StarSubalgebra ℂ (Mat (m₁ × m₂))).toSubmodule ≤
      Matrix.kroneckerSubmodule (⊤ : StarSubalgebra ℂ (Mat m₁)).toSubmodule
        (⊤ : StarSubalgebra ℂ (Mat m₂)).toSubmodule :=
    (Matrix.left_support_algebra_le_iff_le_kronecker_submodule (A := ⊤) (B := ⊤)).mp le_top
  rw [← Matrix.leftKroneckerEmbed_sup_rightKroneckerEmbed_toSubmodule,
    ← range_eq_map_top, ← range_eq_map_top] at htop; exact top_unique fun _ h ↦ htop h
private noncomputable def kroneckerStarAlgHom (f₁ : Mat m₁ →⋆ₐ[ℂ] Mat n₁)
    (f₂ : Mat m₂ →⋆ₐ[ℂ] Mat n₂) : Mat (m₁ × m₂) →⋆ₐ[ℂ] Mat (n₁ × n₂) :=
  let t : Mat m₁ ⊗[ℂ] Mat m₂ →⋆ₐ[ℂ] Mat n₁ ⊗[ℂ] Mat n₂ :=
    { __ := Algebra.TensorProduct.map f₁.toAlgHom f₂.toAlgHom
      map_star' := fun x ↦ by induction x with
        | tmul a b => simp [TensorProduct.star_tmul, map_star]
        | add x y hx hy =>
          change Algebra.TensorProduct.map f₁.toAlgHom f₂.toAlgHom (star (x + y)) =
            star (Algebra.TensorProduct.map f₁.toAlgHom f₂.toAlgHom (x + y))
          rw [star_add, map_add, map_add, star_add]; exact congrArg₂ (· + ·) hx hy }
  (Matrix.kroneckerStarAlgEquiv n₁ n₂ ℂ).toStarAlgHom.comp
    (t.comp (Matrix.kroneckerStarAlgEquiv m₁ m₂ ℂ).symm.toStarAlgHom)
private lemma kroneckerStarAlgHom_tmul (f₁ : Mat m₁ →⋆ₐ[ℂ] Mat n₁) (f₂ : Mat m₂ →⋆ₐ[ℂ] Mat n₂)
    (A : Mat m₁) (B : Mat m₂) : kroneckerStarAlgHom f₁ f₂ (A ⊗ₖ B) = f₁ A ⊗ₖ f₂ B := by
  change Matrix.kroneckerStarAlgEquiv n₁ n₂ ℂ (Algebra.TensorProduct.map f₁.toAlgHom f₂.toAlgHom
    ((Matrix.kroneckerStarAlgEquiv m₁ m₂ ℂ).symm
      (Matrix.kroneckerStarAlgEquiv m₁ m₂ ℂ (A ⊗ₜ[ℂ] B)))) = _
  rw [symm_apply_apply, Algebra.TensorProduct.map_tmul]; rfl
private lemma matrixProd_starAlgHom_ext {R : Type*} [Semiring R] [Algebra ℂ R] [StarRing R]
    {F G : Mat (m₁ × m₂) →⋆ₐ[ℂ] R}
    (hL : ∀ A, F (Matrix.leftKroneckerEmbed A) = G (Matrix.leftKroneckerEmbed A))
    (hR : ∀ B, F (Matrix.rightKroneckerEmbed B) = G (Matrix.rightKroneckerEmbed B)) : F = G :=
  StarAlgHom.ext fun _ ↦ (show (⊤ : StarSubalgebra ℂ _) ≤ StarAlgHom.equalizer F G from
    sup_range_kroneckerEmbed_eq_top (m₁ := m₁) (m₂ := m₂) ▸ sup_le
      (by rintro _ ⟨A, rfl⟩; exact hL A) (by rintro _ ⟨B, rfl⟩; exact hR B)) trivial
end KroneckerAux
private lemma localAlgebra_starAlgHom_norm {γ₁ γ₂ : Type*} [Fintype γ₁] [DecidableEq γ₁]
    [Nonempty γ₁] [Fintype γ₂] [DecidableEq γ₂] [Nonempty γ₂] {Λ Γ : Finset ℤ}
    (f : LocalAlgebra γ₁ Λ →⋆ₐ[ℂ] LocalAlgebra γ₂ Γ) (A : LocalAlgebra γ₁ Λ) : ‖f A‖ = ‖A‖ := by
  let _ : IsSimpleRing (LocalAlgebra γ₁ Λ) :=
    IsSimpleRing.of_ringEquiv ofMatrixStarAlgEquiv.toRingEquiv inferInstance
  let _ : Nontrivial (LocalAlgebra γ₂ Γ) := ofMatrixStarAlgEquiv.symm.injective.nontrivial
  exact NonUnitalStarAlgHom.norm_map f (RingHom.injective f.toRingHom) A
section LiftLocal
variable {γ δ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ] [Fintype δ] [DecidableEq δ]
  [Nonempty δ] (f : (Λ : Finset ℤ) → LocalAlgebra γ Λ →⋆ₐ[ℂ] LocalAlgebra δ Λ)
  (hf : ∀ {Λ Γ} (h : Λ ⊆ Γ) A, f Γ (localInclusion h A) = localInclusion h (f Λ A))
private noncomputable def liftLocalAlgHom :
    AlgebraicLocalAlgebra γ →⋆ₐ[ℂ] AlgebraicLocalAlgebra δ :=
  algebraicLocalAlgebraLift (fun Λ ↦ (localObservable δ Λ).comp (f Λ))
    fun _ _ h A ↦ by simp [hf h A]
private lemma liftLocalAlgHom_isometry : Isometry (liftLocalAlgHom f hf) :=
  AddMonoidHomClass.isometry_of_norm _ fun x ↦ x.induction _ fun Λ A ↦ by
    change ‖localObservable δ Λ (f Λ A)‖ = ‖localObservable γ Λ A‖
    rw [norm_localObservable, norm_localObservable, localAlgebra_starAlgHom_norm]
private noncomputable def liftLocalEmbedding : QuasiLocalAlgebra γ →⋆ₐ[ℂ] QuasiLocalAlgebra δ where
  __ := Completion.mapRingHom (liftLocalAlgHom f hf).toRingHom
    (liftLocalAlgHom_isometry f hf).continuous
  commutes' c := by
    change Completion.mapRingHom _ _ ((algebraMap ℂ (AlgebraicLocalAlgebra γ) c :
      AlgebraicLocalAlgebra γ) : Completion (AlgebraicLocalAlgebra γ)) = _
    rw [Completion.mapRingHom_coe]
    exact congrArg ((↑) : AlgebraicLocalAlgebra δ → QuasiLocalAlgebra δ)
      ((liftLocalAlgHom f hf).commutes c)
  map_star' x := by
    change Completion.map (liftLocalAlgHom f hf) (star x) =
      star (Completion.map (liftLocalAlgHom f hf) x)
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a => simp only [← Completion.coe_star,
        Completion.map_coe (liftLocalAlgHom_isometry f hf).uniformContinuous, map_star]
private lemma liftLocalEmbedding_isometry : Isometry (liftLocalEmbedding f hf) := by
  rw [isometry_iff_dist_eq]; intro x y
  change dist (Completion.map (liftLocalAlgHom f hf) x)
    (Completion.map (liftLocalAlgHom f hf) y) = dist x y
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a b => simp only [Completion.map_coe (liftLocalAlgHom_isometry f hf).uniformContinuous,
      Completion.dist_eq, (liftLocalAlgHom_isometry f hf).dist_eq]
private lemma liftLocalEmbedding_quasiLocalObservable (Λ : Finset ℤ) (A : LocalAlgebra γ Λ) :
    liftLocalEmbedding f hf (quasiLocalObservable γ Λ A) = quasiLocalObservable δ Λ (f Λ A) :=
  Completion.map_coe (liftLocalAlgHom_isometry f hf).uniformContinuous _
end LiftLocal
section StackEmbeddings
variable (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
private def stackConfigEquiv (Λ : Finset ℤ) : Config (α × β) Λ ≃ Config α Λ × Config β Λ :=
  ⟨fun c ↦ (fun i ↦ (c i).1, fun i ↦ (c i).2), fun p i ↦ (p.1 i, p.2 i), fun _ ↦ rfl, fun _ ↦ rfl⟩
private noncomputable def stackLocalEquiv (Λ : Finset ℤ) :
    LocalAlgebra (α × β) Λ ≃⋆ₐ[ℂ] Mat (Config α Λ × Config β Λ) :=
  ofMatrixStarAlgEquiv.symm.trans (Matrix.matrixReindexStarAlgEquiv (stackConfigEquiv α β Λ))
private noncomputable def stackLeftLocalHom (Λ : Finset ℤ) :
    LocalAlgebra α Λ →⋆ₐ[ℂ] LocalAlgebra (α × β) Λ :=
  (stackLocalEquiv α β Λ).symm.toStarAlgHom.comp
    (Matrix.leftKroneckerEmbed.comp ofMatrixStarAlgEquiv.symm.toStarAlgHom)
private noncomputable def stackRightLocalHom (Λ : Finset ℤ) :
    LocalAlgebra β Λ →⋆ₐ[ℂ] LocalAlgebra (α × β) Λ :=
  (stackLocalEquiv α β Λ).symm.toStarAlgHom.comp
    (Matrix.rightKroneckerEmbed.comp ofMatrixStarAlgEquiv.symm.toStarAlgHom)
private lemma stackLocalEquiv_localInclusion {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ)
    (A : LocalAlgebra α Λ) (B : LocalAlgebra β Λ) :
    localInclusion h ((stackLocalEquiv α β Λ).symm
        (ofMatrixStarAlgEquiv.symm A ⊗ₖ ofMatrixStarAlgEquiv.symm B)) =
      (stackLocalEquiv α β Γ).symm (ofMatrixStarAlgEquiv.symm (localInclusion h A) ⊗ₖ
        ofMatrixStarAlgEquiv.symm (localInclusion h B)) := by
  apply CStarMatrix.ext; intro x y
  change ManyBody.subregionPlace (X := fun _ ↦ α × β) h _ x y =
    ManyBody.subregionPlace (X := fun _ ↦ α) h (CStarMatrix.ofMatrix.symm A)
      (fun i ↦ (x i).1) (fun i ↦ (y i).1) *
      ManyBody.subregionPlace (X := fun _ ↦ β) h (CStarMatrix.ofMatrix.symm B)
        (fun i ↦ (x i).2) (fun i ↦ (y i).2)
  simp only [ManyBody.subregionPlace_apply]
  by_cases h1 : ∀ w : Γ, w.val ∉ Λ → (x w).1 = (y w).1
  · by_cases h2 : ∀ w : Γ, w.val ∉ Λ → (x w).2 = (y w).2
    · rw [ite_eq_left h1, ite_eq_left h2,
        ite_eq_left fun w hw ↦ Prod.ext (h1 w hw) (h2 w hw)]; rfl
    · rw [ite_eq_right h2, mul_zero,
        ite_eq_right fun h12 ↦ h2 fun w hw ↦ congrArg Prod.snd (h12 w hw)]
  · rw [ite_eq_right h1, zero_mul,
      ite_eq_right fun h12 ↦ h1 fun w hw ↦ congrArg Prod.fst (h12 w hw)]
private lemma stackLeftLocalHom_localInclusion {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) (A) :
    stackLeftLocalHom α β Γ (localInclusion h A) =
      localInclusion h (stackLeftLocalHom α β Λ A) := by
  simpa only [stackLeftLocalHom, comp_apply, toStarAlgHom_apply, Matrix.leftKroneckerEmbed_apply,
    map_one] using (stackLocalEquiv_localInclusion α β h A 1).symm
private lemma stackRightLocalHom_localInclusion {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) (B) :
    stackRightLocalHom α β Γ (localInclusion h B) =
      localInclusion h (stackRightLocalHom α β Λ B) := by
  simpa only [stackRightLocalHom, comp_apply, toStarAlgHom_apply, Matrix.rightKroneckerEmbed_apply,
    map_one] using (stackLocalEquiv_localInclusion α β h 1 B).symm
private lemma stackLocal_starAlgHom_ext {R : Type*} [Semiring R] [Algebra ℂ R] [StarRing R]
    (Λ : Finset ℤ) {F G : LocalAlgebra (α × β) Λ →⋆ₐ[ℂ] R}
    (hL : ∀ A, F (stackLeftLocalHom α β Λ A) = G (stackLeftLocalHom α β Λ A))
    (hR : ∀ B, F (stackRightLocalHom α β Λ B) = G (stackRightLocalHom α β Λ B)) : F = G := by
  have h := matrixProd_starAlgHom_ext (F := F.comp (stackLocalEquiv α β Λ).symm.toStarAlgHom)
    (G := G.comp (stackLocalEquiv α β Λ).symm.toStarAlgHom)
    (fun A ↦ by simpa [stackLeftLocalHom] using hL (ofMatrixStarAlgEquiv A))
    (fun B ↦ by simpa [stackRightLocalHom] using hR (ofMatrixStarAlgEquiv B))
  ext X; simpa only [comp_apply, toStarAlgHom_apply, symm_apply_apply] using
    DFunLike.congr_fun h (stackLocalEquiv α β Λ X)
variable [Nonempty α] [Nonempty β]
/-- Canonical embedding \(\mathcal A(\alpha) \to \mathcal A(\alpha \times \beta)\) (GNVW, Thm 6). -/
noncomputable def stackLeftHom : QuasiLocalAlgebra α →⋆ₐ[ℂ] QuasiLocalAlgebra (α × β) :=
  liftLocalEmbedding (stackLeftLocalHom α β) (stackLeftLocalHom_localInclusion α β)
/-- Canonical embedding \(\mathcal A(\beta) \to \mathcal A(\alpha \times \beta)\) (GNVW, Thm 6). -/
noncomputable def stackRightHom : QuasiLocalAlgebra β →⋆ₐ[ℂ] QuasiLocalAlgebra (α × β) :=
  liftLocalEmbedding (stackRightLocalHom α β) (stackRightLocalHom_localInclusion α β)
/-- `stackLeftHom` is injective. -/
theorem stackLeftHom_injective : Function.Injective (stackLeftHom α β) :=
  (liftLocalEmbedding_isometry _ _).injective
/-- `stackRightHom` is injective. -/
theorem stackRightHom_injective : Function.Injective (stackRightHom α β) :=
  (liftLocalEmbedding_isometry _ _).injective
private lemma stackLeftHom_obs (Λ A) : stackLeftHom α β (quasiLocalObservable α Λ A) =
    quasiLocalObservable (α × β) Λ (stackLeftLocalHom α β Λ A) :=
  liftLocalEmbedding_quasiLocalObservable _ _ Λ A
private lemma stackRightHom_obs (Λ B) : stackRightHom α β (quasiLocalObservable β Λ B) =
    quasiLocalObservable (α × β) Λ (stackRightLocalHom α β Λ B) :=
  liftLocalEmbedding_quasiLocalObservable _ _ Λ B
/-- Observables from the two layers of a stacked chain commute pairwise (GNVW, Thm 6). -/
theorem commute_stackLeftHom_stackRightHom (x : QuasiLocalAlgebra α) (y : QuasiLocalAlgebra β) :
    Commute (stackLeftHom α β x) (stackRightHom α β y) := by
  have hL : Continuous (stackLeftHom α β) := (liftLocalEmbedding_isometry _ _).continuous
  have hR : Continuous (stackRightHom α β) := (liftLocalEmbedding_isometry _ _).continuous
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a b =>
    obtain ⟨Λ, A, rfl⟩ := exists_supportedIn a; obtain ⟨Γ, B, rfl⟩ := exists_supportedIn b
    change Commute (stackLeftHom α β (quasiLocalObservable α Λ A))
      (stackRightHom α β (quasiLocalObservable β Γ B))
    rw [← quasiLocalObservable_localInclusion α Finset.subset_union_left A,
      ← quasiLocalObservable_localInclusion β (Finset.subset_union_right (s₁ := Λ)) B,
      stackLeftHom_obs, stackRightHom_obs, commute_iff_eq, ← map_mul, ← map_mul]
    exact congrArg (quasiLocalObservable (α × β) (Λ ∪ Γ))
      ((EquivLike.injective (stackLocalEquiv α β (Λ ∪ Γ))) <| by
        simp only [map_mul, stackLeftLocalHom, stackRightLocalHom, comp_apply, toStarAlgHom_apply,
          apply_symm_apply]
        rw [Matrix.leftKroneckerEmbed_apply, Matrix.rightKroneckerEmbed_apply,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul])
private lemma range_quasiLocalObservable_prod (Λ : Finset ℤ) :
    (quasiLocalObservable (α × β) Λ).range =
      ((quasiLocalObservable α Λ).range).map (stackLeftHom α β) ⊔
        ((quasiLocalObservable β Λ).range).map (stackRightHom α β) := by
  let φ := (quasiLocalObservable (α × β) Λ).comp (stackLocalEquiv α β Λ).symm.toStarAlgHom
  have hL : (Matrix.leftKroneckerEmbed (n := Config β Λ)).range.map φ =
      ((quasiLocalObservable α Λ).range).map (stackLeftHom α β) := by
    rw [← starRange_comp, ← starRange_comp,
      ← range_comp_equiv (φ.comp Matrix.leftKroneckerEmbed) ofMatrixStarAlgEquiv.symm]
    congr 1; exact StarAlgHom.ext fun A ↦ (stackLeftHom_obs α β Λ A).symm
  have hR : (Matrix.rightKroneckerEmbed (m := Config α Λ)).range.map φ =
      ((quasiLocalObservable β Λ).range).map (stackRightHom α β) := by
    rw [← starRange_comp, ← starRange_comp,
      ← range_comp_equiv (φ.comp Matrix.rightKroneckerEmbed) ofMatrixStarAlgEquiv.symm]
    congr 1; exact StarAlgHom.ext fun B ↦ (stackRightHom_obs α β Λ B).symm
  rw [← range_comp_equiv (quasiLocalObservable (α × β) Λ) (stackLocalEquiv α β Λ).symm,
    range_eq_map_top, ← sup_range_kroneckerEmbed_eq_top, StarSubalgebra.map_sup, hL, hR]
end StackEmbeddings
section StackedAutomorphism
variable {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β]
  {ω₁ : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α}
  {ω₂ : QuasiLocalAlgebra β ≃⋆ₐ[ℂ] QuasiLocalAlgebra β}
section LocalTensor
variable {N : Finset ℤ} (h₁ : PropagatesWithin ω₁ N) (h₂ : PropagatesWithin ω₂ N)
private noncomputable def localTensorMap (Λ : Finset ℤ) :
    LocalAlgebra (α × β) Λ →⋆ₐ[ℂ] LocalAlgebra (α × β) (regionSumset Λ N) :=
  (stackLocalEquiv α β _).symm.toStarAlgHom.comp ((kroneckerStarAlgHom
    (ofMatrixStarAlgEquiv.symm.toStarAlgHom.comp
      ((h₁.localRestriction Λ).comp ofMatrixStarAlgEquiv.toStarAlgHom))
    (ofMatrixStarAlgEquiv.symm.toStarAlgHom.comp
      ((h₂.localRestriction Λ).comp ofMatrixStarAlgEquiv.toStarAlgHom))).comp
    (stackLocalEquiv α β Λ).toStarAlgHom)
private lemma localTensorMap_left (Λ : Finset ℤ) (A : LocalAlgebra α Λ) :
    localTensorMap h₁ h₂ Λ (stackLeftLocalHom α β Λ A) =
      stackLeftLocalHom α β (regionSumset Λ N) (h₁.localRestriction Λ A) := by
  simp only [localTensorMap, stackLeftLocalHom, comp_apply, toStarAlgHom_apply, apply_symm_apply,
    Matrix.leftKroneckerEmbed_apply, kroneckerStarAlgHom_tmul, map_one]
private lemma localTensorMap_right (Λ : Finset ℤ) (B : LocalAlgebra β Λ) :
    localTensorMap h₁ h₂ Λ (stackRightLocalHom α β Λ B) =
      stackRightLocalHom α β (regionSumset Λ N) (h₂.localRestriction Λ B) := by
  simp only [localTensorMap, stackRightLocalHom, comp_apply, toStarAlgHom_apply, apply_symm_apply,
    Matrix.rightKroneckerEmbed_apply, kroneckerStarAlgHom_tmul, map_one]
private lemma localTensorMap_compatible {Λ Γ : Finset ℤ} (hΛΓ : Λ ⊆ Γ) (A) :
    localObservable (α × β) (regionSumset Γ N) (localTensorMap h₁ h₂ Γ (localInclusion hΛΓ A)) =
      localObservable (α × β) (regionSumset Λ N) (localTensorMap h₁ h₂ Λ A) := by
  have hA := DFunLike.congr_fun (stackLocal_starAlgHom_ext α β Λ
    (F := ((quasiLocalObservable (α × β) (regionSumset Γ N)).comp
      (localTensorMap h₁ h₂ Γ)).comp (localInclusion hΛΓ))
    (G := (quasiLocalObservable (α × β) (regionSumset Λ N)).comp (localTensorMap h₁ h₂ Λ))
    (fun a ↦ by simp only [comp_apply]; rw [← stackLeftLocalHom_localInclusion,
      localTensorMap_left, localTensorMap_left, ← stackLeftHom_obs, ← stackLeftHom_obs,
      h₁.quasiLocalObservable_localRestriction, h₁.quasiLocalObservable_localRestriction,
      quasiLocalObservable_localInclusion])
    (fun b ↦ by simp only [comp_apply]; rw [← stackRightLocalHom_localInclusion,
      localTensorMap_right, localTensorMap_right, ← stackRightHom_obs, ← stackRightHom_obs,
      h₂.quasiLocalObservable_localRestriction, h₂.quasiLocalObservable_localRestriction,
      quasiLocalObservable_localInclusion])) A
  simp only [comp_apply] at hA; exact Completion.coe_injective (α := AlgebraicLocalAlgebra _) hA
end LocalTensor
private lemma localTensorMap_comp_eq_id {N N' : Finset ℤ}
    {ω₁ ω₁' : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α}
    {ω₂ ω₂' : QuasiLocalAlgebra β ≃⋆ₐ[ℂ] QuasiLocalAlgebra β}
    (hinv₁ : ∀ x, ω₁' (ω₁ x) = x) (hinv₂ : ∀ y, ω₂' (ω₂ y) = y) (h₁ : PropagatesWithin ω₁ N)
    (h₂ : PropagatesWithin ω₂ N) (h₁' : PropagatesWithin ω₁' N') (h₂' : PropagatesWithin ω₂' N')
    (Λ : Finset ℤ) (A : LocalAlgebra (α × β) Λ) :
    localObservable (α × β) (regionSumset (regionSumset Λ N) N')
      (localTensorMap h₁' h₂' (regionSumset Λ N) (localTensorMap h₁ h₂ Λ A)) =
      localObservable (α × β) Λ A := by
  have hA := DFunLike.congr_fun (stackLocal_starAlgHom_ext α β Λ
    (F := ((quasiLocalObservable (α × β) (regionSumset (regionSumset Λ N) N')).comp
      (localTensorMap h₁' h₂' (regionSumset Λ N))).comp (localTensorMap h₁ h₂ Λ))
    (G := quasiLocalObservable (α × β) Λ)
    (fun a ↦ by simp only [comp_apply]; rw [localTensorMap_left, localTensorMap_left,
      ← stackLeftHom_obs, h₁'.quasiLocalObservable_localRestriction,
      h₁.quasiLocalObservable_localRestriction, hinv₁, stackLeftHom_obs])
    (fun b ↦ by simp only [comp_apply]; rw [localTensorMap_right, localTensorMap_right,
      ← stackRightHom_obs, h₂'.quasiLocalObservable_localRestriction,
      h₂.quasiLocalObservable_localRestriction, hinv₂, stackRightHom_obs])) A
  simp only [comp_apply] at hA; exact Completion.coe_injective (α := AlgebraicLocalAlgebra _) hA
section TensorWithin
variable {N : Finset ℤ} (h₁ : PropagatesWithin ω₁ N) (h₂ : PropagatesWithin ω₂ N)
private noncomputable def tensorCompatible : CompatibleLocalAutomorphism (α × β) where
  forward Λ := (localObservable (α × β) (regionSumset Λ N)).comp (localTensorMap h₁ h₂ Λ)
  inverse Λ :=
    (localObservable (α × β) (regionSumset Λ (-N))).comp (localTensorMap h₁.symm h₂.symm Λ)
  forward_compatible _ _ hΛΓ A := localTensorMap_compatible h₁ h₂ hΛΓ A
  inverse_compatible _ _ hΛΓ A := localTensorMap_compatible h₁.symm h₂.symm hΛΓ A
  inverse_forward Λ A :=
    (algebraicLocalAlgebraLift_localObservable _ _ (regionSumset Λ N)
      (localTensorMap h₁ h₂ Λ A)).trans
      (localTensorMap_comp_eq_id ω₁.symm_apply_apply ω₂.symm_apply_apply h₁ h₂ h₁.symm h₂.symm Λ A)
  forward_inverse Λ A :=
    (algebraicLocalAlgebraLift_localObservable _ _ (regionSumset Λ (-N))
      (localTensorMap h₁.symm h₂.symm Λ A)).trans
      (localTensorMap_comp_eq_id ω₁.apply_symm_apply ω₂.apply_symm_apply h₁.symm h₂.symm h₁ h₂ Λ A)
private noncomputable def tensorAutOfWithin :
    QuasiLocalAlgebra (α × β) ≃⋆ₐ[ℂ] QuasiLocalAlgebra (α × β) :=
  (tensorCompatible h₁ h₂).quasiLocalEquiv
    (show (tensorCompatible h₁ h₂).ForwardNormPreserving from fun Λ A ↦ by
      change ‖localObservable (α × β) (regionSumset Λ N) (localTensorMap h₁ h₂ Λ A)‖ = ‖A‖
      rw [norm_localObservable, localAlgebra_starAlgHom_norm])
private lemma tensorAutOfWithin_intertwine {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {ω : QuasiLocalAlgebra γ ≃⋆ₐ[ℂ] QuasiLocalAlgebra γ}
    (j : QuasiLocalAlgebra γ →⋆ₐ[ℂ] QuasiLocalAlgebra (α × β)) (hc : Continuous j)
    (hloc : ∀ Λ A, tensorAutOfWithin h₁ h₂ (j (quasiLocalObservable γ Λ A)) =
      j (ω (quasiLocalObservable γ Λ A))) (x : QuasiLocalAlgebra γ) :
    tensorAutOfWithin h₁ h₂ (j x) = j (ω x) := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((starAlgEquiv_continuous _).comp hc) (hc.comp (starAlgEquiv_continuous ω))
  | ih a => obtain ⟨Λ, A, rfl⟩ := exists_supportedIn a; exact hloc Λ A
private lemma tensorAutOfWithin_left (x : QuasiLocalAlgebra α) :
    tensorAutOfWithin h₁ h₂ (stackLeftHom α β x) = stackLeftHom α β (ω₁ x) :=
  tensorAutOfWithin_intertwine h₁ h₂ (stackLeftHom α β)
    (liftLocalEmbedding_isometry _ _).continuous (fun Λ A ↦ by
      rw [stackLeftHom_obs, tensorAutOfWithin,
        CompatibleLocalAutomorphism.quasiLocalEquiv_quasiLocalObservable]
      change quasiLocalObservable (α × β) (regionSumset Λ N) (localTensorMap h₁ h₂ Λ _) = _
      rw [localTensorMap_left, ← stackLeftHom_obs, h₁.quasiLocalObservable_localRestriction]) x
private lemma tensorAutOfWithin_right (y : QuasiLocalAlgebra β) :
    tensorAutOfWithin h₁ h₂ (stackRightHom α β y) = stackRightHom α β (ω₂ y) :=
  tensorAutOfWithin_intertwine h₁ h₂ (stackRightHom α β)
    (liftLocalEmbedding_isometry _ _).continuous (fun Λ B ↦ by
      rw [stackRightHom_obs, tensorAutOfWithin,
        CompatibleLocalAutomorphism.quasiLocalEquiv_quasiLocalObservable]
      change quasiLocalObservable (α × β) (regionSumset Λ N) (localTensorMap h₁ h₂ Λ _) = _
      rw [localTensorMap_right, ← stackRightHom_obs, h₂.quasiLocalObservable_localRestriction]) y
end TensorWithin
/-- Uniqueness of automorphisms of \(\mathcal A(\alpha \times \beta)\) by layer actions (GNVW). -/
theorem tensorAutomorphism_unique
    {Ω₁ Ω₂ : QuasiLocalAlgebra (α × β) ≃⋆ₐ[ℂ] QuasiLocalAlgebra (α × β)}
    (hL : ∀ x : QuasiLocalAlgebra α, Ω₁ (stackLeftHom α β x) = Ω₂ (stackLeftHom α β x))
    (hR : ∀ y : QuasiLocalAlgebra β, Ω₁ (stackRightHom α β y) = Ω₂ (stackRightHom α β y)) :
    Ω₁ = Ω₂ :=
  DFunLike.coe_injective <| Completion.ext (starAlgEquiv_continuous Ω₁)
    (starAlgEquiv_continuous Ω₂) fun a ↦ by
      obtain ⟨Λ, A, rfl⟩ := exists_supportedIn a
      exact DFunLike.congr_fun (stackLocal_starAlgHom_ext α β Λ
        (F := Ω₁.toStarAlgHom.comp (quasiLocalObservable (α × β) Λ))
        (G := Ω₂.toStarAlgHom.comp (quasiLocalObservable (α × β) Λ))
        (fun X ↦ by simp only [comp_apply, toStarAlgHom_apply, ← stackLeftHom_obs]; exact hL _)
        (fun Y ↦ by simp only [comp_apply, toStarAlgHom_apply, ← stackRightHom_obs]; exact hR _)) A
/-- Tensor-product automorphism \(\omega_1 \otimes \omega_2\) (GNVW, arXiv:0910.3675v2, Thm 6). -/
noncomputable def tensorAutomorphism (hω₁ : HasFinitePropagation ω₁)
    (hω₂ : HasFinitePropagation ω₂) : QuasiLocalAlgebra (α × β) ≃⋆ₐ[ℂ] QuasiLocalAlgebra (α × β) :=
  tensorAutOfWithin (N := Classical.choose hω₁ ∪ Classical.choose hω₂)
    ((Classical.choose_spec hω₁).mono Finset.subset_union_left)
    ((Classical.choose_spec hω₂).mono Finset.subset_union_right)
/-- Action of `tensorAutomorphism` on the first layer (GNVW, arXiv:0910.3675v2, Thm 6). -/
theorem tensorAutomorphism_stackLeftHom (hω₁ : HasFinitePropagation ω₁)
    (hω₂ : HasFinitePropagation ω₂) (x : QuasiLocalAlgebra α) :
    tensorAutomorphism hω₁ hω₂ (stackLeftHom α β x) = stackLeftHom α β (ω₁ x) :=
  tensorAutOfWithin_left _ _ x
/-- Action of `tensorAutomorphism` on the second layer (GNVW, arXiv:0910.3675v2, Thm 6). -/
theorem tensorAutomorphism_stackRightHom (hω₁ : HasFinitePropagation ω₁)
    (hω₂ : HasFinitePropagation ω₂) (y : QuasiLocalAlgebra β) :
    tensorAutomorphism hω₁ hω₂ (stackRightHom α β y) = stackRightHom α β (ω₂ y) :=
  tensorAutOfWithin_right _ _ y
/-- Common-neighborhood propagation of \(\omega_1 \otimes \omega_2\) (GNVW, Thm 6). -/
theorem tensorAutomorphism_propagatesWithin (hω₁ : HasFinitePropagation ω₁)
    (hω₂ : HasFinitePropagation ω₂) {N : Finset ℤ} (h₁ : PropagatesWithin ω₁ N)
    (h₂ : PropagatesWithin ω₂ N) : PropagatesWithin (tensorAutomorphism hω₁ hω₂) N := by
  rw [tensorAutomorphism_unique (Ω₁ := tensorAutomorphism hω₁ hω₂) (Ω₂ := tensorAutOfWithin h₁ h₂)
    (fun x ↦ (tensorAutomorphism_stackLeftHom ..).trans (tensorAutOfWithin_left ..).symm)
    (fun y ↦ (tensorAutomorphism_stackRightHom ..).trans (tensorAutOfWithin_right ..).symm)]
  exact (tensorCompatible h₁ h₂).propagatesWithin_quasiLocalEquiv _ fun _ _ ↦ ⟨_, rfl⟩
/-- Finite propagation of \(\omega_1 \otimes \omega_2\) (GNVW, arXiv:0910.3675v2, Thm 6). -/
theorem HasFinitePropagation.tensor (hω₁ : HasFinitePropagation ω₁)
    (hω₂ : HasFinitePropagation ω₂) : HasFinitePropagation (tensorAutomorphism hω₁ hω₂) := by
  have ⟨N₁, h₁⟩ := hω₁; have ⟨N₂, h₂⟩ := hω₂
  exact ⟨N₁ ∪ N₂, tensorAutomorphism_propagatesWithin hω₁ hω₂
    (h₁.mono Finset.subset_union_left) (h₂.mono Finset.subset_union_right)⟩
private lemma gnvwIndex_tensor_of_blocking {γ₁ γ₂ γ₁₂ : Type*}
    [Fintype γ₁] [DecidableEq γ₁] [Nonempty γ₁] [Fintype γ₂] [DecidableEq γ₂] [Nonempty γ₂]
    [Fintype γ₁₂] [DecidableEq γ₁₂] [Nonempty γ₁₂]
    {Ω : QuasiLocalAlgebra (α × β) ≃⋆ₐ[ℂ] QuasiLocalAlgebra (α × β)}
    (K₁ : QuasiLocalAlgebra γ₁ ≃⋆ₐ[ℂ] QuasiLocalAlgebra α)
    (K₂ : QuasiLocalAlgebra γ₂ ≃⋆ₐ[ℂ] QuasiLocalAlgebra β)
    (K₁₂ : QuasiLocalAlgebra γ₁₂ ≃⋆ₐ[ℂ] QuasiLocalAlgebra (α × β)) (exp : Finset ℤ → Finset ℤ)
    (hK₁ : ∀ Λ, ((complHom K₁).comp (quasiLocalObservable γ₁ Λ)).range =
      (quasiLocalObservable α (exp Λ)).range)
    (hK₂ : ∀ Λ, ((complHom K₂).comp (quasiLocalObservable γ₂ Λ)).range =
      (quasiLocalObservable β (exp Λ)).range)
    (hK₁₂ : ∀ Λ, ((complHom K₁₂).comp (quasiLocalObservable γ₁₂ Λ)).range =
      (quasiLocalObservable (α × β) (exp Λ)).range)
    (hL : ∀ x, Ω (stackLeftHom α β x) = stackLeftHom α β (ω₁ x))
    (hR : ∀ y, Ω (stackRightHom α β y) = stackRightHom α β (ω₂ y))
    (hb₁ : PropagatesWithin (K₁.trans (ω₁.trans K₁.symm)) (Finset.Icc (-1) 1))
    (hb₂ : PropagatesWithin (K₂.trans (ω₂.trans K₂.symm)) (Finset.Icc (-1) 1))
    (hb₁₂ : PropagatesWithin (K₁₂.trans (Ω.trans K₁₂.symm)) (Finset.Icc (-1) 1))
    (hcard : Fintype.card γ₁₂ = Fintype.card γ₁ * Fintype.card γ₂) :
    SpinSystem.PropagatesWithin.gnvwIndex hb₁₂ =
      SpinSystem.PropagatesWithin.gnvwIndex hb₁ * SpinSystem.PropagatesWithin.gnvwIndex hb₂ := by
  let H₁ := homogQuasiLocalEquiv γ₁; let H₂ := homogQuasiLocalEquiv γ₂
  let H₁₂ := homogQuasiLocalEquiv γ₁₂; let g12 := (complHom H₁₂).comp (complHom K₁₂.symm)
  let jL := (g12.comp (stackLeftHom α β)).comp ((complHom K₁).comp (complHom H₁.symm))
  let jR := (g12.comp (stackRightHom α β)).comp ((complHom K₂).comp (complHom H₂.symm))
  have hRng (Λ : Finset ℤ) :
      (SiteDependentChain.quasiLocalObservable (fun _ ↦ Fintype.card γ₁₂) Λ).range =
        ((SiteDependentChain.quasiLocalObservable (fun _ ↦ Fintype.card γ₁) Λ).range).map jL ⊔
        ((SiteDependentChain.quasiLocalObservable (fun _ ↦ Fintype.card γ₂) Λ).range).map jR := by
    have h1 : (quasiLocalObservable α (exp Λ)).range =
        ((SiteDependentChain.quasiLocalObservable (fun _ ↦ Fintype.card γ₁) Λ).range).map
          ((complHom K₁).comp (complHom H₁.symm)) := by
      rw [← hK₁ Λ, starRange_comp, ← homogQuasiLocalEquiv_symm_map γ₁ Λ, map_map]
    have h2 : (quasiLocalObservable β (exp Λ)).range =
        ((SiteDependentChain.quasiLocalObservable (fun _ ↦ Fintype.card γ₂) Λ).range).map
          ((complHom K₂).comp (complHom H₂.symm)) := by
      rw [← hK₂ Λ, starRange_comp, ← homogQuasiLocalEquiv_symm_map γ₂ Λ, map_map]
    have h12 : (SiteDependentChain.quasiLocalObservable (fun _ ↦ Fintype.card γ₁₂) Λ).range =
        ((quasiLocalObservable (α × β) (exp Λ)).range).map g12 := by
      rw [← homogQuasiLocalEquiv_range γ₁₂ Λ, ← complHom_eq H₁₂,
        ← map_complHom_symm_map K₁₂ (quasiLocalObservable γ₁₂ Λ).range,
        ← starRange_comp (complHom K₁₂), hK₁₂ Λ, map_map]
    have hLm : (((quasiLocalObservable α (exp Λ)).range).map (stackLeftHom α β)).map g12 =
        ((SiteDependentChain.quasiLocalObservable (fun _ ↦ Fintype.card γ₁) Λ).range).map jL := by
      rw [map_map, h1, map_map]
    have hRm : (((quasiLocalObservable β (exp Λ)).range).map (stackRightHom α β)).map g12 =
        ((SiteDependentChain.quasiLocalObservable (fun _ ↦ Fintype.card γ₂) Λ).range).map jR := by
      rw [map_map, h2, map_map]
    rw [h12, range_quasiLocalObservable_prod α β (exp Λ), StarSubalgebra.map_sup, hLm, hRm]
  rw [← gnvwIndex_homogConjugate_eq hb₁₂, ← gnvwIndex_homogConjugate_eq hb₁,
    ← gnvwIndex_homogConjugate_eq hb₂]
  refine gnvwIndex_tensor_of_intertwined (propagatesWithin_homogConjugate hb₁)
    (propagatesWithin_homogConjugate hb₂) (propagatesWithin_homogConjugate hb₁₂) jL jR
    (((H₁₂.injective.comp K₁₂.symm.injective).comp (stackLeftHom_injective α β)).comp
      (K₁.injective.comp H₁.symm.injective))
    (((H₁₂.injective.comp K₁₂.symm.injective).comp (stackRightHom_injective α β)).comp
      (K₂.injective.comp H₂.symm.injective))
    (fun x y ↦ ((commute_stackLeftHom_stackRightHom α β (K₁ (H₁.symm x))
      (K₂ (H₂.symm y))).map K₁₂.symm).map H₁₂) hRng
    (StarAlgHom.ext fun x ↦ by
      change H₁₂ (K₁₂.symm (Ω (K₁₂ (H₁₂.symm (H₁₂ (K₁₂.symm
        (stackLeftHom α β (K₁ (H₁.symm x))))))))) =
        H₁₂ (K₁₂.symm (stackLeftHom α β (K₁ (H₁.symm (H₁ (K₁.symm (ω₁ (K₁ (H₁.symm x)))))))))
      rw [H₁₂.symm_apply_apply, K₁₂.apply_symm_apply, hL, H₁.symm_apply_apply,
        K₁.apply_symm_apply])
    (StarAlgHom.ext fun y ↦ by
      change H₁₂ (K₁₂.symm (Ω (K₁₂ (H₁₂.symm (H₁₂ (K₁₂.symm
        (stackRightHom α β (K₂ (H₂.symm y))))))))) =
        H₁₂ (K₁₂.symm (stackRightHom α β (K₂ (H₂.symm (H₂ (K₂.symm (ω₂ (K₂ (H₂.symm y)))))))))
      rw [H₁₂.symm_apply_apply, K₁₂.apply_symm_apply, hR, H₂.symm_apply_apply,
        K₂.apply_symm_apply]) hcard
/-- Stacked-chain (tensor-product) multiplicativity of the GNVW index:
\(\operatorname{ind}(\omega_1 \otimes \omega_2) =
\operatorname{ind}(\omega_1)\operatorname{ind}(\omega_2)\) (GNVW, arXiv:0910.3675v2, Thm 6). -/
theorem HasFinitePropagation.gnvwIndex_tensor (hω₁ : HasFinitePropagation ω₁)
    (hω₂ : HasFinitePropagation ω₂) :
    (hω₁.tensor hω₂).gnvwIndex = hω₁.gnvwIndex * hω₂.gnvwIndex := by
  obtain ⟨R₁, hR₁⟩ := hω₁.exists_symmetric_Icc; obtain ⟨R₂, hR₂⟩ := hω₂.exists_symmetric_Icc
  let B := max R₁ R₂ + 1; have : NeZero B := ⟨Nat.succ_ne_zero _⟩
  have h1B : R₁ ≤ B := le_trans (le_max_left R₁ R₂) (Nat.le_succ _)
  have h2B : R₂ ≤ B := le_trans (le_max_right R₁ R₂) (Nat.le_succ _)
  have hB₁ : PropagatesWithin ω₁ (Finset.Icc (-(B : ℤ)) B) :=
    hR₁.mono (Finset.Icc_subset_Icc (neg_le_neg (by exact_mod_cast h1B)) (by exact_mod_cast h1B))
  have hB₂ : PropagatesWithin ω₂ (Finset.Icc (-(B : ℤ)) B) :=
    hR₂.mono (Finset.Icc_subset_Icc (neg_le_neg (by exact_mod_cast h2B)) (by exact_mod_cast h2B))
  have hb₁ := (PropagatesWithin.blocked hB₁).mono (blockedNeighborhood_symmetric_Icc_subset le_rfl)
  have hb₂ := (PropagatesWithin.blocked hB₂).mono (blockedNeighborhood_symmetric_Icc_subset le_rfl)
  have hb₁₂ := (PropagatesWithin.blocked
    (tensorAutomorphism_propagatesWithin hω₁ hω₂ hB₁ hB₂)).mono
    (blockedNeighborhood_symmetric_Icc_subset le_rfl)
  rw [(hω₁.tensor hω₂).gnvwIndex_eq_blocked B hb₁₂, hω₁.gnvwIndex_eq_blocked B hb₁,
    hω₂.gnvwIndex_eq_blocked B hb₂]
  exact gnvwIndex_tensor_of_blocking (quasiLocalBlocking α B) (quasiLocalBlocking β B)
    (quasiLocalBlocking (α × β) B) (expandedRegion B)
    (fun Λ ↦ (starRange_comp _ _).trans (quasiLocalBlocking_range α B Λ))
    (fun Λ ↦ (starRange_comp _ _).trans (quasiLocalBlocking_range β B Λ))
    (fun Λ ↦ (starRange_comp _ _).trans (quasiLocalBlocking_range (α × β) B Λ))
    (tensorAutomorphism_stackLeftHom hω₁ hω₂) (tensorAutomorphism_stackRightHom hω₁ hω₂)
    hb₁ hb₂ hb₁₂ (by simp [Fintype.card_prod, mul_pow])
end StackedAutomorphism
end TensorProduct
end SpinChain
