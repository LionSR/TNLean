/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.QCA.SupportAlgebra.GNVWRegroupingInvariance
public import TNLean.QCA.Automorphism.InversePropagation
public import Mathlib.Algebra.Order.Positive.Field
import TNLean.QCA.QuasiLocal.SiteQuasiLocalCommutant

/-!
# Group homomorphism laws of the GNVW index

Defines the canonical positive-rational GNVW index for finite-propagation star-automorphisms of a
homogeneous spin chain and proves the identity, composition, inverse, and bundled group homomorphism
laws (GNVW `arXiv:0910.3675v2`, Thm 6, §7.2; CPSV `arXiv:1703.09188`, Appendix, lines 2292--2334).
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker
open StarSubalgebra (map_map map_mono map_id mem_map mem_comap)
open StarAlgEquiv (toStarAlgHom_apply apply_symm_apply symm_apply_apply trans_apply)
open StarAlgHom (comp_apply range_eq_map_top)

/-! ### Site-dependent two-site pairing and composition multiplicativity -/

namespace SiteDependentChain

open SpinSystem hiding LocalAlgebra AlgebraicLocalAlgebra QuasiLocalAlgebra
  localObservable quasiLocalObservable matrixToQuasiLocalObservable PropagatesWithin

section SiteDependentLaws
open SpinSystem.PropagatesWithin
variable {d : ℤ → ℕ} [∀ y, NeZero (d y)]
  {ω ω₁ ω₂ : QuasiLocalAlgebra d ≃⋆ₐ[ℂ] QuasiLocalAlgebra d}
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
        ((complEquivMap Φ₁ (embeddedEvenSupportAlgebra hω₂' 0)).symm.trans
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
  map_complHom_symm_map homogQuasiLocalEquiv
  homogQuasiLocalEquiv_range regroupQuasiLocalEquiv regroupQuasiLocalEquiv_map regroupAut
  propagatesWithin_homogConjugate gnvwIndex_homogConjugate_eq gnvwIndex_eq_of_regionPreservingEquiv
  doubleSite strictMono_doubleSite)

private lemma map_symm_map {A B : Type*} [Semiring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [Semiring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B] (e : A ≃⋆ₐ[ℂ] B)
    (S : StarSubalgebra ℂ A) : (S.map e.toStarAlgHom).map e.symm.toStarAlgHom = S := by
  rw [StarSubalgebra.map_map, show e.symm.toStarAlgHom.comp e.toStarAlgHom = StarAlgHom.id ℂ A
    from StarAlgHom.ext e.symm_apply_apply, StarSubalgebra.map_id]

/-- The image of a star-subalgebra along a zigzag of five isomorphisms. -/
private lemma range_comp_zigzag {R A B C D E F : Type*} [Semiring R] [Algebra ℂ R] [StarRing R]
    [StarModule ℂ R] [Semiring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [Semiring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    [Semiring C] [Algebra ℂ C] [StarRing C] [StarModule ℂ C]
    [Semiring D] [Algebra ℂ D] [StarRing D] [StarModule ℂ D]
    [Semiring E] [Algebra ℂ E] [StarRing E] [StarModule ℂ E]
    [Semiring F] [Algebra ℂ F] [StarRing F] [StarModule ℂ F]
    (f : R →⋆ₐ[ℂ] A) (e₁ : A ≃⋆ₐ[ℂ] B) (e₂ : C ≃⋆ₐ[ℂ] B) (e₃ : C ≃⋆ₐ[ℂ] D) (e₄ : E ≃⋆ₐ[ℂ] D)
    (e₅ : E ≃⋆ₐ[ℂ] F) {SB : StarSubalgebra ℂ B} {SC : StarSubalgebra ℂ C}
    {SD : StarSubalgebra ℂ D} {SE : StarSubalgebra ℂ E} {SF : StarSubalgebra ℂ F}
    (h₁ : f.range.map e₁.toStarAlgHom = SB) (h₂ : SC.map e₂.toStarAlgHom = SB)
    (h₃ : SC.map e₃.toStarAlgHom = SD) (h₄ : SE.map e₄.toStarAlgHom = SD)
    (h₅ : SE.map e₅.toStarAlgHom = SF) :
    (((((e₁.trans e₂.symm).trans e₃).trans e₄.symm).trans e₅).toStarAlgHom.comp f).range = SF := by
  have hchain : ((((f.range.map e₁.toStarAlgHom).map e₂.symm.toStarAlgHom).map
      e₃.toStarAlgHom).map e₄.symm.toStarAlgHom).map e₅.toStarAlgHom = SF := by
    rw [h₁, ← h₂, map_symm_map, h₃, ← h₄, map_symm_map, h₅]
  rw [← hchain, StarSubalgebra.map_map, StarSubalgebra.map_map, StarSubalgebra.map_map,
    StarSubalgebra.map_map, starRange_comp]
  rfl

lemma homogQuasiLocalEquiv_symm_map (γ : Type*) [Fintype γ] [DecidableEq γ] [Nonempty γ]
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
    ext z; simp only [mem_expandedRegion, Int.divModEquiv_apply, SiteDependentChain.regroupExpand,
      Finset.mem_biUnion, SiteDependentChain.regroupCell, doubleSite, Finset.mem_Ico]
    have hdiv : z / (2 * (B : ℤ)) = z / B / 2 := by
      rw [mul_comm, Int.ediv_ediv_of_nonneg (Int.natCast_nonneg B)]
    push_cast; rw [hdiv]
    exact ⟨fun ⟨n, hn, _, _⟩ ↦ by rwa [show z / (B : ℤ) / 2 = n by omega],
      fun hz ↦ ⟨z / B / 2, hz, by omega, by omega⟩⟩
  have hEq := gnvwIndex_eq_of_regionPreservingEquiv (hS₁.trans_regroupDouble hS₂)
    (propagatesWithin_homogConjugate hb₁₂) ((((Φ.trans HB.symm).trans KB).trans K2B.symm).trans H2B)
    (by rw [SiteDependentChain.regroupDim,
          show SiteDependentChain.regroupCell doubleSite 0 = {0, 1} by
            ext y; simp [SiteDependentChain.regroupCell, doubleSite]; omega,
          Finset.prod_pair (by omega)]; simp [← pow_add, two_mul])
    (fun Λ ↦ range_comp_zigzag _ Φ HB KB K2B H2B
      (regroupQuasiLocalEquiv_map _ strictMono_doubleSite Λ)
      (homogQuasiLocalEquiv_range (Fin B → α) _)
      ((quasiLocalBlocking_range α B _).trans (by rw [hexp Λ]))
      (quasiLocalBlocking_range α (2 * B) Λ) (homogQuasiLocalEquiv_range (Fin (2 * B) → α) Λ))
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

end SpinChain
