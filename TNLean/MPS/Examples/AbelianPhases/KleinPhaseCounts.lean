/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.AbelianPhases.CyclicTwoPhaseCounts
import QICLean.Algebra.Cohomology.KleinCocycleCompleteness

/-!
# Exact MPO-symmetric phase counts for `ℤ₂ × ℤ₂`

Formalizes the complete 8-row phase-count table of GLM23 §6.1.2 for MPO algebras representing the
Klein four-group `ℤ₂ × ℤ₂` across all classes in `H³(ℤ₂ × ℤ₂, ℂˣ) ≅ ℤ₂³`:

* `MPSTensor.MPOSymmetry.subgroup_klein_cases`: complete list of the five subgroups of `ℤ₂ × ℤ₂`.
* `MPSTensor.MPOSymmetry.natCard_abelianMPOPhase_kleinCocycleFamily`: closed-form count
  `1 + [p=0] + [q=0] + [p+q+r=0] + 2[p=q=r=0]` across all eight rows `(p, q, r) ∈ (ZMod 2)³`.
* `MPSTensor.MPOSymmetry.natCard_abelianMPOPhase_klein_trivial`: `6` phases for `(0, 0, 0)`
  (4 symmetry-breaking phases + 2 SPT phases, trivial and Haldane).
* `MPSTensor.MPOSymmetry.natCard_abelianMPOPhase_klein_typeOne`: `2` phases for each Type 1 row
  `(1, 0, 0)`, `(0, 1, 0)`, `(1, 1, 0)`.
* `MPSTensor.MPOSymmetry.natCard_abelianMPOPhase_klein_typeTwo`: `3` phases for each Type 2 row
  `(0, 0, 1)`, `(0, 1, 1)`, `(1, 0, 1)`.
* `MPSTensor.MPOSymmetry.natCard_abelianMPOPhase_klein_allOnes`: unique `1` phase for `(1, 1, 1)`.
* `MPSTensor.MPOSymmetry.natCard_abelianMPOPhase_klein_of_isMulCocycle₃`: exact phase count for an
  arbitrary 3-cocycle on `ℤ₂ × ℤ₂`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §6.1.2
(`Papers/2203.12563/REsubmission.tex`, lines 1845–1889).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open CategoryTheory groupCohomology ScalarCohomology
open scoped BigOperators

namespace MPSTensor.MPOSymmetry

section KleinPhases

local notation "ka" => (Multiplicative.ofAdd (1, 0) : Multiplicative (ZMod 2 × ZMod 2))
local notation "kb" => (Multiplicative.ofAdd (0, 1) : Multiplicative (ZMod 2 × ZMod 2))
local notation "kc" => (Multiplicative.ofAdd (1, 1) : Multiplicative (ZMod 2 × ZMod 2))

private theorem klein_elem_cases (g : Multiplicative (ZMod 2 × ZMod 2)) :
    g = 1 ∨ g = ka ∨ g = kb ∨ g = kc := by
  revert g; decide

private theorem fin5_cases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

private theorem klein_mem_zpowers_iff (u g : Multiplicative (ZMod 2 × ZMod 2)) (hu2 : u ^ 2 = 1) :
    g ∈ Subgroup.zpowers u ↔ g = 1 ∨ g = u := by
  constructor
  · rintro ⟨n, rfl⟩
    dsimp only
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; rw [← two_mul, zpow_mul, show (u ^ (2 : ℤ)) = 1 from hu2, one_zpow]
    · right
      rw [zpow_add, zpow_mul, show (u ^ (2 : ℤ)) = 1 from hu2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | h)
    · exact Subgroup.one_mem _
    · rw [h]; exact Subgroup.mem_zpowers u

/-- The Klein four-group `ℤ₂ × ℤ₂` has exactly five subgroups: `⊥`, `⟨a⟩`, `⟨b⟩`, `⟨ab⟩`, and `⊤`.
Source: GLM23, `arXiv:2203.12563v3`, §6.1.2 (lines 1852–1875). -/
theorem subgroup_klein_cases (H : Subgroup (Multiplicative (ZMod 2 × ZMod 2))) :
    H = ⊥ ∨ H = Subgroup.zpowers ka ∨ H = Subgroup.zpowers kb ∨
      H = Subgroup.zpowers kc ∨ H = ⊤ := by
  have ha2 : ka ^ 2 = 1 := by decide
  have hb2 : kb ^ 2 = 1 := by decide
  have hc2 : kc ^ 2 = 1 := by decide
  by_cases ha : ka ∈ H <;> by_cases hb : kb ∈ H
  · right; right; right; right; apply le_antisymm le_top; intro g _
    rcases klein_elem_cases g with rfl | rfl | rfl | rfl
    · exact H.one_mem
    · exact ha
    · exact hb
    · exact show ka * kb ∈ H from H.mul_mem ha hb
  · right; left; apply le_antisymm ?_ (Subgroup.zpowers_le.mpr ha)
    intro g hg; rw [klein_mem_zpowers_iff ka g ha2]
    rcases klein_elem_cases g with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hb hg).elim
    · exact (hb (show ka * kc ∈ H from H.mul_mem ha hg)).elim
  · right; right; left; apply le_antisymm ?_ (Subgroup.zpowers_le.mpr hb)
    intro g hg; rw [klein_mem_zpowers_iff kb g hb2]
    rcases klein_elem_cases g with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (ha hg).elim
    · exact Or.inr rfl
    · exact (ha (show kb * kc ∈ H from H.mul_mem hb hg)).elim
  · by_cases hc : kc ∈ H
    · right; right; right; left; apply le_antisymm ?_ (Subgroup.zpowers_le.mpr hc)
      intro g hg; rw [klein_mem_zpowers_iff kc g hc2]
      rcases klein_elem_cases g with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (ha hg).elim
      · exact (hb hg).elim
      · exact Or.inr rfl
    · left; apply le_antisymm ?_ bot_le; intro g hg
      rcases klein_elem_cases g with rfl | rfl | rfl | rfl
      · rfl
      · exact (ha hg).elim
      · exact (hb hg).elim
      · exact (hc hg).elim

private def kleinSub : Fin 5 → Subgroup (Multiplicative (ZMod 2 × ZMod 2))
  | 0 => ⊥
  | 1 => Subgroup.zpowers ka
  | 2 => Subgroup.zpowers kb
  | 3 => Subgroup.zpowers kc
  | 4 => ⊤

private theorem kleinSub_bijective : Function.Bijective kleinSub := by
  have hmem_a : ∀ g, g ∈ Subgroup.zpowers ka ↔ g = 1 ∨ g = ka :=
    fun g ↦ klein_mem_zpowers_iff ka g (by decide)
  have hmem_b : ∀ g, g ∈ Subgroup.zpowers kb ↔ g = 1 ∨ g = kb :=
    fun g ↦ klein_mem_zpowers_iff kb g (by decide)
  have hmem_c : ∀ g, g ∈ Subgroup.zpowers kc ↔ g = 1 ∨ g = kc :=
    fun g ↦ klein_mem_zpowers_iff kc g (by decide)
  constructor
  · intro i j hij
    have hmem : ∀ g, g ∈ kleinSub i ↔ g ∈ kleinSub j := fun g ↦ by rw [hij]
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | (exfalso; have := (hmem ka).mp; have := (hmem ka).mpr;
         have := (hmem kb).mp; have := (hmem kb).mpr;
         have := (hmem kc).mp; have := (hmem kc).mpr;
         simp [kleinSub, hmem_a, hmem_b, hmem_c] at *)
  · intro H
    rcases subgroup_klein_cases H with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩

private theorem klein_card_proper_subgroups :
    Nat.card (⊥ : Subgroup (Multiplicative (ZMod 2 × ZMod 2))) ≤ 2 ∧
    Nat.card (Subgroup.zpowers ka) ≤ 2 ∧
    Nat.card (Subgroup.zpowers kb) ≤ 2 ∧
    Nat.card (Subgroup.zpowers kc) ≤ 2 := by
  have hzp : ∀ u : Multiplicative (ZMod 2 × ZMod 2), u ^ 2 = 1 → u ≠ 1 →
      Nat.card (Subgroup.zpowers u) ≤ 2 := fun u hu2 hu1 ↦ by
    have hinj : Function.Injective
        (fun x : Subgroup.zpowers u ↦ if (x : _) = 1 then (0 : Fin 2) else 1) := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ h
      apply Subtype.ext
      rcases (klein_mem_zpowers_iff u x hu2).mp hx with hx1 | hxu <;>
        rcases (klein_mem_zpowers_iff u y hu2).mp hy with hy1 | hyu
      · exact hx1.trans hy1.symm
      · simp [hx1, hyu, hu1] at h
      · simp [hxu, hy1, hu1] at h
      · exact hxu.trans hyu.symm
    simpa using Nat.card_le_card_of_injective _ hinj
  refine ⟨by simp, hzp ka (by decide) (by decide), hzp kb (by decide) (by decide),
    hzp kc (by decide) (by decide)⟩

/-- **Complete 8-row phase count for `ℤ₂ × ℤ₂`:** for every triple
`(p, q, r) : ZMod 2 × ZMod 2 × ZMod 2` in the table of GLM23 §6.1.2, the phase count is
`1 + [p=0] + [q=0] + [p+q+r=0] + 2[p=q=r=0]`.
Source: GLM23, `arXiv:2203.12563v3`, §6.1.2 (`REsubmission.tex`, lines 1854–1889). -/
theorem natCard_abelianMPOPhase_kleinCocycleFamily (p q r : ZMod 2) :
    Nat.card (AbelianMPOPhase (Multiplicative (ZMod 2 × ZMod 2)) (kleinCocycleFamily p q r)) =
      1 + (if p = 0 then 1 else 0) + (if q = 0 then 1 else 0) +
        (if p + q + r = 0 then 1 else 0) + (if p = 0 ∧ q = 0 ∧ r = 0 then 2 else 0) := by
  classical
  let K4 := Multiplicative (ZMod 2 × ZMod 2)
  let adm (H : Subgroup K4) : Prop :=
    groupCohomology.IsMulCoboundary₃
      (kleinCocycleFamily p q r ∘ Prod.map H.subtype (Prod.map H.subtype H.subtype))
  have hadm_iff : ∀ H : Subgroup K4,
      adm H ↔ (ka ∈ H → p = 0) ∧ (kb ∈ H → q = 0) ∧ (kc ∈ H → p + q + r = 0) :=
    kleinCocycleFamily_isMulCoboundary₃_comap_iff_generators p q r
  have hmem_a : ∀ g, g ∈ Subgroup.zpowers ka ↔ g = 1 ∨ g = ka :=
    fun g ↦ klein_mem_zpowers_iff ka g (by decide)
  have hmem_b : ∀ g, g ∈ Subgroup.zpowers kb ↔ g = 1 ∨ g = kb :=
    fun g ↦ klein_mem_zpowers_iff kb g (by decide)
  have hmem_c : ∀ g, g ∈ Subgroup.zpowers kc ↔ g = 1 ∨ g = kc :=
    fun g ↦ klein_mem_zpowers_iff kc g (by decide)
  have hadm0 : adm (kleinSub 0) := by
    rw [hadm_iff]
    exact ⟨fun h ↦ absurd (Subgroup.mem_bot.mp h) (by decide),
      fun h ↦ absurd (Subgroup.mem_bot.mp h) (by decide),
      fun h ↦ absurd (Subgroup.mem_bot.mp h) (by decide)⟩
  have hadm1 : adm (kleinSub 1) ↔ p = 0 := by
    rw [hadm_iff]; simp [kleinSub, hmem_a, show kb ≠ 1 by decide, show kb ≠ ka by decide,
      show kc ≠ 1 by decide, show kc ≠ ka by decide]
  have hadm2 : adm (kleinSub 2) ↔ q = 0 := by
    rw [hadm_iff]; simp [kleinSub, hmem_b, show ka ≠ 1 by decide, show ka ≠ kb by decide,
      show kc ≠ 1 by decide, show kc ≠ kb by decide]
  have hadm3 : adm (kleinSub 3) ↔ p + q + r = 0 := by
    rw [hadm_iff]; simp [kleinSub, hmem_c, show ka ≠ 1 by decide, show ka ≠ kc by decide,
      show kb ≠ 1 by decide, show kb ≠ kc by decide]
  have hadm4 : adm (kleinSub 4) ↔ p = 0 ∧ q = 0 ∧ r = 0 := by
    rw [hadm_iff]; simp only [kleinSub, Subgroup.mem_top, forall_true_left]
    constructor
    · rintro ⟨rfl, rfl, h⟩; exact ⟨rfl, rfl, by simpa using h⟩
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, by decide⟩
  have hfinH2 : ∀ i : Fin 5,
      Finite (groupCohomology.H2 (Rep.ofMulDistribMulAction (kleinSub i) ℂˣ)) := fun i ↦ by
    have hcard : ∀ H : Subgroup K4,
        Nat.card (groupCohomology.H2 (Rep.ofMulDistribMulAction H ℂˣ)) ≠ 0 →
        Finite (groupCohomology.H2 (Rep.ofMulDistribMulAction H ℂˣ)) := fun _ hne ↦
      Nat.finite_of_card_ne_zero hne
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact @Finite.of_subsingleton _ (subsingleton_H2_of_card_le_two klein_card_proper_subgroups.1)
    · exact @Finite.of_subsingleton _
        (subsingleton_H2_of_card_le_two klein_card_proper_subgroups.2.1)
    · exact @Finite.of_subsingleton _
        (subsingleton_H2_of_card_le_two klein_card_proper_subgroups.2.2.1)
    · exact @Finite.of_subsingleton _
        (subsingleton_H2_of_card_le_two klein_card_proper_subgroups.2.2.2)
    · exact hcard (kleinSub 4) (by
        rw [kleinSub, Nat.card_congr (h2EquivOfMulEquiv Subgroup.topEquiv), natCard_H2_klein]
        norm_num)
  let eSub : Fin 5 ≃ Subgroup K4 := Equiv.ofBijective kleinSub kleinSub_bijective
  let eIdx : { i : Fin 5 // adm (kleinSub i) } ≃ { H : Subgroup K4 // adm H } :=
    { toFun := fun i ↦ ⟨eSub i.val, i.property⟩
      invFun := fun H ↦ ⟨eSub.symm H.val, by
        rw [show kleinSub (eSub.symm H.val) = H.val from eSub.apply_symm_apply H.val];
          exact H.property⟩
      left_inv := fun i ↦ Subtype.ext (eSub.symm_apply_apply i.val)
      right_inv := fun H ↦ Subtype.ext (eSub.apply_symm_apply H.val) }
  let ePhase : (Σ i : { i : Fin 5 // adm (kleinSub i) },
      groupCohomology.H2 (Rep.ofMulDistribMulAction (kleinSub i.val) ℂˣ)) ≃
      AbelianMPOPhase K4 (kleinCocycleFamily p q r) :=
    Equiv.sigmaCongrLeft (β := fun H : { H : Subgroup K4 // adm H } ↦
      groupCohomology.H2 (Rep.ofMulDistribMulAction H.val ℂˣ)) eIdx
  have hF : ∀ i : { i : Fin 5 // adm (kleinSub i) },
      Finite (groupCohomology.H2 (Rep.ofMulDistribMulAction (kleinSub i.val) ℂˣ)) :=
    fun i ↦ hfinH2 i.val
  rw [← Nat.card_congr ePhase, Nat.card_sigma]
  have hsum : (∑ i : { i : Fin 5 // adm (kleinSub i) },
      Nat.card (groupCohomology.H2 (Rep.ofMulDistribMulAction (kleinSub i.val) ℂˣ))) =
      ∑ i : Fin 5, if adm (kleinSub i) then
        Nat.card (groupCohomology.H2 (Rep.ofMulDistribMulAction (kleinSub i) ℂˣ)) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      i.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩,
        Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hsum, Fin.sum_univ_five]
  have hc0 : Nat.card (groupCohomology.H2 (Rep.ofMulDistribMulAction (kleinSub 0) ℂˣ)) = 1 :=
    natCard_H2_eq_one_of_card_le_two klein_card_proper_subgroups.1
  have hc1 : Nat.card (groupCohomology.H2 (Rep.ofMulDistribMulAction (kleinSub 1) ℂˣ)) = 1 :=
    natCard_H2_eq_one_of_card_le_two klein_card_proper_subgroups.2.1
  have hc2 : Nat.card (groupCohomology.H2 (Rep.ofMulDistribMulAction (kleinSub 2) ℂˣ)) = 1 :=
    natCard_H2_eq_one_of_card_le_two klein_card_proper_subgroups.2.2.1
  have hc3 : Nat.card (groupCohomology.H2 (Rep.ofMulDistribMulAction (kleinSub 3) ℂˣ)) = 1 :=
    natCard_H2_eq_one_of_card_le_two klein_card_proper_subgroups.2.2.2
  have hc4 : Nat.card (groupCohomology.H2 (Rep.ofMulDistribMulAction (kleinSub 4) ℂˣ)) = 2 := by
    rw [kleinSub, Nat.card_congr (h2EquivOfMulEquiv Subgroup.topEquiv), natCard_H2_klein]
  simp only [hc0, hc1, hc2, hc3, hc4, hadm0, ↓reduceIte, hadm1, hadm2, hadm3, hadm4]

/-- **Trivial `ℤ₂ × ℤ₂` row `(0, 0, 0)`:** `6` phases (`4` symmetry-breaking phases for proper
subgroups plus `2` SPT phases for `H = G`, trivial and Haldane).
Source: GLM23, `arXiv:2203.12563v3`, §6.1.2 (lines 1859, 1875). -/
theorem natCard_abelianMPOPhase_klein_trivial :
    Nat.card (AbelianMPOPhase (Multiplicative (ZMod 2 × ZMod 2))
      (kleinCocycleFamily 0 0 0)) = 6 := by
  rw [natCard_abelianMPOPhase_kleinCocycleFamily]; decide

/-- **Type 1 rows `(1, 0, 0)`, `(0, 1, 0)`, `(1, 1, 0)`:** `2` phases each (`H_e` plus one
order-2 subgroup). Source: GLM23, `arXiv:2203.12563v3`, §6.1.2 (lines 1861–1863, 1879). -/
theorem natCard_abelianMPOPhase_klein_typeOne (p q r : ZMod 2)
    (h : (p, q, r) = (1, 0, 0) ∨ (p, q, r) = (0, 1, 0) ∨ (p, q, r) = (1, 1, 0)) :
    Nat.card (AbelianMPOPhase (Multiplicative (ZMod 2 × ZMod 2))
      (kleinCocycleFamily p q r)) = 2 := by
  rw [natCard_abelianMPOPhase_kleinCocycleFamily]
  rcases h with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
    rcases Prod.mk.inj h' with ⟨rfl, rfl⟩ <;> decide

/-- **Type 2 rows `(0, 0, 1)`, `(0, 1, 1)`, `(1, 0, 1)`:** `3` phases each (`H_e` plus two
order-2 subgroups). Source: GLM23, `arXiv:2203.12563v3`, §6.1.2 (lines 1865–1867, 1881). -/
theorem natCard_abelianMPOPhase_klein_typeTwo (p q r : ZMod 2)
    (h : (p, q, r) = (0, 0, 1) ∨ (p, q, r) = (0, 1, 1) ∨ (p, q, r) = (1, 0, 1)) :
    Nat.card (AbelianMPOPhase (Multiplicative (ZMod 2 × ZMod 2))
      (kleinCocycleFamily p q r)) = 3 := by
  rw [natCard_abelianMPOPhase_kleinCocycleFamily]
  rcases h with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
    rcases Prod.mk.inj h' with ⟨rfl, rfl⟩ <;> decide

/-- **All-ones row `(1, 1, 1)`:** unique `1` phase (`H = ⊥`, 4 MPS blocks).
Source: GLM23, `arXiv:2203.12563v3`, §6.1.2 (lines 1869, 1888). -/
theorem natCard_abelianMPOPhase_klein_allOnes :
    Nat.card (AbelianMPOPhase (Multiplicative (ZMod 2 × ZMod 2))
      (kleinCocycleFamily 1 1 1)) = 1 := by
  rw [natCard_abelianMPOPhase_kleinCocycleFamily]; decide

/-- **Exact `ℤ₂ × ℤ₂` phase count for any 3-cocycle `ω`:** every 3-cocycle on `ℤ₂ × ℤ₂` belongs
to a unique table row `(p, q, r) : ZMod 2 × ZMod 2 × ZMod 2` and has exact phase count
`1 + [p=0] + [q=0] + [p+q+r=0] + 2[p=q=r=0] ∈ {1, 2, 3, 6}`.
Source: GLM23, `arXiv:2203.12563v3`, §6.1.2 (lines 1845–1889). -/
theorem natCard_abelianMPOPhase_klein_of_isMulCocycle₃
    {ω : Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2) ×
      Multiplicative (ZMod 2 × ZMod 2) → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω) :
    ∃! t : ZMod 2 × ZMod 2 × ZMod 2,
      groupCohomology.H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
          (groupCohomology.cocyclesOfIsMulCocycle₃ hω) =
        groupCohomology.H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
          (groupCohomology.cocyclesOfIsMulCocycle₃
            (kleinCocycleFamily_isMulCocycle₃ t.1 t.2.1 t.2.2)) ∧
      Nat.card (AbelianMPOPhase (Multiplicative (ZMod 2 × ZMod 2)) ω) =
        1 + (if t.1 = 0 then 1 else 0) + (if t.2.1 = 0 then 1 else 0) +
          (if t.1 + t.2.1 + t.2.2 = 0 then 1 else 0) +
          (if t.1 = 0 ∧ t.2.1 = 0 ∧ t.2.2 = 0 then 2 else 0) := by
  obtain ⟨t, ht, huniq⟩ := existsUnique_H3π_eq_kleinCocycleFamily hω
  refine ⟨t, ⟨ht, ?_⟩, fun t' ht' ↦ huniq t' ht'.1⟩
  rw [Nat.card_congr (abelianMPOPhase_equiv_of_H3π_eq hω
      (kleinCocycleFamily_isMulCocycle₃ t.1 t.2.1 t.2.2) ht),
    natCard_abelianMPOPhase_kleinCocycleFamily]

end KleinPhases

end MPSTensor.MPOSymmetry
