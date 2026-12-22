/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.AbelianPhases.AbelianGroupH2
import TNLean.MPS.Examples.KramersWannier.KramersWannierSectors
import QICLean.Algebra.Cohomology.CocycleRestriction
import QICLean.Algebra.Cohomology.ScalarThreeCocycleCyclicClass
import QICLean.Algebra.Cohomology.ScalarThreeCocycleCyclicTwo
import QICLean.Algebra.Cohomology.StabilizerCocycleReconstruction

/-!
# Abelian MPO phases, `ℤ₂` exact phase counts, and the transverse-field Ising model

Formalizes the abelian MPO-symmetric phase set `AbelianMPOPhase G ω`, the `H²(H, ℂˣ)`-torsor
bijection on every admissible subgroup fiber, and the complete GLM23 §6.1.1 analysis for `ℤ₂`:

* `MPSTensor.MPOSymmetry.AbelianMPOPhase`: pairs `(H, α)` with `H ≤ G` trivializing `ω|_H`
  (`IsMulCoboundary₃ (ω|_H)`) and `α ∈ H²(H, ℂˣ)`.
* `MPSTensor.MPOSymmetry.h2EquivOfMulEquiv`: transport of `H²(-, ℂˣ)` along a group isomorphism.
* `MPSTensor.MPOSymmetry.abelianMPOPhase_equiv_of_H3π_eq`: invariance of `AbelianMPOPhase G ω`
  under `H³(G, ℂˣ)` cohomology equivalence.
* `MPSTensor.MPOSymmetry.abelianMPOPhase_fiber_equiv_solutionClasses`: each fiber `H²(H, ℂˣ)` is
  in bijection with the coboundary classes of permutation 2-cochain `L`-symbols on `G ⧸ H` solving
  `d₂₃ F = constCochain ω`.
* `MPSTensor.MPOSymmetry.subgroup_cyclicTwo_eq_bot_or_top`: subgroup lattice of `ℤ₂`.
* `MPSTensor.MPOSymmetry.natCard_abelianMPOPhase_cyclicTwoCocycle`,
  `MPSTensor.MPOSymmetry.natCard_abelianMPOPhase_cyclicTwo_of_isMulCocycle₃`: exact `ℤ₂` phase
  count (`2` for trivial `ω`, `1` for anomalous `ω`).
* `MPSTensor.MPOSymmetry.cyclicTwo_normalized_lSymbol_ratio`: normalized 2-block `L`-symbol ratio
  `L(x, g, g) = (-1)^p L(g • x, g, g)` (GLM23 lines 1830, 1840).
* `MPSTensor.MPOSymmetry.isingHamiltonian_comm_spinFlip`,
  `MPSTensor.MPOSymmetry.isingHamiltonian_disordered_eigenvec`,
  `MPSTensor.MPOSymmetry.isingHamiltonian_ordered_eigenvecs`: explicit TFIM
  `H = -∑ (J Z_i Z_{i+1} + h X_i)` commuting with `X^{⊗ N}` and its disordered/ordered fixed-point
  ground states (GLM23 line 1831).

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §6.1.1
(`Papers/2203.12563/REsubmission.tex`, lines 1819–1843).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open CategoryTheory groupCohomology ScalarCohomology PermutationCochains
open scoped BigOperators Matrix

namespace MPSTensor.MPOSymmetry

/-! ### Abelian MPO phase set and torsor identification -/

section AbelianPhaseDefs

/-- The set of MPO-symmetric MPS phases for a commutative group `G` and 3-cocycle `ω : G³ → ℂˣ`:
pairs `(H, α)` where `H ≤ G` trivializes `ω|_H` in `H³(H, ℂˣ)` and `α ∈ H²(H, ℂˣ)`.
Source: GLM23, `arXiv:2203.12563v3`, §4.1 (line 761) & §6.1 (lines 1823, 1850). -/
def AbelianMPOPhase (G : Type) [CommGroup G] (ω : G × G × G → ℂˣ) : Type :=
  Σ H : { H : Subgroup G //
      groupCohomology.IsMulCoboundary₃
        (ω ∘ Prod.map H.subtype (Prod.map H.subtype H.subtype)) },
    groupCohomology.H2 (Rep.ofMulDistribMulAction H.val ℂˣ)

private theorem isMulCoboundary₃_comap_iff_of_H3π_eq {G : Type} [Group G]
    {ω₁ ω₂ : G × G × G → ℂˣ} (h₁ : groupCohomology.IsMulCocycle₃ ω₁)
    (h₂ : groupCohomology.IsMulCocycle₃ ω₂)
    (heq : groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ h₁) =
      groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ h₂)) (H : Subgroup G) :
    groupCohomology.IsMulCoboundary₃
        (ω₁ ∘ Prod.map H.subtype (Prod.map H.subtype H.subtype)) ↔
      groupCohomology.IsMulCoboundary₃
        (ω₂ ∘ Prod.map H.subtype (Prod.map H.subtype H.subtype)) := by
  have hdiv : groupCohomology.IsMulCoboundary₃
      ((ω₁ ∘ Prod.map H.subtype (Prod.map H.subtype H.subtype)) /
        (ω₂ ∘ Prod.map H.subtype (Prod.map H.subtype H.subtype))) := by
    have hd := (H3π_eq_iff_isMulCoboundary₃_div h₁ h₂).mp heq
    exact isMulCoboundary₃_comap hd H.subtype
  constructor
  · intro h1
    have h1' : groupCohomology.IsMulCoboundary₃
        ((ω₁ ∘ Prod.map H.subtype (Prod.map H.subtype H.subtype)) / 1) := by simpa using h1
    have h2' := isMulCoboundary₃_div_trans (isMulCoboundary₃_div_symm hdiv) h1'
    simpa using h2'
  · intro h2
    have h2' : groupCohomology.IsMulCoboundary₃
        ((ω₂ ∘ Prod.map H.subtype (Prod.map H.subtype H.subtype)) / 1) := by simpa using h2
    have h1' := isMulCoboundary₃_div_trans hdiv h2'
    simpa using h1'

/-- Two 3-cocycles in the same `H³(G, ℂˣ)` cohomology class have canonically equivalent sets of
abelian MPO phases. -/
def abelianMPOPhase_equiv_of_H3π_eq {G : Type} [CommGroup G] {ω₁ ω₂ : G × G × G → ℂˣ}
    (h₁ : groupCohomology.IsMulCocycle₃ ω₁) (h₂ : groupCohomology.IsMulCocycle₃ ω₂)
    (heq : groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ h₁) =
      groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ h₂)) :
    AbelianMPOPhase G ω₁ ≃ AbelianMPOPhase G ω₂ where
  toFun p := ⟨⟨p.1.val, (isMulCoboundary₃_comap_iff_of_H3π_eq h₁ h₂ heq p.1.val).mp p.1.property⟩,
    p.2⟩
  invFun p := ⟨⟨p.1.val, (isMulCoboundary₃_comap_iff_of_H3π_eq h₁ h₂ heq p.1.val).mpr p.1.property⟩,
    p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Transport of second group cohomology `H²(-, ℂˣ)` along a group isomorphism `H₁ ≃* H₂`. -/
def h2EquivOfMulEquiv {H₁ H₂ : Type} [Group H₁] [Group H₂] (e : H₁ ≃* H₂) :
    groupCohomology.H2 (Rep.ofMulDistribMulAction H₁ ℂˣ) ≃
      groupCohomology.H2 (Rep.ofMulDistribMulAction H₂ ℂˣ) where
  toFun := groupCohomology.map e.symm.toMonoidHom (scalarRepresentationRes e.symm.toMonoidHom) 2
  invFun := groupCohomology.map e.toMonoidHom (scalarRepresentationRes e.toMonoidHom) 2
  left_inv x := by
    obtain ⟨ω, hω, rfl⟩ := ScalarCocycle.exists_H2π_eq x
    rw [groupCohomology.H2π_comp_map_apply, ScalarCocycle.mapCocycles₂_cocyclesOfIsMulCocycle₂ hω,
      groupCohomology.H2π_comp_map_apply, ScalarCocycle.mapCocycles₂_cocyclesOfIsMulCocycle₂,
      H2π_eq_iff_isMulCoboundary₂_div]
    convert isMulCoboundary₂_div_self ω using 1
    funext ⟨a, b⟩; simp [ScalarCocycle.comap, e.symm_apply_apply]
  right_inv x := by
    obtain ⟨ω, hω, rfl⟩ := ScalarCocycle.exists_H2π_eq x
    rw [groupCohomology.H2π_comp_map_apply, ScalarCocycle.mapCocycles₂_cocyclesOfIsMulCocycle₂ hω,
      groupCohomology.H2π_comp_map_apply, ScalarCocycle.mapCocycles₂_cocyclesOfIsMulCocycle₂,
      H2π_eq_iff_isMulCoboundary₂_div]
    convert isMulCoboundary₂_div_self ω using 1
    funext ⟨a, b⟩; simp [ScalarCocycle.comap, e.apply_symm_apply]

/-- For every admissible subgroup `H ≤ G` (with `ω|_H` a 3-coboundary), the `H²(H, ℂˣ)` fiber of
`AbelianMPOPhase G ω` is in bijection with the coboundary classes of permutation 2-cochain
`L`-symbols on the transitive `G`-set `G ⧸ H` solving `d₂₃ F = constCochain ω`.
Source: GLM23, `arXiv:2203.12563v3`, §4.1 (line 761). -/
def abelianMPOPhase_fiber_equiv_solutionClasses {G : Type} [CommGroup G]
    {ω : G × G × G → ℂˣ} (hω : groupCohomology.IsMulCocycle₃ ω) (H : Subgroup G)
    (hH : groupCohomology.IsMulCoboundary₃
      (ω ∘ Prod.map H.subtype (Prod.map H.subtype H.subtype))) :
    groupCohomology.H2 (Rep.ofMulDistribMulAction H ℂˣ) ≃
      Quotient (StabilizerRepresentatives.solutionSetoid (X := G ⧸ H) ω) := by
  let x₀ : G ⧸ H := 1
  have hstab : ∀ g : G, g ∈ MulAction.stabilizer G x₀ ↔ g ∈ H := fun g ↦ by
    rw [MulAction.mem_stabilizer_iff]
    change (g : G ⧸ H) • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ g ∈ H
    rw [smul_eq_mul, ← QuotientGroup.mk_mul, mul_one, QuotientGroup.mk_one,
      QuotientGroup.eq_one_iff]
  let eStab : H ≃* MulAction.stabilizer G x₀ :=
    { toFun := fun h ↦ ⟨h.val, (hstab h.val).mpr h.property⟩
      invFun := fun h ↦ ⟨h.val, (hstab h.val).mp h.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hHstab : groupCohomology.IsMulCoboundary₃
      (ω ∘ Prod.map (MulAction.stabilizer G x₀).subtype
        (Prod.map (MulAction.stabilizer G x₀).subtype (MulAction.stabilizer G x₀).subtype)) :=
    isMulCoboundary₃_comap hH eStab.symm.toMonoidHom
  let K : StabilizerRepresentatives G (G ⧸ H) x₀ := StabilizerRepresentatives.ofPretransitive x₀
  let β := Classical.choose (exists_d₂₃_mul_eq_one_of_isMulCoboundary₃_comap hHstab)
  have hβ := Classical.choose_spec (exists_d₂₃_mul_eq_one_of_isMulCoboundary₃_comap hHstab)
  have h1 : groupCohomology.IsMulCocycle₂ (1 : ScalarCocycle (MulAction.stabilizer G x₀)) :=
    fun _ _ _ ↦ rfl
  have hF₀ := K.gauge_reconstructedLSymbol_d₂₃ hω β hβ h1
  exact (h2EquivOfMulEquiv eStab).trans (K.h2EquivSolutionClasses hF₀)

end AbelianPhaseDefs

/-! ### `ℤ₂` exact phase counts and transverse-field Ising model realization (GLM23 §6.1.1) -/

section CyclicTwoPhases

local notation "s₂" => (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))

private theorem fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

private theorem cyclicTwo_cases : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = s₂ := by decide

/-- Every subgroup of `ℤ₂` is either `⊥` or `⊤`. -/
theorem subgroup_cyclicTwo_eq_bot_or_top (H : Subgroup (Multiplicative (ZMod 2))) :
    H = ⊥ ∨ H = ⊤ := by
  by_cases hs : s₂ ∈ H
  · right; apply le_antisymm le_top
    intro g _
    rcases cyclicTwo_cases g with rfl | rfl
    · exact H.one_mem
    · exact hs
  · left; apply le_antisymm ?_ bot_le
    intro g hg
    rcases cyclicTwo_cases g with rfl | rfl
    · exact rfl
    · exact (hs hg).elim

/-- **Exact `ℤ₂` MPO phase count for `cyclicTwoCocycle p`:** `2` phases for the trivial cocycle
(`p = 0`, `H ∈ {⊥, ⊤}`) and `1` phase for the anomalous cocycle (`p = 1`, `H = ⊥` only).
Source: GLM23, `arXiv:2203.12563v3`, §6.1.1 (`REsubmission.tex`, lines 1819–1843). -/
theorem natCard_abelianMPOPhase_cyclicTwoCocycle (p : Fin 2) :
    Nat.card (AbelianMPOPhase (Multiplicative (ZMod 2)) (cyclicTwoCocycle p)) =
      if p = 0 then 2 else 1 := by
  classical
  have hH2 : ∀ H : Subgroup (Multiplicative (ZMod 2)),
      Subsingleton (groupCohomology.H2 (Rep.ofMulDistribMulAction H ℂˣ)) := fun H ↦ by
    refine subsingleton_H2_of_card_le_two ?_
    have hle : Nat.card H ≤ Nat.card (Multiplicative (ZMod 2)) :=
      Nat.card_le_card_of_injective H.subtype Subtype.val_injective
    have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    omega
  have hbot : groupCohomology.IsMulCoboundary₃
      (cyclicTwoCocycle p ∘
        Prod.map (⊥ : Subgroup (Multiplicative (ZMod 2))).subtype
          (Prod.map (⊥ : Subgroup (Multiplicative (ZMod 2))).subtype
            (⊥ : Subgroup (Multiplicative (ZMod 2))).subtype)) := by
    have he : cyclicTwoCocycle p ∘
        Prod.map (⊥ : Subgroup (Multiplicative (ZMod 2))).subtype
          (Prod.map (⊥ : Subgroup (Multiplicative (ZMod 2))).subtype
            (⊥ : Subgroup (Multiplicative (ZMod 2))).subtype) = 1 := by
      funext ⟨a, b, c⟩
      have ha : (a : Multiplicative (ZMod 2)) = 1 := a.property
      simp [ha, cyclicTwoCocycle, show (1 : Multiplicative (ZMod 2)) ≠ s₂ by decide]
    rw [he]; simpa only [div_self'] using
      isMulCoboundary₃_div_self (1 : (⊥ : Subgroup (Multiplicative (ZMod 2))) × _ × _ → ℂˣ)
  rcases fin2_cases p with rfl | rfl
  · have htop : groupCohomology.IsMulCoboundary₃
        (cyclicTwoCocycle 0 ∘
          Prod.map (⊤ : Subgroup (Multiplicative (ZMod 2))).subtype
            (Prod.map (⊤ : Subgroup (Multiplicative (ZMod 2))).subtype
              (⊤ : Subgroup (Multiplicative (ZMod 2))).subtype)) := by
      have he : cyclicTwoCocycle 0 ∘
          Prod.map (⊤ : Subgroup (Multiplicative (ZMod 2))).subtype
            (Prod.map (⊤ : Subgroup (Multiplicative (ZMod 2))).subtype
              (⊤ : Subgroup (Multiplicative (ZMod 2))).subtype) = 1 := by
        funext ⟨a, b, c⟩; simp [cyclicTwoCocycle_zero]
      rw [he]; simpa only [div_self'] using
        isMulCoboundary₃_div_self (1 : (⊤ : Subgroup (Multiplicative (ZMod 2))) × _ × _ → ℂˣ)
    have hne : (⊤ : Subgroup (Multiplicative (ZMod 2))) ≠ ⊥ := by
      intro heq
      have hmem : s₂ ∈ (⊥ : Subgroup (Multiplicative (ZMod 2))) := heq ▸ Subgroup.mem_top s₂
      exact absurd (Subgroup.mem_bot.mp hmem) (by decide)
    let e : AbelianMPOPhase (Multiplicative (ZMod 2)) (cyclicTwoCocycle 0) ≃ Fin 2 :=
      { toFun := fun q ↦ if q.1.val = ⊥ then 0 else 1
        invFun := fun i ↦ if i = 0 then ⟨⟨⊥, hbot⟩, 0⟩ else ⟨⟨⊤, htop⟩, 0⟩
        left_inv := fun ⟨⟨H, hH⟩, α⟩ ↦ by
          rcases subgroup_cyclicTwo_eq_bot_or_top H with rfl | rfl
          · have := hH2 ⊥
            simp only [↓reduceIte]
            exact Sigma.ext (Subtype.ext rfl) (heq_of_eq (Subsingleton.elim 0 α))
          · have := hH2 ⊤
            simp only [hne, ↓reduceIte, one_ne_zero]
            exact Sigma.ext (Subtype.ext rfl) (heq_of_eq (Subsingleton.elim 0 α))
        right_inv := fun i ↦ by
          rcases fin2_cases i with rfl | rfl <;> simp [hne] }
    rw [Nat.card_congr e]; simp
  · have hnot_top : ¬ groupCohomology.IsMulCoboundary₃
        (cyclicTwoCocycle 1 ∘
          Prod.map (⊤ : Subgroup (Multiplicative (ZMod 2))).subtype
            (Prod.map (⊤ : Subgroup (Multiplicative (ZMod 2))).subtype
              (⊤ : Subgroup (Multiplicative (ZMod 2))).subtype)) := by
      intro hc
      have h1 : groupCohomology.IsMulCoboundary₃ (cyclicTwoCocycle 1) := by
        convert isMulCoboundary₃_comap hc Subgroup.topEquiv.symm.toMonoidHom using 1
        funext ⟨a, b, c⟩; rfl
      have hsig := (isMulCoboundary₃_iff_sigma_generator_eq_one
        (cyclicTwoCocycle_isNormalized₃ 1)).mp h1
      simp [ScalarCohomology.sigma, cyclicTwoCocycle, show s₂⁻¹ = s₂ by decide] at hsig
    have huniq : Unique (AbelianMPOPhase (Multiplicative (ZMod 2)) (cyclicTwoCocycle 1)) :=
      { default := ⟨⟨⊥, hbot⟩, 0⟩
        uniq := fun ⟨⟨H, hH⟩, α⟩ ↦ by
          rcases subgroup_cyclicTwo_eq_bot_or_top H with rfl | rfl
          · have := hH2 ⊥
            exact Sigma.ext (Subtype.ext rfl) (heq_of_eq (Subsingleton.elim α 0))
          · exact (hnot_top hH).elim }
    simp

open scoped Classical in
/-- **Exact `ℤ₂` MPO phase count for an arbitrary 3-cocycle `ω`:** `2` phases if `[ω] = 0` in
`H³(ℤ₂, ℂˣ)`, and `1` phase if `[ω] ≠ 0`.
Source: GLM23, `arXiv:2203.12563v3`, §6.1.1 (lines 1819–1843). -/
theorem natCard_abelianMPOPhase_cyclicTwo_of_isMulCocycle₃
    {ω : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω) :
    Nat.card (AbelianMPOPhase (Multiplicative (ZMod 2)) ω) =
      if groupCohomology.H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) ℂˣ)
          (groupCohomology.cocyclesOfIsMulCocycle₃ hω) = 0 then 2 else 1 := by
  obtain ⟨ν, hν, hνn, heq⟩ := exists_isNormalized₃_H3π_eq hω
  rcases sigma_generator_eq_one_or_eq_neg_one hν hνn with hs | hs
  · have h0 : groupCohomology.H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ hω) = 0 := by
      rw [← heq, H3π_eq_zero_iff_isMulCoboundary₃ hν]
      exact (isMulCoboundary₃_iff_sigma_generator_eq_one hνn).mpr hs
    have heq0 : groupCohomology.H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ hω) =
      groupCohomology.H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ (cyclicTwoCocycle_isMulCocycle₃ 0)) := by
      rw [h0, eq_comm, H3π_eq_zero_iff_isMulCoboundary₃, cyclicTwoCocycle_zero]
      simpa only [div_self'] using
        isMulCoboundary₃_div_self (1 : Multiplicative (ZMod 2) × _ × _ → ℂˣ)
    simp only [h0, ↓reduceIte]
    rw [Nat.card_congr (abelianMPOPhase_equiv_of_H3π_eq hω
      (cyclicTwoCocycle_isMulCocycle₃ 0) heq0), natCard_abelianMPOPhase_cyclicTwoCocycle]
    simp
  · have hne : groupCohomology.H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ hω) ≠ 0 := by
      rw [← heq]; exact (H3π_ne_zero_iff_sigma_generator_eq_neg_one hν hνn).mpr hs
    have hνeq : ν = cyclicTwoCocycle 1 := by
      funext ⟨a, b, c⟩
      rcases cyclicTwo_cases a with rfl | rfl <;> rcases cyclicTwo_cases b with rfl | rfl <;>
        rcases cyclicTwo_cases c with rfl | rfl
      all_goals simp only [hνn.1, hνn.2.1, hνn.2.2, cyclicTwoCocycle, ↓reduceIte,
        show (1 : Multiplicative (ZMod 2)) ≠ s₂ by decide, false_and, and_false, and_self]
      simpa [ScalarCohomology.sigma, show s₂⁻¹ = s₂ by decide] using hs
    have heq1 : groupCohomology.H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ hω) =
      groupCohomology.H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ (cyclicTwoCocycle_isMulCocycle₃ 1)) := by
      rw [← heq]; congr 1; apply Subtype.ext; funext q; simp [hνeq]
    simp only [hne, ↓reduceIte]
    rw [Nat.card_congr (abelianMPOPhase_equiv_of_H3π_eq hω
      (cyclicTwoCocycle_isMulCocycle₃ 1) heq1), natCard_abelianMPOPhase_cyclicTwoCocycle]
    simp

/-- Normalized 2-block `L`-symbol sign ratio for `ℤ₂`:
`L(x, g, g) = (-1)^p · L(g • x, g, g)` (GLM23 lines 1830 & 1840). -/
theorem cyclicTwo_normalized_lSymbol_ratio {X : Type*} [MulAction (Multiplicative (ZMod 2)) X]
    (p : Fin 2) {F : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →
      representation (Multiplicative (ZMod 2)) X ℂˣ}
    (hF : groupCohomology.d₂₃ (representation (Multiplicative (ZMod 2)) X ℂˣ) F =
      constCochain (G := Multiplicative (ZMod 2)) (X := X) (cyclicTwoCocycle p))
    (hFn : IsNormalized₂ F) (x : X) :
    twoCochainEquiv.symm F x s₂ s₂ =
      (-1 : ℂˣ) ^ p.val * twoCochainEquiv.symm F (s₂ • x) s₂ s₂ := by
  have h := PermutationCochains.sigma_eq_div hF hFn x s₂
  have hinv : s₂⁻¹ = s₂ := by decide
  rw [hinv, ScalarCohomology.sigma, hinv, cyclicTwoCocycle_generator] at h
  exact eq_mul_of_div_eq h.symm

/-- **Transverse-field Ising Hamiltonian commutes with global spin flip** `X^{⊗ N}`:
`U_g H(J, h) = H(J, h) U_g` where `H(J, h) = -∑_i (J Z_i Z_{i+1} + h X_i)` and `U_g = X^{⊗ N}`.
Source: GLM23, `arXiv:2203.12563v3`, §6.1.1 (line 1831). -/
theorem isingHamiltonian_comm_spinFlip (N : ℕ) [NeZero N] (J h : ℝ) :
    KWExample.spinFlip N * KWExample.isingHamiltonian N J h =
      KWExample.isingHamiltonian N J h * KWExample.spinFlip N := by
  have hrev : ∀ u : Fin 2, u.rev = u + 1 := by decide
  have hbit : ∀ a b d : Fin 2, a + 1 = b + d ↔ a = b + 1 + d := by decide
  have hX : ∀ j : Fin N, KWExample.spinFlip N * KWExample.siteX j =
      KWExample.siteX j * KWExample.spinFlip N := fun j ↦ by
    ext c b
    rw [KWExample.spinFlip_mul_apply, KWExample.mul_spinFlip_apply]
    simp only [KWExample.siteX]
    congr 1; apply propext
    simp only [funext_iff, KWExample.flipConfig, Pi.add_apply, hrev, hbit]
  have hZZ : ∀ j : Fin N, KWExample.spinFlip N * KWExample.siteZZ j =
      KWExample.siteZZ j * KWExample.spinFlip N := fun j ↦ by
    ext c b
    rw [KWExample.siteZZ_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [KWExample.spinFlip, mul_ite, ite_mul, zero_mul, mul_zero, one_mul, mul_one]
    by_cases hcb : c = KWExample.flipConfig b
    · subst hcb; simp only [↓reduceIte, KWExample.flipConfig]
      have hflip : ∀ u : Fin 2, (-1 : ℂ) ^ u.rev.val = -((-1 : ℂ) ^ u.val) := by
        intro u; fin_cases u <;> norm_num
      rw [hflip (b j), hflip (b (j + 1)), neg_mul_neg]
    · simp [hcb]
  simp only [KWExample.isingHamiltonian, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, hX, hZZ]

/-- Disordered fixed point (`J = 0`) of the TFIM: `plusState N` is spin-flip invariant with
eigenvalue `-N h`. Source: GLM23, `arXiv:2203.12563v3`, §6.1.1 (line 1831). -/
theorem isingHamiltonian_disordered_eigenvec (N : ℕ) [NeZero N] (h : ℝ) :
    KWExample.spinFlip N *ᵥ KWExample.plusState N = KWExample.plusState N ∧
    KWExample.isingHamiltonian N 0 h *ᵥ KWExample.plusState N =
      (-((N : ℂ) * (h : ℂ))) • KWExample.plusState N := by
  constructor
  · ext c
    simp only [Matrix.mulVec, dotProduct, KWExample.spinFlip, KWExample.plusState, mul_one,
      ← KWExample.flipConfig_eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · ext c
    have hX : ∀ j : Fin N, (KWExample.siteX j *ᵥ KWExample.plusState N) c = 1 := fun j ↦ by
      simp only [Matrix.mulVec, dotProduct, KWExample.siteX, KWExample.plusState, mul_one]
      have heq : ∀ x : Fin N → Fin 2, (c = x + Pi.single j 1) ↔ (x = c + Pi.single j 1) :=
        fun x ↦ Fin.pi_eq_add_iff_eq_add c x (Pi.single j 1)
      simp_rw [heq]; simp
    simp only [KWExample.isingHamiltonian, Complex.ofReal_zero, zero_smul, neg_zero, zero_sub,
      Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.neg_apply, Pi.smul_apply,
      Finset.sum_apply, hX, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, smul_eq_mul, KWExample.plusState]
    ring

/-- Ordered fixed point (`h = 0`) of the TFIM: `|0…0⟩` and `|1…1⟩` are degenerate eigenstates
(eigenvalue `-N J`) exchanged by `X^{⊗ N}`.
Source: GLM23, `arXiv:2203.12563v3`, §6.1.1 (line 1831). -/
theorem isingHamiltonian_ordered_eigenvecs (N : ℕ) [NeZero N] (J : ℝ) :
    KWExample.spinFlip N *ᵥ Pi.single (0 : Fin N → Fin 2) 1 =
      Pi.single (KWExample.flipConfig (0 : Fin N → Fin 2)) 1 ∧
    KWExample.isingHamiltonian N J 0 *ᵥ Pi.single (0 : Fin N → Fin 2) 1 =
      (-((N : ℂ) * (J : ℂ))) • Pi.single (0 : Fin N → Fin 2) 1 ∧
    KWExample.isingHamiltonian N J 0 *ᵥ Pi.single (KWExample.flipConfig (0 : Fin N → Fin 2)) 1 =
      (-((N : ℂ) * (J : ℂ))) • Pi.single (KWExample.flipConfig (0 : Fin N → Fin 2)) 1 := by
  have hZZ_single : ∀ (b : Fin N → Fin 2) (hb : ∀ j, b j = b (j + 1)) (j : Fin N),
      KWExample.siteZZ j *ᵥ Pi.single b (1 : ℂ) = Pi.single b 1 := fun b hb j ↦ by
    ext c
    rw [KWExample.siteZZ_eq_diagonal, Matrix.mulVec_diagonal, Pi.single_apply]
    by_cases hcb : c = b
    · subst hcb; simp only [↓reduceIte, hb j, ← sq]
      have hsq : ((-1 : ℂ) ^ (c (j + 1)).val) ^ 2 = 1 := by
        generalize c (j + 1) = u; fin_cases u <;> norm_num
      rw [hsq, mul_one]
    · simp [hcb]
  refine ⟨?_, ?_, ?_⟩
  · ext c
    rw [Matrix.mulVec_single_one, Matrix.col_apply, KWExample.spinFlip, Pi.single_apply]
  · ext c
    simp only [KWExample.isingHamiltonian, Complex.ofReal_zero, zero_smul, sub_zero,
      Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.neg_apply, Pi.smul_apply,
      hZZ_single 0 (fun _ ↦ rfl), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, smul_eq_mul]
    ring
  · ext c
    simp only [KWExample.isingHamiltonian, Complex.ofReal_zero, zero_smul, sub_zero,
      Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.neg_apply, Pi.smul_apply,
      hZZ_single (KWExample.flipConfig 0) (fun _ ↦ rfl), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, smul_eq_mul]
    ring

end CyclicTwoPhases

end MPSTensor.MPOSymmetry
