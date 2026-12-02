/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPDO.GaussProjectorCommutationTwo

/-!
# Counterexamples to the wrapped `N = 2` Gauss-projector commutation converses

Proves that `N ≥ 3` is sharp for the commuting-projector equivalences and the unrestricted
phase-regauging `H³` equivalence of FBC25, Proposition `prop:comm_proj` (`arXiv:2502.20257`,
lines 3602--3655) and Seifnashri, Section 3.2 (`arXiv:2308.05151v3`, lines 1745--1960), and
refutes the converse of the wrapped eight-associator sufficiency criterion, by exhibiting three
explicit counterexamples on the wrapped periodic chain of length `N = 2` (leaving the normalized
phase-regauging converse open in general and satisfied on the `Z/2Z` Levin--Gu family):

1. `G = Z/3Z`, `d = 1`: `r(1, 1) = -1` and `1` elsewhere produces `P₁ = P₀` (hence commuting
   projectors at `N = 2`) while its normalized three-cocycle associator `F = δr` satisfies
   `F ≠ 1` and fails to commute for every `N ≥ 3`.
2. `G = Z/4Z`, `d = 1`: `r(2, 1) = -1` and `1` elsewhere produces commuting projectors at `N = 2`
   via conjugator-sum cancellation (`1 - 1 - 1 + 1 = 0` in flux sector `3`) even though the
   term-by-term wrapped eight-associator equality fails at `(0, 3; 0, 3)`, `k₀ = 1`.
3. `G = Z/2Z`, `d = 2` (Levin--Gu signed-permutation fusion family): an anomalous normalized
   three-cocycle (`[F] ≠ 0` in `H³(Z/2Z, ℂˣ)`) whose projectors fail to commute at `N = 2`
   un-regauged and under every normalized phase regauging, yet commute at `N = 2` after the
   unrestricted unitary phase regauging `β(s, 1) = (1 + i) / √2`, `1` elsewhere.

See `docs/paper-gaps/fbc25_gauss_law_commuting_projector_source_audit.tex`.
-/

noncomputable section

open scoped BigOperators Matrix ScalarCohomology

namespace MPOTensor

section WrappedCounterexamples

private theorem commute_all_fin2_iff' {α : Type*} [Mul α] (f : Fin 2 → α) :
    (∀ j j' : Fin 2, Commute (f j) (f j')) ↔ Commute (f 1) (f 0) :=
  ⟨fun h ↦ h 1 0, fun h j j' ↦ by
    fin_cases j <;> fin_cases j'
    exacts [Commute.refl _, h.symm, h, Commute.refl _]⟩

private def scalarFusion {G : Type*} (r : G → G → Circle) (a b : G) :
    Matrix.unitaryGroup (Fin 2 → Fin 1) ℂ :=
  ⟨(r a b : ℂ) • (1 : Matrix (Fin 2 → Fin 1) (Fin 2 → Fin 1) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_one, Matrix.one_mul, Complex.star_def, Complex.mul_conj', Circle.norm_coe]; simp⟩

private theorem scalarFusion_assoc {G : Type*} [Group G] (r : G → G → Circle)
    (hr : ∀ x : G, r x 1 = 1) :
    HasThreeDefectAssociator (scalarFusion r)
      (fun a b c ↦ ((r b c / r (a * b) c * r a (b * c) / r a b : Circle) : ℂ)) := fun a b c ↦ by
  simp only [rightAssociatedFusion_coe, leftAssociatedFusion_coe, scalarFusion,
    leftTwoSiteMatter, rightTwoSiteMatter, ManyBody.placeAlong_smul (X := fun _ ↦ Fin 1),
    ManyBody.placeAlong_one (X := fun _ ↦ Fin 1), hr, Circle.coe_one, one_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  congr 1
  simp only [Circle.coe_mul, Circle.coe_div]
  field_simp [Circle.coe_ne_zero]

private theorem scalarFusion_comparison {G : Type*} (r : G → G → Circle) (a b c e : G) :
    (Matrix.unitaryFactorizationComparison (scalarFusion r) a b c e).1 =
      (((r c e)⁻¹ * r a b : Circle) : ℂ) • (1 : Matrix (Fin 2 → Fin 1) (Fin 2 → Fin 1) ℂ) := by
  change (star (scalarFusion r c e).1) * (scalarFusion r a b).1 = _
  simp only [scalarFusion, star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    smul_smul, Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_mul, mul_comm]

private theorem swapTwoSiteMatter_smul_one (z : ℂ) :
    swapTwoSiteMatter (z • (1 : Matrix (Fin 2 → Fin 1) (Fin 2 → Fin 1) ℂ)) =
      z • (1 : Matrix (Fin 2 → Fin 1) (Fin 2 → Fin 1) ℂ) := by
  ext u' u
  have hu : u' = u := Subsingleton.elim u' u
  subst hu
  simp [swapTwoSiteMatter]

private theorem scalarFusion_isNormalized₃ {G : Type} [Group G] (r : G → G → Circle)
    (hr₁ : ∀ x, r 1 x = 1) (hr₂ : ∀ x, r x 1 = 1) :
    ScalarCohomology.IsNormalized₃
      ((scalarFusion_assoc r hr₂).toCircle Nat.one_pos) :=
  ⟨fun b c ↦ Circle.ext <| by simp [HasThreeDefectAssociator.coe_toCircle, hr₁],
   fun a c ↦ Circle.ext <| by simp [HasThreeDefectAssociator.coe_toCircle, hr₁, hr₂],
   fun a b ↦ Circle.ext <| by simp [HasThreeDefectAssociator.coe_toCircle, hr₂]⟩

private def negOneCircle : Circle := ⟨(-1 : ℂ), mem_sphere_zero_iff_norm.mpr (by simp)⟩

/-- Counterexample 1 (`G = Z/3Z`, `d = 1`): a normalized two-cochain `r` with `r(1, 1) = -1`
and `1` elsewhere produces commuting Gauss projectors at `N = 2` (`P₁ = P₀`), yet its
normalized three-cocycle associator `F = δr` is not pointwise `1` and fails to commute for every
`N ≥ 3`. -/
theorem exists_commute_placedGaussProjector_two_not_associator_eq_one :
    ∃ (R : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) →
          Matrix.unitaryGroup (Fin 2 → Fin 1) ℂ)
      (F : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) →
          Multiplicative (ZMod 3) → ℂ)
      (hF : HasThreeDefectAssociator R F),
      (∀ x, R 1 x = 1 ∧ R x 1 = 1) ∧
      ScalarCohomology.IsNormalized₃ (hF.toCircle Nat.one_pos) ∧
      groupCohomology.IsMulCocycle₃ (hF.toCircle Nat.one_pos) ∧
      (placedGaussProjector 1 (Multiplicative (ZMod 3)) 2 le_rfl 1 R =
        placedGaussProjector 1 (Multiplicative (ZMod 3)) 2 le_rfl 0 R) ∧
      (∀ j j' : Fin 2, Commute
        (placedGaussProjector 1 (Multiplicative (ZMod 3)) 2 le_rfl j R)
        (placedGaussProjector 1 (Multiplicative (ZMod 3)) 2 le_rfl j' R)) ∧
      (¬ ∀ g₁ g₂ g₃, F g₁ g₂ g₃ = 1) ∧
      (∀ (N : ℕ) (hN : 3 ≤ N), ¬ ∀ j j' : Fin N, Commute
        (placedGaussProjector 1 (Multiplicative (ZMod 3)) N (by omega) j R)
        (placedGaussProjector 1 (Multiplicative (ZMod 3)) N (by omega) j' R)) := by
  let g1 : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  let g2 : Multiplicative (ZMod 3) := Multiplicative.ofAdd 2
  let r : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → Circle :=
    fun a b ↦ if a = g1 ∧ b = g1 then negOneCircle else 1
  have hr₁ : ∀ x, r 1 x = 1 := fun x ↦ ite_eq_right fun h ↦ by
    have : (0 : ZMod 3) = 1 := congrArg Multiplicative.toAdd h.1; revert this; decide
  have hr₂ : ∀ x, r x 1 = 1 := fun x ↦ ite_eq_right fun h ↦ by
    have : (0 : ZMod 3) = 1 := congrArg Multiplicative.toAdd h.2; revert this; decide
  have hrsym : ∀ a b, r a b = r b a := fun a b ↦ by simp only [r, and_comm]
  let R := scalarFusion r
  have hF := scalarFusion_assoc r hr₂
  have hnorm := scalarFusion_isNormalized₃ r hr₁ hr₂
  have hcoc : groupCohomology.IsMulCocycle₃ (hF.toCircle Nat.one_pos) :=
    hF.isMulCocycle₃_toCircle Nat.one_pos fun a b ↦ congrArg Subtype.val (hnorm.2.2 a b)
  have hR1 : ∀ x, R 1 x = 1 ∧ R x 1 = 1 := fun x ↦
    ⟨Subtype.ext (by simp [R, scalarFusion, hr₁]), Subtype.ext (by simp [R, scalarFusion, hr₂])⟩
  have hPeq : placedGaussProjector 1 (Multiplicative (ZMod 3)) 2 le_rfl 1 R =
      placedGaussProjector 1 (Multiplicative (ZMod 3)) 2 le_rfl 0 R := by
    let e := gaussLocalCoordinateEquiv 1 (Multiplicative (ZMod 3))
    ext σ τ
    obtain ⟨⟨u', a', b'⟩, rfl⟩ := e.surjective σ
    obtain ⟨⟨u, a, b⟩, rfl⟩ := e.surjective τ
    apply mul_left_cancel₀ (by simp : (Fintype.card (Multiplicative (ZMod 3)) : ℂ) ≠ 0)
    simp only [placedGaussProjector, ManyBody.placeAlong_apply]
    have hsurj (j : Fin 2) : ∀ v : Fin 2,
        (∀ k : Fin 2, ManyBody.ringWindow (le_refl 2) j k ≠ v) →
          e (u', (a', b')) v = e (u, (a, b)) v := fun v hv ↦ by
      fin_cases j <;> fin_cases v
      exacts [absurd rfl (hv 0), absurd rfl (hv 1), absurd rfl (hv 1), absurd rfl (hv 0)]
    rw [ite_eq_left (hsurj 1), ite_eq_left (hsurj 0)]
    have h0 (m : Fin 2 → Fin 1) (x y : Multiplicative (ZMod 3)) :
        (fun k ↦ e (m, (x, y)) (ManyBody.ringWindow (le_refl 2) 0 k)) = e (m, (x, y)) :=
      funext fun k ↦ by fin_cases k <;> rfl
    have h1 (m : Fin 2 → Fin 1) (x y : Multiplicative (ZMod 3)) :
        (fun k ↦ e (m, (x, y)) (ManyBody.ringWindow (le_refl 2) 1 k)) =
          e (m ∘ swapTwoSiteEquiv, (y, x)) :=
      funext fun k ↦ by fin_cases k <;> rfl
    rw [h0, h0, h1, h1, card_mul_gaussWindowProjector_apply, card_mul_gaussWindowProjector_apply,
      mul_comm b' a', mul_comm b a]
    split_ifs
    · rw [scalarFusion_comparison, scalarFusion_comparison, hrsym b' a', hrsym b a]
      simp [Subsingleton.elim (u' ∘ swapTwoSiteEquiv) u',
        Subsingleton.elim (u ∘ swapTwoSiteEquiv) u]
    · rfl
  have hFne : ¬ ∀ a b c, ((r b c / r (a * b) c * r a (b * c) / r a b : Circle) : ℂ) = 1 := by
    intro hall
    have hval := hall g1 g1 g2
    have h12 : g1 * g2 = 1 := by apply Multiplicative.toAdd.injective; decide
    have h11 : g1 * g1 = g2 := by apply Multiplicative.toAdd.injective; decide
    have hne : g2 ≠ g1 := fun h ↦ by
      have : (2 : ZMod 3) = 1 := congrArg Multiplicative.toAdd h; revert this; decide
    have hr12 : r g1 g2 = 1 := ite_eq_right fun h ↦ hne h.2
    have hr22 : r g2 g2 = 1 := ite_eq_right fun h ↦ hne h.1
    have hr11 : r g1 g1 = negOneCircle := ite_eq_left ⟨rfl, rfl⟩
    rw [h12, h11, hr12, hr22, hr₂, hr11] at hval
    simp only [div_one, one_mul] at hval
    rw [one_div, Circle.coe_inv_eq_conj] at hval
    simp [negOneCircle] at hval
    norm_num at hval
  refine ⟨R, _, hF, hR1, hnorm, hcoc, hPeq, ?_, hFne, fun N hN hcomm ↦ ?_⟩
  · rw [commute_all_fin2_iff', hPeq]
  · exact hFne <| (commute_placedGaussProjector_iff_associator_eq_one_of_one_left N hN
      Nat.one_pos hF fun x ↦ (hR1 x).1).mp hcomm

/-- Counterexample 2 (`G = Z/4Z`, `d = 1`): a normalized two-cochain `r` with `r(2, 1) = -1`
and `1` elsewhere yields commuting Gauss projectors at `N = 2` via conjugator-sum cancellation
(`1 - 1 - 1 + 1 = 0` in flux sector `3`), even though the wrapped eight-associator product
equality fails at `(h₀, h₁, g₀, g₁) = (0, 3, 0, 3)`, `k₀ = 1`. -/
theorem exists_commute_placedGaussProjector_two_not_wrapped_associator_ratio :
    ∃ (R : Multiplicative (ZMod 4) → Multiplicative (ZMod 4) →
          Matrix.unitaryGroup (Fin 2 → Fin 1) ℂ)
      (F : Multiplicative (ZMod 4) → Multiplicative (ZMod 4) →
          Multiplicative (ZMod 4) → ℂ)
      (hF : HasThreeDefectAssociator R F),
      (∀ x, R 1 x = 1 ∧ R x 1 = 1) ∧
      ScalarCohomology.IsNormalized₃ (hF.toCircle Nat.one_pos) ∧
      groupCohomology.IsMulCocycle₃ (hF.toCircle Nat.one_pos) ∧
      (∀ j j' : Fin 2, Commute
        (placedGaussProjector 1 (Multiplicative (ZMod 4)) 2 le_rfl j R)
        (placedGaussProjector 1 (Multiplicative (ZMod 4)) 2 le_rfl j' R)) ∧
      (∃ h₀ h₁ g₀ g₁ k₀ : Multiplicative (ZMod 4),
        k₀⁻¹ * (g₀ * g₁) * k₀ = h₁ * h₀ ∧
        let k₁ := k₀⁻¹ * g₀ * g₁
        let l₁ := g₀⁻¹ * k₀ * h₁
        let l₀ := h₀ * h₁ * l₁⁻¹
        F g₀ g₁ k₀ * F k₀ h₁ h₀ * F l₁ l₀ l₁ * F g₁ k₀ h₁ ≠
          F k₀ k₁ k₀ * F g₀ l₁ h₀ * F g₁ g₀ l₁ * F l₁ h₀ h₁) := by
  let a1 : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  let a2 : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
  let a3 : Multiplicative (ZMod 4) := Multiplicative.ofAdd 3
  let r : Multiplicative (ZMod 4) → Multiplicative (ZMod 4) → Circle :=
    fun a b ↦ if a = a2 ∧ b = a1 then negOneCircle else 1
  have hr₁ : ∀ x, r 1 x = 1 := fun x ↦ ite_eq_right fun h ↦ by
    have : (0 : ZMod 4) = 2 := congrArg Multiplicative.toAdd h.1; revert this; decide
  have hr₂ : ∀ x, r x 1 = 1 := fun x ↦ ite_eq_right fun h ↦ by
    have : (0 : ZMod 4) = 1 := congrArg Multiplicative.toAdd h.2; revert this; decide
  have hr_inv : ∀ a b, (r a b)⁻¹ = r a b := fun a b ↦ by
    by_cases h : a = a2 ∧ b = a1
    · simp only [r, h]; apply Circle.ext; rw [Circle.coe_inv_eq_conj]; simp [negOneCircle]
    · simp [r, h]
  have hr_of_ne : ∀ a b, a * b ≠ a3 → r a b = 1 := fun a b hne ↦ ite_eq_right fun ⟨ha, hb⟩ ↦
    hne (by rw [ha, hb]; apply Multiplicative.toAdd.injective; decide)
  let R := scalarFusion r
  have hF := scalarFusion_assoc r hr₂
  have hnorm := scalarFusion_isNormalized₃ r hr₁ hr₂
  have hcoc : groupCohomology.IsMulCocycle₃ (hF.toCircle Nat.one_pos) :=
    hF.isMulCocycle₃_toCircle Nat.one_pos fun a b ↦ congrArg Subtype.val (hnorm.2.2 a b)
  have hR1 : ∀ x, R 1 x = 1 ∧ R x 1 = 1 := fun x ↦
    ⟨Subtype.ext (by simp [R, scalarFusion, hr₁]), Subtype.ext (by simp [R, scalarFusion, hr₂])⟩
  have hcomm : ∀ j j' : Fin 2, Commute
      (placedGaussProjector 1 (Multiplicative (ZMod 4)) 2 le_rfl j R)
      (placedGaussProjector 1 (Multiplicative (ZMod 4)) 2 le_rfl j' R) := by
    rw [commute_all_fin2_iff', commute_placedGaussProjector_two_iff_sectorBlocks]
    intro h₀ h₁ g₀ g₁
    rw [wrappedSectorBlockRightLeft, wrappedSectorBlockLeftRight]
    have hcond1 (k₀ : Multiplicative (ZMod 4)) :
        k₀⁻¹ * (g₀ * g₁) * k₀ = h₁ * h₀ ↔ g₀ * g₁ = h₀ * h₁ := by
      rw [mul_comm h₁ h₀, mul_comm (k₀⁻¹) (g₀ * g₁), mul_assoc, inv_mul_cancel, mul_one]
    have hcond2 (l₁ : Multiplicative (ZMod 4)) :
        l₁ * (h₀ * h₁) * l₁⁻¹ = g₁ * g₀ ↔ g₀ * g₁ = h₀ * h₁ := by
      rw [mul_comm g₁ g₀, mul_comm l₁ (h₀ * h₁), mul_assoc, mul_inv_cancel, mul_one, eq_comm]
    simp_rw [hcond1, hcond2]
    by_cases hp : g₀ * g₁ = h₀ * h₁
    · simp only [hp, ite_true, R, scalarFusion_comparison, swapTwoSiteMatter_smul_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hr_inv, ← Finset.sum_smul]
      congr 1
      by_cases hs : h₀ * h₁ = a3
      · have hcancel : ∀ c : ℂ, (∑ k : Multiplicative (ZMod 4),
            c * ((r (k⁻¹ * a3) k : ℂ) * (r k (k⁻¹ * a3) : ℂ))) = 0 := fun c ↦ by
          rw [← Finset.mul_sum]
          have hsum : (∑ k : Multiplicative (ZMod 4),
              ((r (k⁻¹ * a3) k : ℂ) * (r k (k⁻¹ * a3) : ℂ))) = 0 := by
            have huniv : (Finset.univ : Finset (Multiplicative (ZMod 4))) =
                {1, a1, a2, a3} := by decide
            rw [huniv, Finset.sum_insert (by decide : (1 : Multiplicative (ZMod 4)) ∉ {a1, a2, a3}),
              Finset.sum_insert (by decide : a1 ∉ ({a2, a3} : Finset _)),
              Finset.sum_insert (by decide : a2 ∉ ({a3} : Finset _)), Finset.sum_singleton]
            have hvals : r a3 1 = 1 ∧ r 1 a3 = 1 ∧ r a2 a1 = negOneCircle ∧
                r a1 a2 = 1 ∧ a1⁻¹ * a3 = a2 ∧ a2⁻¹ * a3 = a1 ∧ a3⁻¹ * a3 = 1 := by
              refine ⟨hr₂ _, hr₁ _, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right fun h ↦ ?_,
                ?_, ?_, by group⟩
              · have : (1 : ZMod 4) = 2 := congrArg Multiplicative.toAdd h.1; revert this; decide
              · apply Multiplicative.toAdd.injective; decide
              · apply Multiplicative.toAdd.injective; decide
            rcases hvals with ⟨h1, h2, h3, h4, h5, h6, h7⟩
            simp [h1, h2, h3, h4, h5, h6, h7, negOneCircle]
          rw [hsum, mul_zero]
        have hL : (∑ k₀ : Multiplicative (ZMod 4),
            (((r k₀ (k₀⁻¹ * g₀ * g₁) * r g₀ g₁ : Circle) : ℂ) *
              ((r h₁ h₀ * r (k₀⁻¹ * g₀ * g₁) k₀ : Circle) : ℂ))) = 0 := by
          rw [← hcancel ((r h₁ h₀ : ℂ) * (r g₀ g₁ : ℂ))]
          refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
          rw [mul_assoc k₀⁻¹, hp, hs]; simp only [Circle.coe_mul]; ring
        have hR : (∑ l₁ : Multiplicative (ZMod 4),
            (((r l₁ (h₀ * h₁ * l₁⁻¹) * r g₁ g₀ : Circle) : ℂ) *
              ((r h₀ h₁ * r (h₀ * h₁ * l₁⁻¹) l₁ : Circle) : ℂ))) = 0 := by
          rw [← hcancel ((r h₀ h₁ : ℂ) * (r g₁ g₀ : ℂ))]
          refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
          rw [hs, mul_comm a3 l₁⁻¹]; simp only [Circle.coe_mul]; ring
        rw [hL, hR]
      · have htriv : ∀ x y : Multiplicative (ZMod 4), x * y = h₀ * h₁ → r x y = 1 :=
          fun x y hxy ↦ hr_of_ne x y (hxy ▸ hs)
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [htriv h₁ h₀ (mul_comm _ _),
          htriv (k⁻¹ * g₀ * g₁) k (by rw [← hp]; apply Multiplicative.toAdd.injective; simp; abel),
          htriv k (k⁻¹ * g₀ * g₁) (by rw [← hp]; apply Multiplicative.toAdd.injective; simp; abel),
          htriv g₀ g₁ hp, htriv h₀ h₁ rfl,
          htriv (h₀ * h₁ * k⁻¹) k (by apply Multiplicative.toAdd.injective; simp),
          htriv k (h₀ * h₁ * k⁻¹) (by apply Multiplicative.toAdd.injective; simp),
          htriv g₁ g₀ (by rw [mul_comm, hp])]
    · simp [hp]
  refine ⟨R, _, hF, hR1, hnorm, hcoc, hcomm, 1, a3, 1, a3, a1,
    by rw [one_mul, mul_one, mul_comm a1⁻¹, mul_assoc, inv_mul_cancel, mul_one], ?_⟩
  dsimp only
  have hsimp : a1⁻¹ * 1 * a3 = a2 ∧ (1 : Multiplicative (ZMod 4))⁻¹ * a1 * a3 = 1 ∧
      1 * a3 * (1 : Multiplicative (ZMod 4))⁻¹ = a3 ∧ a1 * a2 = a3 ∧ a2 * a1 = a3 ∧
      a3 * a1 = 1 ∧ a1 * a3 = 1 := by
    refine ⟨?_, ?_, by group, ?_, ?_, ?_, ?_⟩ <;> (apply Multiplicative.toAdd.injective; decide)
  rcases hsimp with ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩
  have h1 : r a2 a1 = negOneCircle := ite_eq_left ⟨rfl, rfl⟩
  have h2 : r a1 a2 = 1 := ite_eq_right fun h ↦ by
    have : (1 : ZMod 4) = 2 := congrArg Multiplicative.toAdd h.1; revert this; decide
  have h3 : r a3 a1 = 1 := hr_of_ne a3 a1 (by rw [hs6]; decide)
  have h4 : r a1 a3 = 1 := hr_of_ne a1 a3 (by rw [hs7]; decide)
  rw [hs1, hs2, hs3]
  simp only [hr₁, hr₂, hs4, hs5, hs6, hs7, h1, h2, h3, h4, one_mul, mul_one,
    div_one, Circle.coe_one]
  change (1 : ℂ) ≠ -1
  norm_num

private def lgSign (b : Bool) (u : Fin 2 → Fin 2) : ℤ :=
  if b then (if u 0 = 1 ∧ u 1 = 0 then -1 else 1)
  else (if u 0 = 0 ∧ u 1 = 1 then -1 else 1)

private def lgMatInt (a b : Bool) : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℤ :=
  if a then fun u' u ↦ if u' 0 = u 0 + 1 ∧ u' 1 = u 1 then lgSign b u else 0
  else 1

private def lgLeftInt (M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℤ) :
    Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℤ :=
  fun u' u ↦ if u' 2 = u 2 then M ![u' 0, u' 1] ![u 0, u 1] else 0

private def lgRightInt (M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℤ) :
    Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℤ :=
  fun u' u ↦ if u' 0 = u 0 then M ![u' 1, u' 2] ![u 1, u 2] else 0

private theorem lgMatInt_orth : ∀ a b : Bool, (lgMatInt a b)ᵀ * lgMatInt a b = 1 := by decide
private theorem lgMatInt_assoc :
    ∀ a b c : Bool, lgRightInt (lgMatInt a (xor b c)) * lgLeftInt (lgMatInt a false) *
      lgRightInt (lgMatInt b c) = (if a && b && c then (-1 : ℤ) else 1) •
        (lgRightInt (lgMatInt (xor a b) c) * lgLeftInt (lgMatInt a b)) := by decide
private theorem lgMatInt_noncomm_entry :
    let R0 := lgMatInt true false
    (Matrix.submatrix R0ᵀ (· ∘ swapTwoSiteEquiv) (· ∘ swapTwoSiteEquiv) * R0ᵀ) ![0, 0] ![1, 1] ≠
      (R0 * Matrix.submatrix R0 (· ∘ swapTwoSiteEquiv) (· ∘ swapTwoSiteEquiv)) ![0, 0] ![1, 1] := by
  decide

private theorem map_intCast_lgLeftInt (M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℤ) :
    (lgLeftInt M).map (Int.castRingHom ℂ) = leftTwoSiteMatter (M.map (Int.castRingHom ℂ)) := by
  ext u' u
  simp only [Matrix.map_apply, lgLeftInt, leftTwoSiteMatter, ManyBody.placeAlong_apply]
  have hout : (∀ v : Fin 3, (∀ k : Fin 2, ManyBody.chainWindow 0 (by omega : 0 + 2 ≤ 3) k ≠ v) →
      u' v = u v) ↔ u' 2 = u 2 :=
    ⟨fun h ↦ h 2 fun k hk ↦ by fin_cases k <;> simp [ManyBody.chainWindow] at hk,
      fun h2 v hv ↦ by fin_cases v; exacts [absurd rfl (hv 0), absurd rfl (hv 1), h2]⟩
  simp_rw [hout]; split_ifs
  · congr 1; congr 1 <;> (ext k; fin_cases k <;> rfl)
  · simp

private theorem map_intCast_lgRightInt (M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℤ) :
    (lgRightInt M).map (Int.castRingHom ℂ) = rightTwoSiteMatter (M.map (Int.castRingHom ℂ)) := by
  ext u' u
  simp only [Matrix.map_apply, lgRightInt, rightTwoSiteMatter, ManyBody.placeAlong_apply]
  have hout : (∀ v : Fin 3, (∀ k : Fin 2, ManyBody.chainWindow 1 (by omega : 1 + 2 ≤ 3) k ≠ v) →
      u' v = u v) ↔ u' 0 = u 0 :=
    ⟨fun h ↦ h 0 fun k hk ↦ by fin_cases k <;> simp [Fin.ext_iff] at hk,
      fun h0 v hv ↦ by fin_cases v; exacts [h0, absurd rfl (hv 0), absurd rfl (hv 1)]⟩
  simp_rw [hout]; split_ifs
  · congr 1; congr 1 <;> (ext k; fin_cases k <;> rfl)
  · simp

private theorem map_intCast_mul {n : Type*} [Fintype n] (A B : Matrix n n ℤ) :
    (A * B).map (Int.castRingHom ℂ) = A.map (Int.castRingHom ℂ) * B.map (Int.castRingHom ℂ) := by
  ext i j; simp [Matrix.mul_apply]
private theorem map_intCast_transpose {n : Type*} (A : Matrix n n ℤ) :
    (Aᵀ).map (Int.castRingHom ℂ) = (A.map (Int.castRingHom ℂ))ᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply]

/-- Counterexample 3 (`G = Z/2Z`, `d = 2`, Levin--Gu): an anomalous normalized three-cocycle
associator (`[F] ≠ 0` in `H³(Z/2Z, ℂˣ)`) whose placed Gauss projectors fail to commute at `N = 2`
un-regauged and under every normalized unitary phase regauging, yet commute at `N = 2` after the
unrestricted unitary phase regauging `β(s, 1) = (1 + i) / √2`, `1` elsewhere. -/
theorem exists_anomalous_phaseRegauge_commute_placedGaussProjector_two :
    ∃ (R : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) →
          Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ)
      (F : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) →
          Multiplicative (ZMod 2) → ℂ)
      (hF : HasThreeDefectAssociator R F),
      (∀ x, R 1 x = 1) ∧
      ScalarCohomology.IsNormalized₃ (hF.toCircle (by omega)) ∧
      groupCohomology.IsMulCocycle₃ (hF.toCircle (by omega)) ∧
      ¬ groupCohomology.IsMulCoboundary₃ (hF.toUnits (by omega)) ∧
      (∀ β : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) → Circle,
        (∀ g, β (1, g) = 1) → (∀ g, β (g, 1) = 1) →
        ¬ ∀ j j' : Fin 2, Commute
          (placedGaussProjector 2 (Multiplicative (ZMod 2)) 2 le_rfl j
            (phaseRegaugeFusion R β))
          (placedGaussProjector 2 (Multiplicative (ZMod 2)) 2 le_rfl j'
            (phaseRegaugeFusion R β))) ∧
      (¬ ∀ j j' : Fin 2, Commute
        (placedGaussProjector 2 (Multiplicative (ZMod 2)) 2 le_rfl j R)
        (placedGaussProjector 2 (Multiplicative (ZMod 2)) 2 le_rfl j' R)) ∧
      (∃ β : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) → Circle,
        ∀ j j' : Fin 2, Commute
          (placedGaussProjector 2 (Multiplicative (ZMod 2)) 2 le_rfl j
            (phaseRegaugeFusion R β))
          (placedGaussProjector 2 (Multiplicative (ZMod 2)) 2 le_rfl j'
            (phaseRegaugeFusion R β))) := by
  let toB : Multiplicative (ZMod 2) → Bool := fun g ↦ Multiplicative.toAdd g == 1
  have htoB_one : toB 1 = false := by decide
  have htoB_mul : ∀ x y : Multiplicative (ZMod 2), toB (x * y) = xor (toB x) (toB y) := by
    intro x y; revert x y; decide
  let R : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) →
      Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ := fun a b ↦
    ⟨(lgMatInt (toB a) (toB b)).map (Int.castRingHom ℂ), by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← map_intCast_transpose,
        ← map_intCast_mul, lgMatInt_orth]
      ext i j; simp [Matrix.one_apply]⟩
  let F : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) →
      Multiplicative (ZMod 2) → ℂ :=
    fun a b c ↦ if toB a && toB b && toB c then -1 else 1
  have hF : HasThreeDefectAssociator R F := fun a b c ↦ by
    have h := congrArg (fun M ↦ M.map (Int.castRingHom ℂ)) (lgMatInt_assoc (toB a) (toB b) (toB c))
    simp only [rightAssociatedFusion_coe, leftAssociatedFusion_coe, R, F, htoB_mul, htoB_one,
      map_intCast_mul, map_intCast_lgLeftInt, map_intCast_lgRightInt] at h ⊢
    rw [h]
    by_cases habc : toB a && toB b && toB c
    · simp only [habc, ite_true, neg_one_smul, ← map_intCast_mul, ← map_intCast_lgLeftInt,
        ← map_intCast_lgRightInt]; ext i j; simp
    · simp only [habc, Bool.false_eq_true, ite_false, one_smul]
      rw [map_intCast_mul, map_intCast_lgLeftInt, map_intCast_lgRightInt]
  have hR1 : ∀ x, R 1 x = 1 := fun x ↦ Subtype.ext <| by
    simp only [R, htoB_one, lgMatInt, Bool.false_eq_true]
    ext i j; simp [Matrix.one_apply]
  have hnorm : ScalarCohomology.IsNormalized₃ (hF.toCircle (by omega)) :=
    ⟨fun b c ↦ Circle.ext (by simp [F, htoB_one]),
     fun a c ↦ Circle.ext (by simp [F, htoB_one]),
     fun a b ↦ Circle.ext (by simp [F, htoB_one])⟩
  have hcoc : groupCohomology.IsMulCocycle₃ (hF.toCircle (by omega)) :=
    hF.isMulCocycle₃_toCircle (by omega) fun a b ↦ congrArg Subtype.val (hnorm.2.2 a b)
  let s : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hs_sq : s * s = 1 := by apply Multiplicative.toAdd.injective; decide
  have htoB_s : toB s = true := by decide
  have hnocob : ¬ groupCohomology.IsMulCoboundary₃ (hF.toUnits (by omega)) := by
    rintro ⟨α, hα⟩
    have h1 : α (1, s) = α (1, 1) := by
      have := hα 1 1 s
      have h1u : hF.toUnits (by omega) (1, 1, s) = 1 := Units.ext (by simp [F, htoB_one])
      change α (1, s) / α (1 * 1, s) * α (1, 1 * s) / α (1, 1) = _ at this
      simp only [h1u, one_mul, div_self'] at this; exact div_eq_one.mp this
    have h2 : α (s, 1) = α (1, 1) := by
      have := hα s 1 1
      have h1u : hF.toUnits (by omega) (s, 1, 1) = 1 := Units.ext (by simp [F, htoB_one])
      change α (1, 1) / α (s * 1, 1) * α (s, 1 * 1) / α (s, 1) = _ at this
      simp only [h1u, mul_one, div_mul_cancel] at this; exact (div_eq_one.mp this).symm
    have h3 := congrArg (fun u : ℂˣ ↦ (u : ℂ)) (hα s s s)
    change ((α (s, s) / α (s * s, s) * α (s, s * s) / α (s, s) : ℂˣ) : ℂ) = F s s s at h3
    rw [hs_sq, h1, h2, div_mul_cancel, div_self', Units.val_one] at h3
    simp [F, htoB_s] at h3
    norm_num at h3
  have hnoncomm_norm : ∀ β : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) → Circle,
      (∀ g, β (1, g) = 1) → (∀ g, β (g, 1) = 1) →
      ¬ ∀ j j' : Fin 2, Commute
        (placedGaussProjector 2 (Multiplicative (ZMod 2)) 2 le_rfl j (phaseRegaugeFusion R β))
        (placedGaussProjector 2 (Multiplicative (ZMod 2)) 2 le_rfl j'
          (phaseRegaugeFusion R β)) := by
    intro β hβ₁ hβ₂ hcomm
    have hblk := (commute_placedGaussProjector_two_iff_sectorBlocks _).mp
      ((commute_all_fin2_iff' _).mp hcomm) 1 s 1 s
    have hent := congrFun₂ hblk ![0, 0] ![1, 1]
    have huniv : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, s} := by decide
    have hRβ1s : phaseRegaugeFusion R β 1 s = 1 := Subtype.ext (by simp [hβ₁, hR1])
    have hRβs1 : phaseRegaugeFusion R β s 1 = R s 1 := Subtype.ext (by simp [hβ₂])
    have hcmp11 : Matrix.unitaryFactorizationComparison (phaseRegaugeFusion R β) s 1 s 1 = 1 := by
      simp [Matrix.unitaryFactorizationComparison]
    have hcmp00 : Matrix.unitaryFactorizationComparison (phaseRegaugeFusion R β) 1 s 1 s = 1 := by
      simp [Matrix.unitaryFactorizationComparison]
    have hcmp01 : (Matrix.unitaryFactorizationComparison (phaseRegaugeFusion R β) 1 s s 1).1 =
        (lgMatInt true false)ᵀ.map (Int.castRingHom ℂ) := by
      rw [Matrix.unitaryFactorizationComparison, Submonoid.coe_mul, hRβ1s, hRβs1]
      change star (R s 1).1 * 1 = _
      rw [Matrix.mul_one, Matrix.star_eq_conjTranspose]
      exact (map_intCast_transpose _).symm
    have hcmp10 : (Matrix.unitaryFactorizationComparison (phaseRegaugeFusion R β) s 1 1 s).1 =
        (lgMatInt true false).map (Int.castRingHom ℂ) := by
      rw [Matrix.unitaryFactorizationComparison, Submonoid.coe_mul, hRβ1s, hRβs1]
      simp [R, htoB_s, htoB_one]
    have hsne : (1 : Multiplicative (ZMod 2)) ≠ s := fun h ↦ by
      have : (0 : ZMod 2) = 1 := congrArg Multiplicative.toAdd h; revert this; decide
    have hsinv : s⁻¹ = s := by rw [inv_eq_iff_mul_eq_one, hs_sq]
    simp only [wrappedSectorBlockRightLeft, wrappedSectorBlockLeftRight, huniv,
      Finset.sum_insert (Finset.notMem_singleton.mpr hsne), Finset.sum_singleton,
      inv_one, one_mul, mul_one, hsinv, hs_sq, ite_true,
      hcmp11, hcmp00, hcmp01, hcmp10, Submonoid.coe_one, Matrix.add_apply] at hent
    have hcancel : (swapTwoSiteMatter ((lgMatInt true false)ᵀ.map (Int.castRingHom ℂ)) *
          (lgMatInt true false)ᵀ.map (Int.castRingHom ℂ)) ![0, 0] ![1, 1] =
        ((lgMatInt true false).map (Int.castRingHom ℂ) *
          swapTwoSiteMatter ((lgMatInt true false).map (Int.castRingHom ℂ))) ![0, 0] ![1, 1] := by
      simp only [swapTwoSiteMatter, Matrix.submatrix_apply] at hent ⊢
      linear_combination hent
    have hmap_sub (M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℤ) :
        swapTwoSiteMatter (M.map (Int.castRingHom ℂ)) =
          (Matrix.submatrix M (· ∘ swapTwoSiteEquiv) (· ∘ swapTwoSiteEquiv)).map
            (Int.castRingHom ℂ) := rfl
    rw [hmap_sub, hmap_sub, ← map_intCast_mul, ← map_intCast_mul, Matrix.map_apply,
      Matrix.map_apply] at hcancel
    exact lgMatInt_noncomm_entry (Int.cast_injective hcancel)
  have hnoncomm_raw : ¬ ∀ j j' : Fin 2, Commute
      (placedGaussProjector 2 (Multiplicative (ZMod 2)) 2 le_rfl j R)
      (placedGaussProjector 2 (Multiplicative (ZMod 2)) 2 le_rfl j' R) := by
    intro h
    refine hnoncomm_norm (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
    have heq : phaseRegaugeFusion R (fun _ ↦ (1 : Circle)) = R := by
      funext a b; exact Subtype.ext (by simp)
    rwa [heq]
  let w : Circle := ⟨((1 + Complex.I) / Real.sqrt 2 : ℂ), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    have h1 : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
      rw [Complex.norm_def, Complex.normSq_apply]; norm_num
    rw [h1, div_self (by positivity)]⟩
  have hw2 : (w : ℂ) ^ 2 = Complex.I := by
    change (((1 + Complex.I) / Real.sqrt 2 : ℂ) ^ 2) = Complex.I
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      norm_cast; exact Real.sq_sqrt (by norm_num)
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp [hne]; rw [hsq]; ring_nf; simp [Complex.I_sq]
  let β : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) → Circle :=
    fun p ↦ if p = (s, 1) then w else 1
  have hreg_comm : ∀ j j' : Fin 2, Commute
      (placedGaussProjector 2 (Multiplicative (ZMod 2)) 2 le_rfl j (phaseRegaugeFusion R β))
      (placedGaussProjector 2 (Multiplicative (ZMod 2)) 2 le_rfl j' (phaseRegaugeFusion R β)) := by
    refine commute_placedGaussProjector_two_of_wrapped_associator_ratio
      (by omega) (hF.phaseRegauge β) fun h₀ h₁ g₀ g₁ k₀ hk ↦ ?_
    let F' (a b c : Multiplicative (ZMod 2)) : ℂ :=
      if a = s ∧ b = s then (if c = s then -Complex.I else Complex.I) else 1
    have hcases : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = s := by
      intro x; revert x; decide
    have hF'_eq : ∀ a b c : Multiplicative (ZMod 2),
        (((β (b, c) / β (a * b, c) * β (a, b * c) / β (a, b)) * β (a, 1) : Circle) : ℂ) *
          F a b c = F' a b c := by
      intro a b c
      rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
        rcases hcases c with rfl | rfl
      all_goals
        simp only [β, F, F', hs_sq, one_mul, mul_one, htoB_one, htoB_s,
          Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_true, ite_false,
          Circle.coe_mul, Circle.coe_div, Circle.coe_one, Prod.mk.injEq, and_true,
          and_false, show (1 : Multiplicative (ZMod 2)) ≠ s from by decide,
          show s ≠ (1 : Multiplicative (ZMod 2)) from by decide]
        first
        | (norm_num; done)
        | (field_simp [Circle.coe_ne_zero]; simp [hw2])
    dsimp only
    simp_rw [hF'_eq]
    have hsinv : s⁻¹ = s := by rw [inv_eq_iff_mul_eq_one, hs_sq]
    rcases hcases h₀ with rfl | rfl <;> rcases hcases h₁ with rfl | rfl <;>
      rcases hcases g₀ with rfl | rfl <;> rcases hcases g₁ with rfl | rfl <;>
      rcases hcases k₀ with rfl | rfl
    all_goals
      simp only [F', hs_sq, hsinv, inv_one, one_mul, mul_one,
        show (1 : Multiplicative (ZMod 2)) ≠ s from by decide,
        show s ≠ (1 : Multiplicative (ZMod 2)) from by decide,
        and_self, and_false, false_and, ite_true, ite_false] at hk ⊢
    all_goals ring_nf; simp [Complex.I_sq]
  exact ⟨R, F, hF, hR1, hnorm, hcoc, hnocob, hnoncomm_norm, hnoncomm_raw, β, hreg_comm⟩

end WrappedCounterexamples

end MPOTensor
