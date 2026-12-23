/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPDO.GaussProjectorCommutationTwo

/-!
# Counterexamples to the wrapped `N = 2` Gauss-projector commutation converses

Proves that `N ≥ 3` is sharp for all commuting-projector equivalences and both the unrestricted and
normalized phase-regauging `H³` equivalences of FBC25, Proposition `prop:comm_proj`
(`arXiv:2502.20257`, lines 3602--3655) and Seifnashri, Section 3.2 (`arXiv:2308.05151v3`,
lines 1745--1960), and refutes the converse of the wrapped eight-associator sufficiency criterion,
by exhibiting four explicit counterexamples on the wrapped periodic chain of length `N = 2`:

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
4. `G = Z/2Z × Z/2Z`, `d = 2` (strictly minimal in both `|G|` and `d` by the positive converses in
   `GaussProjectorCommutationTwo.lean`): lifting the Levin--Gu family along the first projection
   yields an anomalous normalized three-cocycle whose projectors fail to commute un-regauged at
   `N = 2`, yet commute at `N = 2` (while failing for every `N ≥ 3`) after the normalized unitary
   phase regauging `β(a, b) = -1` iff `a.1 = s ∧ b = (1, s)` (`1` elsewhere); consequently, the
   regauged family itself is an anomalous normalized three-cocycle family commuting directly at
   `N = 2` without regauging.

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
    (Matrix.unitaryFactorizationComparison (scalarFusion r) a b c e).val =
      (((r c e)⁻¹ * r a b : Circle) : ℂ) • (1 : Matrix (Fin 2 → Fin 1) (Fin 2 → Fin 1) ℂ) := by
  change (star (scalarFusion r c e).val) * (scalarFusion r a b).val = _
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
        (lgRightInt (lgMatInt (xor a b) c) * lgLeftInt (lgMatInt a b)) := by decide +kernel
private theorem lgMatInt_noncomm_entry :
    let R0 := lgMatInt true false
    (Matrix.submatrix R0ᵀ (· ∘ swapTwoSiteEquiv) (· ∘ swapTwoSiteEquiv) * R0ᵀ) ![0, 0] ![1, 1] ≠
      (R0 * Matrix.submatrix R0 (· ∘ swapTwoSiteEquiv) (· ∘ swapTwoSiteEquiv)) ![0, 0] ![1, 1] := by
  decide

private theorem lgSwapSS_symm_inv :
    let W := lgMatInt true true *
      Matrix.submatrix (lgMatInt true true)ᵀ (· ∘ swapTwoSiteEquiv) (· ∘ swapTwoSiteEquiv)
    Wᵀ = W ∧ W * W = 1 := by decide +kernel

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

private def lgToBool (g : Multiplicative (ZMod 2)) : Bool := Multiplicative.toAdd g == 1

private def lgUnitary (a b : Multiplicative (ZMod 2)) :
    Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ :=
  ⟨(lgMatInt (lgToBool a) (lgToBool b)).map (Int.castRingHom ℂ), by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← map_intCast_transpose,
      ← map_intCast_mul, lgMatInt_orth]
    ext i j; simp [Matrix.one_apply]⟩

private def lgAssocVal (a b c : Multiplicative (ZMod 2)) : ℂ :=
  if lgToBool a && lgToBool b && lgToBool c then -1 else 1

private theorem lgToBool_one : lgToBool 1 = false := by decide
private theorem lgToBool_mul (x y : Multiplicative (ZMod 2)) :
    lgToBool (x * y) = xor (lgToBool x) (lgToBool y) := by revert x y; decide

private theorem lgUnitary_assoc : HasThreeDefectAssociator lgUnitary lgAssocVal := fun a b c ↦ by
  have h := congrArg (fun M ↦ M.map (Int.castRingHom ℂ))
    (lgMatInt_assoc (lgToBool a) (lgToBool b) (lgToBool c))
  simp only [rightAssociatedFusion_coe, leftAssociatedFusion_coe, lgUnitary, lgAssocVal,
    lgToBool_mul, lgToBool_one, map_intCast_mul, map_intCast_lgLeftInt, map_intCast_lgRightInt]
    at h ⊢
  rw [h]
  by_cases habc : lgToBool a && lgToBool b && lgToBool c
  · simp only [habc, ite_true, neg_one_smul, ← map_intCast_mul, ← map_intCast_lgLeftInt,
      ← map_intCast_lgRightInt]; ext i j; simp
  · simp only [habc, Bool.false_eq_true, ite_false, one_smul]
    rw [map_intCast_mul, map_intCast_lgLeftInt, map_intCast_lgRightInt]

private theorem lgUnitary_one_left (x : Multiplicative (ZMod 2)) : lgUnitary 1 x = 1 :=
  Subtype.ext <| by
    simp only [lgUnitary, lgToBool_one, lgMatInt, Bool.false_eq_true]
    ext i j; simp [Matrix.one_apply]

private theorem lgAssocVal_not_isMulCoboundary₃ :
    ¬ groupCohomology.IsMulCoboundary₃ (lgUnitary_assoc.toUnits (by omega)) := by
  let s : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hs_sq : s * s = 1 := by apply Multiplicative.toAdd.injective; decide
  rintro ⟨α, hα⟩
  have h1 : α (1, s) = α (1, 1) := by
    have := hα 1 1 s
    have h1u : lgUnitary_assoc.toUnits (by omega) (1, 1, s) = 1 :=
      Units.ext (by simp [lgAssocVal, lgToBool_one])
    change α (1, s) / α (1 * 1, s) * α (1, 1 * s) / α (1, 1) = _ at this
    simp only [h1u, one_mul, div_self'] at this; exact div_eq_one.mp this
  have h2 : α (s, 1) = α (1, 1) := by
    have := hα s 1 1
    have h1u : lgUnitary_assoc.toUnits (by omega) (s, 1, 1) = 1 :=
      Units.ext (by simp [lgAssocVal, lgToBool_one])
    change α (1, 1) / α (s * 1, 1) * α (s, 1 * 1) / α (s, 1) = _ at this
    simp only [h1u, mul_one, div_mul_cancel] at this; exact (div_eq_one.mp this).symm
  have h3 := congrArg (fun u : ℂˣ ↦ (u : ℂ)) (hα s s s)
  change ((α (s, s) / α (s * s, s) * α (s, s * s) / α (s, s) : ℂˣ) : ℂ) = lgAssocVal s s s at h3
  rw [hs_sq, h1, h2, div_mul_cancel, div_self', Units.val_one] at h3
  simp [lgAssocVal, show lgToBool s = true from by decide] at h3
  norm_num at h3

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
  let R := lgUnitary; let F := lgAssocVal
  have hF : HasThreeDefectAssociator R F := lgUnitary_assoc
  have hR1 : ∀ x, R 1 x = 1 := lgUnitary_one_left
  have hnorm : ScalarCohomology.IsNormalized₃ (hF.toCircle (by omega)) :=
    ⟨fun b c ↦ Circle.ext (by simp [F, lgAssocVal, lgToBool_one]),
     fun a c ↦ Circle.ext (by simp [F, lgAssocVal, lgToBool_one]),
     fun a b ↦ Circle.ext (by simp [F, lgAssocVal, lgToBool_one])⟩
  have hcoc : groupCohomology.IsMulCocycle₃ (hF.toCircle (by omega)) :=
    hF.isMulCocycle₃_toCircle (by omega) fun a b ↦ congrArg Subtype.val (hnorm.2.2 a b)
  let s : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hs_sq : s * s = 1 := by apply Multiplicative.toAdd.injective; decide
  have htoB_s : lgToBool s = true := by decide
  have hnocob : ¬ groupCohomology.IsMulCoboundary₃ (hF.toUnits (by omega)) :=
    lgAssocVal_not_isMulCoboundary₃
  have hnoncomm_norm : ∀ β : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) → Circle,
      (∀ g, β (1, g) = 1) → (∀ g, β (g, 1) = 1) →
      ¬ ∀ j j' : Fin 2, Commute
        (placedGaussProjector 2 (Multiplicative (ZMod 2)) 2 le_rfl j (phaseRegaugeFusion R β))
        (placedGaussProjector 2 (Multiplicative (ZMod 2)) 2 le_rfl j'
          (phaseRegaugeFusion R β)) := by
    intro β hβ₁ hβ₂ hcomm
    exact hnocob <| isMulCoboundary₃_of_exists_normalized_phaseRegauge_commute_two_zmodTwo
      (by omega) hF hnorm ⟨β, hβ₁, hβ₂, hcomm 0 1⟩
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
        simp only [β, F, lgAssocVal, F', hs_sq, one_mul, mul_one, lgToBool_one, htoB_s,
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

/-- The phase-regauged commutation at `N = 2` behind Counterexample 4: lifting the Levin--Gu
family along the first projection and regauging by `β(a, b) = -1` iff `a.1 = s ∧ b = (1, s)`
(`1` elsewhere) makes the two placed Gauss projectors commute. -/
private theorem lgLift_commute_placedGaussProjector_two_phaseRegauge :
    let s : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    let G := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
    let R : G → G → Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ := fun a b ↦ lgUnitary a.1 b.1
    let β : G × G → Circle := fun p ↦ if p.1.1 = s ∧ p.2 = (1, s) then negOneCircle else 1
    ∀ j j' : Fin 2, Commute
      (placedGaussProjector 2 G 2 le_rfl j (phaseRegaugeFusion R β))
      (placedGaussProjector 2 G 2 le_rfl j' (phaseRegaugeFusion R β)) := by
  intro s G R β
  have hs_sq : s * s = 1 := by apply Multiplicative.toAdd.injective; decide
  have hsinv : s⁻¹ = s := by rw [inv_eq_iff_mul_eq_one, hs_sq]
  have hsne : (1 : Multiplicative (ZMod 2)) ≠ s := by decide
  have hGinv (a b : Multiplicative (ZMod 2)) : ((a, b) : G)⁻¹ = (a⁻¹, b⁻¹) := rfl
  have hGmul (a b c d : Multiplicative (ZMod 2)) : ((a, b) : G) * (c, d) = (a * c, b * d) := rfl
  have hGeq (a b c d : Multiplicative (ZMod 2)) : ((a, b) : G) = (c, d) ↔ a = c ∧ b = d :=
    ⟨fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have hZ2 : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = s := fun x ↦ by
    dsimp only [s]; revert x; decide
  have hsum4 (f : G → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
      (∑ x : G, f x) = f (1, 1) + (f (1, s) + (f (s, 1) + f (s, s))) := by
    have huniv : (Finset.univ : Finset G) = {(1, 1), (1, s), (s, 1), (s, s)} := by decide
    rw [huniv,
      Finset.sum_insert (by decide : ((1, 1) : G) ∉ ({(1, s), (s, 1), (s, s)} : Finset G)),
      Finset.sum_insert (by decide : ((1, s) : G) ∉ ({(s, 1), (s, s)} : Finset G)),
      Finset.sum_insert (by decide : ((s, 1) : G) ∉ ({(s, s)} : Finset G)), Finset.sum_singleton]
  let R' := phaseRegaugeFusion R β
  let W (a b : G) : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
    (R' a b).val * star (swapTwoSiteMatter (R' b a).val)
  let W₀ (a b : Multiplicative (ZMod 2)) : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
    (lgUnitary a b).val * star (swapTwoSiteMatter (lgUnitary b a).val)
  have hβ_star (p : G × G) : star (β p : ℂ) = (β p : ℂ) := by
    by_cases h : p.1.1 = s ∧ p.2 = (1, s) <;> simp [β, h, negOneCircle]
  have hW_eq (a b : G) : W a b = ((β (a, b) : ℂ) * (β (b, a) : ℂ)) • W₀ a.1 b.1 := by
    have hsmul (c : ℂ) (M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
        swapTwoSiteMatter (c • M) = c • swapTwoSiteMatter M := rfl
    simp only [W, W₀, R', phaseRegaugeFusion_coe, R, hsmul, star_smul, hβ_star,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (β (b, a) : ℂ)]
  have hW0_11 : W₀ 1 1 = 1 := by
    simp [W₀, lgUnitary_one_left, swapTwoSiteMatter_one]
  have hW0_ss : star (W₀ s s) = W₀ s s ∧ W₀ s s * W₀ s s = 1 := by
    have hss : W₀ s s = (lgMatInt true true * Matrix.submatrix (lgMatInt true true)ᵀ
        (· ∘ swapTwoSiteEquiv) (· ∘ swapTwoSiteEquiv)).map (Int.castRingHom ℂ) := by
      simp only [W₀, lgUnitary, show lgToBool s = true from by decide, map_intCast_mul]
      congr 1
      ext i j
      simp [swapTwoSiteMatter, Matrix.submatrix_apply, Matrix.map_apply]
    refine ⟨?_, ?_⟩
    · rw [hss, Matrix.star_eq_conjTranspose, ← map_intCast_transpose, lgSwapSS_symm_inv.1]
    · rw [hss, ← map_intCast_mul, lgSwapSS_symm_inv.2]; ext i j; simp [Matrix.one_apply]
  have hW_RL (h₀ h₁ g₀ g₁ k₀ k₁ : G) :
      (R' h₀ h₁).val *
        (swapTwoSiteMatter (Matrix.unitaryFactorizationComparison R' k₁ k₀ h₁ h₀).val *
          (Matrix.unitaryFactorizationComparison R' g₀ g₁ k₀ k₁).val) *
        star (swapTwoSiteMatter (R' g₁ g₀).val) = W h₀ h₁ * star (W k₀ k₁) * W g₀ g₁ := by
    simp only [W, Matrix.unitaryFactorizationComparison_coe, swapTwoSiteMatter_mul,
      swapTwoSiteMatter_star, star_mul, star_star, Matrix.mul_assoc]
  have hW_LR (h₀ h₁ g₀ g₁ l₀ l₁ : G) :
      (R' h₀ h₁).val * ((Matrix.unitaryFactorizationComparison R' l₀ l₁ h₀ h₁).val *
        swapTwoSiteMatter (Matrix.unitaryFactorizationComparison R' g₁ g₀ l₁ l₀).val) *
        star (swapTwoSiteMatter (R' g₁ g₀).val) = W l₀ l₁ := by
    simp only [W, Matrix.unitaryFactorizationComparison_coe, swapTwoSiteMatter_mul,
      swapTwoSiteMatter_star, ← Matrix.mul_assoc,
      Matrix.mem_unitaryGroup_iff.mp (R' h₀ h₁).property, Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp
      (swapTwoSiteMatter_mem_unitaryGroup (R' g₁ g₀).property), Matrix.mul_one]
  rw [commute_all_fin2_iff', commute_placedGaussProjector_two_iff_sectorBlocks]
  intro h₀ h₁ g₀ g₁
  have hcond1 (k₀ : G) : k₀⁻¹ * (g₀ * g₁) * k₀ = h₁ * h₀ ↔ g₀ * g₁ = h₀ * h₁ := by
    rw [mul_comm h₁ h₀, mul_comm k₀⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  have hcond2 (l₁ : G) : l₁ * (h₀ * h₁) * l₁⁻¹ = g₁ * g₀ ↔ g₀ * g₁ = h₀ * h₁ := by
    rw [mul_comm g₁ g₀, mul_comm l₁, mul_assoc, mul_inv_cancel, mul_one, eq_comm]
  rw [wrappedSectorBlockRightLeft, wrappedSectorBlockLeftRight]
  simp_rw [hcond1, hcond2]
  by_cases hp : g₀ * g₁ = h₀ * h₁
  · simp only [hp, ite_true]
    suffices h : (R' h₀ h₁).val *
          (∑ k₀ : G, swapTwoSiteMatter (Matrix.unitaryFactorizationComparison R'
            (k₀⁻¹ * g₀ * g₁) k₀ h₁ h₀).val *
            (Matrix.unitaryFactorizationComparison R' g₀ g₁ k₀ (k₀⁻¹ * g₀ * g₁)).val) *
          star (swapTwoSiteMatter (R' g₁ g₀).val) =
        (R' h₀ h₁).val *
          (∑ l₁ : G, (Matrix.unitaryFactorizationComparison R' (h₀ * h₁ * l₁⁻¹) l₁ h₀ h₁).val *
            swapTwoSiteMatter (Matrix.unitaryFactorizationComparison R' g₁ g₀ l₁
              (h₀ * h₁ * l₁⁻¹)).val) *
          star (swapTwoSiteMatter (R' g₁ g₀).val) by
      have h1 := congrArg (fun M ↦ star (R' h₀ h₁).val * M * swapTwoSiteMatter (R' g₁ g₀).val) h
      simp only [← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp (R' h₀ h₁).property,
        Matrix.one_mul] at h1
      simpa only [Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp
        (swapTwoSiteMatter_mem_unitaryGroup (R' g₁ g₀).property), Matrix.mul_one] using h1
    simp only [Matrix.mul_sum, Matrix.sum_mul, hW_RL, hW_LR]
    set c : G := h₀ * h₁
    have hmul_c (k : G) : k⁻¹ * g₀ * g₁ = k⁻¹ * c := by rw [mul_assoc, hp]
    simp_rw [hmul_c]
    have hreidx : (∑ l₁ : G, W (c * l₁⁻¹) l₁) = ∑ k₀ : G, W k₀ (k₀⁻¹ * c) :=
      Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft c)) _ _ fun l₁ ↦ by
        dsimp; simp only [Equiv.inv_apply]; congr 1; group
    rw [hreidx, ← Matrix.sum_mul, ← Matrix.mul_sum, ← star_sum]
    have hGcases : ∀ z : G, z = (1, 1) ∨ z = (1, s) ∨ z = (s, 1) ∨ z = (s, s) := fun z ↦ by
      dsimp only [s]; revert z; decide
    have hS_triv (hc : c.1 = 1) : (∑ k₀ : G, W k₀ (k₀⁻¹ * c)) = (2 : ℂ) • (1 + W₀ s s) ∧
        (∀ a b : G, a * b = c → W a b = 1 ∨ W a b = W₀ s s) := by
      have hβ_one (a b : G) (hab : a * b = c) : β (a, b) = 1 := ite_eq_right fun ⟨ha, hb⟩ ↦ by
        dsimp only at ha hb
        have hprod : a.1 * b.1 = 1 := (congrArg Prod.fst hab).trans hc
        rw [ha, hb] at hprod; simp [hsne.symm] at hprod
      have hW_val (a b : G) (hab : a * b = c) : W a b = 1 ∨ W a b = W₀ s s := by
        rw [hW_eq, hβ_one a b hab, hβ_one b a (mul_comm b a ▸ hab), Circle.coe_one, one_mul,
          one_smul]
        have hprod : a.1 * b.1 = 1 := (congrArg Prod.fst hab).trans hc
        rcases hZ2 a.1 with ha | ha
        · left; rw [ha, one_mul] at hprod; rw [ha, hprod, hW0_11]
        · right; rw [ha] at hprod
          have hb : b.1 = s := by
            rw [← mul_one b.1, ← hs_sq, mul_comm s s, ← mul_assoc, mul_comm b.1 s, hprod, one_mul]
          rw [ha, hb]
      refine ⟨?_, hW_val⟩
      have h1s : c = (1, 1) ∨ c = (1, s) := by
        rcases hGcases c with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · rw [h] at hc; exact absurd hc hsne.symm
        · rw [h] at hc; exact absurd hc hsne.symm
      rcases h1s with h | h <;>
        · rw [hsum4, h]
          simp only [hW_eq, hGinv, hGmul, hGeq, inv_one, one_mul, mul_one, hsinv, hs_sq, β, hsne,
            hsne.symm, and_false, false_and, ite_false, Circle.coe_one, one_smul, hW0_11]
          rw [smul_add, two_smul, two_smul]; abel
    rcases hZ2 c.1 with hc1 | hcs
    · obtain ⟨hS, hWval⟩ := hS_triv hc1
      rw [hS, star_smul, star_add, star_one, hW0_ss.1, show star (2 : ℂ) = 2 by simp]
      have hmulL : ∀ M ∈ ({1, W₀ s s} : Set _), M * (1 + W₀ s s) = 1 + W₀ s s := by
        rintro M (rfl | rfl)
        · exact Matrix.one_mul _
        · rw [Matrix.mul_add, Matrix.mul_one, hW0_ss.2, add_comm]
      have hmulR : ∀ M ∈ ({1, W₀ s s} : Set _), (1 + W₀ s s) * M = 1 + W₀ s s := by
        rintro M (rfl | rfl)
        · exact Matrix.mul_one _
        · rw [Matrix.add_mul, Matrix.one_mul, hW0_ss.2, add_comm]
      rw [Matrix.mul_smul, Matrix.smul_mul, hmulL _ (hWval h₀ h₁ rfl),
        hmulR _ (hWval g₀ g₁ hp)]
    · have hS0 : (∑ k₀ : G, W k₀ (k₀⁻¹ * c)) = 0 := by
        have hs1 : c = (s, 1) ∨ c = (s, s) := by
          rcases hGcases c with h | h | h | h
          · rw [h] at hcs; exact absurd hcs hsne
          · rw [h] at hcs; exact absurd hcs hsne
          · exact Or.inl h
          · exact Or.inr h
        have hneg1 : (negOneCircle : ℂ) = -1 := rfl
        rcases hs1 with h | h <;>
          · rw [hsum4, h]
            simp only [hW_eq, hGinv, hGmul, hGeq, inv_one, one_mul, mul_one, hsinv, hs_sq, β,
              hsne, hsne.symm, and_self, and_true, and_false, ite_true, ite_false, hneg1,
              Circle.coe_one, mul_neg, one_smul, neg_one_smul]
            abel
      rw [hS0, star_zero, Matrix.mul_zero, Matrix.zero_mul]
  · simp [hp]

/-- Counterexample 4 (`G = Z/2Z × Z/2Z`, `d = 2`, strictly minimal in both `|G|` and `d`): lifting
the Levin--Gu family along the first projection produces an anomalous normalized three-cocycle
associator (`[F] ≠ 0` in `H³(Z/2Z × Z/2Z, ℂˣ)`) whose placed Gauss projectors fail to commute at
`N = 2` un-regauged, yet commute at `N = 2` (while failing for every `N ≥ 3`) after the normalized
unitary phase regauging `β(a, b) = -1` iff `a.1 = s ∧ b = (1, s)` (`1` elsewhere). -/
theorem exists_anomalous_normalized_phaseRegauge_commute_placedGaussProjector_two :
    ∃ (R : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →
          (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →
          Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ)
      (F : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →
          (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →
          (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) → ℂ)
      (hF : HasThreeDefectAssociator R F),
      (∀ x, R 1 x = 1) ∧
      ScalarCohomology.IsNormalized₃ (hF.toCircle (by omega)) ∧
      groupCohomology.IsMulCocycle₃ (hF.toCircle (by omega)) ∧
      ¬ groupCohomology.IsMulCoboundary₃ (hF.toUnits (by omega)) ∧
      (¬ ∀ j j' : Fin 2, Commute
        (placedGaussProjector 2 (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2 le_rfl j R)
        (placedGaussProjector 2 (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
          2 le_rfl j' R)) ∧
      (∃ β : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ×
          (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) → Circle,
        (∀ g, β (1, g) = 1) ∧ (∀ g, β (g, 1) = 1) ∧
        (∀ j j' : Fin 2, Commute
          (placedGaussProjector 2 (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2 le_rfl j
            (phaseRegaugeFusion R β))
          (placedGaussProjector 2 (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2 le_rfl j'
            (phaseRegaugeFusion R β))) ∧
        (∀ (N : ℕ) (hN : 3 ≤ N), ¬ ∀ j j' : Fin N, Commute
          (placedGaussProjector 2 (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) N
            (by omega) j (phaseRegaugeFusion R β))
          (placedGaussProjector 2 (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) N
            (by omega) j' (phaseRegaugeFusion R β)))) := by
  let s : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hs_sq : s * s = 1 := by apply Multiplicative.toAdd.injective; decide
  have hsinv : s⁻¹ = s := by rw [inv_eq_iff_mul_eq_one, hs_sq]
  have hsne : (1 : Multiplicative (ZMod 2)) ≠ s := by decide
  let G := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  let R : G → G → Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ := fun a b ↦ lgUnitary a.1 b.1
  let F : G → G → G → ℂ := fun a b c ↦ lgAssocVal a.1 b.1 c.1
  have hF : HasThreeDefectAssociator R F := fun a b c ↦ lgUnitary_assoc a.1 b.1 c.1
  have hR1 : ∀ x : G, R 1 x = 1 := fun x ↦ lgUnitary_one_left x.1
  have hnorm : ScalarCohomology.IsNormalized₃ (hF.toCircle (by omega)) :=
    ⟨fun b c ↦ Circle.ext (by simp [F, lgAssocVal, lgToBool_one]),
     fun a c ↦ Circle.ext (by simp [F, lgAssocVal, lgToBool_one]),
     fun a b ↦ Circle.ext (by simp [F, lgAssocVal, lgToBool_one])⟩
  have hcoc : groupCohomology.IsMulCocycle₃ (hF.toCircle (by omega)) :=
    hF.isMulCocycle₃_toCircle (by omega) fun a b ↦ congrArg Subtype.val (hnorm.2.2 a b)
  have hGinv (a b : Multiplicative (ZMod 2)) : ((a, b) : G)⁻¹ = (a⁻¹, b⁻¹) := rfl
  have hGmul (a b c d : Multiplicative (ZMod 2)) : ((a, b) : G) * (c, d) = (a * c, b * d) := rfl
  have hnocob : ¬ groupCohomology.IsMulCoboundary₃ (hF.toUnits (by omega)) := by
    rintro ⟨α, hα⟩
    refine lgAssocVal_not_isMulCoboundary₃ ⟨fun p ↦ α ((p.1, 1), (p.2, 1)), fun a b c ↦ ?_⟩
    have h := hα (a, 1) (b, 1) (c, 1)
    change α ((b, 1), (c, 1)) / α ((a, 1) * (b, 1), (c, 1)) *
      α ((a, 1), (b, 1) * (c, 1)) / α ((a, 1), (b, 1)) = _ at h
    simp only [hGmul, one_mul] at h
    exact h.trans (Units.ext rfl)
  have hsum4 (f : G → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
      (∑ x : G, f x) = f (1, 1) + (f (1, s) + (f (s, 1) + f (s, s))) := by
    have huniv : (Finset.univ : Finset G) = {(1, 1), (1, s), (s, 1), (s, s)} := by decide
    rw [huniv,
      Finset.sum_insert (by decide : ((1, 1) : G) ∉ ({(1, s), (s, 1), (s, s)} : Finset G)),
      Finset.sum_insert (by decide : ((1, s) : G) ∉ ({(s, 1), (s, s)} : Finset G)),
      Finset.sum_insert (by decide : ((s, 1) : G) ∉ ({(s, s)} : Finset G)), Finset.sum_singleton]
  have hnoncomm_raw : ¬ ∀ j j' : Fin 2, Commute
      (placedGaussProjector 2 G 2 le_rfl j R) (placedGaussProjector 2 G 2 le_rfl j' R) := by
    intro hcomm
    have hblk := (commute_placedGaussProjector_two_iff_sectorBlocks R).mp
      ((commute_all_fin2_iff' fun j ↦ placedGaussProjector 2 G 2 le_rfl j R).mp hcomm)
      (1, 1) (s, 1) (1, 1) (s, 1)
    have hcmp (a b c d : G) : Matrix.unitaryFactorizationComparison R a b c d =
        Matrix.unitaryFactorizationComparison lgUnitary a.1 b.1 c.1 d.1 := rfl
    have hcmp01 : (Matrix.unitaryFactorizationComparison lgUnitary 1 s s 1).val =
        (lgMatInt true false)ᵀ.map (Int.castRingHom ℂ) := by
      rw [Matrix.unitaryFactorizationComparison_coe, lgUnitary_one_left, Submonoid.coe_one,
        Matrix.mul_one, Matrix.star_eq_conjTranspose]
      exact (map_intCast_transpose _).symm
    have hcmp10 : (Matrix.unitaryFactorizationComparison lgUnitary s 1 1 s).val =
        (lgMatInt true false).map (Int.castRingHom ℂ) := by
      rw [Matrix.unitaryFactorizationComparison_coe, lgUnitary_one_left, Submonoid.coe_one,
        star_one, Matrix.one_mul]
      simp [lgUnitary, show lgToBool s = true from by decide, lgToBool_one]
    rw [wrappedSectorBlockRightLeft, wrappedSectorBlockLeftRight, hsum4, hsum4] at hblk
    simp only [hGmul, hGinv, inv_one, one_mul, mul_one, hsinv, hs_sq, ite_true,
      hcmp, Matrix.unitaryFactorizationComparison_self, hcmp01, hcmp10, Submonoid.coe_one,
      swapTwoSiteMatter_one] at hblk
    have hent := congrFun₂ hblk ![0, 0] ![1, 1]
    simp only [Matrix.add_apply] at hent
    have hcancel : (swapTwoSiteMatter ((lgMatInt true false)ᵀ.map (Int.castRingHom ℂ)) *
          (lgMatInt true false)ᵀ.map (Int.castRingHom ℂ)) ![0, 0] ![1, 1] =
        ((lgMatInt true false).map (Int.castRingHom ℂ) *
          swapTwoSiteMatter ((lgMatInt true false).map (Int.castRingHom ℂ))) ![0, 0] ![1, 1] := by
      linear_combination hent / 2
    have hmap_sub (M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℤ) :
        swapTwoSiteMatter (M.map (Int.castRingHom ℂ)) =
          (Matrix.submatrix M (· ∘ swapTwoSiteEquiv) (· ∘ swapTwoSiteEquiv)).map
            (Int.castRingHom ℂ) := rfl
    rw [hmap_sub, hmap_sub, ← map_intCast_mul, ← map_intCast_mul, Matrix.map_apply,
      Matrix.map_apply] at hcancel
    exact lgMatInt_noncomm_entry (Int.cast_injective hcancel)
  let β : G × G → Circle := fun p ↦ if p.1.1 = s ∧ p.2 = (1, s) then negOneCircle else 1
  have hβ₁ : ∀ g : G, β (1, g) = 1 := fun g ↦ ite_eq_right fun h ↦ hsne h.1
  have hβ₂ : ∀ g : G, β (g, 1) = 1 := fun g ↦ ite_eq_right fun h ↦ hsne (congrArg Prod.snd h.2)
  have hcomm2 : ∀ j j' : Fin 2, Commute
      (placedGaussProjector 2 G 2 le_rfl j (phaseRegaugeFusion R β))
      (placedGaussProjector 2 G 2 le_rfl j' (phaseRegaugeFusion R β)) :=
    lgLift_commute_placedGaussProjector_two_phaseRegauge
  have hnoncomm3 : ∀ (N : ℕ) (hN : 3 ≤ N), ¬ ∀ j j' : Fin N, Commute
      (placedGaussProjector 2 G N (by omega) j (phaseRegaugeFusion R β))
      (placedGaussProjector 2 G N (by omega) j' (phaseRegaugeFusion R β)) := fun N hN hcomm ↦
    hnocob <| (exists_normalized_phaseRegauge_commute_placedGaussProjector_iff_isMulCoboundary₃
      N hN (by omega) hF (fun b c ↦ congrArg Subtype.val (hnorm.1 b c))
      (fun a c ↦ congrArg Subtype.val (hnorm.2.1 a c))).mp ⟨β, hβ₁, hβ₂, hcomm⟩
  exact ⟨R, F, hF, hR1, hnorm, hcoc, hnocob, hnoncomm_raw, β, hβ₁, hβ₂, hcomm2, hnoncomm3⟩

/-- Corollary of Counterexample 4 (`G = Z/2Z × Z/2Z`, `d = 2`): there exists an anomalous
normalized three-cocycle unitary fusion family with `R 1 x = 1` whose placed Gauss projectors
already commute at `N = 2` without any phase regauging, yet fail to commute for every `N ≥ 3`. -/
theorem exists_anomalous_commute_placedGaussProjector_two :
    ∃ (R : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →
          (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →
          Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ)
      (F : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →
          (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →
          (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) → ℂ)
      (hF : HasThreeDefectAssociator R F),
      (∀ x, R 1 x = 1) ∧
      ScalarCohomology.IsNormalized₃ (hF.toCircle (by omega)) ∧
      groupCohomology.IsMulCocycle₃ (hF.toCircle (by omega)) ∧
      ¬ groupCohomology.IsMulCoboundary₃ (hF.toUnits (by omega)) ∧
      (∀ j j' : Fin 2, Commute
        (placedGaussProjector 2 (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2 le_rfl j R)
        (placedGaussProjector 2 (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
          2 le_rfl j' R)) ∧
      (∀ (N : ℕ) (hN : 3 ≤ N), ¬ ∀ j j' : Fin N, Commute
        (placedGaussProjector 2 (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) N
          (by omega) j R)
        (placedGaussProjector 2 (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) N
          (by omega) j' R)) := by
  obtain ⟨R, F, hF, hR1, hnorm, _, hnocob, _, β, hβ₁, hβ₂, hcomm2, hnoncomm3⟩ :=
    exists_anomalous_normalized_phaseRegauge_commute_placedGaussProjector_two
  let hF' := hF.phaseRegauge_of_normalized_right hβ₂
  have hnorm' : ScalarCohomology.IsNormalized₃ (hF'.toCircle (by omega)) :=
    ⟨fun b c ↦ Circle.ext (by simp [hβ₁, show F 1 b c = 1 from congrArg Subtype.val (hnorm.1 b c)]),
     fun a c ↦ Circle.ext (by simp [hβ₁, hβ₂,
       show F a 1 c = 1 from congrArg Subtype.val (hnorm.2.1 a c)]),
     fun a b ↦ Circle.ext (by simp [hβ₂,
       show F a b 1 = 1 from congrArg Subtype.val (hnorm.2.2 a b)])⟩
  have hnocob' : ¬ groupCohomology.IsMulCoboundary₃ (hF'.toUnits (by omega)) := fun hcob ↦ by
    obtain ⟨γ, hγ₁, hγ₂, hcomm3⟩ :=
      (exists_normalized_phaseRegauge_commute_placedGaussProjector_iff_isMulCoboundary₃ 3 le_rfl
        (by omega) hF' (fun b c ↦ congrArg Subtype.val (hnorm'.1 b c))
        (fun a c ↦ congrArg Subtype.val (hnorm'.2.1 a c))).mpr hcob
    have hcomp : phaseRegaugeFusion (phaseRegaugeFusion R β) γ =
        phaseRegaugeFusion R (fun p ↦ γ p * β p) := by
      funext a b; exact Subtype.ext (by simp [smul_smul])
    rw [hcomp] at hcomm3
    exact hnocob <|
      (exists_normalized_phaseRegauge_commute_placedGaussProjector_iff_isMulCoboundary₃ 3 le_rfl
        (by omega) hF (fun b c ↦ congrArg Subtype.val (hnorm.1 b c))
        (fun a c ↦ congrArg Subtype.val (hnorm.2.1 a c))).mp
        ⟨fun p ↦ γ p * β p, fun g ↦ by simp [hγ₁, hβ₁], fun g ↦ by simp [hγ₂, hβ₂], hcomm3⟩
  exact ⟨phaseRegaugeFusion R β, _, hF', fun x ↦ Subtype.ext (by simp [hβ₁, hR1]), hnorm',
    hF'.isMulCocycle₃_toCircle (by omega) (fun a b ↦ congrArg Subtype.val (hnorm'.2.2 a b)),
    hnocob', hcomm2, hnoncomm3⟩

end WrappedCounterexamples

end MPOTensor
