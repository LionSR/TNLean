/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Cohomology.CocycleCohomology
import QICLean.Algebra.Cohomology.CocycleCommPhase
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Second group cohomology for groups of order at most two and the Klein four-group

Computes Mathlib's degree-two scalar group cohomology `H²(H, ℂˣ)` for every finite group of order
at most `2` and for the Klein four-group `ℤ₂ × ℤ₂ = Multiplicative (ZMod 2 × ZMod 2)`, supplying
the exact projective-representation counts needed for GLM23 §§6.1.1–6.1.2:

* `MPSTensor.MPOSymmetry.isMulCoboundary₂_of_card_le_two`,
  `MPSTensor.MPOSymmetry.subsingleton_H2_of_card_le_two`,
  `MPSTensor.MPOSymmetry.natCard_H2_eq_one_of_card_le_two`: `H²(H, ℂˣ) = 0` for every finite group
  `H` with `|H| ≤ 2`.
* `MPSTensor.MPOSymmetry.kleinHaldaneCocycle`,
  `MPSTensor.MPOSymmetry.kleinHaldaneCocycle_isMulCocycle₂`,
  `MPSTensor.MPOSymmetry.commPhase_kleinHaldaneCocycle`: explicit nontrivial `ℤ₂ × ℤ₂` 2-cocycle
  characterizing the Haldane SPT phase (`commPhase = -1`).
* `MPSTensor.MPOSymmetry.commPhase_klein_eq_one_or_neg_one`,
  `MPSTensor.MPOSymmetry.isMulCoboundary₂_klein_of_commPhase_eq_one`,
  `MPSTensor.MPOSymmetry.H2π_eq_iff_commPhase_klein_eq`: two 2-cocycles on `ℤ₂ × ℤ₂` are
  cohomologous in `H²(ℤ₂ × ℤ₂, ℂˣ)` iff they have the same commutator phase `±1`.
* `MPSTensor.MPOSymmetry.kleinH2Equiv`, `MPSTensor.MPOSymmetry.natCard_H2_klein`: additive
  isomorphism `H²(ℤ₂ × ℤ₂, ℂˣ) ≃+ ZMod 2` and exact cardinality `|H²(ℤ₂ × ℤ₂, ℂˣ)| = 2`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §§6.1.1–6.1.2
(`Papers/2203.12563/REsubmission.tex`, lines 1819–1889).
-/

@[expose] public section

noncomputable section

open CategoryTheory groupCohomology ScalarCohomology ScalarCocycle

namespace MPSTensor.MPOSymmetry

/-! ### Vanishing of `H²(H, ℂˣ)` for groups of order at most two -/

section CardLeTwo

private theorem exists_unit_sq_eq (z : ℂˣ) : ∃ r : ℂˣ, r * r = z := by
  let w : ℂ := Complex.exp (Complex.log (z : ℂ) / 2)
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  refine ⟨Units.mk0 w hw, Units.ext ?_⟩
  change w * w = (z : ℂ)
  rw [← sq, show w = Complex.exp (Complex.log (z : ℂ) / 2) from rfl, ← Complex.exp_natCast_mul]
  push_cast
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.exp_log z.ne_zero]

/-- Every scalar 2-cocycle on a finite group of order at most `2` is a 2-coboundary.
Source: GLM23, `arXiv:2203.12563v3`, §§6.1.1–6.1.2 (lines 1823, 1850). -/
theorem isMulCoboundary₂_of_card_le_two {H : Type} [Group H] [Finite H] (hcard : Nat.card H ≤ 2)
    {ω : ScalarCocycle H} (hω : groupCohomology.IsMulCocycle₂ ω) :
    groupCohomology.IsMulCoboundary₂ ω := by
  classical
  have : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card] at hcard
  by_cases hall : ∀ x : H, x = 1
  · refine ⟨fun _ ↦ ω (1, 1), fun g h ↦ ?_⟩
    rw [hall g, hall h, mul_one]
    change ω (1, 1) / ω (1, 1) * ω (1, 1) = ω (1, 1)
    simp
  · push Not at hall
    obtain ⟨g, hg⟩ := hall
    have hcases : ∀ x : H, x = 1 ∨ x = g := fun x ↦ by
      by_contra hne
      push Not at hne
      have h3 : ({1, g, x} : Finset H).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hg.symm, hne.1.symm]),
          Finset.card_insert_of_notMem (by simp [hne.2.symm]), Finset.card_singleton]
      have hle := Finset.card_le_univ ({1, g, x} : Finset H)
      omega
    have hgg : g * g = 1 := by
      rcases hcases (g * g) with h | h
      · exact h
      · exact (hg (mul_left_cancel (h.trans (mul_one g).symm))).elim
    obtain ⟨r, hr⟩ := exists_unit_sq_eq (ω (1, 1) * ω (g, g))
    refine ⟨fun x ↦ if x = 1 then ω (1, 1) else r, fun x y ↦ ?_⟩
    change (if y = 1 then ω (1, 1) else r) / (if x * y = 1 then ω (1, 1) else r) *
      (if x = 1 then ω (1, 1) else r) = ω (x, y)
    rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl
    · simp
    · simp [hg, ScalarCocycle.apply_one_left hω]
    · simp [hg, ScalarCocycle.apply_one_right hω]
    · simp only [hg, ↓reduceIte, hgg]
      rw [div_mul_eq_mul_div, hr, mul_div_cancel_left]

/-- Every finite group of order at most `2` has trivial second cohomology `H²(H, ℂˣ) = 0`.
Source: GLM23, `arXiv:2203.12563v3`, §§6.1.1–6.1.2 (lines 1823, 1850). -/
theorem subsingleton_H2_of_card_le_two {H : Type} [Group H] [Finite H] (hcard : Nat.card H ≤ 2) :
    Subsingleton (groupCohomology.H2 (Rep.ofMulDistribMulAction H ℂˣ)) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨ω₁, h₁, rfl⟩ := ScalarCocycle.exists_H2π_eq x
  obtain ⟨ω₂, h₂, rfl⟩ := ScalarCocycle.exists_H2π_eq y
  rw [(H2π_eq_zero_iff_isMulCoboundary₂ h₁).mpr (isMulCoboundary₂_of_card_le_two hcard h₁),
    (H2π_eq_zero_iff_isMulCoboundary₂ h₂).mpr (isMulCoboundary₂_of_card_le_two hcard h₂)]

/-- `|H²(H, ℂˣ)| = 1` for every finite group `H` with `|H| ≤ 2`. -/
theorem natCard_H2_eq_one_of_card_le_two {H : Type} [Group H] [Finite H] (hcard : Nat.card H ≤ 2) :
    Nat.card (groupCohomology.H2 (Rep.ofMulDistribMulAction H ℂˣ)) = 1 := by
  have : Subsingleton (groupCohomology.H2 (Rep.ofMulDistribMulAction H ℂˣ)) :=
    subsingleton_H2_of_card_le_two hcard
  exact Nat.card_unique

end CardLeTwo

/-! ### `H²(ℤ₂ × ℤ₂, ℂˣ) ≃+ ZMod 2` via commutator phase -/

section KleinH2

local notation "ka" => (Multiplicative.ofAdd (1, 0) : Multiplicative (ZMod 2 × ZMod 2))
local notation "kb" => (Multiplicative.ofAdd (0, 1) : Multiplicative (ZMod 2 × ZMod 2))
local notation "kc" => (Multiplicative.ofAdd (1, 1) : Multiplicative (ZMod 2 × ZMod 2))

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem klein_cases (g : Multiplicative (ZMod 2 × ZMod 2)) :
    g = 1 ∨ g = ka ∨ g = kb ∨ g = kc := by
  revert g; decide

private theorem zmod2_neg_one_pow_add (a b : ZMod 2) :
    ((-1 : ℂˣ) ^ a.val) * ((-1 : ℂˣ) ^ b.val) = (-1 : ℂˣ) ^ (a + b).val := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [ZMod.val_one, show (1 : ZMod 2) + 1 = 0 by decide]

/-- Explicit Haldane-phase 2-cocycle `ω_H((g₁,g₂),(h₁,h₂)) = (-1)^{g₁ h₂}` on `ℤ₂ × ℤ₂`.
Source: GLM23, `arXiv:2203.12563v3`, §6.1.2 (line 1875, Haldane phase). -/
def kleinHaldaneCocycle : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2)) :=
  fun ⟨g, h⟩ ↦ (-1 : ℂˣ) ^ ((Multiplicative.toAdd g).1 * (Multiplicative.toAdd h).2).val

/-- `kleinHaldaneCocycle` satisfies the multiplicative 2-cocycle condition. -/
theorem kleinHaldaneCocycle_isMulCocycle₂ :
    groupCohomology.IsMulCocycle₂ kleinHaldaneCocycle := by
  rw [isMulCocycle₂_iff]
  intro g h k
  simp only [kleinHaldaneCocycle, zmod2_neg_one_pow_add, toAdd_mul, Prod.fst_add, Prod.snd_add]
  congr 2; ring

/-- The commutator phase of `kleinHaldaneCocycle` on the generators `(1, 0), (0, 1)` is `-1`. -/
theorem commPhase_kleinHaldaneCocycle :
    ScalarCocycle.commPhase kleinHaldaneCocycle ka kb = -1 := by
  simp [ScalarCocycle.commPhase, kleinHaldaneCocycle, ZMod.val_one]

/-- For every 2-cocycle `ω` on `ℤ₂ × ℤ₂`, its commutator phase on the generators is `±1`. -/
theorem commPhase_klein_eq_one_or_neg_one
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    (hω : groupCohomology.IsMulCocycle₂ ω) :
    ScalarCocycle.commPhase ω ka kb = 1 ∨ ScalarCocycle.commPhase ω ka kb = -1 := by
  have hka2 : ka ^ 2 = 1 := by decide
  have hsq : ScalarCocycle.commPhase ω ka kb ^ 2 = 1 := by
    rw [← ScalarCocycle.commPhase_pow_left hω (mul_comm ka kb) 2, hka2,
      ScalarCocycle.commPhase_swap, ScalarCocycle.commPhase_one_right hω, inv_one]
  have hℂ : ((ScalarCocycle.commPhase ω ka kb : ℂ)) ^ 2 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hsq
  rcases sq_eq_one_iff.mp hℂ with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext h)

/-- Every 2-cocycle on `ℤ₂ × ℤ₂` with trivial commutator phase `commPhase ω ka kb = 1` is a
2-coboundary. Source: GLM23, `arXiv:2203.12563v3`, §6.1.2 (line 1875). -/
theorem isMulCoboundary₂_klein_of_commPhase_eq_one
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    (hω : groupCohomology.IsMulCocycle₂ ω)
    (hcomm : ScalarCocycle.commPhase ω ka kb = 1) :
    groupCohomology.IsMulCoboundary₂ ω := by
  have hab : ω (kb, ka) = ω (ka, kb) := by
    rw [ScalarCocycle.commPhase, mul_inv_eq_one] at hcomm; exact hcomm.symm
  have hc := (isMulCocycle₂_iff ω).mp hω
  have h1L := ScalarCocycle.apply_one_left hω
  have h1R := ScalarCocycle.apply_one_right hω
  have haa : ka * ka = 1 := by decide
  have hbb : kb * kb = 1 := by decide
  have habc : ka * kb = kc := by decide
  have hbac : kb * ka = kc := by decide
  have hac : ka * kc = kb := by decide
  have hca : kc * ka = kb := by decide
  have hbc : kb * kc = ka := by decide
  have hcb : kc * kb = ka := by decide
  have hcc : kc * kc = 1 := by decide
  have h13 : ω (ka, kc) * ω (ka, kb) = ω (ka, ka) * ω (1, 1) := by
    have h := hc ka ka kb; rw [haa, habc, h1L] at h; exact h.symm
  have h31 : ω (ka, kb) * ω (kc, ka) = ω (1, 1) * ω (ka, ka) := by
    have h := hc kb ka ka; rw [hbac, haa, hab, h1R] at h; exact h
  have h32 : ω (ka, kb) * ω (kc, kb) = ω (1, 1) * ω (kb, kb) := by
    have h := hc ka kb kb; rw [habc, hbb, h1R] at h; exact h
  have h23 : ω (kb, kc) * ω (ka, kb) = ω (kb, kb) * ω (1, 1) := by
    have h := hc kb kb ka; rw [hbb, hbac, hab, h1L] at h; exact h.symm
  have h33 : ω (ka, kb) * ω (kc, kc) = ω (ka, ka) * ω (kb, kc) := by
    have h := hc ka kb kc; rw [habc, hbc] at h; exact h
  obtain ⟨ra, hra⟩ := exists_unit_sq_eq (ω (1, 1) * ω (ka, ka))
  obtain ⟨rb, hrb⟩ := exists_unit_sq_eq (ω (1, 1) * ω (kb, kb))
  let φ : Multiplicative (ZMod 2 × ZMod 2) → ℂˣ := fun x ↦
    if x = 1 then ω (1, 1)
    else if x = ka then ra
    else if x = kb then rb
    else ra * rb * (ω (ka, kb))⁻¹
  refine ⟨φ, fun x y ↦ ?_⟩
  change φ y / φ (x * y) * φ x = ω (x, y)
  have hφ1 : φ 1 = ω (1, 1) := by simp [φ]
  have hφa : φ ka = ra := by simp [φ, show ka ≠ 1 by decide]
  have hφb : φ kb = rb := by simp [φ, show kb ≠ 1 by decide, show kb ≠ ka by decide]
  have hφc : φ kc = ra * rb * (ω (ka, kb))⁻¹ := by
    simp [φ, show kc ≠ 1 by decide, show kc ≠ ka by decide, show kc ≠ kb by decide]
  have mul_eq_of_unit : ∀ u v w : ℂˣ, u * w = v * w → u = v := fun _ _ _ h ↦ mul_right_cancel h
  rcases klein_cases x with rfl | rfl | rfl | rfl <;>
    rcases klein_cases y with rfl | rfl | rfl | rfl
  · simp [hφ1]
  · simp [hφ1, hφa, h1L]
  · simp [hφ1, hφb, h1L]
  · simp [hφ1, hφc, h1L]
  · simp [hφ1, hφa, h1R]
  · rw [haa, hφa, hφ1, div_mul_eq_mul_div, hra, mul_div_cancel_left]
  · rw [habc, hφa, hφb, hφc]; apply Units.ext; push_cast; field_simp
  · rw [hac, hφa, hφb, hφc]
    apply mul_eq_of_unit _ _ (ω (ka, kb))
    rw [h13]; apply Units.ext; push_cast
    have hra' := congrArg Units.val hra; push_cast at hra'
    field_simp; linear_combination hra'
  · simp [hφ1, hφb, h1R]
  · rw [hbac, hφa, hφb, hφc, hab]; apply Units.ext; push_cast; field_simp
  · rw [hbb, hφb, hφ1, div_mul_eq_mul_div, hrb, mul_div_cancel_left]
  · rw [hbc, hφa, hφb, hφc]
    apply mul_eq_of_unit _ _ (ω (ka, kb))
    rw [h23]; apply Units.ext; push_cast
    have hrb' := congrArg Units.val hrb; push_cast at hrb'
    field_simp; linear_combination hrb'
  · simp [hφ1, hφc, h1R]
  · rw [hca, hφa, hφb, hφc]
    apply mul_eq_of_unit _ _ (ω (ka, kb))
    rw [mul_comm (ω (kc, ka)), h31]; apply Units.ext; push_cast
    have hra' := congrArg Units.val hra; push_cast at hra'
    field_simp; linear_combination hra'
  · rw [hcb, hφa, hφb, hφc]
    apply mul_eq_of_unit _ _ (ω (ka, kb))
    rw [mul_comm (ω (kc, kb)), h32]; apply Units.ext; push_cast
    have hrb' := congrArg Units.val hrb; push_cast at hrb'
    field_simp; linear_combination hrb'
  · rw [hcc, hφ1, hφc]
    apply mul_eq_of_unit _ _ (ω (ka, kb) * ω (ka, kb))
    have h33' : ω (kc, kc) * (ω (ka, kb) * ω (ka, kb)) =
        ω (ka, ka) * (ω (kb, kb) * ω (1, 1)) := by
      calc ω (kc, kc) * (ω (ka, kb) * ω (ka, kb))
          = (ω (ka, kb) * ω (kc, kc)) * ω (ka, kb) := by ac_rfl
        _ = ω (ka, ka) * (ω (kb, kc) * ω (ka, kb)) := by rw [h33]; ac_rfl
        _ = ω (ka, ka) * (ω (kb, kb) * ω (1, 1)) := by rw [h23]
    rw [h33']; apply Units.ext; push_cast
    have hra' := congrArg Units.val hra; push_cast at hra'
    have hrb' := congrArg Units.val hrb; push_cast at hrb'
    field_simp
    calc (ra : ℂ) ^ 2 * (rb : ℂ) ^ 2
        = ((ra : ℂ) * (ra : ℂ)) * ((rb : ℂ) * (rb : ℂ)) := by ring
      _ = ((ω (1, 1) : ℂ) * (ω (ka, ka) : ℂ)) * ((ω (1, 1) : ℂ) * (ω (kb, kb) : ℂ)) := by
          rw [hra', hrb']
      _ = _ := by ring

/-- Two 2-cocycles on `ℤ₂ × ℤ₂` have the same class in `H²(ℤ₂ × ℤ₂, ℂˣ)` iff they have the same
commutator phase on the generators `(1, 0)` and `(0, 1)`. -/
theorem H2π_eq_iff_commPhase_klein_eq
    {ω₁ ω₂ : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    (h₁ : groupCohomology.IsMulCocycle₂ ω₁) (h₂ : groupCohomology.IsMulCocycle₂ ω₂) :
    groupCohomology.H2π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₂ h₁) =
      groupCohomology.H2π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₂ h₂) ↔
      ScalarCocycle.commPhase ω₁ ka kb = ScalarCocycle.commPhase ω₂ ka kb := by
  rw [H2π_eq_iff_isMulCoboundary₂_div h₁ h₂]
  constructor
  · intro h; exact ScalarCocycle.commPhase_eq_of_isMulCoboundary₂_div h (mul_comm ka kb)
  · intro hcomm
    have hdiv : groupCohomology.IsMulCocycle₂ (ω₁ / ω₂) := by
      rw [isMulCocycle₂_iff]; intro g h k
      simp only [Pi.div_apply, div_mul_div_comm]
      rw [(isMulCocycle₂_iff ω₁).mp h₁ g h k, (isMulCocycle₂_iff ω₂).mp h₂ g h k]
    refine isMulCoboundary₂_klein_of_commPhase_eq_one hdiv ?_
    simp only [ScalarCocycle.commPhase, Pi.div_apply, div_eq_mul_inv, mul_inv, inv_inv]
    have hcomm' : ω₁ (ka, kb) * (ω₁ (kb, ka))⁻¹ = ω₂ (ka, kb) * (ω₂ (kb, ka))⁻¹ := hcomm
    apply Units.ext; push_cast
    have hℂ := congrArg Units.val hcomm'; push_cast at hℂ
    field_simp at hℂ ⊢; linear_combination hℂ

/-- The homomorphism from `ℤ₂` to the second cohomology of the Klein four-group that sends `1` to
the Haldane class. -/
def kleinH2Hom :
    ZMod 2 →+ groupCohomology.H2
      (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ) :=
  AddMonoidHom.mk'
    (fun z ↦ if z = 0 then 0 else
      groupCohomology.H2π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₂ kleinHaldaneCocycle_isMulCocycle₂))
    (by
      have h2 : groupCohomology.H2π
            (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
            (groupCohomology.cocyclesOfIsMulCocycle₂ kleinHaldaneCocycle_isMulCocycle₂) +
          groupCohomology.H2π
            (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
            (groupCohomology.cocyclesOfIsMulCocycle₂ kleinHaldaneCocycle_isMulCocycle₂) = 0 := by
        have hsq : groupCohomology.IsMulCocycle₂ (kleinHaldaneCocycle * kleinHaldaneCocycle) := by
          rw [isMulCocycle₂_iff]; intro g h k; simp only [Pi.mul_apply]
          rw [mul_mul_mul_comm, (isMulCocycle₂_iff _).mp kleinHaldaneCocycle_isMulCocycle₂ g h k,
            mul_mul_mul_comm]
        have hadd : groupCohomology.H2π
              (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
              (groupCohomology.cocyclesOfIsMulCocycle₂ kleinHaldaneCocycle_isMulCocycle₂) +
            groupCohomology.H2π
              (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
              (groupCohomology.cocyclesOfIsMulCocycle₂ kleinHaldaneCocycle_isMulCocycle₂) =
            groupCohomology.H2π
              (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
              (groupCohomology.cocyclesOfIsMulCocycle₂ hsq) := by
          rw [← map_add]; rfl
        rw [hadd, H2π_eq_zero_iff_isMulCoboundary₂ hsq]
        refine isMulCoboundary₂_klein_of_commPhase_eq_one hsq ?_
        simp [ScalarCocycle.commPhase, kleinHaldaneCocycle, ZMod.val_one]
      intro a b
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
      · simp
      · simp
      · simp
      · simp [h11, h2])

/-- Additive isomorphism `H²(ℤ₂ × ℤ₂, ℂˣ) ≃+ ZMod 2`.
Source: GLM23, `arXiv:2203.12563v3`, §6.1.2 (line 1875). -/
def kleinH2Equiv :
    groupCohomology.H2 (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ) ≃+
      ZMod 2 :=
  (AddEquiv.ofBijective kleinH2Hom ⟨by
    intro a b hab
    have hne : groupCohomology.H2π
        (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₂ kleinHaldaneCocycle_isMulCocycle₂) ≠ 0 :=
      ScalarCocycle.H2π_ne_zero_of_commPhase_ne_one kleinHaldaneCocycle_isMulCocycle₂
        (mul_comm ka kb) (by
          rw [commPhase_kleinHaldaneCocycle]
          intro h; exact absurd (congrArg Units.val h) (by norm_num))
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
    · rfl
    · simp only [kleinH2Hom, AddMonoidHom.mk'_apply, ↓reduceIte, one_ne_zero] at hab
      exact (hne hab.symm).elim
    · simp only [kleinH2Hom, AddMonoidHom.mk'_apply, one_ne_zero, ↓reduceIte] at hab
      exact (hne hab).elim
    · rfl,
  by
    intro x
    obtain ⟨ω, hω, rfl⟩ := ScalarCocycle.exists_H2π_eq x
    rcases commPhase_klein_eq_one_or_neg_one hω with h1 | hm1
    · refine ⟨0, ?_⟩
      simp [kleinH2Hom, (H2π_eq_zero_iff_isMulCoboundary₂ hω).mpr
        (isMulCoboundary₂_klein_of_commPhase_eq_one hω h1)]
    · refine ⟨1, ?_⟩
      simp only [kleinH2Hom, AddMonoidHom.mk'_apply, one_ne_zero, ↓reduceIte]
      exact (H2π_eq_iff_commPhase_klein_eq kleinHaldaneCocycle_isMulCocycle₂ hω).mpr
        (commPhase_kleinHaldaneCocycle.trans hm1.symm)⟩).symm

/-- `|H²(ℤ₂ × ℤ₂, ℂˣ)| = 2`. Source: GLM23, `arXiv:2203.12563v3`, §6.1.2 (line 1875). -/
theorem natCard_H2_klein :
    Nat.card (groupCohomology.H2
      (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)) = 2 := by
  rw [Nat.card_congr kleinH2Equiv.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

end KleinH2

end MPSTensor.MPOSymmetry
