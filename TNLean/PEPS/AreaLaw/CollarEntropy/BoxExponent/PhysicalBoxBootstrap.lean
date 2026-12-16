/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.AreaLaw.CollarEntropy.BoxExponent.SourceBootstrapEntropy
import TNLean.PEPS.AreaLaw.CollarEntropy.BoxExponent.RectangleSourceEntropy
import TNLean.PEPS.AreaLaw.CollarEntropy.BoxExponent.RectangleBootstrapGeometry
import TNLean.PEPS.AreaLaw.CollarEntropy.BoxExponent.ExponentBootstrap
import QICLean.ManyBody.Sites.Dyadic.CellCounting
import QICLean.ManyBody.Hamiltonian.GroundSpace
import TNLean.PEPS.AreaLaw.Polygons.SafeRectangles.InitialBoxEstimate

/-!
# The physical safe-box exponent bootstrap

The actual rough scanner is instantiated on every weakly safe integer
rectangle, including thin rectangles and empty physical intersections. The
current uniform box estimate supplies its original-state target and prefix
inputs. One coefficient covers every current exponent above the fixed cutoff.
The scanner conclusion is restored to the original state before the literal
box supremum is taken; bounded rectangle sizes are covered by the volume bound.
The accepted finite exponent iteration then reaches the fixed box exponent.

Source: OpenAI area-law manuscript, `08-scanner.tex`, Proposition 9.5,
lines 681--805, revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Original formalization from the manuscript; no upstream Lean proof text reused.

It also contains the following results.

* `TNLean.PEPS.AreaLaw.boxEntropy_power_le_of_succ_clearance`: reducing the clearance in a safe-box
  entropy bound.
* `TNLean.PEPS.AreaLaw.exists_regionEntropy_safe_rect_le_boxError`: the physical entropy bound for
  safe rectangles.
-/

section BoxEntropySupremum

open scoped Matrix.Norms.L2Operator

open ManyBody (IsGapped groundSpace PlaneInteraction)

open ManyBody (IntRect IsSafe rectRegion)

namespace TNLean.PEPS.AreaLaw

/-- A uniform positive-scale box power supplies every physical rectangle,
including a possible zero-size rectangle. Source: `02-initial.tex`, lines 590--594. -/
theorem regionEntropy_le_of_boxEntropy_power
    {q R D₀ : ℕ} (hq : 1 ≤ q) {J Δ C e : ℝ} (he : 0 < 1 + e)
    (hbox : ∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤ C * (r : ℝ) ^ (1 + e))
    {Λ : Finset (ℤ × ℤ)} (h : PlaneInteraction Λ q R) (hh : ∀ X, (h.term X).IsHermitian)
        (hhJ : ∀ X, ‖h.term X‖ ≤ J) {E₀ : ℝ}
    {Ω : EuclideanSpace ℂ (↥Λ → Fin q)} (hΩ : ‖Ω‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω})
    (A : Finset ↥Λ) (Q : IntRect) (hsafe : IsSafe Λ A D₀ Q) :
    ManyBody.regionEntropy Ω (rectRegion A Q) ≤ C * (Q.size : ℝ) ^ (1 + e) := by
  by_cases hs : 1 ≤ Q.size
  · exact (regionEntropy_le_boxEntropy hq h hh hhJ hΩ hgap hspan hsafe le_rfl).trans
      (hbox Q.size hs)
  · have hs0 : Q.size = 0 := by omega
    have hcard : (rectRegion A Q).card = 0 :=
      Nat.le_zero.mp (by
        simpa only [hs0, zero_pow (by decide : 2 ≠ 0)] using card_rectRegion_le A Q)
    simpa only [hcard, Nat.cast_zero, zero_mul, hs0, Real.zero_rpow he.ne', mul_zero] using
      ManyBody.regionEntropy_le_card_mul_log hΩ (rectRegion A Q)

/-- A uniform large-rectangle bound extends across all small sizes and then
bounds the literal supremum. The new constant precedes every positive scale.
The small-size correction uses only the physical volume entropy bound.
Source: `08-scanner.tex`, lines 788--803. -/
theorem boxEntropy_power_le_of_large_rectangles
    {q R D₀ : ℕ} (hq : 1 ≤ q) {J Δ C p : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) (N : ℕ)
    (hrect : ∀ (Λ : Finset (ℤ × ℤ)) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
        (_ : ∀ X, ‖h.term X‖ ≤ J)
      (E₀ : ℝ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)), ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
      groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      ∀ (A : Finset ↥Λ) (Q : IntRect), IsSafe Λ A D₀ Q → N ≤ Q.size →
        ManyBody.regionEntropy Ω (rectRegion A Q) ≤ C * (Q.size : ℝ) ^ p) :
    ∀ r : ℕ, 1 ≤ r →
      boxEntropy q R J Δ D₀ r ≤
        (C + (N : ℝ) ^ 2 * Real.log q + 1) * (r : ℝ) ^ p := by
  let V := (N : ℝ) ^ 2 * Real.log q
  have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hV : 0 ≤ V := mul_nonneg (sq_nonneg _) hlq
  intro r hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hpow : 1 ≤ (r : ℝ) ^ p := Real.one_le_rpow hr1 hp
  refine Real.sSup_le ?_ (by positivity)
  intro s hs
  obtain ⟨Λ, h, hh, hhJ, E₀, Ω, A, Q, hΩ, hgap, hspan, hsafe, hQr, rfl⟩ := hs
  by_cases hN : N ≤ Q.size
  · have hlarge := hrect Λ h hh hhJ E₀ Ω hΩ hgap hspan A Q hsafe hN
    have hscale : (Q.size : ℝ) ^ p ≤ (r : ℝ) ^ p :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hQr) hp
    exact hlarge.trans ((mul_le_mul_of_nonneg_left hscale hC).trans
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + V + 1)
        (Real.rpow_nonneg (Nat.cast_nonneg r) p)))
  · have hsmall : (rectRegion A Q).card ≤ N ^ 2 :=
      (card_rectRegion_le A Q).trans (Nat.pow_le_pow_left (by omega) 2)
    have hsmallR : ((rectRegion A Q).card : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hsmall
    have hbound : ManyBody.regionEntropy Ω (rectRegion A Q) ≤ V :=
      (ManyBody.regionEntropy_le_card_mul_log hΩ _).trans
        (mul_le_mul_of_nonneg_right hsmallR hlq)
    exact hbound.trans ((le_mul_of_one_le_right hV hpow).trans
      (mul_le_mul_of_nonneg_right (by linarith : V ≤ C + V + 1)
        (Real.rpow_nonneg (Nat.cast_nonneg r) p)))

end TNLean.PEPS.AreaLaw

end BoxEntropySupremum

open ManyBody (latticeTruncationRadiusConstant latticeTruncationRadiusConstant_pos)

section PhysicalBoxBootstrap

open ManyBody (IntRect IsSafe rectRegion)

noncomputable section

open ManyBody (AdmissibleSupport)

namespace TNLean.PEPS.AreaLaw.Scan

/-- The explicit threshold of one physical bootstrap round at current safe-box coefficient
`Cbox`: the larger of the rough-scanner threshold `sourceBootstrapEntropyThreshold`, with
multiplicity `2^(2R(R+1))`, charge constant `3` times the multiplicity, target-size
coefficient `1` and entropy input `weakRectangleSourceEntropyCoefficient e_* Cbox`, and the
rectangle geometry threshold `roundedClearanceThreshold 24 Ctr ℓ`. Source: `08-scanner.tex`,
lines 693--796. -/
noncomputable def boxImprovementThreshold (q R : ℕ) {e₀ : ℝ} (he₀ : 0 < e₀) (he₀₁ : e₀ < 1)
    (J Δ Ctr ct Cent eent Cen een Cbox : ℝ) : ℕ :=
  let multiplicity : ℕ := 2 ^ ((1 + 2 * R * (R + 1)) - 1)
  max (CollarScan.sourceBootstrapEntropyThreshold q R he₀ he₀₁ Ctr ct Cent eent Cen een
      (Δ / SpectralFilter.positiveNormalization 1 (Δ / 2) J) (3 * (multiplicity : ℝ)) 1
      (weakRectangleSourceEntropyCoefficient (Exponents.boxError : ℝ) Cbox) multiplicity)
    (roundedClearanceThreshold 24 Ctr (BootstrapParameters.ell e₀))

/-- The explicit constant of one physical bootstrap round at current safe-box coefficient `Cbox`:
`576 C_out + N² log q + 1`, where `C_out` is the restored rough-budget coefficient of the input
`weakRectangleSourceEntropyCoefficient e_* Cbox` and `N = boxImprovementThreshold`.
Source: `08-scanner.tex`, lines 693--796. -/
noncomputable def boxImprovementConstant (q R : ℕ) {e₀ : ℝ} (he₀ : 0 < e₀) (he₀₁ : e₀ < 1)
    (J Δ Ctr ct Cent eent Cen een Cbox : ℝ) : ℝ :=
  576 * bootstrapRestoredBudgetCoefficient q
      (weakRectangleSourceEntropyCoefficient (Exponents.boxError : ℝ) Cbox) +
    (boxImprovementThreshold q R he₀ he₀₁ J Δ Ctr ct Cent eent Cen een Cbox : ℝ) ^ 2 *
      Real.log q + 1

/-- The constant of one physical bootstrap round is positive. Source: `08-scanner.tex`,
lines 693--796. -/
theorem boxImprovementConstant_pos {q : ℕ} (hq : 1 ≤ q) (R : ℕ) {e₀ : ℝ} (he₀ : 0 < e₀)
    (he₀₁ : e₀ < 1) (J Δ Ctr ct Cent eent Cen een : ℝ) {Cbox : ℝ} (hCbox : 0 ≤ Cbox) :
    0 < boxImprovementConstant q R he₀ he₀₁ J Δ Ctr ct Cent eent Cen een Cbox := by
  have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hCe := weakRectangleSourceEntropyCoefficient_nonneg
    (by norm_num [Exponents.boxError] : (0 : ℝ) < Exponents.boxError) hCbox
  have hCout : 0 ≤ bootstrapRestoredBudgetCoefficient q
      (weakRectangleSourceEntropyCoefficient (Exponents.boxError : ℝ) Cbox) :=
    mul_nonneg (by unfold bootstrapRestoredBudgetBaseCoefficient; linarith) (by positivity)
  exact add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg (by norm_num) hCout) (mul_nonneg (sq_nonneg _) hlq)) one_pos

open Classical in
/-- The physical one-step improvement of
`exists_uniform_boxEntropy_improvement_of_finiteFamilyTransportBound` at the named truncation
constant `latticeTruncationRadiusConstant R J Δ 2` (target-size coefficient `1`), which depends
only on `R, J, Δ`. Source: `08-scanner.tex`, lines 693--796. -/
theorem uniform_boxEntropy_improvement_explicit
    (q R : ℕ) (hq : 1 ≤ q) {J Δ e₀ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (he₀ : (Exponents.boxError : ℝ) < e₀) (he₀₁ : e₀ < 1)
    {ct Cent eent Cen een : ℝ} (hct : 0 < ct)
    (htransport : CollarScan.FiniteFamilyTransportBound ct Cent eent Cen een) :
    let he₀pos : 0 < e₀ := lt_trans (by norm_num [Exponents.boxError]) he₀
      ∀ Cbox : ℝ, 0 ≤ Cbox →
      ∀ e : ℝ, (Exponents.boxError : ℝ) < e → e ≤ e₀ →
      ∀ D₀ : ℕ, 1 ≤ D₀ →
        (∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤ Cbox * (r : ℝ) ^ (1 + e)) →
        ∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤
          boxImprovementConstant q R he₀pos he₀₁ J Δ (latticeTruncationRadiusConstant R J Δ 2) ct
              Cent eent Cen een Cbox *
            (r : ℝ) ^ (1 + (1 - BootstrapParameters.ell e₀) * e) := by
  intro he₀pos
  classical
  let : NeZero q := ⟨by omega⟩
  let F := BootstrapParameters.scannerExponents e₀ he₀pos he₀₁
  let multiplicity : ℕ := 2 ^ ((1 + 2 * R * (R + 1)) - 1)
  let C₁ : ℝ := 3 * (multiplicity : ℝ)
  have hC₁ : 0 < C₁ := by dsimp only [C₁, multiplicity]; positivity
  set Ctr := latticeTruncationRadiusConstant R J Δ 2 with hCtrDef
  have hCtr : 0 < Ctr := latticeTruncationRadiusConstant_pos R hΔ (by norm_num)
  have hsource := CollarScan.sourceBootstrap_entropy_improvement_explicit hq R hJ hΔ
    (by norm_num : (0 : ℝ) ≤ 1) hC₁ multiplicity le_rfl he₀ he₀₁ hct htransport (Ctr := Ctr)
    (by norm_num [hCtrDef])
  intro Cbox hCbox
  have hb : (0 : ℝ) < Exponents.boxError := by norm_num [Exponents.boxError]
  let Ce := weakRectangleSourceEntropyCoefficient (Exponents.boxError : ℝ) Cbox
  have hentropy := weakRectangle_source_entropy_bounds _ Cbox hb hCbox
  have hsource := hsource Ce (weakRectangleSourceEntropyCoefficient_nonneg hb hCbox)
  let Ns := CollarScan.sourceBootstrapEntropyThreshold q R he₀pos he₀₁ Ctr ct Cent eent Cen een
    (Δ / SpectralFilter.positiveNormalization 1 (Δ / 2) J) C₁ 1 Ce multiplicity
  let Ng := roundedClearanceThreshold 24 Ctr F.ell
  let N := max Ns Ng
  let Cout := bootstrapRestoredBudgetCoefficient q Ce
  have hCout : 0 ≤ Cout := mul_nonneg (by
    have := weakRectangleSourceEntropyCoefficient_nonneg hb hCbox
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    unfold bootstrapRestoredBudgetBaseCoefficient; linarith) (by positivity)
  let Crect := 576 * Cout
  have hCrect : 0 ≤ Crect := by dsimp only [Crect]; positivity
  intro e he hee₀ D₀ hD₀ hbox
  have hepos : 0 < e := lt_trans (by norm_num [Exponents.boxError]) he
  have hp : 0 ≤ 1 + (1 - BootstrapParameters.ell e₀) * e := by
    have hθ : 0 < 1 - BootstrapParameters.ell e₀ := sub_pos.mpr F.ell_lt_one
    positivity
  refine boxEntropy_power_le_of_large_rectangles (C := Crect) hq hCrect hp N ?_
  intro Λ h hh hhJ E₀ Ω hΩ hgap hspan A Q hsafe hQN
  let : LinearOrder (AdmissibleSupport Λ R) :=
    LinearOrder.lift' (Fintype.equivFin (AdmissibleSupport Λ R))
      (Fintype.equivFin (AdmissibleSupport Λ R)).injective
  let S := rectangleBootstrapScanner Q A R F Ctr C₁
  have hQNs : Ns ≤ Q.size := (le_max_left Ns Ng).trans hQN
  have hQNg : Ng ≤ Q.size := (le_max_right Ns Ng).trans hQN
  obtain ⟨hT, hgraph, hA, hn24, hsn, hdepth, hanchor, hmult, hcard,
      hLpos, hL, hbudget, hrows, hclear, hregion, _, _⟩ :=
    rectangleBootstrapScanner_geometry_of_threshold_le F hCtr.le A Q R C₁ hD₀ hQNg hsafe
  have hnS : Ns ≤ S.n := hQNs.trans hsn
  have hphysical : ∀ Q' : IntRect, IsSafe Λ A D₀ Q' →
      ManyBody.regionEntropy Ω (rectRegion A Q') ≤ Cbox * (Q'.size : ℝ) ^ (1 + e) :=
    fun Q' hsafe' ↦ regionEntropy_le_of_boxEntropy_power hq (by linarith)
      hbox h hh hhJ hΩ hgap hspan A Q' hsafe'
  obtain ⟨htarget, hprefix⟩ := hentropy Λ q D₀ Ω hΩ A Q hT hsafe
    S.n (F.L S.n) hsn hLpos hL hbudget e he.le hphysical
  have htarget' : ManyBody.regionEntropy Ω (S.A.filter fun x ↦ x.val ∈ Q.toFinset) ≤
      Ce * (S.n : ℝ) ^ (1 + e) := htarget
  have hprefix' : ∀ j : ℕ, j ≤ F.L S.n →
      ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
        Ce * ((S.n : ℝ) * (F.L S.n : ℝ) ^ e + S.n) := hprefix
  have hresult := hsource e he hee₀ Λ Q.toFinset hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor hnS
    rfl rfl rfl rfl rfl (by simpa only [one_mul] using hcard)
    hdepth hrows hmult hclear htarget' hprefix'
  rw [hregion] at hresult
  have hp2 : 1 + (1 - BootstrapParameters.ell e₀) * e ≤ 2 := by
    have hell : 0 ≤ BootstrapParameters.ell e₀ := F.ell_pos.le
    nlinarith [mul_nonneg hell hepos.le]
  have hbase : (24 : ℝ) ^ (1 + (1 - BootstrapParameters.ell e₀) * e) ≤ 576 := by
    have hb := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 24) hp2
    norm_num at hb ⊢
    exact hb
  calc
    ManyBody.regionEntropy Ω (rectRegion A Q) ≤
        Cout * (S.n : ℝ) ^ (1 + (1 - BootstrapParameters.ell e₀) * e) := hresult
    _ = Cout * ((24 : ℝ) ^ (1 + (1 - BootstrapParameters.ell e₀) * e) *
        (Q.size : ℝ) ^ (1 + (1 - BootstrapParameters.ell e₀) * e)) := by
      rw [hn24, Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
    _ ≤ Cout * (576 * (Q.size : ℝ) ^ (1 + (1 - BootstrapParameters.ell e₀) * e)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg (Nat.cast_nonneg Q.size) _)) hCout
    _ = Crect * (Q.size : ℝ) ^ (1 + (1 - BootstrapParameters.ell e₀) * e) := by
      dsimp only [Crect]; ring

open Classical in
/-- The genuine physical one-step improvement of
`exists_uniform_boxEntropy_improvement_of_threshold_le` at any transport constants
`ct, C_ent, e_ent, C_en, e_en` with `0 < ct` satisfying the finite-family transport bound, such as
QICLean's universal transport constants, which depend on none of `q, R, J, Δ`. Only the
truncation constant `Ctr` remains existential, chosen before `Cbox`. Source: `08-scanner.tex`,
lines 693--796. -/
theorem exists_uniform_boxEntropy_improvement_of_finiteFamilyTransportBound
    (q R : ℕ) (hq : 1 ≤ q) {J Δ e₀ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (he₀ : (Exponents.boxError : ℝ) < e₀) (he₀₁ : e₀ < 1)
    {ct Cent eent Cen een : ℝ} (hct : 0 < ct)
    (htransport : CollarScan.FiniteFamilyTransportBound ct Cent eent Cen een) :
    let he₀pos : 0 < e₀ := lt_trans (by norm_num [Exponents.boxError]) he₀
    ∃ Ctr : ℝ, 0 < Ctr ∧
      ∀ Cbox : ℝ, 0 ≤ Cbox →
      ∀ e : ℝ, (Exponents.boxError : ℝ) < e → e ≤ e₀ →
      ∀ D₀ : ℕ, 1 ≤ D₀ →
        (∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤ Cbox * (r : ℝ) ^ (1 + e)) →
        ∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤
          boxImprovementConstant q R he₀pos he₀₁ J Δ Ctr ct Cent eent Cen een Cbox *
            (r : ℝ) ^ (1 + (1 - BootstrapParameters.ell e₀) * e) := by
  intro he₀pos
  exact ⟨_, latticeTruncationRadiusConstant_pos R hΔ (by norm_num : (0 : ℝ) ≤ 2),
    uniform_boxEntropy_improvement_explicit q R hq hJ hΔ he₀ he₀₁ hct htransport⟩

/-- The genuine physical one-step improvement with the explicit constant
`boxImprovementConstant`, uniformly in the current exponent, the current coefficient `Cbox` and
the safety parameter. The truncation constant `Ctr` and the transport constants
`ct, Cent, eent, Cen, een` remain existential and are chosen before `Cbox`.
Source: `08-scanner.tex`, lines 693--796. -/
theorem exists_uniform_boxEntropy_improvement_of_threshold_le
    (q R : ℕ) (hq : 1 ≤ q) {J Δ e₀ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (he₀ : (Exponents.boxError : ℝ) < e₀) (he₀₁ : e₀ < 1) :
    let he₀pos : 0 < e₀ := lt_trans (by norm_num [Exponents.boxError]) he₀
    ∃ Ctr ct Cent eent Cen een : ℝ, 0 < Ctr ∧ 0 < ct ∧
      ∀ Cbox : ℝ, 0 ≤ Cbox →
      ∀ e : ℝ, (Exponents.boxError : ℝ) < e → e ≤ e₀ →
      ∀ D₀ : ℕ, 1 ≤ D₀ →
        (∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤ Cbox * (r : ℝ) ^ (1 + e)) →
        ∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤
          boxImprovementConstant q R he₀pos he₀₁ J Δ Ctr ct Cent eent Cen een Cbox *
            (r : ℝ) ^ (1 + (1 - BootstrapParameters.ell e₀) * e) := by
  intro he₀pos
  exact CollarScan.exists_of_finiteFamilyTransportBound fun _ _ _ _ _ hct htransport ↦
    exists_uniform_boxEntropy_improvement_of_finiteFamilyTransportBound
      q R hq hJ hΔ he₀ he₀₁ hct htransport

/-- The genuine physical one-step improvement, uniformly in the current
exponent and safety parameter. Its input is only the current safe-box power;
its output has exponent multiplied by the single fixed bootstrap contraction.
All coefficients precede every finite domain, state, cut and rectangle in the
literal box supremum. Source: `08-scanner.tex`, lines 693--796. -/
theorem exists_uniform_boxEntropy_improvement
    (q R : ℕ) (hq : 1 ≤ q) {J Δ e₀ Cbox : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (he₀ : (Exponents.boxError : ℝ) < e₀) (he₀₁ : e₀ < 1) (hCbox : 0 ≤ Cbox) :
    ∃ C : ℝ, 0 < C ∧
      ∀ e : ℝ, (Exponents.boxError : ℝ) < e → e ≤ e₀ →
      ∀ D₀ : ℕ, 1 ≤ D₀ →
        (∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤ Cbox * (r : ℝ) ^ (1 + e)) →
        ∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤
          C * (r : ℝ) ^ (1 + (1 - BootstrapParameters.ell e₀) * e) := by
  obtain ⟨Ctr, ct, Cent, eent, Cen, een, _, _, hall⟩ :=
    exists_uniform_boxEntropy_improvement_of_threshold_le q R hq hJ hΔ he₀ he₀₁
  exact ⟨_, boxImprovementConstant_pos hq R _ he₀₁ J Δ Ctr ct Cent eent Cen een hCbox,
    hall Cbox hCbox⟩

/-- The safe-box constant `C_box` of Proposition 9.5 from an initial safe-box bound
`C₀ r^(1 + e₀)`: the bootstrap constant `boxBootstrapConstant (log q) G (fun _ ↦ 1) C₀ m`
after `m = boxBootstrapRounds e₀ e_* ℓ` rounds, where `ℓ = (1 - e₀) / 200000` and
`G = boxImprovementConstant` is the constant of one physical round. Source: `08-scanner.tex`,
lines 788--803. -/
noncomputable def physicalBoxBootstrapConstant (q R : ℕ) {e₀ : ℝ} (he₀ : 0 < e₀)
    (he₀₁ : e₀ < 1) (J Δ Ctr ct Cent eent Cen een C₀ : ℝ) : ℝ :=
  boxBootstrapConstant (Real.log q)
    (boxImprovementConstant q R he₀ he₀₁ J Δ Ctr ct Cent eent Cen een) (fun _ ↦ 1) C₀
    (boxBootstrapRounds e₀ (Exponents.boxError : ℝ) (BootstrapParameters.ell e₀))

/-- The physical safe-box estimate of
`exists_boxEntropy_le_boxError_of_initial_of_finiteFamilyTransportBound` at the named truncation
constant `latticeTruncationRadiusConstant R J Δ 2`, which depends only on `R, J, Δ`. The
constant is `physicalBoxBootstrapConstant` at this truncation constant and at the given
transport constants. Source: Proposition 9.5, `08-scanner.tex`, lines 681--805. -/
theorem boxEntropy_le_boxError_of_initial_explicit
    (q R : ℕ) (hq : 1 ≤ q) {J Δ C₀ e₀ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hC₀ : 0 ≤ C₀)
    (he₀ : 0 < e₀) (he₀₁ : e₀ < 1)
    (hinitial : ∀ D₀ : ℕ, 2 * R + 10 < D₀ →
      ∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤ C₀ * (r : ℝ) ^ (1 + e₀))
    {ct Cent eent Cen een : ℝ} (hct : 0 < ct)
    (htransport : CollarScan.FiniteFamilyTransportBound ct Cent eent Cen een) :
      ∀ D₀ : ℕ, 2 * R + 10 < D₀ → ∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤
        physicalBoxBootstrapConstant q R he₀ he₀₁ J Δ (latticeTruncationRadiusConstant R J Δ 2) ct
            Cent eent Cen een C₀ *
          (r : ℝ) ^ (1 + (Exponents.boxError : ℝ)) := by
  have hε : (0 : ℝ) < Exponents.boxError := by norm_num [Exponents.boxError]
  obtain ⟨_, _, hℓ, hℓ₁, _⟩ := BootstrapParameters.parameter_bounds he₀ he₀₁
  set Ctr := latticeTruncationRadiusConstant R J Δ 2
  have himprove :
      ∀ Cbox : ℝ, 0 ≤ Cbox →
      ∀ e : ℝ, (Exponents.boxError : ℝ) < e → e ≤ e₀ →
      ∀ D₀ : ℕ, 1 ≤ D₀ →
        (∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤ Cbox * (r : ℝ) ^ (1 + e)) →
        ∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤
          boxImprovementConstant q R he₀ he₀₁ J Δ Ctr ct Cent eent Cen een Cbox *
            (r : ℝ) ^ (1 + (1 - BootstrapParameters.ell e₀) * e) := by
    by_cases h : (Exponents.boxError : ℝ) < e₀
    · exact uniform_boxEntropy_improvement_explicit q R hq hJ hΔ h he₀₁ hct htransport
    · exact fun _ _ e he hee₀ ↦ absurd (he.trans_le hee₀) h
  intro D₀ hD₀ r hr
  let I := {D₀ : ℕ // 2 * R + 10 < D₀}
  let B := fun (i : I) (r : ℕ) ↦ boxEntropy q R J Δ i.val r
  have hvolume : ∀ i r, 1 ≤ r → B i r ≤ Real.log q * (r : ℝ) ^ 2 := by
    intro i r _
    simpa only [mul_comm] using boxEntropy_le_sq_mul_log (R := R) (J := J) (Δ := Δ)
      (D₀ := i.val) hq r
  exact uniform_power_bound_of_boxBootstrapRounds (F := B) (N := fun _ ↦ 1)
    (Real.log_nonneg (by exact_mod_cast hq)) he₀ hε hℓ hℓ₁ hC₀
    (fun _ hC ↦ (boxImprovementConstant_pos hq R he₀ he₀₁ J Δ Ctr ct Cent eent Cen een hC).le)
    hvolume (fun i r hr ↦ hinitial i.val i.property r hr)
    (fun e C he hee₀ hC hcurrent i r hr ↦
      himprove C hC e he hee₀ i.val (by have := i.property; omega) (hcurrent i) r hr)
    ⟨D₀, hD₀⟩ r hr

/-- The physical safe-box estimate of `exists_boxEntropy_le_boxError_of_initial` at any transport
constants `ct, C_ent, e_ent, C_en, e_en` with `0 < ct` satisfying the finite-family transport
bound, such as QICLean's universal transport constants, which depend on none of `q, R, J, Δ`.
The constant is `physicalBoxBootstrapConstant` at these values; only the truncation constant
`Ctr` remains existential. Source: Proposition 9.5, `08-scanner.tex`, lines 681--805. -/
theorem exists_boxEntropy_le_boxError_of_initial_of_finiteFamilyTransportBound
    (q R : ℕ) (hq : 1 ≤ q) {J Δ C₀ e₀ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hC₀ : 0 ≤ C₀)
    (he₀ : 0 < e₀) (he₀₁ : e₀ < 1)
    (hinitial : ∀ D₀ : ℕ, 2 * R + 10 < D₀ →
      ∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤ C₀ * (r : ℝ) ^ (1 + e₀))
    {ct Cent eent Cen een : ℝ} (hct : 0 < ct)
    (htransport : CollarScan.FiniteFamilyTransportBound ct Cent eent Cen een) :
    ∃ Ctr : ℝ, 0 < Ctr ∧
      ∀ D₀ : ℕ, 2 * R + 10 < D₀ → ∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤
        physicalBoxBootstrapConstant q R he₀ he₀₁ J Δ Ctr ct Cent eent Cen een C₀ *
          (r : ℝ) ^ (1 + (Exponents.boxError : ℝ)) := by
  exact ⟨_, latticeTruncationRadiusConstant_pos R hΔ (by norm_num : (0 : ℝ) ≤ 2),
    boxEntropy_le_boxError_of_initial_explicit q R hq hJ hΔ hC₀ he₀ he₀₁ hinitial hct htransport⟩

/-- The physical safe-box estimate at the fixed source exponent with the explicit constant
`physicalBoxBootstrapConstant`, from any initial safe-box bound `C₀ r^(1 + e₀)` with
`0 ≤ C₀` and `0 < e₀ < 1`, uniform over safety parameters `D₀ > 2R + 10`. The truncation
constant `Ctr` and the transport constants `ct, Cent, eent, Cen, een` remain existential.
Source: Proposition 9.5, `08-scanner.tex`, lines 681--805. -/
theorem exists_boxEntropy_le_boxError_of_initial
    (q R : ℕ) (hq : 1 ≤ q) {J Δ C₀ e₀ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hC₀ : 0 ≤ C₀)
    (he₀ : 0 < e₀) (he₀₁ : e₀ < 1)
    (hinitial : ∀ D₀ : ℕ, 2 * R + 10 < D₀ →
      ∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤ C₀ * (r : ℝ) ^ (1 + e₀)) :
    ∃ Ctr ct Cent eent Cen een : ℝ, 0 < Ctr ∧ 0 < ct ∧
      ∀ D₀ : ℕ, 2 * R + 10 < D₀ → ∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤
        physicalBoxBootstrapConstant q R he₀ he₀₁ J Δ Ctr ct Cent eent Cen een C₀ *
          (r : ℝ) ^ (1 + (Exponents.boxError : ℝ)) := by
  exact CollarScan.exists_of_finiteFamilyTransportBound fun _ _ _ _ _ hct htransport ↦
    exists_boxEntropy_le_boxError_of_initial_of_finiteFamilyTransportBound
      q R hq hJ hΔ hC₀ he₀ he₀₁ hinitial hct htransport

/-- The physical safe-box estimate at the fixed source exponent, with one
constant before every safety parameter, finite system and positive scale.
The initial exponent comes from the genuine initial safe-box theorem; the
improvement premise of finite iteration is supplied by the preceding actual
rough-scanner construction. Source: Proposition 9.5, `08-scanner.tex`, lines 681--805. -/
theorem exists_boxEntropy_le_boxError
    (q R : ℕ) (hq : 1 ≤ q) {J Δ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ D₀ : ℕ, 2 * R + 10 < D₀ →
      ∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤
        C * (r : ℝ) ^ (1 + (Exponents.boxError : ℝ)) := by
  obtain ⟨C₀, e₀, he₀, he₀₁, hinitial⟩ := exists_boxEntropy_le_rpow q R hq hJ hΔ
  obtain ⟨Ctr, ct, Cent, eent, Cen, een, _, _, hbox⟩ :=
    exists_boxEntropy_le_boxError_of_initial q R hq hJ hΔ (zero_le_one.trans (le_max_left 1 C₀))
      he₀ he₀₁ fun D₀ hD₀ r hr ↦ (hinitial D₀ hD₀ r hr).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (Real.rpow_nonneg (Nat.cast_nonneg r) _))
  exact ⟨_, boxBootstrapConstant_pos (Real.log_nonneg (by exact_mod_cast hq))
    (one_pos.trans_le (le_max_left 1 C₀))
    (fun _ hC ↦ boxImprovementConstant_pos hq R he₀ he₀₁ J Δ Ctr ct Cent eent Cen een hC) _, hbox⟩

/-- The initial safe-box constant `initialBoxConstantExplicit q R J Δ` is nonnegative, since it
bounds the nonnegative safe-box entropy at scale one. It is the initial constant of the bootstrap
in Proposition 9.5, `08-scanner.tex`, lines 681--805. -/
theorem initialBoxConstantExplicit_nonneg (q R : ℕ) (hq : 1 ≤ q) {J Δ : ℝ} (hJ : 0 ≤ J)
    (hΔ : 0 < Δ) : 0 ≤ initialBoxConstantExplicit q R J Δ := by
  have h := boxEntropy_le_initialBoxConstant_mul_rpow (q := q) (R := R) (D₀ := 2 * R + 11) hq hJ
    hΔ (by omega) (le_refl 1)
  rw [Nat.cast_one, Real.one_rpow, mul_one] at h
  exact (boxEntropy_nonneg 1).trans h

/-- The safe-box constant `C_box` of Proposition 9.5 at named constants:
`physicalBoxBootstrapConstant q R he₀ he₀₁ J Δ Ctr ct Cent eent Cen een C₀` at the initial
constant `C₀ = initialBoxConstantExplicit q R J Δ`, the initial exponent
`e₀ = initialBoxExponent q R J Δ` and the truncation constant
`Ctr = latticeTruncationRadiusConstant R J Δ 2`, for transport constants `ct, Cent, eent, Cen, een`.
Source: `08-scanner.tex`, lines 681--805. -/
noncomputable def physicalBoxConstantExplicit (q R : ℕ) (J Δ ct Cent eent Cen een : ℝ) : ℝ :=
  physicalBoxBootstrapConstant q R (initialBoxExponent_pos_and_lt_one q R J Δ).1
    (initialBoxExponent_pos_and_lt_one q R J Δ).2 J Δ (latticeTruncationRadiusConstant R J Δ 2)
    ct Cent eent Cen een (initialBoxConstantExplicit q R J Δ)

/-- The named safe-box constant `physicalBoxConstantExplicit` is nonnegative. Source:
`08-scanner.tex`, lines 788--803. -/
theorem physicalBoxConstantExplicit_nonneg (q R : ℕ) (hq : 1 ≤ q) {J Δ : ℝ} (hJ : 0 ≤ J)
    (hΔ : 0 < Δ) (ct Cent eent Cen een : ℝ) :
    0 ≤ physicalBoxConstantExplicit q R J Δ ct Cent eent Cen een := by
  unfold physicalBoxConstantExplicit physicalBoxBootstrapConstant
  exact boxBootstrapConstant_nonneg (Real.log_nonneg (by exact_mod_cast hq))
    (initialBoxConstantExplicit_nonneg q R hq hJ hΔ)
    (fun _ hC ↦ (boxImprovementConstant_pos hq R _ _ J Δ _ ct Cent eent Cen een hC).le) _

/-- **Proposition 9.5 at named constants.** For every safety parameter `D₀ > 2R + 10` and every
`r ≥ 1`, the safe-box entropy is at most `C_box r^(1 + ε_box)` with
`C_box = physicalBoxConstantExplicit q R J Δ ct Cent eent Cen een`, for any transport constants
with `0 < ct` satisfying the finite-family transport bound, such as QICLean's universal transport
constants. The initial box estimate is Proposition 3.3 at `initialBoxConstantExplicit q R J Δ` and
`initialBoxExponent q R J Δ`, and the truncation constant is
`latticeTruncationRadiusConstant R J Δ 2`. Source: Proposition 9.5, `08-scanner.tex`,
lines 681--805. -/
theorem boxEntropy_le_boxError_explicit (q R : ℕ) (hq : 1 ≤ q) {J Δ : ℝ} (hJ : 0 ≤ J)
    (hΔ : 0 < Δ) {ct Cent eent Cen een : ℝ} (hct : 0 < ct)
    (htransport : CollarScan.FiniteFamilyTransportBound ct Cent eent Cen een) :
    ∀ D₀ : ℕ, 2 * R + 10 < D₀ → ∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤
      physicalBoxConstantExplicit q R J Δ ct Cent eent Cen een *
        (r : ℝ) ^ (1 + (Exponents.boxError : ℝ)) :=
  boxEntropy_le_boxError_of_initial_explicit q R hq hJ hΔ
    (initialBoxConstantExplicit_nonneg q R hq hJ hΔ) (initialBoxExponent_pos_and_lt_one q R J Δ).1
    (initialBoxExponent_pos_and_lt_one q R J Δ).2
    (fun _ hD₀ _ hr ↦ boxEntropy_le_initialBoxConstant_mul_rpow hq hJ hΔ hD₀ hr) hct htransport

end TNLean.PEPS.AreaLaw.Scan

end

end PhysicalBoxBootstrap

section BoxClearanceComparison

/-!
## Reducing the clearance in a safe-box entropy bound

For an integer clearance at least three, split each rectangle of size at least
two into at most four smaller rectangles. Each smaller rectangle has the next
integer clearance. Subadditivity therefore transfers a uniform entropy power
bound to the original clearance without changing its exponent. The volume
entropy bound covers the remaining sizes.

This is the clearance comparison used to pass from integer safe-box estimates
to real template clearances in the collar argument.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`02-initial.tex`, lines 220–228 and 590–594; `08-scanner.tex`, Proposition 9.6,
lines 808–827, revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
The comparison is a derived auxiliary result.
-/

open scoped BigOperators

open ManyBody (IntRect IsSafe mem_rectRegion rectRegion)

namespace TNLean.PEPS.AreaLaw

private theorem half_size_clearance {D s : ℕ} (hD : 3 ≤ D) (hs : 2 ≤ s) :
    (D + 1) * ((s + 1) / 2) ≤ D * s := by
  have hr : (s + 1) / 2 ≤ 3 * (s - (s + 1) / 2) := by omega
  have hDr : (s + 1) / 2 ≤ D * (s - (s + 1) / 2) :=
    hr.trans (Nat.mul_le_mul_right _ hD)
  have hrle : (s + 1) / 2 ≤ s := by omega
  calc
    (D + 1) * ((s + 1) / 2) = D * ((s + 1) / 2) + (s + 1) / 2 := by ring
    _ ≤ D * ((s + 1) / 2) + D * (s - (s + 1) / 2) := Nat.add_le_add_left hDr _
    _ = D * s := by rw [← Nat.mul_add, Nat.add_sub_of_le hrle]

/-- A uniform box-entropy power bound at clearance D+1 gives a bound with
that same exponent at clearance D≥3. The existing rectangle children split
each large rectangle into at most four pieces; the volume bound covers the
remaining sizes. This derived comparison is used to pass from integer-clearance box estimates
to the real clearances in area-law Proposition 9.6, `08-scanner.tex`, lines 808–827,
revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem boxEntropy_power_le_of_succ_clearance
    {q R D : ℕ} (hq : 1 ≤ q) (hD : 3 ≤ D)
    {J Δ C p : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hbox : ∀ r : ℕ, 1 ≤ r →
      boxEntropy q R J Δ (D + 1) r ≤ C * (r : ℝ) ^ p) :
    ∀ r : ℕ, 1 ≤ r →
      boxEntropy q R J Δ D r ≤
        (4 * C + 4 * Real.log q + 1) * (r : ℝ) ^ p := by
  convert boxEntropy_power_le_of_large_rectangles (R := R) (D₀ := D) (J := J) (Δ := Δ)
    hq (show 0 ≤ 4 * C by positivity) hp 2 ?_ using 1
  · norm_num
  · intro Λ h hh hhJ E₀ Ω hΩ hgap hspan A Q hsafe hQ
    let r := (Q.size + 1) / 2
    have hr : 1 ≤ r := by omega
    have hQtwo : Q.size ≤ 2 * r := by omega
    have hcount : Q.numChunksX r * Q.numChunksY r ≤ 4 :=
      Nat.mul_le_mul (Q.numChunksX_le r hr hQtwo) (Q.numChunksY_le r hr hQtwo)
    let ι := Fin (Q.numChunksX r) × Fin (Q.numChunksY r)
    let ch : ι → IntRect := fun i ↦ Q.child r i.1 i.2
    let Xs : ι → Finset ↥Λ := fun i ↦ rectRegion A (ch i)
    have hsub : ∀ i : ι, (ch i).toFinset ⊆ Q.toFinset := fun i ↦
      IntRect.child_subset hr i.1.isLt i.2.isLt
    have hclear : (D + 1) * r ≤ D * Q.size := half_size_clearance hD hQ
    have hsafe_child : ∀ i : ι, IsSafe Λ A (D + 1) (ch i) := fun i e he z hz p hp ↦
      lt_of_le_of_lt
        ((Nat.mul_le_mul_left (D + 1) (IntRect.size_child_le (Q := Q) i.1 i.2 hr)).trans
          hclear) (hsafe e he z hz p (hsub i hp))
    have hbound : ∀ i : ι, ManyBody.regionEntropy Ω (Xs i) ≤ C * (Q.size : ℝ) ^ p := fun i ↦
      (regionEntropy_le_boxEntropy hq h hh hhJ hΩ hgap hspan (hsafe_child i)
        (IntRect.size_le_of_subset (hsub i))).trans (hbox Q.size Q.one_le_size)
    have hunion : Finset.univ.biUnion Xs = rectRegion A Q := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Xs, mem_rectRegion]
      constructor
      · rintro ⟨i, hxA, hx⟩; exact ⟨hxA, hsub i hx⟩
      · rintro ⟨hxA, hx⟩
        obtain ⟨a, ha, b, hb, hab⟩ := IntRect.exists_mem_child hr hx
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hxA, hab⟩
    have hdisj : Pairwise fun i j ↦ Disjoint (Xs i) (Xs j) := by
      intro i j hij
      refine Finset.disjoint_left.mpr fun x hxi hxj ↦ hij ?_
      rw [mem_rectRegion] at hxi hxj
      obtain ⟨h1, h2⟩ := IntRect.eq_of_mem_child hr i.1.isLt i.2.isLt j.1.isLt j.2.isLt hxi.2 hxj.2
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    have hsumEntropy : ManyBody.regionEntropy Ω (rectRegion A Q) ≤
        ∑ i : ι, ManyBody.regionEntropy Ω (Xs i) := by
      have hu := Entropy.OrderedSetFunction.union_biUnion_le_sum
        (ManyBody.regionEntropy Ω)
        (ManyBody.regionEntropy_union_le _ Ω hΩ) ∅ Xs Finset.univ
        (by intros; simp) (fun i _ j _ hij ↦ hdisj hij)
      simpa only [Finset.empty_union, ManyBody.regionEntropy_empty _ Ω hΩ,
        zero_add, hunion] using hu
    have hcard : Fintype.card ι ≤ 4 := by
      simpa only [ι, Fintype.card_prod, Fintype.card_fin] using hcount
    calc
      ManyBody.regionEntropy Ω (rectRegion A Q) ≤
          ∑ i : ι, ManyBody.regionEntropy Ω (Xs i) := hsumEntropy
      _ ≤ ∑ _ : ι, C * (Q.size : ℝ) ^ p := Finset.sum_le_sum fun i _ ↦ hbound i
      _ = (Fintype.card ι : ℝ) * (C * (Q.size : ℝ) ^ p) := by simp
      _ ≤ 4 * (C * (Q.size : ℝ) ^ p) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ = 4 * C * (Q.size : ℝ) ^ p := by ring


end TNLean.PEPS.AreaLaw

end BoxClearanceComparison

section PhysicalSafeBox

/-!
## The physical entropy bound for safe rectangles

For a gapped ground state of a finite-range Hamiltonian, the entropy in the
intersection of a cut with a safe rectangle of size r is at most C r^(1+e),
where e = 2/1000000. The constant depends only on the physical parameters and
is uniform over every real clearance greater than 2R+10, every finite domain,
Hamiltonian, ground state, cut, and rectangle.

The physical safe-box estimate at integer clearance 2R+11 gives an estimate at
clearance 2R+10 by subdivision into at most four rectangles. Every rectangle
with an admissible real clearance has this latter integer clearance.
The resulting pointwise estimate is the bound defining the safe-box supremum
in Proposition 9.5.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
Proposition 9.5, `08-scanner.tex`, lines 681–689; the safety condition and
safe-box supremum are in `02-initial.tex`, lines 223–228 and 590–594,
revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

open scoped Matrix.Norms.L2Operator

open ManyBody (IsGapped groundSpace PlaneInteraction)

open ManyBody (IntRect IsSafe rectRegion supDist)

namespace TNLean.PEPS.AreaLaw

/-- The fixed-exponent safe-rectangle bound with an arbitrary real safety
parameter. The constant depends only on the physical parameters and is chosen
before every safety parameter, domain, Hamiltonian, state, cut, and rectangle.
Source: area-law Proposition 9.5, `08-scanner.tex`, lines 681–689; the safety
condition is `02-initial.tex`, lines 223–228, and the supremum over rectangles
is defined in lines 590–594, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
This pointwise statement is the bound defining the source's safe-box supremum;
no second safety predicate or entropy supremum is introduced. -/
theorem exists_regionEntropy_safe_rect_le_boxError
    (q R : ℕ) (hq : 1 ≤ q) {J Δ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ D₀ : ℝ, 2 * (R : ℝ) + 10 < D₀ →
      ∀ (Λ : Finset (ℤ × ℤ)) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J)
        (E₀ : ℝ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
        ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
        groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
        ∀ (A : Finset ↥Λ) (Q : IntRect),
          (∀ t ∈ Q.toFinset, ∀ z ∈ ManyBody.boundaryEndpoints Λ A,
            D₀ * (Q.size : ℝ) < (supDist t z : ℝ)) →
          ManyBody.regionEntropy Ω (rectRegion A Q) ≤
            C * (Q.size : ℝ) ^ (1 + (Exponents.boxError : ℝ)) := by
  obtain ⟨Cb, hCb, hbox⟩ := Scan.exists_boxEntropy_le_boxError q R hq hJ hΔ
  let d : ℕ := 2 * R + 10
  have hd : 3 ≤ d := by dsimp only [d]; omega
  have hp : 0 ≤ 1 + (Exponents.boxError : ℝ) := by
    norm_num [Exponents.boxError]
  have hweak := boxEntropy_power_le_of_succ_clearance
    (R := R) (D := d) (J := J) (Δ := Δ) (p := 1 + (Exponents.boxError : ℝ))
    hq hd hCb.le hp (hbox (d + 1) (by dsimp only [d]; omega))
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  refine ⟨4 * Cb + 4 * Real.log q + 1, by linarith, ?_⟩
  intro D₀ hD₀ Λ h hh hhJ E₀ Ω hΩ hgap hspan A Q hclear
  have hdreal : (d : ℝ) < D₀ := by
    simpa only [d, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hD₀
  have hsafe : IsSafe Λ A d Q := by
    intro e he z hz t ht
    have hz' := ManyBody.mem_boundaryEndpoints_of_mem_edgeBoundary he hz
    have hreal := hclear t ht z.val hz'
    have hle : (d : ℝ) * (Q.size : ℝ) ≤ D₀ * (Q.size : ℝ) :=
      mul_le_mul_of_nonneg_right hdreal.le (Nat.cast_nonneg Q.size)
    have hcast : ((d * Q.size : ℕ) : ℝ) < (supDist t z.val : ℝ) := by
      simpa only [Nat.cast_mul] using hle.trans_lt hreal
    exact_mod_cast hcast
  exact regionEntropy_le_of_boxEntropy_power (e := (Exponents.boxError : ℝ)) hq
    (by norm_num [Exponents.boxError]) hweak h hh hhJ hΩ hgap hspan A Q hsafe

end TNLean.PEPS.AreaLaw

end PhysicalSafeBox
