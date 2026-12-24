/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.BirthRegions.FinalRegions.TwoFamilyAssembly
public import TNLean.PEPS.AreaLaw.CollarEntropy.CollarInformation.PhysicalCollarInformation
public import TNLean.PEPS.AreaLaw.AmplificationProof

/-!
# The two-dimensional area law with an explicit constant

The proof of Theorem 1.1 of the area-law manuscript produces its constant from the
constants of Propositions 9.6, 10.2 and 11.2. This module assembles that constant from the
named constants of the three propositions, as a function of `q, R, J, Δ` alone.

## Main results

* `uniformAreaLawConstantAt`, `uniformAreaLaw_explicit_of_le`: the constant of Theorem 1.1 at
  any upper bound `B` for the safe-box constant of Proposition 9.5, and Theorem 1.1 with it.
* `uniformAreaLawConstantClosed`, `uniformAreaLaw_closed`: the constant at the safe-box constant
  itself, and Theorem 1.1 with it, with no hypothesis beyond those of Theorem 1.1.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*,
  September 24, 2026, Theorem 1.1 (`00-introduction.tex`, lines 39–53), with the proof in
  `10-geometry.tex`, lines 803–857. Source revision:
  `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

The explicit constant is recorded in `gapped-2d-notes/arealaw2d_explicit_constant.tex`
(Section `sec:top`).

Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

open ManyBody (latticeTruncationRadiusConstant)

open scoped Matrix.Norms.L2Operator

open ManyBody (IsGapped groundSpace PlaneInteraction)

open ManyBody (planeDomainGraph edgeBoundary)

namespace TNLean.PEPS.AreaLaw

/-- The constant of Theorem 1.1 at the template constants `D₀ = 2R + 11` and `C_tpl = 24`, as
a function of the Hamiltonian parameters `q, R, J, Δ` and a safe-box constant `Cbox` of
Proposition 9.5:
* `C₁ = sublinearCollarConstant q J Δ Cbox` and
  `N₁ = sublinearCollarThreshold q R J Δ Cbox (latticeTruncationRadiusConstant R J Δ 10)`
  (Proposition 9.6);
* `C₂ = amplificationConstantExplicit q R J Δ C₀ 100` and
  `N₂ = max (amplificationThresholdExplicit q R J Δ C₀ 100) (Exponents.collarRadiusThreshold C₂
  1)` with `C₀ = max C₁ 1` (Proposition 10.2);
* `C₃ = twoFamilyDecompositionConstant (2R + 11) 24 n_* c₁` at the lower scale
  `n_* = uniformAreaLawScale N₁ N₂ C₂` and the birth-separation constant
  `c₁ = Geometry.birthTemplateSeparationConstant = 1/112` (Proposition 11.2);
and the constant is `uniformAreaLawConstantOf q C₂ C₃ = c_D log q + c_M c_D / 2` with
`c_D = max C₃ 0` and `c_M = max C₂ 0`. The source asserts only that a constant exists.
Source: proof of Theorem 1.1, `10-geometry.tex`, lines 803–857; the constant is tabulated in
`gapped-2d-notes/arealaw2d_explicit_constant.tex`, Section `sec:top`. -/
noncomputable def uniformAreaLawConstantAt (q R : ℕ) (J Δ Cbox : ℝ) : ℝ :=
  let C₀ := max (sublinearCollarConstant q J Δ Cbox) 1
  let N₁ := sublinearCollarThreshold q R J Δ Cbox (latticeTruncationRadiusConstant R J Δ 10)
  let C₂ := amplificationConstantExplicit q R J Δ C₀ 100
  let N₂ := max (amplificationThresholdExplicit q R J Δ C₀ 100)
    (Exponents.collarRadiusThreshold C₂ 1)
  uniformAreaLawConstantOf q C₂ (twoFamilyDecompositionConstant (2 * (R : ℝ) + 11) 24
    (uniformAreaLawScale N₁ N₂ C₂) Geometry.birthTemplateSeparationConstant)

/-- **The area law at any upper bound for the safe-box constant.** Fix `q ≥ 1`, `R`, `J ≥ 0`
and `Δ > 0`, and let `B` be at least the safe-box constant
`Scan.physicalBoxConstantExplicit q R J Δ`.
Then `uniformAreaLawConstantAt q R J Δ B` is nonnegative, and every cut of
every finite induced domain, for every gapped ground state of every admissible Hamiltonian,
has regional entropy at most this constant times the number of cut edges.

This is an auxiliary result: Theorem 1.1 of the source (`00-introduction.tex`, lines 39–53)
asserts only that a constant exists. The safe-box estimate of Proposition 9.5 holds with every
larger constant, so the proof of Theorem 1.1 goes through unchanged from `B`. Source: proof of
Theorem 1.1, `10-geometry.tex`, lines 803–857, and Proposition 9.5, `08-scanner.tex`,
lines 681–805. -/
theorem uniformAreaLaw_explicit_of_le (q R : ℕ) (hq : 1 ≤ q) {J Δ : ℝ} (hJ : 0 ≤ J)
    (hΔ : 0 < Δ) {B : ℝ}
    (hB : Scan.physicalBoxConstantExplicit q R J Δ ≤ B) :
    0 ≤ uniformAreaLawConstantAt q R J Δ B ∧
      ∀ Λ : Finset (ℤ × ℤ), ∀ H : PlaneInteraction Λ q R, (∀ X, (H.term X).IsHermitian) →
          (∀ X, ‖H.term X‖ ≤ J) → ∀ E₀ : ℝ, ∀ Ω : EuclideanSpace ℂ (↥Λ → Fin q),
        ‖Ω‖ = 1 → IsGapped H.hamiltonian E₀ Δ →
        groundSpace H.hamiltonian E₀ = Submodule.span ℂ {Ω} → ∀ A : Finset ↥Λ,
          ManyBody.regionEntropy Ω A ≤
            uniformAreaLawConstantAt q R J Δ B *
              (edgeBoundary (planeDomainGraph Λ) A).card := by
  have hB₀ : 0 ≤ B :=
    (Scan.physicalBoxConstantExplicit_nonneg q R hq hJ hΔ).trans hB
  have hbox : ∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ (2 * R + 11) r ≤
      B * (r : ℝ) ^ (1 + (Exponents.boxError : ℝ)) := fun r hr ↦
    (Scan.boxEntropy_le_boxError_explicit q R hq hJ hΔ _ (by omega) r hr).trans
      (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (Nat.cast_nonneg r) _))
  refine ⟨uniformAreaLawConstantOf_nonneg hq _ _, fun Λ H hH hHJ E₀ Ω hΩ hgap hspan ↦ ?_⟩
  exact regionEntropy_le_of_collar_amplification_twoFamilies_constants hq hΔ
    (sublinearCollarBound_real_of_boxEntropy_explicit (D₀ := 2 * (R : ℝ) + 11) (Ctpl := 24) q R
      hq hJ hΔ (by linarith) le_rfl hB₀ hbox)
    (amplificationBoundAt_explicit (J := J) (C₀ := max (sublinearCollarConstant q J Δ B) 1)
      q R hΔ (lt_max_of_lt_right one_pos) 100)
    (isTwoFamilyDecompositionConstant_twoFamilyDecompositionConstant _ _ _
      Geometry.isBirthSeparationConstant_birthTemplateSeparationConstant)
    ⟨H, hH, hHJ, E₀, hΩ, hgap, hspan⟩

/-- The constant of Theorem 1.1 as a closed-form function of `q, R, J, Δ` alone:
`uniformAreaLawConstantAt` at the safe-box constant `Scan.physicalBoxConstantExplicit q R J Δ` of
Proposition 9.5. Source: proof of Theorem 1.1, `10-geometry.tex`, lines 803–857; the constant is
tabulated in `gapped-2d-notes/arealaw2d_explicit_constant.tex`, Section `sec:top`. -/
noncomputable def uniformAreaLawConstantClosed (q R : ℕ) (J Δ : ℝ) : ℝ :=
  uniformAreaLawConstantAt q R J Δ (Scan.physicalBoxConstantExplicit q R J Δ)

/-- **The area law with an explicit constant.** Fix `q ≥ 1`, `R`, `J ≥ 0` and `Δ > 0`. Then
`uniformAreaLawConstantClosed q R J Δ` is nonnegative, and every cut of every finite induced
domain, for every gapped ground state of every admissible Hamiltonian, has regional entropy
at most this constant times the number of cut edges.

This is an auxiliary result with no hypothesis beyond those of Theorem 1.1
(`00-introduction.tex`, lines 39–53), which asserts only that a constant exists;
`uniformAreaLaw` is that statement. Source: proof of Theorem 1.1, `10-geometry.tex`,
lines 803–857; the constant is tabulated in `gapped-2d-notes/arealaw2d_explicit_constant.tex`,
Section `sec:top`. -/
theorem uniformAreaLaw_closed (q R : ℕ) (hq : 1 ≤ q) {J Δ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    0 ≤ uniformAreaLawConstantClosed q R J Δ ∧
      ∀ Λ : Finset (ℤ × ℤ), ∀ H : PlaneInteraction Λ q R, (∀ X, (H.term X).IsHermitian) →
          (∀ X, ‖H.term X‖ ≤ J) → ∀ E₀ : ℝ, ∀ Ω : EuclideanSpace ℂ (↥Λ → Fin q),
        ‖Ω‖ = 1 → IsGapped H.hamiltonian E₀ Δ →
        groundSpace H.hamiltonian E₀ = Submodule.span ℂ {Ω} → ∀ A : Finset ↥Λ,
          ManyBody.regionEntropy Ω A ≤
            uniformAreaLawConstantClosed q R J Δ * (edgeBoundary (planeDomainGraph Λ) A).card :=
  uniformAreaLaw_explicit_of_le q R hq hJ hΔ le_rfl

end TNLean.PEPS.AreaLaw
