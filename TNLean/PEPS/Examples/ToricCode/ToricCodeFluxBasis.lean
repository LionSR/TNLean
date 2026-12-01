/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Examples.ToricCode.ToricCodeTorusAmplitudes

/-!
# Flux-resolved amplitudes of the primal toric-code tensor

Fourier transformation of the two binary seam labels splits the physical
configurations into disjoint flux classes. For a diagonal physical weight,
the Gram matrix in this basis is diagonal, with a sector partition sum on
each diagonal entry.

The starting amplitudes are those of the primal tensor in arXiv:2011.12127,
Appendix A, contracted with the closures of arXiv:1001.3807, Definition 5.6.
-/

open scoped BigOperators ComplexConjugate

namespace TNLean.PEPS

/-- The binary character indexed by a toric-code seam insertion. -/
def toricCodeSeamCharacter (g : ToricCodeGroup) : ToricCodeGroup →* ℂ where
  toFun a := ((-1 : ℂ) ^ (Multiplicative.toAdd a).val) ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' a b := by
    change ((-1 : ℂ) ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val) ^ _ = _
    rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add, mul_pow]

private theorem sum_seamCharacter_mul (a b : ToricCodeGroup) :
    ∑ g, toricCodeSeamCharacter g a * toricCodeSeamCharacter g b =
      if a = b then 2 else 0 := by
  have cases' : ∀ x : ToricCodeGroup, x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by decide
  have binary_sum (f : ToricCodeGroup → ℂ) :
      ∑ g, f g = f 1 + f (Multiplicative.ofAdd (1 : ZMod 2)) := Fin.sum_univ_two _
  have hne : (1 : ToricCodeGroup) ≠ Multiplicative.ofAdd (1 : ZMod 2) := by decide
  rw [binary_sum]
  rcases cases' a with rfl | rfl <;> rcases cases' b with rfl | rfl <;>
    norm_num [toricCodeSeamCharacter, ZMod.val_one_eq_one_mod, hne]

variable {width height : ℕ} [NeZero width] [NeZero height]

private abbrev PhysicalConfig := TorusVertex width height →
  ToricCodeGroup × ToricCodeGroup × ToricCodeGroup × ToricCodeGroup

/-- The products of virtual labels crossing the vertical and horizontal seams,
in the order used by the two arguments of the torus closure. -/
def toricCodeSeamFlux (σ : PhysicalConfig (width := width) (height := height)) :
    ToricCodeGroup × ToricCodeGroup :=
  (∏ v, if v.2 + 1 = 0 then (quantumDoublePrimalLabels ToricCodeGroup (σ v)).1 else 1,
   ∏ v, if v.1 + 1 = 0 then (quantumDoublePrimalLabels ToricCodeGroup (σ v)).2.1 else 1)

/-- The seam sign is the value of the two characters on the physical fluxes. -/
theorem toricCodeSeamPhase_eq_character (g h : ToricCodeGroup)
    (σ : PhysicalConfig (width := width) (height := height)) :
    toricCodeSeamPhase g h σ =
      toricCodeSeamCharacter g (toricCodeSeamFlux σ).1 *
        toricCodeSeamCharacter h (toricCodeSeamFlux σ).2 := by
  classical
  simp only [toricCodeSeamFlux, toricCodeSeamPhase, map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  split_ifs <;> simp [toricCodeSeamCharacter, ← pow_mul, mul_comm]

/-- The normalized Fourier sum over the two seam insertions for a given flux.
The factor one fourth normalizes the sector indicator. -/
noncomputable def toricCodeFluxState (p : ToricCodeGroup × ToricCodeGroup)
    (σ : PhysicalConfig (width := width) (height := height)) : ℂ :=
  (4 : ℂ)⁻¹ * ∑ g, ∑ h, (toricCodeSeamCharacter g p.1 * toricCodeSeamCharacter h p.2) *
    toricCodeTorusState g h σ

open Classical in
/-- The Fourier sum has coefficient one precisely on compatible configurations
of the indicated flux. -/
theorem toricCodeFluxState_apply (p : ToricCodeGroup × ToricCodeGroup)
    (σ : PhysicalConfig (width := width) (height := height)) :
    toricCodeFluxState p σ =
      if IsToricCodeBondCompatible σ ∧ toricCodeSeamFlux σ = p then 1 else 0 := by
  classical
  by_cases hc : IsToricCodeBondCompatible σ
  · simp only [toricCodeFluxState, toricCodeTorusState_apply,
      toricCodeSeamPhase_eq_character, hc, ite_true, true_and]
    have factor (g h : ToricCodeGroup) :
        (toricCodeSeamCharacter g p.1 * toricCodeSeamCharacter h p.2) *
            (toricCodeSeamCharacter g (toricCodeSeamFlux σ).1 *
              toricCodeSeamCharacter h (toricCodeSeamFlux σ).2) =
          (toricCodeSeamCharacter g p.1 * toricCodeSeamCharacter g (toricCodeSeamFlux σ).1) *
            (toricCodeSeamCharacter h p.2 * toricCodeSeamCharacter h (toricCodeSeamFlux σ).2) :=
      mul_mul_mul_comm _ _ _ _
    simp only [factor, ← Finset.mul_sum, ← Finset.sum_mul, sum_seamCharacter_mul]
    have hpair : toricCodeSeamFlux σ = p ↔
        p.1 = (toricCodeSeamFlux σ).1 ∧ p.2 = (toricCodeSeamFlux σ).2 := by
      rw [eq_comm, Prod.ext_iff]
    by_cases hv : p.1 = (toricCodeSeamFlux σ).1 <;>
      by_cases hh : p.2 = (toricCodeSeamFlux σ).2 <;> norm_num [hpair, hv, hh]
  · simp [toricCodeFluxState, toricCodeTorusState_apply, hc]

/-- The inverse Fourier formula recovers each original torus closure from the
four indicators of physical flux. -/
theorem toricCodeTorusState_eq_sum_flux (g h : ToricCodeGroup)
    (σ : PhysicalConfig (width := width) (height := height)) :
    toricCodeTorusState g h σ = ∑ p : ToricCodeGroup × ToricCodeGroup,
      (toricCodeSeamCharacter g p.1 * toricCodeSeamCharacter h p.2) *
        toricCodeFluxState p σ := by
  classical
  by_cases hc : IsToricCodeBondCompatible σ <;>
    simp [toricCodeTorusState_apply, toricCodeFluxState_apply, hc,
      toricCodeSeamPhase_eq_character, mul_ite]

/-- Each Fourier flux vector is nonzero on every positive rectangular torus. -/
theorem toricCodeFluxState_ne_zero (p : ToricCodeGroup × ToricCodeGroup) :
    toricCodeFluxState (width := width) (height := height) p ≠ 0 := by
  classical
  intro hz
  let c (u : ToricCodeGroup × ToricCodeGroup) :=
    toricCodeSeamCharacter u.1 p.1 * toricCodeSeamCharacter u.2 p.2
  have relation : ∑ u, c u •
      toricCodeTorusState (width := width) (height := height) u.1 u.2 = 0 := by
    funext σ
    have hs := congrFun hz σ
    simpa [toricCodeFluxState, c, Fintype.sum_prod_type, Finset.sum_apply] using hs
  have h := Fintype.linearIndependent_iff.mp
    (linearIndependent_toricCodeTorusState (width := width) (height := height)) c relation (1, 1)
  simp [c, toricCodeSeamCharacter] at h

open Classical in
/-- Diagonal physical weights preserve orthogonality between distinct fluxes.
Each squared norm is the sum of the squared weights in its flux class. -/
theorem sum_conj_weighted_toricCodeFluxState_mul
    (w : PhysicalConfig (width := width) (height := height) → ℂ)
    (p q : ToricCodeGroup × ToricCodeGroup) :
    ∑ σ, conj (w σ * toricCodeFluxState p σ) * (w σ * toricCodeFluxState q σ) =
      if p = q then
        ∑ σ with IsToricCodeBondCompatible σ ∧ toricCodeSeamFlux σ = p,
          (Complex.normSq (w σ) : ℂ)
      else 0 := by
  classical
  by_cases hpq : p = q
  · subst q
    rw [ite_eq_left rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases hs : IsToricCodeBondCompatible σ ∧ toricCodeSeamFlux σ = p <;>
      simp [toricCodeFluxState_apply, hs, Complex.normSq_eq_conj_mul_self]
  · rw [ite_eq_right hpq]
    apply Finset.sum_eq_zero
    intro σ _
    by_cases hs : IsToricCodeBondCompatible σ ∧ toricCodeSeamFlux σ = p
    · have ht : ¬ (IsToricCodeBondCompatible σ ∧ toricCodeSeamFlux σ = q) :=
        fun h => hpq (hs.2.symm.trans h.2)
      simp [toricCodeFluxState_apply, ht]
    · simp [toricCodeFluxState_apply, hs]

end TNLean.PEPS
