/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WStateCoordinates
public import TNLean.Algebra.PositiveVector

/-!
# A relative-coordinate equation for the two-particle ground energy

A reflection-symmetric function of the separation solves a free
second-order difference equation away from the collision point. The
missing inward hops are accounted for by a single boundary condition.
Strict positivity at nonzero separations certifies the bottom of the
full two-particle spectrum, including every total momentum.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

variable {N : ℕ} [NeZero N] {f : Fin N → ℝ} {δ E : ℝ}

private theorem radial_move (hf : ∀ i, f (-i) = f i)
    (hb : f 0 + δ / 2 * f 1 = 0) (a b : Fin N) :
    let F := fun i j : Fin N ↦ f (j - i)
    pairAmplitude F (pairConfig (a + 1) b) + pairAmplitude F (pairConfig (a - 1) b) =
      f (b - a - 1) + f (b - a + 1) +
        δ / 2 * ((if a + 1 = b then (1 : ℝ) else 0) + (if b + 1 = a then 1 else 0)) *
        f (b - a) := by
  intro F
  have he (i j) : F i j = F j i := by simpa [F, neg_sub] using hf (i - j)
  have h (i j : Fin N) :
      pairAmplitude F (pairConfig (i + 1) j) = f (j - i - 1) +
        δ / 2 * (if i + 1 = j then 1 else 0) * f (j - i) := by
    rw [pairAmplitude_pairConfig he]
    by_cases hij : i + 1 = j
    · subst j
      simp
      linarith
    simp [hij, F, sub_add_eq_sub_sub]
  have h' : pairAmplitude F (pairConfig (a - 1) b) = f (b - a + 1) +
      δ / 2 * (if b + 1 = a then 1 else 0) * f (b - a) := by
    rw [pairAmplitude_pairConfig he]
    by_cases hij : b + 1 = a
    · subst a
      simp [hf]
      linarith
    have hn : a - 1 ≠ b := by rwa [Ne, sub_eq_iff_eq_add', add_comm, eq_comm]
    rw [ite_eq_right hn, ite_eq_right hij, show F (a - 1) b = f (b - a + 1) from
      congrArg f (by abel)]
    ring
  rw [h, h']
  ring

/-- Eigenvector equation for the radial wave extended by zero off
the two-particle sector. The value at zero is a boundary value in
the recurrence, not a physical collision amplitude. -/
theorem radial_eigenvector (hN : 2 ≤ N) (hf : ∀ i, f (-i) = f i)
    (hb : f 0 + δ / 2 * f 1 = 0)
    (he : ∀ i ≠ 0, 2 * f i - f (i - 1) - f (i + 1) = E * f i) :
    let x := fun σ : {σ : Fin N → Fin 2 // (occupied σ).card = 2} ↦
      (pairAmplitude (fun a b ↦ f (b - a)) σ.val : ℂ)
    numberSector (kinetic N δ) 2 *ᵥ x = (E : ℂ) • x := by
  let F := fun i j : Fin N ↦ f (j - i)
  have hs (i j) : F i j = F j i := by simpa [F, neg_sub] using hf (i - j)
  intro x
  funext σ
  let y := fun σ ↦ (pairAmplitude F σ : ℂ)
  have hz (σ) (h : (occupied σ).card ≠ 2) : y σ = 0 := by
    simp [y, pairAmplitude_eq_zero F h]
  change (numberSector (kinetic N δ) 2 *ᵥ fun τ ↦ y τ.val) σ = (E : ℂ) * y σ.val
  rw [numberSector_mulVec _ y hz]
  obtain ⟨a, b, hab, ha⟩ := exists_pairConfig σ.property
  rw [ha, kinetic_pairAmplitude hN δ F hab]
  have h1 := radial_move hf hb a b
  have h2 := radial_move hf hb b a
  dsimp only at h1 h2
  rw [show a - b - 1 = -(b - a + 1) by abel, show a - b + 1 = -(b - a - 1) by abel,
    show a - b = -(b - a) by abel, hf, hf, hf] at h2
  have ht := he (b - a) (sub_ne_zero.mpr hab.symm)
  have hx : pairAmplitude F (pairConfig a b) = f (b - a) :=
    (pairAmplitude_pairConfig hs _ _).trans (ite_eq_right hab)
  simp only [y, hx, adjacentCount_pairConfig hN hab]
  push_cast
  have hr :
      (2 + δ / 2 * ((if a + 1 = b then (1 : ℝ) else 0) + (if b + 1 = a then 1 else 0))) *
        f (b - a) - ((pairAmplitude F (pairConfig (a + 1) b) +
          pairAmplitude F (pairConfig (a - 1) b)) + (pairAmplitude F (pairConfig (b + 1) a) +
          pairAmplitude F (pairConfig (b - 1) a))) / 2 = E * f (b - a) := by
    unfold F
    rw [h1, h2]
    linarith
  simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_ofNat, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using
    congrArg Complex.ofReal hr

/-- **Positive radial wave principle.** No assumption about the
momentum of the minimizing state is necessary. -/
theorem isLeast_of_radial (hN : 2 ≤ N) (hf : ∀ i, f (-i) = f i)
    (hp : ∀ i ≠ 0, 0 < f i) (hb : f 0 + δ / 2 * f 1 = 0)
    (he : ∀ i ≠ 0, 2 * f i - f (i - 1) - f (i + 1) = E * f i) :
    IsLeast {r : ℝ | Module.End.HasEigenvalue (toEuclideanLin
      (numberSector (kinetic N δ) 2)) (r : ℂ)} E := by
  let ι := {σ : Fin N → Fin 2 // (occupied σ).card = 2}
  have : Nonempty ι := Fintype.card_pos_iff.mp (by
    unfold ι
    rw [card_numberSector, Fintype.card_fin]
    exact Nat.choose_pos hN)
  let F := fun i j : Fin N ↦ f (j - i)
  have hs (i j) : F i j = F j i := by simpa [F, neg_sub] using hf (i - j)
  have hh : (numberSector (kinetic N δ) 2).IsHermitian := (kinetic_isHermitian N δ).submatrix _
  refine hh.isLeast_of_positive_eigenvector (f := fun σ ↦ pairAmplitude F σ.val)
    (fun σ τ h ↦ kinetic_nonpos_off_diagonal hN δ _ _ (Subtype.val_injective.ne h))
    ?_ (radial_eigenvector hN hf hb he)
  intro σ
  obtain ⟨a, b, hab, ha⟩ := exists_pairConfig σ.property
  rw [ha, pairAmplitude_pairConfig hs, ite_eq_right hab]
  exact hp _ (sub_ne_zero.mpr hab.symm)

end MPSTensor.WState
