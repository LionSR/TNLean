/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.RecoveryFactors
public import TNLean.PEPS.Approximation.Cover.PreparationOverlap

/-!
# Independent recovery from the two retained inputs

Adjoin every missing piece by a trace-preserving channel on its own
shoulder. The output supports are disjoint. The input noise can be
made arbitrarily small without changing the overlap bound.
-/

@[expose] public section

open ManyBody ManyBody.GlobalMarkov Matrix Complex
open scoped InnerProductSpace ComplexOrder

namespace TNLean.PEPS.TorusCover

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {Ω : EuclideanSpace ℂ (Config X)} {A C : Finset V} {l : List (Piece V)}

/-- One insertion matrix on each possible pair of regions. -/
abbrev Insertions (X : V → Type*) :=
  (i : Piece V) → Matrix (RegionConfig X i.support) (RegionConfig X i.support) ℂ

/-- The product in the global space. Only the listed maps are applied. -/
noncomputable def joint (K : Insertions X) (l : List (Piece V)) :=
  (l.map fun i ↦ place i.support (K i)).prod

/-- The identity resides on all missing sites before the conjugation. -/
noncomputable def preparation (K : Insertions X) (A C : Finset V) (l : List (Piece V))
    (a : Matrix (RegionConfig X A) (RegionConfig X A) ℂ)
    (c : Matrix (RegionConfig X C) (RegionConfig X C) ℂ) :=
  joint K l * (place A a * place C c) * (joint K l)ᴴ

/-- The common imaginary rotation is applied on every shoulder. -/
noncomputable def rotations (Ω : EuclideanSpace ℂ (Config X)) (ε : ℝ) (z : ℂ) :
    Insertions X :=
  fun i ↦ insertion i.separate (noisy Ω ε i.support) (noisy Ω ε i.S) z

private theorem factors_decompose (Ω : EuclideanSpace ℂ (Config X)) (ε : ℝ) (z : ℂ)
    (A C : Finset V) (l : List (Piece V)) :
    let r := fun R ↦ posDefPow (place R (noisy Ω ε R)) (z * (1 / 2))
    powerProduct (factors Ω A C ε l) z = joint (rotations Ω ε z) l * (r A * r C) := by
  dsimp only
  induction l with
  | nil =>
    simp [factors, joint, powerProduct]
  | cons i l ih =>
    have hi : place i.support (rotations Ω ε z i) =
        posDefPow (place i.support (noisy Ω ε i.support)) (z * (1 / 2)) *
          posDefPow (place i.S (noisy Ω ε i.S)) (z * (-(1 / 2))) :=
      place_insertion i.separate (noisy_isHermitian _ _ _) (noisy_isHermitian _ _ _) z
    rw [factors, powerProduct_cons, powerProduct_cons, ih]
    simp only [joint, List.map_cons, List.prod_cons, hi, Matrix.mul_assoc, ofReal_neg,
      ofReal_div, ofReal_ofNat, ofReal_one]

variable [∀ v, Nonempty (X v)]

private theorem noisy_posDef (Ω : EuclideanSpace ℂ (Config X)) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < 1) (R : Finset V) : (noisy Ω ε R).PosDef :=
  regularizedState_posDef (regionState_posSemidef R Ω) h0 h1

theorem rotations_trace (Ω : EuclideanSpace ℂ (Config X))
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {z : ℂ} (hz : z.re = 1) (i : Piece V) :
    IsInsertion i.separate (rotations Ω ε z i) :=
  isInsertion_insertion i.separate (noisy_posDef Ω h0 h1 _)
    (noisy_posDef Ω h0 h1 _) (restrictLeft_noisy_marginal Ω i.separate ε) hz

theorem Split.powerProduct_sq (h : Split A C l) (Ω : EuclideanSpace ℂ (Config X))
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {z : ℂ} (hz : z.re = 1) :
    let M := powerProduct (factors Ω A C ε l) z
    M * Mᴴ = preparation (rotations Ω ε z) A C l (noisy Ω ε A) (noisy Ω ε C) := by
  dsimp only
  let r := fun R ↦ posDefPow (place R (noisy Ω ε R)) (z * (1 / 2))
  have hr : (r A * r C) * (r A * r C)ᴴ = place A (noisy Ω ε A) * place C (noisy Ω ε C) :=
    product_input h.kept (noisy_posDef Ω h0 h1 _) (noisy_posDef Ω h0 h1 _) hz
  rw [factors_decompose, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (r A * r C), hr, ← Matrix.mul_assoc]
  rfl

/-- Overlap with the target from a product of arbitrarily slightly noisy
marginals. Neither the original marginals nor their product need full rank. -/
theorem Split.noisy_preparation (h : Split A C l) (hΩ : ‖Ω‖ = 1)
    {η b : ℝ} (hη : 0 < η) (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ε < b ∧ ∃ K : Insertions X,
      (∀ i, IsInsertion i.separate (K i)) ∧
      Real.exp (-(recoveryCost Ω A C l + η)) <
        (⟪Ω, toEuclideanLin (preparation K A C l (noisy Ω ε A) (noisy Ω ε C)) Ω⟫_ℂ).re := by
  obtain ⟨ε, h0, he, z, hz, hlarge⟩ := exists_good_factors hΩ A C l hη hb
  obtain ⟨h1, hb'⟩ := lt_min_iff.mp he
  refine ⟨ε, h0, hb', rotations Ω ε z, rotations_trace Ω h0 h1 hz, ?_⟩
  have hs := overlap_sq_le hΩ (powerProduct (factors Ω A C ε l) z)
  rw [h.powerProduct_sq Ω h0 h1 hz] at hs
  refine lt_of_lt_of_le ?_ hs
  have hh (x : ℝ) : Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [hh]
  exact pow_lt_pow_left₀ hlarge (Real.exp_pos _).le (by decide)

end TNLean.PEPS.TorusCover
