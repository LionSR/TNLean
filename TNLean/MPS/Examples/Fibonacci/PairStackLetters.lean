/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Fibonacci.PairStackPaths

/-!
# The two physical registers of the Fibonacci stack

On the pair alphabet, a compatible virtual row fixes both plaquette labels. Summing
over the plaquettes at fixed edge label therefore keeps each compatible row once.
For the unit edge the sum is a projection. For the τ edge it is the same
projection times a Kronecker power of the three-by-three vertex matrix.

## References

* Bultinck et al., arXiv:1511.08090, Appendix D.1.1, (148)–(150), for the vertex data.
-/

@[expose] public section

noncomputable section

open scoped Matrix Kronecker
open MPOTensor GoldenInt

namespace FibonacciCompression.PairStack

/-- The τ block on the full alphabet of pairs, in the F-symbol gauge. -/
def layer : MPOTensor 4 3 := fSymbolPairTensor fibFSymbol fibBondEquiv fibSiteEquiv 1

/-- A stack of `n + 1` copies with the physical indices contracted. -/
def stack (n : ℕ) : MPOTensor 4 (3 ^ (n + 1)) := stackedTensor layer (n + 1)

/-- The physical site with plaquette `a` and edge label `r`. -/
def site (a r : Fin 2) : Fin 4 := fibSiteEquiv.symm (a, r)

/-- The three nonzero rows of the τ-edge block, in the exact coefficient ring. -/
def vertex : Matrix (Fin 3) (Fin 3) GoldenInt :=
  !![0, sigma ^ 2, sigma; 1, 0, 1; 1, sigma, -sigma ^ 2]

/-- The Kronecker power before selecting compatible rows. -/
def power : (n : ℕ) → Matrix (Bond n) (Bond n) GoldenInt
  | 0 => vertex
  | n + 1 => (power n ⊗ₖ vertex).submatrix (split n) (split n)

/-- The complex matrix of the τ-edge weights before selecting compatible rows. -/
def weight (n : ℕ) := MPSTensor.complexOfGolden (power n)

theorem weight_succ (n : ℕ) (p q : Bond (n + 1)) :
    weight (n + 1) p q = weight n (split n p).1 (split n q).1 *
      weight 0 (split n p).2 (split n q).2 := by
  change goldenToComplex (power n _ _ * vertex _ _) = _
  exact map_mul goldenToComplex _ _

/-- The row weights for an edge register, before the plaquette test. -/
def register (n : ℕ) (r : Fin 2) : Matrix (Bond n) (Bond n) ℂ :=
  if r = 0 then 1 else weight n

private theorem register_succ (n : ℕ) (r : Fin 2) (p q : Bond (n + 1)) :
    register (n + 1) r p q = register n r (split n p).1 (split n q).1 *
      register 0 r (split n p).2 (split n q).2 := by
  unfold register
  split
  · simp only [Matrix.one_apply]
    by_cases h : p = q
    · simp [h]
    · have e : split n p ≠ split n q := fun he ↦ h ((split n).injective he)
      simp only [h, ↓reduceIte]
      split_ifs with x y
      · exact (e (Prod.ext x y)).elim
      all_goals simp
  · exact weight_succ n p q

private theorem vertex_entry (r : Fin 2) (p q : Fin 3) :
    fibFSymbol 1 (fibLetter p).2 r (fibLetter q).1 (fibLetter p).1 (fibLetter q).2 =
      register 0 r p q := by
  have e : ∀ (r : Fin 2) (p q : Fin 3),
      fibFSymbolGolden 1 (fibLetter p).2 r (fibLetter q).1 (fibLetter p).1 (fibLetter q).2 =
        (if r = 0 then 1 else vertex) p q := by
    intro r p q
    fin_cases r <;> fin_cases p <;> fin_cases q <;> decide
  rw [fibFSymbol, e, register, weight]
  split
  · simp [Matrix.one_apply, apply_ite goldenToComplex]
  · rfl

private theorem layer_entry (a r b t : Fin 2) (p q : Fin 3) :
    layer (site a r, site b t) p q =
      if r = t ∧ (fibLetter p).1 = a ∧ (fibLetter p).2 = b then register 0 r p q else 0 := by
  change (if (fibSiteEquiv (site a r)).2 = (fibSiteEquiv (site b t)).2 ∧
      fibLetter p = ((fibSiteEquiv (site a r)).1, (fibSiteEquiv (site b t)).1) then
    fibFSymbol 1 (fibSiteEquiv (site b t)).1 (fibSiteEquiv (site a r)).2
      (fibLetter q).1 (fibSiteEquiv (site a r)).1 (fibLetter q).2 else 0) = _
  simp only [site, Equiv.apply_symm_apply]
  simp only [Prod.ext_iff]
  split
  · next h => rw [← h.2.1, ← h.2.2, vertex_entry]
  · rfl

private theorem stack_zero (i j : Fin 4) : stack 0 (i, j) = layer (i, j) := by
  ext p q
  rw [stack, stackedTensor, stackedTensor, mulTensor_apply]
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  rw [Finset.sum_eq_single i]
  · have h : ∀ p : Fin 3, finProdFinEquiv.symm p = ((0 : Fin 1), p) := by decide
    simp [idTensor, Matrix.one_apply, h]
  · intro k _ h
    simp [idTensor, Ne.symm h]
  · simp

/-- Only rows forming paths contribute. Their physical indices are fixed by
the two path endpoints and a single edge register. -/
theorem stack_entry (n : ℕ) (a r b t : Fin 2) (p q : Bond n) :
    stack n (site a r, site b t) p q =
      if compatible n p = true ∧ r = t ∧ top n p = a ∧ bottom n p = b then
        register n r p q else 0 := by
  induction n generalizing b t with
  | zero =>
    rw [stack_zero, layer_entry]
    simp [compatible, top, bottom]
  | succ n ih =>
    rw [show stack (n + 1) = mulTensor (stack n) layer by rw [stack, stackedTensor]; rfl]
    rw [mulTensor_apply]
    change (∑ m : Fin 4, stack n (site a r, m) (split n p).1 (split n q).1 *
      layer (m, site b t) (split n p).2 (split n q).2) = _
    rw [Finset.sum_eq_single (site (bottom n (split n p).1) r)]
    · rw [ih, layer_entry, register_succ]
      simp only [compatible, Bool.and_eq_true, beq_iff_eq, top, bottom]
      split_ifs <;> grind
    · intro i _ hi
      obtain ⟨⟨x, y⟩, rfl⟩ := fibSiteEquiv.symm.surjective i
      change stack n (site a r, site x y) (split n p).1 (split n q).1 * _ = 0
      rw [ih, ite_eq_right, zero_mul]
      intro h
      exact hi (by rw [← h.2.1, ← h.2.2.2]; rfl)
    · simp

/-- Projection onto paths, in the original bond space. -/
def proj (n : ℕ) : Matrix (Bond n) (Bond n) ℂ :=
  Matrix.diagonal fun p ↦ if compatible n p then 1 else 0

theorem proj_mul (n : ℕ) (h : Fin 4 × Fin 4) : proj n * stack n h = stack n h := by
  obtain ⟨i, j⟩ := h
  obtain ⟨⟨a, r⟩, rfl⟩ := fibSiteEquiv.symm.surjective i
  obtain ⟨⟨b, t⟩, rfl⟩ := fibSiteEquiv.symm.surjective j
  change proj n * stack n (site a r, site b t) = _
  ext p q
  rw [proj, Matrix.diagonal_mul]
  change _ = stack n (site a r, site b t) p q
  rw [stack_entry]
  cases e : compatible n p <;> simp

/-- Summing over the two plaquette labels inserts the path projector. -/
theorem sum_stack (n : ℕ) (r : Fin 2) :
    ∑ a, ∑ b, stack n (site a r, site b r) = proj n * register n r := by
  ext p q
  simp only [Matrix.sum_apply, stack_entry, proj, Matrix.diagonal_mul]
  cases e : compatible n p <;> simp [ite_and, Finset.sum_ite_eq]

theorem sum_unit (n : ℕ) :
    ∑ a, ∑ b, stack n (site a 0, site b 0) = proj n := by
  rw [sum_stack]
  simp [register]

theorem sum_tau (n : ℕ) :
    ∑ a, ∑ b, stack n (site a 1, site b 1) = proj n * weight n := by
  rw [sum_stack]
  simp [register]

end FibonacciCompression.PairStack
