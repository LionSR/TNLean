/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Fibonacci.PairStackLetters
public import TNLean.MPS.Operator.Boundary.BoundaryDimensions

/-!
# The optimal output and last-letter cap for a Fibonacci stack

A nonempty product always ends in the path space on its output side. Its
rightmost letter maps the full bond to the path space. All earlier letters
therefore act on paths alone. Closing the ends to take the trace removes
the extra input columns.

## References

* Bultinck et al., arXiv:1511.08090, §3.2, (19)–(21), for the distinction between
  a periodic fusion rule and a local decomposition.
-/

@[expose] public section

noncomputable section

open scoped Matrix Kronecker
open MPOTensor GoldenInt

namespace FibonacciCompression.PairStack

open MPTensor

/-- Restrict coordinates to paths. -/
def restrict (n : ℕ) : Matrix (Path n) (Bond n) ℂ :=
  (1 : Matrix (Bond n) (Bond n) ℂ).submatrix Subtype.val (Equiv.refl _)

/-- Extend path coordinates by zero at all non-paths. -/
def embed (n : ℕ) : Matrix (Bond n) (Path n) ℂ :=
  (1 : Matrix (Bond n) (Bond n) ℂ).submatrix (Equiv.refl _) Subtype.val

theorem restrict_embed (n : ℕ) : restrict n * embed n = 1 := by
  rw [restrict, embed, Matrix.submatrix_mul_equiv, Matrix.one_mul]
  ext i j
  simp [Matrix.one_apply, Subtype.val_inj]

theorem embed_restrict (n : ℕ) : embed n * restrict n = proj n := by
  ext p q
  rw [Matrix.mul_apply]
  by_cases h : compatible n p = true
  · rw [Finset.sum_eq_single (⟨p, h⟩ : Path n)]
    · simp [embed, restrict, proj, h, Matrix.diagonal_apply, Matrix.one_apply]
    · intro i _ hi
      have hne : p ≠ i.val := fun he ↦ hi (Subtype.ext he.symm)
      simp [embed, hne]
    · simp
  · have hz : ∀ i : Path n, embed n p i = 0 := by
      intro i
      have hne : p ≠ i.val := fun he ↦ h (he.symm ▸ i.property)
      simp [embed, hne]
    simp [hz, proj, Matrix.diagonal_apply, h]

theorem proj_embed (n : ℕ) : proj n * embed n = embed n := by
  rw [← embed_restrict, Matrix.mul_assoc, restrict_embed, Matrix.mul_one]

/-- A right cap reads one physical letter and the full right boundary. -/
def cap (n : ℕ) (h : Fin 4 × Fin 4) : Matrix (Path n) (Bond n) ℂ :=
  restrict n * stack n h

/-- The remaining sites use only path coordinates. -/
def interior (n : ℕ) : MPTensor (Fin 4 × Fin 4) (Path n) :=
  fun h ↦ cap n h * embed n

theorem embed_cap (n : ℕ) (h : Fin 4 × Fin 4) : embed n * cap n h = stack n h := by
  rw [cap, ← Matrix.mul_assoc, embed_restrict, proj_mul]

/-- All open matrix entries, with a right cap at the last site. -/
theorem evalWord_cap (n : ℕ) (w : List (Fin 4 × Fin 4)) (h : Fin 4 × Fin 4) :
    Kraus.evalWord (stack n) (w ++ [h]) =
      embed n * Kraus.evalWord (interior n) w * cap n h := by
  have he : ∀ j, stack n j * embed n = embed n * interior n j := by
    intro j
    rw [interior, ← Matrix.mul_assoc, embed_cap]
  rw [Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one,
    ← Kraus.evalWord_intertwine _ _ _ he, Matrix.mul_assoc, embed_cap]

/-- The compressed letters have the same periodic traces at every positive length. -/
theorem trace_evalWord (n : ℕ) (w : List (Fin 4 × Fin 4)) (h : Fin 4 × Fin 4) :
    (Kraus.evalWord (stack n) (w ++ [h])).trace =
      (Kraus.evalWord (interior n) (w ++ [h])).trace := by
  rw [evalWord_cap, Matrix.trace_mul_cycle, Matrix.trace_mul_comm, Kraus.evalWord_append,
    Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one]
  rfl

/-- Every path output is needed, since the letters sum to the path projector
in the unit register. -/
theorem outputSpace_eq (n : ℕ) :
    outputSpace (stack n) = LinearMap.range (embed n).mulVecLin := by
  apply le_antisymm
  · refine iSup_le fun h ↦ ?_
    rw [← embed_cap n h, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, ← proj_embed, ← sum_unit, ← Matrix.mulVec_mulVec]
    simp only [Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ ?_
    exact Submodule.mem_iSup_of_mem (site a 0, site b 0) ⟨_, rfl⟩

/-- The path bond attains the least possible fixed output dimension. -/
theorem outputDim_eq (n : ℕ) : outputDim (stack n) = Nat.fib (n + 4) := by
  rw [outputDim, outputSpace_eq, Matrix.finrank_range_mulVecLin, ← card_path]
  refine le_antisymm (Matrix.rank_le_card_width _) ?_
  have h := Matrix.rank_mul_le_right (restrict n) (embed n)
  rwa [restrict_embed, Matrix.rank_one] at h

/-- At two layers a single virtual matrix entry distinguishes
the open tensor from the zero-padded path compression. -/
theorem two_copy_entry :
    let h := (site 0 1, site 0 1)
    stack 1 h 1 5 = goldenSigmaComplex ^ 2 ∧
    (embed 1 * interior 1 h * restrict 1) 1 5 = 0 ∧ goldenSigmaComplex ^ 2 ≠ 0 := by
  dsimp only
  have e : compatible 1 1 = true ∧ top 1 1 = 0 ∧ bottom 1 1 = 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [stack_entry]
    simp only [e.1, e.2.1, e.2.2, true_and, ↓reduceIte, register, one_ne_zero]
    change goldenToComplex (power 1 1 5) = _
    rw [show power 1 1 5 = sigma ^ 2 by decide, map_pow, goldenToComplex_sigma]
  · rw [interior, ← Matrix.mul_assoc, embed_cap, Matrix.mul_assoc, embed_restrict,
      proj, Matrix.mul_diagonal]
    simp [show compatible 1 5 = false by decide]
  · have h := congrArg goldenToComplex sigma_quartic
    simp only [map_sub, map_add, map_pow, goldenToComplex_sigma, map_one, map_zero] at h
    intro hz
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hz] at h
    simp at h

end FibonacciCompression.PairStack
