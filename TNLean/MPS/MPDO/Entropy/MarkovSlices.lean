/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Entropy.Recovery.HayashiMarkovStructure
public import Mathlib.Analysis.Matrix.Order
import QICLean.Entropy.StrongSubadditivity.EntropyMarkovReverse
import QICLean.Algebra.Matrix.InvariantBlocks

/-!
# Middle-site slices of an exact quantum Markov state

Holding the outside matrix indices fixed gives the product of two
commuting matrices on the middle site. The family on each side has
positive diagonal slices. This form of the Hayden–Jozsa–Petz–Winter
decomposition needs no choice of inverses and permits zero sector weights.

See arXiv:quant-ph/0304007, Theorem 6, and
`docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Step 2.
-/

@[expose] public section

open Matrix
open scoped Matrix Kronecker ComplexOrder

namespace HayashiMarkovDecomposition

variable {a b c : ℕ} {ρ : Matrix (Fin a × Fin b × Fin c) (Fin a × Fin b × Fin c) ℂ}

/-- Slicing at the two external pairs of indices separates the state
into commuting factors on the middle site. -/
theorem exists_commuting_middle_slices (H : HayashiMarkovDecomposition ρ) :
    ∃ (P : Fin a → Fin a → Matrix (Fin b) (Fin b) ℂ)
      (Q : Fin c → Fin c → Matrix (Fin b) (Fin b) ℂ),
      (∀ i, (P i i).PosSemidef) ∧ (∀ k, (Q k k).PosSemidef) ∧
      ∀ i j k l, Commute (P i j) (Q k l) ∧
        (Matrix.of fun u v ↦ ρ (i, u, k) (j, v, l)) = P i j * Q k l := by
  let e := H.decompB
  let U := H.U_B
  let φ := (Unitary.conjStarAlgAut ℂ _ U).toAlgEquiv.trans
    (Matrix.reindexAlgEquiv ℂ ℂ e)
  let A (i j : Fin a) (s : Fin H.m) : Matrix (Fin (H.dL s)) (Fin (H.dL s)) ℂ :=
    (H.p s : ℂ) • Matrix.of fun u v ↦ H.ρ_left s (i, u) (j, v)
  let B (k l : Fin c) (s : Fin H.m) : Matrix (Fin (H.dR s)) (Fin (H.dR s)) ℂ :=
    Matrix.of fun u v ↦ H.ρ_right s (u, k) (v, l)
  let P (i j : Fin a) := blockDiagonal' fun s ↦
    A i j s ⊗ₖ (1 : Matrix (Fin (H.dR s)) (Fin (H.dR s)) ℂ)
  let Q (k l : Fin c) := blockDiagonal' fun s ↦
    (1 : Matrix (Fin (H.dL s)) (Fin (H.dL s)) ℂ) ⊗ₖ B k l s
  have hp {Z} (hz : Z.PosSemidef) : (φ.symm Z).PosSemidef := by
    change (U.valᴴ * (Z.submatrix e e) * U.val).PosSemidef
    exact (hz.submatrix _).conjTranspose_mul_mul_same _
  refine ⟨fun i j ↦ φ.symm (P i j), fun k l ↦ φ.symm (Q k l), ?_, ?_, ?_⟩
  · intro i
    apply hp
    refine (posSemidef_blockDiagonal'_iff _).mpr fun s ↦ PosSemidef.kronecker ?_ PosSemidef.one
    exact ((H.hρ_left_dm s).1.submatrix (fun u ↦ (i, u))).smul
      (show 0 ≤ (H.p s : ℂ) by exact_mod_cast H.hp_nonneg s)
  · intro k
    apply hp
    refine (posSemidef_blockDiagonal'_iff _).mpr fun s ↦ PosSemidef.kronecker PosSemidef.one ?_
    exact (H.hρ_right_dm s).1.submatrix (fun u ↦ (u, k))
  · intro i j k l
    have hm : P i j * Q k l = blockDiagonal' (fun s ↦ A i j s ⊗ₖ B k l s) := by
      simp only [P, Q, ← blockDiagonal'_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    constructor
    · rw [commute_iff_eq, ← map_mul, ← map_mul, hm]
      simp only [P, Q, ← blockDiagonal'_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    · apply φ.injective
      rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hm]
      ext ⟨s, u, v⟩ ⟨t, u', v'⟩
      change (U.val * (Matrix.of fun x y ↦ ρ (i, x, k) (j, y, l)) * U.valᴴ)
        (e.symm ⟨s, u, v⟩) (e.symm ⟨t, u', v'⟩) = _
      have h := H.h_state_apply_middle_sector i j k l s t u v u' v'
      rw [Matrix.mul_apply, Finset.sum_congr rfl
        (show ∀ x ∈ Finset.univ, _ from fun x _ ↦ by
          rw [Matrix.mul_apply, Finset.sum_mul]), Finset.sum_comm]
      by_cases hst : s = t
      · subst t
        simpa [U, e, A, B, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply] using h
      · simpa [U, e, hst, Matrix.conjTranspose_apply, Matrix.blockDiagonal'_apply_ne] using h

end HayashiMarkovDecomposition
