/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.NumberPotential
public import TNLean.Algebra.CoordinateBlocks

/-!
# Operator comparisons by particle number

Restriction to a particle sector is linear, unital and order preserving.
If the two sides agree between distinct sectors, the inequalities on
the physical particle counts characterize the full operator inequality.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace ManyBody.Fermion

variable {V : Type*} [Fintype V] {H K : Matrix (V → Fin 2) (V → Fin 2) ℂ}

theorem numberSector_add (H K : Matrix (V → Fin 2) (V → Fin 2) ℂ) (k : ℕ) :
    numberSector (H + K) k = numberSector H k + numberSector K k := rfl

theorem numberSector_sub (H K : Matrix (V → Fin 2) (V → Fin 2) ℂ) (k : ℕ) :
    numberSector (H - K) k = numberSector H k - numberSector K k := rfl

theorem numberSector_smul {R : Type*} [SMul R ℂ] (r : R)
    (H : Matrix (V → Fin 2) (V → Fin 2) ℂ) (k : ℕ) :
    numberSector (r • H) k = r • numberSector H k := rfl

theorem numberSector_one (V : Type*) [Fintype V] (k : ℕ) :
    numberSector (1 : Matrix (V → Fin 2) _ ℂ) k = 1 :=
  submatrix_one _ Subtype.val_injective

theorem numberSector_mono (k : ℕ) (h : H ≤ K) : numberSector H k ≤ numberSector K k :=
  Matrix.submatrix_mono _ h

/-- Agreement of off-sector entries is enough for order to be
equivalent to order on all physical sectors. -/
theorem le_iff_numberSector
    (h : ∀ σ τ, (occupied σ).card ≠ (occupied τ).card → H σ τ = K σ τ) :
    H ≤ K ↔ ∀ k ≤ Fintype.card V, numberSector H k ≤ numberSector K k := by
  classical
  rw [le_iff_toSquareBlock (fun σ ↦ (occupied σ).card) h, image_card_occupied]
  simp only [mem_range, Nat.lt_succ_iff]
  rfl

theorem numberSector_quadratic_one (V : Type*) [Fintype V] [LinearOrder V] (k : ℕ) :
    numberSector (quadratic (1 : Matrix V V ℂ)) k = (k : ℝ) • 1 := by
  rw [quadratic_one, numberSector, submatrix_diagonal _ _ Subtype.val_injective,
    ← Complex.coe_smul, smul_one_eq_diagonal]
  congr 1
  funext σ
  simp [energy_one, σ.property]

end ManyBody.Fermion
