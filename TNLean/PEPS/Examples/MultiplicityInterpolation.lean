/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Two commuting terms whose common kernel changes its weights

The two-qubit model by which Schuch, Pérez-García and Cirac explain how multiplicities change
within commuting Hamiltonians. The term `(1 - Z ⊗ Z) / 2` selects even parity, and
`Λ_θ^{⊗ 2} (1 - X ⊗ X) / 2 Λ_θ^{⊗ 2}` with `Λ_θ = diag (θ, 1)` selects the relative weight. They are
positive and commute for every `θ`, and their common kernel is the line of `|00⟩ + θ² |11⟩`, which
joins `|00⟩` at `θ = 0` to `|00⟩ + |11⟩` at `θ = 1`.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, lines 1512–1532.
-/

public section

open Matrix
open scoped Kronecker ComplexOrder

namespace TNLean.PEPS

/-- The parity term `(1 - Z ⊗ Z) / 2`. -/
noncomputable def parityTerm : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (2⁻¹ : ℂ) • (1 - !![1, 0; 0, -1] ⊗ₖ !![1, 0; 0, -1])

/-- The term `Λ_θ^{⊗ 2} (1 - X ⊗ X) / 2 Λ_θ^{⊗ 2}` with `Λ_θ = diag (θ, 1)`. -/
noncomputable def weightTerm (θ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (!![(θ : ℂ), 0; 0, 1] ⊗ₖ !![(θ : ℂ), 0; 0, 1]) *
    ((2⁻¹ : ℂ) • (1 - !![0, 1; 1, 0] ⊗ₖ !![0, 1; 1, 0])) *
      (!![(θ : ℂ), 0; 0, 1] ⊗ₖ !![(θ : ℂ), 0; 0, 1])

/-- The two terms commute for every `θ`. Source: arXiv:1010.3732, lines 1515–1526. -/
theorem commute_parityTerm_weightTerm (θ : ℝ) : Commute parityTerm (weightTerm θ) := by
  ext ⟨a, b⟩ ⟨c, e⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    simp [parityTerm, weightTerm, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.one_apply] <;> ring

/-- Both terms are positive. Source: arXiv:1010.3732, lines 1515–1526. -/
theorem posSemidef_parityTerm_weightTerm (θ : ℝ) :
    parityTerm.PosSemidef ∧ (weightTerm θ).PosSemidef := by
  have hz : parityTerm = parityTermᴴ * parityTerm := by
    ext ⟨a, b⟩ ⟨c, e⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
      norm_num [parityTerm, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  let Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ((2⁻¹ : ℂ) • (1 - !![0, 1; 1, 0] ⊗ₖ !![0, 1; 1, 0])) *
      (!![(θ : ℂ), 0; 0, 1] ⊗ₖ !![(θ : ℂ), 0; 0, 1])
  have hx : weightTerm θ = Qᴴ * Q := by
    ext ⟨a, b⟩ ⟨c, e⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
      simp [Q, weightTerm, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] <;> ring
  exact ⟨hz ▸ posSemidef_conjTranspose_mul_self _, hx ▸ posSemidef_conjTranspose_mul_self _⟩

/-- The common kernel of the two terms is the line of `|00⟩ + θ² |11⟩`.
Source: arXiv:1010.3732, lines 1527–1532. -/
theorem parityTerm_weightTerm_mulVec_eq_zero_iff (θ : ℝ) (v : Fin 2 × Fin 2 → ℂ) :
    parityTerm *ᵥ v = 0 ∧ weightTerm θ *ᵥ v = 0 ↔
      ∃ c : ℂ, v = c • (Pi.single (0, 0) 1 + Pi.single (1, 1) ((θ : ℂ) ^ 2)) := by
  constructor
  · rintro ⟨hz, hx⟩
    refine ⟨v (0, 0), ?_⟩
    have h01 := congrFun hz (0, 1)
    have h10 := congrFun hz (1, 0)
    have h11 := congrFun hx (1, 1)
    simp [parityTerm, weightTerm, mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.one_apply] at h01 h10 h11
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp
    all_goals grind
  · rintro ⟨c, rfl⟩
    constructor <;> ext ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;>
      simp [parityTerm, weightTerm, mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.one_apply] <;> ring

end TNLean.PEPS
