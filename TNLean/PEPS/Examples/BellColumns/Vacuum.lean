/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.ProductBasisPenalty
public import QICLean.ManyBody.Hamiltonian.KernelGap

/-!
# Comparison with a diagonal vacuum penalty

A matrix above the indicator of nonvacuum configurations has a unique
ground state and gap at least one if it kills the vacuum. This is used
for the full column Hamiltonian and for the transverse boundary pins.
-/

@[expose] public section

open Matrix ManyBody
open scoped MatrixOrder ComplexOrder Kronecker

namespace BellColumns

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [Fintype X] in
/-- Compare with a diagonal lower bound by checking each configuration. -/
theorem penalty_le_diagonal (o : X) (d : X → ℂ) (ho : 0 ≤ d o)
    (hd : ∀ x, x ≠ o → 1 ≤ d x) : siteBasisPenalty o ≤ diagonal d := by
  rw [Matrix.le_iff, siteBasisPenalty, diagonal_sub]
  refine PosSemidef.diagonal fun x ↦ sub_nonneg.mpr ?_
  by_cases hx : x = o
  · simpa [hx] using ho
  · simpa [hx] using hd x hx

/-- Comparison with the vacuum penalty gives both uniqueness and the full gap. -/
theorem gap_of_penalty_le (o : X) {H : Matrix X X ℂ} (h : siteBasisPenalty o ≤ H)
    (ho : H *ᵥ Pi.single o 1 = 0) :
    IsGapped H 0 1 ∧ groundSpace H 0 =
      Submodule.span ℂ {WithLp.toLp 2 (Pi.single o (1 : ℂ))} := by
  let Ω : EuclideanSpace ℂ X := WithLp.toLp 2 (Pi.single o 1)
  have hn : ‖Ω‖ = 1 := by simp [Ω]
  have he : 1 - vecMulVec Ω.ofLp (star Ω.ofLp) = siteBasisPenalty o := by
    ext x y
    let v : X → ℂ := Pi.single o 1
    change (1 : Matrix X X ℂ) x y - v x * star (v y) = _
    unfold v
    simp only [siteBasisPenalty, diagonal_apply, Pi.single_apply, Matrix.one_apply]
    split_ifs <;> simp_all
  have hg := (isGapped_and_groundSpace_eq_span_iff (H := H) (E₀ := 0)
    (by norm_num : (0 : ℝ) < 1) Ω).mp
    ⟨hn, by unfold Ω; rw [toEuclideanCLM_toLp, ho]; simp, by simpa [he] using Matrix.le_iff.mp h⟩
  exact hg.2.2

omit [Fintype X] [Fintype Y] in
/-- Vacuum penalties on two factors dominate the joint vacuum penalty. -/
theorem penalty_prod_le (a : X) (b : Y) :
    siteBasisPenalty (a, b) ≤ siteBasisPenalty a ⊗ₖ (1 : Matrix Y Y ℂ) +
      (1 : Matrix X X ℂ) ⊗ₖ siteBasisPenalty b := by
  unfold siteBasisPenalty
  rw [← diagonal_one, ← diagonal_one,
    diagonal_kronecker_diagonal, diagonal_kronecker_diagonal, diagonal_add]
  refine penalty_le_diagonal (a, b) _ (by simp) ?_
  rintro ⟨x, y⟩ h
  by_cases hx : x = a <;> by_cases hy : y = b <;> simp_all

end BellColumns
