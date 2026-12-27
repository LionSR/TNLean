/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.ColouredCurrent.Sectors

/-!
# The nine-colour average

The virtual dimension is 12. Four labels have charge zero and each
nonzero charge occurs once. Fourier orthogonality gives the physical
rank without enumerating the `12^4` basis vectors.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace TNLean.PEPS.ColouredCurrent

/-- One copy of each charge, plus three further zero-charge labels. -/
abbrev Label := ZMod 9 ⊕ Fin 3

/-- The repeated zero charge counts the four ways of colouring an equal-spin bond. -/
def charge : Label → ZMod 9 := Sum.elim id (fun _ ↦ 0)

theorem charge_surjective : Function.Surjective charge := fun x ↦ ⟨Sum.inl x, rfl⟩

/-- Number the physical records in the full space. -/
def number : Legs Label ≃ Fin (12 ^ 4) := Fintype.equivFinOfCardEq (by
  simp [Legs, Label, ZMod.card])

private theorem character (g : Cyclic 9) :
    (bondRep charge g).trace = if g = 1 then 12 else 3 := by
  rw [bondRep_apply, trace_diagonal, Fintype.sum_sum_type]
  have he : (∑ x : ZMod 9, phase g x) = if g = 1 then 9 else 0 := by
    simpa using phase_orthogonality g 1
  simp only [show ∀ x, charge (Sum.inl x) = x from fun _ ↦ rfl,
    show ∀ x, charge (Sum.inr x) = 0 from fun _ ↦ rfl, phase_zero, he]
  split_ifs <;> norm_num

private theorem trace_four (g : Cyclic 9) :
    (∑ c : Legs Label, phase g (divergence charge c)) =
      if g = 1 then 12 ^ 4 else 3 ^ 4 := by
  have he : (∑ c : Legs Label, phase g (divergence charge c)) =
      (torusLegMatrix (bondRep charge) g).trace := by
    simp [trace, diag, leg_action]
  rw [he]
  change (torusLegKernel _ _).trace = _
  rw [torusLegKernel, trace_kronecker, trace_kronecker, trace_kronecker,
    trace_transpose, character, character]
  simp only [inv_eq_one]
  split_ifs <;> ring

/-- The physical support rank of the bare group average is `2376`. -/
theorem rank_nine :
    (LinearMap.toMatrix' (siteMap (averagingSite (bondRep charge)))).rank = 2376 := by
  rw [rank_average]
  let K := Fintype.card {c : Legs Label // divergence charge c = 0}
  have hcard : Fintype.card (Cyclic 9) = 9 :=
    (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card _)
  have hs : ∑ g : Cyclic 9, (if g = 1 then (12 : ℂ) ^ 4 else 3 ^ 4) = 21384 := by
    have h (g : Cyclic 9) : (if g = 1 then (12 : ℂ) ^ 4 else 3 ^ 4) =
        (if g = 1 then (12 : ℂ) ^ 4 - 3 ^ 4 else 0) + 3 ^ 4 := by split_ifs <;> ring
    simp only [h, Finset.sum_add_distrib]
    norm_num [hcard]
  simp_rw [← trace_four] at hs
  rw [Finset.sum_comm] at hs
  simp_rw [sum_phase] at hs
  have he : (K : ℂ) * 9 = 21384 := by
    simpa [K, Fintype.card_subtype, ← Finset.sum_filter] using hs
  have hr : (K : ℂ) = 2376 := by linear_combination he / 9
  exact_mod_cast hr

/-- Exact kernel of the canonical bare `D = 12` plaquette model. -/
theorem kernel_nine (n : ℕ) [NeZero n] [Fact (1 < n)] :
    (toEuclideanLin (parent charge number n)).ker = Submodule.span ℂ
      (Set.range (fun p ↦ WithLp.toLp 2 (sector charge number p (n := n)))) ∧
    Module.finrank ℂ (toEuclideanLin (parent charge number n)).ker = 81 :=
  kernel_eq charge number charge_surjective

end TNLean.PEPS.ColouredCurrent
