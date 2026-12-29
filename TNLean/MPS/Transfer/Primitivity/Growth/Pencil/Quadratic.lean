/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Pencil.Diagonal
import TNLean.MPS.Transfer.Primitivity.Growth.Regular.TracePowers

/-!
# A space of diagonalizable operators with at most two eigenvalues each

Its traceless part has dimension at most one. Indeed the trace of the
square is an anisotropic quadratic form there, by the order-two trace
recurrence. Over an algebraically closed field any two independent
directions would have an isotropic combination.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Pencil

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

/-- Three distinct points of the spectrum. -/
def HasThree (X : End F V) : Prop :=
  ∃ a b c : F, X.HasEigenvalue a ∧ X.HasEigenvalue b ∧ X.HasEigenvalue c ∧
    a ≠ b ∧ b ≠ c ∧ a ≠ c

omit [Module.Finite F V] in
/-- A diagonalizable operator with at most two eigenvalues satisfies
a monic quadratic relation. -/
theorem Diagonal.quadratic (h : Diagonal X) (ht : ¬HasThree X) :
    ∃ a b : F, X * X = a • X + b • 1 := by
  obtain ⟨r, s, hrs⟩ : ∃ r s : F, ∀ μ : F, X.HasEigenvalue μ → μ = r ∨ μ = s := by
    by_cases ha : ∃ a : F, X.HasEigenvalue a
    · obtain ⟨a, ha⟩ := ha
      by_cases hb : ∃ b : F, X.HasEigenvalue b ∧ a ≠ b
      · obtain ⟨b, hb, hn⟩ := hb
        refine ⟨a, b, fun c hc ↦ or_iff_not_imp_right.mpr ?_⟩
        intro hc'
        exact not_not.mp fun hv ↦ ht ⟨a, b, c, ha, hb, hc, hn, Ne.symm hc', Ne.symm hv⟩
      exact ⟨a, a, fun b hb' ↦ .inl (not_not.mp fun hn ↦ hb ⟨b, hb', Ne.symm hn⟩)⟩
    exact ⟨0, 0, fun a ha' ↦ (ha ⟨a, ha'⟩).elim⟩
  refine ⟨r + s, -(r * s), h.ext ?_⟩
  intro μ v hv hn
  have hm : X.HasEigenvalue μ :=
    End.hasEigenvalue_of_hasEigenvector (x := v) ⟨End.mem_eigenspace_iff.mpr hv, hn⟩
  rw [mul_apply_eq_comp, hv, map_smul, hv, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, one_apply_eq_self, hv, smul_smul, smul_smul, ← add_smul]
  congr 1
  rcases hrs μ hm with rfl | rfl <;> ring

/-- The trace and trace of the square distinguish zero on the
diagonalizable, at-most-two-eigenvalue locus. -/
theorem Diagonal.zero_of_trace_square [CharZero F] (h : Diagonal X) (ht : ¬HasThree X)
    (h₁ : trace F V X = 0) (h₂ : trace F V (X * X) = 0) : X = 0 := by
  obtain ⟨a, b, he⟩ := h.quadratic ht
  apply h.zero_of_nilpotent
  apply Regular.nilpotent_of_traces
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    match k with
    | 0 => omega
    | 1 => rwa [pow_one]
    | 2 => rwa [pow_two]
    | k + 3 =>
      rw [show k + 3 = 2 + (k + 1) by omega, pow_add, pow_two, he, add_mul,
        smul_mul_assoc, smul_mul_assoc, one_mul, ← pow_succ', map_add, map_smul, map_smul,
        ih (k + 2) (by omega) (by omega), ih (k + 1) (by omega) (by omega), smul_zero, smul_zero,
        add_zero]

private theorem root [IsAlgClosed F] [CharZero F] {a : F} (ha : a ≠ 0) (b c : F) :
    ∃ z : F, z * (z * a) + z * b + c = 0 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * a * c) (show 0 < 2 by decide)
  refine ⟨(w - b) / (2 * a), ?_⟩
  field_simp
  linear_combination hw

/-- On the traceless part, any nonzero element spans all the others. -/
theorem proportional [IsAlgClosed F] [CharZero F]
    (hs : ∀ Z ∈ S, Diagonal Z ∧ ¬HasThree Z)
    (hx : X ∈ S) (hx' : X ≠ 0) (htx : trace F V X = 0)
    (hy : Y ∈ S) (hty : trace F V Y = 0) : ∃ t : F, Y = t • X := by
  have ha : trace F V (X * X) ≠ 0 := fun h ↦ hx'
    ((hs X hx).1.zero_of_trace_square (hs X hx).2 htx h)
  obtain ⟨t, ht⟩ := root ha (trace F V (Y * X) + trace F V (X * Y)) (trace F V (Y * Y))
  obtain ⟨hd, hn⟩ := hs _ (S.add_mem (S.smul_mem t hx) hy)
  have he : t • X + Y = 0 := by
    apply hd.zero_of_trace_square hn
    · rw [map_add, map_smul, htx, hty, smul_zero, add_zero]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_eq_mul]
    linear_combination ht
  exact ⟨-t, by rw [neg_smul, ← neg_eq_iff_add_eq_zero.mpr he]⟩

end MPSTensor.WordGrowth.Pencil
