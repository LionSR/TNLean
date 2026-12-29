/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Commutator
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Growth from any intermediate length

An invertible letter gives strict growth of dimensions up to saturation.
We need the count from an arbitrary intermediate power, over arbitrary
fields. This is the growth argument of Sanz et al. (arXiv:0909.5347,
Theorem 1, case 2) in the linear-space setting.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {E : Type*} [Ring E] [Algebra F E] [Module.Finite F E]
  {S T : Submodule F E} {X Y : E} {k n N : ℕ}

omit [Module.Finite F E] in
private lemma shift_subset (hx : X ∈ S) (n : ℕ) :
    (S ^ n).map (mulLeft F X) ≤ S ^ (n + 1) := by
  rw [pow_succ']
  rintro _ ⟨Z, hz, rfl⟩
  exact Submodule.mul_mem_mul hx hz

/-- For a space with a unit, a plateau in dimension forces all later
dimensions to be constant. -/
theorem finrank_stable_of_isUnit (hx : X ∈ S) (hu : IsUnit X)
    (hs : finrank F (S ^ (n + 1) : Submodule F E) ≤ finrank F (S ^ n : Submodule F E))
    (k : ℕ) :
    finrank F (S ^ (n + k) : Submodule F E) = finrank F (S ^ n : Submodule F E) := by
  have he := Submodule.eq_of_le_of_finrank_le (shift_subset hx n)
    (by rwa [finrank_map_mulLeft _ hu])
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, ← Nat.add_assoc, ← finrank_map_mulLeft (S ^ (n + k)) hu]
    apply congrArg fun T : Submodule F E ↦ finrank F T
    apply le_antisymm _ (shift_subset hx _)
    rw [show n + k + 1 = n + 1 + k by omega, pow_add S (n + 1), ← he]
    intro Z hz
    refine Submodule.mul_induction_on hz
      (C := fun Z ↦ Z ∈ (S ^ (n + k)).map (mulLeft F X)) ?_
      (fun _ _ ha hb ↦ Submodule.add_mem _ ha hb)
    rintro _ ⟨A, ha, rfl⟩ B hb
    exact ⟨A * B, by rw [pow_add]; exact Submodule.mul_mem_mul ha hb, (mul_assoc _ _ _).symm⟩

/-- Strict growth at any proper power in the presence of an invertible
one-letter combination. -/
theorem finrank_lt_of_isUnit (hx : X ∈ S) (hu : IsUnit X) (hN : 0 < N) (he : S ^ N = ⊤)
    (hs : S ^ n ≠ ⊤) :
    finrank F (S ^ n : Submodule F E) < finrank F (S ^ (n + 1) : Submodule F E) := by
  by_contra! h
  have hf := finrank_stable_of_isUnit hx hu h N
  rw [Wielandt.submodule_pow_eq_top_of_le hN he (by omega : N ≤ n + N), finrank_top] at hf
  exact (Submodule.finrank_lt hs).ne hf.symm

/-- An intermediate word span of dimension `r` at length `n` leaves
at most `dim E − r` further steps. -/
theorem full_of_intermediate (hx : X ∈ S) (hu : IsUnit X) (hN : 0 < N) (he : S ^ N = ⊤)
    (hn : n ≤ k)
    (hk : finrank F E + n ≤ finrank F (S ^ n : Submodule F E) + k) :
    S ^ k = ⊤ := by
  have h (j : ℕ) (hj : n ≤ j) (hj' : S ^ j ≠ ⊤) :
      finrank F (S ^ n : Submodule F E) + j ≤ finrank F (S ^ j : Submodule F E) + n := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have hne : S ^ j ≠ ⊤ := by
        intro ht
        have hl := Submodule.finrank_mono (shift_subset hx j)
        rw [finrank_map_mulLeft _ hu, ht, finrank_top] at hl
        exact (Submodule.finrank_lt hj').not_ge hl
      have := ih hne
      have := finrank_lt_of_isUnit hx hu hN he hne
      omega
  by_contra hc
  have := h k hn hc
  have := Submodule.finrank_lt hc
  omega

end MPSTensor.WordGrowth
