/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.LieIdeal
public import TNLean.MPS.Transfer.Primitivity.Growth.SimpleRoot
import TNLean.MPS.Transfer.Primitivity.Growth.Singular
import TNLean.MPS.Transfer.Primitivity.Growth.UnitGrowth
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# The companion length for a space with a corank-one letter

At `D(D−1)+1` the exact word span already acts transitively on nonzero
vectors. It contains the kernel of the trace, so the injectivity length
can exceed this bound by at most one step. The only possible obstruction
at the threshold is the simultaneous vanishing of all periodic amplitudes.

Project result for the two indices of arXiv:0909.5347, Theorem 1.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}
variable {k : ℕ}

/-- A proper power containing the traceless space fills up in one more
step in the presence of a unit. -/
theorem full_succ_of_trace_ker_le (hx : X ∈ S) (hu : IsUnit X) (hN : 0 < N)
    (he : S ^ N = ⊤) (ht : ker (trace F V) ≤ S ^ n) : S ^ (n + 1) = ⊤ := by
  refine full_of_intermediate hx hu hN he (Nat.le_succ n) ?_
  have hr := (trace F V).finrank_range_add_finrank_ker
  have hl := Submodule.finrank_le (range (trace F V))
  rw [finrank_self] at hl
  change finrank F (range (trace F V)) + finrank F (ker (trace F V)) = finrank F (End F V) at hr
  have : finrank F (ker (trace F V)) ≤ finrank F (S ^ n : Submodule F (End F V)) :=
    Submodule.finrank_mono ht
  omega

/-- A one-dimensional kernel taken into the image of the singular
letter by a unit saves the full `D−2` steps. -/
theorem full_of_nullity_defect (hd : 2 ≤ finrank F V)
    (hN : 0 < N) (he : S ^ N = ⊤) (hx : X ∈ S) (hr : finrank F (ker X) = 1)
    (hy : Y ∈ S) (hu : IsUnit Y) (hxy : (ker X).map Y ≤ range X)
    (hk : finrank F V * (finrank F V - 1) + 1 ≤ k) : S ^ k = ⊤ := by
  apply full_of_defect hd hN he hx hy hu le_rfl hxy
  rw [hr, Nat.sub_mul]
  have := Nat.mul_le_mul_right (finrank F V - 1) hd
  omega

/-- A corank-one combination implies that the Lie normalizer of the
word space at or above the companion length is full. -/
theorem lie_eq_top_of_nullity_one [CharZero F] (hd : 2 ≤ finrank F V)
    (hN : 0 < N) (he : S ^ N = ⊤) (hx : X ∈ S) (hr : finrank F (ker X) = 1)
    (hk : finrank F V * (finrank F V - 1) + 1 ≤ k) :
    lieNormalizer (S ^ k) = ⊤ := by
  suffices S ^ k = ⊤ ∨ lieNormalizer (S ^ k) = ⊤ by
    rcases this with hh | hh
    · rw [hh]
      exact top_unique fun _ _ _ _ ↦ Submodule.mem_top
    exact hh
  by_cases hs : ∃ B ∈ S, IsUnit B
  · obtain ⟨Y, hy, hu⟩ := hs
    let B := hu.unit
    have hb : B.val ∈ S := hy
    by_cases hxy : (ker X).map B.val ≤ range X
    · exact Or.inl (full_of_nullity_defect hd hN he hx hr hb hu hxy hk)
    obtain ⟨n, hn, hle, hh⟩ := exists_normalized_power hy hu hk
    have hnrm : IsNormalizedBy (S ^ n) S := hh
    have hl := hnrm.lie_eq_top_of_simple hb hx he hr hxy
    rcases hle.eq_or_lt with h | h
    · exact Or.inr (h ▸ hl)
    have hp : (S ^ n) ^ N = ⊤ := by
      rw [← pow_mul]
      exact Wielandt.submodule_pow_eq_top_of_le hN he (Nat.le_mul_of_pos_left _ hn)
    have ht := trace_ker_le_of_lieNormalizer_eq_top hd hp hl
    exact Or.inl (Wielandt.submodule_pow_eq_top_of_le (Nat.succ_pos n)
      (full_succ_of_trace_ker_le hy hu hN he ht) h)
  push Not at hs
  exact Or.inl (full_of_no_units hd hN he hs hk)

/-- Every traceless operator occurs at the companion length if there is
a letter of nullity one. -/
theorem trace_ker_le_of_nullity_one [CharZero F] (hd : 2 ≤ finrank F V)
    (hN : 0 < N) (he : S ^ N = ⊤) (hx : X ∈ S) (hr : finrank F (ker X) = 1)
    (hk : finrank F V * (finrank F V - 1) + 1 ≤ k) :
    ker (trace F V) ≤ S ^ k := by
  have hp : (S ^ k) ^ N = ⊤ := by
    rw [← pow_mul]
    exact Wielandt.submodule_pow_eq_top_of_le hN he (Nat.le_mul_of_pos_left _ (by omega))
  exact trace_ker_le_of_lieNormalizer_eq_top hd hp
    (lie_eq_top_of_nullity_one hd hN he hx hr hk)

/-- Sharp vector spreading from a corank-one letter. -/
theorem transitive_of_nullity_one [CharZero F] (hd : 2 ≤ finrank F V)
    (hN : 0 < N) (he : S ^ N = ⊤) (hx : X ∈ S) (hr : finrank F (ker X) = 1)
    (hk : finrank F V * (finrank F V - 1) + 1 ≤ k) {v : V} (hv : v ≠ 0) (w : V) :
    ∃ Y ∈ S ^ k, Y v = w := by
  have hp : (S ^ k) ^ N = ⊤ := by
    rw [← pow_mul]
    exact Wielandt.submodule_pow_eq_top_of_le hN he (Nat.le_mul_of_pos_left _ (by omega))
  exact transitive_of_lieNormalizer_eq_top hd hp (lie_eq_top_of_nullity_one hd hN he hx hr hk)
    hv w

/-- In the corank-one case a single word combination of nonzero trace
completes the span at the companion length. -/
theorem full_of_nullity_one_of_trace [CharZero F] (hd : 2 ≤ finrank F V)
    (hN : 0 < N) (he : S ^ N = ⊤) (hx : X ∈ S) (hr : finrank F (ker X) = 1)
    (hk : finrank F V * (finrank F V - 1) + 1 ≤ k)
    (hy : Y ∈ S ^ k) (ht : trace F V Y ≠ 0) : S ^ k = ⊤ := by
  have hl := trace_ker_le_of_nullity_one hd hN he hx hr hk
  apply top_unique
  intro Z _
  apply (S ^ k).sub_mem_iff_left ((S ^ k).smul_mem (trace F V Z / trace F V Y) hy) |>.mp
  apply hl
  rw [mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ht, sub_self]

/-- One additional letter suffices unconditionally for full span. -/
theorem full_succ_of_nullity_one [CharZero F] (hd : 2 ≤ finrank F V)
    (hN : 0 < N) (he : S ^ N = ⊤) (hx : X ∈ S) (hr : finrank F (ker X) = 1)
    (hk : finrank F V * (finrank F V - 1) + 1 ≤ k) : S ^ (k + 1) = ⊤ := by
  by_cases hs : ∃ B ∈ S, IsUnit B
  · obtain ⟨B, hb, hu⟩ := hs
    exact full_succ_of_trace_ker_le hb hu hN he (trace_ker_le_of_nullity_one hd hN he hx hr hk)
  push Not at hs
  exact full_of_no_units hd hN he hs (by omega)

end MPSTensor.WordGrowth
