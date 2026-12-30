/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Graded.Heads
public import TNLean.MPS.Transfer.Primitivity.Growth.Graded.Cycles
import QICLean.Kraus.Wielandt.Shitov.PrefixSpans
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Period-sensitive stabilization of exact word spans

For a tuple on a `D`-dimensional space whose powers fill the corresponding
cyclic components eventually, every length from
`max (2D, ⌊D²/m⌋) - 1` on already has full span in its degree.

Project result.
-/

@[expose] public section

noncomputable section

open Module LinearMap Wielandt

namespace MPSTensor.WordGrowth.Graded

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {m n : ℕ} {S : Submodule F (End F V)}

/-- Period-sensitive threshold. Division is rounded down once after summing ranks. -/
def bound (D m : ℕ) : ℕ := max (2 * D) (D ^ 2 / m) - 1

/-- The threshold is nondecreasing in the dimension. -/
theorem bound_mono {a b : ℕ} (hab : a ≤ b) (m : ℕ) : bound a m ≤ bound b m :=
  Nat.sub_le_sub_right (max_le_max (Nat.mul_le_mul_left _ hab)
    (Nat.div_le_div_right (Nat.pow_le_pow_left hab _))) _

private theorem budget {D p h k : ℕ} (hm : 0 < m) (hp : h < p) (hle : p ≤ D)
    (hk : bound D m ≤ k) : h ≤ k ∧ max (2 * m) D * D < m * (p + (k - h) + 1) := by
  have hmax : max (2 * D) (D ^ 2 / m) ≤ k + 1 := by unfold bound at hk; omega
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hmax
  refine ⟨by omega, ?_⟩
  rcases le_total (2 * m) D with h | h
  · rw [max_eq_right h, ← pow_two, Nat.mul_comm m]
    exact (Nat.div_lt_iff_lt_mul hm).mp (by omega)
  · rw [max_eq_left h, Nat.mul_comm 2, Nat.mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_left (by omega) hm)

namespace Resolution

variable {ι : Type*} [LinearOrder ι] {A : ι → End F V} {w : List ι} {h : ℕ}
variable (r : Resolution (Submodule.span F (Set.range A)) m)

/-- Stabilization for a well-ordered alphabet, using its persistent heads. -/
theorem span_pow_eq_range [WellFoundedLT ι] (hd : 0 < finrank F V)
    (hk : bound (finrank F V) m ≤ n) :
    Submodule.span F (Set.range A) ^ n = range (r.proj n) := by
  classical
  obtain ⟨N, hN, he⟩ := r.identity_after 1
  have hcol := columns_of_one hN he
  obtain ⟨h, hf, hp, hs⟩ := exists_steady_heads hd hcol
  obtain ⟨hle, hb⟩ := budget r.pos hp (card_persistentPrefixes_le A h) hk
  let : Fintype (Head A h) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hb
  choose a f _ _ ht using exists_head_transition hcol hs
  rw [← Nat.add_sub_of_le hle]
  apply r.eq_of_heads (h := h)
  have hc := Nat.mul_le_mul_left (max (2 * m) (finrank F V))
    (sum_rank_headMap_le (Finset.univ : Finset (Head A h)))
  intro i
  exact r.saturated f (fun j ↦ A (a j))
    (fun j ↦ Submodule.subset_span (Set.mem_range_self (a j))) ht Finset.univ
    (fun _ _ ↦ Finset.mem_univ _) _ (by rw [Finset.card_univ]; exact hc.trans_lt hb)
    i (Finset.mem_univ _)

/-- Uniform stabilization of exact powers for any cyclic resolution. The
generating subspace can have arbitrary dimension over an arbitrary field. -/
theorem pow_eq_range (r : Resolution S m) (hd : 0 < finrank F V)
    (hk : bound (finrank F V) m ≤ n) : S ^ n = range (r.proj n) := by
  let b := Module.finBasis F S
  let A := S.subtype ∘ b
  have he : Submodule.span F (Set.range A) = S := by
    rw [show A = S.subtype ∘ b from rfl, Set.range_comp, ← Submodule.map_span,
      b.span_eq, Submodule.map_top, Submodule.range_subtype]
  revert r
  rw [← he]
  exact fun r ↦ r.span_pow_eq_range hd hk

end Resolution

end MPSTensor.WordGrowth.Graded
