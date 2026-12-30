/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Long.Ranges
import TNLean.MPS.Transfer.Primitivity.Growth.Corners.Factors
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Single insertions span the early word spaces

At successive early lengths conjugation must contribute a new
position, by separation. Together with the reference power these
positions already give the right dimension. In particular the first
return has an expansion with at most one additional letter per word.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Long

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

open Regular Pencil

variable {B : (End F V)ˣ} {D i j k m : ℕ}

namespace Pair

variable (p : Pair S B X D N)
include p

omit [Module.Finite F V] in
/-- The square-zero generator is independent of the reference. -/
theorem independent (a : F) : B.val * X ≠ a • B.val := by
  intro he
  have hx : X = a • (1 : End F V) := B.isUnit.mul_left_cancel (by
    rw [mul_smul_comm, mul_one, he])
  apply p.nonzero
  have hh := p.adjacent
  rw [hx, atPos, pow_one, map_smul, show turn B 1 = 1 by simp [turn_apply],
    smul_mul_assoc, one_mul, smul_smul] at hh
  have : Nontrivial (End F V) := nontrivial_of_ne _ _ p.nonzero
  have hz := (smul_eq_zero.mp hh).resolve_right one_ne_zero
  rw [hx, (mul_self_eq_zero.mp hz), zero_smul]

/-- Every letter is a linear combination of the two generators. -/
theorem span [IsAlgClosed F] (Y : End F V) (hy : Y ∈ S) :
    ∃ a b : F, Y = a • B.val + b • (B.val * X) := by
  have : Nontrivial (End F V) := nontrivial_of_ne _ _ p.nonzero
  exact plane (two p.toSeparated) p.letter B.isUnit.ne_zero (mem_one.mp p.mem) p.independent hy

omit [Module.Finite F V] in
/-- Each single insertion is available from its first possible length. -/
theorem available (hi : i < j) : atPos B X i ∈ layer S B j :=
  layer_mono p.letter hi (p.translate p.mem i)

/-- In the minimal-growth range, single insertions and the reference
power span the whole layer. -/
theorem single [IsAlgClosed F] (hn : n + 1 < D) (hy : Y ∈ layer S B n) :
    ∃ (a : F) (b : ℕ → F), Y = a • 1 + ∑ i ∈ Finset.range n, b i • atPos B X i := by
  induction n generalizing Y with
  | zero =>
    rw [layer_zero, Submodule.one_eq_span] at hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨a, 0, by simp⟩
  | succ n ih =>
    have ho : atPos B X n ∉ layer S B n := by
      intro hc
      by_cases hn0 : n = 0
      · rw [hn0, atPos_zero, layer_zero, Submodule.one_eq_span] at hc
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hc
        exact p.independent a (by rw [mul_smul_comm, mul_one])
      have hm := Nat.le_mul_of_pos_right D (by omega : 0 < D - 1)
      apply flag_not_le (p.shift n (by omega) (by omega))
      rintro _ ⟨Z, hz, rfl⟩
      rw [diff_apply]
      refine Submodule.sub_mem _ ?_ hz
      obtain ⟨a, b, rfl⟩ := ih (by omega) hz
      rw [map_add, map_smul, show turn B 1 = 1 by simp [turn_apply], map_sum]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (identity_mem p.letter n))
        (Submodule.sum_mem _ fun i hi ↦ ?_)
      rw [map_smul, show turn B (atPos B X i) = atPos B X (i + 1) by
        rw [atPos, atPos, pow_succ', mul_apply_eq_comp]]
      apply Submodule.smul_mem
      rcases (show i + 1 ≤ n from Finset.mem_range.mp hi).eq_or_lt with he | he
      · rwa [he]
      exact p.available he
    have he : layer S B n ⊔ Submodule.span F {atPos B X n} = layer S B (n + 1) := by
      apply Submodule.eq_of_le_of_finrank_le (sup_le (layer_step p.letter n)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (p.available (Nat.lt_succ_self n))))
      rw [Submodule.finrank_sup_span_singleton ho, Corners.dim_layer, Corners.dim_layer,
        early p.toSeparated hn, early p.toSeparated (by omega)]
    obtain ⟨Z, hz, _, hq, rfl⟩ := Submodule.mem_sup.mp (he.ge hy)
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hq
    obtain ⟨a, b, rfl⟩ := ih (by omega) hz
    refine ⟨a, fun i ↦ if i = n then t else b i, ?_⟩
    simp only [Finset.sum_range_succ, ↓reduceIte, add_assoc]
    congr 2
    exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_range.mp hi).ne]

end Pair

/-- The expansion of the first return in divided coordinates. -/
theorem First.expansion [CharZero F] [IsAlgClosed F] (h : First S B X D N m) :
    ∃ (a : F) (b : ℕ → F),
      atPos B X m * X = a • 1 + ∑ i ∈ Finset.range (m + 1), b i • atPos B X i := by
  apply h.single h.small
  -- The first letter is shifted by the entire length on its right.
  have hu := product_mem h.mem (layer_mono h.letter h.pos_m h.mem)
  rw [Nat.add_comm 1] at hu
  exact hu

end MPSTensor.WordGrowth.Long
