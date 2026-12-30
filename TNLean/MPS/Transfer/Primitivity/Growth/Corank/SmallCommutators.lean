/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corank.TracePairing
public import TNLean.MPS.Transfer.Primitivity.Growth.NullityOne
import TNLean.MPS.Transfer.Primitivity.Growth.RankPencil
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Small commutators forced by failure at the companion length

Set `K = D(D−1)+1` and assume `S` has a full power and contains a
corank-one letter. If `S^K` is proper then all its traces vanish.
At each earlier positive length some unit must separate the shifts.
Pairing complementary lengths then bounds `dim [X,S^j]` by `j`,
even for singular `X`, by specialization.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Corank

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

variable {k j : ℕ}

private lemma perturb_separator [Infinite F] (hx : X ∈ S) (hy : Y ∈ S) (hu : IsUnit Y)
    (s : Finset ℕ) (hs : ∀ i ∈ s, Separates S Y Y i) (j : ℕ) :
    ∃ B ∈ S, IsUnit B ∧ (∀ i ∈ s, Separates S B B i) ∧
      finrank F ((S ^ j).map (sylvester (F := F) X X)) ≤
        finrank F ((S ^ j).map (sylvester (F := F) B B)) := by
  let bad (i : ℕ) := {t : F | IsUnit (t • Y - X) ∧ ¬ Separates S (t • Y - X) (t • Y - X) i}
  let f (Z : End F V) := (sylvester (F := F) Z Z).domRestrict (S ^ j)
  have hb := s.finite_toSet.biUnion (t := bad) fun i hi ↦ finite_lose_shift X hu (hs i hi)
  obtain ⟨t, ht⟩ := ((hb.union (finite_not_isUnit hu X)).union
    (finite_rank_drop_const (f Y) (f X))).exists_notMem
  have ht' : IsUnit (t • Y - X) := not_not.mp fun h ↦ ht (.inl (.inr h))
  refine ⟨_, S.sub_mem (S.smul_mem t hy) hx, ht', ?_, ?_⟩
  · intro i hi
    by_contra h
    exact ht (.inl (.inl (Set.mem_iUnion₂.mpr ⟨i, hi, ht', h⟩)))
  · have he : f (t • Y - X) = t • f Y - f X := by
      apply LinearMap.ext
      intro A
      change (t • Y - X) * A.val - A.val * (t • Y - X) =
        t • (Y * A.val - A.val * Y) - (X * A.val - A.val * X)
      rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
      abel
    have hr : finrank F (range (f X)) ≤ finrank F (range (t • f Y - f X)) :=
      le_of_not_gt fun h ↦ ht (.inr h)
    rw [← he] at hr
    unfold f at hr
    rwa [range_domRestrict, range_domRestrict] at hr

/-- A long sequence of separating shifts and vanishing trace at the
last length force linearly small commutators at all earlier powers. -/
theorem small_commutators_of_trace [Infinite F] (hx : X ∈ S) (hy : Y ∈ S)
    (hu : IsUnit Y) (hk : finrank F V * (finrank F V - 1) + 1 ≤ k)
    (ht : S ^ k ≤ ker (trace F V))
    (hs : ∀ i, 0 < i → i < k → ∃ B ∈ S, IsUnit B ∧ Separates S B B i)
    (j : ℕ) : finrank F ((S ^ j).map (sylvester (F := F) X X)) ≤ j := by
  by_cases hj : j < k
  · let s := (Finset.range (k - j - 1)).image Nat.succ
    have hmem (i : ℕ) (hi : i ∈ s) : 0 < i ∧ i < k - j := by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
      have := Finset.mem_range.mp hm
      omega
    obtain ⟨A, ha, hau, has⟩ := exists_common_separator hy hu s (fun i hi ↦
      hs i (hmem i hi).1 ((hmem i hi).2.trans_le (Nat.sub_le _ _)))
    obtain ⟨B, hb, hbu, hbs, hr⟩ := perturb_separator hx ha hau s has j
    have hl := card_separates_le_shiftDim hb hb hbu s hbs (k - j) fun i hi ↦ (hmem i hi).2
    rw [show s.card = k - j - 1 by simp [s, Finset.card_image_of_injective _ Nat.succ_injective]]
      at hl
    have hh := (commutator_add_shiftDim_le S B (j := j) (n := k - j)
      (by rwa [Nat.add_sub_of_le hj.le])).trans (finrank_commutator_le B)
    omega
  exact (Submodule.finrank_mono map_le_range).trans ((finrank_commutator_le X).trans (by omega))

/-- Applying the trace count at a putative failure of the companion
bound in the corank-one case. -/
theorem small_commutators [CharZero F] (hd : 2 ≤ finrank F V)
    (hN : 0 < N) (he : S ^ N = ⊤) (hx : X ∈ S) (hr : finrank F (ker X) = 1)
    (hy : Y ∈ S) (hu : IsUnit Y) (hxy : ¬ (ker X).map Y ≤ range X)
    (hk : finrank F V * (finrank F V - 1) + 1 ≤ k) (hfail : S ^ k ≠ ⊤)
    (j : ℕ) : finrank F ((S ^ j).map (sylvester (F := F) X X)) ≤ j := by
  refine small_commutators_of_trace hx hy hu hk ?_ ?_ j
  · exact fun _ ha ↦ mem_ker.mpr (not_not.mp fun ht ↦
      hfail (full_of_nullity_one_of_trace hd hN he hx hr hk ha ht))
  intro i hi hlt
  by_contra! hc
  have hnorm : IsNormalizedBy (S ^ i) S := fun B hb hbu ↦ not_not.mp (hc B hb hbu)
  have hl := hnorm.lie_eq_top_of_simple (B := hu.unit) hy hx he hr hxy
  have hp : (S ^ i) ^ N = ⊤ := by
    rw [← pow_mul]
    exact Wielandt.submodule_pow_eq_top_of_le hN he (Nat.le_mul_of_pos_left _ hi)
  exact hfail (Wielandt.submodule_pow_eq_top_of_le (Nat.succ_pos i)
    (full_succ_of_trace_ker_le hy hu hN he (trace_ker_le_of_lieNormalizer_eq_top hd hp hl)) hlt)

end MPSTensor.WordGrowth.Corank
