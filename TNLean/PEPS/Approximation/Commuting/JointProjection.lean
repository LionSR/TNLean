/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Projection.CommutingProjectionProduct
public import QICLean.Algebra.Matrix.MatrixRankBaseChange
import QICLean.Algebra.Matrix.RankOneFactorization
import QICLean.Algebra.Matrix.RankOneSandwich

/-!
# Comparing joint eigenspaces near an observable

The product of commuting projections is their joint projection. An intervening
product can be removed from a matrix element when every factor fixes at least one
side. This yields exact decorrelation on a joint eigenline. It also gives a local
comparison principle for overlapping ground spaces whose constraints agree near
the observable.
-/

@[expose] public section

open Matrix Finset

namespace TNLean.PEPS.CommutingTorus

variable {ι κ X : Type*} [Fintype X] [DecidableEq X]

/-- Local tests are orthogonal projections and commute pairwise. -/
structure Compatible (P : ι → Matrix X X ℂ) : Prop where
  proj : ∀ i, IsStarProjection (P i)
  comm : ∀ i j, Commute (P i) (P j)

/-- Test all constraints once. For compatible tests, the order does not matter. -/
noncomputable def joint [Fintype ι] (P : ι → Matrix X X ℂ) : Matrix X X ℂ :=
  (univ.toList.map P).prod

variable {P : ι → Matrix X X ℂ} {Q : κ → Matrix X X ℂ}

private theorem commute_test_list (h : Compatible P) (i : ι) (l : List ι) :
    Commute (P i) (l.map P).prod := by
  apply Commute.list_prod_right
  intro A ha
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
  exact h.comm i j

private theorem test_mul_list (h : Compatible P) (i : ι) (l : List ι) (hi : i ∈ l) :
    P i * (l.map P).prod = (l.map P).prod := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [(h.proj _).isIdempotentElem.eq]
    · rw [(h.comm i j).eq, Matrix.mul_assoc, ih hi]

variable [Fintype ι] [Fintype κ]

theorem Compatible.isStarProjection (h : Compatible P) : IsStarProjection (joint P) := by
  apply IsStarProjection.list_prod
  · intro A ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact h.proj i
  · apply List.pairwise_of_forall_mem_list
    intro A ha B hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    exact h.comm i j

theorem Compatible.test_mul (h : Compatible P) (i : ι) : P i * joint P = joint P :=
  test_mul_list h i _ (by simp)

theorem Compatible.mul_test (h : Compatible P) (i : ι) : joint P * P i = joint P :=
  (commute_test_list h i _).eq.symm.trans (h.test_mul i)

/-- A vector passing all tests passes their product. -/
theorem joint_mulVec_of_forall {u : X → ℂ} (hu : ∀ i, P i *ᵥ u = u) :
    joint P *ᵥ u = u := by
  unfold joint
  induction (univ : Finset ι).toList with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ih, hu]

/-- The image of the product is exactly the common fixed space. -/
theorem Compatible.mem_range (h : Compatible P) {u : X → ℂ} :
    u ∈ (joint P).mulVecLin.range ↔ ∀ i, P i *ᵥ u = u := by
  constructor
  · rintro ⟨x, rfl⟩ i
    rw [mulVecLin_apply, mulVec_mulVec, h.test_mul]
  · exact fun hu ↦ ⟨u, joint_mulVec_of_forall hu⟩

/-- Between two matrices, remove a family of commuting projections that are individually
absorbed on the left or on the right. -/
theorem Compatible.remove (h : Compatible P) {A B : Matrix X X ℂ}
    (hab : ∀ i, A * P i = A ∨ P i * B = B) :
    A * joint P * B = A * B := by
  unfold joint
  induction (univ : Finset ι).toList with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    rcases hab i with hi | hi
    · rw [← Matrix.mul_assoc A, hi, ih]
    · rw [(commute_test_list h i l).eq, ← Matrix.mul_assoc A, Matrix.mul_assoc, hi, ih]

/-- A nonzero overlap certifies that the product does not annihilate the right vector. -/
theorem Compatible.mulVec_ne_zero (h : Compatible P) {u v : X → ℂ}
    (hvu : star v ⬝ᵥ u ≠ 0) (huv : ∀ i, P i *ᵥ u = u ∨ P i *ᵥ v = v) :
    joint P *ᵥ u ≠ 0 := by
  suffices star v ⬝ᵥ (joint P *ᵥ u) = star v ⬝ᵥ u from
    fun hz ↦ hvu (this.symm.trans (by rw [hz, dotProduct_zero]))
  unfold joint
  induction (univ : Finset ι).toList with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    rcases huv i with hi | hi
    · rw [(commute_test_list h i l).eq, ← mulVec_mulVec, hi, ih]
    · have hs : (P i)ᴴ = P i := (h.proj i).isSelfAdjoint
      have he : star v ᵥ* P i = star v := by
        rw [← hs, ← star_mulVec, hi]
      rw [← mulVec_mulVec, dotProduct_mulVec, he, ih]

omit [DecidableEq X] in
/-- Compression to a line is multiplication by the corresponding expectation. -/
theorem sandwich_of_rank_one {R : Matrix X X ℂ} (hr : R.rank = 1) (A : Matrix X X ℂ) :
    R * A * R = trace (A * R) • R := by
  obtain ⟨u, v, _, _, h⟩ := exists_eq_vecMulVec_of_rank_eq_one R hr
  rw [h, vecMulVec_mul_mul_vecMulVec_eq_trace_smul]

/-- Exact independence whenever each test misses at least one observable. -/
theorem Compatible.factor (h : Compatible P) (hr : (joint P).rank = 1)
    {A B : Matrix X X ℂ} (hab : ∀ i, Commute (P i) A ∨ Commute (P i) B) :
    trace (joint P * A * B) = trace (joint P * A) * trace (joint P * B) := by
  have hx : joint P * A * joint P * (B * joint P) = joint P * A * (B * joint P) := by
    apply h.remove
    intro i
    rcases hab i with hi | hi
    · left
      rw [Matrix.mul_assoc, ← hi.eq, ← Matrix.mul_assoc, h.mul_test]
    · right
      rw [← Matrix.mul_assoc, hi.eq, Matrix.mul_assoc, h.test_mul]
  rw [sandwich_of_rank_one hr A, smul_mul, ← Matrix.mul_assoc,
    sandwich_of_rank_one hr B, ← Matrix.mul_assoc,
    Matrix.mul_assoc (joint P) A B, sandwich_of_rank_one hr (A * B)] at hx
  rw [smul_smul] at hx
  have hne : joint P ≠ 0 := fun h0 ↦ by simp [h0] at hr
  have he := smul_left_injective ℂ hne hx
  rw [Matrix.mul_assoc, trace_mul_comm (joint P) (A * B),
    trace_mul_comm (joint P) A, trace_mul_comm (joint P) B, he]

/-- Coupled spaces have the same scalar compression of a local observable if the
two constraint families agree on every test that can affect the observable.
Only the product of their projections needs to be nonzero. -/
theorem Compatible.compression_eq (h : Compatible P) (g : Compatible Q)
    (hne : joint P * joint Q ≠ 0) {A : Matrix X X ℂ}
    (hp : ∀ i, Commute (P i) A ∨ ∃ j, P i = Q j)
    (hq : ∀ j, Commute (Q j) A ∨ ∃ i, Q j = P i)
    {a b : ℂ} (ha : joint P * A * joint P = a • joint P)
    (hb : joint Q * A * joint Q = b • joint Q) : a = b := by
  have hl : joint P * A * joint P * joint Q = joint P * A * joint Q := by
    apply h.remove
    intro i
    rcases hp i with hi | ⟨j, hj⟩
    · left
      rw [Matrix.mul_assoc, ← hi.eq, ← Matrix.mul_assoc, h.mul_test]
    · right
      rw [hj, g.test_mul]
  have hr : joint P * joint Q * (A * joint Q) = joint P * (A * joint Q) := by
    apply g.remove
    intro j
    rcases hq j with hj | ⟨i, hi⟩
    · right
      rw [← Matrix.mul_assoc, hj.eq, Matrix.mul_assoc, g.test_mul]
    · left
      rw [hi, h.mul_test]
  rw [ha, smul_mul, Matrix.mul_assoc] at hl
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (joint Q), hb, Matrix.mul_smul] at hr
  exact smul_left_injective ℂ hne (hl.trans hr.symm)

end TNLean.PEPS.CommutingTorus
