/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corners.Projections
import Mathlib.Algebra.BigOperators.Fin

/-!
# The three-by-three blocks of a Lie normalizer

Commutators with two complementary projections isolate off-diagonal
blocks. Composing two consecutive blocks with distinct endpoints is
then itself a commutator. The diagonal part acts by derivations on
each of these block spaces.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Corners

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

namespace Split

variable (s : Split (lieNormalizer T)) {i j k : Fin 3} {Z : End F V}

omit [Module.Finite F V]

/-- An element of one off-diagonal block of the Lie normalizer. -/
structure Edge (i j : Fin 3) (X : End F V) : Prop where
  ne : i ≠ j
  mem : X ∈ lieNormalizer T
  left : s.p i * X = X
  right : X * s.p j = X

variable {s}

/-- A mismatched projection kills a block on the left. -/
theorem Edge.kill_left (hx : s.Edge i j X) (h : k ≠ i) : s.p k * X = 0 := by
  rw [← hx.left, ← mul_assoc, s.orth k i h, zero_mul]

/-- A mismatched projection kills a block on the right. -/
theorem Edge.kill_right (hx : s.Edge i j X) (h : j ≠ k) : X * s.p k = 0 := by
  rw [← hx.right, mul_assoc, s.orth j k h, mul_zero]

/-- The product of blocks with mismatched middle indices vanishes. -/
theorem Edge.zero_mul {l : Fin 3} (hx : s.Edge i j X) (hy : s.Edge k l Y) (h : j ≠ k) :
    X * Y = 0 := by
  rw [← hx.right, mul_assoc, hy.kill_left h, mul_zero]

/-- A two-edge product with different endpoints is one edge. -/
theorem Edge.join (hx : s.Edge i j X) (hy : s.Edge j k Y) (h : i ≠ k) :
    s.Edge i k (X * Y) := by
  refine ⟨h, ?_, by rw [← mul_assoc, hx.left], by rw [mul_assoc, hy.right]⟩
  have hm := commutator_mem_lieNormalizer hx.mem hy.mem
  rwa [hy.zero_mul hx h.symm, sub_zero] at hm

/-- Commuting with a block-diagonal element preserves each edge space. -/
theorem Edge.bracket (hx : s.Edge i j X) (hz : Z ∈ lieNormalizer T)
    (hc : ∀ a, s.p a * Z = Z * s.p a) : s.Edge i j (Z * X - X * Z) := by
  refine ⟨hx.ne, commutator_mem_lieNormalizer hz hx.mem, ?_, ?_⟩
  · rw [mul_sub, ← mul_assoc, hc i, mul_assoc, hx.left, ← mul_assoc, hx.left]
  rw [sub_mul, mul_assoc, hx.right, mul_assoc, ← hc j, ← mul_assoc, hx.right]

variable (s)

/-- The individual off-diagonal blocks of a normalizer element
remain in the normalizer. -/
theorem block [CharZero F] (hx : X ∈ lieNormalizer T) (h : i ≠ j) :
    s.Edge i j (s.p i * X * s.p j) := by
  refine ⟨h, ?_, by rw [← mul_assoc, ← mul_assoc, s.idem], by rw [mul_assoc, s.idem]⟩
  let L := lieNormalizer T
  let A := s.p i * X * s.p j
  let C := s.p j * X * s.p i
  have hm : A + C ∈ L := by
    have hv := commutator_mem_lieNormalizer (s.mem i)
      (commutator_mem_lieNormalizer hx (s.mem j))
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, s.orth i j h, zero_mul, sub_zero,
      mul_assoc X, s.orth j i h.symm, mul_zero, zero_sub, sub_neg_eq_add] at hv
    exact hv
  have hsub : A - C ∈ L := by
    have hv := commutator_mem_lieNormalizer (s.mem i) hm
    unfold A C at hv
    rw [mul_add, add_mul, ← mul_assoc, ← mul_assoc, s.idem, ← mul_assoc, ← mul_assoc,
      s.orth i j h, zero_mul, zero_mul, add_zero, mul_assoc (s.p i * X),
      s.orth j i h.symm, mul_zero, zero_add, mul_assoc (s.p j * X), s.idem] at hv
    exact hv
  apply (L.smul_mem_iff (two_ne_zero : (2 : F) ≠ 0)).mp
  rw [two_smul]
  exact (show A + C + (A - C) = A + A by abel) ▸ L.add_mem hm hsub

/-- Check a linear inclusion on the diagonal part and on single
off-diagonal blocks. -/
theorem induction [CharZero F] {U : Submodule F (End F V)}
    (hd : ∀ X ∈ lieNormalizer T, (∀ i, s.p i * X = X * s.p i) → X ∈ U)
    (he : ∀ i j X, s.Edge i j X → X ∈ U) : lieNormalizer T ≤ U := by
  classical
  intro X hx
  let D := ∑ i, s.p i * X * s.p i
  let R := ∑ i, ∑ j ∈ Finset.univ.erase i, s.p i * X * s.p j
  have hr (W : Submodule F (End F V)) (hw : ∀ i j X, s.Edge i j X → X ∈ W) : R ∈ W :=
    W.sum_mem fun i _ ↦ W.sum_mem fun j hj ↦ hw i j _
      (s.block hx (Finset.mem_erase.mp hj).1.symm)
  have hsum : D + R = X := by
    unfold D R
    rw [← Finset.sum_add_distrib]
    have hh (i : Fin 3) : s.p i * X * s.p i +
        (∑ j ∈ Finset.univ.erase i, s.p i * X * s.p j) = s.p i * X := by
      rw [Finset.add_sum_erase _ (fun j ↦ s.p i * X * s.p j) (Finset.mem_univ i),
        ← Finset.mul_sum, s.total, mul_one]
    simp_rw [hh]
    rw [← Finset.sum_mul, s.total, one_mul]
  have hm : D ∈ lieNormalizer T :=
    ((lieNormalizer T).add_mem_iff_left (hr _ (fun _ _ _ h ↦ h.mem))).mp (hsum.symm ▸ hx)
  have hc (i : Fin 3) : s.p i * D = D * s.p i := by
    unfold D
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [← mul_assoc, ← mul_assoc, s.idem, mul_assoc (s.p i * X), s.idem]
    · intro j _ hji
      rw [mul_assoc, s.orth j i hji, mul_zero]
    · intro j _ hji
      rw [← mul_assoc, ← mul_assoc, s.orth i j hji.symm, zero_mul, zero_mul]
  exact hsum ▸ U.add_mem (hd D hm hc) (hr U he)

end Split

end MPSTensor.WordGrowth.Corners
