/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corners.Closure
import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Short
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The three-block algebra is nonscalar

If every path through three distinct blocks vanished, an edge would
kill every product applied to the third block. Indeed a diagonal
letter can move past the edge at the cost of a commutator in the
same block. Another edge either misses it, traverses all three
blocks, or gives a shorter product with the same obstruction.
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

variable [CharZero F] {s : Split (lieNormalizer T)} {i j k : Fin 3} {Z : End F V}

omit [Module.Finite F V] [CharZero F] in
private theorem no_path (h : (commutant s.algebra).toSubmodule = ⊤)
    (hx : s.Edge i j X) (hy : s.Edge j k Y) (hik : i ≠ k) : X * Y = 0 := by
  have hm : X * Y ∈ s.algebra := (show X * Y ∈ (1 ⊔ s.paths : Submodule F (End F V)) from
    Submodule.mem_sup_right (Path.pair hx hy hik).mem)
  have hh := swap hm (show s.p i ∈ (commutant s.algebra).toSubmodule from
    h.symm ▸ Submodule.mem_top)
  rwa [← mul_assoc _ X, hx.left, mul_assoc, hy.kill_right hik.symm, mul_zero, eq_comm] at hh

omit [Module.Finite F V] in
private theorem blocked (h : (commutant s.algebra).toSubmodule = ⊤)
    (n : ℕ) (hy : Y ∈ lieNormalizer T ^ n) (hx : s.Edge i j X)
    (hi : i ≠ k) (hj : j ≠ k) : X * (Y * s.p k) = 0 := by
  induction n generalizing i j X Y with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span] at hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_mul_assoc, one_mul, mul_smul_comm, hx.kill_right hj, smul_zero]
  | succ n ih =>
    rw [pow_succ'] at hy
    refine Submodule.mul_induction_on hy
      (C := fun Y ↦ X * (Y * s.p k) = 0) (fun U hu W hw ↦ ?_)
      (fun U W h₁ h₂ ↦ by rw [add_mul, mul_add, h₁, h₂, add_zero])
    rw [mul_assoc U, ← mul_assoc]
    let K := ker ((mulRight F (W * s.p k)).comp (mulLeft F X))
    suffices lieNormalizer T ≤ K from this hu
    refine s.induction ?_ ?_
    · intro A ha hc
      have hh := ih hw (hx.bracket ha hc) hi hj
      rw [sub_mul, mul_assoc A X, ih hw hx hi hj, mul_zero, zero_sub, neg_eq_zero] at hh
      exact hh
    intro a b A ha
    change X * A * (W * s.p k) = 0
    by_cases he : j = a
    · subst a
      by_cases hb : b = k
      · subst b
        rw [no_path h hx ha hi, zero_mul]
      rw [mul_assoc, ih hw ha hj hb, mul_zero]
    rw [hx.zero_mul ha he, zero_mul]

omit [Module.Finite F V] in
private theorem zero_edge (h : (commutant s.algebra).toSubmodule = ⊤)
    (he : lieNormalizer T ^ N = ⊤) (hx : s.Edge i j X) : X = 0 := by
  obtain ⟨k, hi, hj⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
    exact (by decide : ∀ i j : Fin 3, ∃ k : Fin 3, i ≠ k ∧ j ≠ k) i j
  obtain ⟨v, hv⟩ : ∃ v, s.p k v ≠ 0 := by
    by_contra! hc
    exact s.ne k (LinearMap.ext hc)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F hv
  apply LinearMap.ext
  intro w
  have hh := blocked h N (Y := f.smulRight w) (by rw [he]; exact Submodule.mem_top) hx hi hj
  simpa [hf] using LinearMap.congr_fun hh v

/-- A Lie normalizer generating all operators forces the path algebra
to have a proper commutant. -/
theorem nonscalar [IsAlgClosed F] (s : Split (lieNormalizer T))
    (he : lieNormalizer T ^ N = ⊤) : (commutant s.algebra).toSubmodule ≠ ⊤ := by
  intro h
  have hh : lieNormalizer T ≤ ker (sylvester (F := F) (s.p 0) (s.p 0)) := by
    refine s.induction (fun X _ hc ↦ mem_ker.mpr (sub_eq_zero.mpr (hc 0))) ?_
    intro i j X hx
    rw [zero_edge h he hx]
    exact Submodule.zero_mem _
  obtain ⟨a, ha⟩ := Regular.scalar_of_commute (X := s.p 0) he fun Y hy ↦
    sub_eq_zero.mp (mem_ker.mp (hh hy))
  have hz := s.orth 0 1 (by decide)
  rw [ha, smul_mul_assoc, one_mul, smul_eq_zero] at hz
  exact s.ne 0 (by rw [ha, hz.resolve_right (s.ne 1), zero_smul])

end Split

end MPSTensor.WordGrowth.Corners
