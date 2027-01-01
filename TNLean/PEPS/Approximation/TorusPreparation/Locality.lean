/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Layer

/-!
# Locality of partial rotations

Changing a cycling region on a seam, and conjugating by any gate on
that seam, changes the rotation by a local unitary. No shape assumption
on the regions is required.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

open TorusExtension

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {q k : ℕ} [NeZero k] {S A B : Finset V} {u : EuclideanSpace ℂ (V → Fin q)}

variable {U W : Matrix (V → Fin q) (V → Fin q) ℂ}

/-- A unitary with an explicit upper bound on its support. -/
structure LocalGate (S : Finset V) (U : Matrix (V → Fin q) (V → Fin q) ℂ) : Prop where
  unitary : U ∈ unitaryGroup (V → Fin q) ℂ
  supported : U ∈ supportedOperators (Qudits V q) S

theorem LocalGate.mono (h : LocalGate A U) (ha : A ⊆ B) : LocalGate B U :=
  ⟨h.unitary, supportedOperators_mono ha h.supported⟩

theorem LocalGate.adjoint (h : LocalGate A U) : LocalGate A Uᴴ :=
  ⟨Unitary.star_mem h.unitary, star_mem h.supported⟩

theorem LocalGate.mul (h : LocalGate A U) (h' : LocalGate A W) : LocalGate A (U * W) :=
  ⟨mul_mem h.unitary h'.unitary, mul_mem h.supported h'.supported⟩

theorem LocalGate.commute (h : LocalGate A U) (h' : LocalGate B W) (hd : Disjoint A B) :
    Commute U W :=
  commute_of_mem_supportedOperators_of_disjoint h.supported h'.supported hd

theorem rotate_local (q k : ℕ) [NeZero k] (S : Finset V) :
    LocalGate (across (Fin k) S) (rotate q k S) := by
  refine ⟨rotate_unitary _ _ _, sitePermOp_mem_supportedOperators fun z hz ↦ ?_⟩
  exact partialPerm_off _ (mt mem_across.mpr hz)

theorem rotate_union (q k : ℕ) [NeZero k] (h : Disjoint A B) :
    rotate q k (A ∪ B) = rotate q k A * rotate q k B := by
  unfold rotate
  rw [sitePermOp_mul]
  congr 1
  ext ⟨i, v⟩
  all_goals
    by_cases hv : v ∈ B
    · simp [Equiv.Perm.mul_apply, partialPerm, hv, Finset.disjoint_right.mp h hv]
    · simp [Equiv.Perm.mul_apply, partialPerm, hv]

theorem rotate_split (q k : ℕ) [NeZero k] (A S : Finset V) :
    rotate q k A = rotate q k (A \ S) * rotate q k (A ∩ S) := by
  have hd : Disjoint (A \ S) (A ∩ S) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).2
  rw [← rotate_union q k hd, Finset.sdiff_union_inter]

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem across_subset (I : Type) [Fintype I] (h : A ⊆ B) : across I A ⊆ across I B :=
  fun _ hz ↦ mem_across.mpr (h (mem_across.mp hz))

end TNLean.PEPS.TorusPreparation
