/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import QICLean.Algebra.Module.Subquotient
public import TNLean.MPS.FundamentalTheorem.WordModule.WordModule

/-!
# Labelled invariant flags

The conclusion of the composition-series step of the multi-block asymmetric compression theorem
(`Notes/OpenProblemsTN/problems/p5_asymmetric_fundamental_theorem.tex`, §7.5, clauses (i)–(iii)
and (vii)): a chain of invariant subspaces of the word-algebra module whose steps are labelled
bijectively by the target slots `S` together with `z` further one-dimensional zero steps. Matched
steps have subquotients isomorphic to the corresponding blocks; unmatched steps are
one-dimensional with every generator acting as zero.

## Main definitions

* `MPSTensor.FlagData M S C`: the labelled flag.
-/

@[expose] public section

open MPTensor

namespace MPSTensor

open WordAlgebra

variable {α : Type*} {ι : Type*}

/-- The labelled invariant flag data of Theorem 7.7(i)–(iii). Steps `k : Fin r` of the chain
`H 0 ≤ ⋯ ≤ H r` are labelled bijectively by slots `s ∈ S` or by zero indices `t : Fin z`. -/
structure FlagData (M : Type*) [AddCommGroup M] [Module ℂ M] [Module (WordAlgebra α) M]
    [IsScalarTower ℂ (WordAlgebra α) M] (S : Finset ι) {D : ι → ℕ}
    (C : ∀ s, MPTensor α (Fin (D s))) where
  /-- number of steps -/
  r : ℕ
  /-- number of unmatched (zero) steps -/
  z : ℕ
  /-- the chain of invariant subspaces -/
  H : Fin (r + 1) → Submodule (WordAlgebra α) M
  H_zero : H 0 = ⊥
  H_last : H (Fin.last r) = ⊤
  H_mono : Monotone H
  /-- the step labels -/
  label : Fin r → ({s // s ∈ S} ⊕ Fin z)
  label_bijective : Function.Bijective label
  /-- matched steps carry the blocks -/
  matched : ∀ (k : Fin r) (s : {s // s ∈ S}), label k = Sum.inl s →
    Nonempty (Submodule.subquot (H k.castSucc) (H k.succ) ≃ₗ[WordAlgebra α] (C s).WordModule)
  /-- unmatched steps are one-dimensional -/
  unmatched_finrank : ∀ (k : Fin r) (t : Fin z), label k = Sum.inr t →
    Module.finrank ℂ (Submodule.subquot (H k.castSucc) (H k.succ)) = 1
  /-- every generator acts as zero on an unmatched step -/
  unmatched_smul : ∀ (k : Fin r) (t : Fin z), label k = Sum.inr t → ∀ (i : α)
    (x : Submodule.subquot (H k.castSucc) (H k.succ)), (ofWord [i] : WordAlgebra α) • x = 0

namespace FlagData

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (WordAlgebra α) M]
  [IsScalarTower ℂ (WordAlgebra α) M] {S : Finset ι} {D : ι → ℕ} {C : ∀ s, MPTensor α (Fin (D s))}

/-- The subquotient at step `k`. -/
abbrev step (F : FlagData M S C) (k : Fin F.r) : Type _ :=
  Submodule.subquot (F.H k.castSucc) (F.H k.succ)

end FlagData

end MPSTensor
