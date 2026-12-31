/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.Quadratic
public import QICLean.ManyBody.Sites.OneMagnon

/-!
# The one-particle subspace of the Jordan--Wigner representation

Creating a single particle from the vacuum gives the one-magnon embedding.
The restriction of a quadratic Hamiltonian to this subspace recovers the
original one-particle matrix exactly.
-/

@[expose] public section

noncomputable section

open Matrix SpinChain

namespace ManyBody.Fermion

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Creation at a site gives a single spin flip on the vacuum. -/
theorem creation_vacuum (i : V) :
    (annihilation i)ᴴ *ᵥ Pi.single (fun _ ↦ 0) 1 =
      Pi.single (singleDown i) 1 := by
  rw [mulVec_single_one]
  funext σ
  rw [col_apply, conjTranspose_annihilation, piKronecker_apply]
  have h (j : V) :
      (jordanWignerFactor i j)ᴴ (σ j) 0 = if σ j = singleDown i j then 1 else 0 := by
    unfold jordanWignerFactor singleDown
    generalize σ j = x
    rcases lt_trichotomy j i with hij | rfl | hij
    · fin_cases x <;> simp [hij, hij.ne, fermionSign]
    · fin_cases x <;> simp [qubitLowering]
    · fin_cases x <;> simp [not_lt_of_gt hij, hij.ne']
  simp only [h, Finset.prod_ite_zero, Finset.mem_univ, forall_const, ← funext_iff,
    Finset.prod_const_one, Pi.single_apply]

/-- The one-magnon embedding is creation in the given mode. -/
theorem create_vacuum (v : V → ℂ) :
    create v *ᵥ Pi.single (fun _ ↦ 0) 1 = oneMagnon v := by
  rw [create, sum_mulVec]
  funext σ
  simp only [smul_mulVec, creation_vacuum]
  simp [oneMagnon, Finset.sum_apply, Pi.single_apply]

/-- A covector annihilates one particle by evaluation, leaving the vacuum. -/
theorem destroy_oneMagnon (w v : V → ℂ) :
    destroy w *ᵥ oneMagnon v = (w ⬝ᵥ v) • Pi.single (fun _ ↦ 0) 1 := by
  have h := congrArg (fun A ↦ A *ᵥ Pi.single (fun _ ↦ 0) 1) (destroy_create_add w v)
  simpa only [add_mulVec, ← mulVec_mulVec, destroy_vacuum, mulVec_zero, add_zero,
    create_vacuum, smul_mulVec, one_mulVec] using h

/-- The restriction of a quadratic Hamiltonian to the one-particle
subspace is the original matrix, without any positivity assumption. -/
theorem quadratic_oneMagnon (A : Matrix V V ℂ) (v : V → ℂ) :
    quadratic A *ᵥ oneMagnon v = oneMagnon (A *ᵥ v) := by
  conv_lhs => rw [← Matrix.one_mul A, quadratic_mul, sum_mulVec]
  rw [← create_vacuum (A *ᵥ v), create, sum_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mulVec_mulVec, destroy_oneMagnon, mulVec_smul, smul_mulVec]
  have h : create ((1 : Matrix V V ℂ).col i) = (annihilation i)ᴴ := by
    simp [create, Matrix.one_apply, ite_smul]
  rw [h]
  rfl

end ManyBody.Fermion
