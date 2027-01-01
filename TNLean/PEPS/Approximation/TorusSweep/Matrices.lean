/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSweep.Projection
public import QICLean.ManyBody.Sites.Product.RetainedProduct
public import QICLean.ManyBody.Sites.Twirl
public import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# The filter as a supported matrix

Identify the operator product with QICLean's sweep on the reversed
word. Each factor retains the support of its effect.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.TorusSweep

variable {V ι : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {A : ι → Matrix (Config X) (Config X) ℂ} {J U : Finset V}
  {x y z u : EuclideanSpace ℂ (Config X)}
  {P O M : Matrix (Config X) (Config X) ℂ} {l : List ι}
  {S T : Finset ι} {d t : ℕ} {η ε δ γ β r μ : ℝ}

/-- The actions of a family of matrices on the Hilbert space. -/
noncomputable def actions (A : ι → Matrix (Config X) (Config X) ℂ) :=
  fun i ↦ toEuclideanCLM (𝕜 := ℂ) (A i)

theorem effects_of_matrices (h₀ : ∀ i, 0 ≤ A i) (h₁ : ∀ i, A i ≤ 1) :
    Effects (actions A) := by
  constructor
  · intro i
    simpa only [actions, map_zero] using toEuclideanCLM_le_toEuclideanCLM_iff.mpr (h₀ i)
  · intro i
    simpa only [actions, map_one] using toEuclideanCLM_le_toEuclideanCLM_iff.mpr (h₁ i)

theorem matrix_gate (h : M ≤ 1) :
    gate (toEuclideanCLM (𝕜 := ℂ) M) = toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (1 - M)) := by
  apply CFC.sqrt_unique
  · rw [← map_mul, CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr h), map_sub, map_one]
  · simpa only [map_zero] using
      toEuclideanCLM_le_toEuclideanCLM_iff.mpr (CFC.sqrt_nonneg (1 - M))

/-- The matrix in physical coordinates. -/
noncomputable def checks (A : ι → Matrix (Config X) (Config X) ℂ) (l : List ι) :=
  sweepProd (X := X) (fun i ↦ CFC.sqrt (1 - A i)) l.reverse

theorem checks_cons (A : ι → Matrix (Config X) (Config X) ℂ) (i : ι) (l : List ι) :
    checks A (i :: l) = CFC.sqrt (1 - A i) * checks A l := by
  rw [checks, List.reverse_cons, sweepProd_append, sweepProd, sweepProd, one_mul]
  rfl

theorem checks_action (h : ∀ i, A i ≤ 1) (l : List ι) :
    toEuclideanCLM (𝕜 := ℂ) (checks A l) = pass (actions A) l := by
  induction l with
  | nil => exact map_one _
  | cons i l ih =>
    rw [checks_cons, map_mul, ih, pass_cons, ← matrix_gate (h i)]
    rfl

theorem checks_norm (h₀ : ∀ i, 0 ≤ A i) (h₁ : ∀ i, A i ≤ 1) (l : List ι) :
    ‖checks A l‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, checks_action h₁]
  exact (effects_of_matrices h₀ h₁).pass_norm _

theorem checks_support (h : ∀ i ∈ l, A i ∈ supportedOperators X U) :
    checks A l ∈ supportedOperators X U := by
  induction l with
  | nil => exact one_mem _
  | cons i l ih =>
    rw [checks_cons]
    exact mul_mem (sqrt_mem_supportedOperators (sub_mem (one_mem _) (h i List.mem_cons_self)))
      (ih fun j hj ↦ h j (List.mem_cons_of_mem _ hj))

end TNLean.PEPS.TorusSweep
