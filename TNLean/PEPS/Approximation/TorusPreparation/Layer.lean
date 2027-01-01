/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Parallel
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Replicated circuits and cyclic overlaps

Keep the layer as an ordered product of local gates. Later one
can route the gates separately and bound their supports.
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

variable {J : Type} {l : List J} {G : J → Matrix (V → Fin q) (V → Fin q) ℂ}

/-- Replicate a circuit one gate at a time. -/
noncomputable def layer (I : Type) [Fintype I] [DecidableEq I] (l : List J)
    (G : J → Matrix (V → Fin q) (V → Fin q) ℂ) :=
  (l.map fun j ↦ parallel I (G j)).prod

theorem layer_unitary (I : Type) [Fintype I] [DecidableEq I]
    (h : ∀ j ∈ l, G j ∈ unitaryGroup (V → Fin q) ℂ) :
    layer I l G ∈ unitaryGroup (I × V → Fin q) ℂ := by
  refine list_prod_mem ?_
  intro M hM
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hM
  exact parallel_unitary I (h j hj)

theorem layer_support (I : Type) [Fintype I] [DecidableEq I]
    (h : ∀ j ∈ l, G j ∈ supportedOperators (Qudits V q) S) :
    layer I l G ∈ supportedOperators (Qudits (I × V) q) (across I S) := by
  refine list_prod_mem ?_
  intro M hM
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hM
  exact parallel_support I (h j hj)

theorem layer_action (I : Type) [Fintype I] [DecidableEq I] (l : List J)
    (G : J → Matrix (V → Fin q) (V → Fin q) ℂ) (u : EuclideanSpace ℂ (V → Fin q)) :
    toEuclideanLin (layer I l G) (copies I u) =
      copies I (toEuclideanLin (l.map G).prod u) := by
  induction l with
  | nil => simp [layer]
  | cons i l ih =>
    unfold layer at *
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      toEuclideanLin_mul_apply, ih, parallel_action, toEuclideanLin_mul_apply]

theorem layer_adjoint (I : Type) [Fintype I] [DecidableEq I]
    (h : ∀ j ∈ l, G j ∈ unitaryGroup (V → Fin q) ℂ) (u : EuclideanSpace ℂ (V → Fin q)) :
    toEuclideanLin (layer I l G)ᴴ (copies I u) =
      copies I (toEuclideanLin (l.map G).prodᴴ u) := by
  have hu : (l.map G).prod ∈ unitaryGroup (V → Fin q) ℂ := by
    refine list_prod_mem ?_
    intro M hM
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hM
    exact h j hj
  have he := layer_action I l G (toEuclideanLin (l.map G).prodᴴ u)
  have h₁ : (l.map G).prod * (l.map G).prodᴴ = 1 := mem_unitaryGroup_iff.mp hu
  have h₂ : (layer I l G)ᴴ * layer I l G = 1 := mem_unitaryGroup_iff'.mp (layer_unitary I h)
  rw [← toEuclideanLin_mul_apply, h₁, toEuclideanLin_one_apply] at he
  rw [← he, ← toEuclideanLin_mul_apply, h₂, toEuclideanLin_one_apply]

/-- An overlap certificate for a circuit on a product across the cut
yields a witness for every cycle length using those same gates. -/
theorem cycle_of_layer (k : ℕ) [NeZero k] (h : ∀ j ∈ l, G j ∈ unitaryGroup (V → Fin q) ℂ)
    {z : EuclideanSpace ℂ (V → Fin q)} {D : ℝ} (hu : ‖u‖ = 1)
    (hp : cutRank S u.ofLp ≤ 1)
    (hd : Real.exp (-D) ≤ ‖⟪z, toEuclideanLin (l.map G).prod u⟫_ℂ‖ ^ 2) :
    Real.exp (-(k : ℝ) * D) ≤
      (⟪toEuclideanLin (layer (Fin k) l G * rotate q k S * (layer (Fin k) l G)ᴴ)
        (copies (Fin k) z), copies (Fin k) z⟫_ℂ).re := by
  rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin_mul_apply, layer_adjoint _ h,
    rotation_overlap]
  exact cycleOverlap_of_preparation k _ hu hp hd

end TNLean.PEPS.TorusPreparation
