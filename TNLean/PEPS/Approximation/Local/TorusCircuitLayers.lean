/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Local.TorusDiagonalInteraction
public import TNLean.PEPS.Tensor.Torus.TorusSiteTensorOperations
public import Mathlib.Analysis.Complex.Circle

/-!
# Finite sequences of uniform gates on square tori

Each layer consists of a uniform on-site rotation followed by commuting
horizontal and vertical phase gates. Acting on a repeated PEPS multiplies its
bond by the physical dimension. Iterating gives an exact tensor chosen before
the side length, even when gates from distinct layers fail to commute.
-/

@[expose] public section

open Matrix ManyBody
open scoped BigOperators

namespace TNLean.PEPS.TorusDiagonalInteraction

/-- A uniform layer with an on-site unitary and two oriented nearest-neighbour phase gates. -/
structure Layer (q : ℕ) where
  onsite : unitaryGroup (Fin q) ℂ
  horizontal : Fin q → Fin q → Circle
  vertical : Fin q → Fin q → Circle

variable {q D L : ℕ} [NeZero L]

/-- The action of one layer on a torus. -/
noncomputable def Layer.operator (g : Layer q) (L : ℕ) [NeZero L] :
    Matrix (TorusVertex L L → Fin q) (TorusVertex L L → Fin q) ℂ :=
  circuit g.onsite.val (fun i j ↦ g.horizontal i j) (fun i j ↦ g.vertical i j)

/-- Applying a uniform layer to a repeated tensor multiplies its bond dimension by `q`. -/
def Layer.applyTensor (g : Layer q)
    (A : Fin D → Fin D → Fin D → Fin D → Fin q → ℂ) :
    Fin (D * q) → Fin (D * q) → Fin (D * q) → Fin (D * q) → Fin q → ℂ :=
  productSiteTensor (mappedSiteTensor g.onsite.val A)
    (pairSiteTensor (fun _ ↦ 1) (fun i j ↦ g.horizontal i j) (fun i j ↦ g.vertical i j))

/-- The tensor update implements the layer on the contracted vector on every torus. -/
theorem Layer.stateCoeff_applyTensor [Fact (1 < L)] [Fact (2 < L)] (g : Layer q)
    (A : Fin D → Fin D → Fin D → Fin D → Fin q → ℂ) (σ : TorusVertex L L → Fin q) :
    stateCoeff (torusSiteTensor (g.applyTensor A)) σ =
      (g.operator L *ᵥ stateCoeff (torusSiteTensor A)) σ := by
  rw [Layer.applyTensor, stateCoeff_productSiteTensor, stateCoeff_mappedSiteTensor,
    stateCoeff_pairSiteTensor, Layer.operator, circuit, ← mulVec_mulVec, mulVec_diagonal]
  simp only [one_mul]
  exact mul_comm _ _

/-- The first listed layer is applied last, as in a matrix product. -/
noncomputable def layersOperator (gs : List (Layer q)) (L : ℕ) [NeZero L] :
    Matrix (TorusVertex L L → Fin q) (TorusVertex L L → Fin q) ℂ :=
  (gs.map (fun g ↦ g.operator L)).prod

/-- The product of layers is unitary on every torus. -/
theorem layersOperator_mem_unitaryGroup (gs : List (Layer q)) :
    layersOperator gs L ∈ unitaryGroup _ ℂ := by
  induction gs with
  | nil => exact one_mem _
  | cons g gs ih =>
    exact mul_mem (circuit_mem_unitaryGroup g.onsite.property
      (fun i j ↦ (g.horizontal i j).norm_coe) (fun i j ↦ (g.vertical i j).norm_coe)) ih

/-- A product input followed by `n` layers has an exact tensor of bond `q ^ n`,
independent of the side length. -/
theorem exists_tensor_layers_const (gs : List (Layer q)) (a : Fin q) :
    ∃ D, D = q ^ gs.length ∧ ∃ A : Fin D → Fin D → Fin D → Fin D → Fin q → ℂ,
      ∀ (N : ℕ) [NeZero N] [Fact (1 < N)] [Fact (2 < N)],
        stateCoeff (torusSiteTensor (width := N) (height := N) A) =
          layersOperator gs N *ᵥ Pi.single (fun _ ↦ a) 1 := by
  induction gs with
  | nil =>
    refine ⟨1, by simp, fun _ _ _ _ s ↦ if s = a then 1 else 0, ?_⟩
    intro N _ _ _
    funext σ
    simp only [stateCoeff_torusSiteTensor_eq_sum_edge, layersOperator, List.map_nil,
      List.prod_nil, one_mulVec, Fintype.sum_unique, Finset.prod_ite_zero, Finset.mem_univ,
      forall_const, Finset.prod_const_one, Pi.single_apply, funext_iff]
  | cons g gs ih =>
    obtain ⟨D, hD, A, hA⟩ := ih
    refine ⟨D * q, by simp [hD, pow_succ], g.applyTensor A, ?_⟩
    intro N _ _ _
    funext σ
    rw [g.stateCoeff_applyTensor, hA N, mulVec_mulVec]
    rfl

/-- One bond-`q ^ gs.length` tensor reproduces every regional ground state on every simple
gapped torus of a fixed, finite-depth conjugate of a diagonal interaction. -/
theorem exists_uniform_groundTensor_layers {k : ℕ} [NeZero q] (offset : Fin k → ℤ × ℤ)
    (h : (Fin k → Fin q) → ℝ) (gs : List (Layer q)) :
    let D := q ^ gs.length
    ∃ A : Fin D → Fin D → Fin D → Fin D → Fin q → ℂ,
      ∀ (N : ℕ) [NeZero N] [Fact (1 < N)] [Fact (2 < N)] (E Δ : ℝ), 0 < Δ →
        let H := diagonal fun σ ↦ (energy (L := N) offset h σ : ℂ)
        let W := layersOperator gs N
        IsGapped (W * H * Wᴴ) E Δ → Module.finrank ℂ (groundSpace (W * H * Wᴴ) E) = 1 →
          let ψ := WithLp.toLp 2 (stateCoeff (torusSiteTensor (width := N) (height := N) A))
          ‖ψ‖ = 1 ∧ groundSpace (W * H * Wᴴ) E = ℂ ∙ ψ ∧
            ∀ Ω ∈ groundSpace (W * H * Wᴴ) E, ‖Ω‖ = 1 →
              ∀ R, regionState Ω R = regionState ψ R := by
  classical
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ
    (fun b : Fin q ↦ h (fun _ ↦ b)) Finset.univ_nonempty
  obtain ⟨D, rfl, A, hA⟩ := exists_tensor_layers_const gs a
  refine ⟨A, ?_⟩
  intro N _ _ _ E Δ hΔ H W hgap hdim ψ
  have heq : ψ = toEuclideanLin W (EuclideanSpace.single (fun _ ↦ a) 1) :=
    congrArg (WithLp.toLp 2) (hA N)
  rw [heq]
  exact groundColumn_unitaryConj (fun b ↦ ha b (Finset.mem_univ b))
    (layersOperator_mem_unitaryGroup gs) hΔ hgap hdim

end TNLean.PEPS.TorusDiagonalInteraction
