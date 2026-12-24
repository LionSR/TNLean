/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Unitary.SourceCuts
public import QICLean.Channel.KrausMap.KrausAction
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Instances.Matrix
import QICLean.Algebra.Combinatorics.FinSumPermutation
import QICLean.Kraus.Transfer

/-!
# Virtual sandwiching of an MPO tensor

This module studies the pointwise transformation
$$
  U^{ij} \longmapsto A U^{ij} B
$$
of an MPO tensor. The first source cut is multiplied on the left by
$I_d \otimes B^{\mathsf T}$ and on the right by $A^{\mathsf T} \otimes I_d$;
the second is multiplied on the left by $A \otimes I_d$ and on the right by
$I_d \otimes B$. Consequently, invertible $A$ and $B$ preserve both source-cut
ranks.

This is the rank-preservation step in
[Cirac--Perez-Garcia--Schuch--Verstraete 2017, arXiv:1703.09188],
Proposition IV.5, lines 786--812.

## Word evaluation of a sandwiched tensor

For matrices `A : Matrix (Fin D') (Fin D) ℂ` and `B : Matrix (Fin D) (Fin D') ℂ` with
`B * A = 1`, the tensor with letters `A U^{ij} B` evaluates every nonempty word to
`A U^{i₁j₁} ⋯ U^{iₙjₙ} B`, by telescoping. Bond similarities (`A`, `B` square and mutually
inverse) and the adjunction of unused bond directions (`A` an isometry, `B = Aᴴ`) are instances.

### References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Proposition IV.5, lines 773--804,
  and Definitions IV.3 and IV.4, lines 706--724.
-/

@[expose] public section

section

open scoped Matrix Kronecker

namespace MPOTensor

variable {α : Type*} {D : ℕ}

/-- Sandwich every virtual matrix of an MPO tensor between two fixed matrices:
$\widehat U^{ij}=A U^{ij}B$.

Source: arXiv:1703.09188, Proposition IV.5, lines 786--804. -/
def virtualSandwich (A : Matrix (Fin D) (Fin D) ℂ) (U : MPTensor (α × α) (Fin D))
    (B : Matrix (Fin D) (Fin D) ℂ) : MPTensor (α × α) (Fin D) :=
  fun ij ↦ A * U ij * B

@[simp] theorem virtualSandwich_apply (A : Matrix (Fin D) (Fin D) ℂ)
    (U : MPTensor (α × α) (Fin D)) (B : Matrix (Fin D) (Fin D) ℂ) (i j : α) :
    virtualSandwich A U B (i, j) = A * U (i, j) * B :=
  rfl

/-- Continuous families of virtual matrices and MPO tensors give a continuous
family after virtual sandwiching.

Source: arXiv:1703.09188, Proposition IV.5, lines 807--812. -/
theorem continuous_virtualSandwich {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin D) (Fin D) ℂ} {U : X → MPTensor (α × α) (Fin D)}
    {B : X → Matrix (Fin D) (Fin D) ℂ} (hA : Continuous A)
    (hU : Continuous U) (hB : Continuous B) :
    Continuous fun x ↦ virtualSandwich (A x) (U x) (B x) := by
  refine continuous_pi fun ij ↦ ?_
  have hUij : Continuous fun x ↦ U x ij := (continuous_apply ij).comp hU
  simpa [virtualSandwich] using (hA.matrix_mul hUij).matrix_mul hB

/-- The transfer map of a virtual sandwich is obtained by compressing its input by the
right virtual factor and its output by the left virtual factor:
$$
  E_{AUB}(X)=A\,E_U(BXB^\dagger)\,A^\dagger.
$$

This identity requires no invertibility or projection hypotheses. -/
theorem transferMap_virtualSandwich [Fintype α]
    (A : Matrix (Fin D) (Fin D) ℂ) (U : MPTensor (α × α) (Fin D))
    (B X : Matrix (Fin D) (Fin D) ℂ) :
    Kraus.mapLM (virtualSandwich A U B) X =
      A * Kraus.mapLM U (B * X * Bᴴ) * Aᴴ := by
  simp only [Kraus.transferMap_apply, virtualSandwich, Matrix.conjTranspose_mul,
    Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]

/-- The first raw source cut of a virtual sandwich is
$(I_d\otimes B^{\mathsf T})M_1(U)(A^{\mathsf T}\otimes I_d)$.

Source: arXiv:1703.09188, Proposition IV.5, lines 786--804. -/
theorem sourceCutM₁_virtualSandwich [Fintype α] [DecidableEq α]
    (A : Matrix (Fin D) (Fin D) ℂ)
    (U : MPTensor (α × α) (Fin D)) (B : Matrix (Fin D) (Fin D) ℂ) :
    sourceCutM₁ (virtualSandwich A U B) =
      ((1 : Matrix α α ℂ) ⊗ₖ B.transpose) * sourceCutM₁ U *
        (A.transpose ⊗ₖ (1 : Matrix α α ℂ)) := by
  ext ⟨i, β⟩ ⟨α', j⟩
  have h :
      (∑ δ, (∑ γ, A α' γ * U (i, j) γ δ) * B δ β) =
        ∑ γ, (∑ δ, B δ β * U (i, j) γ δ) * A α' γ := by
    calc
      _ = ∑ δ, ∑ γ, (A α' γ * U (i, j) γ δ) * B δ β := by
        apply Finset.sum_congr rfl
        intro δ _
        exact Finset.sum_mul Finset.univ (fun γ ↦ A α' γ * U (i, j) γ δ) (B δ β)
      _ = ∑ γ, ∑ δ, (A α' γ * U (i, j) γ δ) * B δ β :=
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      _ = ∑ γ, ∑ δ, (B δ β * U (i, j) γ δ) * A α' γ := by
        refine Finset.sum_congr₂ fun γ _ δ _ ↦ ?_
        ring
      _ = _ := by
        apply Finset.sum_congr rfl
        intro γ _
        exact (Finset.sum_mul Finset.univ (fun δ ↦ B δ β * U (i, j) γ δ) (A α' γ)).symm
  simpa [virtualSandwich, sourceCutM₁, Matrix.mul_apply, Matrix.one_apply,
    Fintype.sum_prod_type] using h

/-- The second raw source cut of a virtual sandwich is
$(A\otimes I_d)M_2(U)(I_d\otimes B)$, with no transpose or conjugation.

Source: arXiv:1703.09188, Proposition IV.5, lines 786--804. -/
theorem sourceCutM₂_virtualSandwich [Fintype α] [DecidableEq α]
    (A : Matrix (Fin D) (Fin D) ℂ)
    (U : MPTensor (α × α) (Fin D)) (B : Matrix (Fin D) (Fin D) ℂ) :
    sourceCutM₂ (virtualSandwich A U B) =
      (A ⊗ₖ (1 : Matrix α α ℂ)) * sourceCutM₂ U *
        ((1 : Matrix α α ℂ) ⊗ₖ B) := by
  ext ⟨α', i⟩ ⟨j, β⟩
  simp [virtualSandwich, sourceCutM₂, Matrix.mul_apply, Matrix.one_apply,
    Fintype.sum_prod_type]

private lemma isUnit_det_kronecker_one [Fintype α] [DecidableEq α]
    (A : Matrix (Fin D) (Fin D) ℂ) (hA : IsUnit A) :
    IsUnit (A ⊗ₖ (1 : Matrix α α ℂ)).det := by
  rw [Matrix.det_kronecker]
  simpa using ((Matrix.isUnit_iff_isUnit_det A).mp hA).pow (Fintype.card α)

private lemma isUnit_det_one_kronecker [Fintype α] [DecidableEq α]
    (B : Matrix (Fin D) (Fin D) ℂ) (hB : IsUnit B) :
    IsUnit ((1 : Matrix α α ℂ) ⊗ₖ B).det := by
  rw [Matrix.det_kronecker]
  simpa using ((Matrix.isUnit_iff_isUnit_det B).mp hB).pow (Fintype.card α)

/-- Invertible virtual matrices preserve the right source rank.

Source: arXiv:1703.09188, Proposition IV.5, lines 786--804. -/
theorem rightRank_virtualSandwich [Finite α] (A : Matrix (Fin D) (Fin D) ℂ)
    (U : MPTensor (α × α) (Fin D)) (B : Matrix (Fin D) (Fin D) ℂ)
    (hA : IsUnit A) (hB : IsUnit B) :
    r[virtualSandwich A U B] = r[U] := by
  have := Fintype.ofFinite α
  classical
  rw [rightRank, sourceCutM₁_virtualSandwich]
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
    (isUnit_det_kronecker_one (α := α) A.transpose ((Matrix.isUnit_transpose A).mpr hA))]
  exact Matrix.rank_mul_eq_right_of_isUnit_det _ _
    (isUnit_det_one_kronecker (α := α) B.transpose ((Matrix.isUnit_transpose B).mpr hB))

/-- Invertible virtual matrices preserve the left source rank.

Source: arXiv:1703.09188, Proposition IV.5, lines 786--804. -/
theorem leftRank_virtualSandwich [Finite α] (A : Matrix (Fin D) (Fin D) ℂ)
    (U : MPTensor (α × α) (Fin D)) (B : Matrix (Fin D) (Fin D) ℂ)
    (hA : IsUnit A) (hB : IsUnit B) :
    ℓ[virtualSandwich A U B] = ℓ[U] := by
  have := Fintype.ofFinite α
  classical
  rw [leftRank, sourceCutM₂_virtualSandwich]
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_one_kronecker (α := α) B hB)]
  exact Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_kronecker_one (α := α) A hA)

end MPOTensor

end

section

namespace MPOTensor

variable {α : Type*} {D D' : ℕ}

/-- Word evaluation commutes with a rectangular sandwich `U ↦ A U B` with `B * A = 1`, on every
word with a nonempty first component.

Source: arXiv:1703.09188, Proposition IV.5, lines 773--804, and Definitions IV.3 and IV.4,
lines 706--724. -/
theorem evalWord_sandwich (A : Matrix (Fin D') (Fin D) ℂ) (U : MPTensor (α × α) (Fin D))
    (B : Matrix (Fin D) (Fin D') ℂ) (hBA : B * A = 1) :
    ∀ is js : List α, is ≠ [] →
      evalWord (fun ij ↦ A * U ij * B : MPTensor (α × α) (Fin D')) is js =
        A * evalWord U is js * B
  | [], _, h => absurd rfl h
  | _ :: _, [], _ => by simp [evalWord]
  | [_], _ :: js, _ => by cases js <;> simp [evalWord]
  | i :: i' :: is, j :: js, _ => by
    rw [evalWord_cons, evalWord_sandwich A U B hBA (i' :: is) js (List.cons_ne_nil _ _),
      evalWord_cons]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B A, hBA, Matrix.one_mul]

end MPOTensor

end
