/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import TNLean.MPS.Operator.ReductionComposition
public import TNLean.MPS.Operator.Unitary.StaircaseGates
import TNLean.MPS.Tensor.Reduction.ReductionResidual
import TNLean.MPS.Tensor.Reduction.ReductionUniqueness

/-!
# Ends of matrix product unitary strings and their fusion

A truncated matrix product unitary `U ⋯ U` ends on its left in the source factor `X₁`, which has one
output, one input in the rank space, and an open bond on its right. The gate `w_R` of
arXiv:2502.20257, `eq:wLR`, moves this end by one site and is unitary. Two consequences of this one
fact replace the computation of Appendix `app:associativity` (lines 6040--6962).

*Dressing is free.* Since an end can be moved arbitrarily far to the left, an identity that holds
behind a long word of tensors holds directly behind the end (`IsReachable.vecMul_eq_zero`). In
particular the fusion tensor `W` of a reduction `A → B` is pulled through exactly,
`y Aⁱ W = y W Bⁱ` (`IsReachable.vecMul_mul_reduction`), although this is false without the end.

*Fusion operators.* Hence two ends placed on neighbouring sites and closed by `W` equal one end of
the fused string preceded by an operator on two sites (`StringEnd.fuse_spec`). This operator is
the fusion operator `λ^R` of arXiv:2502.20257, `eq:lambda_R`. Moving ends commutes with fusing them,
and this alone makes `λ^R` a scalar multiple of a unitary when the fused tensor is injective
(`StringEnd.exists_fuse_mul_conjTranspose`).
-/

@[expose] public section

open scoped Matrix Kronecker
open Matrix MPTensor

namespace MPOTensor

variable {α : Type*} [Fintype α] {D D₁ D₂ D₃ : ℕ}

/-! ### Row vectors on a product bond -/

/-- The product `u ⊗ v` of two row vectors, on the bond space of `MPOTensor.mulTensor`. -/
noncomputable def vecKron :
    (Fin D₁ → ℂ) →ₗ[ℂ] (Fin D₂ → ℂ) →ₗ[ℂ] (Fin (D₁ * D₂) → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun u v p ↦ u (finProdFinEquiv.symm p).1 * v (finProdFinEquiv.symm p).2)
    (fun _ _ _ ↦ funext fun _ ↦ add_mul _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ mul_assoc _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ mul_add _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ mul_left_comm _ _ _)

@[simp] theorem vecKron_apply (u : Fin D₁ → ℂ) (v : Fin D₂ → ℂ) (a : Fin D₁) (b : Fin D₂) :
    vecKron u v (finProdFinEquiv (a, b)) = u a * v b := by
  simp [vecKron]

theorem vecKron_sum_smul {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℂ) (b : κ → ℂ)
    (u : ι → Fin D₁ → ℂ) (v : κ → Fin D₂ → ℂ) :
    vecKron (∑ s, a s • u s) (∑ t, b t • v t) =
      ∑ p : ι × κ, (a p.1 * b p.2) • vecKron (u p.1) (v p.2) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by rw [mul_comm (b t)]

theorem vecKron_vecMul_kronecker {m n : ℕ} (u : Fin D₁ → ℂ) (v : Fin D₂ → ℂ)
    (X : Matrix (Fin D₁) (Fin m) ℂ) (Y : Matrix (Fin D₂) (Fin n) ℂ) :
    vecKron u v ᵥ* (X ⊗ₖ Y).submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
      vecKron (u ᵥ* X) (v ᵥ* Y) := by
  funext p
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [vecKron_apply]
  simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [vecKron_apply, Equiv.symm_apply_apply]
  ring

/-- A matrix on a product bond is determined by its action on product vectors. -/
theorem eq_of_vecKron_vecMul_eq {m : ℕ} {M N : Matrix (Fin (D₁ * D₂)) (Fin m) ℂ}
    (h : ∀ (u : Fin D₁ → ℂ) (v : Fin D₂ → ℂ), vecKron u v ᵥ* M = vecKron u v ᵥ* N) : M = N := by
  ext p q
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective p
  have he : vecKron (Pi.single a 1) (Pi.single b 1) =
      Pi.single (finProdFinEquiv (a, b)) (1 : ℂ) := by
    funext x
    obtain ⟨⟨a', b'⟩, rfl⟩ := finProdFinEquiv.surjective x
    rw [vecKron_apply]
    by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp [ha, hb]
  simpa [he, Matrix.single_one_vecMul] using congrFun (h (Pi.single a 1) (Pi.single b 1)) q

theorem vecKron_vecMul_mulTensor (u : Fin D₁ → ℂ) (v : Fin D₂ → ℂ)
    (A : MPTensor (α × α) (Fin D₁)) (U : MPTensor (α × α) (Fin D₂)) (i k : α) :
    vecKron u v ᵥ* mulTensor A U (i, k) =
      ∑ j, vecKron (u ᵥ* A (i, j)) (v ᵥ* U (j, k)) := by
  have h : mulTensor A U (i, k) = ∑ j, (A (i, j) ⊗ₖ U (j, k)).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm := by
    rw [mulTensor_apply]
    ext a b
    simp [Matrix.sum_apply]
  rw [h, Matrix.vecMul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ vecKron_vecMul_kronecker _ _ _ _

theorem vecKron_vecMul_kronId {m : ℕ} (u : Fin D₁ → ℂ) (v : Fin D₂ → ℂ)
    (W : Matrix (Fin D₁) (Fin m) ℂ) :
    vecKron u v ᵥ* kronId W D₂ = vecKron (u ᵥ* W) v := by
  rw [kronId, vecKron_vecMul_kronecker, Matrix.vecMul_one]

theorem vecKron_vecMul_idKron {m : ℕ} (u : Fin D₁ → ℂ) (v : Fin D₂ → ℂ)
    (W : Matrix (Fin D₂) (Fin m) ℂ) :
    vecKron u v ᵥ* idKron D₁ W = vecKron u (v ᵥ* W) := by
  rw [idKron, vecKron_vecMul_kronecker, Matrix.vecMul_one]

theorem vecKron_vecMul_mulTensorAssocMatrix (u : Fin D₁ → ℂ) (v : Fin D₂ → ℂ)
    (w : Fin D₃ → ℂ) :
    vecKron (vecKron u v) w ᵥ* mulTensorAssocMatrix D₁ D₂ D₃ = vecKron u (vecKron v w) := by
  funext p
  obtain ⟨⟨a, q⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨b, c⟩, rfl⟩ := finProdFinEquiv.surjective q
  have hp : finProdFinEquiv (a, finProdFinEquiv (b, c)) =
      mulTensorAssocEquiv D₁ D₂ D₃ (finProdFinEquiv (finProdFinEquiv (a, b), c)) := by
    simp [mulTensorAssocEquiv]
  have h : ∀ x : Fin (D₁ * D₂ * D₃), (vecKron (vecKron u v) w ᵥ* mulTensorAssocMatrix D₁ D₂ D₃)
      (mulTensorAssocEquiv D₁ D₂ D₃ x) = vecKron (vecKron u v) w x := fun x ↦ by
    simp [mulTensorAssocMatrix, Matrix.vecMul, dotProduct, PEquiv.toMatrix_apply, Equiv.toPEquiv]
  have h' := h (finProdFinEquiv (finProdFinEquiv (a, b), c))
  rw [hp, h', vecKron_apply, vecKron_apply, ← hp, vecKron_apply, vecKron_apply, mul_assoc]

/-! ### Pulling a reduction through behind a long word -/

/-- Behind a word at least as long as the bond dimension, the right tensor of a reduction
intertwines the two tensors: `Aʷ (Aᵖ W - W Bᵖ) = 0`.
Source: arXiv:2502.20257, `eq:fusion_1`, there for tensors blocked until one site suffices. -/
theorem _root_.MPTensor.IsReduction.evalWord_mul_sub_eq_zero {β : Type*}
    {A : MPTensor β (Fin D)} {B : MPTensor β (Fin D₁)}
    {V : Matrix (Fin D₁) (Fin D) ℂ} {W : Matrix (Fin D) (Fin D₁) ℂ}
    (h : IsReduction A B V W) (hAB : SameMPV₂Pos A B) (w : List β) (hw : D ≤ w.length) (p : β) :
    Kraus.evalWord A w * (A p * W - W * B p) = 0 := by
  have hword : ∀ w : List β, ∀ q : List β, q ≠ [] →
      Kraus.evalWord A w * Kraus.evalWord (MPTensor.reductionResidual A B V W) q * W =
        Kraus.evalWord (MPTensor.reductionResidual A B V W) (w ++ q) * W := by
    intro w
    induction w using List.reverseRecOn with
    | nil => intro q _; simp
    | append_singleton w x ih =>
        intro q hq
        have h0 := h.evalWord_reductionResidual_sandwich_eq_zero q hq
        have hA : A x = MPTensor.reductionResidual A B V W x + W * B x * V := by
          simp [MPTensor.reductionResidual]
        have h1 := ih (x :: q) (List.cons_ne_nil _ _)
        rw [Kraus.evalWord_cons] at h1
        rw [Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, hA,
          List.append_assoc, List.singleton_append, ← h1]
        have : Kraus.evalWord A w * (W * B x * V) *
            Kraus.evalWord (MPTensor.reductionResidual A B V W) q * W =
            Kraus.evalWord A w * (W * B x) *
              (V * Kraus.evalWord (MPTensor.reductionResidual A B V W) q * W) := by
          simp only [Matrix.mul_assoc]
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, this, h0, Matrix.mul_zero, add_zero]
        simp only [Matrix.mul_assoc]
  have hres : A p * W - W * B p = MPTensor.reductionResidual A B V W p * W := by
    rw [MPTensor.reductionResidual, Matrix.sub_mul, Matrix.mul_assoc _ V W, h.mul_eq_one,
      Matrix.mul_one]
  have := hword w [p] (List.cons_ne_nil _ _)
  rw [Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one] at this
  rw [hres, ← Matrix.mul_assoc, this,
    h.evalWord_reductionResidual_eq_zero_of_bondDim_le_length hAB _ (by simp; omega),
    Matrix.zero_mul]

/-! ### Ends that can be moved to the left -/

/-- A family of ends of `A`-strings, given by the row vectors `y b i` on the open bond with output
`i` on the last site, is *reachable* if every member is a combination of members lying one site
further to the left and followed by one tensor `A`. The coefficients do not depend on `i`. -/
def IsReachable {ι : Type*} (A : MPTensor (α × α) (Fin D)) (y : ι → α → Fin D → ℂ) : Prop :=
  ∀ b, y b ∈ Submodule.span ℂ (Set.range fun p : ι × α × α ↦
    fun i ↦ y p.1 p.2.1 ᵥ* A (i, p.2.2))

namespace IsReachable

variable {ι : Type*} {A : MPTensor (α × α) (Fin D)} {y : ι → α → Fin D → ℂ}

omit [Fintype α] in
/-- An identity behind words of a fixed length holds behind the end itself. -/
theorem vecMul_eq_zero (hy : IsReachable A y) {n m : ℕ} (M : Matrix (Fin D) (Fin m) ℂ)
    (hM : ∀ w : List (α × α), w.length = n → Kraus.evalWord A w * M = 0) (b : ι) (i : α) :
    y b i ᵥ* M = 0 := by
  induction n generalizing M b i with
  | zero => simpa using congrArg (y b i ᵥ* ·) (hM [] rfl)
  | succ n ih =>
      have hgen : ∀ (b : ι) (k i j : α), y b k ᵥ* A (i, j) ᵥ* M = 0 := fun b k i j ↦ by
        rw [Matrix.vecMul_vecMul]
        refine ih _ (fun w hw ↦ ?_) b k
        simpa [Kraus.evalWord_append, Matrix.mul_assoc] using hM (w ++ [(i, j)]) (by simp [hw])
      refine Submodule.span_induction (p := fun z _ ↦ ∀ i, z i ᵥ* M = 0) ?_ ?_ ?_ ?_ (hy b) i
      · rintro _ ⟨p, rfl⟩ i
        exact hgen _ _ _ _
      · simp
      · intro z z' _ _ h h' i
        rw [Pi.add_apply, Matrix.add_vecMul, h, h', add_zero]
      · intro c z _ h i
        rw [Pi.smul_apply, Matrix.smul_vecMul, h, smul_zero]

omit [Fintype α] in
/-- **Exact pulling through.** Behind a reachable end, the right tensor of a reduction of `A` onto
`B` intertwines the two tensors. Source: arXiv:2502.20257, `eq:fusion_1`, there for tensors blocked
until this holds behind one site. -/
theorem vecMul_mul_reduction (hy : IsReachable A y) {B : MPTensor (α × α) (Fin D₁)}
    {V : Matrix (Fin D₁) (Fin D) ℂ} {W : Matrix (Fin D) (Fin D₁) ℂ}
    (h : IsReduction A B V W) (hAB : SameMPV₂Pos A B) (b : ι) (k : α) (p : α × α) :
    y b k ᵥ* A p ᵥ* W = y b k ᵥ* W ᵥ* B p := by
  have h0 := hy.vecMul_eq_zero (n := D) (A p * W - W * B p)
    (fun w hw ↦ h.evalWord_mul_sub_eq_zero hAB w hw.ge p) b k
  rwa [Matrix.vecMul_sub, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, sub_eq_zero] at h0

end IsReachable

/-! ### The end of a matrix product unitary string -/

/-- The left end of a `U`-string, with input space indexed by `ι`: the first source factorization
`U = X₁ Y₁` of arXiv:2502.20257, `eq:3-leg`, in which `vec s i` is the row of `X₁` with output `i`
and input `s`, together with a left inverse of `X₁` and unitarity of the movement gate
`w_R = X₁ ─ Y₁` (`eq:wLR`). -/
structure StringEnd [DecidableEq α] (U : MPTensor (α × α) (Fin D)) (ι : Type*) [Fintype ι]
    [DecidableEq ι] where
  /-- The factor `X₁`. -/
  vec : ι → α → Fin D → ℂ
  /-- The factor `Y₁`. -/
  cut : ι → Fin D → α → ℂ
  /-- A left inverse of `X₁`. -/
  dual : ι → α → Fin D → ℂ
  letter_eq : ∀ i j a b, U (i, j) a b = ∑ s, cut s a j * vec s i b
  dual_vec : ∀ s t, ∑ i, dual s i ⬝ᵥ vec t i = if s = t then 1 else 0
  move_unitary : (Matrix.of fun (p : α × ι) (q : ι × α) ↦
    vec q.1 p.1 ⬝ᵥ fun b ↦ cut p.2 b q.2).IsUnitaryBetween

namespace StringEnd

variable [DecidableEq α] {ι ι₁ ι₂ ι₃ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₁]
  [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
  {U : MPTensor (α × α) (Fin D)}

/-- The movement gate `w_R` of arXiv:2502.20257, `eq:wLR`. -/
def move (E : StringEnd U ι) : Matrix (α × ι) (ι × α) ℂ :=
  Matrix.of fun p q ↦ E.vec q.1 p.1 ⬝ᵥ fun b ↦ E.cut p.2 b q.2

theorem vecMul_letter (E : StringEnd U ι) (v : Fin D → ℂ) (i j : α) :
    v ᵥ* U (i, j) = ∑ s, (v ⬝ᵥ fun a ↦ E.cut s a j) • E.vec s i := by
  funext b
  simp only [Matrix.vecMul, dotProduct, E.letter_eq, Finset.mul_sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Moving the end by one site** (arXiv:2502.20257, `eq:wLR` and lines 811--869). -/
theorem vec_vecMul (E : StringEnd U ι) (s : ι) (k i j : α) :
    E.vec s k ᵥ* U (i, j) = ∑ t, E.move (k, t) (s, j) • E.vec t i :=
  E.vecMul_letter _ _ _

theorem move_mul_conjTranspose (E : StringEnd U ι) : E.move * E.moveᴴ = 1 := E.move_unitary.2

theorem conjTranspose_mul_move (E : StringEnd U ι) : E.moveᴴ * E.move = 1 := E.move_unitary.1

theorem sum_star_move_smul (E : StringEnd U ι) (l k i : α) (s : ι) :
    ∑ q : ι × α, star (E.move (l, s) q) • (E.vec q.1 k ᵥ* U (i, q.2)) =
      if k = l then E.vec s i else 0 := by
  have h : ∀ t, ∑ q, star (E.move (l, s) q) * E.move (k, t) q =
      if (k, t) = (l, s) then 1 else 0 := fun t ↦ by
    have := congrFun₂ E.move_mul_conjTranspose (k, t) (l, s)
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm] using this
  calc _ = ∑ q : ι × α, ∑ t, (star (E.move (l, s) q) * E.move (k, t) q) • E.vec t i := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [E.vec_vecMul, Finset.smul_sum]
        exact Finset.sum_congr rfl fun t _ ↦ smul_smul _ _ _
    _ = ∑ t, (if (k, t) = (l, s) then (1 : ℂ) else 0) • E.vec t i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [← Finset.sum_smul, h]
    _ = _ := by
        by_cases hk : k = l <;> simp [hk]

/-- Coefficients of a combination of ends are determined by it. -/
theorem coeff_eq (E : StringEnd U ι) {c : ι → ℂ} {z : α → Fin D → ℂ}
    (h : ∀ i, z i = ∑ s, c s • E.vec s i) (s : ι) : c s = ∑ i, E.dual s i ⬝ᵥ z i := by
  simp_rw [h, dotProduct_sum, dotProduct_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, E.dual_vec]
  simp

theorem isReachable (E : StringEnd U ι) : IsReachable U E.vec := fun s ↦ by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨l⟩⟩
  · rw [Subsingleton.elim (E.vec s) 0]
    exact zero_mem _
  have h : E.vec s = ∑ q : ι × α, star (E.move (l, s) q) •
      fun i ↦ E.vec q.1 l ᵥ* U (i, q.2) := by
    funext i
    simpa [Finset.sum_apply] using (E.sum_star_move_smul l l i s).symm
  rw [h]
  exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨(q.1, l, q.2), rfl⟩)

/-- Two ends on neighbouring sites: an end `y` of an `A`-string with output `k`, continued by `A`
over the end `s` of a `U`-string. The bond carries `A` and `U`. -/
noncomputable def stack {κ : Type*} (A : MPTensor (α × α) (Fin D₁)) (y : κ → α → Fin D₁ → ℂ)
    (E : StringEnd U ι) (p : κ × α × ι) (i : α) : Fin (D₁ * D) → ℂ :=
  ∑ j, vecKron (y p.1 p.2.1 ᵥ* A (i, j)) (E.vec p.2.2 j)

theorem stack_vecMul {κ : Type*} (A : MPTensor (α × α) (Fin D₁)) (y : κ → α → Fin D₁ → ℂ)
    (E : StringEnd U ι) (p : κ × α × ι) (i k l : α) :
    E.stack A y p i ᵥ* mulTensor A U (k, l) =
      ∑ m, ∑ j, vecKron (y p.1 p.2.1 ᵥ* A (i, j) ᵥ* A (k, m)) (E.vec p.2.2 j ᵥ* U (m, l)) := by
  rw [stack, Matrix.sum_vecMul, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ vecKron_vecMul_mulTensor _ _ _ _ _ _

/-- Placing the end of a further string next to a reachable end gives a reachable end. -/
theorem isReachable_stack {κ : Type*} {A : MPTensor (α × α) (Fin D₁)}
    {y : κ → α → Fin D₁ → ℂ} (hy : IsReachable A y) (E : StringEnd U ι) :
    IsReachable (mulTensor A U) (E.stack A y) := by
  rintro ⟨b, k, s⟩
  let L : (α → Fin D₁ → ℂ) →ₗ[ℂ] (α → Fin (D₁ * D) → ℂ) :=
    { toFun := fun z i ↦ ∑ j, vecKron (z k ᵥ* A (i, j)) (E.vec s j)
      map_add' := fun z z' ↦ by
        funext i
        simp [Matrix.add_vecMul, Finset.sum_add_distrib]
      map_smul' := fun c z ↦ by
        funext i
        simp [Matrix.smul_vecMul, Finset.smul_sum] }
  suffices h : Submodule.span ℂ (Set.range fun p : κ × α × α ↦
      fun i ↦ y p.1 p.2.1 ᵥ* A (i, p.2.2)) ≤ (Submodule.span ℂ (Set.range
        fun p : (κ × α × ι) × α × α ↦ fun i ↦ E.stack A y p.1 p.2.1 ᵥ*
          mulTensor A U (i, p.2.2))).comap L from h (hy b)
  rw [Submodule.span_le]
  rintro _ ⟨⟨b', k', l⟩, rfl⟩
  have h : L (fun i ↦ y b' k' ᵥ* A (i, l)) = ∑ q : ι × α, star (E.move (l, s) q) •
      fun i ↦ E.stack A y (b', k', q.1) k ᵥ* mulTensor A U (i, q.2) := by
    funext i
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, stack_vecMul,
      Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [← map_smul, ← map_sum, E.sum_star_move_smul]
    rw [Finset.sum_eq_single l (fun j _ hj ↦ by simp [hj]) (by simp), ite_eq_left rfl]
  rw [SetLike.mem_coe, Submodule.mem_comap, h]
  exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨((b', k', q.1), k, q.2), rfl⟩)

/-! ### Fusion of two ends -/

/-- The fusion operator of two ends: place them on neighbouring sites, close the two bonds by `W`,
and remove the end of the fused string. For the first source factors this is `λ^R` of
arXiv:2502.20257, `eq:lambda_R`. -/
noncomputable def fuse {A : MPTensor (α × α) (Fin D₁)} {B : MPTensor (α × α) (Fin D₂)}
    {C : MPTensor (α × α) (Fin D₃)} (E₁ : StringEnd A ι₁) (E₂ : StringEnd B ι₂)
    (E₃ : StringEnd C ι₃) (W : Matrix (Fin (D₁ * D₂)) (Fin D₃) ℂ) :
    Matrix (α × ι₃) (ι₁ × ι₂) ℂ :=
  Matrix.of fun p q ↦ ∑ i, E₃.dual p.2 i ⬝ᵥ (E₂.stack A E₁.vec (q.1, p.1, q.2) i ᵥ* W)

/-- A reachable end closed by the right tensor of a reduction is a combination of ends of the
reduced string. -/
theorem _root_.MPOTensor.IsReachable.vecMul_reduction_eq_sum {κ : Type*}
    {A : MPTensor (α × α) (Fin D₁)} {C : MPTensor (α × α) (Fin D₃)} {y : κ → α → Fin D₁ → ℂ}
    (hy : IsReachable A y) (E : StringEnd C ι₃) {V : Matrix (Fin D₃) (Fin D₁) ℂ}
    {W : Matrix (Fin D₁) (Fin D₃) ℂ} (h : IsReduction A C V W) (hAC : SameMPV₂Pos A C)
    (b : κ) (i : α) :
    y b i ᵥ* W = ∑ s, (∑ i, E.dual s i ⬝ᵥ (y b i ᵥ* W)) • E.vec s i := by
  suffices H : ∃ c : ι₃ → ℂ, ∀ i, y b i ᵥ* W = ∑ s, c s • E.vec s i by
    obtain ⟨c, hc⟩ := H
    rw [hc i]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [E.coeff_eq hc s]
  refine Submodule.span_induction (p := fun z _ ↦ ∃ c : ι₃ → ℂ, ∀ i, z i ᵥ* W =
    ∑ s, c s • E.vec s i) ?_ ⟨0, by simp⟩ ?_ ?_ (hy b)
  · rintro _ ⟨⟨a, k, j⟩, rfl⟩
    exact ⟨_, fun i ↦ (hy.vecMul_mul_reduction h hAC a k (i, j)).trans (E.vecMul_letter _ i j)⟩
  · rintro z z' _ _ ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨c + c', fun i ↦ by
      simp [Matrix.add_vecMul, hc, hc', add_smul, Finset.sum_add_distrib]⟩
  · rintro r z _ ⟨c, hc⟩
    exact ⟨r • c, fun i ↦ by simp [Matrix.smul_vecMul, hc, Finset.smul_sum, smul_smul]⟩

section Fuse

variable {A : MPTensor (α × α) (Fin D₁)} {B : MPTensor (α × α) (Fin D₂)}
  {C : MPTensor (α × α) (Fin D₃)} (E₁ : StringEnd A ι₁) (E₂ : StringEnd B ι₂)
  (E₃ : StringEnd C ι₃) {V : Matrix (Fin D₃) (Fin (D₁ * D₂)) ℂ}
  {W : Matrix (Fin (D₁ * D₂)) (Fin D₃) ℂ}

/-- **The fusing identity.** Two neighbouring ends closed by the fusion tensor are one end of the
fused string preceded by the fusion operator. Source: arXiv:2502.20257, `eq:lambda_R` and
`eq:fus_def_2`. -/
theorem fuse_spec (h : IsReduction (mulTensor A B) C V W)
    (hAB : SameMPV₂Pos (mulTensor A B) C) (a : ι₁) (b : ι₂) (k i : α) :
    E₂.stack A E₁.vec (a, k, b) i ᵥ* W =
      ∑ s, fuse E₁ E₂ E₃ W (k, s) (a, b) • E₃.vec s i :=
  (E₂.isReachable_stack E₁.isReachable).vecMul_reduction_eq_sum E₃ h hAB (a, k, b) i

/-- Two choices of fusion tensors give proportional fusion operators. -/
theorem exists_fuse_eq_smul_fuse (hC : Kraus.IsNormal C)
    (h : IsReduction (mulTensor A B) C V W) (hAB : SameMPV₂Pos (mulTensor A B) C)
    {V' : Matrix (Fin D₃) (Fin (D₁ * D₂)) ℂ} {W' : Matrix (Fin (D₁ * D₂)) (Fin D₃) ℂ}
    (h' : IsReduction (mulTensor A B) C V' W') :
    ∃ z : ℂ, z ≠ 0 ∧ fuse E₁ E₂ E₃ W = z • fuse E₁ E₂ E₃ W' := by
  obtain ⟨z, hz, hw⟩ := h.exists_boundary_dressed_proportional h' hC
    (h.bondDim_isReductionResidualNilpotencyBound hAB)
    (h'.bondDim_isReductionResidualNilpotencyBound hAB)
  refine ⟨z⁻¹, inv_ne_zero hz, ?_⟩
  have hv : ∀ p i, E₂.stack A E₁.vec p i ᵥ* W = z⁻¹ • (E₂.stack A E₁.vec p i ᵥ* W') := by
    intro p i
    rw [← sub_eq_zero, ← Matrix.vecMul_smul, ← Matrix.vecMul_sub]
    refine (E₂.isReachable_stack E₁.isReachable).vecMul_eq_zero
      (n := 2 * (D₁ * D₂) + 1) _ (fun w hlen ↦ ?_) p i
    rw [Matrix.mul_sub, Matrix.mul_smul, (hw w (by omega)).2, sub_self]
  ext p q
  simp only [fuse, Matrix.of_apply, Matrix.smul_apply, hv, dotProduct_smul, Finset.smul_sum]

/-- Rescaling the fusion tensor rescales the fusion operator. -/
theorem fuse_smul (z : ℂ) : fuse E₁ E₂ E₃ (z • W) = z • fuse E₁ E₂ E₃ W := by
  ext p q
  simp only [fuse, Matrix.of_apply, Matrix.smul_apply, Matrix.vecMul_smul, dotProduct_smul,
    Finset.smul_sum]

/-- The movement of two neighbouring ends by one site. -/
noncomputable def movePair : Matrix (α × ι₁ × ι₂) ((ι₁ × ι₂) × α) ℂ :=
  Matrix.of fun p q ↦ ∑ k, E₁.move (p.1, p.2.1) (q.1.1, k) * E₂.move (k, p.2.2) (q.1.2, q.2)

theorem stack_vecMul_eq_movePair (a : ι₁) (b : ι₂) (l k i j : α) :
    E₂.stack A E₁.vec (a, l, b) k ᵥ* mulTensor A B (i, j) =
      ∑ p : ι₁ × ι₂, movePair E₁ E₂ (l, p) ((a, b), j) • E₂.stack A E₁.vec (p.1, k, p.2) i := by
  have hL : ∀ m n, vecKron (E₁.vec a l ᵥ* A (k, m) ᵥ* A (i, n)) (E₂.vec b m ᵥ* B (n, j)) =
      ∑ p : ι₁ × ι₂, (E₁.move (l, p.1) (a, m) * E₂.move (m, p.2) (b, j)) •
        vecKron (E₁.vec p.1 k ᵥ* A (i, n)) (E₂.vec p.2 n) := fun m n ↦ by
    rw [E₁.vec_vecMul, E₂.vec_vecMul, Matrix.sum_vecMul]
    simp_rw [Matrix.smul_vecMul]
    exact vecKron_sum_smul _ _ _ _
  calc _ = ∑ n, ∑ m, ∑ p : ι₁ × ι₂, (E₁.move (l, p.1) (a, m) * E₂.move (m, p.2) (b, j)) •
        vecKron (E₁.vec p.1 k ᵥ* A (i, n)) (E₂.vec p.2 n) := by
        rw [stack_vecMul]
        exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ hL m n
    _ = ∑ n, ∑ p : ι₁ × ι₂, movePair E₁ E₂ (l, p) ((a, b), j) •
        vecKron (E₁.vec p.1 k ᵥ* A (i, n)) (E₂.vec p.2 n) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ ↦ (Finset.sum_smul ..).symm
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ ↦ (Finset.smul_sum ..).symm

theorem movePair_mul_conjTranspose : movePair E₁ E₂ * (movePair E₁ E₂)ᴴ = 1 := by
  let P : Matrix (α × ι₁ × ι₂) ((ι₁ × α) × ι₂) ℂ :=
    (E₁.move ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)).submatrix (Equiv.prodAssoc α ι₁ ι₂).symm (Equiv.refl _)
  let Q : Matrix ((ι₁ × α) × ι₂) ((ι₁ × ι₂) × α) ℂ :=
    ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ E₂.move).submatrix (Equiv.prodAssoc ι₁ α ι₂) (Equiv.prodAssoc ι₁ ι₂ α)
  have hP : P * Pᴴ = 1 := by
    simp only [P, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, E₁.move_mul_conjTranspose,
      Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_kronecker_one,
      Matrix.submatrix_one_equiv]
  have hQ : Q * Qᴴ = 1 := by
    simp only [Q, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, E₂.move_mul_conjTranspose,
      Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_kronecker_one,
      Matrix.submatrix_one_equiv]
  have h : movePair E₁ E₂ = P * Q := by
    ext ⟨l, s, t⟩ ⟨⟨a, b⟩, j⟩
    simp only [movePair, P, Q, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodAssoc_apply,
      Equiv.prodAssoc_symm_apply, Equiv.refl_apply, Matrix.one_apply]
    simp
  rw [h, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul, hP]

/-- **Moving the ends commutes with fusing them.** -/
theorem fuse_movePair (h : IsReduction (mulTensor A B) C V W)
    (hAB : SameMPV₂Pos (mulTensor A B) C) (k l : α) (t : ι₃) (q : ι₁ × ι₂) (j : α) :
    ∑ p, fuse E₁ E₂ E₃ W (k, t) p * movePair E₁ E₂ (l, p) (q, j) =
      ∑ s, E₃.move (k, t) (s, j) * fuse E₁ E₂ E₃ W (l, s) q := by
  have hL : ∀ i, E₂.stack A E₁.vec (q.1, l, q.2) k ᵥ* mulTensor A B (i, j) ᵥ* W =
      ∑ t, (∑ p, fuse E₁ E₂ E₃ W (k, t) p * movePair E₁ E₂ (l, p) (q, j)) • E₃.vec t i := by
    intro i
    simp only [stack_vecMul_eq_movePair, Matrix.sum_vecMul, Matrix.smul_vecMul,
      fuse_spec E₁ E₂ E₃ h hAB, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
  have hR : ∀ i, E₂.stack A E₁.vec (q.1, l, q.2) k ᵥ* mulTensor A B (i, j) ᵥ* W =
      ∑ t, (∑ s, E₃.move (k, t) (s, j) * fuse E₁ E₂ E₃ W (l, s) q) • E₃.vec t i := by
    intro i
    rw [(E₂.isReachable_stack E₁.isReachable).vecMul_mul_reduction h hAB,
      fuse_spec E₁ E₂ E₃ h hAB]
    simp only [Matrix.sum_vecMul, Matrix.smul_vecMul, E₃.vec_vecMul, Finset.smul_sum, smul_smul,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
  rw [E₃.coeff_eq hL t, E₃.coeff_eq hR t]

omit [Fintype ι₁] [DecidableEq ι₁] in
/-- An operator on the input space that commutes with the movement of an end of an injective
string is a scalar. -/
theorem eq_smul_one_of_commute_move (E : StringEnd U ι) (hU : Kraus.IsInjective U)
    (q : Matrix ι ι ℂ)
    (hq : ((1 : Matrix α α ℂ) ⊗ₖ q) * E.move = E.move * (q ⊗ₖ (1 : Matrix α α ℂ))) :
    ∃ c : ℂ, q = c • 1 := by
  let y : ι → α → Fin D → ℂ := fun s i ↦ ∑ t, q t s • E.vec t i
  let U' : α × α → Matrix (Fin D) (Fin D) ℂ := fun p ↦
    Matrix.of fun a b ↦ ∑ s, E.cut s a p.2 * y s p.1 b
  have hq' : ∀ k t s j, ∑ r, E.move (k, r) (s, j) * q t r =
      ∑ r, E.move (k, t) (r, j) * q r s := fun k t s j ↦ by
    have := congrFun₂ hq (k, t) (s, j)
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply] at this
    simpa [mul_comm] using this
  have hyU : ∀ s k i j, y s k ᵥ* U (i, j) = ∑ t, E.move (k, t) (s, j) • y t i := by
    intro s k i j
    simp only [y, Matrix.sum_vecMul, Matrix.smul_vecMul, E.vec_vecMul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_smul, ← Finset.sum_smul, hq' k t s j]
    exact congrArg (· • _) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have hxU' : ∀ s k i j, E.vec s k ᵥ* U' (i, j) = ∑ t, E.move (k, t) (s, j) • y t i := by
    intro s k i j
    funext b
    simp only [U', move, Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdet : ∀ M : Matrix (Fin D) (Fin D) ℂ, (∀ s k, E.vec s k ᵥ* M = 0) → M = 0 := by
    intro M hM
    have hUM : ∀ p, U p * M = 0 := fun p ↦ by
      ext a b
      have : U p a = ∑ s, E.cut s a p.2 • E.vec s p.1 := by
        funext b; simp [← E.letter_eq]
      rw [Matrix.mul_apply_eq_vecMul, this, Matrix.sum_vecMul]
      simp [Matrix.smul_vecMul, hM]
    have : ∀ X : Matrix (Fin D) (Fin D) ℂ, X * M = 0 := fun X ↦ by
      have hX : X ∈ Submodule.span ℂ (Set.range U) := hU.span_eq_top ▸ Submodule.mem_top
      induction hX using Submodule.span_induction with
      | mem _ h => obtain ⟨p, rfl⟩ := h; exact hUM p
      | zero => simp
      | add _ _ _ _ h h' => rw [Matrix.add_mul, h, h', add_zero]
      | smul _ _ _ h => rw [Matrix.smul_mul, h, smul_zero]
    simpa using this 1
  obtain ⟨c, hc⟩ : ∃ c : α × α → ℂ, ∑ p, c p • U p = 1 := by
    have h1 : (1 : Matrix (Fin D) (Fin D) ℂ) ∈ Submodule.span ℂ (Set.range U) :=
      hU.span_eq_top ▸ Submodule.mem_top
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).1 h1
  let T := ∑ p, c p • U' p
  have hT : ∀ s k, E.vec s k ᵥ* T = y s k := fun s k ↦ by
    calc _ = ∑ p, c p • (y s k ᵥ* U p) := by
          simp only [T, Matrix.vecMul_sum, Matrix.vecMul_smul, hxU', hyU]
      _ = y s k ᵥ* ∑ p, c p • U p := by simp only [Matrix.vecMul_sum, Matrix.vecMul_smul]
      _ = _ := by rw [hc, Matrix.vecMul_one]
  have hcomm : ∀ p, U p * T = T * U p := fun p ↦ by
    refine sub_eq_zero.1 (hdet _ fun s k ↦ ?_)
    rw [Matrix.vecMul_sub, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hT, hyU, E.vec_vecMul,
      Matrix.sum_vecMul]
    simp [Matrix.smul_vecMul, hT]
  obtain ⟨z, hz⟩ : ∃ z : ℂ, T = z • 1 := by
    have hall : ∀ X : Matrix (Fin D) (Fin D) ℂ, X * T = T * X := fun X ↦ by
      have hX : X ∈ Submodule.span ℂ (Set.range U) := hU.span_eq_top ▸ Submodule.mem_top
      induction hX using Submodule.span_induction with
      | mem _ h => obtain ⟨p, rfl⟩ := h; exact hcomm p
      | zero => simp
      | add _ _ _ _ h h' => rw [Matrix.add_mul, h, h', Matrix.mul_add]
      | smul _ _ _ h => rw [Matrix.smul_mul, h, Matrix.mul_smul]
    obtain ⟨z, hz⟩ := (Matrix.mem_range_scalar_iff_commute_single' (M := T)).2
      fun i j ↦ hall _
    exact ⟨z, by rw [← hz, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩
  refine ⟨z, ?_⟩
  ext t s
  have h1 : ∀ i, y s i = ∑ t, (z • (1 : Matrix ι ι ℂ)) t s • E.vec t i := fun i ↦ by
    rw [← hT, hz]
    simp [Matrix.vecMul_smul, Matrix.one_apply]
  rw [E.coeff_eq (c := fun t ↦ q t s) (z := y s) (fun i ↦ rfl) t, ← E.coeff_eq h1 t]

/-- **Fusion operators are scalar multiples of coisometries.** -/
theorem exists_fuse_mul_conjTranspose [Nonempty α] (hC : Kraus.IsInjective C)
    (h : IsReduction (mulTensor A B) C V W) (hAB : SameMPV₂Pos (mulTensor A B) C) :
    ∃ c : ℂ, fuse E₁ E₂ E₃ W * (fuse E₁ E₂ E₃ W)ᴴ = c • 1 := by
  set lam := fuse E₁ E₂ E₃ W with hlam
  set w := E₃.move
  set M := movePair E₁ E₂
  let S : α → Matrix ι₃ (ι₁ × ι₂) ℂ := fun l ↦ lam.submatrix (fun s ↦ (l, s)) id
  let m : α → Matrix (ι₁ × ι₂) ((ι₁ × ι₂) × α) ℂ := fun l ↦ M.submatrix (fun p ↦ (l, p)) id
  have hS : ∀ l, lam * m l = w * (S l ⊗ₖ (1 : Matrix α α ℂ)) := fun l ↦ by
    ext ⟨k, t⟩ ⟨q, j⟩
    simp only [m, S, Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type (α₁ := ι₃), Matrix.one_apply]
    simpa using fuse_movePair E₁ E₂ E₃ h hAB k l t q j
  have hm : ∀ l l', m l * (m l')ᴴ = if l = l' then 1 else 0 := fun l l' ↦ by
    ext p p'
    have := congrFun₂ (movePair_mul_conjTranspose E₁ E₂) (l, p) (l', p')
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Prod.mk.injEq] at this
    simp only [m, M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id, this]
    by_cases hl : l = l' <;> simp [hl, Matrix.one_apply]
  have hQ : ∀ l l', (S l * (S l')ᴴ) ⊗ₖ (1 : Matrix α α ℂ) =
      if l = l' then wᴴ * (lam * lamᴴ) * w else 0 := fun l l' ↦ by
    have hw : wᴴ * w = 1 := E₃.conjTranspose_mul_move
    have e : ∀ l, S l ⊗ₖ (1 : Matrix α α ℂ) = wᴴ * (lam * m l) := fun l ↦ by
      rw [hS, ← Matrix.mul_assoc, hw, Matrix.one_mul]
    calc _ = (S l ⊗ₖ (1 : Matrix α α ℂ)) * (S l' ⊗ₖ (1 : Matrix α α ℂ))ᴴ := by
          rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
            Matrix.mul_one]
      _ = wᴴ * (lam * (m l * (m l')ᴴ) * lamᴴ) * w := by
          rw [e, e]
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = _ := by rw [hm]; split_ifs <;> simp
  obtain ⟨l₀⟩ := ‹Nonempty α›
  have hcancel : ∀ X Y : Matrix ι₃ ι₃ ℂ, X ⊗ₖ (1 : Matrix α α ℂ) = Y ⊗ₖ (1 : Matrix α α ℂ) →
      X = Y := fun X Y hXY ↦ by
    ext s t
    simpa using congrFun₂ hXY (s, l₀) (t, l₀)
  set q := S l₀ * (S l₀)ᴴ with hq
  have hlamq : lam * lamᴴ = (1 : Matrix α α ℂ) ⊗ₖ q := by
    ext ⟨l, s⟩ ⟨l', t⟩
    have h1 : S l * (S l')ᴴ = if l = l' then q else 0 := by
      by_cases hl : l = l'
      · subst hl
        rw [ite_eq_left rfl]
        exact hcancel _ _ (by rw [hQ, hq, hQ, ite_eq_left rfl, ite_eq_left rfl])
      · rw [ite_eq_right hl]
        exact hcancel _ _ (by rw [hQ, ite_eq_right hl, Matrix.zero_kronecker])
    have h2 := congrFun₂ h1 s t
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
    calc _ = (S l * (S l')ᴴ) s t := rfl
      _ = _ := by rw [h2]; split_ifs <;> simp
  obtain ⟨c, hc⟩ := E₃.eq_smul_one_of_commute_move hC q <| by
    have := hQ l₀ l₀
    rw [ite_eq_left rfl, ← hq] at this
    rw [this, hlamq, Matrix.mul_assoc, ← Matrix.mul_assoc w, E₃.move_mul_conjTranspose,
      ← Matrix.mul_assoc, Matrix.one_mul]
  exact ⟨c, by rw [hlamq, hc, Matrix.kronecker_smul, Matrix.one_kronecker_one]⟩

/-- The fusion operator onto a nontrivial injective string does not vanish. -/
theorem fuse_ne_zero (hD : 0 < D₃) (hC : Kraus.IsInjective C)
    (h : IsReduction (mulTensor A B) C V W) (hAB : SameMPV₂Pos (mulTensor A B) C) :
    fuse E₁ E₂ E₃ W ≠ 0 := by
  intro h0
  have hstack : ∀ p i, E₂.stack A E₁.vec p i ᵥ* W = 0 := fun p i ↦ by
    rw [fuse_spec E₁ E₂ E₃ h hAB, h0]
    simp
  have hword : ∀ p q, mulTensor A B p * mulTensor A B q * W = 0 := by
    rintro ⟨i₀, k₀⟩ ⟨i, k⟩
    have hkey : ∀ (u : Fin D₁ → ℂ) (v : Fin D₂ → ℂ),
        vecKron u v ᵥ* mulTensor A B (i₀, k₀) ᵥ* mulTensor A B (i, k) ᵥ* W = 0 := by
      intro u v
      simp only [vecKron_vecMul_mulTensor, Matrix.sum_vecMul]
      refine Finset.sum_eq_zero fun j₀ _ ↦ ?_
      rw [← Matrix.sum_vecMul]
      calc _ = (∑ p : ι₁ × ι₂, ((u ⬝ᵥ fun a ↦ E₁.cut p.1 a j₀) *
              ((v ᵥ* B (j₀, k₀)) ⬝ᵥ fun a ↦ E₂.cut p.2 a k)) •
              E₂.stack A E₁.vec (p.1, i₀, p.2) i) ᵥ* W := by
            congr 1
            simp only [stack, Finset.smul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [E₁.vecMul_letter u, E₂.vecMul_letter _ j k, Matrix.sum_vecMul]
            simp_rw [Matrix.smul_vecMul]
            exact vecKron_sum_smul _ _ _ _
        _ = 0 := by simp [Matrix.sum_vecMul, Matrix.smul_vecMul, hstack]
    refine eq_of_vecKron_vecMul_eq fun u v ↦ ?_
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hkey, Matrix.vecMul_zero]
  have hCC : ∀ p q, C p * C q = 0 := fun p q ↦ by
    have := h.evalWord [p, q]
    simp only [Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one] at this
    rw [← this, Matrix.mul_assoc, hword, Matrix.mul_zero]
  have hall : ∀ X Y : Matrix (Fin D₃) (Fin D₃) ℂ, X * Y = 0 := by
    have h1 : ∀ p, ∀ Y : Matrix (Fin D₃) (Fin D₃) ℂ, C p * Y = 0 := fun p Y ↦ by
      have hY : Y ∈ Submodule.span ℂ (Set.range C) := hC.span_eq_top ▸ Submodule.mem_top
      induction hY using Submodule.span_induction with
      | mem _ h => obtain ⟨q, rfl⟩ := h; exact hCC p q
      | zero => simp
      | add _ _ _ _ h h' => rw [Matrix.mul_add, h, h', add_zero]
      | smul _ _ _ h => rw [Matrix.mul_smul, h, smul_zero]
    intro X Y
    have hX : X ∈ Submodule.span ℂ (Set.range C) := hC.span_eq_top ▸ Submodule.mem_top
    induction hX using Submodule.span_induction with
    | mem _ h => obtain ⟨q, rfl⟩ := h; exact h1 q Y
    | zero => simp
    | add _ _ _ _ h h' => rw [Matrix.add_mul, h, h', add_zero]
    | smul _ _ _ h => rw [Matrix.smul_mul, h, smul_zero]
  have := congrFun₂ (hall 1 1) ⟨0, hD⟩ ⟨0, hD⟩
  simp at this

/-- **The fusion operator is a coisometry**, after rescaling the fusion tensor by a scalar.
Source: arXiv:2502.20257, Proposition `prop:unitarity_and_gauges`. -/
theorem exists_smul_fuse_mul_conjTranspose_eq_one (hD : 0 < D₃) (hC : Kraus.IsInjective C)
    (h : IsReduction (mulTensor A B) C V W) (hAB : SameMPV₂Pos (mulTensor A B) C) :
    ∃ z : ℂ, z ≠ 0 ∧ (z • fuse E₁ E₂ E₃ W) * (z • fuse E₁ E₂ E₃ W)ᴴ = 1 := by
  have hne := fuse_ne_zero E₁ E₂ E₃ hD hC h hAB
  obtain ⟨⟨k, s⟩, q, hkq⟩ : ∃ p q, fuse E₁ E₂ E₃ W p q ≠ 0 := by
    by_contra! h0
    exact hne (by ext p q; exact h0 p q)
  have : Nonempty α := ⟨k⟩
  obtain ⟨c, hc⟩ := exists_fuse_mul_conjTranspose E₁ E₂ E₃ hC h hAB
  set L := fuse E₁ E₂ E₃ W
  have hcr : c = ((∑ x, ‖L (k, s) x‖ ^ 2 : ℝ) : ℂ) := by
    have := congrFun₂ hc (k, s) (k, s)
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.mul_apply] at this
    rw [← this]
    push_cast
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj']
  set r : ℝ := ∑ x, ‖L (k, s) x‖ ^ 2
  have hr : 0 < r := lt_of_lt_of_le (by positivity : 0 < ‖L (k, s) q‖ ^ 2)
    (Finset.single_le_sum (f := fun x ↦ ‖L (k, s) x‖ ^ 2) (fun _ _ ↦ by positivity)
      (Finset.mem_univ q))
  refine ⟨((Real.sqrt r)⁻¹ : ℝ), by exact_mod_cast (inv_pos.2 (Real.sqrt_pos.2 hr)).ne', ?_⟩
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hc, hcr, smul_smul, smul_smul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← mul_inv, Real.mul_self_sqrt hr.le, inv_mul_cancel₀ hr.ne', Complex.ofReal_one,
    one_smul]

end Fuse

section Associativity

variable {A : MPTensor (α × α) (Fin D₁)} {B : MPTensor (α × α) (Fin D₂)}
  {D₁₂ : ℕ} {AB : MPTensor (α × α) (Fin D₁₂)}

/-- Fusing the first two of three neighbouring ends. -/
theorem stack_stack_vecMul_kronId (E₁ : StringEnd A ι₁) (E₂ : StringEnd B ι₂)
    {C : MPTensor (α × α) (Fin D₃)} (E₃ : StringEnd C ι₃) (E₁₂ : StringEnd AB ι)
    {V : Matrix (Fin D₁₂) (Fin (D₁ * D₂)) ℂ} {W : Matrix (Fin (D₁ * D₂)) (Fin D₁₂) ℂ}
    (h : IsReduction (mulTensor A B) AB V W) (hAB : SameMPV₂Pos (mulTensor A B) AB)
    (a : ι₁) (b : ι₂) (c : ι₃) (l m i : α) :
    E₃.stack (mulTensor A B) (E₂.stack A E₁.vec) ((a, l, b), m, c) i ᵥ* kronId W D₃ =
      ∑ s, fuse E₁ E₂ E₁₂ W (l, s) (a, b) • E₃.stack AB E₁₂.vec (s, m, c) i := by
  have hp : ∀ p, vecKron (E₂.stack A E₁.vec (a, l, b) m ᵥ* mulTensor A B (i, p) ᵥ* W)
      (E₃.vec c p) = ∑ s, fuse E₁ E₂ E₁₂ W (l, s) (a, b) •
        vecKron (E₁₂.vec s m ᵥ* AB (i, p)) (E₃.vec c p) := fun p ↦ by
    rw [(E₂.isReachable_stack E₁.isReachable).vecMul_mul_reduction h hAB,
      fuse_spec E₁ E₂ E₁₂ h hAB, Matrix.sum_vecMul, map_sum, LinearMap.sum_apply]
    simp only [Matrix.smul_vecMul, map_smul, LinearMap.smul_apply]
  rw [stack, Matrix.sum_vecMul]
  simp only [vecKron_vecMul_kronId, hp]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ (Finset.smul_sum ..).symm

/-- Fusing the last two of three neighbouring ends, after the first has been moved by one site. -/
theorem stack_stack_vecMul_idKron (E₁ : StringEnd A ι₁) (E₂ : StringEnd B ι₂)
    {C : MPTensor (α × α) (Fin D₃)} (E₃ : StringEnd C ι₃) {D₂₃ : ℕ}
    {BC : MPTensor (α × α) (Fin D₂₃)} (E₂₃ : StringEnd BC ι)
    {V : Matrix (Fin D₂₃) (Fin (D₂ * D₃)) ℂ} {W : Matrix (Fin (D₂ * D₃)) (Fin D₂₃) ℂ}
    (h : IsReduction (mulTensor B C) BC V W) (hBC : SameMPV₂Pos (mulTensor B C) BC)
    (a : ι₁) (b : ι₂) (c : ι₃) (l m i : α) :
    E₃.stack (mulTensor A B) (E₂.stack A E₁.vec) ((a, l, b), m, c) i ᵥ*
        mulTensorAssocMatrix D₁ D₂ D₃ ᵥ* idKron D₁ W =
      ∑ j, ∑ p : ι₁ × ι, (E₁.move (l, p.1) (a, j) * fuse E₂ E₃ E₂₃ W (j, p.2) (b, c)) •
        E₂₃.stack A E₁.vec (p.1, m, p.2) i := by
  have h1 : E₃.stack (mulTensor A B) (E₂.stack A E₁.vec) ((a, l, b), m, c) i ᵥ*
      mulTensorAssocMatrix D₁ D₂ D₃ =
      ∑ j, ∑ n, vecKron (E₁.vec a l ᵥ* A (m, j) ᵥ* A (i, n)) (E₃.stack B E₂.vec (b, j, c) n) := by
    simp only [stack, Matrix.sum_vecMul, map_sum, LinearMap.sum_apply, vecKron_vecMul_mulTensor,
      vecKron_vecMul_mulTensorAssocMatrix]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
  rw [h1]
  simp only [Matrix.sum_vecMul, vecKron_vecMul_idKron]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hn : ∀ n, vecKron (E₁.vec a l ᵥ* A (m, j) ᵥ* A (i, n))
      (E₃.stack B E₂.vec (b, j, c) n ᵥ* W) =
      ∑ p : ι₁ × ι, (E₁.move (l, p.1) (a, j) * fuse E₂ E₃ E₂₃ W (j, p.2) (b, c)) •
        vecKron (E₁.vec p.1 m ᵥ* A (i, n)) (E₂₃.vec p.2 n) := fun n ↦ by
    rw [fuse_spec E₂ E₃ E₂₃ h hBC, E₁.vec_vecMul, Matrix.sum_vecMul]
    simp_rw [Matrix.smul_vecMul]
    exact vecKron_sum_smul _ _ _ _
  simp only [hn]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ (Finset.smul_sum ..).symm

end Associativity

/-! ### The end of the identity string -/

variable (U) in
/-- The end of the identity string, whose input is the site it ends on. -/
def identity (hD : D = 1)
    (hU : ∀ i j, U (i, j) = if i = j then 1 else 0) : StringEnd U α where
  vec s i _ := if s = i then 1 else 0
  cut s _ j := if s = j then 1 else 0
  dual s i _ := if s = i then 1 else 0
  letter_eq i j a b := by
    subst hD
    rw [hU]
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ) a b = 1 := by
      rw [Subsingleton.elim a b, Matrix.one_apply_eq]
    by_cases h : i = j <;> simp [h, h1]
  dual_vec s t := by
    subst hD
    simp [dotProduct]
  move_unitary := by
    subst hD
    have h : (Matrix.of fun (p : α × α) (q : α × α) ↦
        (fun _ : Fin 1 ↦ if q.1 = p.1 then (1 : ℂ) else 0) ⬝ᵥ
          fun _ ↦ if p.2 = q.2 then 1 else 0) = 1 := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      by_cases h1 : a = a' <;> by_cases h2 : b = b' <;>
        simp [dotProduct, Matrix.one_apply, h1, h2, eq_comm]
    rw [h]
    constructor <;> simp [Matrix.IsIsometry, Matrix.IsCoisometry]

/-- The movement operator of the identity string is trivial. -/
theorem move_identity {U : MPTensor (α × α) (Fin D)} (hD : D = 1)
    (hU : ∀ i j, U (i, j) = if i = j then 1 else 0) :
    (identity U hD hU).move = 1 := by
  subst hD
  ext ⟨a, b⟩ ⟨a', b'⟩
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;>
    simp [move, identity, dotProduct, Matrix.one_apply, h1, h2, eq_comm]

section Identity

variable {A : MPTensor (α × α) (Fin D₁)} (E : StringEnd A ι) {U : MPTensor (α × α) (Fin D)}
  (hD : D = 1) (hU : ∀ i j, U (i, j) = if i = j then 1 else 0)

/-- Placing the end of the identity string to the right of an end moves the latter. -/
theorem stack_identity_right (a : ι) (k b i : α) :
    (identity U hD hU).stack A E.vec (a, k, b) i =
      vecKron (E.vec a k ᵥ* A (i, b)) (fun _ : Fin D ↦ 1) := by
  rw [stack, Finset.sum_eq_single b (fun j _ hj ↦ ?_) (by simp)]
  · simp [identity]
  · have : (identity U hD hU).vec b j = 0 := by
      funext x; simp [identity, hj.symm]
    rw [this, map_zero]

/-- Placing the end of the identity string to the left of an end leaves the latter in place. -/
theorem stack_identity_left (a k i : α) (b : ι) :
    E.stack U (identity U hD hU).vec (a, k, b) i =
      if a = k then vecKron (fun _ : Fin D ↦ 1) (E.vec b i) else 0 := by
  have h : ∀ j, (identity U hD hU).vec a k ᵥ* U (i, j) =
      if a = k ∧ i = j then (fun _ ↦ 1 : Fin D → ℂ) else 0 := fun j ↦ by
    subst hD
    rw [hU]
    funext x
    by_cases h1 : a = k <;> by_cases h2 : i = j <;>
      simp [identity, h1, h2, Matrix.vecMul, dotProduct, Matrix.one_apply, Subsingleton.elim _ x]
  simp only [stack, h]
  by_cases h1 : a = k
  · rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
    simp [h1]
  · simp [h1]

/-- The canonical fusion tensor of a string with a one-dimensional bond on its right. -/
def unitRight (D₁ D : ℕ) : Matrix (Fin (D₁ * D)) (Fin D₁) ℂ :=
  Matrix.of fun p a ↦ if (finProdFinEquiv.symm p).1 = a then 1 else 0

/-- The canonical fusion tensor of a string with a one-dimensional bond on its left. -/
def unitLeft (D D₁ : ℕ) : Matrix (Fin (D * D₁)) (Fin D₁) ℂ :=
  Matrix.of fun p a ↦ if (finProdFinEquiv.symm p).2 = a then 1 else 0

omit [Fintype α] [DecidableEq α] in
theorem vecKron_vecMul_unitRight (u : Fin D₁ → ℂ) (v : Fin D → ℂ) :
    vecKron u v ᵥ* unitRight D₁ D = (∑ x, v x) • u := by
  funext a
  rw [Matrix.vecMul, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [unitRight, vecKron_apply, mul_comm (u a), Finset.sum_mul]

omit [Fintype α] [DecidableEq α] in
theorem vecKron_vecMul_unitLeft (u : Fin D → ℂ) (v : Fin D₁ → ℂ) :
    vecKron u v ᵥ* unitLeft D D₁ = (∑ x, u x) • v := by
  funext a
  rw [Matrix.vecMul, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [unitLeft, vecKron_apply, Finset.sum_mul]

include hD hU in
theorem isReduction_unitRight :
    IsReduction (mulTensor A U) A (unitRight D₁ D)ᵀ (unitRight D₁ D) := by
  have h1 : (unitRight D₁ D)ᵀ * unitRight D₁ D = 1 := by
    subst hD
    ext a b
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp [unitRight, Matrix.one_apply, eq_comm]
  have h2 : ∀ p, mulTensor A U p * unitRight D₁ D = unitRight D₁ D * A p := by
    rintro ⟨i, k⟩
    refine eq_of_vecKron_vecMul_eq fun u v ↦ ?_
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, vecKron_vecMul_mulTensor,
      Matrix.sum_vecMul, vecKron_vecMul_unitRight, Finset.sum_eq_single k _ (by simp)]
    · rw [hU, ite_eq_left rfl, Matrix.vecMul_one, vecKron_vecMul_unitRight, Matrix.smul_vecMul]
    · intro j _ hj
      rw [hU, ite_eq_right hj, Matrix.vecMul_zero, map_zero, Matrix.zero_vecMul]
  simpa using IsReduction.of_intertwine h1 h2
    (show IsReduction A A 1 1 from ⟨by simp, fun w ↦ by simp⟩)

include hD hU in
theorem isReduction_unitLeft :
    IsReduction (mulTensor U A) A (unitLeft D D₁)ᵀ (unitLeft D D₁) := by
  have h1 : (unitLeft D D₁)ᵀ * unitLeft D D₁ = 1 := by
    subst hD
    ext a b
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp [unitLeft, Matrix.one_apply, eq_comm]
  have h2 : ∀ p, mulTensor U A p * unitLeft D D₁ = unitLeft D D₁ * A p := by
    rintro ⟨i, k⟩
    refine eq_of_vecKron_vecMul_eq fun u v ↦ ?_
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, vecKron_vecMul_mulTensor,
      Matrix.sum_vecMul, vecKron_vecMul_unitLeft, Finset.sum_eq_single i _ (by simp)]
    · rw [hU, ite_eq_left rfl, Matrix.vecMul_one, vecKron_vecMul_unitLeft, Matrix.smul_vecMul]
    · intro j _ hj
      rw [hU, ite_eq_right hj.symm, Matrix.vecMul_zero, map_zero, LinearMap.zero_apply,
        Matrix.zero_vecMul]
  simpa using IsReduction.of_intertwine h1 h2
    (show IsReduction A A 1 1 from ⟨by simp, fun w ↦ by simp⟩)

/-- Fusing with the identity string on the right moves the end: `λ^R_{g,e} = w_R^g`
(arXiv:2502.20257, `eq:simplecases`). -/
theorem fuse_identity_right :
    fuse E (identity U hD hU) E (unitRight D₁ D) = E.move := by
  ext ⟨k, s⟩ ⟨a, b⟩
  rw [fuse, Matrix.of_apply]
  refine (E.coeff_eq (c := fun s ↦ E.move (k, s) (a, b)) (fun i ↦ ?_) s).symm
  rw [stack_identity_right, vecKron_vecMul_unitRight, E.vec_vecMul]
  subst hD
  simp

/-- Fusing with the identity string on the left does nothing: `λ^R_{e,g} = 1`
(arXiv:2502.20257, `eq:simplecases`). -/
theorem fuse_identity_left :
    fuse (identity U hD hU) E E (unitLeft D D₁) = 1 := by
  ext ⟨k, s⟩ ⟨a, b⟩
  rw [fuse, Matrix.of_apply]
  refine (E.coeff_eq (c := fun s ↦ (1 : Matrix (α × ι) (α × ι) ℂ) (k, s) (a, b))
    (fun i ↦ ?_) s).symm
  rw [stack_identity_left]
  subst hD
  by_cases h : a = k
  · simp [h, vecKron_vecMul_unitLeft, Matrix.one_apply, Prod.ext_iff]
  · simp [h, Prod.ext_iff, Ne.symm h]

end Identity

/-! ### Ends of a given string -/

/-- Renaming the input space of an end. -/
def reindex {U : MPTensor (α × α) (Fin D)} (E : StringEnd U ι) (e : ι₁ ≃ ι) : StringEnd U ι₁ where
  vec s := E.vec (e s)
  cut s := E.cut (e s)
  dual s := E.dual (e s)
  letter_eq i j a b := by
    rw [E.letter_eq]
    exact (e.sum_comp fun s ↦ E.cut s a j * E.vec s i b).symm
  dual_vec s t := by simp [E.dual_vec, e.injective.eq_iff]
  move_unitary := E.move_unitary.reindex _ ((Equiv.refl α).prodCongr e.symm)
    (e.symm.prodCongr (Equiv.refl α))

/-- The end given by the first source factorization `U = X₁ Y₁`, whenever the gate `w_R` is
unitary. Source: arXiv:2502.20257, `eq:3-leg` and `eq:wLR`. -/
noncomputable def ofSourceFactors {U : MPTensor (α × α) (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (S : SourceFactors U ρ) (hS : (SourceFactors.sourceWR U S).IsUnitaryBetween) :
    StringEnd U (Fin r[U]) where
  vec s i b := S.X₁ (i, b) s
  cut s a j := S.Y₁ s (a, j)
  dual s i b := (S.X₁ᴴ * sourceWeight (α := α) ρ) s (i, b)
  letter_eq i j a b := by
    have := congrFun₂ S.sourceCutM₁_eq (i, b) (a, j)
    rw [Matrix.mul_apply] at this
    exact this.trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  dual_vec s t := by
    have := congrFun₂ S.X₁_weighted_isometry s t
    rwa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at this
  move_unitary := hS

end StringEnd

end MPOTensor
