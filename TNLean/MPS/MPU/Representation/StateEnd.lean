/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Representation.StringEnd
public import TNLean.MPS.Operator.ActionTensorReduction
import TNLean.MPS.Tensor.Reduction.ReductionResidual

/-!
# Matrix product unitary strings ending on a matrix product state

Let `U` be a matrix product unitary tensor with source factorization `U = X₁ Y₁` and let `B` be a
matrix product state tensor. A string `U ⋯ U` acting on `B ⋯ B` from some site to the right is cut
open on its left by the factor `X₁` and on its right by the factor `Y₁`. The right end, contracted
with one state tensor, is the matrix `rightEnd s : D_U ⊗ D_B → D_B` in which `s` is the leg of the
rank space. The product tensor factors through it (`StringEnd.actTensor_eq_sum`), and it is moved
by the unitary gate `w_R` (`StringEnd.actTensor_mul_rightEnd`).

As on the left (`TNLean.MPS.MPU.Representation.StringEnd`), an end that can be moved is reachable,
now from words of state tensors on its left: an identity valid behind every long word holds behind
the end. Therefore the left tensor of a reduction is pulled through exactly
(`IsRightReachable.pull_through`). The two ends of `U₁` and `U₂` on neighbouring sites are related
to the end of a fused string by the fusion operator (`StringEnd.evalWord_mul_fuse_rightEnd`).

Source: arXiv:2502.20257, `sec:MPUonMPS` and `sec:defect_tensors`, where the tensors are blocked
until all identities hold without words.
-/

@[expose] public section

open scoped Matrix Kronecker
open Matrix MPTensor

namespace MPOTensor

variable {α : Type*} [Fintype α] {D D₁ D₂ D₃ n m : ℕ}

/-! ### Ends reachable from the left -/

/-- A family of matrices `Y κ`, viewed as right ends of `T`-strings continued by `A`, is *right
reachable* if `Y κ Aˡ` is always a combination of the matrices `Tⁱ Y κ'`. -/
def IsRightReachable {κ : Type*} (T : MPTensor α (Fin m)) (A : MPTensor α (Fin n))
    (Y : κ → Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∀ b l, Y b * A l ∈ Submodule.span ℂ (Set.range fun p : α × κ ↦ T p.1 * Y p.2)

omit [Fintype α] in
/-- A matrix annihilated on its left by every letter of an injective tensor vanishes. -/
theorem _root_.Kraus.IsInjective.eq_zero_of_mul {A : MPTensor α (Fin n)} (hA : Kraus.IsInjective A)
    {M : Matrix (Fin m) (Fin n) ℂ} (h : ∀ l, M * A l = 0) : M = 0 := by
  have : ∀ X : Matrix (Fin n) (Fin n) ℂ, M * X = 0 := fun X ↦ by
    have hX : X ∈ Submodule.span ℂ (Set.range A) := hA.span_eq_top ▸ Submodule.mem_top
    induction hX using Submodule.span_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact h l
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mul_add, hx, hy, add_zero]
    | smul c x _ hx => rw [Matrix.mul_smul, hx, smul_zero]
  simpa using this 1

omit [Fintype α] in
/-- A matrix annihilated on its right by all words of one length of an injective tensor
vanishes. -/
theorem _root_.Kraus.IsInjective.eq_zero_of_evalWord_mul {A : MPTensor α (Fin n)}
    (hA : Kraus.IsInjective A) {M : Matrix (Fin n) (Fin m) ℂ} {N : ℕ}
    (h : ∀ w : List α, w.length = N → Kraus.evalWord A w * M = 0) : M = 0 := by
  induction N with
  | zero => simpa using h [] rfl
  | succ N ih =>
      refine ih fun w hw ↦ ?_
      have : ∀ X : Matrix (Fin n) (Fin n) ℂ, X * (Kraus.evalWord A w * M) = 0 := fun X ↦ by
        have hX : X ∈ Submodule.span ℂ (Set.range A) := hA.span_eq_top ▸ Submodule.mem_top
        induction hX using Submodule.span_induction with
        | mem x hx =>
            obtain ⟨l, rfl⟩ := hx
            simpa [Matrix.mul_assoc] using h (l :: w) (by simp [hw])
        | zero => simp
        | add x y _ _ hx hy => rw [Matrix.add_mul, hx, hy, add_zero]
        | smul c x _ hx => rw [Matrix.smul_mul, hx, smul_zero]
      simpa using this 1

namespace IsRightReachable

variable {κ κ' : Type*} {T : MPTensor α (Fin m)} {A : MPTensor α (Fin n)}
  {Y : κ → Matrix (Fin m) (Fin n) ℂ}

omit [Fintype α] in
/-- An identity in front of words of a fixed length holds in front of the end itself. -/
theorem mul_eq_zero (hY : IsRightReachable T A Y) (hA : Kraus.IsInjective A) {N k : ℕ}
    (M : Matrix (Fin k) (Fin m) ℂ)
    (hM : ∀ w : List α, w.length = N → M * Kraus.evalWord T w = 0) (b : κ) : M * Y b = 0 := by
  induction N generalizing M b with
  | zero =>
      have h : M = 0 := by simpa using hM [] rfl
      rw [h, Matrix.zero_mul]
  | succ N ih =>
      have hgen : ∀ (i : α) (b : κ), M * T i * Y b = 0 := fun i b ↦
        ih (M * T i) (fun w hw ↦ by
          simpa [Matrix.mul_assoc] using hM (i :: w) (by simp [hw])) b
      refine hA.eq_zero_of_mul fun l ↦ ?_
      rw [Matrix.mul_assoc]
      refine Submodule.span_induction (p := fun (Z : Matrix (Fin m) (Fin n) ℂ) _ ↦ M * Z = 0)
        ?_ (by simp) ?_ ?_ (hY b l)
      · rintro _ ⟨p, rfl⟩
        rw [← Matrix.mul_assoc]
        exact hgen _ _
      · intro Z Z' _ _ h h'
        rw [Matrix.mul_add, h, h', add_zero]
      · intro c Z _ h
        rw [Matrix.mul_smul, h, smul_zero]

omit [Fintype α] in
/-- **Exact pulling through.** In front of a right-reachable end, the left tensor of a reduction of
`T` onto `B` intertwines the two tensors. Source: arXiv:2502.20257, `eq:action_interior`, there for
tensors blocked until this holds in front of one site. -/
theorem pull_through (hY : IsRightReachable T A Y) (hA : Kraus.IsInjective A)
    {B : MPTensor α (Fin D)} {V : Matrix (Fin D) (Fin m) ℂ} {W : Matrix (Fin m) (Fin D) ℂ}
    (h : IsReduction T B V W) (hTB : SameMPV₂Pos T B) (i : α) (b : κ) :
    V * T i * Y b = B i * (V * Y b) := by
  have h0 := hY.mul_eq_zero hA (N := m) (V * T i - B i * V) (fun w hw ↦ ?_) b
  · rwa [Matrix.sub_mul, sub_eq_zero, Matrix.mul_assoc (B i)] at h0
  · have := h.mul_evalWord_append_of_right_buffer
      (h.bondDim_isReductionResidualNilpotencyBound hTB) [i] w (by omega)
    simp only [List.singleton_append, Kraus.evalWord_cons, Kraus.evalWord_nil,
      Matrix.mul_one] at this
    rw [Matrix.sub_mul, Matrix.mul_assoc V, this, sub_self]

omit [Fintype α] in
/-- Words are pulled through as letters are. -/
theorem evalWord_pull_through (hY : IsRightReachable T A Y) (hA : Kraus.IsInjective A)
    {B : MPTensor α (Fin D)} {V : Matrix (Fin D) (Fin m) ℂ} {W : Matrix (Fin m) (Fin D) ℂ}
    (h : IsReduction T B V W) (hTB : SameMPV₂Pos T B) (w : List α) (b : κ) :
    V * Kraus.evalWord T w * Y b = Kraus.evalWord B w * (V * Y b) := by
  have h0 := hY.mul_eq_zero hA (N := m) (V * Kraus.evalWord T w - Kraus.evalWord B w * V)
    (fun q hq ↦ ?_) b
  · rwa [Matrix.sub_mul, sub_eq_zero, Matrix.mul_assoc (Kraus.evalWord B w)] at h0
  · rw [Matrix.sub_mul, Matrix.mul_assoc V, ← Kraus.evalWord_append,
      h.mul_evalWord_append_of_right_buffer
        (h.bondDim_isReductionResidualNilpotencyBound hTB) w q (by omega), sub_self]

omit [Fintype α] in
/-- Successive ends are right reachable. -/
theorem mul {B : MPTensor α (Fin D)} {Z : κ' → Matrix (Fin D) (Fin n) ℂ}
    {Y : κ → Matrix (Fin m) (Fin D) ℂ} (hY : IsRightReachable T B Y)
    (hZ : IsRightReachable B A Z) :
    IsRightReachable T A fun p : κ × κ' ↦ Y p.1 * Z p.2 := by
  rintro ⟨a, b⟩ l
  rw [Matrix.mul_assoc]
  refine Submodule.span_induction (p := fun X _ ↦ Y a * X ∈ Submodule.span ℂ
    (Set.range fun p : α × κ × κ' ↦ T p.1 * (Y p.2.1 * Z p.2.2))) ?_ (by simp) ?_ ?_ (hZ b l)
  · rintro _ ⟨⟨j, b'⟩, rfl⟩
    dsimp only
    rw [← Matrix.mul_assoc]
    refine Submodule.span_induction (p := fun X _ ↦ X * Z b' ∈ Submodule.span ℂ
      (Set.range fun p : α × κ × κ' ↦ T p.1 * (Y p.2.1 * Z p.2.2))) ?_ (by simp) ?_ ?_ (hY a j)
    · rintro _ ⟨⟨i, a'⟩, rfl⟩
      exact Submodule.subset_span ⟨(i, a', b'), (Matrix.mul_assoc _ _ _).symm⟩
    · intro X X' _ _ h h'
      rw [Matrix.add_mul]
      exact Submodule.add_mem _ h h'
    · intro c X _ h
      rw [Matrix.smul_mul]
      exact Submodule.smul_mem _ _ h
  · intro X X' _ _ h h'
    rw [Matrix.mul_add]
    exact Submodule.add_mem _ h h'
  · intro c X _ h
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ _ h

end IsRightReachable

/-! ### A row vector on the operator bond -/

/-- The matrix `u ⊗ 1` from the bond `D ⊗ n` to the bond `n`. -/
noncomputable def rowKron (n : ℕ) :
    (Fin D → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin (D * n)) ℂ where
  toFun u := Matrix.of fun b p ↦
    if b = (finProdFinEquiv.symm p).2 then u (finProdFinEquiv.symm p).1 else 0
  map_add' u v := by
    ext b p
    simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c u := by
    ext b p
    simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

@[simp] theorem rowKron_apply (u : Fin D → ℂ) (b : Fin n) (a : Fin D) (c : Fin n) :
    rowKron n u b (finProdFinEquiv (a, c)) = if b = c then u a else 0 := by
  simp [rowKron]

theorem rowKron_mul_kronecker {k : ℕ} (u : Fin D₁ → ℂ) (X : Matrix (Fin D₁) (Fin D₂) ℂ)
    (Y : Matrix (Fin n) (Fin k) ℂ) :
    rowKron n u * (X ⊗ₖ Y).submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
      Y * rowKron k (u ᵥ* X) := by
  ext b p
  obtain ⟨⟨a, c⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [rowKron_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, Matrix.mul_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.vecMul, dotProduct]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem rowKron_mul_actTensor (u : Fin D → ℂ) (U : MPTensor (α × α) (Fin D))
    (B : MPTensor α (Fin n)) (i : α) :
    rowKron n u * actTensor U B i = ∑ j, B j * rowKron n (u ᵥ* U (i, j)) := by
  have h : actTensor U B i = ∑ j, (U (i, j) ⊗ₖ B j).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm := by
    ext a b
    simp [Matrix.sum_apply]
  rw [h, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ rowKron_mul_kronecker _ _ _

theorem rowKron_mul_kronId (u : Fin D₁ → ℂ) (W : Matrix (Fin D₁) (Fin D₂) ℂ) :
    rowKron n u * kronId W n = rowKron n (u ᵥ* W) := by
  rw [kronId, rowKron_mul_kronecker, Matrix.one_mul]

theorem rowKron_vecKron_mul_assoc (u : Fin D₁ → ℂ) (v : Fin D₂ → ℂ) :
    rowKron n (vecKron u v) * mulTensorAssocMatrix D₁ D₂ n =
      rowKron n v * rowKron (D₂ * n) u := by
  ext b p
  obtain ⟨⟨a, q⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨c, e⟩, rfl⟩ := finProdFinEquiv.surjective q
  have hp : finProdFinEquiv (a, finProdFinEquiv (c, e)) =
      mulTensorAssocEquiv D₁ D₂ n (finProdFinEquiv (finProdFinEquiv (a, c), e)) := by
    simp [mulTensorAssocEquiv]
  rw [mulTensorAssocMatrix, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply]
  conv_lhs => rw [hp]
  rw [Equiv.symm_apply_apply, id, rowKron_apply, vecKron_apply, Matrix.mul_apply,
    Finset.sum_eq_single (finProdFinEquiv (c, e))]
  · rw [rowKron_apply, rowKron_apply, ite_eq_left rfl]
    split_ifs <;> ring
  · intro x _ hx
    rw [rowKron_apply, ite_eq_right hx, mul_zero]
  · simp

namespace StringEnd

variable [DecidableEq α] {ι ι₁ ι₂ ι₃ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₁]
  [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
  {U : MPTensor (α × α) (Fin D)}

/-! ### The right end of a string on a state -/

/-- The right end of a `U`-string on the state `B`: the factor `Y₁` contracted with one state
tensor. Closed on its left by the action tensor, it is the defect tensor `g[x]` of
arXiv:2502.20257, Proposition `prop:def_tens_anomalous`. -/
noncomputable def rightEnd (E : StringEnd U ι) (B : MPTensor α (Fin n)) (s : ι) :
    Matrix (Fin (D * n)) (Fin n) ℂ :=
  Matrix.of fun p b ↦ ∑ j, E.cut s (finProdFinEquiv.symm p).1 j * B j (finProdFinEquiv.symm p).2 b

theorem rowKron_mul_rightEnd (E : StringEnd U ι) (B : MPTensor α (Fin n)) (u : Fin D → ℂ)
    (s : ι) : rowKron n u * E.rightEnd B s = ∑ j, (u ⬝ᵥ fun a ↦ E.cut s a j) • B j := by
  ext b c
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [rowKron_apply, rightEnd, Matrix.of_apply, Equiv.symm_apply_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The product tensor factors through the rank space of the source factorization. -/
theorem actTensor_eq_sum (E : StringEnd U ι) (B : MPTensor α (Fin n)) (i : α) :
    actTensor U B i = ∑ s, E.rightEnd B s * rowKron n (E.vec s i) := by
  ext p q
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨a', b'⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [actTensor_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.mul_apply, rowKron_apply, rightEnd, Matrix.of_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, E.letter_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Moving the right end by one site.** -/
theorem actTensor_mul_rightEnd (E : StringEnd U ι) (B : MPTensor α (Fin n)) (i : α) (t : ι) :
    actTensor U B i * E.rightEnd B t =
      ∑ q : ι × α, E.move (i, t) q • (E.rightEnd B q.1 * B q.2) := by
  rw [E.actTensor_eq_sum, Matrix.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.mul_assoc, rowKron_mul_rightEnd, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Matrix.mul_smul _ _ _

theorem isRightReachable (E : StringEnd U ι) (B : MPTensor α (Fin n)) :
    IsRightReachable (actTensor U B) B (E.rightEnd B) := by
  intro s j
  have h : E.rightEnd B s * B j = ∑ p : α × ι, star (E.move p (s, j)) •
      (actTensor U B p.1 * E.rightEnd B p.2) := by
    have hu : ∀ q : ι × α, ∑ p, star (E.move p (s, j)) * E.move p q =
        if (s, j) = q then 1 else 0 := fun q ↦ by
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun₂ E.conjTranspose_mul_move (s, j) q
    simp_rw [E.actTensor_mul_rightEnd, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hu]
    simp
  rw [h]
  exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- Pulling a matrix through the state legs of a right end. -/
theorem idKron_mul_rightEnd_mul (E : StringEnd U ι) {B : MPTensor α (Fin n)}
    {A : MPTensor α (Fin m)} {V : Matrix (Fin m) (Fin n) ℂ} {k : ℕ} {Y : Matrix (Fin n) (Fin k) ℂ}
    (h : ∀ j, V * B j * Y = A j * (V * Y)) (s : ι) :
    idKron D V * (E.rightEnd B s * Y) = E.rightEnd A s * (V * Y) := by
  have h' : ∀ {n k : ℕ} (B : MPTensor α (Fin n)) (Y : Matrix (Fin n) (Fin k) ℂ) (a b c),
      (E.rightEnd B s * Y) (finProdFinEquiv (a, b)) c = ∑ j, E.cut s a j * (B j * Y) b c := by
    intro n k B Y a b c
    simp only [Matrix.mul_apply, rightEnd, Matrix.of_apply, Equiv.symm_apply_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  ext p c
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [h', Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single a]
  · simp_rw [h', idKron, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, ← h, Matrix.mul_assoc V,
      Matrix.mul_apply (M := V), Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · intro a' _ ha
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [idKron, Matrix.one_apply_ne ha.symm]
  · simp

/-- Right ends with open rank legs are determined by their contraction with left ends. -/
theorem eq_zero_of_sum_mul_rowKron (E : StringEnd U ι) {Z : ι → Matrix (Fin m) (Fin n) ℂ}
    (h : ∀ i, ∑ s, Z s * rowKron n (E.vec s i) = 0) (t : ι) : Z t = 0 := by
  let R : (Fin D → ℂ) → Matrix (Fin (D * n)) (Fin n) ℂ := fun u ↦ (rowKron n u)ᵀ
  have hR : ∀ u v : Fin D → ℂ, rowKron n u * R v = (v ⬝ᵥ u) • 1 := by
    intro u v
    ext b c
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [R, Matrix.transpose_apply, rowKron_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, dotProduct,
      mul_ite, mul_zero, mul_one]
    by_cases hbc : b = c
    · subst hbc
      simp [mul_comm]
    · simp [hbc]
  have h0 : ∑ i, (∑ s, Z s * rowKron n (E.vec s i)) * R (E.dual t i) = 0 := by simp [h]
  simp_rw [Matrix.sum_mul, Matrix.mul_assoc, hR] at h0
  rw [Finset.sum_comm] at h0
  simp_rw [← Matrix.mul_sum, ← Finset.sum_smul, E.dual_vec] at h0
  rwa [Finset.sum_eq_single t (fun s _ hs ↦ by simp [Ne.symm hs]) (by simp), ite_eq_left rfl,
    one_smul, Matrix.mul_one] at h0

/-! ### Fusion of two right ends -/

section Fuse

variable {A : MPTensor (α × α) (Fin D₁)} {B : MPTensor (α × α) (Fin D₂)}
  {C : MPTensor (α × α) (Fin D₃)} (E₁ : StringEnd A ι₁) (E₂ : StringEnd B ι₂)
  (E₃ : StringEnd C ι₃) {V : Matrix (Fin D₃) (Fin (D₁ * D₂)) ℂ}
  {W : Matrix (Fin (D₁ * D₂)) (Fin D₃) ℂ} (S : MPTensor α (Fin n))

/-- The right ends of an `A`-string and of a `B`-string on neighbouring sites of a state. -/
noncomputable def rightStack (p : ι₁ × ι₂) : Matrix (Fin (D₁ * D₂ * n)) (Fin n) ℂ :=
  mulTensorAssocMatrix D₁ D₂ n * (E₁.rightEnd (actTensor B S) p.1 * E₂.rightEnd S p.2)

theorem isRightReachable_rightStack :
    IsRightReachable (actTensor (mulTensor A B) S) S (E₁.rightStack E₂ S) := by
  intro p l
  have h := (E₁.isRightReachable (actTensor B S)).mul (E₂.isRightReachable S) p l
  rw [rightStack, Matrix.mul_assoc]
  refine Submodule.span_induction (p := fun X _ ↦ mulTensorAssocMatrix D₁ D₂ n * X ∈
    Submodule.span ℂ (Set.range fun q : α × ι₁ × ι₂ ↦
      actTensor (mulTensor A B) S q.1 * E₁.rightStack E₂ S q.2)) ?_ (by simp) ?_ ?_ h
  · rintro _ ⟨q, rfl⟩
    refine Submodule.subset_span ⟨q, ?_⟩
    simp only [rightStack]
    rw [← Matrix.mul_assoc, actTensor_mulTensor_mul_assocMatrix, Matrix.mul_assoc]
  · intro X X' _ _ h h'
    rw [Matrix.mul_add]
    exact Submodule.add_mem _ h h'
  · intro c X _ h
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ _ h

/-- Two sites of the stacked tensor factor through the ends of the two strings. -/
theorem sum_rightStack_mul_rowKron_stack (k i : α) :
    ∑ p : ι₁ × ι₂, E₁.rightStack E₂ S p * rowKron n (E₂.stack A E₁.vec (p.1, k, p.2) i) =
      actTensor (mulTensor A B) S k * actTensor (mulTensor A B) S i := by
  have hassoc : ∀ {l : ℕ} {X Y : Matrix (Fin l) (Fin (D₁ * D₂ * n)) ℂ},
      X * mulTensorAssocMatrix D₁ D₂ n = Y * mulTensorAssocMatrix D₁ D₂ n → X = Y := by
    intro l X Y h
    simpa [Matrix.mul_assoc] using congrArg (· * mulTensorAssocInvMatrix D₁ D₂ n) h
  apply hassoc
  rw [Matrix.mul_assoc, actTensor_mulTensor_mul_assocMatrix, ← Matrix.mul_assoc,
    actTensor_mulTensor_mul_assocMatrix, E₁.actTensor_eq_sum _ k, Matrix.mul_assoc,
    Matrix.sum_mul, Matrix.sum_mul, Matrix.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [rightStack, Matrix.mul_assoc, ← Matrix.mul_sum]
  congr 2
  rw [rowKron_mul_actTensor]
  simp_rw [stack, map_sum, Matrix.sum_mul, rowKron_vecKron_mul_assoc, Matrix.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [E₂.actTensor_eq_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun t _ ↦ (Matrix.mul_assoc _ _ _).symm

/-- **Fusing two right ends.** Behind a long word, the fusion operator turns the ends of two
strings on neighbouring sites into the end of the fused string one site further to the right.
Source: arXiv:2502.20257, `eq:fusop2` and its derivation, lines 3268--3346. -/
theorem evalWord_mul_fuse_rightEnd (h : IsReduction (mulTensor A B) C V W)
    (hAB : SameMPV₂Pos (mulTensor A B) C)
    (hS : SameMPV₂Pos (actTensor (mulTensor A B) S) (actTensor C S))
    (w : List α) (hw : D₁ * D₂ * n ≤ w.length) (k : α) (r : ι₃) :
    Kraus.evalWord (actTensor (mulTensor A B) S) w *
        ∑ p, fuse E₁ E₂ E₃ W (k, r) p • E₁.rightStack E₂ S p =
      Kraus.evalWord (actTensor (mulTensor A B) S) w * actTensor (mulTensor A B) S k *
        (kronId W n * E₃.rightEnd S r) := by
  rw [← sub_eq_zero]
  refine E₃.eq_zero_of_sum_mul_rowKron (Z := fun r ↦
    Kraus.evalWord (actTensor (mulTensor A B) S) w *
        ∑ p, fuse E₁ E₂ E₃ W (k, r) p • E₁.rightStack E₂ S p -
      Kraus.evalWord (actTensor (mulTensor A B) S) w * actTensor (mulTensor A B) S k *
        (kronId W n * E₃.rightEnd S r)) (fun i ↦ ?_) r
  have h1 : ∑ r, (∑ p, fuse E₁ E₂ E₃ W (k, r) p • E₁.rightStack E₂ S p) *
      rowKron n (E₃.vec r i) =
      actTensor (mulTensor A B) S k * actTensor (mulTensor A B) S i * kronId W n := by
    rw [← sum_rightStack_mul_rowKron_stack E₁ E₂, Matrix.sum_mul]
    simp_rw [Matrix.sum_mul, Matrix.mul_assoc _ _ (kronId W n), rowKron_mul_kronId,
      fuse_spec E₁ E₂ E₃ h hAB, map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul,
      Matrix.smul_mul]
    exact Finset.sum_comm
  have h2 : ∑ r, kronId W n * E₃.rightEnd S r * rowKron n (E₃.vec r i) =
      kronId W n * actTensor C S i := by
    rw [E₃.actTensor_eq_sum, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mul_assoc _ _ _
  have h3 := (h.actTensor_kronId S).evalWord_mul_sub_eq_zero hS (w ++ [k])
    (by simp; omega) i
  rw [Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one,
    Matrix.mul_sub, sub_eq_zero] at h3
  simp_rw [Matrix.sub_mul, Finset.sum_sub_distrib,
    fun X Y (r : ι₃) ↦ Matrix.mul_assoc X Y (rowKron n (E₃.vec r i))]
  rw [← Matrix.mul_sum, ← Matrix.mul_sum, h1]
  simp_rw [← Matrix.mul_assoc (kronId W n)]
  rw [h2, sub_eq_zero]
  simpa only [Matrix.mul_assoc] using h3

end Fuse

end StringEnd

end MPOTensor
