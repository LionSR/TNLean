/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Fusion.FusionIsometryChannels
import QICLean.Algebra.PartialTrace

/-!
# Boundary tensors with a weighted bond object and registers

Let `A_a` be operator tensors with an exact fusion decomposition, let `λ_b` be positive weights,
and let `J_b` be isometries from the bond spaces `P_b` onto pairwise orthogonal subspaces of
`R ⊗ R`. Put `B = ∑_b λ_b J_b A_b J_b†`, a weighted bond object on `R ⊗ R`. The boundary tensor of
the label `f` has the site space `R ⊗ P_f ⊗ R`, horizontal labels `(h, r, t)` and matrices

`M_f^{(h,r,t),(h',r',t')} = X_f^{h,r,t,h'} ⊗ E_{r't'}`,
`X_f^{h,r,t,h'} = ∑_k B^{hk}_{(r,·),(t,·)} ⊗ A_f^{k,h'}`.

Multiplying two boundary tensors contracts the outer register of the first with the bond object of
the second, which inserts `B` between `A_f` and `A_{f'}`. Hence the boundary tensors again have an
exact fusion decomposition: a channel of `(f, f') → c` is a label `b` with channels
`(f, b) → e` and `(e, f') → c`, and its weight is `λ_b` times the weights of the two channels.
In particular `O_L(M_f) O_L(M_{f'}) = ∑_{b,c} λ_b^L N_{fbf'}^c O_L(M_c)` for multiplicity
weights equal to one.

This is a project construction. For the Ising labels it is carried out in
`TNLean/MPS/Examples/Ising/IsingBoundaryTensor.lean` and described in
`docs/paper-gaps/tnlean_ising_three_object_twist_scope.tex`.

## Main definitions

* `MPOTensor.bondObject`, `MPOTensor.boundaryHalf`, `MPOTensor.boundaryTensor`.
* `MPOTensor.FusionIsometries.boundary`: the fusion decomposition of the boundary tensors.

## Main results

* `MPOTensor.FusionIsometries.sum_boundaryTensor_diag_posSemidef`,
  `MPOTensor.FusionIsometries.trace_sum_boundaryTensor_diag`: the one-site operator of a boundary
  tensor, from the one-site operators of the `A_a`.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, Theorem 4.14 and the question
  following it, lines 972--1010
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder Kronecker

namespace MPOTensor

variable {Λ H R : Type*} [Fintype Λ] [Fintype H] [Fintype R] [DecidableEq R]
  {P : Λ → Type*} [∀ a, Fintype (P a)]

/-- The weighted bond object `B = ∑_b λ_b J_b A_b J_b†` on `R ⊗ R`. -/
noncomputable def bondObject (A : ∀ a, MPTensor (H × H) (P a)) (J : ∀ a, Matrix (R × R) (P a) ℂ)
    (lam : Λ → ℝ) : MPTensor (H × H) (R × R) :=
  fun v ↦ ∑ b, (lam b : ℂ) • (J b * A b v * (J b)ᴴ)

/-- The slice of the bond object `B` at the register labels `r, t`, an operator on the second
factor of `R ⊗ R`. -/
noncomputable def bondObjectSlice (A : ∀ a, MPTensor (H × H) (P a))
    (J : ∀ a, Matrix (R × R) (P a) ℂ) (lam : Λ → ℝ) (h : H) (r t : R) (k : H) : Matrix R R ℂ :=
  (bondObject A J lam (h, k)).submatrix (Prod.mk r) (Prod.mk t)

/-- The reduced letter `X_f^{h,r,t,h'} = ∑_k B^{hk}_{(r,·),(t,·)} ⊗ A_f^{k,h'}` on `R ⊗ P_f`. -/
noncomputable def boundaryHalf (A : ∀ a, MPTensor (H × H) (P a)) (J : ∀ a, Matrix (R × R) (P a) ℂ)
    (lam : Λ → ℝ) (f : Λ) (h : H) (r t : R) (h' : H) : Matrix (R × P f) (R × P f) ℂ :=
  ∑ k, bondObjectSlice A J lam h r t k ⊗ₖ A f (k, h')

/-- The boundary tensor `M_f^{(h,r,t),(h',r',t')} = X_f^{h,r,t,h'} ⊗ E_{r't'}` on the site space
`R ⊗ P_f ⊗ R`. -/
noncomputable def boundaryTensor (A : ∀ a, MPTensor (H × H) (P a))
    (J : ∀ a, Matrix (R × R) (P a) ℂ) (lam : Λ → ℝ) (f : Λ) :
    MPTensor ((H × R × R) × (H × R × R)) ((R × P f) × R) :=
  fun v ↦ boundaryHalf A J lam f v.1.1 v.1.2.1 v.1.2.2 v.2.1 ⊗ₖ
    Matrix.single v.2.2.1 v.2.2.2 (1 : ℂ)

/-! ### The one-site operator -/

/-- The sum of the diagonal letters of a boundary tensor closes the bond object with `A_f`. -/
theorem sum_boundaryTensor_diag (A : ∀ a, MPTensor (H × H) (P a))
    (J : ∀ a, Matrix (R × R) (P a) ℂ) (lam : Λ → ℝ) (f : Λ) :
    ∑ i, boundaryTensor A J lam f (i, i) =
      (∑ h, ∑ k, bondObject A J lam (h, k) ⊗ₖ A f (k, h)).submatrix
        (fun s ↦ ((s.2, s.1.1), s.1.2)) fun s ↦ ((s.2, s.1.1), s.1.2) := by
  ext ⟨⟨l, p⟩, s⟩ ⟨⟨l', p'⟩, s'⟩
  simp only [Fintype.sum_prod_type, Matrix.sum_apply, Matrix.submatrix_apply, boundaryTensor,
    boundaryHalf, bondObjectSlice, Matrix.kroneckerMap_apply, Matrix.single_apply, mul_ite,
    mul_one, mul_zero, ite_and]
  simp

namespace FusionIsometries

variable [∀ a, DecidableEq (P a)] {A : ∀ a, MPTensor (H × H) (P a)}
  {C : Λ → Λ → Λ → Type*} [∀ a b c, Fintype (C a b c)]
  {J : ∀ a, Matrix (R × R) (P a) ℂ} {lam : Λ → ℝ}

omit [Fintype R] [DecidableEq R] in
/-- The bond object closed with `A_f` along one site. -/
theorem sum_bondObject_kronecker (F : FusionIsometries A C) (f : Λ) :
    ∑ h, ∑ k, bondObject A J lam (h, k) ⊗ₖ A f (k, h) =
      ∑ b, ∑ c, ∑ x : C b f c, ((lam b * F.weight x : ℝ) : ℂ) •
        (((J b ⊗ₖ (1 : Matrix (P f) (P f) ℂ)) * F.iso x) * (∑ h, A c (h, h)) *
          ((J b ⊗ₖ (1 : Matrix (P f) (P f) ℂ)) * F.iso x)ᴴ) := by
  have h₁ : ∀ h, ∑ k, bondObject A J lam (h, k) ⊗ₖ A f (k, h) = ∑ b, (lam b : ℂ) •
      ((J b ⊗ₖ (1 : Matrix (P f) (P f) ℂ)) * (∑ k, A b (h, k) ⊗ₖ A f (k, h)) *
        (J b ⊗ₖ (1 : Matrix (P f) (P f) ℂ))ᴴ) := fun h ↦ by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext s t
    simp only [bondObject, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, mul_assoc]
  simp only [h₁, F.sum_kronecker]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.conjTranspose_mul]
  push_cast
  simp only [Matrix.mul_assoc]

/-- The one-site operator of a boundary tensor is positive semidefinite if those of the `A_c`
are. -/
theorem sum_boundaryTensor_diag_posSemidef (F : FusionIsometries A C) (hlam : ∀ b, 0 ≤ lam b)
    (hA : ∀ c, (∑ h, A c (h, h)).PosSemidef) (f : Λ) :
    (∑ i, boundaryTensor A J lam f (i, i)).PosSemidef := by
  rw [sum_boundaryTensor_diag, F.sum_bondObject_kronecker]
  refine Matrix.PosSemidef.submatrix ?_ _
  refine Matrix.posSemidef_sum _ fun b _ ↦ Matrix.posSemidef_sum _ fun c _ ↦
    Matrix.posSemidef_sum _ fun x _ ↦ ((hA c).mul_mul_conjTranspose_same _).smul ?_
  exact_mod_cast mul_nonneg (hlam b) (F.weight_pos x).le

/-- The trace of the one-site operator of a boundary tensor. -/
theorem trace_sum_boundaryTensor_diag (F : FusionIsometries A C)
    (hJ : ∀ b, (J b)ᴴ * J b = 1) (f : Λ) :
    (∑ i, boundaryTensor A J lam f (i, i)).trace =
      ∑ b, ∑ c, ∑ x : C b f c, ((lam b * F.weight x : ℝ) : ℂ) * (∑ h, A c (h, h)).trace := by
  have he : (fun s : (R × P f) × R ↦ ((s.2, s.1.1), s.1.2)) =
      (Equiv.prodComm _ _).trans (Equiv.prodAssoc R R (P f)).symm := rfl
  rw [sum_boundaryTensor_diag, F.sum_bondObject_kronecker, he, Matrix.trace_submatrix_equiv]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun x _ ↦ congrArg _ ?_
  rw [Matrix.trace_mul_cycle]
  have hone : ((J b ⊗ₖ (1 : Matrix (P f) (P f) ℂ)) * F.iso x)ᴴ *
      ((J b ⊗ₖ (1 : Matrix (P f) (P f) ℂ)) * F.iso x) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (F.iso x),
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hJ]
    simp [F.iso_conjTranspose_mul_self]
  rw [hone, Matrix.one_mul, Matrix.trace_sum]

/-! ### The fusion of two boundary tensors -/

/-- The composite isometry `((1 ⊗ J_b) V_x ⊗ 1) V_y` of channels `x : (f, b) → e` and
`y : (e, f') → c`. -/
noncomputable def tripleIso (F : FusionIsometries A C) (J : ∀ a, Matrix (R × R) (P a) ℂ)
    {f f' b e c : Λ} (x : C f b e) (y : C e f' c) : Matrix ((P f × (R × R)) × P f') (P c) ℂ :=
  ((((1 : Matrix (P f) (P f) ℂ) ⊗ₖ J b) * F.iso x) ⊗ₖ (1 : Matrix (P f') (P f') ℂ)) * F.iso y

omit [DecidableEq R] in
theorem tripleIso_conjTranspose_mul (F : FusionIsometries A C) {f f' b b' e e' c c' : Λ}
    (x : C f b e) (y : C e f' c) (x' : C f b' e') (y' : C e' f' c') :
    (F.tripleIso J x y)ᴴ * F.tripleIso J x' y' = (F.iso y)ᴴ *
      (((F.iso x)ᴴ * ((1 : Matrix (P f) (P f) ℂ) ⊗ₖ ((J b)ᴴ * J b')) * F.iso x') ⊗ₖ
        (1 : Matrix (P f') (P f') ℂ)) * F.iso y' := by
  have h : ((1 : Matrix (P f) (P f) ℂ) ⊗ₖ J b)ᴴ * ((1 : Matrix (P f) (P f) ℂ) ⊗ₖ J b') =
      (1 : Matrix (P f) (P f) ℂ) ⊗ₖ ((J b)ᴴ * J b') := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
      Matrix.one_mul]
  rw [← h]
  simp only [tripleIso, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (_ ⊗ₖ _) (_ ⊗ₖ _) (F.iso y'), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype R] [DecidableEq R] in
/-- Inserting the bond object between `A_f` and `A_{f'}` gives the threefold fusion. -/
theorem sum_kronecker_bondObject (F : FusionIsometries A C) (f f' : Λ) (h k : H) :
    ∑ j, ∑ j', (A f (h, j) ⊗ₖ bondObject A J lam (j, j')) ⊗ₖ A f' (j', k) =
      ∑ c, ∑ b, ∑ e, ∑ x : C f b e, ∑ y : C e f' c,
        ((lam b * F.weight x * F.weight y : ℝ) : ℂ) •
          (F.tripleIso J x y * A c (h, k) * (F.tripleIso J x y)ᴴ) := by
  -- First fuse `A_f` with the bond object.
  have h₁ : ∀ j', ∑ j, A f (h, j) ⊗ₖ bondObject A J lam (j, j') =
      ∑ b, ∑ e, ∑ x : C f b e, ((lam b * F.weight x : ℝ) : ℂ) •
        ((((1 : Matrix (P f) (P f) ℂ) ⊗ₖ J b) * F.iso x) * A e (h, j') *
          (((1 : Matrix (P f) (P f) ℂ) ⊗ₖ J b) * F.iso x)ᴴ) := fun j' ↦ by
    have h₂ : ∑ j, A f (h, j) ⊗ₖ bondObject A J lam (j, j') = ∑ b, (lam b : ℂ) •
        (((1 : Matrix (P f) (P f) ℂ) ⊗ₖ J b) * (∑ j, A f (h, j) ⊗ₖ A b (j, j')) *
          ((1 : Matrix (P f) (P f) ℂ) ⊗ₖ J b)ᴴ) := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ext s t
      simp only [bondObject, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
      ring
    simp only [h₂, F.sum_kronecker, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      Complex.ofReal_mul]
  have h₃ : ∑ j, ∑ j', (A f (h, j) ⊗ₖ bondObject A J lam (j, j')) ⊗ₖ A f' (j', k) =
      ∑ j', (∑ j, A f (h, j) ⊗ₖ bondObject A J lam (j, j')) ⊗ₖ A f' (j', k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    ext s t
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  have h₄ : ∑ j', (∑ j, A f (h, j) ⊗ₖ bondObject A J lam (j, j')) ⊗ₖ A f' (j', k) =
      ∑ b, ∑ e, ∑ x : C f b e, ((lam b * F.weight x : ℝ) : ℂ) •
        ((((((1 : Matrix (P f) (P f) ℂ) ⊗ₖ J b) * F.iso x) ⊗ₖ (1 : Matrix (P f') (P f') ℂ)) *
          (∑ j', A e (h, j') ⊗ₖ A f' (j', k))) *
          ((((1 : Matrix (P f) (P f) ℂ) ⊗ₖ J b) * F.iso x) ⊗ₖ
            (1 : Matrix (P f') (P f') ℂ))ᴴ) := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    ext s t
    simp only [h₁, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [Matrix.conjTranspose_kronecker _ (1 : Matrix (P f') (P f') ℂ),
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, mul_assoc]
  rw [h₃, h₄]
  simp only [F.sum_kronecker, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  have hcomm : ∀ G : ∀ b e c, C f b e → C e f' c → Matrix ((P f × (R × R)) × P f')
      ((P f × (R × R)) × P f') ℂ,
      ∑ b, ∑ e, ∑ x : C f b e, ∑ c, ∑ y : C e f' c, G b e c x y =
        ∑ c, ∑ b, ∑ e, ∑ x : C f b e, ∑ y : C e f' c, G b e c x y := fun G ↦ by
    refine Eq.trans (Finset.sum_congr rfl fun b _ ↦ ?_) Finset.sum_comm
    refine Eq.trans (Finset.sum_congr rfl fun e _ ↦ ?_) Finset.sum_comm
    exact Finset.sum_comm
  rw [hcomm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [tripleIso, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, Complex.ofReal_mul]

/-- The factor order `(l₁, ((p₁, (s₁, l₂)), p₂), s₂)` on the product of two site spaces. -/
def boundaryPairEquiv (R P₁ P₂ : Type*) :
    ((R × P₁) × R) × ((R × P₂) × R) ≃ (R × ((P₁ × (R × R)) × P₂)) × R where
  toFun s := ((s.1.1.1, ((s.1.1.2, (s.1.2, s.2.1.1)), s.2.1.2)), s.2.2)
  invFun s := (((s.1.1, s.1.2.1.1), s.1.2.1.2.1), ((s.1.2.1.2.2, s.1.2.2), s.2))
  left_inv _ := rfl
  right_inv _ := rfl

omit [∀ a, DecidableEq (P a)] in
/-- The stacked letters of two boundary tensors, with the intermediate registers contracted. -/
theorem sum_boundaryTensor_kronecker (A : ∀ a, MPTensor (H × H) (P a))
    (J : ∀ a, Matrix (R × R) (P a) ℂ) (lam : Λ → ℝ) (f f' : Λ) (u v : H × R × R) :
    ∑ i, boundaryTensor A J lam f (u, i) ⊗ₖ boundaryTensor A J lam f' (i, v) =
      ((∑ k, bondObjectSlice A J lam u.1 u.2.1 u.2.2 k ⊗ₖ
        ∑ j, ∑ j', (A f (k, j) ⊗ₖ bondObject A J lam (j, j')) ⊗ₖ A f' (j', v.1)) ⊗ₖ
          Matrix.single v.2.1 v.2.2 (1 : ℂ)).submatrix
        (boundaryPairEquiv R (P f) (P f')) (boundaryPairEquiv R (P f) (P f')) := by
  let Z : H → Matrix (R × (R × P f')) (R × (R × P f')) ℂ := fun j ↦
    (∑ j', bondObject A J lam (j, j') ⊗ₖ A f' (j', v.1)).submatrix
      (Equiv.prodAssoc R R (P f')).symm (Equiv.prodAssoc R R (P f')).symm
  have h := registerFusion_contraction (fun j ↦ boundaryHalf A J lam f u.1 u.2.1 u.2.2 j) Z
    v.2.1 v.2.2
  have hZ : ∀ j a b, (Z j).submatrix (fun i ↦ (a, i)) (fun i ↦ (b, i)) =
      boundaryHalf A J lam f' j a b v.1 := fun j a b ↦ by
    ext s t
    simp [Z, boundaryHalf, bondObjectSlice, Matrix.sum_apply]
  simp only [hZ] at h
  ext s t
  have h' := congrFun (congrFun h (registerFusionEquiv _ _ _ s)) (registerFusionEquiv _ _ _ t)
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] at h'
  simp only [Fintype.sum_prod_type]
  refine h'.trans ?_
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply]
  refine congrArg₂ (· * ·) ?_ rfl
  simp only [Z, boundaryHalf, registerFusionEquiv, boundaryPairEquiv, Equiv.coe_fn_mk,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Finset.mul_sum,
    Finset.sum_mul]
  -- Both sides are the same fourfold sum; only the order of summation differs.
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm)
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun j' _ ↦ ?_))
  simp only [bondObjectSlice, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply]
  ring

/-- The isometry of a fusion channel of two boundary tensors. -/
noncomputable def boundaryIso (F : FusionIsometries A C) (J : ∀ a, Matrix (R × R) (P a) ℂ)
    {f f' b e c : Λ} (x : C f b e) (y : C e f' c) :
    Matrix (((R × P f) × R) × ((R × P f') × R)) ((R × P c) × R) ℂ :=
  (((1 : Matrix R R ℂ) ⊗ₖ F.tripleIso J x y) ⊗ₖ (1 : Matrix R R ℂ)).submatrix
    (boundaryPairEquiv R (P f) (P f')) (Equiv.refl _)

theorem boundaryIso_conjTranspose_mul (F : FusionIsometries A C) {f f' b b' e e' c c' : Λ}
    (x : C f b e) (y : C e f' c) (x' : C f b' e') (y' : C e' f' c') :
    (F.boundaryIso J x y)ᴴ * F.boundaryIso J x' y' =
      ((1 : Matrix R R ℂ) ⊗ₖ ((F.tripleIso J x y)ᴴ * F.tripleIso J x' y')) ⊗ₖ
        (1 : Matrix R R ℂ) := by
  rw [boundaryIso, boundaryIso, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  simp

/-- The operator `∑_k B^{hk}_{(r,·),(t,·)} ⊗ Y_k ⊗ E_{ab}` on the product of two site spaces, linear
in `Y`. -/
private noncomputable def pairLift (A : ∀ a, MPTensor (H × H) (P a))
    (J : ∀ a, Matrix (R × R) (P a) ℂ) (lam : Λ → ℝ) (f f' : Λ) (u : H × R × R) (a b : R) :
    (H → Matrix ((P f × (R × R)) × P f') ((P f × (R × R)) × P f') ℂ) →ₗ[ℂ]
      Matrix (((R × P f) × R) × ((R × P f') × R)) (((R × P f) × R) × ((R × P f') × R)) ℂ where
  toFun Y := ((∑ k, bondObjectSlice A J lam u.1 u.2.1 u.2.2 k ⊗ₖ Y k) ⊗ₖ
    Matrix.single a b (1 : ℂ)).submatrix (boundaryPairEquiv R (P f) (P f'))
      (boundaryPairEquiv R (P f) (P f'))
  map_add' Y Y' := by
    simp only [Pi.add_apply, Matrix.kronecker_add, Finset.sum_add_distrib, Matrix.add_kronecker]
    rfl
  map_smul' c Y := by
    simp only [Pi.smul_apply, Matrix.kronecker_smul, ← Finset.smul_sum, Matrix.smul_kronecker]
    rfl

private theorem pairLift_conj (F : FusionIsometries A C) {f f' b e c : Λ} (x : C f b e)
    (y : C e f' c) (u v : H × R × R) :
    pairLift A J lam f f' u v.2.1 v.2.2
        (fun k ↦ F.tripleIso J x y * A c (k, v.1) * (F.tripleIso J x y)ᴴ) =
      F.boundaryIso J x y * boundaryTensor A J lam c (u, v) * (F.boundaryIso J x y)ᴴ := by
  have h : boundaryTensor A J lam c (u, v) = (boundaryTensor A J lam c (u, v)).submatrix
      (Equiv.refl _) (Equiv.refl _) := rfl
  rw [boundaryIso, h, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, boundaryTensor, boundaryHalf, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  simp only [← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rfl

/-- **The fusion decomposition of the boundary tensors.** If the isometries `J_b` have pairwise
orthogonal ranges, the boundary tensors have an exact fusion decomposition. A channel of
`(f, f') → c` is a label `b`, a label `e`, and channels `(f, b) → e` and `(e, f') → c`; its weight
is `λ_b` times the weights of these channels. -/
noncomputable def boundary [DecidableEq Λ] (F : FusionIsometries A C) (hlam : ∀ b, 0 < lam b)
    (hJ : ∀ b, (J b)ᴴ * J b = 1) (hJJ : ∀ b b', b ≠ b' → (J b)ᴴ * J b' = 0) :
    FusionIsometries (boundaryTensor A J lam)
      (fun f f' c ↦ Σ b : Λ, Σ e : Λ, C f b e × C e f' c) where
  weight x := lam x.1 * F.weight x.2.2.1 * F.weight x.2.2.2
  weight_pos x := mul_pos (mul_pos (hlam _) (F.weight_pos _)) (F.weight_pos _)
  iso x := F.boundaryIso J x.2.2.1 x.2.2.2
  iso_conjTranspose_mul_self := by
    rintro f f' c ⟨b, e, x, y⟩
    rw [boundaryIso_conjTranspose_mul, tripleIso_conjTranspose_mul, hJ]
    simp [F.iso_conjTranspose_mul_self]
  iso_conjTranspose_mul_of_ne := by
    rintro f f' ⟨c, b, e, x, y⟩ ⟨c', b', e', x', y'⟩ hne
    rw [boundaryIso_conjTranspose_mul, tripleIso_conjTranspose_mul]
    by_cases hb : b = b'
    · subst hb
      by_cases hx : (⟨e, x⟩ : Σ e, C f b e) = ⟨e', x'⟩
      · obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 hx
        obtain rfl := eq_of_heq hx
        have hy : (⟨c, y⟩ : Σ c, C e f' c) ≠ ⟨c', y'⟩ := fun hy ↦ by
          obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.1 hy
          exact hne (by rw [eq_of_heq hy])
        have h := F.iso_conjTranspose_mul_of_ne ⟨c, y⟩ ⟨c', y'⟩ hy
        simp only at h
        rw [hJ]
        simp [F.iso_conjTranspose_mul_self, h]
      · have h := F.iso_conjTranspose_mul_of_ne ⟨e, x⟩ ⟨e', x'⟩ hx
        simp only at h
        rw [hJ]
        simp [h]
    · simp [hJJ b b' hb]
  sum_kronecker f f' u v := by
    rw [sum_boundaryTensor_kronecker]
    simp only [F.sum_kronecker_bondObject, Fintype.sum_sigma, Fintype.sum_prod_type,
      ← F.pairLift_conj, ← map_smul, ← map_sum]
    refine congrArg (pairLift A J lam f f' u v.2.1 v.2.2) (funext fun k ↦ ?_)
    simp only [Finset.sum_apply, Pi.smul_apply]

end FusionIsometries

end MPOTensor
