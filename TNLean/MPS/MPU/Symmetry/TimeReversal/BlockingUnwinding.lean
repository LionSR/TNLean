/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.StandardForm.SuppliedTwoBlockStandardForm
public import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalSignIntrinsic
import TNLean.MPS.MPU.Symmetry.TimeReversal.SuppliedTimeReversalCriterion
import TNLean.MPS.MPU.Simple.StaircaseUnitarity

/-!
# The local relation for sequential blocking

The one-block and literal two-block time-reversal equations imply the
four-spin relation used to move the boundary unitary through the blocked
gates. The eight-spin contraction and the cancellation of its two tensor
factors are explicit.

Source: arXiv:1703.09188, equations `eq:defeq-sigma1` and
`eq:unwind-dagger-trick`, lines 1657--1687.

**Scope restriction (square supplied gates):** The supplied-form applications
start with both intermediate spaces equal to the original spin space.
Reduction from a general rectangular standard form is separate; see
`docs/paper-gaps/mpu_printed_blocking_square_scope.tex`.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators
open Matrix

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace MPOTensor

private theorem adjoint_factor_of_kronecker
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : A.IsIsometry)
    (X : Matrix.unitaryGroup ι ℂ) (c : ℂ)
    (h : A ⊗ₖ B = c • ((X : Matrix ι ι ℂ) ⊗ₖ (X : Matrix ι ι ℂ)ᴴ)) :
    B = c • Aᴴ := by
  have hAB : A * B = c • 1 := by
    ext i j
    have hentry (k : ι) := congrArg (fun M ↦ M (i, k) (k, j)) h
    have hsum := congrArg (fun f : ι → ℂ ↦ ∑ k, f k) (funext hentry)
    have hXX : (X : Matrix ι ι ℂ) * (X : Matrix ι ι ℂ)ᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp X.property
    simpa only [kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      ← Matrix.mul_apply, hXX] using hsum
  calc
    B = Aᴴ * (A * B) := by rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
    _ = c • Aᴴ := by rw [hAB, Matrix.mul_smul, Matrix.mul_one]

private theorem one_prod_apply {β γ : Type*} [DecidableEq β] [DecidableEq γ] (p q : β × γ) :
    (1 : Matrix (β × γ) (β × γ) ℂ) p q =
      (1 : Matrix β β ℂ) p.1 q.1 * (1 : Matrix γ γ ℂ) p.2 q.2 := by
  rw [← Matrix.one_kronecker_one]
  rfl

/-- Group the two middle legs of four, and the two outer ones. -/
private def middleOuterEquiv (α : Type*) : (α × α) × (α × α) ≃ (α × α) × (α × α) where
  toFun x := ((x.1.2, x.2.1), (x.1.1, x.2.2))
  invFun x := ((x.2.1, x.1.1), (x.1.2, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem staircaseMiddle_eq_submatrix {α : Type*} [DecidableEq α]
    (M : Matrix (α × α) (α × α) ℂ) :
    staircaseMiddle (A := α) (E := α) M =
      (M ⊗ₖ (1 : Matrix (α × α) (α × α) ℂ)).submatrix (middleOuterEquiv α)
        (middleOuterEquiv α) := by
  ext ⟨⟨i, j⟩, k, l⟩ ⟨⟨i', j'⟩, k', l'⟩
  simp only [staircaseMiddle, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    middleOuterEquiv, Equiv.coe_fn_mk, one_prod_apply]
  ring

private theorem kronecker_eq_submatrix {α : Type*} (a b c e : Matrix α α ℂ) :
    (a ⊗ₖ b) ⊗ₖ (c ⊗ₖ e) =
      ((b ⊗ₖ c) ⊗ₖ (a ⊗ₖ e)).submatrix (middleOuterEquiv α) (middleOuterEquiv α) := by
  ext ⟨⟨i, j⟩, k, l⟩ ⟨⟨i', j'⟩, k', l'⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, middleOuterEquiv,
    Equiv.coe_fn_mk]
  ring

variable {d : ℕ}

private theorem middle_sandwich
    {α : Type*} [Fintype α] [DecidableEq α]
    (M N : Matrix (α × α) (α × α) ℂ) (a b c e : Matrix α α ℂ) :
    staircaseMiddle (A := α) (E := α) M * ((a ⊗ₖ b) ⊗ₖ (c ⊗ₖ e)) *
        staircaseMiddle N =
      ((a ⊗ₖ (1 : Matrix α α ℂ)) ⊗ₖ ((1 : Matrix α α ℂ) ⊗ₖ e)) *
        staircaseMiddle (M * (b ⊗ₖ c) * N) := by
  rw [kronecker_eq_submatrix a b c e, kronecker_eq_submatrix a 1 1 e]
  simp only [staircaseMiddle_eq_submatrix, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

/-- Among eight legs, group the fourth and fifth, and the first and last three. -/
private def centralPairEquiv (α : Type*) :
    ((α × α) × (α × α)) × ((α × α) × (α × α)) ≃
      (α × α) × ((α × (α × α)) × ((α × α) × α)) where
  toFun x := ((x.1.2.2, x.2.1.1), ((x.1.1.1, (x.1.1.2, x.1.2.1)), ((x.2.1.2, x.2.2.1), x.2.2.2)))
  invFun x :=
    (((x.2.1.1, x.2.1.2.1), (x.2.1.2.2, x.1.1)), ((x.1.2, x.2.2.1.1), (x.2.2.1.2, x.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem nested_middle_commute
    (v w z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    staircaseMiddle (A := Fin d × Fin d) (E := Fin d × Fin d)
        (staircaseMiddle (A := Fin d) (E := Fin d) v) *
      (staircaseMiddle (A := Fin d) (E := Fin d) w ⊗ₖ
        staircaseMiddle (A := Fin d) (E := Fin d) z) =
    (staircaseMiddle (A := Fin d) (E := Fin d) w ⊗ₖ
        staircaseMiddle (A := Fin d) (E := Fin d) z) *
      staircaseMiddle (A := Fin d × Fin d) (E := Fin d × Fin d)
        (staircaseMiddle (A := Fin d) (E := Fin d) v) := by
  let ν := centralPairEquiv (Fin d)
  let R := ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ w) ⊗ₖ (z ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))
  have hv : staircaseMiddle (A := Fin d × Fin d) (E := Fin d × Fin d)
      (staircaseMiddle (A := Fin d) (E := Fin d) v) = (v ⊗ₖ 1).submatrix ν ν := by
    ext ⟨⟨⟨a, b⟩, c, e⟩, ⟨f, g⟩, h, i⟩ ⟨⟨⟨a', b'⟩, c', e'⟩, ⟨f', g'⟩, h', i'⟩
    simp only [staircaseMiddle, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, ν,
      centralPairEquiv, Equiv.coe_fn_mk, one_prod_apply]
    ring
  have hwz : staircaseMiddle (A := Fin d) (E := Fin d) w ⊗ₖ
      staircaseMiddle (A := Fin d) (E := Fin d) z = (1 ⊗ₖ R).submatrix ν ν := by
    ext ⟨⟨⟨a, b⟩, c, e⟩, ⟨f, g⟩, h, i⟩ ⟨⟨⟨a', b'⟩, c', e'⟩, ⟨f', g'⟩, h', i'⟩
    simp only [staircaseMiddle, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, ν, R,
      centralPairEquiv, Equiv.coe_fn_mk, one_prod_apply]
    ring
  rw [hv, hwz, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- In the literal two-block equation, the middle one-block relation splits
the eight-spin network into the two four-spin factors
`v₂₃ (u₁₂ ⊗ x₃₄)` and `v₆₇ (x₅₆† ⊗ u₇₈)`.
Source: arXiv:1703.09188, lines 1662--1680. -/
theorem blocking_network_eq_kronecker
    (u v x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (σ : ℂ)
    (hlocal : staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u) *
        staircaseMiddle v = σ • (x ⊗ₖ xᴴ)) :
    staircaseMiddle (A := Fin d × Fin d) (E := Fin d × Fin d)
        (staircaseMiddle (A := Fin d) (E := Fin d) v) *
      ((staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u)) ⊗ₖ
        (staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u))) *
      staircaseMiddle (A := Fin d × Fin d) (E := Fin d × Fin d)
        (staircaseMiddle (A := Fin d) (E := Fin d) v) =
      σ • ((staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ x)) ⊗ₖ
        (staircaseMiddle (A := Fin d) (E := Fin d) v * (xᴴ ⊗ₖ u))) := by
  rw [Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, nested_middle_commute]
  simp only [Matrix.mul_assoc]
  have hs := middle_sandwich
    (staircaseMiddle (A := Fin d) (E := Fin d) v)
    (staircaseMiddle (A := Fin d) (E := Fin d) v) u u u u
  rw [Matrix.mul_assoc] at hs
  rw [hs, hlocal]
  have hinner :
      ((u ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) ⊗ₖ
          ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ u)) *
        staircaseMiddle (A := Fin d × Fin d) (E := Fin d × Fin d)
          (σ • (x ⊗ₖ xᴴ)) = σ • ((u ⊗ₖ x) ⊗ₖ (xᴴ ⊗ₖ u)) := by
    rw [kronecker_eq_submatrix u 1 1 u, kronecker_eq_submatrix u x xᴴ u,
      staircaseMiddle_eq_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one, Matrix.smul_kronecker]
    rfl
  rw [hinner, Matrix.mul_smul, ← Matrix.mul_kronecker_mul]

/-- The one-block and literal two-block local equations imply the source
unwinding relation, with phase `σ₁ σ₂`. The two-block certificate is written
in the original eight-spin order; its unitary may be arbitrary.

Source: arXiv:1703.09188, `eq:unwind-dagger-trick`, lines 1662--1687. -/
theorem unwind_dagger_trick_of_local_relations
    (u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween)
    (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (X : Matrix.unitaryGroup ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (σ₁ σ₂ : ℂ) (hσ₁ : σ₁ * σ₁ = 1)
    (hlocal : staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u) *
        staircaseMiddle v =
      σ₁ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
        (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ))
    (hblocked :
      staircaseMiddle (A := Fin d × Fin d) (E := Fin d × Fin d)
          (staircaseMiddle (A := Fin d) (E := Fin d) v) *
        ((staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u)) ⊗ₖ
          (staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u))) *
        staircaseMiddle (A := Fin d × Fin d) (E := Fin d × Fin d)
          (staircaseMiddle (A := Fin d) (E := Fin d) v) =
        σ₂ • ((X : Matrix _ _ ℂ) ⊗ₖ (X : Matrix _ _ ℂ)ᴴ)) :
    (σ₁ * σ₂) •
        (staircaseMiddle (A := Fin d) (E := Fin d) v *
          (u ⊗ₖ (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)))ᴴ =
      staircaseMiddle (A := Fin d) (E := Fin d) v *
        ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ ⊗ₖ u) := by
  let A := staircaseMiddle (A := Fin d) (E := Fin d) v *
    (u ⊗ₖ (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))
  let B := staircaseMiddle (A := Fin d) (E := Fin d) v *
    ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ ⊗ₖ u)
  have hnet : σ₁ • (A ⊗ₖ B) =
      σ₂ • ((X : Matrix _ _ ℂ) ⊗ₖ (X : Matrix _ _ ℂ)ᴴ) :=
    (blocking_network_eq_kronecker u v x σ₁ hlocal).symm.trans hblocked
  have hprod : A ⊗ₖ B =
      (σ₁ * σ₂) • ((X : Matrix _ _ ℂ) ⊗ₖ (X : Matrix _ _ ℂ)ᴴ) := by
    simpa only [smul_smul, hσ₁, one_smul] using congrArg (σ₁ • ·) hnet
  have hA : A.IsIsometry :=
    (staircaseMiddle_isIsometry v hv.1).mul _ _
      (hu.1.kronecker _ _ ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr x.property).1)
  exact (adjoint_factor_of_kronecker A B hA X (σ₁ * σ₂) hprod).symm

/-- The local equations of a supplied square standard form and its actual
printed two-block form imply the four-spin unwinding relation. No unitary
comparison between chosen decompositions is assumed.

Source: arXiv:1703.09188, `eq:defeq-sigma1` and
`eq:unwind-dagger-trick`, lines 1657--1687. -/
theorem TwoSiteStandardFormData.unwind_dagger_trick
    {D : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (X : Matrix (Fin (d * d) × (Fin 2 → Fin d)) ((Fin 2 → Fin d) × Fin (d * d)) ℂ)
    (hX_unit : X.IsUnitaryBetween)
    (σ₁ σ₂ : ℂ) (hσ₁ : σ₁ = 1 ∨ σ₁ = -1)
    (hlocal : staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u) =
      σ₁ • ((x : Matrix _ _ ℂ) ⊗ₖ (x : Matrix _ _ ℂ)ᴴ) *
        (staircaseMiddle v)ᴴ)
    (hblocked :
      staircaseMiddle (A := Fin (d * d)) (E := Fin (d * d)) (twoBlockOutputGate v) *
        (twoBlockInputGate u v ⊗ₖ twoBlockInputGate u v) =
      σ₂ • (X ⊗ₖ Xᴴ) *
        (staircaseMiddle (A := Fin 2 → Fin d) (E := Fin 2 → Fin d)
          (twoBlockOutputGate v))ᴴ) :
    (σ₁ * σ₂) •
        (staircaseMiddle (A := Fin d) (E := Fin d) v *
          (u ⊗ₖ (x : Matrix _ _ ℂ)))ᴴ =
      staircaseMiddle (A := Fin d) (E := Fin d) v *
        ((x : Matrix _ _ ℂ)ᴴ ⊗ₖ u) := by
  let eF : (Fin d × Fin d) ≃ Fin (d * d) := finProdFinEquiv
  let eA : (Fin d × Fin d) ≃ (Fin 2 → Fin d) := (finTwoArrowEquiv (Fin d)).symm
  let e₁ : ((Fin d × Fin d) × (Fin d × Fin d)) ≃ (Fin (d * d) × (Fin 2 → Fin d)) :=
    eF.prodCongr eA
  let e₂ : ((Fin d × Fin d) × (Fin d × Fin d)) ≃ ((Fin 2 → Fin d) × Fin (d * d)) :=
    eA.prodCongr eF
  let e₀ : ((Fin d × Fin d) × (Fin d × Fin d)) ≃ (Fin (d * d) × Fin (d * d)) :=
    eF.prodCongr eF
  let e₃ : ((Fin d × Fin d) × (Fin d × Fin d)) ≃ ((Fin 2 → Fin d) × (Fin 2 → Fin d)) :=
    eA.prodCongr eA
  let f₁ := e₁.prodCongr e₂
  let f₂ := e₂.prodCongr e₁
  let f₀ := e₀.prodCongr e₀
  let f₃ := e₃.prodCongr e₃
  let X₀ : Matrix.unitaryGroup ((Fin d × Fin d) × (Fin d × Fin d)) ℂ :=
    ⟨Matrix.reindex e₁.symm e₂.symm X,
      (Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mp (hX_unit.reindex _ e₁.symm e₂.symm)⟩
  have hmiddle₁ : Matrix.reindex f₁.symm f₀.symm
      (staircaseMiddle (A := Fin (d * d)) (E := Fin (d * d)) (twoBlockOutputGate v)) =
      staircaseMiddle (A := Fin d × Fin d) (E := Fin d × Fin d)
        (staircaseMiddle (A := Fin d) (E := Fin d) v) := by
    change Matrix.reindex f₁.symm f₀.symm
      (staircaseMiddle (A := Fin (d * d)) (E := Fin (d * d))
        (Matrix.reindex e₃ e₀ (staircaseMiddle (A := Fin d) (E := Fin d) v))) = _
    ext a b
    simp [staircaseMiddle, Matrix.reindex_apply, f₁, f₀, e₁, e₂, e₀, e₃, eF, eA,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hmiddle₂ : Matrix.reindex f₃.symm f₂.symm
      (staircaseMiddle (A := Fin 2 → Fin d) (E := Fin 2 → Fin d) (twoBlockOutputGate v)) =
      staircaseMiddle (A := Fin d × Fin d) (E := Fin d × Fin d)
        (staircaseMiddle (A := Fin d) (E := Fin d) v) := by
    change Matrix.reindex f₃.symm f₂.symm
      (staircaseMiddle (A := Fin 2 → Fin d) (E := Fin 2 → Fin d)
        (Matrix.reindex e₃ e₀ (staircaseMiddle (A := Fin d) (E := Fin d) v))) = _
    ext a b
    simp [staircaseMiddle, Matrix.reindex_apply, f₃, f₂, e₁, e₂, e₀, e₃, eF, eA,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]
  have hinput : Matrix.reindex f₀.symm f₃.symm
      (twoBlockInputGate u v ⊗ₖ twoBlockInputGate u v) =
      ((staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u)) ⊗ₖ
        (staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u))) := by
    have hi (a b : (Fin d × Fin d) × (Fin d × Fin d)) :
        twoBlockInputGate u v (e₀ a) (e₃ b) =
          (staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u)) a b := by
      change (staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u))
        (e₀.symm (e₀ a)) (e₃.symm (e₃ b)) = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    ext a b
    change twoBlockInputGate u v (e₀ a.1) (e₃ b.1) *
      twoBlockInputGate u v (e₀ a.2) (e₃ b.2) = _
    rw [hi, hi]
    rfl
  have hX : Matrix.reindex f₁.symm f₂.symm (X ⊗ₖ Xᴴ) =
      ((X₀ : Matrix _ _ ℂ) ⊗ₖ (X₀ : Matrix _ _ ℂ)ᴴ) := by
    ext a b
    rfl
  have hfirst := congrArg (fun M ↦ M * staircaseMiddle (A := Fin d) (E := Fin d) v)
    hlocal
  have hlast := congrArg (fun M ↦ M *
    staircaseMiddle (A := Fin 2 → Fin d) (E := Fin 2 → Fin d) (twoBlockOutputGate v))
      hblocked
  have hv := staircaseMiddle_isIsometry (A := Fin d) (E := Fin d) v S.v_unitary.1
  have hv₂ := staircaseMiddle_isIsometry (A := Fin 2 → Fin d) (E := Fin 2 → Fin d)
    (twoBlockOutputGate v) S.blockOp_two.v_unitary.1
  simp only [Matrix.mul_assoc, show (staircaseMiddle (A := Fin d) (E := Fin d) v)ᴴ *
    staircaseMiddle v = 1 from hv, Matrix.mul_one] at hfirst
  simp only [Matrix.mul_assoc, show
    (staircaseMiddle (A := Fin 2 → Fin d) (E := Fin 2 → Fin d) (twoBlockOutputGate v))ᴴ *
      staircaseMiddle (A := Fin 2 → Fin d) (E := Fin 2 → Fin d) (twoBlockOutputGate v) = 1 from hv₂,
    Matrix.mul_one] at hlast
  have hlast₀ := congrArg (Matrix.reindexLinearEquiv ℂ ℂ f₁.symm f₂.symm) hlast
  rw [map_smul, ← Matrix.reindexLinearEquiv_mul ℂ ℂ f₁.symm f₀.symm f₂.symm,
    ← Matrix.reindexLinearEquiv_mul ℂ ℂ f₀.symm f₃.symm f₂.symm] at hlast₀
  simp only [Matrix.coe_reindexLinearEquiv, hmiddle₁, hmiddle₂, hinput, hX] at hlast₀
  exact unwind_dagger_trick_of_local_relations u v S.u_unitary S.v_unitary x X₀
    σ₁ σ₂ (by rcases hσ₁ with rfl | rfl <;> norm_num)
    (by simpa only [Matrix.mul_assoc] using hfirst)
    (by simpa only [Matrix.mul_assoc] using hlast₀)

/-- A supplied square standard form in a reduced full-support canonical
ambient tensor has the local unwinding relation with its actual one- and
two-block trace signs. The local time-reversal certificates are derived
from even-chain adjoint symmetry, including for the literal blocked gates.

Source: arXiv:1703.09188, `eq:unwind-dagger-trick`, lines 1657--1687.

**Scope restriction (canonical ambient tensor):** The local-certificate
theorem used here assumes a reduced full-support canonical-form-II
presentation of the supplied tensor. Removing this presentation is the
separate problem in `docs/paper-gaps/mpu_canonical_form_full_support.tex`.
This does not construct the printed gates at arbitrary blocking lengths. -/
theorem TwoSiteStandardFormData.exists_unwind_dagger_trick
    {D : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ) :
    ∃ x : Matrix.unitaryGroup (Fin d × Fin d) ℂ,
      (timeReversalSign u v * timeReversalSign (twoBlockInputGate u v) (twoBlockOutputGate v)) •
          (staircaseMiddle (A := Fin d) (E := Fin d) v *
            (u ⊗ₖ (x : Matrix _ _ ℂ)))ᴴ =
        staircaseMiddle (A := Fin d) (E := Fin d) v *
          ((x : Matrix _ _ ℂ)ᴴ ⊗ₖ u) := by
  have hW₂ : IsMPUCanonicalFormII (W.blockOp 2) := hW.blockOp 2 (by decide)
  have hTR₂ : ∀ N : ℕ, 1 < N → Even N →
      mpo (W.blockOp 2) N = (mpo (W.blockOp 2) N)ᴴ := by
    intro N hN _
    rw [mpo_blockOp]
    have h := hTR (N * 2) (by omega) ⟨N, by omega⟩
    simp only [Matrix.reindex_apply]
    have hh : (mpo W (N * 2)).IsHermitian := h.symm
    exact (hh.submatrix _).symm
  obtain ⟨σ₁, x, hσ₁, hx⟩ := S.exists_timeReversal_certificate_of_square_ranks hW hTR
  obtain ⟨σ₂, X, _, hX_unit, hX⟩ :=
    S.blockOp_two.exists_timeReversal_certificate_of_card_ranks hW₂
      (by simp [pow_two]) (by simp [pow_two]) hTR₂
  have hfirst := S.timeReversalSign_eq_of_local_relation x hx
  have hsecond := S.blockOp_two.timeReversalSign_eq_of_local_relation_isUnitaryBetween
    (by simp [pow_two]) X hX_unit hX
  refine ⟨x, ?_⟩
  rw [hfirst, hsecond]
  exact S.unwind_dagger_trick x X hX_unit σ₁ σ₂ hσ₁ hx hX

end MPOTensor
