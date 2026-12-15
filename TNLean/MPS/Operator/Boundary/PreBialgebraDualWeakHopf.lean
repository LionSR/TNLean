/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Algebra.Star.TensorProduct
import Mathlib.LinearAlgebra.Contraction
import TNLean.MPS.Operator.Boundary.BlockBoundarySelector
import TNLean.MPS.Operator.Boundary.WeakHopfRepresentation
import TNLean.MPS.Operator.Fusion.CompleteZipperFusionCoassoc
import TNLean.MPS.Operator.Product.PhysicalAdjoint

/-!
# Dual weak-Hopf representation of a fusion pre-bialgebra

Given a finite-dimensional complex pre-bialgebra `B` (`PreBialgebra ℂ B`,
arXiv:2204.05940, Definition 4.1) equipped with a conjugate-linear multiplicative
involution `σ : B ≃ₛₗ[starRingEnd ℂ] B` reversing the comultiplication order,
`PreBialgebraDual σ` (carried by `WithConv (B →ₗ[ℂ] ℂ)`) inherits:

* the convolution algebra from `Coalgebra ℂ B` and dual coalgebra from
  multiplication and unit on `B`, forming a `PreBialgebra ℂ (PreBialgebraDual σ)`;
* a `StarRing` and `StarModule ℂ` structure `(star f) x = star (f (σ x))` with
  `comul (star f) = star (comul f)`;
* double-duality isomorphism `B ≃ₐ[ℂ] WithConv (PreBialgebraDual σ →ₗ[ℂ] ℂ)`.

For a `CompleteZipperFusionFamily` with a counit `ε` satisfying
`ε (Fus.letter i k) = δ_{ik}`, tagging the boundary space as
`Fus.BoundaryPreBialgebra ε hε` makes `Fus.toPreBialgebra ε hε` a canonical
instance. Blockwise physical-adjoint bond similarities yield the boundary star
`σ`, evaluation on letters gives a faithful unital star representation `phys`,
double duality composed with block-diagonal embedding gives a faithful `virt`
realizing `MPTensor.toTensorFromBlocks (fun _ ↦ 1) Fus.tensor` (and its bond
reindexings), and any normalized integral `(Ω, T)` — in particular the unit-block
trace integral when a block satisfies `tr (∑ j, T_{e₀}^{ij} (T_{e₀}^{kj})ᴴ) = δ_{ik}`
— assembles a `WeakHopfRepresentation`.

## References

* Molnár et al., arXiv:2204.05940v1, Definitions 3.1, 4.1, and 5.8; Section 4;
  Proposition 5.4; Section 6.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 and Appendix B,
  lines 2463--2466.
-/

open scoped Matrix BigOperators TensorProduct
open WithConv

noncomputable section

namespace MPOTensor

/-! ### Dual pre-bialgebra with star involution -/

/-- A conjugate-linear multiplicative involution on a complex pre-bialgebra `B`
reversing the comultiplication order. Source: arXiv:2204.05940v1, Section 4 and
Definition 5.8. -/
structure PreBialgebraBoundaryStar (B : Type*) [Ring B] [Algebra ℂ B] [PreBialgebra ℂ B] where
  /-- The conjugate-linear involution on `B`. -/
  equiv : B ≃ₛₗ[starRingEnd ℂ] B
  /-- Involutivity of the map. -/
  involutive : Function.Involutive equiv
  /-- Multiplicativity of the boundary involution. -/
  map_mul : ∀ x y : B, equiv (x * y) = equiv x * equiv y
  /-- Reversal of the comultiplication order. -/
  comul_map : ∀ x : B,
    Coalgebra.comul (R := ℂ) (equiv x) =
      TensorProduct.comm ℂ B B (TensorProduct.congr equiv equiv (Coalgebra.comul (R := ℂ) x))

/-- Type synonym for the dual of a complex pre-bialgebra `B` equipped with a
boundary star `σ`, avoiding a `Star` diamond with `Matrix.conjTranspose` on
`WithConv (B →ₗ[ℂ] ℂ)`. -/
structure PreBialgebraDual {B : Type*} [Ring B] [Algebra ℂ B] [PreBialgebra ℂ B]
    (σ : PreBialgebraBoundaryStar B) where
  /-- The underlying convolution-algebra element. -/
  toConv : WithConv (B →ₗ[ℂ] ℂ)

namespace PreBialgebraDual

section Basic

variable {B : Type*} [Ring B] [Algebra ℂ B] [PreBialgebra ℂ B]
variable {σ : PreBialgebraBoundaryStar B}

@[ext]
theorem ext {f g : PreBialgebraDual σ} (h : ∀ x : B, f.toConv x = g.toConv x) : f = g := by
  cases f; cases g; exact congrArg mk (WithConv.ext (LinearMap.ext h))

instance instRing : Ring (PreBialgebraDual σ) :=
  (Equiv.mk toConv mk (fun _ ↦ rfl) (fun _ ↦ rfl)).ring

/-- Ring equivalence with the convolution ring `WithConv (B →ₗ[ℂ] ℂ)`. -/
def ringEquiv (σ : PreBialgebraBoundaryStar B) :
    PreBialgebraDual σ ≃+* WithConv (B →ₗ[ℂ] ℂ) where
  toFun := toConv
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

instance instModule : Module ℂ (PreBialgebraDual σ) :=
  (ringEquiv σ).toAddEquiv.module ℂ

@[simp] theorem toConv_zero : (0 : PreBialgebraDual σ).toConv = 0 := (ringEquiv σ).map_zero
@[simp] theorem toConv_one : (1 : PreBialgebraDual σ).toConv = 1 := (ringEquiv σ).map_one
@[simp] theorem toConv_add (f g : PreBialgebraDual σ) :
    (f + g).toConv = f.toConv + g.toConv := (ringEquiv σ).map_add f g
@[simp] theorem toConv_mul (f g : PreBialgebraDual σ) :
    (f * g).toConv = f.toConv * g.toConv := (ringEquiv σ).map_mul f g
@[simp] theorem toConv_smul (z : ℂ) (f : PreBialgebraDual σ) :
    (z • f).toConv = z • f.toConv := rfl

instance instAlgebra : Algebra ℂ (PreBialgebraDual σ) :=
  Algebra.ofModule
    (fun r f g ↦ ext fun x ↦ by
      simp only [toConv_mul, toConv_smul]
      exact congrArg (fun h : WithConv (B →ₗ[ℂ] ℂ) ↦ h x) (smul_mul_assoc r f.toConv g.toConv))
    (fun r f g ↦ ext fun x ↦ by
      simp only [toConv_mul, toConv_smul]
      exact congrArg (fun h : WithConv (B →ₗ[ℂ] ℂ) ↦ h x) (mul_smul_comm r f.toConv g.toConv))

/-- Linear equivalence identifying `PreBialgebraDual σ` with `Module.Dual ℂ B`. -/
def dualEquiv (σ : PreBialgebraBoundaryStar B) :
    PreBialgebraDual σ ≃ₗ[ℂ] Module.Dual ℂ B where
  toFun f := f.toConv.ofConv
  invFun f := ⟨WithConv.toConv f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' f g := by
    change (f + g).toConv.ofConv = f.toConv.ofConv + g.toConv.ofConv
    rw [toConv_add]; rfl
  map_smul' _ _ := rfl

@[simp] theorem dualEquiv_apply (f : PreBialgebraDual σ) (x : B) :
    dualEquiv σ f x = f.toConv x := rfl

instance instFiniteDimensional [FiniteDimensional ℂ B] :
    FiniteDimensional ℂ (PreBialgebraDual σ) :=
  Module.Finite.equiv (dualEquiv σ).symm

/-- The star involution `(star f) x = star (f (σ x))` induced by `σ`. -/
instance instStar : Star (PreBialgebraDual σ) where
  star f :=
    ⟨WithConv.toConv
      { toFun := fun x ↦ star (f.toConv (σ.equiv x))
        map_add' := fun x y ↦ by simp
        map_smul' := fun z x ↦ by
          change star (f.toConv.ofConv (σ.equiv (z • x))) =
            z * star (f.toConv.ofConv (σ.equiv x))
          rw [map_smulₛₗ, map_smul, smul_eq_mul, star_mul', starRingEnd_apply, star_star,
            mul_comm] }⟩

@[simp] theorem star_apply (f : PreBialgebraDual σ) (x : B) :
    (star f).toConv x = star (f.toConv (σ.equiv x)) := rfl

private theorem mul'_map_comm_congr (f g : PreBialgebraDual σ) (t : B ⊗[ℂ] B) :
    star (LinearMap.mul' ℂ ℂ (TensorProduct.map f.toConv.ofConv g.toConv.ofConv
        (TensorProduct.comm ℂ B B (TensorProduct.congr σ.equiv σ.equiv t)))) =
      LinearMap.mul' ℂ ℂ (TensorProduct.map (star g).toConv.ofConv (star f).toConv.ofConv t) := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, star_add, h₁, h₂]
  | tmul a b =>
    simp only [TensorProduct.congr_tmul, TensorProduct.comm_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, star_mul', star_apply, mul_comm]

instance instStarRing : StarRing (PreBialgebraDual σ) where
  star_involutive f := ext fun x ↦ by simp [σ.involutive x]
  star_mul f g := ext fun x ↦ by
    rw [star_apply, toConv_mul, toConv_mul]
    change star (LinearMap.mul' ℂ ℂ (TensorProduct.map f.toConv.ofConv g.toConv.ofConv
      (Coalgebra.comul (σ.equiv x)))) =
      LinearMap.mul' ℂ ℂ (TensorProduct.map (star g).toConv.ofConv (star f).toConv.ofConv
        (Coalgebra.comul x))
    rw [σ.comul_map x, mul'_map_comm_congr]
  star_add f g := ext fun x ↦ by simp [toConv_add]

instance instStarModule : StarModule ℂ (PreBialgebraDual σ) where
  star_smul z f := ext fun x ↦ by simp

/-- Pre-composition with a `ℂ`-linear endomorphism of `B` on `PreBialgebraDual σ`. -/
def dualMapOfEnd (σ : PreBialgebraBoundaryStar B) (S : B →ₗ[ℂ] B) :
    PreBialgebraDual σ →ₗ[ℂ] PreBialgebraDual σ :=
  (dualEquiv σ).symm.toLinearMap ∘ₗ S.dualMap ∘ₗ (dualEquiv σ).toLinearMap

@[simp] theorem dualMapOfEnd_apply (S : B →ₗ[ℂ] B) (f : PreBialgebraDual σ) (x : B) :
    (dualMapOfEnd σ S f).toConv x = f.toConv (S x) := rfl

end Basic

section CoalgebraStructure

variable {B : Type*} [Ring B] [Algebra ℂ B] [PreBialgebra ℂ B] [FiniteDimensional ℂ B]
variable (σ : PreBialgebraBoundaryStar B)

/-- Canonical linear equivalence `H ⊗ H ≃ₗ[ℂ] Dual ℂ (B ⊗ B)` in finite dimension. -/
def pairTensorEquiv :
    (PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) ≃ₗ[ℂ] Module.Dual ℂ (B ⊗[ℂ] B) :=
  (TensorProduct.congr (dualEquiv σ) (dualEquiv σ)).trans (TensorProduct.dualDistribEquiv ℂ B B)

@[simp]
theorem pairTensorEquiv_tmul (f g : PreBialgebraDual σ) (x y : B) :
    pairTensorEquiv σ (f ⊗ₜ[ℂ] g) (x ⊗ₜ[ℂ] y) = f.toConv x * g.toConv y := by
  simp [pairTensorEquiv, mul_comm]

theorem pairTensorEquiv_injective_ext {p q : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ}
    (h : ∀ x y : B, pairTensorEquiv σ p (x ⊗ₜ[ℂ] y) = pairTensorEquiv σ q (x ⊗ₜ[ℂ] y)) :
    p = q :=
  (pairTensorEquiv σ).injective (TensorProduct.ext' h)

private def dualComulAux :
    PreBialgebraDual σ →ₗ[ℂ] PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ :=
  (pairTensorEquiv σ).symm.toLinearMap ∘ₗ (LinearMap.mul' ℂ B).dualMap ∘ₗ
    (dualEquiv σ).toLinearMap

private def dualCounitAux : PreBialgebraDual σ →ₗ[ℂ] ℂ :=
  Module.Dual.eval ℂ B 1 ∘ₗ (dualEquiv σ).toLinearMap

private theorem pairTensorEquiv_dualComulAux (f : PreBialgebraDual σ) (x y : B) :
    pairTensorEquiv σ (dualComulAux σ f) (x ⊗ₜ[ℂ] y) = f.toConv (x * y) := by
  simp [dualComulAux]

private theorem triple_dualDistrib_injective :
    Function.Injective
      (TensorProduct.dualDistrib ℂ B (B ⊗[ℂ] B) ∘ₗ
        TensorProduct.map (dualEquiv σ).toLinearMap (pairTensorEquiv σ).toLinearMap) := by
  have heq :
      TensorProduct.dualDistrib ℂ B (B ⊗[ℂ] B) ∘ₗ
          TensorProduct.map (dualEquiv σ).toLinearMap (pairTensorEquiv σ).toLinearMap =
        ((TensorProduct.congr (dualEquiv σ) (pairTensorEquiv σ)).trans
          (TensorProduct.dualDistribEquiv ℂ B (B ⊗[ℂ] B))).toLinearMap :=
    TensorProduct.ext' fun f p ↦
      (LinearMap.congr_fun (TensorProduct.toLinearMap_dualDistribEquiv (R := ℂ) (M := B)
        (N := B ⊗[ℂ] B)) (dualEquiv σ f ⊗ₜ[ℂ] pairTensorEquiv σ p)).symm
  rw [heq]
  exact ((TensorProduct.congr (dualEquiv σ) (pairTensorEquiv σ)).trans
    (TensorProduct.dualDistribEquiv ℂ B (B ⊗[ℂ] B))).injective

/-- Finite-dimensional dual coalgebra structure on `PreBialgebraDual σ`. -/
instance instCoalgebra : Coalgebra ℂ (PreBialgebraDual σ) where
  comul := dualComulAux σ
  counit := dualCounitAux σ
  coassoc := by
    have hr : ∀ (p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) (x y z : B),
        TensorProduct.dualDistrib ℂ (B ⊗[ℂ] B) B
            (TensorProduct.map (pairTensorEquiv σ).toLinearMap (dualEquiv σ).toLinearMap
              ((dualComulAux σ).rTensor (PreBialgebraDual σ) p)) ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) =
          pairTensorEquiv σ p ((x * y) ⊗ₜ[ℂ] z) := fun p x y z ↦ by
      induction p using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | tmul f g => simp [pairTensorEquiv_dualComulAux]
    have hl : ∀ (p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) (x y z : B),
        TensorProduct.dualDistrib ℂ B (B ⊗[ℂ] B)
            (TensorProduct.map (dualEquiv σ).toLinearMap (pairTensorEquiv σ).toLinearMap
              ((dualComulAux σ).lTensor (PreBialgebraDual σ) p)) (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) =
          pairTensorEquiv σ p (x ⊗ₜ[ℂ] (y * z)) := fun p x y z ↦ by
      induction p using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | tmul f g => simp [pairTensorEquiv_dualComulAux]
    have ha : ∀ (t : (PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) ⊗[ℂ] PreBialgebraDual σ)
        (x y z : B),
        TensorProduct.dualDistrib ℂ B (B ⊗[ℂ] B)
            (TensorProduct.map (dualEquiv σ).toLinearMap (pairTensorEquiv σ).toLinearMap
              (TensorProduct.assoc ℂ (PreBialgebraDual σ) (PreBialgebraDual σ)
                (PreBialgebraDual σ) t)) (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) =
          TensorProduct.dualDistrib ℂ (B ⊗[ℂ] B) B
            (TensorProduct.map (pairTensorEquiv σ).toLinearMap (dualEquiv σ).toLinearMap t)
            ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) := fun t x y z ↦ by
      induction t using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | tmul p h =>
        induction p using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, h₁, h₂]
        | tmul f g => simp [mul_assoc]
    refine LinearMap.ext fun f ↦ triple_dualDistrib_injective σ (TensorProduct.ext' fun x q ↦ ?_)
    induction q using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | tmul y z =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [ha, hr, hl, pairTensorEquiv_dualComulAux, pairTensorEquiv_dualComulAux, mul_assoc]
  rTensor_counit_comp_comul := by
    have hlid : ∀ (p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) (y : B),
        (TensorProduct.lid ℂ (PreBialgebraDual σ)
          ((dualCounitAux σ).rTensor (PreBialgebraDual σ) p)).toConv y =
          pairTensorEquiv σ p (1 ⊗ₜ[ℂ] y) := fun p y ↦ by
      induction p using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ =>
        simp only [map_add, toConv_add, WithConv.ofConv_add, LinearMap.add_apply, h₁, h₂]
      | tmul f g =>
        simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, toConv_smul,
          WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul, pairTensorEquiv_tmul]
        rfl
    refine LinearMap.ext fun f ↦ (TensorProduct.lid ℂ _).injective (ext fun y ↦ ?_)
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply, TensorProduct.lid_tmul, one_smul]
    rw [hlid, pairTensorEquiv_dualComulAux, one_mul]
  lTensor_counit_comp_comul := by
    have hrid : ∀ (p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) (x : B),
        (TensorProduct.rid ℂ (PreBialgebraDual σ)
          ((dualCounitAux σ).lTensor (PreBialgebraDual σ) p)).toConv x =
          pairTensorEquiv σ p (x ⊗ₜ[ℂ] 1) := fun p x ↦ by
      induction p using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ =>
        simp only [map_add, toConv_add, WithConv.ofConv_add, LinearMap.add_apply, h₁, h₂]
      | tmul f g =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, toConv_smul,
          WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul, pairTensorEquiv_tmul, mul_comm]
        rfl
    refine LinearMap.ext fun f ↦ (TensorProduct.rid ℂ _).injective (ext fun x ↦ ?_)
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      TensorProduct.rid_tmul, one_smul]
    rw [hrid, pairTensorEquiv_dualComulAux, mul_one]

@[simp]
theorem pairTensorEquiv_comul (f : PreBialgebraDual σ) (x y : B) :
    pairTensorEquiv σ (Coalgebra.comul (R := ℂ) f) (x ⊗ₜ[ℂ] y) = f.toConv (x * y) :=
  pairTensorEquiv_dualComulAux σ f x y

@[simp]
theorem counit_apply (f : PreBialgebraDual σ) :
    Coalgebra.counit (R := ℂ) f = f.toConv 1 := rfl

private theorem pairTensorEquiv_mul_apply (p q : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ)
    (x y : B) :
    pairTensorEquiv σ (p * q) (x ⊗ₜ[ℂ] y) =
      LinearMap.mul' ℂ ℂ (TensorProduct.map (pairTensorEquiv σ p) (pairTensorEquiv σ q)
        (TensorProduct.tensorTensorTensorComm ℂ B B B B
          (Coalgebra.comul (R := ℂ) x ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) y))) := by
  induction p using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ =>
    simp only [add_mul, map_add, LinearMap.add_apply, TensorProduct.map_add_left, h₁, h₂]
  | tmul u₁ v₁ =>
    induction q using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ =>
      simp only [mul_add, map_add, LinearMap.add_apply, TensorProduct.map_add_right, h₁, h₂]
    | tmul u₂ v₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, pairTensorEquiv_tmul, toConv_mul, toConv_mul]
      change LinearMap.mul' ℂ ℂ
          (TensorProduct.map u₁.toConv.ofConv u₂.toConv.ofConv (Coalgebra.comul x)) *
          LinearMap.mul' ℂ ℂ
            (TensorProduct.map v₁.toConv.ofConv v₂.toConv.ofConv (Coalgebra.comul y)) = _
      generalize Coalgebra.comul (R := ℂ) x = w₁
      generalize Coalgebra.comul (R := ℂ) y = w₂
      induction w₁ using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [map_add, add_mul, TensorProduct.add_tmul, h₁, h₂]
      | tmul a b =>
        induction w₂ using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [map_add, mul_add, TensorProduct.tmul_add, h₁, h₂]
        | tmul c d =>
          simp only [TensorProduct.map_tmul, LinearMap.mul'_apply,
            TensorProduct.tensorTensorTensorComm_tmul, pairTensorEquiv_tmul]
          ring

/-- Multiplicativity of the dual comultiplication, from `PreBialgebra.comul_mul` on `B`. -/
theorem comul_mul (f g : PreBialgebraDual σ) :
    Coalgebra.comul (R := ℂ) (f * g) =
      Coalgebra.comul (R := ℂ) f * Coalgebra.comul (R := ℂ) g := by
  refine pairTensorEquiv_injective_ext σ fun x y ↦ ?_
  rw [pairTensorEquiv_comul σ, toConv_mul, pairTensorEquiv_mul_apply σ]
  change LinearMap.mul' ℂ ℂ
    (TensorProduct.map f.toConv.ofConv g.toConv.ofConv (Coalgebra.comul (x * y))) = _
  rw [PreBialgebra.comul_mul x y]
  generalize Coalgebra.comul (R := ℂ) x = u
  generalize Coalgebra.comul (R := ℂ) y = v
  induction u using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [add_mul, TensorProduct.add_tmul, map_add, h₁, h₂]
  | tmul a b =>
    induction v using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [mul_add, TensorProduct.tmul_add, map_add, h₁, h₂]
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- The dual of a finite-dimensional pre-bialgebra is a pre-bialgebra. -/
instance instPreBialgebra : PreBialgebra ℂ (PreBialgebraDual σ) where
  toCoalgebra := instCoalgebra σ
  comul_mul := comul_mul σ

/-- The dual comultiplication preserves the star involution, from multiplicativity of `σ`. -/
theorem comul_star (f : PreBialgebraDual σ) :
    Coalgebra.comul (R := ℂ) (star f) = star (Coalgebra.comul (R := ℂ) f) := by
  have hstar : ∀ (p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) (x y : B),
      pairTensorEquiv σ (star p) (x ⊗ₜ[ℂ] y) =
        star (pairTensorEquiv σ p (σ.equiv x ⊗ₜ[ℂ] σ.equiv y)) := fun p x y ↦ by
    induction p using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [star_add, map_add, LinearMap.add_apply, h₁, h₂]
    | tmul u v =>
      rw [TensorProduct.star_tmul, pairTensorEquiv_tmul, pairTensorEquiv_tmul, star_mul',
        star_apply, star_apply, mul_comm]
  refine pairTensorEquiv_injective_ext σ fun x y ↦ ?_
  rw [pairTensorEquiv_comul σ, hstar, pairTensorEquiv_comul σ, star_apply, σ.map_mul x y]

/-- Double-duality algebra isomorphism `B ≃ₐ[ℂ] WithConv (PreBialgebraDual σ →ₗ[ℂ] ℂ)`. -/
def evalAlgEquiv : B ≃ₐ[ℂ] WithConv (PreBialgebraDual σ →ₗ[ℂ] ℂ) where
  toFun x := WithConv.toConv (Module.Dual.eval ℂ B x ∘ₗ (dualEquiv σ).toLinearMap)
  invFun φ := (Module.evalEquiv ℂ B).symm (φ.ofConv ∘ₗ (dualEquiv σ).symm.toLinearMap)
  left_inv x := (Module.evalEquiv ℂ B).injective (LinearMap.ext fun _ ↦ by simp)
  right_inv φ := WithConv.ext <| LinearMap.ext fun f ↦ by
    change (Module.evalEquiv ℂ B) ((Module.evalEquiv ℂ B).symm
      (φ.ofConv ∘ₗ (dualEquiv σ).symm.toLinearMap)) (dualEquiv σ f) = φ.ofConv f
    rw [(Module.evalEquiv ℂ B).apply_symm_apply]; rfl
  map_mul' x y := WithConv.ext <| LinearMap.ext fun f ↦ by
    change f.toConv (x * y) =
      LinearMap.mul' ℂ ℂ (TensorProduct.map
        (Module.Dual.eval ℂ B x ∘ₗ (dualEquiv σ).toLinearMap)
        (Module.Dual.eval ℂ B y ∘ₗ (dualEquiv σ).toLinearMap) (Coalgebra.comul f))
    rw [← pairTensorEquiv_comul σ f x y]
    generalize Coalgebra.comul (R := ℂ) f = p
    induction p using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul u v => simp
  map_add' _ _ := WithConv.ext <| LinearMap.ext fun _ ↦ by simp
  map_smul' z x := WithConv.ext <| LinearMap.ext fun f ↦ by
    change f.toConv (z • x) = z • f.toConv x
    rw [map_smul]

@[simp] theorem evalAlgEquiv_apply (x : B) (f : PreBialgebraDual σ) :
    evalAlgEquiv σ x f = f.toConv x := rfl

/-- Applying `Coalgebra.comul` to `∑ Ω_(1) T(Ω_(2)) = 1` gives GLM23's
`∑ Δ(Ω_(1)) Δ(T(Ω_(2))) = Δ(1)` by multiplicativity of `comul`. -/
theorem mul'_map_comul_eq_of_mul'_map_eq (Ω : PreBialgebraDual σ)
    (T : PreBialgebraDual σ →ₗ[ℂ] PreBialgebraDual σ)
    (h : LinearMap.mul' ℂ (PreBialgebraDual σ)
      (TensorProduct.map LinearMap.id T (Coalgebra.comul Ω)) = 1) :
    LinearMap.mul' ℂ (PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ)
      (TensorProduct.map Coalgebra.comul (Coalgebra.comul ∘ₗ T) (Coalgebra.comul Ω)) =
      Coalgebra.comul 1 := by
  have hmap : ∀ p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ,
      Coalgebra.comul (R := ℂ)
        (LinearMap.mul' ℂ (PreBialgebraDual σ) (TensorProduct.map LinearMap.id T p)) =
        LinearMap.mul' ℂ (PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ)
          (TensorProduct.map Coalgebra.comul (Coalgebra.comul ∘ₗ T) p) := fun p ↦ by
    induction p using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply,
        LinearMap.comp_apply]
      exact comul_mul σ a (T b)
  rw [← hmap, h]

/-- Evaluating `∑ Ω_(1) * (S^* Ω_(2))` at `x ∈ B` equals `Ω (∑ x_(1) * S(x_(2)))`. -/
theorem mul'_map_dualMapOfEnd_apply (Ω : PreBialgebraDual σ) (S : B →ₗ[ℂ] B) (x : B) :
    (LinearMap.mul' ℂ (PreBialgebraDual σ)
      (TensorProduct.map LinearMap.id (dualMapOfEnd σ S) (Coalgebra.comul Ω))).toConv x =
      Ω.toConv (LinearMap.mul' ℂ B (TensorProduct.map LinearMap.id S (Coalgebra.comul x))) := by
  have h1 : ∀ t : B ⊗[ℂ] B,
      Ω.toConv (LinearMap.mul' ℂ B (TensorProduct.map LinearMap.id S t)) =
        pairTensorEquiv σ (Coalgebra.comul Ω) (TensorProduct.map LinearMap.id S t) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a b => simp
  rw [h1 (Coalgebra.comul x)]
  generalize Coalgebra.comul (R := ℂ) Ω = p
  induction p using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ =>
    simp only [map_add, toConv_add, WithConv.ofConv_add, LinearMap.add_apply, h₁, h₂]
  | tmul u v =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply, toConv_mul]
    change LinearMap.mul' ℂ ℂ
      (TensorProduct.map u.toConv.ofConv (dualMapOfEnd σ S v).toConv.ofConv
        (Coalgebra.comul x)) =
      pairTensorEquiv σ (u ⊗ₜ[ℂ] v) (TensorProduct.map LinearMap.id S (Coalgebra.comul x))
    generalize Coalgebra.comul (R := ℂ) x = w
    induction w using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a b => simp

end CoalgebraStructure

end PreBialgebraDual

/-! ### Weak-Hopf representation of a complete zipper fusion family -/

namespace CompleteZipperFusionFamily

variable {r d : ℕ} (Fus : CompleteZipperFusionFamily (Fin r) (Fin d))

/-- Boundary space of a complete zipper fusion family tagged with its counit so that
`Fus.toPreBialgebra ε hε` is a canonical typeclass instance. -/
def BoundaryPreBialgebra (ε : Fus.BoundarySpace →ₗ[ℂ] ℂ)
    (_hε : ∀ i k : Fin d, ε (Fus.letter i k) = if i = k then 1 else 0) : Type :=
  Fus.BoundarySpace

namespace BoundaryPreBialgebra

variable {Fus} {ε : Fus.BoundarySpace →ₗ[ℂ] ℂ}
variable {hε : ∀ i k : Fin d, ε (Fus.letter i k) = if i = k then 1 else 0}

instance instRing : Ring (Fus.BoundaryPreBialgebra ε hε) :=
  inferInstanceAs (Ring Fus.BoundarySpace)
instance instAlgebra : Algebra ℂ (Fus.BoundaryPreBialgebra ε hε) :=
  inferInstanceAs (Algebra ℂ Fus.BoundarySpace)
instance instFiniteDimensional : FiniteDimensional ℂ (Fus.BoundaryPreBialgebra ε hε) :=
  inferInstanceAs (FiniteDimensional ℂ Fus.BoundarySpace)
instance instPreBialgebra : PreBialgebra ℂ (Fus.BoundaryPreBialgebra ε hε) :=
  Fus.toPreBialgebra ε hε

/-- Algebra isomorphism identifying `Fus.BoundaryPreBialgebra ε hε` with `Fus.BoundarySpace`. -/
def toBoundarySpaceAlgEquiv : Fus.BoundaryPreBialgebra ε hε ≃ₐ[ℂ] Fus.BoundarySpace :=
  AlgEquiv.refl

/-- A letter of `Fus` viewed in `Fus.BoundaryPreBialgebra ε hε`. -/
def letter (i k : Fin d) : Fus.BoundaryPreBialgebra ε hε :=
  (toBoundarySpaceAlgEquiv (ε := ε) (hε := hε)).symm (Fus.letter i k)

@[simp] theorem toBoundarySpaceAlgEquiv_letter (i k : Fin d) :
    toBoundarySpaceAlgEquiv (letter (ε := ε) (hε := hε) i k) = Fus.letter i k := rfl

theorem span_letter_eq_top :
    Submodule.span ℂ
      (Set.range fun ik : Fin d × Fin d ↦ letter (ε := ε) (hε := hε) ik.1 ik.2) = ⊤ :=
  Fus.span_letter_eq_top

theorem comul_letter (i k : Fin d) :
    Coalgebra.comul (R := ℂ) (letter (ε := ε) (hε := hε) i k) =
      ∑ j : Fin d, letter (ε := ε) (hε := hε) i j ⊗ₜ[ℂ] letter (ε := ε) (hε := hε) j k :=
  Fus.comul_letter i k

theorem counit_letter (i k : Fin d) :
    Coalgebra.counit (R := ℂ) (letter (ε := ε) (hε := hε) i k) = if i = k then 1 else 0 :=
  hε i k

end BoundaryPreBialgebra

/-- A conjugate-linear multiplicative map swapping letter indices automatically satisfies
involutivity and comultiplication reversal because `Fus.letter` spans.
Source: arXiv:2204.05940v1, Section 4 and Definition 5.8. -/
def boundaryStarOfLetter (ε : Fus.BoundarySpace →ₗ[ℂ] ℂ)
    (hε : ∀ i k : Fin d, ε (Fus.letter i k) = if i = k then 1 else 0)
    (κ : Fus.BoundarySpace →ₛₗ[starRingEnd ℂ] Fus.BoundarySpace)
    (hκ_mul : ∀ X Y : Fus.BoundarySpace, κ (X * Y) = κ X * κ Y)
    (hκ_letter : ∀ i k : Fin d, κ (Fus.letter i k) = Fus.letter k i) :
    PreBialgebraBoundaryStar (Fus.BoundaryPreBialgebra ε hε) :=
  let eB := BoundaryPreBialgebra.toBoundarySpaceAlgEquiv (Fus := Fus) (ε := ε) (hε := hε)
  let κ' : Fus.BoundaryPreBialgebra ε hε →ₛₗ[starRingEnd ℂ] Fus.BoundaryPreBialgebra ε hε :=
    { toFun := fun X ↦ eB.symm (κ (eB X))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hκ'_letter : ∀ i k : Fin d,
      κ' (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i := fun i k ↦ by
    change eB.symm (κ (Fus.letter i k)) = eB.symm (Fus.letter k i)
    rw [hκ_letter i k]
  have hinv : Function.Involutive κ' := fun X ↦
    LinearMap.congr_fun
      (LinearMap.ext_on_range BoundaryPreBialgebra.span_letter_eq_top fun ⟨i, k⟩ ↦ by
        simp [hκ'_letter] : κ'.comp κ' = LinearMap.id) X
  let e : Fus.BoundaryPreBialgebra ε hε ≃ₛₗ[starRingEnd ℂ] Fus.BoundaryPreBialgebra ε hε :=
    { __ := κ', invFun := κ', left_inv := hinv, right_inv := hinv }
  { equiv := e
    involutive := hinv
    map_mul := fun X Y ↦ by
      change eB.symm (κ (eB (X * Y))) = eB.symm (κ (eB X)) * eB.symm (κ (eB Y))
      rw [map_mul eB, hκ_mul, ← map_mul eB.symm]
    comul_map := fun X ↦ by
      have hX : X ∈ Submodule.span ℂ
          (Set.range fun ik : Fin d × Fin d ↦
            BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) ik.1 ik.2) := by
        rw [BoundaryPreBialgebra.span_letter_eq_top]; trivial
      induction hX using Submodule.span_induction with
      | mem _ hY =>
        obtain ⟨⟨i, k⟩, rfl⟩ := hY
        change Coalgebra.comul (R := ℂ) (κ' (BoundaryPreBialgebra.letter i k)) =
          TensorProduct.comm ℂ (Fus.BoundaryPreBialgebra ε hε) (Fus.BoundaryPreBialgebra ε hε)
            (TensorProduct.congr e e (Coalgebra.comul (R := ℂ) (BoundaryPreBialgebra.letter i k)))
        rw [hκ'_letter, BoundaryPreBialgebra.comul_letter, BoundaryPreBialgebra.comul_letter,
          map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [TensorProduct.congr_tmul, TensorProduct.comm_tmul]
        change BoundaryPreBialgebra.letter k j ⊗ₜ[ℂ] BoundaryPreBialgebra.letter j i =
          κ' (BoundaryPreBialgebra.letter j k) ⊗ₜ[ℂ] κ' (BoundaryPreBialgebra.letter i j)
        rw [hκ'_letter, hκ'_letter]
      | zero => simp
      | add _ _ _ _ hY hZ => simp only [map_add, hY, hZ]
      | smul _ _ _ hY => simp only [map_smulₛₗ, RingHom.id_apply, hY] }

private def boundaryGaugeSemilinear (dual : Fin r → Fin r)
    (G : ∀ c : Fin r, Matrix (Fin (Fus.bondDim c)) (Fin (Fus.bondDim (dual c))) ℂ)
    (H : ∀ c : Fin r, Matrix (Fin (Fus.bondDim (dual c))) (Fin (Fus.bondDim c)) ℂ) :
    Fus.BoundarySpace →ₛₗ[starRingEnd ℂ] Fus.BoundarySpace where
  toFun X c :=
    (G c).map (starRingEnd ℂ) * (X (dual c)).map (starRingEnd ℂ) * (H c).map (starRingEnd ℂ)
  map_add' _ _ := by funext c; simp [Matrix.map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by
    funext c; ext α β
    simp only [Pi.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
      smul_eq_mul, map_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem boundaryGaugeSemilinear_letter (dual : Fin r → Fin r)
    (G : ∀ c : Fin r, Matrix (Fin (Fus.bondDim c)) (Fin (Fus.bondDim (dual c))) ℂ)
    (H : ∀ c : Fin r, Matrix (Fin (Fus.bondDim (dual c))) (Fin (Fus.bondDim c)) ℂ)
    (hAdj : ∀ c i k,
      physicalAdjointTensor (Fus.tensor c) (i, k) = G c * Fus.tensor (dual c) (i, k) * H c)
    (i k : Fin d) :
    Fus.boundaryGaugeSemilinear dual G H (Fus.letter i k) = Fus.letter k i := by
  funext c
  change (G c).map (starRingEnd ℂ) * (Fus.tensor (dual c) (i, k)).map (starRingEnd ℂ) *
      (H c).map (starRingEnd ℂ) = Fus.tensor c (k, i)
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← hAdj c i k]
  ext α β; simp [physicalAdjointTensor_apply]

/-- Construct the boundary star involution from invertible blockwise physical-adjoint bond
similarities `physicalAdjointTensor (Fus.tensor c) (i, k) = G c * Fus.tensor (dual c) (i, k) * H c`.
Involutivity of `dual` is not needed as a separate hypothesis because `Fus.letter` spans. -/
def boundaryStarOfGauge (ε : Fus.BoundarySpace →ₗ[ℂ] ℂ)
    (hε : ∀ i k : Fin d, ε (Fus.letter i k) = if i = k then 1 else 0)
    (dual : Fin r → Fin r)
    (G : ∀ c : Fin r, Matrix (Fin (Fus.bondDim c)) (Fin (Fus.bondDim (dual c))) ℂ)
    (H : ∀ c : Fin r, Matrix (Fin (Fus.bondDim (dual c))) (Fin (Fus.bondDim c)) ℂ)
    (hHG : ∀ c, H c * G c = 1)
    (hAdj : ∀ c i k,
      physicalAdjointTensor (Fus.tensor c) (i, k) = G c * Fus.tensor (dual c) (i, k) * H c) :
    PreBialgebraBoundaryStar (Fus.BoundaryPreBialgebra ε hε) :=
  Fus.boundaryStarOfLetter ε hε (Fus.boundaryGaugeSemilinear dual G H)
    (fun X Y ↦ by
      funext c
      change (G c).map (starRingEnd ℂ) * (X (dual c) * Y (dual c)).map (starRingEnd ℂ) *
          (H c).map (starRingEnd ℂ) =
        ((G c).map (starRingEnd ℂ) * (X (dual c)).map (starRingEnd ℂ) *
          (H c).map (starRingEnd ℂ)) *
        ((G c).map (starRingEnd ℂ) * (Y (dual c)).map (starRingEnd ℂ) *
          (H c).map (starRingEnd ℂ))
      have hHG' : (H c).map (starRingEnd ℂ) * (G c).map (starRingEnd ℂ) = 1 := by
        rw [← Matrix.map_mul, hHG c, Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)]
      rw [Matrix.map_mul]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((H c).map (starRingEnd ℂ)), hHG', Matrix.one_mul])
    (Fus.boundaryGaugeSemilinear_letter dual G H hAdj)

/-- `boundaryStarOfGauge` swaps tagged physical letters. -/
theorem boundaryStarOfGauge_letter (ε : Fus.BoundarySpace →ₗ[ℂ] ℂ)
    (hε : ∀ i k : Fin d, ε (Fus.letter i k) = if i = k then 1 else 0)
    (dual : Fin r → Fin r)
    (G : ∀ c : Fin r, Matrix (Fin (Fus.bondDim c)) (Fin (Fus.bondDim (dual c))) ℂ)
    (H : ∀ c : Fin r, Matrix (Fin (Fus.bondDim (dual c))) (Fin (Fus.bondDim c)) ℂ)
    (hHG : ∀ c, H c * G c = 1)
    (hAdj : ∀ c i k,
      physicalAdjointTensor (Fus.tensor c) (i, k) = G c * Fus.tensor (dual c) (i, k) * H c)
    (i k : Fin d) :
    (Fus.boundaryStarOfGauge ε hε dual G H hHG hAdj).equiv
      (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i :=
  Fus.boundaryGaugeSemilinear_letter dual G H hAdj i k

section DualRepresentation

variable {ε : Fus.BoundarySpace →ₗ[ℂ] ℂ}
variable {hε : ∀ i k : Fin d, ε (Fus.letter i k) = if i = k then 1 else 0}
variable (σ : PreBialgebraBoundaryStar (Fus.BoundaryPreBialgebra ε hε))

/-- Physical representation of the fusion dual algebra: `f ↦ (i, k ↦ f (letter i k))`.
Source: arXiv:2204.05940v1, Section 4, lines 1419--1421 and 2003--2006. -/
def dualPhysAlgHom : PreBialgebraDual σ →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  AlgHom.ofLinearMap
    { toFun := fun f ↦ Matrix.of fun i k ↦ f.toConv (BoundaryPreBialgebra.letter i k)
      map_add' := fun _ _ ↦ by ext i k; simp
      map_smul' := fun _ _ ↦ by ext i k; simp }
    (by
      ext i k
      change Coalgebra.counit (R := ℂ) (BoundaryPreBialgebra.letter (ε := ε) (hε := hε) i k) =
        (1 : Matrix (Fin d) (Fin d) ℂ) i k
      rw [BoundaryPreBialgebra.counit_letter, Matrix.one_apply])
    (fun f g ↦ by
      ext i k
      change LinearMap.mul' ℂ ℂ
        (TensorProduct.map f.toConv.ofConv g.toConv.ofConv
          (Coalgebra.comul (R := ℂ) (BoundaryPreBialgebra.letter (ε := ε) (hε := hε) i k))) =
        ∑ j : Fin d,
          f.toConv (BoundaryPreBialgebra.letter i j) * g.toConv (BoundaryPreBialgebra.letter j k)
      rw [BoundaryPreBialgebra.comul_letter, map_sum, map_sum]; simp)

@[simp] theorem dualPhysAlgHom_apply (f : PreBialgebraDual σ) (i k : Fin d) :
    Fus.dualPhysAlgHom σ f i k = f.toConv (BoundaryPreBialgebra.letter i k) := rfl

/-- The physical representation is faithful because the letters span. -/
theorem dualPhysAlgHom_injective : Function.Injective (Fus.dualPhysAlgHom σ) :=
  fun _ _ hfg ↦ PreBialgebraDual.ext <| LinearMap.congr_fun <|
    LinearMap.ext_on_range BoundaryPreBialgebra.span_letter_eq_top fun ⟨i, k⟩ ↦
      congrFun (congrFun hfg i) k

/-- If `σ` swaps tagged letter indices, `dualPhysAlgHom` is a star homomorphism. -/
theorem dualPhysAlgHom_star
    (hσ : ∀ i k : Fin d,
      σ.equiv (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i)
    (f : PreBialgebraDual σ) :
    Fus.dualPhysAlgHom σ (star f) = (Fus.dualPhysAlgHom σ f)ᴴ := by
  ext i k
  rw [dualPhysAlgHom_apply, PreBialgebraDual.star_apply, hσ i k, Matrix.conjTranspose_apply,
    dualPhysAlgHom_apply]

/-- Block-diagonal algebra embedding of `Fus.BoundarySpace` into `D × D` matrices along `e`. -/
def boundaryBlockAlgHom {D : ℕ} (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D) :
    Fus.BoundarySpace →ₐ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ e).toAlgHom.comp
    { toRingHom := Matrix.blockDiagonal'RingHom (fun c ↦ Fin (Fus.bondDim c)) ℂ
      commutes' := fun z ↦ by
        change Matrix.blockDiagonal' (algebraMap ℂ Fus.BoundarySpace z) = _
        simp [Algebra.algebraMap_eq_smul_one, Matrix.blockDiagonal'_smul] }

/-- Faithful dual representation on `Fin D` along any bond equivalence `e`.
Source: arXiv:2204.05940v1, Proposition 5.4. -/
def dualVirtAlgHomOfEquiv {D : ℕ} (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D) :
    WithConv (PreBialgebraDual σ →ₗ[ℂ] ℂ) →ₐ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
  ((Fus.boundaryBlockAlgHom e).comp BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.toAlgHom).comp
    (PreBialgebraDual.evalAlgEquiv σ).symm.toAlgHom

theorem dualVirtAlgHomOfEquiv_injective {D : ℕ}
    (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D) :
    Function.Injective (Fus.dualVirtAlgHomOfEquiv σ e) :=
  (Matrix.reindexAlgEquiv ℂ ℂ e).injective.comp
    (Matrix.blockDiagonal'_injective.comp (PreBialgebraDual.evalAlgEquiv σ).symm.injective)

/-- Evaluating `dualVirtAlgHomOfEquiv` on physical coefficients recovers the reindexed block
diagonal of `Fus.tensor`. -/
theorem ofDualRepresentation_dualPhysAlgHom_dualVirtAlgHomOfEquiv {D : ℕ}
    (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D) :
    ofDualRepresentation (Fus.dualPhysAlgHom σ).toLinearMap (Fus.dualVirtAlgHomOfEquiv σ e) =
      fun ik ↦ Matrix.reindex e e (Matrix.blockDiagonal' fun c ↦ Fus.tensor c ik) := by
  funext ⟨i, k⟩
  have hdc :
      dualCoefficient (Fus.dualPhysAlgHom σ).toLinearMap i k =
        PreBialgebraDual.evalAlgEquiv σ (BoundaryPreBialgebra.letter i k) :=
    WithConv.ext <| LinearMap.ext fun _ ↦ rfl
  change Fus.boundaryBlockAlgHom e
    (BoundaryPreBialgebra.toBoundarySpaceAlgEquiv
      ((PreBialgebraDual.evalAlgEquiv σ).symm
        (dualCoefficient (Fus.dualPhysAlgHom σ).toLinearMap i k))) = _
  rw [hdc, (PreBialgebraDual.evalAlgEquiv σ).symm_apply_apply]
  rfl

/-- Standard flattened dual representation on `Fin (∑ c, Fus.bondDim c)`. -/
def dualVirtAlgHom :
    WithConv (PreBialgebraDual σ →ₗ[ℂ] ℂ) →ₐ[ℂ]
      Matrix (Fin (∑ c, Fus.bondDim c)) (Fin (∑ c, Fus.bondDim c)) ℂ :=
  Fus.dualVirtAlgHomOfEquiv σ finSigmaFinEquiv

/-- The flattened dual representation recovers `MPTensor.toTensorFromBlocks (fun _ ↦ 1) Fus.tensor`,
equivalently `MPOTensor.blockSum Fus.tensor`. -/
theorem ofDualRepresentation_dualPhysAlgHom_dualVirtAlgHom :
    ofDualRepresentation (Fus.dualPhysAlgHom σ).toLinearMap (Fus.dualVirtAlgHom σ) =
      MPTensor.toTensorFromBlocks (fun _ ↦ 1) Fus.tensor := by
  rw [dualVirtAlgHom, ofDualRepresentation_dualPhysAlgHom_dualVirtAlgHomOfEquiv,
    ← blockSum_eq_toTensorFromBlocks]
  rfl

/-- Assemble a `WeakHopfRepresentation` on `PreBialgebraDual σ` along `e` from `(Ω, T)` with
`∑ Ω_(1) T(Ω_(2)) = 1`. Source: arXiv:2203.12563v3, Appendix B, lines 2463--2466. -/
def toWeakHopfRepresentationOfEquiv {D : ℕ}
    (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D)
    (hσ : ∀ i k : Fin d,
      σ.equiv (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i)
    (Ω : PreBialgebraDual σ) (T : PreBialgebraDual σ →ₗ[ℂ] PreBialgebraDual σ)
    (hInt : LinearMap.mul' ℂ (PreBialgebraDual σ)
      (TensorProduct.map LinearMap.id T (Coalgebra.comul Ω)) = 1) :
    WeakHopfRepresentation (PreBialgebraDual σ) d D where
  phys := (Fus.dualPhysAlgHom σ).toLinearMap
  phys_mul := map_mul (Fus.dualPhysAlgHom σ)
  phys_one := map_one (Fus.dualPhysAlgHom σ)
  phys_star := Fus.dualPhysAlgHom_star σ hσ
  virt := Fus.dualVirtAlgHomOfEquiv σ e
  virt_injective := Fus.dualVirtAlgHomOfEquiv_injective σ e
  comul_mul := PreBialgebraDual.comul_mul σ
  comul_star := PreBialgebraDual.comul_star σ
  pullThrough := T
  integral := Ω
  mul'_map_comul_integral := PreBialgebraDual.mul'_map_comul_eq_of_mul'_map_eq σ Ω T hInt

/-- Assemble a `WeakHopfRepresentation` from a boundary functional `Ω` and endomorphism `S`
satisfying `Ω (∑ j, T^{ij} S(T^{jk})) = δ_{ik}`. -/
def toWeakHopfRepresentationOfBoundaryIntegral {D : ℕ}
    (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D)
    (hσ : ∀ i k : Fin d,
      σ.equiv (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i)
    (Ω : Fus.BoundaryPreBialgebra ε hε →ₗ[ℂ] ℂ)
    (S : Fus.BoundaryPreBialgebra ε hε →ₗ[ℂ] Fus.BoundaryPreBialgebra ε hε)
    (hΩ : ∀ i k : Fin d,
      Ω (∑ j : Fin d,
        BoundaryPreBialgebra.letter (ε := ε) (hε := hε) i j *
          S (BoundaryPreBialgebra.letter j k)) = if i = k then 1 else 0) :
    WeakHopfRepresentation (PreBialgebraDual σ) d D :=
  Fus.toWeakHopfRepresentationOfEquiv σ e hσ ⟨WithConv.toConv Ω⟩
    (PreBialgebraDual.dualMapOfEnd σ S) <|
    PreBialgebraDual.ext <| LinearMap.congr_fun <|
      LinearMap.ext_on_range BoundaryPreBialgebra.span_letter_eq_top fun ⟨i, k⟩ ↦ by
        change (LinearMap.mul' ℂ (PreBialgebraDual σ)
          (TensorProduct.map LinearMap.id (PreBialgebraDual.dualMapOfEnd σ S)
            (Coalgebra.comul (⟨WithConv.toConv Ω⟩ : PreBialgebraDual σ)))).toConv
              (BoundaryPreBialgebra.letter i k) =
          Coalgebra.counit (R := ℂ) (BoundaryPreBialgebra.letter (ε := ε) (hε := hε) i k)
        rw [PreBialgebraDual.mul'_map_dualMapOfEnd_apply, BoundaryPreBialgebra.counit_letter,
          BoundaryPreBialgebra.comul_letter, map_sum, map_sum]
        simpa only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply] using hΩ i k

/-- The `ℂ`-linear boundary map `X ↦ (σ X)ᴴ`. -/
def boundaryAntipodeLike :
    Fus.BoundaryPreBialgebra ε hε →ₗ[ℂ] Fus.BoundaryPreBialgebra ε hε where
  toFun X := BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦
    (BoundaryPreBialgebra.toBoundarySpaceAlgEquiv (σ.equiv X) c)ᴴ
  map_add' _ _ := BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun _ ↦ by
    simp only [map_add, AlgEquiv.apply_symm_apply, Pi.add_apply, Matrix.conjTranspose_add]
  map_smul' _ _ := BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun _ ↦ by
    simp only [map_smulₛₗ, AlgEquiv.apply_symm_apply, Pi.smul_apply,
      Matrix.conjTranspose_smul, RingHom.id_apply, starRingEnd_apply, star_star]

@[simp]
theorem boundaryAntipodeLike_apply (X : Fus.BoundaryPreBialgebra ε hε) (c : Fin r) :
    BoundaryPreBialgebra.toBoundarySpaceAlgEquiv (Fus.boundaryAntipodeLike σ X) c =
      (BoundaryPreBialgebra.toBoundarySpaceAlgEquiv (σ.equiv X) c)ᴴ := rfl

/-- Assemble a `WeakHopfRepresentation` using the unit-block trace integral `Ω(X) = tr(X e₀)`
and `S(X) = (σ X)ᴴ`, whenever block `e₀` satisfies
`tr (∑ j, T_{e₀}^{ij} (T_{e₀}^{kj})ᴴ) = δ_{ik}`. -/
def toWeakHopfRepresentationOfUnitBlock {D : ℕ}
    (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D)
    (hσ : ∀ i k : Fin d,
      σ.equiv (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i)
    (e₀ : Fin r)
    (hRow : ∀ i k : Fin d,
      (∑ j : Fin d, Fus.tensor e₀ (i, j) * (Fus.tensor e₀ (k, j))ᴴ).trace =
        if i = k then 1 else 0) :
    WeakHopfRepresentation (PreBialgebraDual σ) d D :=
  let Ω : Fus.BoundaryPreBialgebra ε hε →ₗ[ℂ] ℂ :=
    { toFun := fun X ↦ (BoundaryPreBialgebra.toBoundarySpaceAlgEquiv X e₀).trace
      map_add' := fun _ _ ↦ by simp [Matrix.trace_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.trace_smul] }
  Fus.toWeakHopfRepresentationOfBoundaryIntegral σ e hσ Ω (Fus.boundaryAntipodeLike σ)
    fun i k ↦ by
      have hsum :
          BoundaryPreBialgebra.toBoundarySpaceAlgEquiv
              (∑ j : Fin d, BoundaryPreBialgebra.letter (ε := ε) (hε := hε) i j *
                Fus.boundaryAntipodeLike σ (BoundaryPreBialgebra.letter j k)) e₀ =
            ∑ j : Fin d, Fus.tensor e₀ (i, j) * (Fus.tensor e₀ (k, j))ᴴ := by
        rw [map_sum]
        simp only [Finset.sum_apply, map_mul, Pi.mul_apply,
          BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter, boundaryAntipodeLike_apply,
          hσ, letter]
      change (BoundaryPreBialgebra.toBoundarySpaceAlgEquiv
        (∑ j : Fin d, BoundaryPreBialgebra.letter (ε := ε) (hε := hε) i j *
          Fus.boundaryAntipodeLike σ (BoundaryPreBialgebra.letter j k)) e₀).trace = _
      rw [hsum]
      exact hRow i k

/-- The tensor of `toWeakHopfRepresentationOfUnitBlock` is the `e`-reindexed block diagonal of
`Fus.tensor`. -/
theorem toWeakHopfRepresentationOfUnitBlock_tensor {D : ℕ}
    (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D)
    (hσ : ∀ i k : Fin d,
      σ.equiv (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i)
    (e₀ : Fin r)
    (hRow : ∀ i k : Fin d,
      (∑ j : Fin d, Fus.tensor e₀ (i, j) * (Fus.tensor e₀ (k, j))ᴴ).trace =
        if i = k then 1 else 0) :
    (Fus.toWeakHopfRepresentationOfUnitBlock σ e hσ e₀ hRow).tensor =
      fun ik ↦ Matrix.reindex e e (Matrix.blockDiagonal' fun c ↦ Fus.tensor c ik) :=
  Fus.ofDualRepresentation_dualPhysAlgHom_dualVirtAlgHomOfEquiv σ e

/-- Standard flattened `WeakHopfRepresentation` on `Fin (∑ c, Fus.bondDim c)` from a
row-orthonormal unit block `e₀`, with operator tensor equal to
`MPTensor.toTensorFromBlocks (fun _ ↦ 1) Fus.tensor`. -/
def toWeakHopfRepresentation
    (hσ : ∀ i k : Fin d,
      σ.equiv (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i)
    (e₀ : Fin r)
    (hRow : ∀ i k : Fin d,
      (∑ j : Fin d, Fus.tensor e₀ (i, j) * (Fus.tensor e₀ (k, j))ᴴ).trace =
        if i = k then 1 else 0) :
    WeakHopfRepresentation (PreBialgebraDual σ) d (∑ c, Fus.bondDim c) :=
  Fus.toWeakHopfRepresentationOfUnitBlock σ finSigmaFinEquiv hσ e₀ hRow

/-- The tensor of `toWeakHopfRepresentation` equals
`MPTensor.toTensorFromBlocks (fun _ ↦ 1) Fus.tensor`. -/
theorem toWeakHopfRepresentation_tensor
    (hσ : ∀ i k : Fin d,
      σ.equiv (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i)
    (e₀ : Fin r)
    (hRow : ∀ i k : Fin d,
      (∑ j : Fin d, Fus.tensor e₀ (i, j) * (Fus.tensor e₀ (k, j))ᴴ).trace =
        if i = k then 1 else 0) :
    (Fus.toWeakHopfRepresentation σ hσ e₀ hRow).tensor =
      MPTensor.toTensorFromBlocks (fun _ ↦ 1) Fus.tensor :=
  Fus.ofDualRepresentation_dualPhysAlgHom_dualVirtAlgHom σ

end DualRepresentation

end CompleteZipperFusionFamily

end MPOTensor
