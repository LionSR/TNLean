/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.Star.TensorProduct
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.TensorProduct.Finite
public import TNLean.MPS.Operator.Boundary.BlockBoundarySelector
public import TNLean.MPS.Operator.Boundary.WeakHopfRepresentation
public import TNLean.MPS.Operator.Fusion.CompleteZipperFusionCoassoc
public import TNLean.MPS.Operator.Product.PhysicalAdjoint

/-!
# Dual weak-Hopf representation of a fusion pre-bialgebra

Given a finite-dimensional complex pre-bialgebra `B` (`PreBialgebra ℂ B`,
arXiv:2204.05940, Definition 4.1) equipped with a conjugate-linear multiplicative
involution `σ : B ≃ₛₗ[starRingEnd ℂ] B` reversing the comultiplication order,
`PreBialgebraDual σ` (carried by `WithConv (B →ₗ[ℂ] ℂ)`) inherits:

* the convolution algebra from `Coalgebra ℂ B` and dual coalgebra from multiplication and unit on
  `B`, forming a `PreBialgebra ℂ (PreBialgebraDual σ)`;
* a `StarRing` and `StarModule ℂ` structure `(star f) x = star (f (σ x))` with
  `comul (star f) = star (comul f)`;
* double-duality isomorphism `B ≃ₐ[ℂ] WithConv (PreBialgebraDual σ →ₗ[ℂ] ℂ)`.

For a `CompleteZipperFusionFamily` on an arbitrary finite alphabet `α` with a generalized word
counit `ε` (`∑ w, ε (letter u w) • letter w v = letter u v` and right analogue), tagging the
boundary space as `Fus.WordBoundaryPreBialgebra ε hε_l hε_r` makes `Fus.toPreBialgebraOfWordCounit`
a canonical instance and builds the unblocked length-1 `WeakHopfRepresentation` for any family `T`
satisfying the length-1 coproduct, counit, and star identities. Specializing to `α = Fin d` with
`ε (Fus.letter i k) = δ_{ik}` yields `Fus.BoundaryPreBialgebra ε hε` and the one-site weak-Hopf
constructions realizing `MPTensor.toTensorFromBlocks (fun _ ↦ 1) Fus.tensor`.

## References

* Molnár et al., arXiv:2204.05940v1, Definitions 3.1, 4.1, and 5.8; Section 4;
  Proposition 5.4; Section 6.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 and Appendix B,
  lines 2463--2466.
-/

@[expose] public section

open scoped Matrix BigOperators TensorProduct
open WithConv

noncomputable section

namespace MPOTensor

/-! ### Dual pre-bialgebra with star involution -/

/-- A conjugate-linear multiplicative involution on a complex pre-bialgebra `B` reversing the
comultiplication order. Source: arXiv:2204.05940v1, Section 4 and Definition 5.8. -/
structure PreBialgebraBoundaryStar (B : Type*) [Ring B] [Algebra ℂ B] [PreBialgebra ℂ B] where
  /-- The conjugate-linear involution on `B`. -/
  equiv : B ≃ₛₗ[starRingEnd ℂ] B
  /-- Involutivity of the map. -/
  involutive : Function.Involutive equiv
  /-- Multiplicativity of the boundary involution. -/
  map_mul : ∀ x y : B, equiv (x * y) = equiv x * equiv y
  /-- Reversal of the comultiplication order. -/
  comul_map : ∀ x : B, Coalgebra.comul (R := ℂ) (equiv x) =
    TensorProduct.comm ℂ B B (TensorProduct.congr equiv equiv (Coalgebra.comul (R := ℂ) x))

/-- Type synonym for the dual of a complex pre-bialgebra `B` equipped with a boundary star `σ`,
avoiding a `Star` diamond with `Matrix.conjTranspose` on `WithConv (B →ₗ[ℂ] ℂ)`. -/
structure PreBialgebraDual {B : Type*} [Ring B] [Algebra ℂ B] [PreBialgebra ℂ B]
    (σ : PreBialgebraBoundaryStar B) where
  /-- The underlying convolution-algebra element. -/
  toConv : WithConv (B →ₗ[ℂ] ℂ)

namespace PreBialgebraDual

section Basic

variable {B : Type*} [Ring B] [Algebra ℂ B] [PreBialgebra ℂ B] {σ : PreBialgebraBoundaryStar B}

@[ext]
theorem ext {f g : PreBialgebraDual σ} (h : ∀ x : B, f.toConv x = g.toConv x) : f = g := by
  cases f; cases g; exact congrArg mk (WithConv.ext (LinearMap.ext h))

instance instRing : Ring (PreBialgebraDual σ) :=
  (Equiv.mk toConv mk (fun _ ↦ rfl) (fun _ ↦ rfl)).ring

/-- Ring equivalence with the convolution ring `WithConv (B →ₗ[ℂ] ℂ)`. -/
def ringEquiv (σ : PreBialgebraBoundaryStar B) : PreBialgebraDual σ ≃+* WithConv (B →ₗ[ℂ] ℂ) where
  toFun := toConv; invFun := mk
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

instance instModule : Module ℂ (PreBialgebraDual σ) := (ringEquiv σ).toAddEquiv.module ℂ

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
      simpa only [toConv_mul, toConv_smul] using
        congrArg (fun h : WithConv (B →ₗ[ℂ] ℂ) ↦ h x) (smul_mul_assoc r f.toConv g.toConv))
    (fun r f g ↦ ext fun x ↦ by
      simpa only [toConv_mul, toConv_smul] using
        congrArg (fun h : WithConv (B →ₗ[ℂ] ℂ) ↦ h x) (mul_smul_comm r f.toConv g.toConv))

/-- Linear equivalence identifying `PreBialgebraDual σ` with `Module.Dual ℂ B`. -/
def dualEquiv (σ : PreBialgebraBoundaryStar B) : PreBialgebraDual σ ≃ₗ[ℂ] Module.Dual ℂ B where
  toFun f := f.toConv.ofConv; invFun f := ⟨WithConv.toConv f⟩
  left_inv _ := rfl; right_inv _ := rfl; map_smul' _ _ := rfl
  map_add' f g := by
    change (f + g).toConv.ofConv = f.toConv.ofConv + g.toConv.ofConv; rw [toConv_add]; rfl

@[simp] theorem dualEquiv_apply (f : PreBialgebraDual σ) (x : B) :
    dualEquiv σ f x = f.toConv x := rfl

instance instFiniteDimensional [FiniteDimensional ℂ B] :
    FiniteDimensional ℂ (PreBialgebraDual σ) := Module.Finite.equiv (dualEquiv σ).symm

/-- The star involution `(star f) x = star (f (σ x))` induced by `σ`. -/
instance instStar : Star (PreBialgebraDual σ) where
  star f := ⟨WithConv.toConv
    { toFun := fun x ↦ star (f.toConv (σ.equiv x)), map_add' := fun _ _ ↦ by simp
      map_smul' := fun z x ↦ by
        change star (f.toConv.ofConv (σ.equiv (z • x))) = z * star (f.toConv.ofConv (σ.equiv x))
        rw [map_smulₛₗ, map_smul, smul_eq_mul, star_mul', starRingEnd_apply, star_star, mul_comm] }⟩

@[simp] theorem star_apply (f : PreBialgebraDual σ) (x : B) :
    (star f).toConv x = star (f.toConv (σ.equiv x)) := rfl

private theorem mul'_map_comm_congr (f g : PreBialgebraDual σ) (t : B ⊗[ℂ] B) :
    star (LinearMap.mul' ℂ ℂ (TensorProduct.map f.toConv.ofConv g.toConv.ofConv
        (TensorProduct.comm ℂ B B (TensorProduct.congr σ.equiv σ.equiv t)))) =
      LinearMap.mul' ℂ ℂ (TensorProduct.map (star g).toConv.ofConv (star f).toConv.ofConv t) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, star_add, h₁, h₂]
  | tmul a b =>
    simp only [TensorProduct.congr_tmul, TensorProduct.comm_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, star_mul', star_apply, mul_comm]

instance instStarRing : StarRing (PreBialgebraDual σ) where
  star_involutive f := ext fun x ↦ by simp [σ.involutive x]
  star_add f g := ext fun x ↦ by simp [toConv_add]
  star_mul f g := ext fun x ↦ by
    rw [star_apply, toConv_mul, toConv_mul]
    change star (LinearMap.mul' ℂ ℂ (TensorProduct.map f.toConv.ofConv g.toConv.ofConv
      (Coalgebra.comul (σ.equiv x)))) = LinearMap.mul' ℂ ℂ (TensorProduct.map
        (star g).toConv.ofConv (star f).toConv.ofConv (Coalgebra.comul x))
    rw [σ.comul_map x, mul'_map_comm_congr]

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

@[simp] theorem pairTensorEquiv_tmul (f g : PreBialgebraDual σ) (x y : B) :
    pairTensorEquiv σ (f ⊗ₜ[ℂ] g) (x ⊗ₜ[ℂ] y) = f.toConv x * g.toConv y := by
  simp [pairTensorEquiv, mul_comm]

theorem pairTensorEquiv_injective_ext {p q : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ}
    (h : ∀ x y : B, pairTensorEquiv σ p (x ⊗ₜ[ℂ] y) = pairTensorEquiv σ q (x ⊗ₜ[ℂ] y)) : p = q :=
  (pairTensorEquiv σ).injective (TensorProduct.ext' h)

/-- The comultiplication on the dual, the transpose of the multiplication. -/
def dualComulAux : PreBialgebraDual σ →ₗ[ℂ] PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ :=
  (pairTensorEquiv σ).symm.toLinearMap ∘ₗ (LinearMap.mul' ℂ B).dualMap ∘ₗ (dualEquiv σ).toLinearMap

/-- The counit of the dual, evaluation at the unit. -/
def dualCounitAux : PreBialgebraDual σ →ₗ[ℂ] ℂ :=
  Module.Dual.eval ℂ B 1 ∘ₗ (dualEquiv σ).toLinearMap

private theorem pairTensorEquiv_dualComulAux (f : PreBialgebraDual σ) (x y : B) :
    pairTensorEquiv σ (dualComulAux σ f) (x ⊗ₜ[ℂ] y) = f.toConv (x * y) := by simp [dualComulAux]

private theorem triple_dualDistrib_injective :
    Function.Injective (TensorProduct.dualDistrib ℂ B (B ⊗[ℂ] B) ∘ₗ
      TensorProduct.map (dualEquiv σ).toLinearMap (pairTensorEquiv σ).toLinearMap) := by
  have heq : TensorProduct.dualDistrib ℂ B (B ⊗[ℂ] B) ∘ₗ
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
  comul := dualComulAux σ; counit := dualCounitAux σ
  coassoc := by
    have hr (p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) (x y z : B) :
        TensorProduct.dualDistrib ℂ (B ⊗[ℂ] B) B (TensorProduct.map (pairTensorEquiv σ).toLinearMap
          (dualEquiv σ).toLinearMap ((dualComulAux σ).rTensor _ p)) ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) =
          pairTensorEquiv σ p ((x * y) ⊗ₜ[ℂ] z) :=
      TensorProduct.inductionOn p (fun _ _ ↦ by simp [pairTensorEquiv_dualComulAux])
        (fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂])
    have hl (p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) (x y z : B) :
        TensorProduct.dualDistrib ℂ B (B ⊗[ℂ] B) (TensorProduct.map (dualEquiv σ).toLinearMap
          (pairTensorEquiv σ).toLinearMap ((dualComulAux σ).lTensor _ p)) (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) =
          pairTensorEquiv σ p (x ⊗ₜ[ℂ] (y * z)) :=
      TensorProduct.inductionOn p (fun _ _ ↦ by simp [pairTensorEquiv_dualComulAux])
        (fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂])
    have ha (t : (PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) ⊗[ℂ] PreBialgebraDual σ)
        (x y z : B) :
        TensorProduct.dualDistrib ℂ B (B ⊗[ℂ] B) (TensorProduct.map (dualEquiv σ).toLinearMap
          (pairTensorEquiv σ).toLinearMap (TensorProduct.assoc ℂ _ _ _ t)) (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) =
          TensorProduct.dualDistrib ℂ (B ⊗[ℂ] B) B (TensorProduct.map
            (pairTensorEquiv σ).toLinearMap (dualEquiv σ).toLinearMap t) ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) :=
      TensorProduct.inductionOn t
        (fun p _ ↦ TensorProduct.inductionOn p (fun _ _ ↦ by simp [mul_assoc])
          (fun _ _ h₁ h₂ ↦ by simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply,
            h₁, h₂]))
        (fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂])
    refine LinearMap.ext fun f ↦ triple_dualDistrib_injective σ (TensorProduct.ext' fun x q ↦
      TensorProduct.inductionOn q (fun y z ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [ha, hr, hl, pairTensorEquiv_dualComulAux, pairTensorEquiv_dualComulAux, mul_assoc])
      (fun _ _ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, h₁, h₂]))
  rTensor_counit_comp_comul := by
    have hlid (p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) (y : B) :
        (TensorProduct.lid ℂ _ ((dualCounitAux σ).rTensor _ p)).toConv y =
          pairTensorEquiv σ p (1 ⊗ₜ[ℂ] y) :=
      TensorProduct.inductionOn p (fun _ _ ↦ by
        simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, toConv_smul,
          WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul, pairTensorEquiv_tmul]; rfl)
        (fun _ _ h₁ h₂ ↦ by
          simp only [map_add, toConv_add, WithConv.ofConv_add, LinearMap.add_apply, h₁, h₂])
    refine LinearMap.ext fun f ↦ (TensorProduct.lid ℂ _).injective (ext fun y ↦ ?_)
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply, TensorProduct.lid_tmul, one_smul]
    rw [hlid, pairTensorEquiv_dualComulAux, one_mul]
  lTensor_counit_comp_comul := by
    have hrid (p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) (x : B) :
        (TensorProduct.rid ℂ _ ((dualCounitAux σ).lTensor _ p)).toConv x =
          pairTensorEquiv σ p (x ⊗ₜ[ℂ] 1) :=
      TensorProduct.inductionOn p (fun _ _ ↦ by
        simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, toConv_smul,
          WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul, pairTensorEquiv_tmul, mul_comm]
        rfl)
        (fun _ _ h₁ h₂ ↦ by
          simp only [map_add, toConv_add, WithConv.ofConv_add, LinearMap.add_apply, h₁, h₂])
    refine LinearMap.ext fun f ↦ (TensorProduct.rid ℂ _).injective (ext fun x ↦ ?_)
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      TensorProduct.rid_tmul, one_smul]
    rw [hrid, pairTensorEquiv_dualComulAux, mul_one]

@[simp] theorem pairTensorEquiv_comul (f : PreBialgebraDual σ) (x y : B) :
    pairTensorEquiv σ (Coalgebra.comul (R := ℂ) f) (x ⊗ₜ[ℂ] y) = f.toConv (x * y) :=
  pairTensorEquiv_dualComulAux σ f x y

@[simp] theorem counit_apply (f : PreBialgebraDual σ) :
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
      change LinearMap.mul' ℂ ℂ (TensorProduct.map u₁.toConv.ofConv u₂.toConv.ofConv
          (Coalgebra.comul x)) * LinearMap.mul' ℂ ℂ (TensorProduct.map v₁.toConv.ofConv
            v₂.toConv.ofConv (Coalgebra.comul y)) = _
      induction Coalgebra.comul (R := ℂ) x using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [map_add, add_mul, TensorProduct.add_tmul, h₁, h₂]
      | tmul a b =>
        induction Coalgebra.comul (R := ℂ) y using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [map_add, mul_add, TensorProduct.tmul_add, h₁, h₂]
        | tmul c d =>
          simp only [TensorProduct.map_tmul, LinearMap.mul'_apply,
            TensorProduct.tensorTensorTensorComm_tmul, pairTensorEquiv_tmul]; ring

/-- Multiplicativity of the dual comultiplication, from `PreBialgebra.comul_mul` on `B`. -/
theorem comul_mul (f g : PreBialgebraDual σ) :
    Coalgebra.comul (R := ℂ) (f * g) =
      Coalgebra.comul (R := ℂ) f * Coalgebra.comul (R := ℂ) g := by
  refine pairTensorEquiv_injective_ext σ fun x y ↦ ?_
  rw [pairTensorEquiv_comul σ, toConv_mul, pairTensorEquiv_mul_apply σ]
  change LinearMap.mul' ℂ ℂ
    (TensorProduct.map f.toConv.ofConv g.toConv.ofConv (Coalgebra.comul (x * y))) = _
  rw [PreBialgebra.comul_mul x y]
  induction Coalgebra.comul (R := ℂ) x using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [add_mul, TensorProduct.add_tmul, map_add, h₁, h₂]
  | tmul a b =>
    induction Coalgebra.comul (R := ℂ) y using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [mul_add, TensorProduct.tmul_add, map_add, h₁, h₂]
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- The dual of a finite-dimensional pre-bialgebra is a pre-bialgebra. -/
instance instPreBialgebra : PreBialgebra ℂ (PreBialgebraDual σ) where
  toCoalgebra := instCoalgebra σ; comul_mul := comul_mul σ

/-- The dual comultiplication preserves the star involution, from multiplicativity of `σ`. -/
theorem comul_star (f : PreBialgebraDual σ) :
    Coalgebra.comul (R := ℂ) (star f) = star (Coalgebra.comul (R := ℂ) f) := by
  have hstar (p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) (x y : B) :
      pairTensorEquiv σ (star p) (x ⊗ₜ[ℂ] y) =
        star (pairTensorEquiv σ p (σ.equiv x ⊗ₜ[ℂ] σ.equiv y)) :=
    TensorProduct.inductionOn p (fun u v ↦ by
      rw [TensorProduct.star_tmul, pairTensorEquiv_tmul, pairTensorEquiv_tmul, star_mul',
        star_apply, star_apply, mul_comm])
      (fun _ _ h₁ h₂ ↦ by simp only [star_add, map_add, LinearMap.add_apply, h₁, h₂])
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
    change f.toConv (x * y) = LinearMap.mul' ℂ ℂ (TensorProduct.map
      (Module.Dual.eval ℂ B x ∘ₗ (dualEquiv σ).toLinearMap)
      (Module.Dual.eval ℂ B y ∘ₗ (dualEquiv σ).toLinearMap) (Coalgebra.comul f))
    rw [← pairTensorEquiv_comul σ f x y]
    induction Coalgebra.comul (R := ℂ) f using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul u v => simp
  map_add' _ _ := WithConv.ext <| LinearMap.ext fun _ ↦ by simp
  map_smul' z x := WithConv.ext <| LinearMap.ext fun f ↦ by
    change f.toConv (z • x) = z • f.toConv x; rw [map_smul]

@[simp] theorem evalAlgEquiv_apply (x : B) (f : PreBialgebraDual σ) :
    evalAlgEquiv σ x f = f.toConv x := rfl

/-- Applying `Coalgebra.comul` to `∑ Ω_(1) T(Ω_(2)) = 1` gives `∑ Δ(Ω_(1)) Δ(T(Ω_(2))) = Δ(1)`. -/
theorem mul'_map_comul_eq_of_mul'_map_eq (Ω : PreBialgebraDual σ)
    (T : PreBialgebraDual σ →ₗ[ℂ] PreBialgebraDual σ)
    (h : LinearMap.mul' ℂ (PreBialgebraDual σ)
      (TensorProduct.map LinearMap.id T (Coalgebra.comul Ω)) = 1) :
    LinearMap.mul' ℂ (PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ)
      (TensorProduct.map Coalgebra.comul (Coalgebra.comul ∘ₗ T) (Coalgebra.comul Ω)) =
      Coalgebra.comul 1 := by
  have hmap (p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) :
      Coalgebra.comul (R := ℂ) (LinearMap.mul' ℂ _ (TensorProduct.map LinearMap.id T p)) =
        LinearMap.mul' ℂ _ (TensorProduct.map Coalgebra.comul (Coalgebra.comul ∘ₗ T) p) :=
    TensorProduct.inductionOn p (fun a b ↦ by
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply,
        LinearMap.comp_apply]; exact comul_mul σ a (T b))
      (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  rw [← hmap, h]

/-- Evaluating `∑ Ω_(1) * (S^* Ω_(2))` at `x ∈ B` equals `Ω (∑ x_(1) * S(x_(2)))`. -/
theorem mul'_map_dualMapOfEnd_apply (Ω : PreBialgebraDual σ) (S : B →ₗ[ℂ] B) (x : B) :
    (LinearMap.mul' ℂ (PreBialgebraDual σ)
      (TensorProduct.map LinearMap.id (dualMapOfEnd σ S) (Coalgebra.comul Ω))).toConv x =
      Ω.toConv (LinearMap.mul' ℂ B (TensorProduct.map LinearMap.id S (Coalgebra.comul x))) := by
  have h1 (t : B ⊗[ℂ] B) : Ω.toConv (LinearMap.mul' ℂ B (TensorProduct.map LinearMap.id S t)) =
      pairTensorEquiv σ (Coalgebra.comul Ω) (TensorProduct.map LinearMap.id S t) :=
    TensorProduct.inductionOn t (fun _ _ ↦ by simp) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  rw [h1 (Coalgebra.comul x)]
  refine TensorProduct.inductionOn (Coalgebra.comul (R := ℂ) Ω) (fun u v ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by
      simp only [map_add, toConv_add, WithConv.ofConv_add, LinearMap.add_apply, h₁, h₂])
  rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply, toConv_mul]
  change LinearMap.mul' ℂ ℂ (TensorProduct.map u.toConv.ofConv
    (dualMapOfEnd σ S v).toConv.ofConv (Coalgebra.comul x)) =
    pairTensorEquiv σ (u ⊗ₜ[ℂ] v) (TensorProduct.map LinearMap.id S (Coalgebra.comul x))
  exact TensorProduct.inductionOn (Coalgebra.comul (R := ℂ) x) (fun _ _ ↦ by simp)
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

end CoalgebraStructure

end PreBialgebraDual

/-! ### Generalized word counit and tagged pre-bialgebra -/

namespace CompleteZipperFusionFamily

section WordCounit

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {α : Type*} [Fintype α] [DecidableEq α]
variable (Fus : CompleteZipperFusionFamily Λ α) (ε : Fus.BoundarySpace →ₗ[ℂ] ℂ)

/-- Left counit law from `∑ w, ε (letter u w) • letter w v = letter u v`
(arXiv:2204.05940v1, Definition 3.1). -/
theorem rTensor_counit_comp_comul_of_wordCounit
    (hε_l : ∀ u v : α, (∑ w : α, ε (Fus.letter u w) • Fus.letter w v) = Fus.letter u v) :
    ε.rTensor Fus.BoundarySpace ∘ₗ
        (Fus.comul : Fus.BoundarySpace →ₗ[ℂ] Fus.BoundarySpace ⊗[ℂ] Fus.BoundarySpace) =
      TensorProduct.mk ℂ ℂ Fus.BoundarySpace 1 := by
  refine LinearMap.ext_on_range Fus.span_letter_eq_top fun ⟨u, v⟩ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_ofClass, comul_letter, map_sum,
    LinearMap.rTensor_tmul, TensorProduct.mk_apply]
  have h (w : α) : ε (Fus.letter u w) ⊗ₜ[ℂ] Fus.letter w v =
      (1 : ℂ) ⊗ₜ[ℂ] (ε (Fus.letter u w) • Fus.letter w v) := by
    rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  simp_rw [h, ← TensorProduct.tmul_sum, hε_l u v]

/-- Right counit law from `∑ w, ε (letter w v) • letter u w = letter u v`
(arXiv:2204.05940v1, Definition 3.1). -/
theorem lTensor_counit_comp_comul_of_wordCounit
    (hε_r : ∀ u v : α, (∑ w : α, ε (Fus.letter w v) • Fus.letter u w) = Fus.letter u v) :
    ε.lTensor Fus.BoundarySpace ∘ₗ
        (Fus.comul : Fus.BoundarySpace →ₗ[ℂ] Fus.BoundarySpace ⊗[ℂ] Fus.BoundarySpace) =
      (TensorProduct.mk ℂ Fus.BoundarySpace ℂ).flip 1 := by
  refine LinearMap.ext_on_range Fus.span_letter_eq_top fun ⟨u, v⟩ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_ofClass, comul_letter, map_sum,
    LinearMap.lTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply]
  have h (w : α) : Fus.letter u w ⊗ₜ[ℂ] ε (Fus.letter w v) =
      (ε (Fus.letter w v) • Fus.letter u w) ⊗ₜ[ℂ] (1 : ℂ) := by
    rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  simp_rw [h, ← TensorProduct.sum_tmul, hε_r u v]

/-- Pre-bialgebra structure on `Fus.BoundarySpace` from a generalized word counit
(arXiv:2204.05940v1, Definitions 3.1 and 4.1). -/
@[instance_reducible]
def toPreBialgebraOfWordCounit
    (hε_l : ∀ u v : α, (∑ w : α, ε (Fus.letter u w) • Fus.letter w v) = Fus.letter u v)
    (hε_r : ∀ u v : α, (∑ w : α, ε (Fus.letter w v) • Fus.letter u w) = Fus.letter u v) :
    PreBialgebra ℂ Fus.BoundarySpace where
  comul := (Fus.comul : Fus.BoundarySpace →ₗ[ℂ] Fus.BoundarySpace ⊗[ℂ] Fus.BoundarySpace)
  counit := ε; coassoc := Fus.comul_coassoc; comul_mul := map_mul Fus.comul
  rTensor_counit_comp_comul := Fus.rTensor_counit_comp_comul_of_wordCounit ε hε_l
  lTensor_counit_comp_comul := Fus.lTensor_counit_comp_comul_of_wordCounit ε hε_r

end WordCounit

/-! ### Generic alphabet dual weak-Hopf representation -/

section WordBoundaryPreBialgebraSection

variable {r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
variable (Fus : CompleteZipperFusionFamily (Fin r) α)

/-- Boundary space of `Fus` tagged with a generalized word counit so that
`Fus.toPreBialgebraOfWordCounit` is a canonical typeclass instance. -/
def WordBoundaryPreBialgebra (ε : Fus.BoundarySpace →ₗ[ℂ] ℂ)
    (_hε_l : ∀ u v : α, (∑ w : α, ε (Fus.letter u w) • Fus.letter w v) = Fus.letter u v)
    (_hε_r : ∀ u v : α, (∑ w : α, ε (Fus.letter w v) • Fus.letter u w) = Fus.letter u v) : Type :=
  Fus.BoundarySpace

namespace WordBoundaryPreBialgebra

variable {Fus} {ε : Fus.BoundarySpace →ₗ[ℂ] ℂ}
variable {hε_l : ∀ u v : α, (∑ w : α, ε (Fus.letter u w) • Fus.letter w v) = Fus.letter u v}
variable {hε_r : ∀ u v : α, (∑ w : α, ε (Fus.letter w v) • Fus.letter u w) = Fus.letter u v}

instance instRing : Ring (Fus.WordBoundaryPreBialgebra ε hε_l hε_r) :=
  inferInstanceAs (Ring Fus.BoundarySpace)
instance instAlgebra : Algebra ℂ (Fus.WordBoundaryPreBialgebra ε hε_l hε_r) :=
  inferInstanceAs (Algebra ℂ Fus.BoundarySpace)
instance instFiniteDimensional : FiniteDimensional ℂ (Fus.WordBoundaryPreBialgebra ε hε_l hε_r) :=
  inferInstanceAs (FiniteDimensional ℂ Fus.BoundarySpace)
instance instPreBialgebra : PreBialgebra ℂ (Fus.WordBoundaryPreBialgebra ε hε_l hε_r) :=
  Fus.toPreBialgebraOfWordCounit ε hε_l hε_r

/-- Algebra isomorphism identifying `Fus.WordBoundaryPreBialgebra` with `Fus.BoundarySpace`. -/
def toBoundarySpaceAlgEquiv : Fus.WordBoundaryPreBialgebra ε hε_l hε_r ≃ₐ[ℂ] Fus.BoundarySpace :=
  AlgEquiv.refl
/-- A letter of `Fus` viewed in `Fus.WordBoundaryPreBialgebra`. -/
def letter (u v : α) : Fus.WordBoundaryPreBialgebra ε hε_l hε_r :=
  (toBoundarySpaceAlgEquiv (ε := ε) (hε_l := hε_l) (hε_r := hε_r)).symm (Fus.letter u v)
@[simp] theorem toBoundarySpaceAlgEquiv_letter (u v : α) :
    toBoundarySpaceAlgEquiv (letter (ε := ε) (hε_l := hε_l) (hε_r := hε_r) u v) =
      Fus.letter u v := rfl
theorem span_letter_eq_top :
    Submodule.span ℂ
      (Set.range fun uv : α × α ↦ letter (ε := ε) (hε_l := hε_l) (hε_r := hε_r) uv.1 uv.2) = ⊤ :=
  Fus.span_letter_eq_top
theorem comul_letter (u v : α) :
    Coalgebra.comul (R := ℂ) (letter (ε := ε) (hε_l := hε_l) (hε_r := hε_r) u v) =
      ∑ w : α, letter (ε := ε) (hε_l := hε_l) (hε_r := hε_r) u w ⊗ₜ[ℂ]
        letter (ε := ε) (hε_l := hε_l) (hε_r := hε_r) w v := Fus.comul_letter u v
theorem counit_apply (X : Fus.WordBoundaryPreBialgebra ε hε_l hε_r) :
    Coalgebra.counit (R := ℂ) X = ε (toBoundarySpaceAlgEquiv X) := rfl

end WordBoundaryPreBialgebra

/-- A conjugate-linear multiplicative map swapping the spanning letters of `Fus` defines a
`PreBialgebraBoundaryStar` on `Fus.WordBoundaryPreBialgebra`
(arXiv:2204.05940v1, Section 4 and Definition 5.8). -/
def boundaryStarOfWordLetter (ε : Fus.BoundarySpace →ₗ[ℂ] ℂ)
    (hε_l : ∀ u v : α, (∑ w : α, ε (Fus.letter u w) • Fus.letter w v) = Fus.letter u v)
    (hε_r : ∀ u v : α, (∑ w : α, ε (Fus.letter w v) • Fus.letter u w) = Fus.letter u v)
    (κ : Fus.BoundarySpace →ₛₗ[starRingEnd ℂ] Fus.BoundarySpace)
    (hκ_mul : ∀ X Y : Fus.BoundarySpace, κ (X * Y) = κ X * κ Y)
    (hκ_letter : ∀ u v : α, κ (Fus.letter u v) = Fus.letter v u) :
    PreBialgebraBoundaryStar (Fus.WordBoundaryPreBialgebra ε hε_l hε_r) :=
  let κ' : Fus.WordBoundaryPreBialgebra ε hε_l hε_r →ₛₗ[starRingEnd ℂ]
      Fus.WordBoundaryPreBialgebra ε hε_l hε_r := κ
  have hinv : Function.Involutive κ' := fun X ↦ LinearMap.congr_fun
    (LinearMap.ext_on_range WordBoundaryPreBialgebra.span_letter_eq_top fun ⟨u, v⟩ ↦ by
      change κ (κ (Fus.letter u v)) = Fus.letter u v; rw [hκ_letter, hκ_letter] :
      κ'.comp κ' = LinearMap.id) X
  let e : Fus.WordBoundaryPreBialgebra ε hε_l hε_r ≃ₛₗ[starRingEnd ℂ]
      Fus.WordBoundaryPreBialgebra ε hε_l hε_r :=
    { __ := κ', invFun := κ', left_inv := hinv, right_inv := hinv }
  { equiv := e, involutive := hinv, map_mul := hκ_mul
    comul_map := fun X ↦ by
      have hX : X ∈ Submodule.span ℂ (Set.range fun uv : α × α ↦ WordBoundaryPreBialgebra.letter
          (Fus := Fus) (ε := ε) (hε_l := hε_l) (hε_r := hε_r) uv.1 uv.2) := by
        rw [WordBoundaryPreBialgebra.span_letter_eq_top]; trivial
      induction hX using Submodule.span_induction with
      | mem _ hY =>
        obtain ⟨⟨u, v⟩, rfl⟩ := hY
        have hκ' (a b : α) : κ' (WordBoundaryPreBialgebra.letter a b) =
            WordBoundaryPreBialgebra.letter b a := hκ_letter a b
        change Coalgebra.comul (R := ℂ) (κ' (WordBoundaryPreBialgebra.letter u v)) =
          TensorProduct.comm ℂ _ _ (TensorProduct.congr e e
            (Coalgebra.comul (R := ℂ) (WordBoundaryPreBialgebra.letter u v)))
        rw [hκ', WordBoundaryPreBialgebra.comul_letter, WordBoundaryPreBialgebra.comul_letter,
          map_sum, map_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [TensorProduct.congr_tmul, TensorProduct.comm_tmul]
        exact congrArg₂ (· ⊗ₜ[ℂ] ·) (hκ' w v).symm (hκ' u w).symm
      | zero => simp
      | add _ _ _ _ hY hZ => simp only [map_add, hY, hZ]
      | smul _ _ _ hY => simp only [map_smulₛₗ, RingHom.id_apply, hY] }

section UnblockedRepresentation

variable {ε : Fus.BoundarySpace →ₗ[ℂ] ℂ}
variable {hε_l : ∀ u v : α, (∑ w : α, ε (Fus.letter u w) • Fus.letter w v) = Fus.letter u v}
variable {hε_r : ∀ u v : α, (∑ w : α, ε (Fus.letter w v) • Fus.letter u w) = Fus.letter u v}
variable (σ : PreBialgebraBoundaryStar (Fus.WordBoundaryPreBialgebra ε hε_l hε_r))

/-- The `ℂ`-linear boundary map `X ↦ (σ X)ᴴ` on `Fus.WordBoundaryPreBialgebra`. -/
def wordBoundaryAntipodeLike :
    Fus.WordBoundaryPreBialgebra ε hε_l hε_r →ₗ[ℂ] Fus.WordBoundaryPreBialgebra ε hε_l hε_r where
  toFun X := WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦
    (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv (σ.equiv X) c)ᴴ
  map_add' _ _ := WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun _ ↦ by
    simp only [map_add, AlgEquiv.apply_symm_apply, Pi.add_apply, Matrix.conjTranspose_add]
  map_smul' _ _ := WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun _ ↦ by
    simp only [map_smulₛₗ, AlgEquiv.apply_symm_apply, Pi.smul_apply, Matrix.conjTranspose_smul,
      RingHom.id_apply, starRingEnd_apply, star_star]

@[simp] theorem wordBoundaryAntipodeLike_apply
    (X : Fus.WordBoundaryPreBialgebra ε hε_l hε_r) (c : Fin r) :
    WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv (Fus.wordBoundaryAntipodeLike σ X) c =
      (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv (σ.equiv X) c)ᴴ := rfl

/-- Block-diagonal algebra embedding of `Fus.BoundarySpace` into `D × D` matrices along `e`. -/
def wordBoundaryBlockAlgHom {D : ℕ} (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D) :
    Fus.BoundarySpace →ₐ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ e).toAlgHom.comp
    { toRingHom := Matrix.blockDiagonal'RingHom (fun c ↦ Fin (Fus.bondDim c)) ℂ
      commutes' := fun z ↦ by
        change Matrix.blockDiagonal' (algebraMap ℂ Fus.BoundarySpace z) = _
        simp [Algebra.algebraMap_eq_smul_one, Matrix.blockDiagonal'_smul] }

/-- Faithful dual representation of `PreBialgebraDual σ` on `Fin D` along `e`
(arXiv:2204.05940v1, Proposition 5.4). -/
def wordDualVirtAlgHomOfEquiv {D : ℕ} (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D) :
    WithConv (PreBialgebraDual σ →ₗ[ℂ] ℂ) →ₐ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
  ((Fus.wordBoundaryBlockAlgHom e).comp
    WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.toAlgHom).comp
      (PreBialgebraDual.evalAlgEquiv σ).symm.toAlgHom

theorem wordDualVirtAlgHomOfEquiv_injective {D : ℕ}
    (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D) :
    Function.Injective (Fus.wordDualVirtAlgHomOfEquiv σ e) :=
  (Matrix.reindexAlgEquiv ℂ ℂ e).injective.comp
    (Matrix.blockDiagonal'_injective.comp (PreBialgebraDual.evalAlgEquiv σ).symm.injective)

section UnblockedPhysical

variable {d D : ℕ} (T : ∀ c : Fin r, MPOTensor d (Fus.bondDim c))
variable (hComul₁ : ∀ i k : Fin d,
  Fus.comul (fun c ↦ T c (i, k)) = ∑ j : Fin d, (fun c ↦ T c (i, j)) ⊗ₜ[ℂ] (fun c ↦ T c (j, k)))
variable (hε₁ : ∀ i k : Fin d, ε (fun c ↦ T c (i, k)) = if i = k then 1 else 0)

/-- Unblocked length-1 physical representation `f ↦ (i, k ↦ f (T_c^{ik})_c)` on
`PreBialgebraDual σ` (arXiv:2204.05940v1, Section 4, lines 1419--1421 and 2003--2006). -/
def wordDualPhysAlgHom : PreBialgebraDual σ →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  AlgHom.ofLinearMap
    { toFun := fun f ↦ Matrix.of fun i k ↦
        f.toConv (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (i, k))
      map_add' := fun _ _ ↦ by ext i k; simp, map_smul' := fun _ _ ↦ by ext i k; simp }
    (by ext i k; change ε (fun c ↦ T c (i, k)) = (1 : Matrix (Fin d) (Fin d) ℂ) i k
        rw [hε₁ i k, Matrix.one_apply])
    (fun f g ↦ by
      ext i k
      have hc : Coalgebra.comul (R := ℂ)
          (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv (Fus := Fus) (ε := ε)
            (hε_l := hε_l) (hε_r := hε_r) |>.symm fun c ↦ T c (i, k)) =
          ∑ j : Fin d, (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (i, j))
            ⊗ₜ[ℂ] (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (j, k)) :=
        hComul₁ i k
      change LinearMap.mul' ℂ ℂ (TensorProduct.map f.toConv.ofConv g.toConv.ofConv
        (Coalgebra.comul (R := ℂ) _)) = _
      rw [hc, map_sum, map_sum]; simp [Matrix.mul_apply])

@[simp] theorem wordDualPhysAlgHom_apply (f : PreBialgebraDual σ) (i k : Fin d) :
    Fus.wordDualPhysAlgHom σ T hComul₁ hε₁ f i k =
      f.toConv (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (i, k)) := rfl

/-- If `σ` swaps the unblocked length-1 letters, `wordDualPhysAlgHom` is a star homomorphism. -/
theorem wordDualPhysAlgHom_star
    (hσ₁ : ∀ i k : Fin d,
      σ.equiv (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (i, k)) =
        WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (k, i))
    (f : PreBialgebraDual σ) :
    Fus.wordDualPhysAlgHom σ T hComul₁ hε₁ (star f) =
      (Fus.wordDualPhysAlgHom σ T hComul₁ hε₁ f)ᴴ := by
  ext i k; rw [wordDualPhysAlgHom_apply, PreBialgebraDual.star_apply, hσ₁ i k,
    Matrix.conjTranspose_apply, wordDualPhysAlgHom_apply]

/-- Evaluating `wordDualVirtAlgHomOfEquiv` on physical coefficients recovers `T`. -/
theorem ofDualRepresentation_wordDualPhysAlgHom_wordDualVirtAlgHomOfEquiv
    (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D) :
    ofDualRepresentation (Fus.wordDualPhysAlgHom σ T hComul₁ hε₁).toLinearMap
        (Fus.wordDualVirtAlgHomOfEquiv σ e) =
      fun ik ↦ Matrix.reindex e e (Matrix.blockDiagonal' fun c ↦ T c ik) := by
  funext ⟨i, k⟩
  have hdc : dualCoefficient (Fus.wordDualPhysAlgHom σ T hComul₁ hε₁).toLinearMap i k =
      PreBialgebraDual.evalAlgEquiv σ
        (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (i, k)) :=
    WithConv.ext <| LinearMap.ext fun _ ↦ rfl
  change Fus.wordBoundaryBlockAlgHom e (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv
    ((PreBialgebraDual.evalAlgEquiv σ).symm _)) = _
  rw [hdc, (PreBialgebraDual.evalAlgEquiv σ).symm_apply_apply]; rfl

/-- The weak Hopf representation obtained from an enumeration of the blocks, a transposition rule
for the letters and a normalized integral. -/
def toWeakHopfRepresentationOfWordEquiv (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D)
    (hσ₁ : ∀ i k : Fin d,
      σ.equiv (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (i, k)) =
        WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (k, i))
    (Ω : PreBialgebraDual σ) (pull : PreBialgebraDual σ →ₗ[ℂ] PreBialgebraDual σ)
    (hInt : LinearMap.mul' ℂ (PreBialgebraDual σ)
      (TensorProduct.map LinearMap.id pull (Coalgebra.comul Ω)) = 1) :
    WeakHopfRepresentation (PreBialgebraDual σ) d D where
  phys := (Fus.wordDualPhysAlgHom σ T hComul₁ hε₁).toLinearMap
  phys_mul := map_mul (Fus.wordDualPhysAlgHom σ T hComul₁ hε₁)
  phys_one := map_one (Fus.wordDualPhysAlgHom σ T hComul₁ hε₁)
  phys_star := Fus.wordDualPhysAlgHom_star σ T hComul₁ hε₁ hσ₁
  virt := Fus.wordDualVirtAlgHomOfEquiv σ e
  virt_injective := Fus.wordDualVirtAlgHomOfEquiv_injective σ e
  comul_mul := PreBialgebraDual.comul_mul σ; comul_star := PreBialgebraDual.comul_star σ
  pullThrough := pull; integral := Ω
  mul'_map_comul_integral := PreBialgebraDual.mul'_map_comul_eq_of_mul'_map_eq σ Ω pull hInt

/-- Assemble an unblocked length-1 `WeakHopfRepresentation` on `PreBialgebraDual σ` from a
boundary integral `Ω` and endomorphism `S` verified on `α`
(arXiv:2203.12563v3, Appendix B, lines 2463--2466). -/
def toWeakHopfRepresentationOfWordBoundaryIntegral
    (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D)
    (hσ₁ : ∀ i k : Fin d,
      σ.equiv (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (i, k)) =
        WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (k, i))
    (Ω : Fus.WordBoundaryPreBialgebra ε hε_l hε_r →ₗ[ℂ] ℂ)
    (S : Fus.WordBoundaryPreBialgebra ε hε_l hε_r →ₗ[ℂ] Fus.WordBoundaryPreBialgebra ε hε_l hε_r)
    (hΩ : ∀ u v : α,
      Ω (∑ w : α, WordBoundaryPreBialgebra.letter (ε := ε) (hε_l := hε_l) (hε_r := hε_r) u w *
          S (WordBoundaryPreBialgebra.letter w v)) = ε (Fus.letter u v)) :
    WeakHopfRepresentation (PreBialgebraDual σ) d D :=
  Fus.toWeakHopfRepresentationOfWordEquiv σ T hComul₁ hε₁ e hσ₁ ⟨WithConv.toConv Ω⟩
    (PreBialgebraDual.dualMapOfEnd σ S) <| PreBialgebraDual.ext <| LinearMap.congr_fun <|
      LinearMap.ext_on_range WordBoundaryPreBialgebra.span_letter_eq_top fun ⟨u, v⟩ ↦ by
        change (LinearMap.mul' ℂ _ (TensorProduct.map LinearMap.id
          (PreBialgebraDual.dualMapOfEnd σ S) (Coalgebra.comul _))).toConv _ =
            Coalgebra.counit (R := ℂ) _
        rw [PreBialgebraDual.mul'_map_dualMapOfEnd_apply, WordBoundaryPreBialgebra.counit_apply,
          WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter,
          WordBoundaryPreBialgebra.comul_letter, map_sum, map_sum]
        simpa only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply] using hΩ u v

section WordUnitBlock
variable (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D)
variable (hσ₁ : ∀ i k : Fin d,
  σ.equiv (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (i, k)) =
    WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (k, i))
variable (hσ_word : ∀ u v : α,
  σ.equiv (WordBoundaryPreBialgebra.letter (ε := ε) (hε_l := hε_l) (hε_r := hε_r) u v) =
    WordBoundaryPreBialgebra.letter v u) (e₀ : Fin r)
variable (hRowWord : ∀ u v : α,
  (∑ w : α, Fus.tensor e₀ (u, w) * (Fus.tensor e₀ (v, w))ᴴ).trace = ε (Fus.letter u v))
/-- Assemble an unblocked length-1 `WeakHopfRepresentation` using `Ω(X) = tr(X e₀)` and
`S(X) = (σ X)ᴴ` (arXiv:2203.12563v3, Section 5 and Appendix B, lines 2463--2466). -/
def toWeakHopfRepresentationOfWordUnitBlock : WeakHopfRepresentation (PreBialgebraDual σ) d D :=
  let Ω : Fus.WordBoundaryPreBialgebra ε hε_l hε_r →ₗ[ℂ] ℂ :=
    { toFun := fun X ↦ (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv X e₀).trace
      map_add' := fun _ _ ↦ by simp [Matrix.trace_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.trace_smul] }
  Fus.toWeakHopfRepresentationOfWordBoundaryIntegral σ T hComul₁ hε₁ e hσ₁ Ω
    (Fus.wordBoundaryAntipodeLike σ) fun u v ↦ by
      change (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv _ e₀).trace = _
      rw [map_sum]; simpa only [Finset.sum_apply, map_mul, Pi.mul_apply,
        WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter, wordBoundaryAntipodeLike_apply,
        hσ_word, letter] using hRowWord u v
/-- The operator tensor of `toWeakHopfRepresentationOfWordUnitBlock` is the reindexed block
diagonal of `T`. -/
theorem toWeakHopfRepresentationOfWordUnitBlock_tensor :
    (Fus.toWeakHopfRepresentationOfWordUnitBlock σ T hComul₁ hε₁ e hσ₁ hσ_word e₀
        hRowWord).tensor =
      fun ik ↦ Matrix.reindex e e (Matrix.blockDiagonal' fun c ↦ T c ik) :=
  Fus.ofDualRepresentation_wordDualPhysAlgHom_wordDualVirtAlgHomOfEquiv σ T hComul₁ hε₁ e
end WordUnitBlock

end UnblockedPhysical

end UnblockedRepresentation

end WordBoundaryPreBialgebraSection

/-! ### One-site specialization (`α = Fin d`, `ε (letter i k) = δ_{ik}`) -/

section OneSiteSpecialization

variable {r d : ℕ} (Fus : CompleteZipperFusionFamily (Fin r) (Fin d))

private theorem wordCounit_left_of_letter {ε : Fus.BoundarySpace →ₗ[ℂ] ℂ}
    (hε : ∀ i k : Fin d, ε (Fus.letter i k) = if i = k then 1 else 0) (u v : Fin d) :
    (∑ w : Fin d, ε (Fus.letter u w) • Fus.letter w v) = Fus.letter u v := by simp [hε]

private theorem wordCounit_right_of_letter {ε : Fus.BoundarySpace →ₗ[ℂ] ℂ}
    (hε : ∀ i k : Fin d, ε (Fus.letter i k) = if i = k then 1 else 0) (u v : Fin d) :
    (∑ w : Fin d, ε (Fus.letter w v) • Fus.letter u w) = Fus.letter u v := by simp [hε]

/-- Boundary space of `Fus` tagged with its counit `ε (letter i k) = δ_{ik}`. -/
abbrev BoundaryPreBialgebra (ε : Fus.BoundarySpace →ₗ[ℂ] ℂ)
    (hε : ∀ i k : Fin d, ε (Fus.letter i k) = if i = k then 1 else 0) : Type :=
  Fus.WordBoundaryPreBialgebra ε
    (by exact Fus.wordCounit_left_of_letter hε) (by exact Fus.wordCounit_right_of_letter hε)

namespace BoundaryPreBialgebra

variable {Fus} {ε : Fus.BoundarySpace →ₗ[ℂ] ℂ}
variable {hε : ∀ i k : Fin d, ε (Fus.letter i k) = if i = k then 1 else 0}

/-- Algebra isomorphism identifying `Fus.BoundaryPreBialgebra ε hε` with `Fus.BoundarySpace`. -/
def toBoundarySpaceAlgEquiv : Fus.BoundaryPreBialgebra ε hε ≃ₐ[ℂ] Fus.BoundarySpace :=
  WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv (Fus := Fus)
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
    Coalgebra.counit (R := ℂ) (letter (ε := ε) (hε := hε) i k) = if i = k then 1 else 0 := hε i k

end BoundaryPreBialgebra

/-- A conjugate-linear multiplicative map swapping letter indices defines a
`PreBialgebraBoundaryStar` (arXiv:2204.05940v1, Section 4 and Definition 5.8). -/
def boundaryStarOfLetter (ε : Fus.BoundarySpace →ₗ[ℂ] ℂ)
    (hε : ∀ i k : Fin d, ε (Fus.letter i k) = if i = k then 1 else 0)
    (κ : Fus.BoundarySpace →ₛₗ[starRingEnd ℂ] Fus.BoundarySpace)
    (hκ_mul : ∀ X Y : Fus.BoundarySpace, κ (X * Y) = κ X * κ Y)
    (hκ_letter : ∀ i k : Fin d, κ (Fus.letter i k) = Fus.letter k i) :
    PreBialgebraBoundaryStar (Fus.BoundaryPreBialgebra ε hε) :=
  Fus.boundaryStarOfWordLetter ε (by exact Fus.wordCounit_left_of_letter hε)
    (by exact Fus.wordCounit_right_of_letter hε) κ hκ_mul hκ_letter

section BoundaryStarOfGauge

variable (ε : Fus.BoundarySpace →ₗ[ℂ] ℂ)
variable (hε : ∀ i k : Fin d, ε (Fus.letter i k) = if i = k then 1 else 0) (dual : Fin r → Fin r)
variable (G : ∀ c : Fin r, Matrix (Fin (Fus.bondDim c)) (Fin (Fus.bondDim (dual c))) ℂ)
variable (H : ∀ c : Fin r, Matrix (Fin (Fus.bondDim (dual c))) (Fin (Fus.bondDim c)) ℂ)

/-- The conjugate-linear map of the boundary space given by complex conjugation, the duality of
labels and the gauges `G` and `H`. -/
def boundaryGaugeSemilinear :
    Fus.BoundarySpace →ₛₗ[starRingEnd ℂ] Fus.BoundarySpace where
  toFun X c :=
    (G c).map (starRingEnd ℂ) * (X (dual c)).map (starRingEnd ℂ) * (H c).map (starRingEnd ℂ)
  map_add' _ _ := by funext c; simp [Matrix.map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by
    funext c; ext α β
    simp only [Pi.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
      smul_eq_mul, map_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

variable (hHG : ∀ c, H c * G c = 1)
variable (hAdj : ∀ c i k,
  physicalAdjointTensor (Fus.tensor c) (i, k) = G c * Fus.tensor (dual c) (i, k) * H c)

include hAdj in
private theorem boundaryGaugeSemilinear_letter (i k : Fin d) :
    Fus.boundaryGaugeSemilinear dual G H (Fus.letter i k) = Fus.letter k i := by
  funext c
  change (G c).map (starRingEnd ℂ) * (Fus.tensor (dual c) (i, k)).map (starRingEnd ℂ) *
      (H c).map (starRingEnd ℂ) = Fus.tensor c (k, i)
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← hAdj c i k]; ext α β; simp [physicalAdjointTensor_apply]

/-- Construct the boundary star involution from blockwise physical-adjoint bond similarities. -/
def boundaryStarOfGauge : PreBialgebraBoundaryStar (Fus.BoundaryPreBialgebra ε hε) :=
  Fus.boundaryStarOfLetter ε hε (Fus.boundaryGaugeSemilinear dual G H)
    (fun X Y ↦ funext fun c ↦ by
      have hHG' : (H c).map (starRingEnd ℂ) * (G c).map (starRingEnd ℂ) = 1 := by
        rw [← Matrix.map_mul, hHG c, Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)]
      simp only [boundaryGaugeSemilinear, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply,
        Matrix.map_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((H c).map (starRingEnd ℂ)), hHG', Matrix.one_mul])
    (by exact Fus.boundaryGaugeSemilinear_letter dual G H hAdj)

/-- `boundaryStarOfGauge` swaps tagged physical letters. -/
theorem boundaryStarOfGauge_letter (i k : Fin d) :
    (Fus.boundaryStarOfGauge ε hε dual G H hHG hAdj).equiv
      (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i :=
  Fus.boundaryGaugeSemilinear_letter dual G H hAdj i k

end BoundaryStarOfGauge

section DualRepresentation

variable {ε : Fus.BoundarySpace →ₗ[ℂ] ℂ}
variable {hε : ∀ i k : Fin d, ε (Fus.letter i k) = if i = k then 1 else 0}
variable (σ : PreBialgebraBoundaryStar (Fus.BoundaryPreBialgebra ε hε)) {D : ℕ}

/-- Physical representation `f ↦ (i, k ↦ f (letter i k))`
(arXiv:2204.05940v1, Section 4, lines 1419--1421 and 2003--2006). -/
def dualPhysAlgHom : PreBialgebraDual σ →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  Fus.wordDualPhysAlgHom σ Fus.tensor Fus.comul_letter hε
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
    (f : PreBialgebraDual σ) : Fus.dualPhysAlgHom σ (star f) = (Fus.dualPhysAlgHom σ f)ᴴ :=
  Fus.wordDualPhysAlgHom_star σ Fus.tensor Fus.comul_letter hε hσ f

/-- Block-diagonal algebra embedding of `Fus.BoundarySpace` into `D × D` matrices along `e`. -/
def boundaryBlockAlgHom (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D) :
    Fus.BoundarySpace →ₐ[ℂ] Matrix (Fin D) (Fin D) ℂ := Fus.wordBoundaryBlockAlgHom e
/-- Faithful dual representation on `Fin D` along `e` (arXiv:2204.05940v1, Proposition 5.4). -/
def dualVirtAlgHomOfEquiv (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D) :
    WithConv (PreBialgebraDual σ →ₗ[ℂ] ℂ) →ₐ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
  Fus.wordDualVirtAlgHomOfEquiv σ e
theorem dualVirtAlgHomOfEquiv_injective (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D) :
    Function.Injective (Fus.dualVirtAlgHomOfEquiv σ e) :=
  Fus.wordDualVirtAlgHomOfEquiv_injective σ e
/-- Evaluating `dualVirtAlgHomOfEquiv` on physical coefficients recovers `Fus.tensor`. -/
theorem ofDualRepresentation_dualPhysAlgHom_dualVirtAlgHomOfEquiv
    (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D) :
    ofDualRepresentation (Fus.dualPhysAlgHom σ).toLinearMap (Fus.dualVirtAlgHomOfEquiv σ e) =
      fun ik ↦ Matrix.reindex e e (Matrix.blockDiagonal' fun c ↦ Fus.tensor c ik) :=
  Fus.ofDualRepresentation_wordDualPhysAlgHom_wordDualVirtAlgHomOfEquiv σ Fus.tensor
    Fus.comul_letter hε e
/-- Standard flattened dual representation on `Fin (∑ c, Fus.bondDim c)`. -/
def dualVirtAlgHom : WithConv (PreBialgebraDual σ →ₗ[ℂ] ℂ) →ₐ[ℂ]
    Matrix (Fin (∑ c, Fus.bondDim c)) (Fin (∑ c, Fus.bondDim c)) ℂ :=
  Fus.dualVirtAlgHomOfEquiv σ finSigmaFinEquiv
/-- The flattened dual representation recovers `MPTensor.toTensorFromBlocks (fun _ ↦ 1) Fus.tensor`.
-/
theorem ofDualRepresentation_dualPhysAlgHom_dualVirtAlgHom :
    ofDualRepresentation (Fus.dualPhysAlgHom σ).toLinearMap (Fus.dualVirtAlgHom σ) =
      MPTensor.toTensorFromBlocks (fun _ ↦ 1) Fus.tensor := by
  rw [dualVirtAlgHom, ofDualRepresentation_dualPhysAlgHom_dualVirtAlgHomOfEquiv,
    ← blockSum_eq_toTensorFromBlocks]; rfl

/-- Assemble a `WeakHopfRepresentation` along `e` from `(Ω, T)` with `∑ Ω_(1) T(Ω_(2)) = 1`
(arXiv:2203.12563v3, Appendix B, lines 2463--2466). -/
def toWeakHopfRepresentationOfEquiv (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D)
    (hσ : ∀ i k : Fin d,
      σ.equiv (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i)
    (Ω : PreBialgebraDual σ) (T : PreBialgebraDual σ →ₗ[ℂ] PreBialgebraDual σ)
    (hInt : LinearMap.mul' ℂ (PreBialgebraDual σ)
      (TensorProduct.map LinearMap.id T (Coalgebra.comul Ω)) = 1) :
    WeakHopfRepresentation (PreBialgebraDual σ) d D :=
  Fus.toWeakHopfRepresentationOfWordEquiv σ Fus.tensor Fus.comul_letter hε e hσ Ω T hInt
/-- Assemble a `WeakHopfRepresentation` from `(Ω, S)` with `Ω (∑ j, T^{ij} S(T^{jk})) = δ_{ik}`. -/
def toWeakHopfRepresentationOfBoundaryIntegral (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D)
    (hσ : ∀ i k : Fin d,
      σ.equiv (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i)
    (Ω : Fus.BoundaryPreBialgebra ε hε →ₗ[ℂ] ℂ)
    (S : Fus.BoundaryPreBialgebra ε hε →ₗ[ℂ] Fus.BoundaryPreBialgebra ε hε)
    (hΩ : ∀ i k : Fin d,
      Ω (∑ j : Fin d, BoundaryPreBialgebra.letter (ε := ε) (hε := hε) i j *
          S (BoundaryPreBialgebra.letter j k)) = if i = k then 1 else 0) :
    WeakHopfRepresentation (PreBialgebraDual σ) d D :=
  Fus.toWeakHopfRepresentationOfWordBoundaryIntegral σ Fus.tensor Fus.comul_letter hε e hσ Ω S
    fun i k ↦ (hΩ i k).trans (hε i k).symm
/-- The `ℂ`-linear boundary map `X ↦ (σ X)ᴴ`. -/
def boundaryAntipodeLike : Fus.BoundaryPreBialgebra ε hε →ₗ[ℂ] Fus.BoundaryPreBialgebra ε hε :=
  Fus.wordBoundaryAntipodeLike σ
@[simp] theorem boundaryAntipodeLike_apply (X : Fus.BoundaryPreBialgebra ε hε) (c : Fin r) :
    BoundaryPreBialgebra.toBoundarySpaceAlgEquiv (Fus.boundaryAntipodeLike σ X) c =
      (BoundaryPreBialgebra.toBoundarySpaceAlgEquiv (σ.equiv X) c)ᴴ := rfl

section OneSiteUnitBlock
variable (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D)
variable (hσ : ∀ i k : Fin d,
  σ.equiv (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i) (e₀ : Fin r)
variable (hRow : ∀ i k : Fin d,
  (∑ j : Fin d, Fus.tensor e₀ (i, j) * (Fus.tensor e₀ (k, j))ᴴ).trace = if i = k then 1 else 0)
/-- Assemble a `WeakHopfRepresentation` using `Ω(X) = tr(X e₀)` and `S(X) = (σ X)ᴴ`. -/
def toWeakHopfRepresentationOfUnitBlock : WeakHopfRepresentation (PreBialgebraDual σ) d D :=
  Fus.toWeakHopfRepresentationOfWordUnitBlock σ Fus.tensor Fus.comul_letter hε e hσ hσ e₀
    fun i k ↦ (hRow i k).trans (hε i k).symm
/-- The tensor of `toWeakHopfRepresentationOfUnitBlock` is the reindexed block diagonal. -/
theorem toWeakHopfRepresentationOfUnitBlock_tensor :
    (Fus.toWeakHopfRepresentationOfUnitBlock σ e hσ e₀ hRow).tensor =
      fun ik ↦ Matrix.reindex e e (Matrix.blockDiagonal' fun c ↦ Fus.tensor c ik) :=
  Fus.ofDualRepresentation_dualPhysAlgHom_dualVirtAlgHomOfEquiv σ e
/-- Standard flattened `WeakHopfRepresentation` on `Fin (∑ c, Fus.bondDim c)` from `e₀`. -/
def toWeakHopfRepresentation :
    WeakHopfRepresentation (PreBialgebraDual σ) d (∑ c, Fus.bondDim c) :=
  Fus.toWeakHopfRepresentationOfUnitBlock σ finSigmaFinEquiv hσ e₀ hRow
/-- The tensor of `toWeakHopfRepresentation` equals
`MPTensor.toTensorFromBlocks (fun _ ↦ 1) Fus.tensor`. -/
theorem toWeakHopfRepresentation_tensor :
    (Fus.toWeakHopfRepresentation σ hσ e₀ hRow).tensor =
      MPTensor.toTensorFromBlocks (fun _ ↦ 1) Fus.tensor :=
  Fus.ofDualRepresentation_dualPhysAlgHom_dualVirtAlgHom σ
end OneSiteUnitBlock

end DualRepresentation

end OneSiteSpecialization

end CompleteZipperFusionFamily

end MPOTensor
