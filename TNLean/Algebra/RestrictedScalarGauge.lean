/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.Cohomology.LSymbol

/-!
# Restricted scalar gauges

This file isolates the tensor-independent part of the standing gauge convention
in arXiv:2502.20257, lines 2050--2054. The fusion scalar `β` is one on both
identity axes and on every inverse pair `(g, g⁻¹)`, while the permutation
one-cochain `c` representing the action scalar vanishes at the identity. These
conditions are closed under identity, composition, and inversion.

No fusion tensor, action tensor, dagger gauge, or representation-level gauge is
constructed here.

## Main definitions

* `ScalarCocycle.IsInverseNormalized`: the restricted condition on `β`.
* `RestrictedFusionGauge`: an inverse-normalized fusion gauge.
* `RestrictedScalarGauge`: a bundled restricted choice `(β, c)`.
-/

open ScalarCohomology

namespace TNLean.Algebra

variable {G : Type} {X : Type*} [Group G] [MulAction G X]

namespace ScalarCocycle

/-- A fusion scalar `β` satisfies the restricted standing convention when it is
normalized and `β(g,g⁻¹) = 1` for every `g`. This is arXiv:2502.20257, lines
2050--2053. -/
def IsInverseNormalized (β : ScalarCocycle G) : Prop :=
  ScalarCohomology.IsNormalized₂ β ∧ ∀ g, β (g, g⁻¹) = 1

/-- The identity fusion scalar is inverse-normalized. -/
@[simp]
theorem isInverseNormalized_one : IsInverseNormalized (1 : ScalarCocycle G) :=
  ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩

/-- Pointwise multiplication preserves the restricted fusion convention. -/
theorem IsInverseNormalized.mul {β₁ β₂ : ScalarCocycle G}
    (hβ₁ : IsInverseNormalized β₁) (hβ₂ : IsInverseNormalized β₂) :
    IsInverseNormalized (β₁ * β₂) := by
  refine ⟨⟨fun g ↦ by simp [hβ₁.1.1 g, hβ₂.1.1 g],
    fun g ↦ by simp [hβ₁.1.2 g, hβ₂.1.2 g]⟩, fun g ↦ ?_⟩
  simp [hβ₁.2 g, hβ₂.2 g]

/-- Pointwise inversion preserves the restricted fusion convention. -/
theorem IsInverseNormalized.inv {β : ScalarCocycle G}
    (hβ : IsInverseNormalized β) : IsInverseNormalized β⁻¹ := by
  refine ⟨⟨fun g ↦ by simp [hβ.1.1 g], fun g ↦ by simp [hβ.1.2 g]⟩, fun g ↦ ?_⟩
  simp [hβ.2 g]

end ScalarCocycle

/-- An inverse-normalized fusion scalar `β` satisfying the standing convention
of arXiv:2502.20257, lines 2050--2053. -/
@[ext]
structure RestrictedFusionGauge (G : Type) [Group G] where
  /-- The scalar fusion gauge `β`. -/
  beta : ScalarCocycle G
  /-- Normalization on the identity axes and inverse pairs. -/
  isInverseNormalized : ScalarCocycle.IsInverseNormalized beta

namespace RestrictedFusionGauge

/-- The identity restricted fusion gauge. -/
def one : RestrictedFusionGauge G where
  beta := 1
  isInverseNormalized := ScalarCocycle.isInverseNormalized_one

/-- Pointwise multiplication of restricted fusion gauges. -/
def mul (β₁ β₂ : RestrictedFusionGauge G) : RestrictedFusionGauge G where
  beta := β₁.beta * β₂.beta
  isInverseNormalized := β₁.isInverseNormalized.mul β₂.isInverseNormalized

/-- Pointwise inversion of a restricted fusion gauge. -/
def inv (β : RestrictedFusionGauge G) : RestrictedFusionGauge G where
  beta := β.beta⁻¹
  isInverseNormalized := β.isInverseNormalized.inv

instance : One (RestrictedFusionGauge G) := ⟨one⟩
instance : Mul (RestrictedFusionGauge G) := ⟨mul⟩
instance : Inv (RestrictedFusionGauge G) := ⟨inv⟩

instance : Group (RestrictedFusionGauge G) where
  mul_assoc β₁ β₂ β₃ := by
    apply RestrictedFusionGauge.ext
    funext ⟨g, h⟩
    exact mul_assoc (β₁.beta (g, h)) (β₂.beta (g, h)) (β₃.beta (g, h))
  one_mul β := by
    apply RestrictedFusionGauge.ext
    funext ⟨g, h⟩
    exact one_mul (β.beta (g, h))
  mul_one β := by
    apply RestrictedFusionGauge.ext
    funext ⟨g, h⟩
    exact mul_one (β.beta (g, h))
  inv_mul_cancel β := by
    apply RestrictedFusionGauge.ext
    funext ⟨g, h⟩
    exact inv_mul_cancel (β.beta (g, h))

/-- The identity restricted fusion gauge acts trivially on scalar 3-cochains. -/
@[simp]
theorem d₂₃_one_mul (ω : G × G × G → ℂˣ) :
    (fun p ↦ ((scalarRepresentationEquiv G).symm
      (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
        (fun q ↦ scalarRepresentationEquiv G
          (Additive.ofMul ((1 : RestrictedFusionGauge G).beta q))) p)).toMul) * ω = ω := by
  funext ⟨g, h, k⟩
  rw [Pi.mul_apply, d₂₃_toMul_apply]
  change ((1 : ℂˣ) * 1) / (1 * 1) * ω (g, h, k) = ω (g, h, k)
  simp

/-- A restricted fusion gauge preserves normalization of scalar 3-cochains. -/
theorem isNormalized₃_d₂₃_mul (β : RestrictedFusionGauge G)
    {ω : G × G × G → ℂˣ} (hω : ScalarCohomology.IsNormalized₃ ω) :
    ScalarCohomology.IsNormalized₃
      ((fun p ↦ ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β.beta q))) p)).toMul) * ω) :=
  (isNormalized₃_d₂₃ β.isInverseNormalized.1).mul hω

/-- A restricted fusion gauge preserves the scalar 3-cocycle equation. -/
theorem isMulCocycle₃_d₂₃_mul (β : RestrictedFusionGauge G)
    {ω : G × G × G → ℂˣ} (hω : groupCohomology.IsMulCocycle₃ ω) :
    groupCohomology.IsMulCocycle₃
      ((fun p ↦ ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β.beta q))) p)).toMul) * ω) :=
  isMulCocycle₃_mul (isMulCocycle₃_d₂₃ β.beta) hω

/-- Successive restricted fusion gauges compose by multiplying the fusion scalars. -/
theorem d₂₃_mul_mul (β₁ β₂ : RestrictedFusionGauge G) (ω : G × G × G → ℂˣ) :
    (fun p ↦ ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β₂.beta q))) p)).toMul) *
      ((fun p ↦ ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β₁.beta q))) p)).toMul) * ω) =
      (fun p ↦ ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G
            (Additive.ofMul ((β₁ * β₂).beta q))) p)).toMul) * ω := by
  funext ⟨g, h, k⟩
  rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply]
  dsimp only
  rw [d₂₃_toMul_apply, d₂₃_toMul_apply, d₂₃_toMul_apply]
  change ((β₂.beta (g, h * k) * β₂.beta (h, k)) / (β₂.beta (g, h) * β₂.beta (g * h, k))) *
      (((β₁.beta (g, h * k) * β₁.beta (h, k)) / (β₁.beta (g, h) * β₁.beta (g * h, k))) *
        ω (g, h, k)) =
    ((β₁.beta (g, h * k) * β₂.beta (g, h * k) * (β₁.beta (h, k) * β₂.beta (h, k))) /
      (β₁.beta (g, h) * β₂.beta (g, h) * (β₁.beta (g * h, k) * β₂.beta (g * h, k)))) *
      ω (g, h, k)
  apply Units.ext
  push_cast
  field_simp

/-- Applying a restricted fusion gauge and then its pointwise inverse is the
identity action. -/
@[simp]
theorem d₂₃_inv_mul (β : RestrictedFusionGauge G) (ω : G × G × G → ℂˣ) :
    (fun p ↦ ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul ((β⁻¹).beta q))) p)).toMul) *
      ((fun p ↦ ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β.beta q))) p)).toMul) * ω) =
      ω := by
  rw [d₂₃_mul_mul, mul_inv_cancel, d₂₃_one_mul]

end RestrictedFusionGauge

/-- A restricted scalar gauge bundles an inverse-normalized fusion scalar `β`
with a normalized permutation one-cochain `c`, as in arXiv:2502.20257, lines
2050--2054. -/
@[ext]
structure RestrictedScalarGauge (G : Type) (X : Type*) [Group G] [MulAction G X] where
  /-- The restricted fusion gauge. -/
  fusion : RestrictedFusionGauge G
  /-- The permutation one-cochain representing the scalar action gauge. -/
  action : G → PermutationCochains.representation G X ℂˣ
  /-- Normalization of the action one-cochain at the identity. -/
  action_one : action 1 = 0

namespace RestrictedScalarGauge

/-- The identity restricted scalar gauge. -/
def one : RestrictedScalarGauge G X where
  fusion := 1
  action := 0
  action_one := rfl

/-- Composition of restricted scalar gauges. -/
def mul (κ₁ κ₂ : RestrictedScalarGauge G X) : RestrictedScalarGauge G X where
  fusion := κ₁.fusion * κ₂.fusion
  action := κ₁.action + κ₂.action
  action_one := by simp [κ₁.action_one, κ₂.action_one]

/-- Inversion of a restricted scalar gauge. -/
def inv (κ : RestrictedScalarGauge G X) : RestrictedScalarGauge G X where
  fusion := κ.fusion⁻¹
  action := -κ.action
  action_one := by simp [κ.action_one]

instance : One (RestrictedScalarGauge G X) := ⟨one⟩
instance : Mul (RestrictedScalarGauge G X) := ⟨mul⟩
instance : Inv (RestrictedScalarGauge G X) := ⟨inv⟩

instance : Group (RestrictedScalarGauge G X) where
  mul_assoc κ₁ κ₂ κ₃ := by
    apply RestrictedScalarGauge.ext
    · exact mul_assoc κ₁.fusion κ₂.fusion κ₃.fusion
    · exact add_assoc κ₁.action κ₂.action κ₃.action
  one_mul κ := by
    apply RestrictedScalarGauge.ext
    · exact one_mul κ.fusion
    · exact zero_add κ.action
  mul_one κ := by
    apply RestrictedScalarGauge.ext
    · exact mul_one κ.fusion
    · exact add_zero κ.action
  inv_mul_cancel κ := by
    apply RestrictedScalarGauge.ext
    · exact inv_mul_cancel κ.fusion
    · exact neg_add_cancel κ.action

/-- The identity restricted scalar gauge acts trivially on permutation two-cochains. -/
@[simp]
theorem gauge_one (F : G × G → PermutationCochains.representation G X ℂˣ) :
    F + PermutationCochains.constCochain (G := G) (X := X)
        (1 : RestrictedScalarGauge G X).fusion.beta -
      groupCohomology.d₁₂ (PermutationCochains.representation G X ℂˣ)
        (1 : RestrictedScalarGauge G X).action = F := by
  change F + PermutationCochains.constCochain (G := G) (X := X) (1 : G × G → ℂˣ) -
    groupCohomology.d₁₂ (PermutationCochains.representation G X ℂˣ) 0 = F
  simp [PermutationCochains.constCochain_one]

/-- Restricted scalar gauges preserve normalized permutation two-cochains. -/
theorem isNormalized₂_gauge (κ : RestrictedScalarGauge G X)
    {F : G × G → PermutationCochains.representation G X ℂˣ}
    (hF : PermutationCochains.IsNormalized₂ F) :
    PermutationCochains.IsNormalized₂
      (F + PermutationCochains.constCochain (G := G) (X := X) κ.fusion.beta -
        groupCohomology.d₁₂ (PermutationCochains.representation G X ℂˣ) κ.action) :=
  hF.gauge κ.fusion.isInverseNormalized.1 κ.action_one

/-- Restricted scalar gauges transport `d₂₃ F = constCochain ω` along the
three-coboundary of the fusion gauge. -/
theorem d₂₃_gauge (κ : RestrictedScalarGauge G X)
    {F : G × G → PermutationCochains.representation G X ℂˣ} {ω : G × G × G → ℂˣ}
    (hF : groupCohomology.d₂₃ (PermutationCochains.representation G X ℂˣ) F =
      PermutationCochains.constCochain (G := G) (X := X) ω) :
    groupCohomology.d₂₃ (PermutationCochains.representation G X ℂˣ)
        (F + PermutationCochains.constCochain (G := G) (X := X) κ.fusion.beta -
          groupCohomology.d₁₂ (PermutationCochains.representation G X ℂˣ) κ.action) =
      PermutationCochains.constCochain (G := G) (X := X)
        ((fun p ↦ ((scalarRepresentationEquiv G).symm
          (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
            (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (κ.fusion.beta q))) p)).toMul) *
          ω) :=
  PermutationCochains.d₂₃_add_constCochain_sub_d₁₂ hF κ.fusion.beta κ.action

/-- Successive restricted scalar gauges compose via group multiplication. -/
theorem gauge_mul (κ₁ κ₂ : RestrictedScalarGauge G X)
    (F : G × G → PermutationCochains.representation G X ℂˣ) :
    (F + PermutationCochains.constCochain (G := G) (X := X) κ₁.fusion.beta -
        groupCohomology.d₁₂ (PermutationCochains.representation G X ℂˣ) κ₁.action) +
      PermutationCochains.constCochain (G := G) (X := X) κ₂.fusion.beta -
        groupCohomology.d₁₂ (PermutationCochains.representation G X ℂˣ) κ₂.action =
      F + PermutationCochains.constCochain (G := G) (X := X) (κ₁ * κ₂).fusion.beta -
        groupCohomology.d₁₂ (PermutationCochains.representation G X ℂˣ) (κ₁ * κ₂).action := by
  change (F + PermutationCochains.constCochain (G := G) (X := X) κ₁.fusion.beta -
      groupCohomology.d₁₂ (PermutationCochains.representation G X ℂˣ) κ₁.action) +
    PermutationCochains.constCochain (G := G) (X := X) κ₂.fusion.beta -
      groupCohomology.d₁₂ (PermutationCochains.representation G X ℂˣ) κ₂.action =
    F + PermutationCochains.constCochain (G := G) (X := X) (κ₁.fusion.beta * κ₂.fusion.beta) -
      groupCohomology.d₁₂ (PermutationCochains.representation G X ℂˣ) (κ₁.action + κ₂.action)
  rw [PermutationCochains.constCochain_mul, map_add]
  abel

/-- Applying a restricted scalar gauge and then its inverse is the identity
action on permutation two-cochains. -/
@[simp]
theorem gauge_inv (κ : RestrictedScalarGauge G X)
    (F : G × G → PermutationCochains.representation G X ℂˣ) :
    (F + PermutationCochains.constCochain (G := G) (X := X) κ.fusion.beta -
        groupCohomology.d₁₂ (PermutationCochains.representation G X ℂˣ) κ.action) +
      PermutationCochains.constCochain (G := G) (X := X) (κ⁻¹).fusion.beta -
        groupCohomology.d₁₂ (PermutationCochains.representation G X ℂˣ) (κ⁻¹).action = F := by
  rw [gauge_mul, mul_inv_cancel, gauge_one]

end RestrictedScalarGauge

end TNLean.Algebra
