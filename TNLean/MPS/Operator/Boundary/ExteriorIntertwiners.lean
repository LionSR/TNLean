/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# Restriction to the exterior of an interval

Let `D → B` be the observables outside a hole inside all observables.
Insert a localized `D`-bimodule `L` into a `B`-bimodule `W`. Two finite
frames and a coordinate identity in `W` let us extend *every* two-sided
intertwiner on `L` to a unique one on `W`.

In the application these are the local unions of interval algebras and
correspondences. The frame hypothesis is verified by a matrix calculation
on the two exterior intervals. The coefficient algebra can be an algebra of
bounded operators, but no operator topology is needed for the frame argument.
-/

@[expose] public section

noncomputable section

open MulOpposite

namespace MPOTensor

variable {K D B R L W : Type*} [Field K]
  [Ring D] [Algebra K D] [Ring B] [Algebra K B] [Ring R] [Algebra K R]
  [AddCommGroup L] [Module K L] [Module D L] [Module Dᵐᵒᵖ L]
  [AddCommGroup W] [Module K W] [Module B W] [Module Bᵐᵒᵖ W]

/-- Coefficients respecting both module actions, using `σ` on the left and `π` on the right. -/
def fieldSpace (σ π : B →ₐ[K] R) (W : Type*) [AddCommGroup W] [Module K W]
    [Module B W] [Module Bᵐᵒᵖ W] : Submodule K (W →ₗ[K] R) where
  carrier := {f | ∀ a x b, f (op b • a • x) = σ a * f x * π b}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg a x b
    simp only [LinearMap.add_apply, hf a x b, hg a x b, mul_add, add_mul]
  smul_mem' := by
    intro c f hf a x b
    simp only [LinearMap.smul_apply, hf a x b, mul_smul_comm, smul_mul_assoc]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Coordinates of the two-sided induction of a boundary input. The points
`b i` are a right frame over the exterior algebra and `x j` a right frame
for the input. Their products in `W` have the indicated coordinates. -/
structure ExteriorFrame (ρ : D →ₐ[K] B) (J : L →ₗ[K] W)
    (ι κ : Type*) [Fintype ι] [Fintype κ] where
  /-- The insertion respects both actions of the exterior. -/
  insert : ∀ a v c, J (op c • a • v) = op (ρ c) • ρ a • J v
  /-- Observables generating the full algebra over its exterior. -/
  b : ι → B
  /-- Coordinates of the observables. -/
  p : ι → B → D
  /-- Resolve any observable. -/
  algebra_sum : ∀ a, ∑ i, b i * ρ (p i a) = a
  /-- Boundary inputs. -/
  x : κ → L
  /-- Coordinates of the inputs. -/
  q : κ → L → D
  /-- Resolve any input. -/
  input_sum : ∀ v, ∑ j, op (q j v) • x j = v
  /-- The combined coordinates on the induced correspondence. -/
  coeff : ι → κ → W →ₗ[K] B
  /-- Values on elementary insertions. -/
  coeff_insert : ∀ i j a v c, coeff i j (op c • a • J v) = ρ (q j (p i a • v)) * c
  /-- Reconstruction from the combined coordinates. -/
  sum_coeff : ∀ w, ∑ i, ∑ j, op (coeff i j w) • b i • J (x j) = w

namespace ExteriorFrame

variable {ρ : D →ₐ[K] B} {J : L →ₗ[K] W} (E : ExteriorFrame ρ J ι κ)
  (σ π : B →ₐ[K] R)

include E

/-- Restriction along the insertion. -/
def restrict : fieldSpace σ π W →ₗ[K] fieldSpace (σ.comp ρ) (π.comp ρ) L where
  toFun f := ⟨f.val.comp J, fun a x c ↦ by
    rw [LinearMap.comp_apply, E.insert, f.property, LinearMap.comp_apply]
    rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def liftField (S : L →ₗ[K] R) : W →ₗ[K] R where
  toFun w := ∑ i, ∑ j, σ (E.b i) * S (E.x j) * π (E.coeff i j w)
  map_add' := by
    intro u v
    simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c u
    simp only [map_smul, mul_smul_comm, Finset.smul_sum, RingHom.id_apply]

private theorem liftField_insert {S : L →ₗ[K] R}
    (hS : S ∈ fieldSpace (σ.comp ρ) (π.comp ρ) L) (a : B) (v : L) (c : B) :
    E.liftField σ π S (op c • a • J v) = σ a * S v * π c := by
  have hr (x : L) (d : D) : S (op d • x) = S x * π (ρ d) := by
    simpa using hS 1 x d
  have hl (d : D) : S (d • v) = σ (ρ d) * S v := by
    simpa using hS d v 1
  change ∑ i, ∑ j, σ (E.b i) * S (E.x j) * π (E.coeff i j (op c • a • J v)) = _
  calc
    _ = ∑ i, σ (E.b i) * S (E.p i a • v) * π c := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← E.input_sum (E.p i a • v), map_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [E.coeff_insert, map_mul, hr]
      simp only [mul_assoc]
    _ = _ := by
      simp_rw [hl, ← mul_assoc, ← map_mul]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, E.algebra_sum]

variable [SMulCommClass B Bᵐᵒᵖ W]

private theorem liftField_mem {S : L →ₗ[K] R}
    (hS : S ∈ fieldSpace (σ.comp ρ) (π.comp ρ) L) :
    E.liftField σ π S ∈ fieldSpace σ π W := by
  intro a w c
  conv_lhs => rw [← E.sum_coeff w]
  conv_rhs => rw [← E.sum_coeff w]
  simp only [Finset.smul_sum, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_comm a (op _), smul_smul, smul_smul, ← op_mul,
    E.liftField_insert σ π hS, E.liftField_insert σ π hS, map_mul, map_mul]
  simp only [mul_assoc]

/-- Every exterior intertwiner extends uniquely. In particular this identifies
the full spaces of fields, even for different input and output representations. -/
theorem restrict_bijective : Function.Bijective (E.restrict σ π) := by
  constructor
  · intro f g h
    have hf (v) : f.val (J v) = g.val (J v) :=
      congrArg (fun S ↦ S.val v) h
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    rw [← E.sum_coeff w, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [f.property, g.property, hf]
  · intro S
    refine ⟨⟨E.liftField σ π S.val, E.liftField_mem σ π S.property⟩, ?_⟩
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change E.liftField σ π S.val (J v) = S.val v
    simpa using E.liftField_insert σ π S.property 1 v 1

end ExteriorFrame

/-- Without an extra input line, evaluation on the unit insertion
identifies fields with arbitrary operators intertwining the exterior.
The two representations can be different. -/
theorem ExteriorFrame.intertwines_iff_existsUnique [SMulCommClass B Bᵐᵒᵖ W]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : D →ₐ[K] B} {J : D →ₗ[K] W} (E : ExteriorFrame ρ J ι κ)
    (σ π : B →ₐ[K] R) (r : R) :
    (∀ d, σ (ρ d) * r = r * π (ρ d)) ↔
      ∃! T : fieldSpace σ π W, T.val (J 1) = r := by
  have left (F : fieldSpace (σ.comp ρ) (π.comp ρ) D) (d : D) :
      F.val d = σ (ρ d) * F.val 1 := by
    simpa [op_smul_eq_mul, smul_eq_mul] using F.property d 1 1
  constructor
  · intro hr
    let S : D →ₗ[K] R :=
      { toFun := fun a ↦ σ (ρ a) * r
        map_add' := fun a b ↦ by simp [add_mul]
        map_smul' := fun c a ↦ by simp }
    have hS : S ∈ fieldSpace (σ.comp ρ) (π.comp ρ) D := by
      intro a x b
      change σ (ρ (a * x * b)) * r = σ (ρ a) * (σ (ρ x) * r) * π (ρ b)
      simp only [map_mul, mul_assoc, hr b]
    obtain ⟨T, hT⟩ := (E.restrict_bijective σ π).2 ⟨S, hS⟩
    refine ⟨T, ?_, fun F hF ↦ ?_⟩
    · have h := congrArg (fun f ↦ f.val 1) hT
      change T.val (J 1) = σ (ρ 1) * r at h
      simpa using h
    · apply (E.restrict_bijective σ π).1
      rw [hT]
      apply Subtype.ext
      apply LinearMap.ext
      intro d
      rw [left]
      change σ (ρ d) * F.val (J 1) = σ (ρ d) * r
      rw [hF]
  · rintro ⟨T, rfl, _⟩ d
    have h := (left (E.restrict σ π T) d).symm
    refine h.trans ?_
    simpa [op_smul_eq_mul, smul_eq_mul] using! (E.restrict σ π T).property 1 1 d

end MPOTensor
