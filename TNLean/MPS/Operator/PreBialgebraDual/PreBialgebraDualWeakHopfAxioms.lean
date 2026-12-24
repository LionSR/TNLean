/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.PreBialgebraDual.PreBialgebraDualAntipode
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Böhm–Nill–Szlachányi weak-Hopf axioms by duality

We formalize exact finite-dimensional duality on `PreBialgebraDual σ` for the remaining
Böhm–Nill–Szlachányi weak-Hopf algebra axioms:

* Weak comultiplicativity of the unit (both forms):
  `(Δ(1) ⊗ 1)(1 ⊗ Δ(1)) = Δ^{(2)}(1)` and `(1 ⊗ Δ(1))(Δ(1) ⊗ 1) = Δ^{(2)}(1)`.
* Weak multiplicativity of the counit (both forms):
  `ε(f g h) = ∑ ε(f g_{(1)}) ε(g_{(2)} h) = ∑ ε(f g_{(2)}) ε(g_{(1)} h)`.
* The third antipode axiom:
  `m^{(3)}((T ⊗ id ⊗ T) Δ^{(2)}(f)) = T(f)`.

We also supply letter-level reduction lemmas for `CompleteZipperFusionFamily` so finite witnesses
verify all axioms directly on matrix-unit generators.

## References

* Böhm--Nill--Szlachányi, J. Algebra 221 (1999), 385--438, Definition 2.1.
* Molnár et al., arXiv:2204.05940v1, Section 4.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker TensorProduct
open WithConv

noncomputable section

namespace MPOTensor

namespace PreBialgebraDual

section TripleDuality

variable {B : Type*} [Ring B] [Algebra ℂ B] [PreBialgebra ℂ B] [FiniteDimensional ℂ B]
variable (σ : PreBialgebraBoundaryStar B)

/-- Triple multiplication `(a ⊗ b) ⊗ c ↦ a * b * c` on a `ℂ`-algebra. -/
def mul₃ (A : Type*) [Ring A] [Algebra ℂ A] : (A ⊗[ℂ] A) ⊗[ℂ] A →ₗ[ℂ] A :=
  LinearMap.mul' ℂ A ∘ₗ (LinearMap.mul' ℂ A).rTensor A

@[simp] theorem mul₃_tmul {A : Type*} [Ring A] [Algebra ℂ A] (a b c : A) :
    mul₃ A ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c) = a * b * c := rfl

/-- Iterated comultiplication `Δ^{(2)} = (Δ ⊗ id) ∘ Δ : A →ₗ[ℂ] (A ⊗ A) ⊗ A`. -/
def comul₂ (A : Type*) [AddCommGroup A] [Module ℂ A] [Coalgebra ℂ A] :
    A →ₗ[ℂ] (A ⊗[ℂ] A) ⊗[ℂ] A :=
  (Coalgebra.comul (R := ℂ)).rTensor A ∘ₗ Coalgebra.comul (R := ℂ)

/-- Canonical triple tensor pairing `((H ⊗ H) ⊗ H) ≃ₗ[ℂ] Dual ℂ ((B ⊗ B) ⊗ B)`. -/
def tripleTensorEquiv :
    ((PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) ⊗[ℂ] PreBialgebraDual σ) ≃ₗ[ℂ]
      Module.Dual ℂ ((B ⊗[ℂ] B) ⊗[ℂ] B) :=
  (TensorProduct.congr (pairTensorEquiv σ) (dualEquiv σ)).trans
    (TensorProduct.dualDistribEquiv ℂ (B ⊗[ℂ] B) B)

@[simp] theorem tripleTensorEquiv_tmul (f g h : PreBialgebraDual σ) (x y z : B) :
    tripleTensorEquiv σ ((f ⊗ₜ[ℂ] g) ⊗ₜ[ℂ] h) ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) =
      f.toConv x * g.toConv y * h.toConv z := by
  simp [tripleTensorEquiv, mul_comm]

theorem tripleTensorEquiv_injective_ext
    {p q : (PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) ⊗[ℂ] PreBialgebraDual σ}
    (h : ∀ x y z : B,
      tripleTensorEquiv σ p ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) =
        tripleTensorEquiv σ q ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) : p = q :=
  (tripleTensorEquiv σ).injective <| TensorProduct.ext' fun ab z ↦ by
    induction ab using TensorProduct.inductionOn with
    | tmul x y => exact h x y z
    | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]

theorem tripleTensorEquiv_comul₂ (f : PreBialgebraDual σ) (x y z : B) :
    tripleTensorEquiv σ (comul₂ (PreBialgebraDual σ) f) ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) =
      f.toConv (x * y * z) := by
  have haux : ∀ p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ,
      tripleTensorEquiv σ ((Coalgebra.comul (R := ℂ)).rTensor _ p) ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) =
        pairTensorEquiv σ p ((x * y) ⊗ₜ[ℂ] z) := fun p ↦ by
    induction p using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul u v => simp [tripleTensorEquiv, pairTensorEquiv_comul, mul_comm]
  change tripleTensorEquiv σ ((Coalgebra.comul (R := ℂ)).rTensor _ (Coalgebra.comul f)) _ = _
  rw [haux, pairTensorEquiv_comul]

private theorem toConv_mul_mul (f g h : PreBialgebraDual σ) (x : B) :
    (f * g * h).toConv x =
      tripleTensorEquiv σ ((f ⊗ₜ[ℂ] g) ⊗ₜ[ℂ] h) (comul₂ B x) := by
  have h1 : ∀ t : B ⊗[ℂ] B,
      LinearMap.mul' ℂ ℂ (TensorProduct.map (f * g).toConv.ofConv h.toConv.ofConv t) =
        tripleTensorEquiv σ ((f ⊗ₜ[ℂ] g) ⊗ₜ[ℂ] h) ((Coalgebra.comul (R := ℂ)).rTensor B t) := by
    intro t; induction t using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.rTensor_tmul,
        toConv_mul]
      change LinearMap.mul' ℂ ℂ (TensorProduct.map f.toConv.ofConv g.toConv.ofConv
        (Coalgebra.comul a)) * h.toConv b = _
      induction Coalgebra.comul (R := ℂ) a using TensorProduct.inductionOn with
      | add _ _ hw₁ hw₂ => simp only [map_add, TensorProduct.add_tmul, add_mul, hw₁, hw₂]
      | tmul u v => simp
  rw [toConv_mul]; exact h1 (Coalgebra.comul x)

private theorem tripleTensorEquiv_mul_right (p q : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ)
    (x y z : B) :
    tripleTensorEquiv σ
        ((p ⊗ₜ[ℂ] (1 : PreBialgebraDual σ)) *
          (TensorProduct.assoc ℂ _ _ _).symm ((1 : PreBialgebraDual σ) ⊗ₜ[ℂ] q))
        ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) =
      LinearMap.mul' ℂ ℂ (TensorProduct.map
        (pairTensorEquiv σ p ∘ₗ TensorProduct.mk ℂ B B x)
        (pairTensorEquiv σ q ∘ₗ (TensorProduct.mk ℂ B B).flip z)
        (Coalgebra.comul y)) := by
  induction p using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ =>
    simp only [TensorProduct.add_tmul, add_mul, map_add, LinearMap.add_apply, h₁, h₂,
      LinearMap.add_comp, TensorProduct.map_add_left]
  | tmul u v =>
    induction q using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ =>
      simp only [TensorProduct.tmul_add, map_add, mul_add, LinearMap.add_apply, h₁, h₂,
        LinearMap.add_comp, TensorProduct.map_add_right]
    | tmul w r =>
      simp only [TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, tripleTensorEquiv_tmul, toConv_mul]
      change u.toConv x * LinearMap.mul' ℂ ℂ (TensorProduct.map v.toConv.ofConv w.toConv.ofConv
        (Coalgebra.comul y)) * r.toConv z = _
      induction Coalgebra.comul (R := ℂ) y using TensorProduct.inductionOn with
      | add _ _ hw₁ hw₂ => simp only [map_add, mul_add, add_mul, hw₁, hw₂]
      | tmul a b => simp; ring

private theorem tripleTensorEquiv_mul_left (p q : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ)
    (x y z : B) :
    tripleTensorEquiv σ
        ((TensorProduct.assoc ℂ _ _ _).symm ((1 : PreBialgebraDual σ) ⊗ₜ[ℂ] q) *
          (p ⊗ₜ[ℂ] (1 : PreBialgebraDual σ)))
        ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) =
      LinearMap.mul' ℂ ℂ (TensorProduct.map
        (pairTensorEquiv σ q ∘ₗ (TensorProduct.mk ℂ B B).flip z)
        (pairTensorEquiv σ p ∘ₗ TensorProduct.mk ℂ B B x)
        (Coalgebra.comul y)) := by
  induction p using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ =>
    simp only [TensorProduct.add_tmul, mul_add, map_add, LinearMap.add_apply, h₁, h₂,
      LinearMap.add_comp, TensorProduct.map_add_right]
  | tmul u v =>
    induction q using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ =>
      simp only [TensorProduct.tmul_add, map_add, add_mul, LinearMap.add_apply, h₁, h₂,
        LinearMap.add_comp, TensorProduct.map_add_left]
    | tmul w r =>
      simp only [TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, tripleTensorEquiv_tmul, toConv_mul]
      change u.toConv x * LinearMap.mul' ℂ ℂ (TensorProduct.map w.toConv.ofConv v.toConv.ofConv
        (Coalgebra.comul y)) * r.toConv z = _
      induction Coalgebra.comul (R := ℂ) y using TensorProduct.inductionOn with
      | add _ _ hw₁ hw₂ => simp only [map_add, mul_add, add_mul, hw₁, hw₂]
      | tmul a b => simp; ring

/-- Duality for weak comultiplicativity of the unit (first form, Böhm--Nill--Szlachányi Def. 2.1):
`(Δ(1) ⊗ 1)(1 ⊗ Δ(1)) = Δ^{(2)}(1)` on `PreBialgebraDual σ` iff `ε_B` satisfies the first weak
multiplicativity law on `B`. -/
theorem weakUnit_comul_left_iff :
    (Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ) ⊗ₜ[ℂ] (1 : PreBialgebraDual σ)) *
      (TensorProduct.assoc ℂ _ _ _).symm
        ((1 : PreBialgebraDual σ) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ)) =
      comul₂ (PreBialgebraDual σ) 1 ↔
    ∀ x y z : B,
      LinearMap.mul' ℂ ℂ (TensorProduct.map
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulLeft ℂ x)
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ z)
        (Coalgebra.comul y)) = Coalgebra.counit (R := ℂ) (x * y * z) := by
  have h1 : ∀ x : B,
      pairTensorEquiv σ (Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ)) ∘ₗ
        TensorProduct.mk ℂ B B x = Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulLeft ℂ x :=
    fun x ↦ LinearMap.ext fun a ↦ by simp [pairTensorEquiv_comul]
  have h2 : ∀ z : B,
      pairTensorEquiv σ (Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ)) ∘ₗ
        (TensorProduct.mk ℂ B B).flip z = Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ z :=
    fun z ↦ LinearMap.ext fun b ↦ by simp [pairTensorEquiv_comul]
  refine ⟨fun h x y z ↦ ?_, fun h ↦ tripleTensorEquiv_injective_ext σ fun x y z ↦ ?_⟩
  · have he := congrArg (fun t ↦ tripleTensorEquiv σ t ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) h
    rw [tripleTensorEquiv_mul_right, h1, h2, tripleTensorEquiv_comul₂] at he
    exact he
  · rw [tripleTensorEquiv_mul_right, h1, h2, tripleTensorEquiv_comul₂]
    exact h x y z

/-- Duality for weak comultiplicativity of the unit (second form, Böhm--Nill--Szlachányi Def. 2.1):
`(1 ⊗ Δ(1))(Δ(1) ⊗ 1) = Δ^{(2)}(1)` on `PreBialgebraDual σ` iff `ε_B` satisfies the second weak
multiplicativity law on `B`. -/
theorem weakUnit_comul_right_iff :
    (TensorProduct.assoc ℂ _ _ _).symm
        ((1 : PreBialgebraDual σ) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ)) *
      (Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ) ⊗ₜ[ℂ] (1 : PreBialgebraDual σ)) =
      comul₂ (PreBialgebraDual σ) 1 ↔
    ∀ x y z : B,
      LinearMap.mul' ℂ ℂ (TensorProduct.map
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ z)
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulLeft ℂ x)
        (Coalgebra.comul y)) = Coalgebra.counit (R := ℂ) (x * y * z) := by
  have h1 : ∀ x : B,
      pairTensorEquiv σ (Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ)) ∘ₗ
        TensorProduct.mk ℂ B B x = Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulLeft ℂ x :=
    fun x ↦ LinearMap.ext fun a ↦ by simp [pairTensorEquiv_comul]
  have h2 : ∀ z : B,
      pairTensorEquiv σ (Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ)) ∘ₗ
        (TensorProduct.mk ℂ B B).flip z = Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ z :=
    fun z ↦ LinearMap.ext fun b ↦ by simp [pairTensorEquiv_comul]
  refine ⟨fun h x y z ↦ ?_, fun h ↦ tripleTensorEquiv_injective_ext σ fun x y z ↦ ?_⟩
  · have he := congrArg (fun t ↦ tripleTensorEquiv σ t ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) h
    rw [tripleTensorEquiv_mul_left, h1, h2, tripleTensorEquiv_comul₂] at he
    exact he
  · rw [tripleTensorEquiv_mul_left, h1, h2, tripleTensorEquiv_comul₂]
    exact h x y z

private def leftEvalOfPair (f : PreBialgebraDual σ) (t : B ⊗[ℂ] B) :
    PreBialgebraDual σ →ₗ[ℂ] ℂ where
  toFun u := LinearMap.mul' ℂ ℂ (TensorProduct.map f.toConv.ofConv u.toConv.ofConv t)
  map_add' u₁ u₂ := by
    have hadd : (u₁ + u₂).toConv.ofConv = u₁.toConv.ofConv + u₂.toConv.ofConv := by
      rw [toConv_add]; rfl
    rw [hadd, TensorProduct.map_add_right, LinearMap.add_apply, map_add]
  map_smul' c u := by
    have hsm : (c • u).toConv.ofConv = c • u.toConv.ofConv := rfl
    rw [hsm, TensorProduct.map_smul_right, LinearMap.smul_apply, map_smul]; rfl

private def rightEvalOfPair (h : PreBialgebraDual σ) (t : B ⊗[ℂ] B) :
    PreBialgebraDual σ →ₗ[ℂ] ℂ where
  toFun v := LinearMap.mul' ℂ ℂ (TensorProduct.map v.toConv.ofConv h.toConv.ofConv t)
  map_add' v₁ v₂ := by
    have hadd : (v₁ + v₂).toConv.ofConv = v₁.toConv.ofConv + v₂.toConv.ofConv := by
      rw [toConv_add]; rfl
    rw [hadd, TensorProduct.map_add_left, LinearMap.add_apply, map_add]
  map_smul' c v := by
    have hsm : (c • v).toConv.ofConv = c • v.toConv.ofConv := rfl
    rw [hsm, TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul]; rfl

/-- Weak multiplicativity of the counit on `PreBialgebraDual σ` (first form,
Böhm--Nill--Szlachányi Def. 2.1): follows from weak comultiplicativity of `1_B` in `B`. -/
theorem weakCounit_mul_left_of_weakUnit_comul
    (h1 : (Coalgebra.comul (R := ℂ) (1 : B) ⊗ₜ[ℂ] (1 : B)) *
        (TensorProduct.assoc ℂ B B B).symm ((1 : B) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : B)) =
      comul₂ B 1)
    (f g h : PreBialgebraDual σ) :
    LinearMap.mul' ℂ ℂ (TensorProduct.map
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulLeft ℂ f)
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ h)
        (Coalgebra.comul g)) =
      Coalgebra.counit (R := ℂ) (f * g * h) := by
  have haux : ∀ (t₁ t₂ : B ⊗[ℂ] B),
      LinearMap.mul' ℂ ℂ (TensorProduct.map
          (leftEvalOfPair σ f t₁) (rightEvalOfPair σ h t₂) (Coalgebra.comul g)) =
        tripleTensorEquiv σ ((f ⊗ₜ[ℂ] g) ⊗ₜ[ℂ] h)
          ((t₁ ⊗ₜ[ℂ] (1 : B)) * (TensorProduct.assoc ℂ B B B).symm ((1 : B) ⊗ₜ[ℂ] t₂)) := by
    intro t₁ t₂
    induction t₁ using TensorProduct.inductionOn with
    | add s₁ s₂ hs₁ hs₂ =>
      have hL : leftEvalOfPair σ f (s₁ + s₂) = leftEvalOfPair σ f s₁ + leftEvalOfPair σ f s₂ :=
        LinearMap.ext fun u ↦ by simp [leftEvalOfPair]
      rw [hL, TensorProduct.map_add_left, LinearMap.add_apply, map_add, hs₁, hs₂,
        TensorProduct.add_tmul, add_mul, map_add]
    | tmul a b =>
      induction t₂ using TensorProduct.inductionOn with
      | add s₁ s₂ hs₁ hs₂ =>
        have hR : rightEvalOfPair σ h (s₁ + s₂) =
            rightEvalOfPair σ h s₁ + rightEvalOfPair σ h s₂ :=
          LinearMap.ext fun v ↦ by simp [rightEvalOfPair]
        rw [hR, TensorProduct.map_add_right, LinearMap.add_apply, map_add, hs₁, hs₂,
          TensorProduct.tmul_add, map_add, mul_add, map_add]
      | tmul c d =>
        have hp : ∀ p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ,
            LinearMap.mul' ℂ ℂ (TensorProduct.map (leftEvalOfPair σ f (a ⊗ₜ[ℂ] b))
                (rightEvalOfPair σ h (c ⊗ₜ[ℂ] d)) p) =
              f.toConv a * pairTensorEquiv σ p (b ⊗ₜ[ℂ] c) * h.toConv d := fun p ↦ by
          induction p using TensorProduct.inductionOn with
          | add _ _ hp₁ hp₂ => simp only [map_add, LinearMap.add_apply, hp₁, hp₂]; ring
          | tmul u v => simp [leftEvalOfPair, rightEvalOfPair]; ring
        rw [hp, pairTensorEquiv_comul, TensorProduct.assoc_symm_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul, tripleTensorEquiv_tmul]
  have hL₁ : leftEvalOfPair σ f (Coalgebra.comul (R := ℂ) (1 : B)) =
      Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulLeft ℂ f :=
    LinearMap.ext fun u ↦ by change (f * u).toConv 1 = _; rfl
  have hR₂ : rightEvalOfPair σ h (Coalgebra.comul (R := ℂ) (1 : B)) =
      Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ h :=
    LinearMap.ext fun v ↦ by change (v * h).toConv 1 = _; rfl
  rw [← hL₁, ← hR₂, haux, h1]
  exact (toConv_mul_mul σ f g h 1).symm

/-- Weak multiplicativity of the counit on `PreBialgebraDual σ` (second form,
Böhm--Nill--Szlachányi Def. 2.1): follows from swapped weak comultiplicativity of `1_B`. -/
theorem weakCounit_mul_right_of_weakUnit_comul
    (h1 : (TensorProduct.assoc ℂ B B B).symm ((1 : B) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : B)) *
        (Coalgebra.comul (R := ℂ) (1 : B) ⊗ₜ[ℂ] (1 : B)) =
      comul₂ B 1)
    (f g h : PreBialgebraDual σ) :
    LinearMap.mul' ℂ ℂ (TensorProduct.map
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ h)
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulLeft ℂ f)
        (Coalgebra.comul g)) =
      Coalgebra.counit (R := ℂ) (f * g * h) := by
  have haux : ∀ (t₁ t₂ : B ⊗[ℂ] B),
      LinearMap.mul' ℂ ℂ (TensorProduct.map
          (rightEvalOfPair σ h t₂) (leftEvalOfPair σ f t₁) (Coalgebra.comul g)) =
        tripleTensorEquiv σ ((f ⊗ₜ[ℂ] g) ⊗ₜ[ℂ] h)
          ((TensorProduct.assoc ℂ B B B).symm ((1 : B) ⊗ₜ[ℂ] t₂) * (t₁ ⊗ₜ[ℂ] (1 : B))) := by
    intro t₁ t₂
    induction t₁ using TensorProduct.inductionOn with
    | add s₁ s₂ hs₁ hs₂ =>
      have hL : leftEvalOfPair σ f (s₁ + s₂) = leftEvalOfPair σ f s₁ + leftEvalOfPair σ f s₂ :=
        LinearMap.ext fun u ↦ by simp [leftEvalOfPair]
      rw [hL, TensorProduct.map_add_right, LinearMap.add_apply, map_add, hs₁, hs₂,
        TensorProduct.add_tmul, mul_add, map_add]
    | tmul a b =>
      induction t₂ using TensorProduct.inductionOn with
      | add s₁ s₂ hs₁ hs₂ =>
        have hR : rightEvalOfPair σ h (s₁ + s₂) =
            rightEvalOfPair σ h s₁ + rightEvalOfPair σ h s₂ :=
          LinearMap.ext fun v ↦ by simp [rightEvalOfPair]
        rw [hR, TensorProduct.map_add_left, LinearMap.add_apply, map_add, hs₁, hs₂,
          TensorProduct.tmul_add, map_add, add_mul, map_add]
      | tmul c d =>
        have hp : ∀ p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ,
            LinearMap.mul' ℂ ℂ (TensorProduct.map (rightEvalOfPair σ h (c ⊗ₜ[ℂ] d))
                (leftEvalOfPair σ f (a ⊗ₜ[ℂ] b)) p) =
              f.toConv a * pairTensorEquiv σ p (c ⊗ₜ[ℂ] b) * h.toConv d := fun p ↦ by
          induction p using TensorProduct.inductionOn with
          | add _ _ hp₁ hp₂ => simp only [map_add, LinearMap.add_apply, hp₁, hp₂]; ring
          | tmul u v => simp [leftEvalOfPair, rightEvalOfPair]; ring
        rw [hp, pairTensorEquiv_comul, TensorProduct.assoc_symm_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul, tripleTensorEquiv_tmul]
  have hL₁ : leftEvalOfPair σ f (Coalgebra.comul (R := ℂ) (1 : B)) =
      Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulLeft ℂ f :=
    LinearMap.ext fun u ↦ by change (f * u).toConv 1 = _; rfl
  have hR₂ : rightEvalOfPair σ h (Coalgebra.comul (R := ℂ) (1 : B)) =
      Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ h :=
    LinearMap.ext fun v ↦ by change (v * h).toConv 1 = _; rfl
  rw [← hL₁, ← hR₂, haux, h1]
  exact (toConv_mul_mul σ f g h 1).symm

/-- Duality for the third weak-Hopf antipode axiom `m^{(3)}((T ⊗ id ⊗ T) Δ^{(2)}(f)) = T(f)`
(Böhm--Nill--Szlachányi Def. 2.1). -/
theorem thirdAntipode_dualMapOfEnd_iff (S : B →ₗ[ℂ] B) :
    (∀ f : PreBialgebraDual σ,
      mul₃ (PreBialgebraDual σ)
        (TensorProduct.map (TensorProduct.map (dualMapOfEnd σ S) LinearMap.id)
          (dualMapOfEnd σ S) (comul₂ (PreBialgebraDual σ) f)) =
        dualMapOfEnd σ S f) ↔
      (∀ x : B,
        mul₃ B (TensorProduct.map (TensorProduct.map S LinearMap.id) S (comul₂ B x)) = S x) := by
  have heval : ∀ (f : PreBialgebraDual σ) (x : B),
      (mul₃ (PreBialgebraDual σ)
        (TensorProduct.map (TensorProduct.map (dualMapOfEnd σ S) LinearMap.id)
          (dualMapOfEnd σ S) (comul₂ (PreBialgebraDual σ) f))).toConv x =
      f.toConv (mul₃ B (TensorProduct.map (TensorProduct.map S LinearMap.id) S (comul₂ B x))) := by
    intro f x
    have h1 : ∀ t : (PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) ⊗[ℂ] PreBialgebraDual σ,
        (mul₃ (PreBialgebraDual σ)
          (TensorProduct.map (TensorProduct.map (dualMapOfEnd σ S) LinearMap.id)
            (dualMapOfEnd σ S) t)).toConv x =
        tripleTensorEquiv σ t
          (TensorProduct.map (TensorProduct.map S LinearMap.id) S (comul₂ B x)) := by
      intro t; induction t using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ =>
        simp only [map_add, toConv_add, WithConv.ofConv_add, LinearMap.add_apply, h₁, h₂]
      | tmul ab w =>
        induction ab using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ =>
          simp only [TensorProduct.add_tmul, map_add, toConv_add, WithConv.ofConv_add,
            LinearMap.add_apply, h₁, h₂]
        | tmul u v =>
          rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, mul₃_tmul,
            toConv_mul_mul]
          induction comul₂ B x using TensorProduct.inductionOn with
          | add _ _ hc₁ hc₂ => simp only [map_add, hc₁, hc₂]
          | tmul xy c =>
            induction xy using TensorProduct.inductionOn with
            | add _ _ hc₁ hc₂ => simp only [TensorProduct.add_tmul, map_add, hc₁, hc₂]
            | tmul a b => simp
    rw [h1]
    induction comul₂ B x using TensorProduct.inductionOn with
    | add _ _ hc₁ hc₂ => simp only [map_add, hc₁, hc₂]
    | tmul xy c =>
      induction xy using TensorProduct.inductionOn with
      | add _ _ hc₁ hc₂ => simp only [TensorProduct.add_tmul, map_add, hc₁, hc₂]
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, mul₃_tmul, tripleTensorEquiv_comul₂]
  exact ⟨fun h x ↦ (Module.evalEquiv ℂ B).injective <| LinearMap.ext fun φ ↦ by
      have hf := congrArg (fun g : PreBialgebraDual σ ↦ g.toConv x) (h ⟨WithConv.toConv φ⟩)
      rwa [heval, dualMapOfEnd_apply] at hf,
    fun hS f ↦ ext fun x ↦ by rw [heval, dualMapOfEnd_apply, hS x]⟩

/-- Non-unitality of `Δ_H(1_H)` on `PreBialgebraDual σ` from a pair `x, y ∈ B` witnessing
`ε_B(x y) ≠ ε_B(x) ε_B(y)`. -/
theorem comul_one_ne_tmul_of_counit_mul_ne (x y : B)
    (h : Coalgebra.counit (R := ℂ) (x * y) ≠
      Coalgebra.counit (R := ℂ) x * Coalgebra.counit (R := ℂ) y) :
    Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ) ≠ 1 ⊗ₜ[ℂ] 1 := fun h1 ↦ by
  have he := congrArg (fun p ↦ pairTensorEquiv σ p (x ⊗ₜ[ℂ] y)) h1
  rw [pairTensorEquiv_comul, pairTensorEquiv_tmul] at he
  exact h he

/-- Weak comultiplicativity of `1_B` (both forms) whenever `Δ_B(1_B) = L₀ ⊗ L₀ + L₃ ⊗ L₃` for two
orthogonal group-like idempotents `L₀, L₃` in a complex pre-bialgebra `B`. -/
theorem weakUnit_comul_of_two_orth_idempotents
    {A : Type*} [Ring A] [Algebra ℂ A] [PreBialgebra ℂ A] (L₀ L₃ : A)
    (h1 : Coalgebra.comul (R := ℂ) (1 : A) = L₀ ⊗ₜ[ℂ] L₀ + L₃ ⊗ₜ[ℂ] L₃)
    (hΔ₀ : Coalgebra.comul (R := ℂ) L₀ = L₀ ⊗ₜ[ℂ] L₀)
    (hΔ₃ : Coalgebra.comul (R := ℂ) L₃ = L₃ ⊗ₜ[ℂ] L₃)
    (h00 : L₀ * L₀ = L₀) (h33 : L₃ * L₃ = L₃) (h03 : L₀ * L₃ = 0) (h30 : L₃ * L₀ = 0) :
    ((Coalgebra.comul (R := ℂ) (1 : A) ⊗ₜ[ℂ] (1 : A)) *
        (TensorProduct.assoc ℂ A A A).symm ((1 : A) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : A)) =
      comul₂ A 1) ∧
    ((TensorProduct.assoc ℂ A A A).symm ((1 : A) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : A)) *
        (Coalgebra.comul (R := ℂ) (1 : A) ⊗ₜ[ℂ] (1 : A)) =
      comul₂ A 1) := by
  have hcom : comul₂ A 1 = (L₀ ⊗ₜ[ℂ] L₀) ⊗ₜ[ℂ] L₀ + (L₃ ⊗ₜ[ℂ] L₃) ⊗ₜ[ℂ] L₃ := by
    simp only [comul₂, LinearMap.comp_apply, h1, map_add, LinearMap.rTensor_tmul, hΔ₀, hΔ₃]
  constructor
  · rw [h1, hcom]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
      TensorProduct.assoc_symm_tmul, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, h00, h33, h03, h30, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
      add_zero, zero_add]
  · rw [h1, hcom]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
      TensorProduct.assoc_symm_tmul, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, h00, h33, h03, h30, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
      add_zero, zero_add]

end TripleDuality

end PreBialgebraDual

namespace CompleteZipperFusionFamily

section LetterReduction

variable {r d : ℕ} (Fus : CompleteZipperFusionFamily (Fin r) (Fin d))
variable {ε : Fus.BoundarySpace →ₗ[ℂ] ℂ}
variable {hε : ∀ i k : Fin d, ε (Fus.letter i k) = if i = k then 1 else 0}
variable (σ : PreBialgebraBoundaryStar (Fus.BoundaryPreBialgebra ε hε))

/-- Letter-level criterion for the third antipode axiom on `PreBialgebraDual σ`. -/
theorem thirdAntipode_of_letter
    (h : ∀ i k : Fin d,
      PreBialgebraDual.mul₃ _
        (TensorProduct.map (TensorProduct.map (Fus.boundaryAntipodeLike σ) LinearMap.id)
          (Fus.boundaryAntipodeLike σ)
          (PreBialgebraDual.comul₂ _
            (BoundaryPreBialgebra.letter (ε := ε) (hε := hε) i k))) =
        Fus.boundaryAntipodeLike σ (BoundaryPreBialgebra.letter i k)) :
    ∀ f : PreBialgebraDual σ,
      PreBialgebraDual.mul₃ _
        (TensorProduct.map (TensorProduct.map (Fus.dualAntipode σ) LinearMap.id)
          (Fus.dualAntipode σ) (PreBialgebraDual.comul₂ _ f)) = Fus.dualAntipode σ f :=
  (PreBialgebraDual.thirdAntipode_dualMapOfEnd_iff σ (Fus.boundaryAntipodeLike σ)).2 fun X ↦
    LinearMap.congr_fun
      (LinearMap.ext_on_range BoundaryPreBialgebra.span_letter_eq_top fun ⟨i, k⟩ ↦ h i k :
        PreBialgebraDual.mul₃ _ ∘ₗ
          TensorProduct.map (TensorProduct.map (Fus.boundaryAntipodeLike σ) LinearMap.id)
            (Fus.boundaryAntipodeLike σ) ∘ₗ
          PreBialgebraDual.comul₂ _ = Fus.boundaryAntipodeLike σ) X

/-- Letter-level criterion for weak comultiplicativity of `1_H` (first form) on
`PreBialgebraDual σ`. -/
theorem weakUnit_comul_left_of_letter
    (h : ∀ i₁ k₁ i₂ k₂ i₃ k₃ : Fin d,
      LinearMap.mul' ℂ ℂ (TensorProduct.map
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulLeft ℂ
          (BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i₁ k₁))
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ
          (BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i₃ k₃))
        (Coalgebra.comul
          (BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i₂ k₂))) =
      Coalgebra.counit (R := ℂ)
        (BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i₁ k₁ *
          BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i₂ k₂ *
          BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i₃ k₃)) :
    (Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ) ⊗ₜ[ℂ] (1 : PreBialgebraDual σ)) *
      (TensorProduct.assoc ℂ _ _ _).symm
        ((1 : PreBialgebraDual σ) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ)) =
      PreBialgebraDual.comul₂ (PreBialgebraDual σ) 1 := by
  refine (PreBialgebraDual.weakUnit_comul_left_iff σ).2 fun x y z ↦ ?_
  have hspan : ∀ w : Fus.BoundaryPreBialgebra ε hε,
      w ∈ Submodule.span ℂ (Set.range (fun p : Fin d × Fin d ↦
        BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) p.1 p.2)) := fun w ↦ by
    rw [BoundaryPreBialgebra.span_letter_eq_top]; trivial
  have h1 : ∀ (x z : Fus.BoundaryPreBialgebra ε hε),
      (∀ i₂ k₂ : Fin d,
        LinearMap.mul' ℂ ℂ (TensorProduct.map
          (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulLeft ℂ x)
          (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ z)
          (Coalgebra.comul
            (BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i₂ k₂))) =
        Coalgebra.counit (R := ℂ)
          (x * BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i₂ k₂ * z)) →
      LinearMap.mul' ℂ ℂ (TensorProduct.map
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulLeft ℂ x)
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ z) (Coalgebra.comul y)) =
      Coalgebra.counit (R := ℂ) (x * y * z) := by
    intro x z hy
    induction hspan y using Submodule.span_induction with
    | mem _ hmem => rcases hmem with ⟨⟨i₂, k₂⟩, rfl⟩; exact hy i₂ k₂
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ => simp [map_add, mul_add, add_mul, ih₁, ih₂]
    | smul c y₁ _ ih => simp [map_smul, ih]
  refine h1 x z fun i₂ k₂ ↦ ?_
  induction hspan x using Submodule.span_induction with
  | zero =>
    have hL : Coalgebra.counit (R := ℂ) ∘ₗ
        LinearMap.mulLeft ℂ (0 : Fus.BoundaryPreBialgebra ε hε) = 0 :=
      LinearMap.ext fun _ ↦ by simp
    rw [hL, TensorProduct.map_zero_left]; simp
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    have hL : Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulLeft ℂ (x₁ + x₂) =
        Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulLeft ℂ x₁ +
        Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulLeft ℂ x₂ :=
      LinearMap.ext fun _ ↦ by simp [add_mul]
    rw [hL, TensorProduct.map_add_left, LinearMap.add_apply, map_add, ih₁, ih₂, add_mul, add_mul,
      map_add]
  | smul c x₁ _ ih =>
    have hL : Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulLeft ℂ (c • x₁) =
        c • (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulLeft ℂ x₁) :=
      LinearMap.ext fun _ ↦ by simp
    rw [hL, TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul, ih, smul_mul_assoc,
      smul_mul_assoc, map_smul]
  | mem _ hmemx =>
    rcases hmemx with ⟨⟨i₁, k₁⟩, rfl⟩
    induction hspan z using Submodule.span_induction with
    | mem _ hmemz => rcases hmemz with ⟨⟨i₃, k₃⟩, rfl⟩; exact h i₁ k₁ i₂ k₂ i₃ k₃
    | zero =>
      have hR : Coalgebra.counit (R := ℂ) ∘ₗ
          LinearMap.mulRight ℂ (0 : Fus.BoundaryPreBialgebra ε hε) = 0 :=
        LinearMap.ext fun _ ↦ by simp
      rw [hR, TensorProduct.map_zero_right]; simp
    | add z₁ z₂ _ _ ih₁ ih₂ =>
      have hR : Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ (z₁ + z₂) =
          Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ z₁ +
          Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ z₂ :=
        LinearMap.ext fun _ ↦ by simp [mul_add]
      rw [hR, TensorProduct.map_add_right, LinearMap.add_apply, map_add, ih₁, ih₂, mul_add, map_add]
    | smul c z₁ _ ih =>
      have hR : Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ (c • z₁) =
          c • (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ z₁) :=
        LinearMap.ext fun _ ↦ by simp
      rw [hR, TensorProduct.map_smul_right, LinearMap.smul_apply, map_smul, ih, mul_smul_comm,
        map_smul]

/-- When `B` is cocommutative on letter generators, the first weak-unit law on `PreBialgebraDual σ`
implies the second (swapped) weak-unit law. -/
theorem weakUnit_comul_right_of_cocommutative
    (hL : (Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ) ⊗ₜ[ℂ] (1 : PreBialgebraDual σ)) *
        (TensorProduct.assoc ℂ _ _ _).symm
          ((1 : PreBialgebraDual σ) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ)) =
      PreBialgebraDual.comul₂ (PreBialgebraDual σ) 1)
    (hcomm : ∀ i k : Fin d,
      TensorProduct.comm ℂ _ _ (Coalgebra.comul (R := ℂ)
        (BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i k)) =
      Coalgebra.comul (BoundaryPreBialgebra.letter i k)) :
    (TensorProduct.assoc ℂ _ _ _).symm
        ((1 : PreBialgebraDual σ) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ)) *
      (Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ) ⊗ₜ[ℂ] (1 : PreBialgebraDual σ)) =
      PreBialgebraDual.comul₂ (PreBialgebraDual σ) 1 := by
  have hL' := (PreBialgebraDual.weakUnit_comul_left_iff σ).1 hL
  refine (PreBialgebraDual.weakUnit_comul_right_iff σ).2 fun x y z ↦ ?_
  have hy : TensorProduct.comm ℂ _ _ (Coalgebra.comul (R := ℂ) y) = Coalgebra.comul y :=
    LinearMap.congr_fun
      (LinearMap.ext_on_range BoundaryPreBialgebra.span_letter_eq_top fun ⟨i, k⟩ ↦ hcomm i k :
        (TensorProduct.comm ℂ _ _).toLinearMap ∘ₗ Coalgebra.comul (R := ℂ) =
          Coalgebra.comul (R := ℂ)) y
  rw [← hL' x y z]
  conv_lhs => rw [← hy]
  induction Coalgebra.comul (R := ℂ) y using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul a b => simp [mul_comm]

end LetterReduction

end CompleteZipperFusionFamily

end MPOTensor
