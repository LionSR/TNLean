/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.PreBialgebraDual.PreBialgebraDualWeakHopf
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Antipode axioms for the dual fusion pre-bialgebra

We characterize C\*-weak-Hopf antipode axioms for the dual pre-bialgebra `H = PreBialgebraDual σ`
of a `CompleteZipperFusionFamily`, with candidate antipode `T = dualAntipode σ` (dual to
`S(X) = (σ X)ᴴ`), weak-Hopf target and source counits `ε_t`, `ε_s`, and unit-block trace
functional `Ω_{e₀}(X) = tr(X e₀)`.

## References

* Molnár et al., arXiv:2204.05940v1, Definitions 3.1, 4.1, and 5.8; Section 4; Section 6.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 and Appendix B, lines 2463--2466.
* Böhm--Nill--Szlachányi, J. Algebra 221 (1999), 385--438, Definitions 2.1 and 3.1.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker TensorProduct
open WithConv

noncomputable section

namespace MPOTensor

/-! ### Generic duality for antipodes and weak-Hopf counits -/

/-- Every boundary star involution preserves the unit, from involutivity and multiplicativity. -/
theorem PreBialgebraBoundaryStar.map_one {B : Type*} [Ring B] [Algebra ℂ B] [PreBialgebra ℂ B]
    (σ : PreBialgebraBoundaryStar B) : σ.equiv 1 = 1 := by
  have h := σ.map_mul (σ.equiv 1) 1
  rw [mul_one, σ.involutive 1] at h; simpa using h.symm

namespace PreBialgebraDual

section GenericDuality

variable {B : Type*} [Ring B] [Algebra ℂ B] [PreBialgebra ℂ B] [FiniteDimensional ℂ B]
variable (σ : PreBialgebraBoundaryStar B)

/-- Weak-Hopf target counit `ε_t(a) = ∑ ε(1_(1) * a) • 1_(2)`
(Böhm--Nill--Szlachányi Def. 2.1). -/
def targetCounitMap (A : Type*) [Ring A] [Algebra ℂ A] [PreBialgebra ℂ A] : A →ₗ[ℂ] A :=
  (TensorProduct.lid ℂ A).toLinearMap ∘ₗ
    (Coalgebra.counit (R := ℂ) (A := A)).rTensor A ∘ₗ
    LinearMap.mulLeft ℂ (Coalgebra.comul (R := ℂ) (1 : A)) ∘ₗ
    ((TensorProduct.mk ℂ A A).flip 1)

/-- Weak-Hopf source counit `ε_s(a) = ∑ 1_(1) • ε(a * 1_(2))`
(Böhm--Nill--Szlachányi Def. 2.1). -/
def sourceCounitMap (A : Type*) [Ring A] [Algebra ℂ A] [PreBialgebra ℂ A] : A →ₗ[ℂ] A :=
  (TensorProduct.rid ℂ A).toLinearMap ∘ₗ
    (Coalgebra.counit (R := ℂ) (A := A)).lTensor A ∘ₗ
    LinearMap.mulRight ℂ (Coalgebra.comul (R := ℂ) (1 : A)) ∘ₗ TensorProduct.mk ℂ A A 1

theorem targetCounitMap_eq_counit_smul_one {A : Type*} [Ring A] [Algebra ℂ A] [PreBialgebra ℂ A]
    (h1 : Coalgebra.comul (R := ℂ) (1 : A) = 1 ⊗ₜ[ℂ] 1) (a : A) :
    targetCounitMap A a = Coalgebra.counit (R := ℂ) a • (1 : A) := by
  simp [targetCounitMap, h1, Algebra.TensorProduct.tmul_mul_tmul]

theorem sourceCounitMap_eq_counit_smul_one {A : Type*} [Ring A] [Algebra ℂ A] [PreBialgebra ℂ A]
    (h1 : Coalgebra.comul (R := ℂ) (1 : A) = 1 ⊗ₜ[ℂ] 1) (a : A) :
    sourceCounitMap A a = Coalgebra.counit (R := ℂ) a • (1 : A) := by
  simp [sourceCounitMap, h1, Algebra.TensorProduct.tmul_mul_tmul]

/-- The weak-Hopf target counit on `PreBialgebraDual σ` is dual to `targetCounitMap B`. -/
theorem targetCounitMap_dual_apply (f : PreBialgebraDual σ) (x : B) :
    (targetCounitMap (PreBialgebraDual σ) f).toConv x = f.toConv (targetCounitMap B x) := by
  let leftEv (p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) : B →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ pairTensorEquiv σ p (a ⊗ₜ[ℂ] x)
      map_add' := fun _ _ ↦ by rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun _ _ ↦ by rw [← TensorProduct.smul_tmul', map_smul]; rfl }
  have hp : ∀ p, (TensorProduct.lid ℂ (PreBialgebraDual σ)
      ((Coalgebra.counit (R := ℂ)).rTensor _ (p * (f ⊗ₜ[ℂ] 1)))).toConv x =
      LinearMap.mul' ℂ ℂ
        (TensorProduct.map (leftEv p) f.toConv.ofConv (Coalgebra.comul 1)) := by
    intro p; induction p using TensorProduct.inductionOn with
    | add p₁ p₂ h₁ h₂ =>
      have hle : leftEv (p₁ + p₂) = leftEv p₁ + leftEv p₂ :=
        LinearMap.ext fun a ↦ by simp [leftEv]
      simp only [add_mul, map_add, toConv_add, WithConv.ofConv_add, LinearMap.add_apply, h₁, h₂,
        hle, TensorProduct.map_add_left]
    | tmul u v =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, toConv_smul, WithConv.ofConv_smul, LinearMap.smul_apply,
        smul_eq_mul, counit_apply, toConv_mul]
      change LinearMap.mul' ℂ ℂ
        (TensorProduct.map u.toConv.ofConv f.toConv.ofConv (Coalgebra.comul 1)) * v.toConv x = _
      induction Coalgebra.comul (R := ℂ) (1 : B) using TensorProduct.inductionOn with
      | add _ _ hw₁ hw₂ => simp only [map_add, add_mul, hw₁, hw₂]
      | tmul a b => simp [leftEv]; ring
  change (TensorProduct.lid ℂ _ ((Coalgebra.counit (R := ℂ)).rTensor _
    (Coalgebra.comul (1 : PreBialgebraDual σ) * (f ⊗ₜ[ℂ] 1)))).toConv x =
    f.toConv (TensorProduct.lid ℂ B ((Coalgebra.counit (R := ℂ)).rTensor B
      (Coalgebra.comul (1 : B) * (x ⊗ₜ[ℂ] 1))))
  rw [hp]; induction Coalgebra.comul (R := ℂ) (1 : B) using TensorProduct.inductionOn with
  | add _ _ hw₁ hw₂ => simp only [add_mul, map_add, hw₁, hw₂]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, leftEv, LinearMap.coe_mk,
      AddHom.coe_mk, pairTensorEquiv_comul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul]; rfl

/-- The weak-Hopf source counit on `PreBialgebraDual σ` is dual to `sourceCounitMap B`. -/
theorem sourceCounitMap_dual_apply (f : PreBialgebraDual σ) (x : B) :
    (sourceCounitMap (PreBialgebraDual σ) f).toConv x = f.toConv (sourceCounitMap B x) := by
  let rightEv (p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) : B →ₗ[ℂ] ℂ :=
    { toFun := fun b ↦ pairTensorEquiv σ p (x ⊗ₜ[ℂ] b)
      map_add' := fun _ _ ↦ by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun _ _ ↦ by rw [TensorProduct.tmul_smul, map_smul]; rfl }
  have hp : ∀ p, (TensorProduct.rid ℂ (PreBialgebraDual σ)
      ((Coalgebra.counit (R := ℂ)).lTensor _ ((1 ⊗ₜ[ℂ] f) * p))).toConv x =
      LinearMap.mul' ℂ ℂ
        (TensorProduct.map f.toConv.ofConv (rightEv p) (Coalgebra.comul 1)) := by
    intro p; induction p using TensorProduct.inductionOn with
    | add p₁ p₂ h₁ h₂ =>
      have hre : rightEv (p₁ + p₂) = rightEv p₁ + rightEv p₂ :=
        LinearMap.ext fun b ↦ by simp [rightEv]
      simp only [mul_add, map_add, toConv_add, WithConv.ofConv_add, LinearMap.add_apply, h₁, h₂,
        hre, TensorProduct.map_add_right]
    | tmul u v =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, toConv_smul, WithConv.ofConv_smul, LinearMap.smul_apply,
        smul_eq_mul, counit_apply, toConv_mul]
      change LinearMap.mul' ℂ ℂ
        (TensorProduct.map f.toConv.ofConv v.toConv.ofConv (Coalgebra.comul 1)) * u.toConv x = _
      induction Coalgebra.comul (R := ℂ) (1 : B) using TensorProduct.inductionOn with
      | add _ _ hw₁ hw₂ => simp only [map_add, add_mul, hw₁, hw₂]
      | tmul a b => simp [rightEv]; ring
  change (TensorProduct.rid ℂ _ ((Coalgebra.counit (R := ℂ)).lTensor _
    ((1 ⊗ₜ[ℂ] f) * Coalgebra.comul (1 : PreBialgebraDual σ)))).toConv x =
    f.toConv (TensorProduct.rid ℂ B ((Coalgebra.counit (R := ℂ)).lTensor B
      ((1 ⊗ₜ[ℂ] x) * Coalgebra.comul (1 : B))))
  rw [hp]; induction Coalgebra.comul (R := ℂ) (1 : B) using TensorProduct.inductionOn with
  | add _ _ hw₁ hw₂ => simp only [mul_add, map_add, hw₁, hw₂]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, rightEv, LinearMap.coe_mk,
      AddHom.coe_mk, pairTensorEquiv_comul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, smul_eq_mul]; exact mul_comm _ _

private theorem eq_of_forall_dual_apply_eq {x y : B}
    (h : ∀ f : PreBialgebraDual σ, f.toConv x = f.toConv y) : x = y :=
  (Module.evalEquiv ℂ B).injective <| LinearMap.ext fun φ ↦ h ⟨WithConv.toConv φ⟩

/-- `dualMapOfEnd σ S` is a coalgebra anti-homomorphism iff `S` is anti-multiplicative. -/
theorem dualMapOfEnd_comul_iff (S : B →ₗ[ℂ] B) :
    (∀ f : PreBialgebraDual σ, Coalgebra.comul (R := ℂ) (dualMapOfEnd σ S f) =
      TensorProduct.comm ℂ _ _ (TensorProduct.map (dualMapOfEnd σ S) (dualMapOfEnd σ S)
        (Coalgebra.comul (R := ℂ) f))) ↔ (∀ x y : B, S (x * y) = S y * S x) := by
  have hcomm : ∀ (p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) (x y : B),
      pairTensorEquiv σ (TensorProduct.comm ℂ _ _
        (TensorProduct.map (dualMapOfEnd σ S) (dualMapOfEnd σ S) p)) (x ⊗ₜ[ℂ] y) =
        pairTensorEquiv σ p (S y ⊗ₜ[ℂ] S x) := fun p x y ↦ by
    induction p using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul u v => simp [mul_comm]
  exact ⟨fun h x y ↦ eq_of_forall_dual_apply_eq σ fun f ↦ by
      have hf := congrArg (fun p ↦ pairTensorEquiv σ p (x ⊗ₜ[ℂ] y)) (h f)
      simpa only [pairTensorEquiv_comul, dualMapOfEnd_apply, hcomm] using hf,
    fun hS f ↦ pairTensorEquiv_injective_ext σ fun x y ↦ by
      rw [pairTensorEquiv_comul, hcomm, pairTensorEquiv_comul, dualMapOfEnd_apply, hS x y]⟩

/-- `dualMapOfEnd σ S` preserves the counit iff `S 1 = 1`. -/
theorem dualMapOfEnd_counit_iff (S : B →ₗ[ℂ] B) :
    (∀ f : PreBialgebraDual σ,
      Coalgebra.counit (R := ℂ) (dualMapOfEnd σ S f) = Coalgebra.counit (R := ℂ) f) ↔
      S 1 = 1 :=
  ⟨fun h ↦ eq_of_forall_dual_apply_eq σ fun f ↦ h f,
    fun hS f ↦ by change f.toConv (S 1) = f.toConv 1; rw [hS]⟩

/-- `dualMapOfEnd σ S` is involutive iff `S` is involutive. -/
theorem dualMapOfEnd_involutive_iff (S : B →ₗ[ℂ] B) :
    (∀ f : PreBialgebraDual σ, dualMapOfEnd σ S (dualMapOfEnd σ S f) = f) ↔
      (∀ x : B, S (S x) = x) :=
  ⟨fun h x ↦ eq_of_forall_dual_apply_eq σ fun f ↦
      congrArg (fun g : PreBialgebraDual σ ↦ g.toConv x) (h f),
    fun hS f ↦ ext fun x ↦ by simp [hS x]⟩

/-- `dualMapOfEnd σ S` commutes with `star` iff `S` commutes with `σ`. -/
theorem dualMapOfEnd_star_iff (S : B →ₗ[ℂ] B) :
    (∀ f : PreBialgebraDual σ, dualMapOfEnd σ S (star f) = star (dualMapOfEnd σ S f)) ↔
      (∀ x : B, σ.equiv (S x) = S (σ.equiv x)) :=
  ⟨fun h x ↦ eq_of_forall_dual_apply_eq σ fun f ↦ star_injective <| by
      have hf := congrArg (fun g : PreBialgebraDual σ ↦ g.toConv x) (h f)
      simpa only [dualMapOfEnd_apply, star_apply] using hf,
    fun hS f ↦ ext fun x ↦ by simp [hS x]⟩

/-- `dualMapOfEnd σ S` is anti-multiplicative iff `S` is a coalgebra anti-homomorphism on `B`. -/
theorem dualMapOfEnd_mul_iff (S : B →ₗ[ℂ] B) :
    (∀ f g : PreBialgebraDual σ,
      dualMapOfEnd σ S (f * g) = dualMapOfEnd σ S g * dualMapOfEnd σ S f) ↔
      (∀ x : B, Coalgebra.comul (R := ℂ) (S x) =
        TensorProduct.comm ℂ B B (TensorProduct.map S S (Coalgebra.comul (R := ℂ) x))) := by
  have hpair : ∀ (f g : PreBialgebraDual σ) (t : B ⊗[ℂ] B),
      LinearMap.mul' ℂ ℂ (TensorProduct.map f.toConv.ofConv g.toConv.ofConv
          (TensorProduct.comm ℂ B B (TensorProduct.map S S t))) =
        LinearMap.mul' ℂ ℂ (TensorProduct.map (dualMapOfEnd σ S g).toConv.ofConv
          (dualMapOfEnd σ S f).toConv.ofConv t) := fun f g t ↦ by
    induction t using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a b => simp [mul_comm]
  have hde : ∀ (u v : Module.Dual ℂ B) (t : B ⊗[ℂ] B),
      TensorProduct.dualDistribEquiv ℂ B B (u ⊗ₜ[ℂ] v) t =
        LinearMap.mul' ℂ ℂ (TensorProduct.map u v t) := fun u v t ↦ by
    induction t using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a b => simp [mul_comm]
  refine ⟨fun h x ↦
      (Module.evalEquiv ℂ (B ⊗[ℂ] B)).injective <| LinearMap.ext fun φ ↦ ?_,
    fun hS f g ↦ ext fun x ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := (TensorProduct.dualDistribEquiv ℂ B B).surjective φ
    induction p using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ =>
      simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, map_add] at *; rw [h₁, h₂]
    | tmul u v =>
      simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, hde]
      let f : PreBialgebraDual σ := ⟨WithConv.toConv u⟩
      let g : PreBialgebraDual σ := ⟨WithConv.toConv v⟩
      have hfg := congrArg (fun k : PreBialgebraDual σ ↦ k.toConv x) (h f g)
      rw [dualMapOfEnd_apply, toConv_mul, toConv_mul] at hfg; simpa [f, g, hpair f g] using hfg
  · rw [dualMapOfEnd_apply, toConv_mul, toConv_mul]
    change LinearMap.mul' ℂ ℂ
        (TensorProduct.map f.toConv.ofConv g.toConv.ofConv (Coalgebra.comul (S x))) =
      LinearMap.mul' ℂ ℂ (TensorProduct.map (dualMapOfEnd σ S g).toConv.ofConv
        (dualMapOfEnd σ S f).toConv.ofConv (Coalgebra.comul x))
    rw [hS x, hpair]

omit [FiniteDimensional ℂ B] in
/-- `dualMapOfEnd σ S` preserves `1` iff `S` preserves the counit of `B`. -/
theorem dualMapOfEnd_one_iff (S : B →ₗ[ℂ] B) :
    dualMapOfEnd σ S 1 = 1 ↔
      (∀ x : B, Coalgebra.counit (R := ℂ) (S x) = Coalgebra.counit (R := ℂ) x) :=
  ⟨fun h x ↦ congrArg (fun g : PreBialgebraDual σ ↦ g.toConv x) h,
    fun hS ↦ ext fun x ↦ hS x⟩

/-- Evaluating `∑ (S^* Ω_(1)) * Ω_(2)` at `x ∈ B` equals `Ω (∑ S(x_(1)) * x_(2))`. -/
theorem mul'_map_dualMapOfEnd_left_apply (Ω : PreBialgebraDual σ) (S : B →ₗ[ℂ] B) (x : B) :
    (LinearMap.mul' ℂ (PreBialgebraDual σ)
      (TensorProduct.map (dualMapOfEnd σ S) LinearMap.id (Coalgebra.comul Ω))).toConv x =
      Ω.toConv (LinearMap.mul' ℂ B (TensorProduct.map S LinearMap.id (Coalgebra.comul x))) := by
  have h1 : ∀ t : B ⊗[ℂ] B,
      Ω.toConv (LinearMap.mul' ℂ B (TensorProduct.map S LinearMap.id t)) =
      pairTensorEquiv σ (Coalgebra.comul Ω) (TensorProduct.map S LinearMap.id t) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a b => simp
  rw [h1]; induction Coalgebra.comul (R := ℂ) Ω using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ =>
    simp only [map_add, toConv_add, WithConv.ofConv_add, LinearMap.add_apply, h₁, h₂]
  | tmul u v =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply, toConv_mul]
    change LinearMap.mul' ℂ ℂ (TensorProduct.map (dualMapOfEnd σ S u).toConv.ofConv
      v.toConv.ofConv (Coalgebra.comul x)) =
      pairTensorEquiv σ (u ⊗ₜ[ℂ] v) (TensorProduct.map S LinearMap.id (Coalgebra.comul x))
    induction Coalgebra.comul (R := ℂ) x using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a b => simp

/-- Under star-commutation of `T`, self-adjointness and cocommutativity of `Ω` intertwine the
left and right integral convolutions by `star`. -/
theorem star_mul'_map_right_eq_left (Ω : PreBialgebraDual σ)
    (T : PreBialgebraDual σ →ₗ[ℂ] PreBialgebraDual σ) (hΩ_star : star Ω = Ω)
    (hΩ_comm : TensorProduct.comm ℂ _ _ (Coalgebra.comul (R := ℂ) Ω) = Coalgebra.comul Ω)
    (hT_star : ∀ f, T (star f) = star (T f)) :
    star (LinearMap.mul' ℂ _ (TensorProduct.map LinearMap.id T (Coalgebra.comul Ω))) =
      LinearMap.mul' ℂ _ (TensorProduct.map T LinearMap.id (Coalgebra.comul Ω)) := by
  have haux : ∀ p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ,
      star (LinearMap.mul' ℂ _ (TensorProduct.map LinearMap.id T p)) =
        LinearMap.mul' ℂ _ (TensorProduct.map T LinearMap.id
          (TensorProduct.comm ℂ _ _ (star p))) := fun p ↦ by
    induction p using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, star_add, h₁, h₂]
    | tmul u v =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply, star_mul,
        TensorProduct.star_tmul, TensorProduct.comm_tmul, hT_star]
  rw [haux, ← comul_star, hΩ_star, hΩ_comm]

/-- Duality for the first weak-Hopf antipode identity `m ∘ (id ⊗ T) ∘ Δ = ε_t`. -/
theorem mul'_map_right_eq_targetCounit_iff (S : B →ₗ[ℂ] B) :
    (∀ f : PreBialgebraDual σ,
      LinearMap.mul' ℂ _ (TensorProduct.map LinearMap.id (dualMapOfEnd σ S)
        (Coalgebra.comul (R := ℂ) f)) = targetCounitMap (PreBialgebraDual σ) f) ↔
      (∀ x : B, LinearMap.mul' ℂ B (TensorProduct.map LinearMap.id S (Coalgebra.comul x)) =
        targetCounitMap B x) :=
  ⟨fun h x ↦ eq_of_forall_dual_apply_eq σ fun f ↦ by
      have hf := congrArg (fun g : PreBialgebraDual σ ↦ g.toConv x) (h f)
      rwa [mul'_map_dualMapOfEnd_apply, targetCounitMap_dual_apply] at hf,
    fun hS f ↦ ext fun x ↦ by
      rw [mul'_map_dualMapOfEnd_apply, targetCounitMap_dual_apply, hS x]⟩

/-- Duality for the second weak-Hopf antipode identity `m ∘ (T ⊗ id) ∘ Δ = ε_s`. -/
theorem mul'_map_left_eq_sourceCounit_iff (S : B →ₗ[ℂ] B) :
    (∀ f : PreBialgebraDual σ,
      LinearMap.mul' ℂ _ (TensorProduct.map (dualMapOfEnd σ S) LinearMap.id
        (Coalgebra.comul (R := ℂ) f)) = sourceCounitMap (PreBialgebraDual σ) f) ↔
      (∀ x : B, LinearMap.mul' ℂ B (TensorProduct.map S LinearMap.id (Coalgebra.comul x)) =
        sourceCounitMap B x) :=
  ⟨fun h x ↦ eq_of_forall_dual_apply_eq σ fun f ↦ by
      have hf := congrArg (fun g : PreBialgebraDual σ ↦ g.toConv x) (h f)
      rwa [mul'_map_dualMapOfEnd_left_apply, sourceCounitMap_dual_apply] at hf,
    fun hS f ↦ ext fun x ↦ by
      rw [mul'_map_dualMapOfEnd_left_apply, sourceCounitMap_dual_apply, hS x]⟩

end GenericDuality

end PreBialgebraDual

/-! ### Antipode axioms on fusion families -/

namespace CompleteZipperFusionFamily

section FusionAntipode

variable {r d : ℕ} (Fus : CompleteZipperFusionFamily (Fin r) (Fin d))
variable {ε : Fus.BoundarySpace →ₗ[ℂ] ℂ}
variable {hε : ∀ i k : Fin d, ε (Fus.letter i k) = if i = k then 1 else 0}
variable (σ : PreBialgebraBoundaryStar (Fus.BoundaryPreBialgebra ε hε))

/-- Evaluation of the counit on `Fus.BoundaryPreBialgebra ε hε`. -/
theorem BoundaryPreBialgebra.counit_apply {Fus : CompleteZipperFusionFamily (Fin r) (Fin d)}
    {ε : Fus.BoundarySpace →ₗ[ℂ] ℂ}
    {hε : ∀ i k : Fin d, ε (Fus.letter i k) = if i = k then 1 else 0}
    (X : Fus.BoundaryPreBialgebra ε hε) :
    Coalgebra.counit (R := ℂ) X = ε (BoundaryPreBialgebra.toBoundarySpaceAlgEquiv X) := rfl

/-- Blockwise conjugate transpose on `Fus.BoundaryPreBialgebra ε hε`. -/
def boundaryConjTranspose :
    Fus.BoundaryPreBialgebra ε hε →ₛₗ[starRingEnd ℂ] Fus.BoundaryPreBialgebra ε hε where
  toFun X := BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦
    (BoundaryPreBialgebra.toBoundarySpaceAlgEquiv X c)ᴴ
  map_add' _ _ := BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun _ ↦ by
    simp only [map_add, AlgEquiv.apply_symm_apply, Pi.add_apply, Matrix.conjTranspose_add]
  map_smul' _ _ := BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun _ ↦ by
    simp only [map_smul, AlgEquiv.apply_symm_apply, Pi.smul_apply, Matrix.conjTranspose_smul,
      starRingEnd_apply]

@[simp] theorem boundaryConjTranspose_involutive (X : Fus.BoundaryPreBialgebra ε hε) :
    Fus.boundaryConjTranspose (Fus.boundaryConjTranspose X) = X :=
  BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ by
    simp [boundaryConjTranspose, Matrix.conjTranspose_conjTranspose]

/-- Candidate antipode `T = (X ↦ (σ X)ᴴ)^*` on `PreBialgebraDual σ`. -/
def dualAntipode : PreBialgebraDual σ →ₗ[ℂ] PreBialgebraDual σ :=
  PreBialgebraDual.dualMapOfEnd σ (Fus.boundaryAntipodeLike σ)

/-- The unit-block trace functional `Ω_{e₀}(X) = tr(X e₀)` in `PreBialgebraDual σ`. -/
def unitBlockIntegral (e₀ : Fin r) : PreBialgebraDual σ :=
  ⟨WithConv.toConv
    { toFun := fun X ↦ (BoundaryPreBialgebra.toBoundarySpaceAlgEquiv X e₀).trace
      map_add' := fun _ _ ↦ by simp [Matrix.trace_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.trace_smul] }⟩

@[simp] theorem unitBlockIntegral_apply (e₀ : Fin r) (X : Fus.BoundaryPreBialgebra ε hε) :
    (Fus.unitBlockIntegral σ e₀).toConv X =
      (BoundaryPreBialgebra.toBoundarySpaceAlgEquiv X e₀).trace := rfl

/-- The matrix-entry functional `e_{c,α,β}(X) = (X c) α β` in `PreBialgebraDual σ`. -/
def blockEntryFunctional (c : Fin r) (α β : Fin (Fus.bondDim c)) : PreBialgebraDual σ :=
  ⟨WithConv.toConv
    { toFun := fun X ↦ BoundaryPreBialgebra.toBoundarySpaceAlgEquiv X c α β
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }⟩

@[simp] theorem blockEntryFunctional_apply (c : Fin r) (α β : Fin (Fus.bondDim c))
    (X : Fus.BoundaryPreBialgebra ε hε) :
    (Fus.blockEntryFunctional σ c α β).toConv X =
      BoundaryPreBialgebra.toBoundarySpaceAlgEquiv X c α β := rfl

/-- `S(X) = (σ X)ᴴ` is unconditionally anti-multiplicative on the boundary algebra. -/
theorem boundaryAntipodeLike_mul (X Y : Fus.BoundaryPreBialgebra ε hε) :
    Fus.boundaryAntipodeLike σ (X * Y) =
      Fus.boundaryAntipodeLike σ Y * Fus.boundaryAntipodeLike σ X :=
  BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ by
    simp only [boundaryAntipodeLike_apply, σ.map_mul, map_mul, Pi.mul_apply,
      Matrix.conjTranspose_mul]

/-- `S(X) = (σ X)ᴴ` unconditionally preserves `1`. -/
theorem boundaryAntipodeLike_one : Fus.boundaryAntipodeLike σ 1 = 1 :=
  BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ by
    simp only [boundaryAntipodeLike_apply, σ.map_one, map_one, Pi.one_apply,
      Matrix.conjTranspose_one]

/-- `dualAntipode` is unconditionally a coalgebra anti-homomorphism on `PreBialgebraDual σ`. -/
theorem dualAntipode_comul (f : PreBialgebraDual σ) :
    Coalgebra.comul (R := ℂ) (Fus.dualAntipode σ f) =
      TensorProduct.comm ℂ _ _ (TensorProduct.map (Fus.dualAntipode σ) (Fus.dualAntipode σ)
        (Coalgebra.comul (R := ℂ) f)) :=
  (PreBialgebraDual.dualMapOfEnd_comul_iff σ _).2 (Fus.boundaryAntipodeLike_mul σ) f

/-- `dualAntipode` unconditionally preserves the counit of `PreBialgebraDual σ`. -/
theorem dualAntipode_counit (f : PreBialgebraDual σ) :
    Coalgebra.counit (R := ℂ) (Fus.dualAntipode σ f) = Coalgebra.counit (R := ℂ) f :=
  (PreBialgebraDual.dualMapOfEnd_counit_iff σ _).2 (Fus.boundaryAntipodeLike_one σ) f

/-- `(star ∘ T)² = id` unconditionally on `PreBialgebraDual σ`. -/
theorem dualAntipode_star_involutive_left (f : PreBialgebraDual σ) :
    star (Fus.dualAntipode σ (star (Fus.dualAntipode σ f))) = f := by
  have h1 : ∀ g : PreBialgebraDual σ, ∀ X,
      (star (Fus.dualAntipode σ g)).toConv X = star (g.toConv (Fus.boundaryConjTranspose X)) := by
    intro g X
    change star (g.toConv (Fus.boundaryAntipodeLike σ (σ.equiv X))) = _
    congr 2
    exact BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ by
      simp [boundaryConjTranspose, σ.involutive X]
  exact PreBialgebraDual.ext fun X ↦ by rw [h1, h1, star_star, boundaryConjTranspose_involutive]

/-- `(T ∘ star)² = id` unconditionally on `PreBialgebraDual σ`. -/
theorem dualAntipode_star_involutive_right (f : PreBialgebraDual σ) :
    Fus.dualAntipode σ (star (Fus.dualAntipode σ (star f))) = f := by
  simpa only [star_star] using congrArg star (Fus.dualAntipode_star_involutive_left σ (star f))

/-- `S² = id` iff `σ` commutes with blockwise conjugate transpose. -/
theorem boundaryAntipodeLike_involutive_iff_comm_conjTranspose :
    (∀ X : Fus.BoundaryPreBialgebra ε hε,
      Fus.boundaryAntipodeLike σ (Fus.boundaryAntipodeLike σ X) = X) ↔
      (∀ X : Fus.BoundaryPreBialgebra ε hε,
        Fus.boundaryConjTranspose (σ.equiv X) = σ.equiv (Fus.boundaryConjTranspose X)) := by
  have hS : ∀ Y, Fus.boundaryAntipodeLike σ Y = Fus.boundaryConjTranspose (σ.equiv Y) :=
    fun _ ↦ rfl
  exact ⟨fun h X ↦ by
      have h1 := congrArg Fus.boundaryConjTranspose (h (σ.equiv X))
      rw [hS, hS, σ.involutive, boundaryConjTranspose_involutive] at h1; exact h1.symm,
    fun h X ↦ by rw [hS, hS, ← h, boundaryConjTranspose_involutive, σ.involutive]⟩

/-- `T² = id` iff `σ` commutes with blockwise conjugate transpose. -/
theorem dualAntipode_involutive_iff :
    (∀ f : PreBialgebraDual σ, Fus.dualAntipode σ (Fus.dualAntipode σ f) = f) ↔
      (∀ X : Fus.BoundaryPreBialgebra ε hε,
        Fus.boundaryConjTranspose (σ.equiv X) = σ.equiv (Fus.boundaryConjTranspose X)) :=
  (PreBialgebraDual.dualMapOfEnd_involutive_iff σ _).trans
    (Fus.boundaryAntipodeLike_involutive_iff_comm_conjTranspose σ)

/-- `T ∘ star = star ∘ T` iff `σ` commutes with blockwise conjugate transpose. -/
theorem dualAntipode_star_iff :
    (∀ f : PreBialgebraDual σ, Fus.dualAntipode σ (star f) = star (Fus.dualAntipode σ f)) ↔
      (∀ X : Fus.BoundaryPreBialgebra ε hε,
        Fus.boundaryConjTranspose (σ.equiv X) = σ.equiv (Fus.boundaryConjTranspose X)) := by
  rw [dualAntipode, PreBialgebraDual.dualMapOfEnd_star_iff]
  have hS : ∀ Y, Fus.boundaryAntipodeLike σ Y = Fus.boundaryConjTranspose (σ.equiv Y) :=
    fun _ ↦ rfl
  exact ⟨fun h X ↦ by
      have h1 := h (σ.equiv X); rw [hS, hS, σ.involutive] at h1; exact h1.symm,
    fun h X ↦ by rw [hS, hS, σ.involutive, ← h (σ.equiv X), σ.involutive]⟩

/-- Unitary bond similarities `H c = (G c)ᴴ` ensure `boundaryStarOfGauge` commutes with blockwise
conjugate transpose, hence `T² = id` and `T ∘ star = star ∘ T`. -/
theorem boundaryStarOfGauge_comm_conjTranspose_of_unitary (dual : Fin r → Fin r)
    (G : ∀ c : Fin r, Matrix (Fin (Fus.bondDim c)) (Fin (Fus.bondDim (dual c))) ℂ)
    (H : ∀ c : Fin r, Matrix (Fin (Fus.bondDim (dual c))) (Fin (Fus.bondDim c)) ℂ)
    (hHG : ∀ c, H c * G c = 1)
    (hAdj : ∀ c i k,
      physicalAdjointTensor (Fus.tensor c) (i, k) = G c * Fus.tensor (dual c) (i, k) * H c)
    (hUnit : ∀ c, H c = (G c)ᴴ) (X : Fus.BoundaryPreBialgebra ε hε) :
    Fus.boundaryConjTranspose ((Fus.boundaryStarOfGauge ε hε dual G H hHG hAdj).equiv X) =
      (Fus.boundaryStarOfGauge ε hε dual G H hHG hAdj).equiv (Fus.boundaryConjTranspose X) := by
  refine BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ ?_
  change ((G c).map (starRingEnd ℂ) *
      (BoundaryPreBialgebra.toBoundarySpaceAlgEquiv X (dual c)).map (starRingEnd ℂ) *
      (H c).map (starRingEnd ℂ))ᴴ =
    (G c).map (starRingEnd ℂ) *
      ((BoundaryPreBialgebra.toBoundarySpaceAlgEquiv X (dual c))ᴴ).map (starRingEnd ℂ) *
      (H c).map (starRingEnd ℂ)
  have hmc : ∀ {m n : Type} (M : Matrix m n ℂ), (M.map (starRingEnd ℂ))ᴴ = Mᵀ :=
    fun M ↦ by ext α β; simp [Matrix.conjTranspose_apply]
  have hcm : ∀ {m n : Type} (M : Matrix m n ℂ), (Mᴴ).map (starRingEnd ℂ) = Mᵀ :=
    fun M ↦ by ext α β; simp [Matrix.conjTranspose_apply]
  have h1 : (H c)ᵀ = (G c).map (starRingEnd ℂ) := by
    rw [hUnit c]; ext α β; simp [Matrix.conjTranspose_apply]
  have h2 : (G c)ᵀ = (H c).map (starRingEnd ℂ) := by rw [hUnit c, hcm]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hmc, hmc, hmc, hcm, Matrix.mul_assoc,
    h1, h2]

/-- `T (f * g) = T g * T f` iff blockwise conjugate transpose preserves the letter coproduct. -/
theorem dualAntipode_mul_iff
    (hσ : ∀ i k : Fin d,
      σ.equiv (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i) :
    (∀ f g : PreBialgebraDual σ,
      Fus.dualAntipode σ (f * g) = Fus.dualAntipode σ g * Fus.dualAntipode σ f) ↔
      (∀ i k : Fin d,
        Coalgebra.comul (R := ℂ)
          (Fus.boundaryConjTranspose (BoundaryPreBialgebra.letter (ε := ε) (hε := hε) i k)) =
          ∑ j : Fin d,
            Fus.boundaryConjTranspose
                (BoundaryPreBialgebra.letter (ε := ε) (hε := hε) i j) ⊗ₜ[ℂ]
              Fus.boundaryConjTranspose
                (BoundaryPreBialgebra.letter (ε := ε) (hε := hε) j k)) := by
  rw [dualAntipode, PreBialgebraDual.dualMapOfEnd_mul_iff]
  have hS_l : ∀ i k : Fin d,
      Fus.boundaryAntipodeLike σ (BoundaryPreBialgebra.letter i k) =
        Fus.boundaryConjTranspose (BoundaryPreBialgebra.letter k i) := fun i k ↦
    BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ by
      simp [boundaryConjTranspose, hσ i k]
  have hrhs_l : ∀ i k : Fin d,
      TensorProduct.comm ℂ _ _ (TensorProduct.map (Fus.boundaryAntipodeLike σ)
        (Fus.boundaryAntipodeLike σ) (Coalgebra.comul (BoundaryPreBialgebra.letter i k))) =
        ∑ j : Fin d,
          Fus.boundaryConjTranspose
              (BoundaryPreBialgebra.letter (ε := ε) (hε := hε) k j) ⊗ₜ[ℂ]
            Fus.boundaryConjTranspose
              (BoundaryPreBialgebra.letter (ε := ε) (hε := hε) j i) := by
    intro i k; rw [BoundaryPreBialgebra.comul_letter, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [TensorProduct.map_tmul, TensorProduct.comm_tmul, hS_l, hS_l]
  exact ⟨fun h i k ↦ by
      simpa only [hS_l k i, hrhs_l k i] using h (BoundaryPreBialgebra.letter k i),
    fun h X ↦ LinearMap.congr_fun
      (LinearMap.ext_on_range BoundaryPreBialgebra.span_letter_eq_top fun ⟨i, k⟩ ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hS_l, hrhs_l]; exact h k i :
        Coalgebra.comul ∘ₗ Fus.boundaryAntipodeLike σ =
          (TensorProduct.comm ℂ _ _).toLinearMap ∘ₗ
            TensorProduct.map (Fus.boundaryAntipodeLike σ) (Fus.boundaryAntipodeLike σ) ∘ₗ
              Coalgebra.comul) X⟩

/-- Exact characterization of `T 1 = 1` on physical letters. -/
theorem dualAntipode_one_iff
    (hσ : ∀ i k : Fin d,
      σ.equiv (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i) :
    Fus.dualAntipode σ 1 = 1 ↔
      (∀ i k : Fin d, ε (fun c ↦ (Fus.tensor c (i, k))ᴴ) = if i = k then 1 else 0) := by
  rw [dualAntipode, PreBialgebraDual.dualMapOfEnd_one_iff]
  have hS_l : ∀ i k : Fin d,
      Coalgebra.counit (R := ℂ) (Fus.boundaryAntipodeLike σ (BoundaryPreBialgebra.letter i k)) =
        ε (fun c ↦ (Fus.tensor c (k, i))ᴴ) := fun i k ↦ by
    have hEq : BoundaryPreBialgebra.toBoundarySpaceAlgEquiv
        (Fus.boundaryAntipodeLike σ (BoundaryPreBialgebra.letter i k)) =
        fun c ↦ (Fus.tensor c (k, i))ᴴ := funext fun c ↦ by
      rw [Fus.boundaryAntipodeLike_apply, hσ i k]; rfl
    exact congrArg ε hEq
  exact ⟨fun h i k ↦ by
      have hk := h (BoundaryPreBialgebra.letter k i)
      rw [hS_l, BoundaryPreBialgebra.counit_letter] at hk; simpa [eq_comm] using hk,
    fun h X ↦ LinearMap.congr_fun
      (LinearMap.ext_on_range BoundaryPreBialgebra.span_letter_eq_top fun ⟨i, k⟩ ↦ by
        simp only [LinearMap.comp_apply, hS_l, BoundaryPreBialgebra.counit_letter]
        simpa [eq_comm] using h k i :
        Coalgebra.counit ∘ₗ Fus.boundaryAntipodeLike σ = Coalgebra.counit) X⟩

/-- Isometric fusion tensors (`fusionAnalysis a b = (fusionSynthesis a b)ᴴ`) imply
anti-multiplicativity of `dualAntipode`. -/
theorem dualAntipode_mul_of_isometricFusion
    (hσ : ∀ i k : Fin d,
      σ.equiv (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i)
    (hIso : ∀ a b : Fin r, Fus.fusionAnalysis a b = (Fus.fusionSynthesis a b)ᴴ)
    (f g : PreBialgebraDual σ) :
    Fus.dualAntipode σ (f * g) = Fus.dualAntipode σ g * Fus.dualAntipode σ f := by
  refine (Fus.dualAntipode_mul_iff σ hσ).2 (fun i k ↦ ?_) f g
  change Fus.comul (fun c ↦ (Fus.tensor c (i, k))ᴴ) =
    ∑ j : Fin d,
      ((fun c ↦ (Fus.tensor c (i, j))ᴴ) : Fus.BoundarySpace) ⊗ₜ[ℂ]
      ((fun c ↦ (Fus.tensor c (j, k))ᴴ) : Fus.BoundarySpace)
  apply Fus.tensorPairEquiv.injective; funext a b
  rw [Fus.tensorPairEquiv_comul, map_sum]
  have hds : Fus.directSum a b (fun c ↦ (Fus.tensor c (i, k))ᴴ) =
      (Fus.directSum a b (Fus.letter i k))ᴴ := by
    simp only [directSum, Matrix.blockDiagonal'_conjTranspose]
    congr 1; funext c; ext ⟨u, v⟩ ⟨u', v'⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply, letter,
      eq_comm]
    split_ifs <;> simp
  have hcop : Fus.coproduct (fun c ↦ (Fus.tensor c (i, k))ᴴ) a b =
      (Fus.coproduct (Fus.letter i k) a b)ᴴ := by
    rw [coproduct_apply, coproduct_apply, hIso a b, hds, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hcop, coproduct_letter, Matrix.conjTranspose_sum]
  simp only [Finset.sum_apply, tensorPairEquiv_tmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext ⟨x, y⟩ ⟨x', y'⟩; simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]

/-- A Hermitian trace-pairing counit witness implies `dualAntipode σ 1 = 1`. -/
theorem dualAntipode_one_of_hermitianCounit
    (hσ : ∀ i k : Fin d,
      σ.equiv (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i)
    (Y : Fus.BoundarySpace) (hYh : ∀ c, (Y c)ᴴ = Y c)
    (hεY : ∀ X, ε X = Fus.tracePairing Y X) :
    Fus.dualAntipode σ 1 = 1 := by
  refine (Fus.dualAntipode_one_iff σ hσ).2 fun i k ↦ ?_
  have htr : ε (fun c ↦ (Fus.tensor c (i, k))ᴴ) = star (ε (Fus.letter i k)) := by
    rw [hεY, hεY, tracePairing_apply, tracePairing_apply, star_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.trace_mul_comm (Y c), ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      hYh c, letter]
  rw [htr, hε i k]; split_ifs <;> simp

end FusionAntipode

end CompleteZipperFusionFamily

end MPOTensor
