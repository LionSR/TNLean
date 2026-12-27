/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import TNLean.MPS.Operator.Boundary.TwistOrder
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Eventual periods and the weighted map to the Drinfeld double

Wang, arXiv:2409.17215, Appendix E.3, (E21), asks about eventual
periodicity of the canonical tensor of a finite weak Hopf C*-algebra.
We prove the transfer of all periods after step two from the ribbon
element, given the balancing presentation and the specified base,
pivot and ribbon identities. These are inputs to the result here.
In particular this file does not construct the double of an arbitrary
weak Hopf algebra.

The double uses the opposite multiplication on the dual as in
Nikshych, Turaev and Vainerman, arXiv:math/0006078, (31)-(37).
The two factors of the pivot are as in Böhm, Nill and Szlachányi,
arXiv:math/9805116, Lemmas 4.12 and 4.13. The positive weight from
the target base is essential when the antipode square is nontrivial.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Submodule

namespace MPOTensor.Double

variable {H B D : Type} [Ring H] [Algebra ℂ H] [Ring B] [Algebra ℂ B]
  [Ring D] [Algebra ℂ D]

/-- A product of the two legs in the double, with an intervening weight
from the first algebra. The map on the dual reverses multiplication. -/
def fold (I : H →ₐ[ℂ] D) (K : B →ₗ[ℂ] D) (s : H) : H ⊗[ℂ] B →ₗ[ℂ] D :=
  TensorProduct.lift
    { toFun := fun a ↦ LinearMap.mulRight ℂ (I (s * a)) ∘ₗ K
      map_add' := by intros; ext; simp [mul_add, mul_assoc]
      map_smul' := by intros; ext; simp [mul_assoc] }

variable (I : H →ₐ[ℂ] D) (K : B →ₗ[ℂ] D)

@[simp]
theorem fold_tmul (s a : H) (b : B) :
    fold I K s (a ⊗ₜ[ℂ] b) = K b * I (s * a) := rfl

private theorem fold_eq (s : H) (x : H ⊗[ℂ] B) :
    fold I K s x = fold I K 1 (s ⊗ₜ[ℂ] (1 : B) * x) := by
  induction x using TensorProduct.inductionOn with
  | tmul => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add _ _ h₁ h₂ => rw [mul_add, map_add, map_add, h₁, h₂]

variable {K} (hK : ∀ a b, K (a * b) = K b * K a)
include hK in
private theorem fold_mul_tmul (s : H) (x : H ⊗[ℂ] B) (a : H) (b : B) :
    fold I K s (x * (a ⊗ₜ[ℂ] b)) = K b * fold I K s x * I a := by
  induction x using TensorProduct.inductionOn with
  | tmul => simp [Algebra.TensorProduct.tmul_mul_tmul, hK, mul_assoc]
  | add _ _ h₁ h₂ => rw [add_mul, map_add, map_add, h₁, h₂, mul_add, add_mul]

/-- The target and source balancing relations in the presentation of
the double, in first-algebra then dual order. See NTV (32) and (33). -/
def relations (L R : Set H) (j k : H → B) : Submodule ℂ (H ⊗[ℂ] B) :=
  span ℂ {w | (∃ z ∈ L, ∃ a b, w = (z * a) ⊗ₜ[ℂ] b - a ⊗ₜ[ℂ] (j z * b)) ∨
               ∃ y ∈ R, ∃ a b, w = (y * a) ⊗ₜ[ℂ] b - a ⊗ₜ[ℂ] (k y * b)}

variable {I} {L R : Set H} {j k : H → B} {p q : H ⊗[ℂ] B} {l : Hˣ}

private theorem kill_relation (e : H ⊗[ℂ] B) (u a : H) (v b : B)
    (h : e * ((l.val * u) ⊗ₜ[ℂ] (1 : B)) = e * (l.val ⊗ₜ[ℂ] v)) :
    e * ((l.val ⊗ₜ[ℂ] (1 : B)) * ((u * a) ⊗ₜ[ℂ] b - a ⊗ₜ[ℂ] (v * b))) = 0 := by
  have ht := congrArg (fun x ↦ x * (a ⊗ₜ[ℂ] b)) h
  simp only [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at ht
  simp only [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← mul_assoc]
  exact sub_eq_zero.mpr (by simpa only [← mul_assoc] using ht)

private theorem target_balance [StarRing H] [StarModule ℂ H] [StarRing B] [StarModule ℂ B]
    (hps : star p = p)
    (hL : ∀ z ∈ L, star (l.val * z * (↑l⁻¹ : H)) ∈ L)
    (hp : ∀ z ∈ L, (z ⊗ₜ[ℂ] (1 : B)) * p = ((1 : H) ⊗ₜ[ℂ] j z) * p)
    (hj : ∀ z ∈ L, star (j (star (l.val * z * (↑l⁻¹ : H)))) = j z)
    (z : H) (hz : z ∈ L) :
    p * ((l.val * z) ⊗ₜ[ℂ] (1 : B)) = p * (l.val ⊗ₜ[ℂ] j z) := by
  have t := congrArg star (hp _ (hL z hz))
  rw [star_mul, star_mul ((1 : H) ⊗ₜ[ℂ] _) p, hps, TensorProduct.star_tmul,
    TensorProduct.star_tmul, star_star, star_one, star_one, hj z hz] at t
  have h := congrArg (fun x ↦ x * (l.val ⊗ₜ[ℂ] (1 : B))) t
  simpa only [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    Units.inv_mul] using h

private theorem source_balance
    (hr : ∀ y ∈ R, Commute l.val y)
    (hq : ∀ y ∈ R, q * (y ⊗ₜ[ℂ] (1 : B)) = q * ((1 : H) ⊗ₜ[ℂ] k y))
    (y : H) (hy : y ∈ R) :
    q * ((l.val * y) ⊗ₜ[ℂ] (1 : B)) = q * (l.val ⊗ₜ[ℂ] k y) := by
  rw [(hr y hy).eq]
  have h := congrArg (fun x ↦ x * (l.val ⊗ₜ[ℂ] (1 : B))) (hq y hy)
  simpa only [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h

/-- The ordinary double quotient has a twisted version that separates
every vector in the common support. The two balance equations come from
the target and source projections, respectively. -/
theorem support_mul_eq_zero_of_fold_eq_zero
    (hker : LinearMap.ker (fold I K 1) ≤ relations L R j k)
    (hpq : Commute p q)
    (ht : ∀ z ∈ L, p * ((l.val * z) ⊗ₜ[ℂ] (1 : B)) = p * (l.val ⊗ₜ[ℂ] j z))
    (hs : ∀ y ∈ R, q * ((l.val * y) ⊗ₜ[ℂ] (1 : B)) = q * (l.val ⊗ₜ[ℂ] k y))
    {x : H ⊗[ℂ] B} (hx : fold I K (↑l⁻¹ : H) x = 0) :
    p * q * x = 0 := by
  have h (w : H ⊗[ℂ] B) (hw : w ∈ relations L R j k) :
      p * q * ((l.val ⊗ₜ[ℂ] (1 : B)) * w) = 0 := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases hw with (⟨z, hz, a, b, rfl⟩ | ⟨y, hy, a, b, rfl⟩)
      · rw [hpq.eq, mul_assoc, kill_relation p z a (j z) b (ht z hz), mul_zero]
      · rw [mul_assoc, kill_relation q y a (k y) b (hs y hy), mul_zero]
    | zero => simp
    | add _ _ _ _ hu hv => rw [mul_add, mul_add, hu, hv, add_zero]
    | smul a _ _ hu => rw [mul_smul_comm, mul_smul_comm, hu, smul_zero]
  rw [fold_eq] at hx
  have he := h _ (hker (LinearMap.mem_ker.mpr hx))
  rw [← mul_assoc (l.val ⊗ₜ[ℂ] (1 : B)), Algebra.TensorProduct.tmul_mul_tmul,
    Units.mul_inv, one_mul, ← Algebra.TensorProduct.one_def, one_mul] at he
  exact he

variable {τ : Type} [Fintype τ] {a : τ → H} {b : τ → B} {c : H ⊗[ℂ] B}
  {g r : Hˣ} {ν : Dˣ}

/-- In the conventions of NTV (37) and Proposition 5.7, the ribbon
element times the pivot is the inverse of the antipode of the Drinfeld
element. The sum below is that inverse, with the square of the
antipode transferred to the other leg of the canonical tensor. -/
def IsRibbonFormula (I : H →ₐ[ℂ] D) (K : B →ₗ[ℂ] D) (g : Hˣ)
    (a : τ → H) (b : τ → B) (ν : Dˣ) : Prop :=
  ν.val * I g.val = ∑ i, K (b i) * I ((↑g⁻¹ : H) * a i * g.val)

private theorem fold_pivot
    (hc : c = ∑ i, a i ⊗ₜ[ℂ] b i) (hν : IsRibbonFormula I K g a b ν) :
    fold I K (↑g⁻¹ : H) c = ν.val := by
  apply (g.map I.toMonoidHom).isUnit.mul_right_cancel
  change fold I K (↑g⁻¹ : H) c * I g.val = ν.val * I g.val
  rw [hν, hc, map_sum, Finset.sum_mul]
  simp only [fold_tmul, map_mul, mul_assoc]

include hK in
private theorem fold_crossing
    (hc : c = ∑ i, a i ⊗ₜ[ℂ] b i) (hν : IsRibbonFormula I K g a b ν)
    (hgl : r * g = l) (hs : K (j (↑l⁻¹ : H)) = I (↑l⁻¹ : H))
    (hr : ((↑r⁻¹ : H) ⊗ₜ[ℂ] (1 : B)) * c = c * ((1 : H) ⊗ₜ[ℂ] j (↑l⁻¹ : H))) :
    fold I K (↑l⁻¹ : H) c = I (↑l⁻¹ : H) * ν.val := by
  have he : (↑l⁻¹ : H) = (↑g⁻¹ : H) * (↑r⁻¹ : H) := by rw [← hgl, mul_inv_rev]; rfl
  have hl : fold I K (↑l⁻¹ : H) c =
      fold I K (↑g⁻¹ : H) (((↑r⁻¹ : H) ⊗ₜ[ℂ] (1 : B)) * c) := by
    rw [fold_eq, fold_eq I K (↑g⁻¹ : H), ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, he]
  rw [hl, hr, fold_mul_tmul I hK, hs, fold_pivot hc hν, map_one, mul_one]

include hK in
private theorem fold_mul
    (ht : fold I K (↑l⁻¹ : H) c = I (↑l⁻¹ : H) * ν.val)
    (hz : ∀ d, Commute ν.val d) (x : H ⊗[ℂ] B) :
    fold I K (↑l⁻¹ : H) (c * x) = ν.val * fold I K (↑l⁻¹ : H) x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [fold_mul_tmul I hK, ht, fold_tmul, map_mul, ← mul_assoc, ← (hz _).eq]
    simp only [mul_assoc]
  | add _ _ hy hz => rw [mul_add, map_add, map_add, hy, hz, mul_add]

/-- Two applications already land in the intersection of the two
supports. For a weak Hopf crossing the slide equation is BNS (2.8a,b). -/
theorem support_mul_pow (hpc : p * c = c) (hslide : q * c = c * p) (n : ℕ) :
    p * q * c ^ (n + 2) = c ^ (n + 2) := by
  have h : p * q * (c * c) = c * c := by
    rw [← mul_assoc, mul_assoc p q, hslide, ← mul_assoc, hpc, mul_assoc, hpc]
  rw [Nat.add_comm, pow_add, pow_two, ← mul_assoc, h]

include hK in
private theorem fold_pow
    (ht : fold I K (↑l⁻¹ : H) c = I (↑l⁻¹ : H) * ν.val)
    (hz : ∀ d, Commute ν.val d) (n : ℕ) :
    fold I K (↑l⁻¹ : H) (c ^ (n + 1)) = ν.val ^ (n + 1) * I (↑l⁻¹ : H) := by
  induction n with
  | zero => rw [zero_add, pow_one, pow_one, ht, (hz _).eq]
  | succ n ih =>
    rw [pow_succ', pow_succ' ν.val (n + 1), fold_mul hK ht hz, ih, mul_assoc]

section Period

variable [StarRing H] [StarModule ℂ H] [StarRing B] [StarModule ℂ B]
    (hK : ∀ x y, K (x * y) = K y * K x)
    (hker : LinearMap.ker (fold I K 1) ≤ relations L R j k)
    (hpq : Commute p q) (hps : star p = p)
    (hpc : p * c = c) (hslide : q * c = c * p)
    (hL : ∀ z ∈ L, star (l.val * z * (↑l⁻¹ : H)) ∈ L)
    (hp : ∀ z ∈ L, (z ⊗ₜ[ℂ] (1 : B)) * p = ((1 : H) ⊗ₜ[ℂ] j z) * p)
    (hj : ∀ z ∈ L, star (j (star (l.val * z * (↑l⁻¹ : H)))) = j z)
    (hR : ∀ y ∈ R, Commute l.val y)
    (hq : ∀ y ∈ R, q * (y ⊗ₜ[ℂ] (1 : B)) = q * ((1 : H) ⊗ₜ[ℂ] k y))
    (hc : c = ∑ i, a i ⊗ₜ[ℂ] b i) (hν : IsRibbonFormula I K g a b ν)
    (hgl : r * g = l) (hs : K (j (↑l⁻¹ : H)) = I (↑l⁻¹ : H))
    (hr : ((↑r⁻¹ : H) ⊗ₜ[ℂ] (1 : B)) * c = c * ((1 : H) ⊗ₜ[ℂ] j (↑l⁻¹ : H)))
    (hz : ∀ d, Commute ν.val d)

include hK hker hpq hps hpc hslide hL hp hj hR hq hc hν hgl hs hr hz

/-- The canonical crossing and the ribbon element have exactly the same
periods from step two onward. The assumptions specify the double
presentation, two base projections and the ribbon formula. No
periodicity of the crossing or order bound for the ribbon is assumed. -/
theorem pow_add_eq_iff_ribbon_pow_eq_one (n m : ℕ) :
    c ^ (n + m + 2) = c ^ (n + 2) ↔ ν.val ^ m = 1 := by
  let F := fold I K (↑l⁻¹ : H)
  have ht := fold_crossing hK hc hν hgl hs hr
  have hpow (k : ℕ) : F (c ^ (k + 2)) = ν.val ^ (k + 2) * I (↑l⁻¹ : H) :=
    fold_pow hK ht hz (k + 1)
  have he : F (c ^ (n + m + 2)) = F (c ^ (n + 2)) ↔ ν.val ^ m = 1 := by
    rw [hpow, hpow, Nat.add_right_comm n m 2, pow_add]
    have hi : IsUnit (I (↑l⁻¹ : H)) := ((l⁻¹).map I.toMonoidHom).isUnit
    rw [hi.mul_left_inj, (ν.isUnit.pow _).mul_eq_left]
  refine ⟨fun h ↦ he.mp (congrArg F h), fun h ↦ ?_⟩
  have hk : F (c ^ (n + m + 2) - c ^ (n + 2)) = 0 := by
    rw [map_sub, he.mpr h, sub_self]
  have hh := support_mul_eq_zero_of_fold_eq_zero hker hpq (target_balance hps hL hp hj)
    (source_balance hR hq) hk
  rw [mul_sub, support_mul_pow hpc hslide, support_mul_pow hpc hslide] at hh
  exact sub_eq_zero.mp hh

/-- In separating simple representations, the three-monodromy determinant
equations imply eventual periodicity of the crossing with transient at
most two. The ribbon identity and the equations are explicit inputs. -/
theorem exists_period_after_two {ι : Type} [Fintype ι] {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, D →ₐ[ℂ] Module.End ℂ (V i))
    (hρ : ∀ x y, (∀ i, ρ i x = ρ i y) → x = y)
    (θ : ι → ℂˣ) (hθ : ∀ i, ρ i ν.val = algebraMap ℂ _ (θ i : ℂ))
    (n : ι → ℕ) (m : ι → ι → ℕ)
    (hn : ∀ i, 0 < n i) (hm : ∀ i, ∑ j, m i j = 3 * n i)
    (hbal : ∀ i, θ i ^ (4 * n i) = ∏ j, θ j ^ m i j) :
    ∃ N : ℕ, 0 < N ∧ c ^ (N + 2) = c ^ 2 := by
  obtain ⟨N, hN, he⟩ := exists_twist_exponent θ n m hn hm hbal
  refine ⟨N, hN, ?_⟩
  have hv : ν.val ^ N = 1 := by
    apply hρ
    intro i
    rw [map_pow, map_one, hθ, ← map_pow, ← Units.val_pow_eq_pow_val, he, Units.val_one,
      map_one]
  simpa only [zero_add] using
    (pow_add_eq_iff_ribbon_pow_eq_one hK hker hpq hps hpc hslide hL hp hj hR hq hc hν
      hgl hs hr hz 0 N).mpr hv

end Period

end MPOTensor.Double
