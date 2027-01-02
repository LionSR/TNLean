/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.Labelled

/-!
# Tracing the spins of one branch

The sitewise evaluation of a product of patch states is the product
of evaluations on each patch and fixed spin. A patch missed by all
labels contributes its squared norm.
-/

@[expose] public section

open ManyBody Matrix
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Periodic

namespace Test

variable {W V : Type} {q m r n : ℕ}

theorem evaluate_missed [Fintype V] [DecidableEq V] (S : W → V → Prop)
    (hS : ∀ i v, ¬S i v) (ψ : Ket V q) (hψ : ‖ψ‖ = 1) (x y : W → Fin q) :
    evaluate S ψ x y = 1 := by
  let diag (u : V → Fin q) (v : V) := (u v, u v)
  have hd : Function.Injective diag := fun a b h ↦ funext fun v ↦ congrArg Prod.fst (congrFun h v)
  have ht : (∑ z, ψ z * conj (ψ z)) = 1 := by
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum,
      ← EuclideanSpace.norm_sq_eq, hψ, one_pow, Complex.ofReal_one]
  symm
  rw [← ht]
  refine Fintype.sum_of_injective diag hd _ _ ?_ ?_
  · intro u hu
    have he : ¬∀ v, (u v).1 = (u v).2 := fun e ↦
      hu ⟨fun v ↦ (u v).1, funext fun v ↦ Prod.ext rfl (e v)⟩
    obtain ⟨v, hv⟩ := not_forall.mp he
    have h : ¬Fits S x y v (u v) :=
      fun e ↦ hv (e.2 (fun ⟨i, hi⟩ ↦ hS i v hi))
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (factor_zero h), mul_zero]
  · intro u
    have hf (v : V) : Fits S x y v (diag u v) :=
      ⟨fun i hi ↦ (hS i v hi).elim, fun _ ↦ rfl⟩
    rw [Finset.prod_eq_one fun v _ ↦ factor_one (hf v), mul_one]
    rfl

private theorem fixed (v : V) (s : Fin q) (S : W → V → Prop) (x y : W → Fin q) :
    (∑ z : Fin q × Fin q, (if z.1 = s then (1 : ℂ) else 0) *
      conj (if z.2 = s then (1 : ℂ) else 0) * factor S x y v z) =
      factor S x y v (s, s) := by
  rw [Fintype.sum_eq_single (s, s)]
  · simp
  · rintro ⟨a, b⟩ he
    by_cases h : a = s
    · subst a
      have hd : b ≠ s := fun h ↦ he (Prod.ext rfl h)
      simp [hd]
    · simp [h]

variable [NeZero n] (hq : 2 ≤ q) (g : Grid (period r m) n)

private theorem pair_branch (ψ : Ket (Point m) q) (u : Site n → Fin q × Fin q) :
    pair (branchKet hq g ψ) u = (∏ a : g.Tile, pair ψ (g.layout.atTile a u)) *
      ∏ v : g.layout.Filler,
        (if (u v.val).1 = record hq r (g.read v.val) then (1 : ℂ) else 0) *
        conj (if (u v.val).2 = record hq r (g.read v.val) then (1 : ℂ) else 0) := by
  simp only [pair, branchKet, WithLp.ofLp_toLp, branch, map_mul, map_prod,
    Finset.prod_mul_distrib, Layout.atTile]
  rw [mul_mul_mul_comm]
  rfl

/-- A test may straddle any number of copies in this identity. -/
theorem branch_product (ψ : Ket (Point m) q) (S : W → Site n → Prop) (x y : W → Fin q) :
    evaluate S (branchKet hq g ψ) x y =
      (∏ a : g.Tile, evaluate (fun i p ↦ S i (g.layout (a, p))) ψ x y) *
      ∏ v : g.layout.Filler, factor S x y v.val
        (record hq r (g.read v.val), record hq r (g.read v.val)) := by
  let f (a : g.Tile) (u : Point m → Fin q × Fin q) :=
    pair ψ u * ∏ p, factor S x y (g.layout (a, p)) (u p)
  let h (v : g.layout.Filler) (z : Fin q × Fin q) :=
    (if z.1 = record hq r (g.read v.val) then (1 : ℂ) else 0) *
      conj (if z.2 = record hq r (g.read v.val) then (1 : ℂ) else 0) * factor S x y v.val z
  refine Eq.trans ?_ ((g.layout.sum_products f h).trans ?_)
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [pair_branch, g.layout.product (fun v ↦ factor S x y v (u v))]
    simp only [f, h, Finset.prod_mul_distrib]
    rw [mul_mul_mul_comm]
    rfl
  · refine congrArg₂ (· * ·) ?_ (Fintype.prod_congr _ _ fun v ↦ fixed v.val _ S x y)
    rfl

end Test

end TNLean.PEPS.Approximation.Periodic
