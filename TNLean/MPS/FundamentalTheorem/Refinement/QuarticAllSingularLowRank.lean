/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Totient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# Low-rank all-singular foundations and rank-three invertible-square lemma on `M_4(ℂ)`

Develops the elementary algebraic foundations for the classification of kernel-free
all-singular subspaces of `M_4(ℂ)` and the unconditional `D = 4` root-rank bound for
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. Univariate polynomial nonvanishing and cancellation lemmas over `ℂ`.
2. Explicit `4 × 4` row-3 cofactor determinant expansion (`det_fin_four_row3`) and the
   four block identities extracted from `det(t • diag(1, 1, 1, 0) + B) = 0`.
3. Rank-`≤ 1` `M_4(ℂ)` dichotomy (`allSingular_rank_le_one_fin_four`), 3-vector cross product
   (`cross3`), and `3 + 1` block-diagonal embedding (`blockDiag31One`).
4. Left-right diagonal normal forms `diag(1, 1, 0, 0)` and `diag(1, 1, 1, 0)`, and `3 × 3`
   minor rank criteria on `M_4(ℂ)`.
5. The master rank-3 invertible-square lemma (`exists_isUnit_mem_sq_of_rank_three_mul`).

**Scope restriction (algebraic `M_4(ℂ)` foundation):** Provides the polynomial, low-rank,
normal-form, and rank-3 invertible-square results used to resolve `D = 4` and multi-4-block
roots for arXiv:1708.00029, Theorem 4.1; see `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open scoped Matrix BigOperators

namespace Matrix

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Vec4 := Fin 4 → ℂ

/-! ## Polynomial nonvanishing and cancellation lemmas -/

/-- If a finite family of univariate complex polynomials are all nonzero, there exists `t ∈ ℂ`
where all of them are simultaneously nonzero. -/
theorem exists_forall_eval_ne_zero {ι : Type*} (s : Finset ι) (p : ι → Polynomial ℂ)
    (hp : ∀ i ∈ s, p i ≠ 0) : ∃ t : ℂ, ∀ i ∈ s, (p i).eval t ≠ 0 := by
  classical
  let P : Polynomial ℂ := ∏ i ∈ s, p i
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset P.roots.toFinset
  have hPt : P.eval t ≠ 0 := fun h0 =>
    ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr h0))
  refine ⟨t, fun i hi => ?_⟩
  rw [show P.eval t = ∏ j ∈ s, (p j).eval t by simp [P, Polynomial.eval_prod]] at hPt
  exact Finset.prod_ne_zero_iff.mp hPt i hi

/-- If a univariate complex polynomial `q` vanishes whenever finitely many nonzero polynomials
`p i` are all nonzero, then `q = 0`. -/
theorem eq_zero_of_forall_eval_ne_zero {ι : Type*} (s : Finset ι) (p : ι → Polynomial ℂ)
    (hp : ∀ i ∈ s, p i ≠ 0) (q : Polynomial ℂ)
    (hq : ∀ t : ℂ, (∀ i ∈ s, (p i).eval t ≠ 0) → q.eval t = 0) : q = 0 := by
  classical
  let P : Polynomial ℂ := ∏ i ∈ s, p i
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
  have hPq : P * q = 0 := by
    by_contra hne
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (P * q).roots.toFinset
    have h0 : (P * q).eval t = 0 := by
      rw [Polynomial.eval_mul]
      by_cases hall : ∀ i ∈ s, (p i).eval t ≠ 0
      · rw [hq t hall, mul_zero]
      · push Not at hall; obtain ⟨i, hi, hi0⟩ := hall
        rw [show P.eval t = ∏ j ∈ s, (p j).eval t by simp [P, Polynomial.eval_prod],
          Finset.prod_eq_zero hi hi0, zero_mul]
    exact ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0))
  exact (mul_eq_zero.mp hPq).resolve_left hP

/-- If a nonzero complex linear functional `f` satisfies `f v * q v = 0` for a polynomial map `q`
of degree at most `3` along every affine line, then `q` vanishes identically. -/
theorem eq_zero_of_lin_mul_cubic_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : V →ₗ[ℂ] ℂ) (hf : ∃ x, f x ≠ 0) (q : V → ℂ)
    (hpoly : ∀ x y : V, ∃ a b c d : ℂ,
      ∀ t : ℂ, q (x + t • y) = a + b * t + c * t ^ 2 + d * t ^ 3)
    (hZ : ∀ v : V, f v * q v = 0) : ∀ v : V, q v = 0 := by
  obtain ⟨y, hy⟩ := hf; intro x; obtain ⟨a, b, c, d, hq⟩ := hpoly x y
  let pf : Polynomial ℂ := Polynomial.C (f x) + Polynomial.C (f y) * Polynomial.X
  let pq : Polynomial ℂ := Polynomial.C a + Polynomial.C b * Polynomial.X +
    Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C d * Polynomial.X ^ 3
  have hpf : pf ≠ 0 := fun h0 => hy <| by
    simpa [pf] using congrArg (fun r : Polynomial ℂ => r.coeff 1) h0
  have hpq : pq = 0 := eq_zero_of_forall_eval_ne_zero ({()} : Finset Unit) (fun _ => pf)
    (fun _ _ => hpf) pq fun t ht => by
      have hft : f (x + t • y) ≠ 0 := by
        have h := ht () (Finset.mem_singleton_self ())
        simpa only [pf, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, map_add, map_smul, smul_eq_mul, mul_comm t (f y)] using h
      have hz := (mul_eq_zero.mp (hZ (x + t • y))).resolve_left hft
      simpa only [pq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, hq t] using hz
  have h0 := congrArg (Polynomial.eval 0) hpq; have hx0 := hq 0
  simp only [zero_smul, add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at hx0
  simpa [pq, hx0] using h0

/-- If two quadratic maps `p, q` on a complex vector space satisfy `p v * q v = 0` everywhere,
then either `p` or `q` vanishes identically. -/
theorem eq_zero_or_eq_zero_of_quad_mul_quad {V : Type*} [AddCommGroup V] [Module ℂ V]
    (p q : V → ℂ)
    (hp : ∀ x y : V, ∃ a b c : ℂ, ∀ t : ℂ, p (x + t • y) = a + b * t + c * t ^ 2)
    (hq : ∀ x y : V, ∃ a b c : ℂ, ∀ t : ℂ, q (x + t • y) = a + b * t + c * t ^ 2)
    (hZ : ∀ v : V, p v * q v = 0) : (∀ v, p v = 0) ∨ (∀ v, q v = 0) := by
  by_cases hp0 : ∀ v, p v = 0
  · exact Or.inl hp0
  · right; push Not at hp0; obtain ⟨y, hy⟩ := hp0; intro x
    obtain ⟨u₁, v₁, w₁, hpD⟩ := hp y (x - y); obtain ⟨u₂, v₂, w₂, hqD⟩ := hq y (x - y)
    let p1 : Polynomial ℂ :=
      Polynomial.C u₁ + Polynomial.C v₁ * Polynomial.X + Polynomial.C w₁ * Polynomial.X ^ 2
    let q1 : Polynomial ℂ :=
      Polynomial.C u₂ + Polynomial.C v₂ * Polynomial.X + Polynomial.C w₂ * Polynomial.X ^ 2
    have hp1 : p1 ≠ 0 := fun h0 => hy <| by
      have h := congrArg (Polynomial.eval 0) h0; have hy0 := hpD 0
      simp only [zero_smul, add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at hy0
      simpa [p1, hy0] using h
    have hq1 : q1 = 0 := eq_zero_of_forall_eval_ne_zero ({()} : Finset Unit) (fun _ => p1)
      (fun _ _ => hp1) q1 fun t ht => by
        have hpt : p (y + t • (x - y)) ≠ 0 := by
          have h := ht () (Finset.mem_singleton_self ())
          simpa only [p1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X, hpD t] using h
        have hz := (mul_eq_zero.mp (hZ (y + t • (x - y)))).resolve_left hpt
        simpa only [q1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, hqD t] using hz
    have h1 := congrArg (Polynomial.eval 1) hq1; have hx1 := hqD 1
    simp only [one_smul, add_sub_cancel, mul_one, one_pow] at hx1
    simpa [q1, hx1] using h1

/-- If three complex linear functionals `f, g, h` satisfy `f v * g v * h v = 0` everywhere and
`f` and `g` are not identically zero, then `h` vanishes identically. -/
theorem mul_three_lin_force_third {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f g h : V →ₗ[ℂ] ℂ) (hZ : ∀ v, f v * g v * h v = 0)
    (hx : ∃ x, f x ≠ 0) (hy : ∃ y, g y ≠ 0) : ∀ z, h z = 0 := by
  obtain ⟨x, hx0⟩ := hx; obtain ⟨y, hy0⟩ := hy
  obtain ⟨w, hw1, hw2⟩ : ∃ w, f w ≠ 0 ∧ g w ≠ 0 := by
    by_cases h1 : g x ≠ 0; · exact ⟨x, hx0, h1⟩
    by_cases h2 : f y ≠ 0; · exact ⟨y, h2, hy0⟩
    push Not at h1 h2; exact ⟨x + y, by simp [h2, hx0], by simp [h1, hy0]⟩
  intro z
  let pf : Polynomial ℂ := Polynomial.C (f w) + Polynomial.C (f z) * Polynomial.X
  let pg : Polynomial ℂ := Polynomial.C (g w) + Polynomial.C (g z) * Polynomial.X
  let ph : Polynomial ℂ := Polynomial.C (h w) + Polynomial.C (h z) * Polynomial.X
  have hpf : pf ≠ 0 := fun h0 => hw1 (by simpa [pf] using congrArg (Polynomial.eval 0) h0)
  have hpg : pg ≠ 0 := fun h0 => hw2 (by simpa [pg] using congrArg (Polynomial.eval 0) h0)
  have hph : ph = 0 := eq_zero_of_forall_eval_ne_zero ({0, 1} : Finset (Fin 2))
    (fun i => if i = 0 then pf else pg)
    (fun i _ => by fin_cases i <;> simpa using ‹_›) ph fun t ht => by
      have hf1 : f (w + t • z) ≠ 0 := by
        have h1 : pf.eval t ≠ 0 := by simpa using ht 0 (by simp)
        simpa only [pf, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, map_add, map_smul, smul_eq_mul, mul_comm t (f z)] using h1
      have hg1 : g (w + t • z) ≠ 0 := by
        have h1 : pg.eval t ≠ 0 := by simpa using ht 1 (by simp)
        simpa only [pg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, map_add, map_smul, smul_eq_mul, mul_comm t (g z)] using h1
      have h0 := (mul_eq_zero.mp (hZ (w + t • z))).resolve_left (mul_ne_zero hf1 hg1)
      simpa only [ph, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, map_add, map_smul, smul_eq_mul, mul_comm t (h z)] using h0
  simpa [ph] using congrArg (fun r : Polynomial ℂ => r.coeff 1) hph

/-- Explicit cofactor expansion of a `4 × 4` complex matrix determinant along row `3`. -/
theorem det_fin_four_row3 (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
      -M 3 0 * (M 0 1 * M 1 2 * M 2 3 - M 0 1 * M 1 3 * M 2 2 - M 0 2 * M 1 1 * M 2 3 +
          M 0 2 * M 1 3 * M 2 1 + M 0 3 * M 1 1 * M 2 2 - M 0 3 * M 1 2 * M 2 1) +
       M 3 1 * (M 0 0 * M 1 2 * M 2 3 - M 0 0 * M 1 3 * M 2 2 - M 0 2 * M 1 0 * M 2 3 +
          M 0 2 * M 1 3 * M 2 0 + M 0 3 * M 1 0 * M 2 2 - M 0 3 * M 1 2 * M 2 0) -
       M 3 2 * (M 0 0 * M 1 1 * M 2 3 - M 0 0 * M 1 3 * M 2 1 - M 0 1 * M 1 0 * M 2 3 +
          M 0 1 * M 1 3 * M 2 0 + M 0 3 * M 1 0 * M 2 1 - M 0 3 * M 1 1 * M 2 0) +
       M 3 3 * (M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
          M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0) := by
  rw [Matrix.det_succ_row M 3, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  norm_num [Fin.lt_def]; ring

/-- If `det(t • diag(1, 1, 1, 0) + B) = 0` for all `t ∈ ℂ`, then writing `B` in `3 + 1`
blocks `(X, u; vᵀ, c)` yields the four identities `c = 0`, `vᵀ u = 0`, `vᵀ X u = 0`, and
`vᵀ X² u = 0`. -/
theorem det_add_diag1110_identities (B : Matrix (Fin 4) (Fin 4) ℂ)
    (hDet : ∀ t : ℂ, (t • Matrix.diagonal ![1, 1, 1, 0] + B).det = 0) :
    let X : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => B i.castSucc j.castSucc
    let u : Fin 3 → ℂ := fun i => B i.castSucc 3
    let v : Fin 3 → ℂ := fun j => B 3 j.castSucc
    B 3 3 = 0 ∧ v ⬝ᵥ u = 0 ∧ v ⬝ᵥ (X *ᵥ u) = 0 ∧ v ⬝ᵥ ((X * X) *ᵥ u) = 0 := by
  intro X u v
  let E : Mat4 := Matrix.diagonal ![1, 1, 1, 0]
  have hm1 := hDet (-1); have h0 := hDet 0; have h1 := hDet 1; have h2 := hDet 2
  rw [det_fin_four_row3] at hm1 h0 h1 h2
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, ↓reduceIte,
    zero_add, mul_zero, mul_one] at hm1 h0 h1 h2
  have hc : B 3 3 = 0 := (mul_eq_zero.mp (show (6 : ℂ) * B 3 3 = 0 by
    linear_combination h2 - 3 * h1 + 3 * h0 - hm1)).resolve_left (by norm_num)
  rw [hc] at hm1 h0 h1 h2
  have hvu : v ⬝ᵥ u = 0 := (mul_eq_zero.mp (show (-2 : ℂ) * (v ⬝ᵥ u) = 0 by
    simp only [v, u, dotProduct, Fin.sum_univ_three, Fin.isValue, Fin.castSucc_zero,
      Fin.castSucc_one, Fin.reduceCastSucc]
    linear_combination h1 + hm1 - 2 * h0)).resolve_left (by norm_num)
  have hvXu : v ⬝ᵥ (X *ᵥ u) = 0 := by
    have h6 : (6 : ℂ) * (v ⬝ᵥ (X *ᵥ u) - (B 0 0 + B 1 1 + B 2 2) * (v ⬝ᵥ u)) = 0 := by
      simp only [X, u, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc]
      linear_combination 3 * (h1 - hm1) - (h2 - 3 * h1 + 3 * h0 - hm1)
    rw [hvu, mul_zero, sub_zero] at h6
    exact (mul_eq_zero.mp h6).resolve_left (by norm_num)
  have hvX2u : v ⬝ᵥ ((X * X) *ᵥ u) = 0 := by
    have hσ : (B 0 0 * B 1 1 + B 0 0 * B 2 2 + B 1 1 * B 2 2 -
        B 0 1 * B 1 0 - B 0 2 * B 2 0 - B 1 2 * B 2 1) * (v ⬝ᵥ u) = 0 := by rw [hvu, mul_zero]
    have htrX : (B 0 0 + B 1 1 + B 2 2) * (v ⬝ᵥ (X *ᵥ u)) = 0 := by rw [hvXu, mul_zero]
    simp only [X, u, v, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc]
      at hσ htrX ⊢
    linear_combination -h0 - hσ + htrX
  exact ⟨hc, hvu, hvXu, hvX2u⟩

/-! ## Rank-`≤ 1` `M_4(ℂ)` dichotomy -/

/-- Every rank-`≤ 1` subspace `S ⊆ M_4(ℂ)` either maps all of `ℂ⁴` into a common 1-dimensional
subspace `ℂ ∙ a` or annihilates a common 3-dimensional subspace `V₃ ⊆ ℂ⁴`. -/
theorem allSingular_rank_le_one_fin_four (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hRank : ∀ M ∈ S, finrank ℂ (LinearMap.range M.mulVecLin) ≤ 1) :
    (∃ a : Fin 4 → ℂ, a ≠ 0 ∧ ∀ M ∈ S, LinearMap.range M.mulVecLin ≤ ℂ ∙ a) ∨
    (∃ V₃ : Submodule ℂ (Fin 4 → ℂ), finrank ℂ V₃ = 3 ∧
      ∀ M ∈ S, ∀ v ∈ V₃, M *ᵥ v = 0) := by
  by_cases hBot : S = ⊥
  · refine Or.inr ⟨LinearMap.ker (LinearMap.proj (0 : Fin 4)), ?_, fun M hM _ _ => by
      rw [show M = 0 from (Submodule.mem_bot (R := ℂ)).mp (hBot ▸ hM), Matrix.zero_mulVec]⟩
    have hr := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 0)
    rw [LinearMap.range_eq_top.mpr fun c => ⟨Pi.single 0 c, by simp⟩,
      finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hr; omega
  have hSp {M : Mat4} (hM : M ∈ S) {u : Vec4} (hu : M *ᵥ u ≠ 0) :
      (ℂ ∙ (M *ᵥ u)) = LinearMap.range M.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨u, rfl⟩))
      (by rw [finrank_span_singleton hu]; exact (le_antisymm (hRank M hM)
        (Nat.pos_of_ne_zero fun h0 =>
          hu ((Submodule.mem_bot (R := ℂ)).mp (Submodule.finrank_eq_zero.mp h0 ▸ ⟨u, rfl⟩)))).symm)
  obtain ⟨A, hAS, hAne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hBot
  obtain ⟨w, haw⟩ : ∃ w : Vec4, A *ᵥ w ≠ 0 := by_contra fun h => hAne <| by
    push Not at h; ext i j
    simpa [Matrix.mulVec_single_one] using congrFun (h (Pi.single j 1)) i
  set a : Vec4 := A *ᵥ w
  by_cases hImg : ∀ B ∈ S, LinearMap.range B.mulVecLin ≤ ℂ ∙ a
  · exact Or.inl ⟨a, haw, hImg⟩
  · right; push Not at hImg; obtain ⟨B₀, hB₀S, hB₀Img⟩ := hImg
    have hKer (B : Mat4) (hBS : B ∈ S) (hBI : ¬ LinearMap.range B.mulVecLin ≤ ℂ ∙ a) :
        LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
      obtain ⟨v, hbv⟩ : ∃ v : Vec4, B *ᵥ v ∉ ℂ ∙ a := by_contra fun h =>
        hBI fun _ ⟨v, hv⟩ => by push Not at h; exact hv ▸ h v
      have hBsp := hSp hBS fun h => hbv (h ▸ Submodule.zero_mem _)
      intro x hxA; rw [LinearMap.mem_ker] at hxA ⊢; by_contra hBx
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by rw [hBsp]; exact ⟨x, rfl⟩)
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (by rw [hBsp]; exact ⟨w, rfl⟩)
      change c • (B *ᵥ v) = B *ᵥ x at hc; change d • (B *ᵥ v) = B *ᵥ w at hd
      have hu1 : (A + B) *ᵥ x = c • (B *ᵥ v) := by
        rw [Matrix.add_mulVec, show A *ᵥ x = 0 from hxA, zero_add]; exact hc.symm
      have hABsp := hSp (S.add_mem hAS hBS) (u := x) (hu1 ▸ smul_ne_zero
        (fun h0 => hBx (by change B *ᵥ x = 0; rw [← hc, h0, zero_smul]))
        fun h => hbv (h ▸ Submodule.zero_mem _))
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (by
        rw [hABsp]; exact ⟨w, show (A + B) *ᵥ w = a + d • (B *ᵥ v) by rw [Matrix.add_mulVec, ← hd]⟩)
      rw [hu1, smul_smul] at ht
      have ha : a = (t * c - d) • (B *ᵥ v) := by rw [sub_smul]; exact eq_sub_of_add_eq ht.symm
      exact hbv (Submodule.mem_span_singleton.mpr ⟨(t * c - d)⁻¹, by
        rw [ha, smul_smul, inv_mul_cancel₀ fun h0 => haw (by rw [ha, h0, zero_smul]), one_smul]⟩)
    have hKerDim : finrank ℂ (LinearMap.ker A.mulVecLin) = 3 := by
      have hr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      have hA1 : finrank ℂ (LinearMap.range A.mulVecLin) = 1 := by
        rw [← hSp hAS haw, finrank_span_singleton haw]
      rw [hA1, Module.finrank_fin_fun] at hr; omega
    refine ⟨LinearMap.ker A.mulVecLin, hKerDim, fun C hCS x hxK => ?_⟩
    by_cases hC : LinearMap.range C.mulVecLin ≤ ℂ ∙ a
    · have hBC : ¬ LinearMap.range (B₀ + C).mulVecLin ≤ ℂ ∙ a := fun hle => hB₀Img fun _ ⟨v, hv⟩ =>
        hv ▸ (show B₀.mulVecLin v = (B₀ + C) *ᵥ v - C *ᵥ v by simp [Matrix.add_mulVec]) ▸
          Submodule.sub_mem _ (hle ⟨v, rfl⟩) (hC ⟨v, rfl⟩)
      have h1 : B₀ *ᵥ x = 0 := LinearMap.mem_ker.mp (hKer B₀ hB₀S hB₀Img hxK)
      have h2 : (B₀ + C) *ᵥ x = 0 := LinearMap.mem_ker.mp (hKer _ (S.add_mem hB₀S hCS) hBC hxK)
      rwa [Matrix.add_mulVec, h1, zero_add] at h2
    · exact LinearMap.mem_ker.mp (hKer C hCS hC hxK)

/-! ## Diagonal left-right normal forms and `3 × 3` minor rank criteria on `M_4(ℂ)` -/

private theorem isUnit_of_isCompl_cols {r s : ℕ} (hrs : r + s = 4)
    {U K : Submodule ℂ Vec4} (hDisj : U ⊓ K = ⊥)
    {u : Fin r → Vec4} {k : Fin s → Vec4}
    (huM : ∀ i, u i ∈ U) (hkM : ∀ j, k j ∈ K)
    (huLi : LinearIndependent ℂ u) (hkLi : LinearIndependent ℂ k) :
    let e : Fin r ⊕ Fin s ≃ Fin 4 := finSumFinEquiv.trans (finCongr hrs)
    IsUnit (Matrix.of fun i j : Fin 4 => Sum.elim u k (e.symm j) i) := by
  intro e
  refine Matrix.linearIndependent_col_iff_isUnit.mp ?_
  change LinearIndependent ℂ (fun j : Fin 4 => Sum.elim u k (e.symm j))
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : (∑ a : Fin r, c (e (.inl a)) • u a) + (∑ b : Fin s, c (e (.inr b)) • k b) = 0 := by
    rw [show (∑ a : Fin r, c (e (.inl a)) • u a) + (∑ b : Fin s, c (e (.inr b)) • k b) =
        ∑ x : Fin r ⊕ Fin s, c (e x) • Sum.elim u k x by rw [Fintype.sum_sum_type]; rfl]
    refine (Finset.sum_congr rfl fun x _ => ?_).trans ((Equiv.sum_comp e _).trans hc)
    simp only [Equiv.symm_apply_apply]
  have hU0 : (∑ a : Fin r, c (e (.inl a)) • u a) = 0 :=
    (Submodule.mem_bot (R := ℂ)).mp <| hDisj ▸
      ⟨Submodule.sum_mem _ fun a _ => U.smul_mem _ (huM a), by
        rw [eq_neg_of_add_eq_zero_left hsum]
        exact Submodule.neg_mem _ (Submodule.sum_mem _ fun b _ => K.smul_mem _ (hkM b))⟩
  have hK0 : (∑ b : Fin s, c (e (.inr b)) • k b) = 0 := by rwa [hU0, zero_add] at hsum
  have hU := Fintype.linearIndependent_iff.mp huLi (fun a => c (e (.inl a))) hU0
  have hK := Fintype.linearIndependent_iff.mp hkLi (fun b => c (e (.inr b))) hK0
  intro j
  rcases h : e.symm j with a | b
  · simpa [show e (.inl a) = j from by rw [← h, e.apply_symm_apply]] using hU a
  · simpa [show e (.inr b) = j from by rw [← h, e.apply_symm_apply]] using hK b

private theorem exists_units_mul_eq_diag_of_rank_fin_four {A : Mat4} {r s : ℕ} (hrs : r + s = 4)
    (hRank : finrank ℂ (LinearMap.range A.mulVecLin) = r) :
    ∃ P Q : Mat4, IsUnit P ∧ IsUnit Q ∧
      P * A * Q = Matrix.diagonal (fun i : Fin 4 => if (i : ℕ) < r then (1 : ℂ) else 0) := by
  have hKdim : finrank ℂ (LinearMap.ker A.mulVecLin) = s := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [hRank, Module.finrank_fin_fun] at h; omega
  obtain ⟨U, hKU⟩ := Submodule.exists_isCompl (LinearMap.ker A.mulVecLin)
  have hUdim : finrank ℂ U = r := by
    have h := Submodule.finrank_add_eq_of_isCompl hKU
    rw [hKdim, Module.finrank_fin_fun] at h; omega
  let bU := Module.finBasisOfFinrankEq ℂ U hUdim
  let bK := Module.finBasisOfFinrankEq ℂ (LinearMap.ker A.mulVecLin) hKdim
  let u : Fin r → Vec4 := fun i => (bU i : Vec4)
  let k : Fin s → Vec4 := fun j => (bK j : Vec4)
  have huLi : LinearIndependent ℂ u := bU.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have hkLi : LinearIndependent ℂ k :=
    bK.linearIndependent.map' (LinearMap.ker A.mulVecLin).subtype (Submodule.ker_subtype _)
  let e : Fin r ⊕ Fin s ≃ Fin 4 := finSumFinEquiv.trans (finCongr hrs)
  let Q : Mat4 := Matrix.of fun i j => Sum.elim u k (e.symm j) i
  have hQ : IsUnit Q := isUnit_of_isCompl_cols hrs hKU.symm.inf_eq_bot
    (fun i => (bU i).property) (fun j => (bK j).property) huLi hkLi
  have hAuLi : LinearIndependent ℂ (fun i => A *ᵥ u i) :=
    Fintype.linearIndependent_iff.mpr fun c hc => Fintype.linearIndependent_iff.mp huLi c <|
      (Submodule.mem_bot (R := ℂ)).mp <| hKU.inf_eq_bot ▸
        ⟨LinearMap.mem_ker.mpr (by simpa [Matrix.mulVec_sum, Matrix.mulVec_smul] using hc),
        Submodule.sum_mem _ fun i _ => U.smul_mem _ (bU i).property⟩
  obtain ⟨W, hRW⟩ := Submodule.exists_isCompl (LinearMap.range A.mulVecLin)
  have hWdim : finrank ℂ W = s := by
    have h := Submodule.finrank_add_eq_of_isCompl hRW
    rw [hRank, Module.finrank_fin_fun] at h; omega
  let bW := Module.finBasisOfFinrankEq ℂ W hWdim
  let w : Fin s → Vec4 := fun j => (bW j : Vec4)
  have hwLi : LinearIndependent ℂ w := bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  obtain ⟨⟨P₀, P₀i, hP₀P₀i, hP₀iP₀⟩, hP₀eq⟩ := isUnit_of_isCompl_cols hrs hRW.inf_eq_bot
    (fun i => (⟨u i, rfl⟩ : A *ᵥ u i ∈ LinearMap.range A.mulVecLin)) (fun j => (bW j).property)
      hAuLi hwLi
  change P₀ = Matrix.of (fun i j => Sum.elim (fun i => A *ᵥ u i) w (e.symm j) i) at hP₀eq
  refine ⟨P₀i, Q, ⟨⟨P₀i, P₀, hP₀iP₀, hP₀P₀i⟩, rfl⟩, hQ, ?_⟩
  rw [Matrix.mul_assoc, show A * Q =
      P₀ * Matrix.diagonal (fun i : Fin 4 => if (i : ℕ) < r then (1 : ℂ) else 0) by
    ext i j; rw [Matrix.mul_diagonal]
    have hej : (∃ a : Fin r, e.symm j = .inl a ∧ (j : ℕ) < r) ∨
        (∃ b : Fin s, e.symm j = .inr b ∧ ¬ (j : ℕ) < r) := by
      rcases h : e.symm j with a | b
      · have hj : j = e (.inl a) := by rw [← h, e.apply_symm_apply]
        exact Or.inl ⟨a, rfl, by simp [hj, e]⟩
      · have hj : j = e (.inr b) := by rw [← h, e.apply_symm_apply]
        exact Or.inr ⟨b, rfl, by simp [hj, e]⟩
    rcases hej with ⟨a, ha, hlt⟩ | ⟨b, hb, hge⟩
    · simp only [hlt, ↓reduceIte, mul_one]; rw [hP₀eq]
      simp only [Matrix.of_apply, ha, Sum.elim_inl]
      change (∑ l, A i l * Q l j) = (A *ᵥ u a) i
      simp [Q, ha, Matrix.mulVec, dotProduct]
    · simp only [hge, ↓reduceIte, mul_zero]
      have hk0 : (A *ᵥ k b) i = 0 := congrFun (LinearMap.mem_ker.mp (bK b).property) i
      change (∑ l, A i l * Q l j) = 0
      simpa [Q, hb, Matrix.mulVec, dotProduct] using hk0,
    ← Matrix.mul_assoc, hP₀iP₀, Matrix.one_mul]

/-- Left-right normal form `diag(1, 1, 0, 0)` for a rank-2 matrix in `M_4(ℂ)`. -/
theorem exists_units_mul_eq_diag1100 {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hRank : finrank ℂ (LinearMap.range A.mulVecLin) = 2) :
    ∃ P Q : Matrix (Fin 4) (Fin 4) ℂ,
      IsUnit P ∧ IsUnit Q ∧ P * A * Q = Matrix.diagonal ![1, 1, 0, 0] := by
  obtain ⟨P, Q, hP, hQ, hEq⟩ :=
    exists_units_mul_eq_diag_of_rank_fin_four (r := 2) (s := 2) rfl hRank
  exact ⟨P, Q, hP, hQ,
    hEq.trans (congrArg Matrix.diagonal (funext fun i => by fin_cases i <;> simp))⟩

/-- Left-right normal form `diag(1, 1, 1, 0)` for a rank-3 matrix in `M_4(ℂ)`. -/
theorem exists_units_mul_eq_diag1110 {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hRank : finrank ℂ (LinearMap.range A.mulVecLin) = 3) :
    ∃ P Q : Matrix (Fin 4) (Fin 4) ℂ,
      IsUnit P ∧ IsUnit Q ∧ P * A * Q = Matrix.diagonal ![1, 1, 1, 0] := by
  obtain ⟨P, Q, hP, hQ, hEq⟩ :=
    exists_units_mul_eq_diag_of_rank_fin_four (r := 3) (s := 1) rfl hRank
  exact ⟨P, Q, hP, hQ,
    hEq.trans (congrArg Matrix.diagonal (funext fun i => by fin_cases i <;> simp))⟩

/-- A matrix `M ∈ M_4(ℂ)` of rank `3` admits a `3 × 3` submatrix with nonzero determinant. -/
theorem exists_submatrix_three_det_ne_zero_of_rank_three {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hRank : finrank ℂ (LinearMap.range M.mulVecLin) = 3) :
    ∃ r c : Fin 3 → Fin 4, (M.submatrix r c).det ≠ 0 := by
  by_contra hAll; push Not at hAll
  have hAdj0 : M.adjugate = 0 := Matrix.ext fun j i => by
    rw [Matrix.adjugate_apply, Matrix.zero_apply, Matrix.det_succ_row _ i]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hkj : k = j
    · subst hkj
      have hsub : (M.updateRow i (Pi.single k (1 : ℂ))).submatrix i.succAbove k.succAbove =
          M.submatrix i.succAbove k.succAbove := by
        ext a b; simp [Matrix.submatrix_apply]
      rw [hsub, hAll i.succAbove k.succAbove, mul_zero]
    · simp [Matrix.updateRow_self, Pi.single_eq_of_ne hkj]
  obtain ⟨P, Q, _, _, hEq⟩ := exists_units_mul_eq_diag1110 hRank
  have hEadj0 : (Matrix.diagonal (![1, 1, 1, 0] : Vec4)).adjugate = 0 := by
    rw [← hEq, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hAdj0, Matrix.zero_mul,
      Matrix.mul_zero]
  have h1 : (Matrix.diagonal (![1, 1, 1, 0] : Vec4)).adjugate 3 3 = 1 := by
    rw [Matrix.adjugate_apply, det_fin_four_row3]
    simp [Matrix.updateRow_apply]
  exact one_ne_zero (h1.symm.trans (congrFun (congrFun hEadj0 3) 3))

/-- The standard complex cross product on `ℂ³`. -/
def cross3 (a b : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Embeds a `3 × 3` matrix `T` into `M_4(ℂ)` as `diag(T, 1)`. -/
def blockDiag31One (T : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![T 0 0, T 0 1, T 0 2, 0],
    ![T 1 0, T 1 1, T 1 2, 0],
    ![T 2 0, T 2 1, T 2 2, 0],
    ![0, 0, 0, 1]]

private theorem blockDiag31One_castSucc_castSucc (T : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    blockDiag31One T i.castSucc j.castSucc = T i j := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem blockDiag31One_castSucc_last (T : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) :
    blockDiag31One T i.castSucc (Fin.last 3) = 0 := by
  fin_cases i <;> rfl

private theorem blockDiag31One_last_castSucc (T : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) :
    blockDiag31One T (Fin.last 3) j.castSucc = 0 := by
  fin_cases j <;> rfl

private theorem blockDiag31One_last_last (T : Matrix (Fin 3) (Fin 3) ℂ) :
    blockDiag31One T (Fin.last 3) (Fin.last 3) = 1 := rfl

/-- `blockDiag31One` is multiplicative: `diag(A, 1) * diag(B, 1) = diag(A * B, 1)`. -/
theorem blockDiag31One_mul (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    blockDiag31One A * blockDiag31One B = blockDiag31One (A * B) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j <;>
    simp only [blockDiag31One_castSucc_castSucc, blockDiag31One_castSucc_last,
      blockDiag31One_last_castSucc, blockDiag31One_last_last, Matrix.mul_apply, mul_zero,
      zero_mul, mul_one, Finset.sum_const_zero, add_zero, zero_add]

/-- `blockDiag31One 1 = 1`. -/
theorem blockDiag31One_one : blockDiag31One (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Conjugating `diag(1, 1, 1, 0)` by `blockDiag31One T` fixes `diag(1, 1, 1, 0)`. -/
theorem blockDiag31One_conj_diag1110 {T Tinv : Matrix (Fin 3) (Fin 3) ℂ} (hTiT : Tinv * T = 1) :
    blockDiag31One Tinv * Matrix.diagonal ![1, 1, 1, 0] * blockDiag31One T =
      Matrix.diagonal ![1, 1, 1, 0] := by
  have hd (k : Fin 3) : (![1, 1, 1, 0] : Vec4) k.castSucc = 1 := by fin_cases k <;> rfl
  have hl : (![1, 1, 1, 0] : Vec4) (Fin.last 3) = 0 := rfl
  have hEntry (a b : Fin 3) : ∑ k, Tinv a k * T k b = if a = b then 1 else 0 := by
    rw [← Matrix.mul_apply, hTiT, Matrix.one_apply]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [Matrix.mul_diagonal, hd, hl, mul_one, mul_zero, zero_mul, add_zero]
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j <;>
    simp only [blockDiag31One_castSucc_castSucc, blockDiag31One_castSucc_last,
      blockDiag31One_last_castSucc, hEntry, Matrix.diagonal_apply, hd, hl, mul_zero, zero_mul,
      Finset.sum_const_zero, Fin.castSucc_inj, Fin.castSucc_ne_last, ite_true, ite_false,
      (Fin.castSucc_ne_last _).symm]

/-- If a `3 × 3` submatrix of `M ∈ M_4(ℂ)` has nonzero determinant, then `rank M ≥ 3`. -/
theorem finrank_range_ge_three_of_submatrix_det_ne_zero {M : Matrix (Fin 4) (Fin 4) ℂ}
    {r c : Fin 3 → Fin 4} (hdet : (M.submatrix r c).det ≠ 0) :
    3 ≤ finrank ℂ (LinearMap.range M.mulVecLin) := by
  let pr : Vec4 →ₗ[ℂ] (Fin 3 → ℂ) := ⟨⟨fun v i => v (r i), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hTop : (LinearMap.range M.mulVecLin).map pr = ⊤ := eq_top_iff.mpr fun v _ => by
    obtain ⟨⟨B, Bi, hBBi, _⟩, hBeq⟩ :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hB : B = M.submatrix r c := hBeq
    let z : Fin 3 → ℂ := Bi *ᵥ v
    refine ⟨M *ᵥ (∑ j : Fin 3, z j • Pi.single (c j) 1), ⟨_, rfl⟩, funext fun i => ?_⟩
    change (M *ᵥ (∑ j : Fin 3, z j • Pi.single (c j) 1)) (r i) = v i
    rw [Matrix.mulVec_sum]
    have hEq' : (∑ j : Fin 3, (M *ᵥ (z j • Pi.single (c j) (1 : ℂ)))) (r i) = (B *ᵥ z) i := by
      simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_single_one, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ => by rw [hB]; simp [Matrix.submatrix_apply, mul_comm]
    rw [hEq', show B *ᵥ z = v by simp [z, Matrix.mulVec_mulVec, hBBi]]
  have h3 : 3 = finrank ℂ ((LinearMap.range M.mulVecLin).map pr) := by
    rw [hTop, finrank_top, Module.finrank_fin_fun]
  exact h3.le.trans (Submodule.finrank_map_le _ _)

/-! ## Master rank-3 invertible-square lemma -/

/-- **Master rank-3 invertible-square lemma on `M_4(ℂ)`.**
If `A, X, B, Y ∈ S ⊆ M_4(ℂ)` satisfy `rank(A * X) = 3`, `(A * X)ᵀ *ᵥ y₀ = 0`, `(A * X) *ᵥ x₀ = 0`,
and `y₀ ⬝ᵥ (B * Y *ᵥ x₀) ≠ 0`, then `S * S` contains an invertible matrix.
Source context: arXiv:1708.00029, Thm. 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_isUnit_mem_sq_of_rank_three_mul
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    {A X B Y : Matrix (Fin 4) (Fin 4) ℂ} (hA : A ∈ S) (hX : X ∈ S) (hB : B ∈ S) (hY : Y ∈ S)
    {y₀ x₀ : Fin 4 → ℂ} (hRank : finrank ℂ (LinearMap.range (A * X).mulVecLin) = 3)
    (hy₀ : (A * X)ᵀ *ᵥ y₀ = 0) (hx₀ : (A * X) *ᵥ x₀ = 0)
    (hne : y₀ ⬝ᵥ ((B * Y) *ᵥ x₀) ≠ 0) :
    ∃ G ∈ (S * S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)), IsUnit G := by
  obtain ⟨P, Q, ⟨⟨P, Pinv, hPPi, hPiP⟩, rfl⟩, ⟨⟨Q, Qinv, hQQi, hQiQ⟩, rfl⟩, hEq⟩ :=
    exists_units_mul_eq_diag1110 hRank
  let E : Mat4 := Matrix.diagonal ![1, 1, 1, 0]
  change P * (A * X) * Q = E at hEq
  let u : Vec4 := Qinv *ᵥ x₀; let w : Vec4 := Pinvᵀ *ᵥ y₀
  have hu : E *ᵥ u = 0 := by
    rw [← hEq, Matrix.mul_assoc P (A * X) Q, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      show Q *ᵥ u = x₀ by simp [u, Matrix.mulVec_mulVec, hQQi], hx₀, Matrix.mulVec_zero]
  have hw : E *ᵥ w = 0 := by
    have hEt : Eᵀ = E := Matrix.diagonal_transpose _
    rw [← hEt, ← hEq, Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec,
      show Pᵀ *ᵥ w = y₀ by simp [w, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPiP],
      hy₀, Matrix.mulVec_zero]
  have hu012 : u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> [have h := congrFun hu 0; have h := congrFun hu 1;
      have h := congrFun hu 2] <;> simpa [E, Matrix.mulVec_diagonal] using h
  have hw012 : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> [have h := congrFun hw 0; have h := congrFun hw 1;
      have h := congrFun hw 2] <;> simpa [E, Matrix.mulVec_diagonal] using h
  let M : Mat4 := P * (B * Y) * Q
  have hM33 : M 3 3 ≠ 0 := by
    have hdot : y₀ ⬝ᵥ ((B * Y) *ᵥ x₀) = w 3 * M 3 3 * u 3 := by
      have hx : x₀ = Q *ᵥ u := by simp [u, Matrix.mulVec_mulVec, hQQi]
      have hy : y₀ = Pᵀ *ᵥ w := by
        simp [w, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPiP]
      have h1 : y₀ ⬝ᵥ ((B * Y) *ᵥ x₀) = w ⬝ᵥ (M *ᵥ u) := by
        calc y₀ ⬝ᵥ ((B * Y) *ᵥ x₀)
            = (w ᵥ* P) ⬝ᵥ ((B * Y * Q) *ᵥ u) := by
                rw [hx, hy, Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
          _ = w ⬝ᵥ (P *ᵥ ((B * Y * Q) *ᵥ u)) := (Matrix.dotProduct_mulVec w P _).symm
          _ = w ⬝ᵥ (M *ᵥ u) := by rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      rw [h1]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, hu012.1, hu012.2.1, hu012.2.2,
        hw012.1, hw012.2.1, hw012.2.2, mul_assoc]
    intro h0; rw [h0, mul_zero, zero_mul] at hdot; exact hne hdot
  by_contra! hNoUnit
  have hDet (t : ℂ) : (t • E + M).det = 0 := by
    have hmem : t • (A * X) + B * Y ∈ S * S :=
      (S * S).add_mem ((S * S).smul_mem t (Submodule.mul_mem_mul hA hX))
        (Submodule.mul_mem_mul hB hY)
    have hs : (t • (A * X) + B * Y).det = 0 := by
      have h := hNoUnit _ hmem
      rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at h
    have hPQ : t • E + M = P * (t • (A * X) + B * Y) * Q := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hEq]
    rw [hPQ, Matrix.det_mul, Matrix.det_mul, hs, mul_zero, zero_mul]
  exact hM33 (det_add_diag1110_identities M hDet).1

end Matrix
