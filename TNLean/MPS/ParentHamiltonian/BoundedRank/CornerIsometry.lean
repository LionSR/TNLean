/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Compression to a matrix corner has a single Kraus family

Let \(B\) be a complex star algebra containing commuting copies of \(M_d\) and of \(M_k\), the
second with unit \(p'\). Let a further copy of \(M_k\), with unit \(p\), be a corner of the algebra
\(M_d\otimes M_k\) that they generate, with \(p\le p'\). The compression
\(X\otimes x\mapsto p(X\otimes x)p\) is then a completely positive map \(M_d\otimes M_k\to M_k\).
It is implemented by a single isometry \(\mathbb C^k\to\mathbb C^d\otimes\mathbb C^k\), hence by
matrices \(A_1,\dots,A_d\) with \(\sum_s A_s^\dagger A_s=1\).

This is the step that gives a pure finitely correlated state one Kraus family of letters. Context:
Matsui's theorem as quoted in arXiv:2011.12127, lines 2146--2153.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

namespace TNLean.MPS.ParentHamiltonian

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
variable {d k : ℕ}

/-- The block \((s, t)\) of a matrix on \(\mathbb C^d\otimes\mathbb C^k\). -/
private def blk (Z : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ) (s t : Fin d) :
    Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j ↦ Z (s, i) (t, j)

/-- The product map \(M_d\otimes M_k\to B\) of two commuting embeddings. -/
private def prodMap (F : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] B)
    (j' : Matrix (Fin k) (Fin k) ℂ →⋆ₙₐ[ℂ] B)
    (Z : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ) : B :=
  ∑ s, ∑ t, F (Matrix.single s t 1) * j' (blk Z s t)

private lemma single_mul_single_ite (s t u v : Fin d) :
    (Matrix.single s t (1 : ℂ)) * Matrix.single u v 1 =
      if t = u then Matrix.single s v 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · exact Matrix.single_mul_single_of_ne _ _ _ _ h _

private lemma prodMap_mul (F : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] B)
    (j' : Matrix (Fin k) (Fin k) ℂ →⋆ₙₐ[ℂ] B) (hcomm : ∀ X x, F X * j' x = j' x * F X)
    (Z W : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ) :
    prodMap F j' (Z * W) = prodMap F j' Z * prodMap F j' W := by
  have hblk (s t) : blk (Z * W) s t = ∑ r, blk Z s r * blk W r t := by
    ext i j
    simp [blk, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  have hterm (s r u t : Fin d) (x y : Matrix (Fin k) (Fin k) ℂ) :
      F (Matrix.single s r 1) * j' x * (F (Matrix.single u t 1) * j' y) =
        if r = u then F (Matrix.single s t 1) * j' (x * y) else 0 := by
    rw [mul_assoc, ← mul_assoc (j' x), ← hcomm, mul_assoc, ← map_mul, ← mul_assoc, ← map_mul,
      single_mul_single_ite]
    split_ifs <;> simp
  calc prodMap F j' (Z * W)
      = ∑ s, ∑ t, ∑ r, F (Matrix.single s t 1) * j' (blk Z s r * blk W r t) := by
        simp only [prodMap, hblk, map_sum, Finset.mul_sum]
    _ = ∑ s, ∑ r, ∑ u, ∑ t, F (Matrix.single s r 1) * j' (blk Z s r) *
          (F (Matrix.single u t 1) * j' (blk W u t)) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]
        simp only [hterm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ r)]
    _ = _ := by
        simp only [prodMap, Finset.sum_mul]
        simp only [Finset.mul_sum]

private lemma prodMap_star (F : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] B)
    (j' : Matrix (Fin k) (Fin k) ℂ →⋆ₙₐ[ℂ] B) (hcomm : ∀ X x, F X * j' x = j' x * F X)
    (Z : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ) :
    prodMap F j' Zᴴ = star (prodMap F j' Z) := by
  simp only [prodMap, star_sum, star_mul, ← map_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_single, star_one, ← hcomm]
  rw [Finset.sum_comm]
  rfl

private lemma prodMap_injective (F : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] B)
    (j' : Matrix (Fin k) (Fin k) ℂ →⋆ₙₐ[ℂ] B) (hj' : Function.Injective j')
    (hcomm : ∀ X x, F X * j' x = j' x * F X) : Function.Injective (prodMap F j') := by
  intro Z W h
  have hpick (Y : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ) (s t : Fin d) :
      ∑ r, F (Matrix.single r s 1) * prodMap F j' Y * F (Matrix.single t r 1) =
        j' (blk Y s t) := by
    have hterm (r u v : Fin d) : F (Matrix.single r s 1) *
        (F (Matrix.single u v 1) * j' (blk Y u v)) * F (Matrix.single t r 1) =
          if s = u then if v = t then F (Matrix.single r r 1) * j' (blk Y u v) else 0 else 0 := by
      rw [mul_assoc, mul_assoc, ← hcomm, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
        single_mul_single_ite]
      split_ifs <;> simp [*]
    simp only [prodMap, Finset.mul_sum, Finset.sum_mul, hterm]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [← Finset.sum_mul, ← map_sum, Matrix.sum_single_one, map_one, one_mul]
  ext ⟨s, i⟩ ⟨t, l⟩
  have := hj' (show j' (blk Z s t) = j' (blk W s t) by rw [← hpick Z, ← hpick W, h])
  exact congrFun (congrFun this i) l

/-- A copy \(j\) of \(M_k\) that is a corner of the algebra generated by commuting copies \(F\)
of \(M_d\) and \(j'\) of \(M_k\): the compression to \(j(1)\) is implemented by one family of
\(d\) matrices of size \(k\), normalized by \(\sum_s A_s^\dagger A_s=1\). -/
theorem exists_letters_of_matrix_corner [NeZero k]
    (F : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] B) (j j' : Matrix (Fin k) (Fin k) ℂ →⋆ₙₐ[ℂ] B)
    (hj : Function.Injective j) (hj' : Function.Injective j')
    (hcomm : ∀ X x, F X * j' x = j' x * F X) (hle : j' 1 * j 1 = j 1)
    (hmem : ∀ x, ∃ Z : Fin d → Fin d → Matrix (Fin k) (Fin k) ℂ,
      j x = ∑ s, ∑ t, F (Matrix.single s t 1) * j' (Z s t))
    (hcomp : ∀ s t x, ∃ y, j 1 * (F (Matrix.single s t 1) * j' x) * j 1 = j y) :
    ∃ A : Fin d → Matrix (Fin k) (Fin k) ℂ, ∑ s, (A s)ᴴ * A s = 1 ∧
      ∀ s t x, j 1 * (F (Matrix.single s t 1) * j' x) * j 1 = j ((A s)ᴴ * x * A t) := by
  classical
  have hΦinj := prodMap_injective F j' hj' hcomm
  -- lift `j` to matrices on `ℂ^d ⊗ ℂ^k`
  choose! Y hY using hmem
  let h : Matrix (Fin k) (Fin k) ℂ → Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ :=
    fun x ↦ Matrix.of fun a b ↦ Y x a.1 b.1 a.2 b.2
  have hh (x) : prodMap F j' (h x) = j x := by rw [hY]; rfl
  have hhmul (x y) : h (x * y) = h x * h y := hΦinj (by
    rw [hh, prodMap_mul F j' hcomm, hh, hh, map_mul])
  have hhstar (x) : h xᴴ = (h x)ᴴ := hΦinj (by
    rw [hh, prodMap_star F j' hcomm, hh, ← map_star]; rfl)
  -- the compression in matrix coordinates
  choose! ψ₀ hψ₀ using hcomp
  let ψ : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ → Matrix (Fin k) (Fin k) ℂ :=
    fun Z ↦ ∑ s, ∑ t, ψ₀ s t (blk Z s t)
  have hψ (Z) : j 1 * prodMap F j' Z * j 1 = j (ψ Z) := by
    simp only [prodMap, ψ, map_sum, ← hψ₀, Finset.mul_sum, Finset.sum_mul]
  have hsand (x y Z) : h x * Z * h y = h (x * ψ Z * y) := hΦinj (by
    rw [prodMap_mul F j' hcomm, prodMap_mul F j' hcomm, hh, hh, hh, map_mul, map_mul, ← hψ]
    simp only [← mul_assoc, ← map_mul, mul_one]
    simp only [mul_assoc, ← map_mul, one_mul])
  -- a unit vector in the range of a minimal projection
  let e : Matrix (Fin k) (Fin k) ℂ := Matrix.single 0 0 1
  have he0 : h e ≠ 0 := fun h0 ↦ by
    have h1 : j e = 0 := by 
      have hz : blk (0 : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ) = 0 := rfl
      simp [← hh, h0, prodMap, hz]
    have := congrFun (congrFun (hj (h1.trans (map_zero j).symm)) 0) 0
    simp [e] at this
  obtain ⟨ξ, hξ1, hξ⟩ : ∃ ξ : Fin d × Fin k → ℂ, star ξ ⬝ᵥ ξ = 1 ∧ h e *ᵥ ξ = ξ := by
    obtain ⟨a, b, hab⟩ : ∃ a b, h e a b ≠ 0 := by
      by_contra hc; push Not at hc; exact he0 (by ext a b; exact hc a b)
    let η := (h e).col b
    have hη : h e *ᵥ η = η := by
      have hee : h e * h e = h e := by rw [← hhmul]; simp [e]
      exact funext fun c ↦ congrFun (congrFun hee c) b
    have hpos : 0 < star η ⬝ᵥ η :=
      Matrix.dotProduct_star_self_pos_iff.mpr fun h0 ↦ hab (congrFun h0 a)
    obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 < r ∧ star η ⬝ᵥ η = (r : ℂ) :=
      ⟨_, (Complex.pos_iff.mp hpos).1, Complex.ext rfl (Complex.pos_iff.mp hpos).2.symm⟩
    refine ⟨((Real.sqrt r)⁻¹ : ℂ) • η, ?_, by rw [Matrix.mulVec_smul, hη]⟩
    have hs : ((Real.sqrt r : ℝ) : ℂ) * Real.sqrt r = r := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
    have hs0 : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
      simpa using (Real.sqrt_pos.mpr hr).ne'
    simp only [star_smul, smul_dotProduct, dotProduct_smul, hr', smul_eq_mul]
    simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← hs]
    field_simp
  -- the isometry
  let v : Fin k → Fin d × Fin k → ℂ := fun i ↦ h (Matrix.single i 0 1) *ᵥ ξ
  have hv (Z i l) : star (v i) ⬝ᵥ (Z *ᵥ v l) = ψ Z i l := by
    have h1 : star (v i) = star ξ ᵥ* h (Matrix.single 0 i 1) := by
      have hs : (Matrix.single 0 i 1 : Matrix (Fin k) (Fin k) ℂ) =
          (Matrix.single i 0 1)ᴴ := by simp
      rw [hs, hhstar]
      exact Matrix.star_mulVec _ _
    rw [h1, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hsand]
    have h2 : Matrix.single 0 i 1 * ψ Z * Matrix.single l 0 1 = ψ Z i l • e := by
      rw [Matrix.single_mul_mul_single]; simp [e]
    have h3 : h (ψ Z i l • e) = ψ Z i l • h e := hΦinj (by
      rw [hh, map_smul, ← hh e]
      simp only [prodMap, Finset.smul_sum, ← mul_smul_comm, ← map_smul]; rfl)
    rw [h2, h3, Matrix.smul_mulVec, hξ, dotProduct_smul, hξ1, smul_eq_mul, mul_one]
  let A : Fin d → Matrix (Fin k) (Fin k) ℂ := fun s ↦ Matrix.of fun a i ↦ v i (s, a)
  have hA (s t x) : j 1 * (F (Matrix.single s t 1) * j' x) * j 1 = j ((A s)ᴴ * x * A t) := by
    let Z : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ :=
      Matrix.of fun a b ↦ if s = a.1 ∧ t = b.1 then x a.2 b.2 else 0
    have hZ : prodMap F j' Z = F (Matrix.single s t 1) * j' x := by
      have hb (u w) : blk Z u w = if s = u ∧ t = w then x else 0 := by
        ext a b; by_cases hc : s = u ∧ t = w <;> simp [blk, Z, hc]
      simp only [prodMap, hb]
      rw [Finset.sum_eq_single s, Finset.sum_eq_single t]
      · simp
      · intro w _ hw; simp [hw.symm]
      · simp
      · intro u _ hu; simp [hu.symm]
      · simp
    rw [← hZ, hψ]
    congr 1
    ext i l
    rw [← hv]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Z, A, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.conjTranspose_apply, Pi.star_apply, ite_and, ite_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      mul_ite, mul_zero, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  refine ⟨A, hj ?_, hA⟩
  have h1 : ∑ s, j ((A s)ᴴ * 1 * A s) = j 1 * (∑ s, F (Matrix.single s s 1)) * j' 1 * j 1 := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← hA, mul_assoc (j 1) _ (j' 1)]
  rw [← map_sum, ← map_sum, Matrix.sum_single_one, map_one F, mul_one, mul_assoc,
    hle, ← map_mul, one_mul] at h1
  simpa using h1

end TNLean.MPS.ParentHamiltonian
