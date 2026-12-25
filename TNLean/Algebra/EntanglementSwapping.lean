/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import QICLean.Algebra.Kronecker.MaximallyEntangled

/-!
# Entanglement swapping along a chain of entangled pairs

Take `n + 1` maximally entangled pairs in a row and project the two neighbouring particles of
consecutive pairs onto vectors `v₁, …, vₙ`. The two particles left at the ends are in the state
with coefficient matrix `v̄₁ ⋯ v̄ₙ`, up to a factor. For maximally entangled `v_k` they are
maximally entangled, although they never belonged to one pair.

Source: arXiv:2011.12127, Section II.C, `Papers/2011.12127/TN-Review-main.tex`, line 290.
-/

public section

open Matrix

namespace TNLean

variable {d : ℕ}

/-- The vector of the two end particles of a chain of `n + 1` maximally entangled pairs, after the
right particle of pair `k` and the left particle of pair `k + 1` are projected onto `v k`. -/
@[expose] noncomputable def swappedPair (n : ℕ) (v : Fin n → Fin d × Fin d → ℂ) :
    Fin d × Fin d → ℂ := fun e =>
  ∑ c : Fin n → Fin d × Fin d, (∏ k, star (v k (c k))) *
    ∏ k : Fin (n + 1), omegaVec d
      ((Fin.cons e.1 fun k => (c k).2 : Fin (n + 1) → Fin d) k,
        (Fin.snoc (fun k => (c k).1) e.2 : Fin (n + 1) → Fin d) k)

/-- **Entanglement swapping.** The end particles have the coefficient matrix `v̄₁ ⋯ v̄ₙ`, up to the
factor `d^{-(n+1)/2}`. Source: arXiv:2011.12127, line 290. -/
theorem swappedPair_apply (n : ℕ) (v : Fin n → Fin d × Fin d → ℂ) (a b : Fin d) :
    swappedPair n v (a, b) = (1 / (Real.sqrt d : ℂ)) ^ (n + 1) *
      (List.ofFn fun k => Matrix.of fun i j => star (v k (i, j))).prod a b := by
  induction n generalizing a with
  | zero => simp [swappedPair, omegaVec, Matrix.one_apply, Fin.snoc]
  | succ n ih =>
    have h (c : Fin d × Fin d) (c' : Fin n → Fin d × Fin d) :
        (∏ k, star (v k (Fin.cons (α := fun _ => Fin d × Fin d) c c' k))) *
          ∏ k : Fin (n + 2), omegaVec d
            ((Fin.cons a fun k => (Fin.cons (α := fun _ => Fin d × Fin d) c c' k).2 :
                Fin (n + 2) → Fin d) k,
              (Fin.snoc (fun k => (Fin.cons (α := fun _ => Fin d × Fin d) c c' k).1) b :
                Fin (n + 2) → Fin d) k) =
        star (v 0 c) * omegaVec d (a, c.1) * ((∏ k, star (v k.succ (c' k))) *
          ∏ k : Fin (n + 1), omegaVec d ((Fin.cons c.2 fun k => (c' k).2 : Fin (n + 1) → Fin d) k,
            (Fin.snoc (fun k => (c' k).1) b : Fin (n + 1) → Fin d) k)) := by
      have h1 (k : Fin (n + 1)) : (Fin.snoc
          (fun k => (Fin.cons (α := fun _ => Fin d × Fin d) c c' k).1) b : Fin (n + 2) → Fin d)
            k.succ = (Fin.snoc (fun k => (c' k).1) b : Fin (n + 1) → Fin d) k := by
        refine Fin.lastCases ?_ (fun j => ?_) k
        · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
        · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.cons_succ]
      have h2 (k : Fin (n + 1)) : (Fin.cons (α := fun _ => Fin d × Fin d) c c' k).2 =
          (Fin.cons c.2 (fun k => (c' k).2) : Fin (n + 1) → Fin d) k := by
        refine Fin.cases ?_ (fun j => ?_) k <;> simp
      have h3 : (Fin.snoc (fun k => (Fin.cons (α := fun _ => Fin d × Fin d) c c' k).1) b :
          Fin (n + 2) → Fin d) 0 = c.1 := by
        rw [← Fin.castSucc_zero, Fin.snoc_castSucc, Fin.cons_zero]
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ (n := n + 1)]
      simp only [Fin.cons_zero, Fin.cons_succ, h1, h2, h3]
      ring
    have hs : swappedPair (n + 1) v (a, b) =
        ∑ c, star (v 0 c) * omegaVec d (a, c.1) * swappedPair n (fun k => v k.succ) (c.2, b) := by
      rw [swappedPair, ← (Fin.consEquiv fun _ => Fin d × Fin d).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [swappedPair, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c' _ => h c c'
    rw [hs, List.ofFn_succ, List.prod_cons, Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single a (fun i _ hi => by simp [omegaVec_apply, hi.symm]) (by simp),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih, omegaVec_apply, ite_eq_left rfl, Matrix.of_apply]
    ring

/-- Projecting on maximally entangled vectors leaves the end particles maximally entangled: the
result is `d^{-n}` times the maximally entangled vector. Source: arXiv:2011.12127, line 290. -/
theorem swappedPair_omegaVec (n : ℕ) :
    swappedPair n (fun _ => omegaVec d) = (1 / (d : ℂ)) ^ n • omegaVec d := by
  have h : (Matrix.of fun i j => star (omegaVec d (i, j))) =
      (1 / (Real.sqrt d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [omegaVec_apply, hij]
  ext ⟨a, b⟩
  rw [swappedPair_apply, h, List.ofFn_const, List.prod_replicate, smul_pow, one_pow,
    Matrix.smul_apply, Pi.smul_apply, omegaVec_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul]
  have h2 : (1 / (d : ℂ)) = 1 / (Real.sqrt d : ℂ) * (1 / (Real.sqrt d : ℂ)) := by
    simpa using (MaximallyEntangled.inv_sqrt_mul_inv_sqrt d).symm
  split_ifs
  · rw [h2, mul_pow]; ring
  · simp

end TNLean
