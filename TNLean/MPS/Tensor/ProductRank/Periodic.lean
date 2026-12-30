/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.ProductRank.Translation
import TNLean.MPS.Tensor.Words.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A homogeneous periodic representation at the tensor rank

For a cyclic state on \(N>2(r-1)^2\) sites with tensor rank \(r\), the unit
translation permutes the terms of a shortest normalized decomposition.
Take this permutation as the virtual transition at every site and weight
it by the physical component of the corresponding product vector.
-/

@[expose] public section

noncomputable section

open MPTensor
open scoped Fin.NatCast

namespace MPSTensor

variable {d N K : ℕ} {ψ : (Fin N → Fin d) → ℂ}

namespace ProductRank

/-- Follow the permutation of the terms around the ring. -/
theorem Shortest.exists_mpv_eq [NeZero N] {I : Type} [Fintype I] {v : I → Factors N d}
    {c : I → ℂ} {l : Fin d → ℂ} (h : Shortest ψ c v) (hv : Normalized v l)
    (hti : ∀ s σ, ψ (OBCChainTensor.cyclicTranslateConfig s σ) = ψ σ)
    (hN : 2 * (Fintype.card I - 1) ^ 2 < N) :
    ∃ T : MPSTensor d (Fintype.card I), ∀ σ, mpv T σ = ψ σ := by
  classical
  obtain ⟨e, he⟩ := h.exists_translation hv hti hN
  obtain ⟨S, _, hS⟩ := h.exists_separating
  have hs (i : I) (t : Fin N) (n : ℕ) : v (e^[n] i) t = v i (t + (n : Fin N)) := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply, ih, (he i).2, Nat.cast_add, Nat.cast_one, add_assoc]
  have hclose (i : I) : e^[N] i = i := hS.eq_of_eqOn fun t _ ↦ by
    rw [hs, Fin.natCast_self, add_zero]
  choose r hr using fun z : ℂ ↦ IsAlgClosed.exists_pow_nat_eq z (NeZero.pos N)
  let A : MPTensor (Fin d) I := fun a i j ↦ if e i = j then r (c i) * v i 0 a else 0
  have hA (n : ℕ) (σ : Fin n → Fin d) (i j : I) :
      Kraus.evalWord A (List.ofFn σ) i j =
        (r (c i) ^ n * ∏ t : Fin n, v i (t.val : Fin N) (σ t)) *
          (if e^[n] i = j then 1 else 0) := by
    induction n generalizing i with
    | zero =>
      simp [Matrix.one_apply]
      rfl
    | succ n ih =>
      rw [List.ofFn_succ, Kraus.evalWord_cons, Matrix.mul_apply,
        Finset.sum_eq_single_of_mem (e i) (Finset.mem_univ _) (fun k _ hk ↦
          by simp [A, Ne.symm hk]), ih, Fin.prod_univ_succ, Function.iterate_succ_apply]
      simp only [A, ↓reduceIte, (he i).1, (he i).2, Fin.val_zero, Nat.cast_zero,
        Fin.val_succ, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
  let E := Fintype.equivFin I
  refine ⟨fun a ↦ Matrix.reindex E E (A a), fun σ ↦ ?_⟩
  rw [mpv_eq, coeff_eq, evalWord_reindex, Matrix.trace_reindex, Matrix.trace, h.coeff]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.diag_apply, hA, hclose, hr]

end ProductRank

/-- A cyclic state admitting at most \(K\) product terms has an exact one-site
periodic tensor of bond at most \(K\) whenever \(N>2(K-1)^2\). -/
theorem HasTensorRankLE.exists_mpv_eq (h : HasTensorRankLE ψ K)
    (hti : ∀ s σ, ψ (OBCChainTensor.cyclicTranslateConfig s σ) = ψ σ)
    (hN : 2 * (K - 1) ^ 2 < N) :
    ∃ D ≤ K, ∃ T : MPSTensor d D, ∀ σ, mpv T σ = ψ σ := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨I, inst, c, v, l, hI, hv, hl⟩ := ProductRank.exists_shortest h
  exact ⟨Fintype.card I, hI, hv.exists_mpv_eq hl hti
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le_sub_right hI 1) 2)) hN)⟩

end MPSTensor
