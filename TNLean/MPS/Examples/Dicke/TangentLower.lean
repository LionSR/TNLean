/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Dicke.LocalExcitation
public import TNLean.MPS.Examples.Dicke.TangentUpper
import TNLean.MPS.Tensor.Words.ScaledNormality
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The periodic cost of a tangent vector at a normal tensor

At a tensor whose length-\(L\) products span all matrices, a direction is either an
infinitesimal gauge change plus rescaling, or it has exact periodic bond cost of order
\(\sqrt N\). In the latter case the local witness on \(2L\) sites collapses the tangent
vector to a nonzero open-boundary state on the rest of the ring.

The matrix product representing the tangent vector may depend on \(N\). Its letters
are unrestricted, even when they are singular or admit no injective blocking.
-/

@[expose] public section

noncomputable section

open MPTensor

namespace MPSTensor

variable {d D L N R : ℕ} [NeZero D] {A B : MPSTensor d D}

/-- A homogeneous tangent direction modulo gauge and scale costs at least
\(\sqrt N/(2LD)\) in any exact single-tensor periodic representation when \(N\ge3L\).
Together with the W clock construction this fixes the growth exponent for every
normal background and every nontrivial tangent direction. -/
theorem le_sq_of_mpv_eq_tangentMap (hL : 0 < L) (hA : Kraus.IsNBlkInjective A L)
    (hN : 3 * L ≤ N)
    (hB : ∀ (K : Matrix (Fin D) (Fin D) ℂ) (e : ℂ), B ≠ e • A + gaugeDirection A K)
    (T : MPSTensor d R) (hT : ∀ σ : Cfg d N, mpv T σ = tangentMap A N B σ) :
    N ≤ (2 * L * (R * D)) ^ 2 := by
  obtain ⟨x, hx, hx'⟩ := exists_local_tangent_witness hL hA hB
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show L + L ≤ N by omega)
  let C := ∑ u, x u • wordDerivative A B (List.ofFn u)
  rw [two_mul]
  refine le_sq_of_local_excitation (by omega) T A C x hx (fun v ↦ ?_) ?_
  · have hz : (∑ u, x u • Kraus.evalWord A (List.ofFn u)) *
        wordDerivative A B (List.ofFn v) = 0 := by rw [hx, zero_mul]
    conv_rhs => rw [← add_zero (_ * _), ← hz]
    simp only [hT, tangentMap_apply, List.ofFn_fin_append, wordDerivative_append, C,
      Finset.sum_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, mul_add, Finset.sum_add_distrib]
  · by_contra! hz
    exact hx' (eq_zero_of_trace_mul_evalWord
      (Kraus.isNBlkInjective_of_le hL hA (show L ≤ n by omega)) hz)

/-- A bounded bond dimension at arbitrarily large lengths is possible exactly for
rescalings and infinitesimal gauge changes. The representations may be chosen
independently on each length. -/
theorem bounded_mpv_tangentMap_iff (hL : 0 < L) (hA : Kraus.IsNBlkInjective A L) :
    (∃ M : ℕ, ∀ n : ℕ, ∃ N ≥ n, ∃ R ≤ M, ∃ T : MPSTensor d R,
      ∀ σ : Cfg d N, mpv T σ = tangentMap A N B σ) ↔
    ∃ (K : Matrix (Fin D) (Fin D) ℂ) (e : ℂ), B = e • A + gaugeDirection A K := by
  constructor
  · rintro ⟨M, hM⟩
    by_contra! hB
    obtain ⟨N, hN, R, hR, T, hT⟩ := hM (3 * L + (2 * L * (M * D)) ^ 2 + 1)
    have hu := le_sq_of_mpv_eq_tangentMap hL hA (by omega) hB T hT
    have hm : (2 * L * (R * D)) ^ 2 ≤ (2 * L * (M * D)) ^ 2 := by gcongr
    omega
  · rintro ⟨K, e, rfl⟩
    refine ⟨D, fun n ↦ ?_⟩
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (e * ((n + 1 : ℕ) : ℂ)) (Nat.succ_pos n)
    refine ⟨n + 1, by omega, D, le_rfl, fun i ↦ z • A i, fun σ ↦ ?_⟩
    rw [mpv_smul, hz, map_add, tangentMap_gaugeDirection, add_zero, map_smul, tangentMap_self,
      smul_smul, Pi.smul_apply, smul_eq_mul]

end MPSTensor
