/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusConstraints.Dynamics
public import TNLean.PEPS.Approximation.TorusConstraints.TwoFilters

/-!
# One filter error bound for all sizes

Choose the cutoff once from the fixed interaction norm, range and
gap. Neither a ground state nor any spectral hypothesis is needed
for the comparison of the two filtered matrices.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusConstraints

open Approximation.Periodic Approximation.Projection TorusInformation

variable {k q d m n : ℕ} [NeZero m] [NeZero n]

variable {h : Density (Point k) q} {J Δ ε e : ℝ}

variable {hs : k ≤ n} {Ω : Ket (Site n) q}

open SpectralFilter
open scoped MatrixOrder ComplexOrder

/-- Uniform control at all anchors of one volume. -/
def Accurate (hk : 0 < k) (hn : side k d ≤ n) (h : Density (Point k) q) (Δ ε : ℝ) : Prop :=
  let Φ := model ((fits k d).trans hn) h
  ∀ x, ‖filterIntegral 1 Δ Φ.hamiltonian (Φ.term x) -
    filterIntegral 1 Δ (truncated hk hn h x) (Φ.term x)‖ ≤ ε

/-- Every side admitting the patch has the same stretched-exponential error. -/
theorem uniform (k : ℕ) (J : ℝ) (hΔ : 0 < Δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {q n d : ℕ} [NeZero n] (hk : 0 < k) (hn : side k d ≤ n)
        {h : Density (Point k) q}, h.IsHermitian → ‖h‖ ≤ J →
        ∀ l : ℕ, (l + 2) * k ≤ d → Accurate hk hn h Δ (C * J * Real.exp (-(c * Real.sqrt l))) := by
  obtain ⟨C, c, hC, hc, ht⟩ := two_filters hΔ (velocity_pos k J)
  refine ⟨C, c, hC, hc, ?_⟩
  intro q n _ _ hk hn h hh hJ l hd x
  refine (ht (model_hermitian _ hh) (truncated_hermitian hk hn hh x)
    (Nat.cast_nonneg l) (dynamics hk hn hh hJ l hd x)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (term_norm _ hJ x) hC.le)
    (Real.exp_pos _).le

end TNLean.PEPS.TorusConstraints
