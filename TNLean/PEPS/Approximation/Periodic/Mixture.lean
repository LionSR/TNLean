/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.PatchContraction
public import TNLean.PEPS.Approximation.Periodic.Branch
public import TNLean.PEPS.Approximation.Periodic.NativePatch

/-!
# The actual periodic PEPS and its finite-size marginals

For every sufficiently large torus the contraction of one repeated
tensor has explicitly positive norm. On every sufficiently small test,
including disconnected tests, tracing out the rest turns the pure
state into an exact average over clock patterns.
-/

@[expose] public section

open ManyBody

namespace TNLean.PEPS.Approximation.Periodic

namespace Entry

variable {D q : ℕ}

/-- Native PEPS obtained by placing the same single tensor at every site. -/
noncomputable def vector (a : Entry D q) (n : ℕ) [NeZero n] [Fact (2 < n)] : Ket (Site n) q :=
  WithLp.toLp 2 (stateCoeff (torusSiteTensor a))

/-- The only size-dependent scalar is global normalization of the ket. -/
noncomputable def normalized (a : Entry D q) (n : ℕ) [NeZero n] [Fact (2 < n)] : Ket (Site n) q :=
  (‖a.vector n‖⁻¹ : ℝ) • a.vector n

end Entry

variable {m n q r b : ℕ} [NeZero n]

namespace Grid

noncomputable def coeff (g : Grid b n) : ℂ := (g.amplitude / Clock.total b n : ℝ)

@[simp]
theorem coeff_sq (g : Grid b n) : ‖g.coeff‖ ^ 2 = g.mass := by
  rw [coeff, Complex.norm_real, Real.norm_eq_abs, sq_abs, mass_eq]

end Grid

namespace Patch

variable {α : Type} [Fintype α] (A : Patch m q α) (hq : 2 ≤ q)
    {ψ : Ket (Point m) q} [Fact (2 < n)]

theorem scaled_vector (he : A.value = ψ.ofLp) (r n : ℕ) [NeZero n] [Fact (2 < n)] :
    (Clock.total (period r m) n)⁻¹ • (A.rule hq r).tensor.vector n =
      ∑ g : Grid (period r m) n, g.coeff • branchKet hq g ψ := by
  apply PiLp.ext
  intro σ
  simp only [Entry.vector, WithLp.ofLp_smul, Pi.smul_apply, coefficient,
    WithLp.ofLp_sum, Finset.sum_apply, branchKet, he, Grid.coeff, Complex.real_smul,
    smul_eq_mul, Finset.mul_sum, div_eq_inv_mul, Complex.ofReal_mul, mul_assoc]

/-- Exact norm and full reduced density matrix, with no restriction on
the diameter of `R`. -/
theorem mixture (he : A.value = ψ.ofLp) (hu : ‖ψ‖ = 1) (R : Finset (Site n))
    (hn : period r m * period r m ≤ n) (hR : (period r m + 1) * R.card < n) :
    ‖(A.rule hq r).tensor.vector n‖ = Clock.total (period r m) n ∧
    regionState ((A.rule hq r).tensor.normalized n) R =
      ∑ g : Grid (period r m) n, g.mass • regionState (branchKet hq g ψ) R := by
  have hb := period_pos r m
  have hp := Clock.total_pos hb hn
  have hc : ∑ g : Grid (period r m) n, ‖g.coeff‖ ^ 2 = 1 := by
    simp only [Grid.coeff_sq, Grid.sum_mass hb hn]
  obtain ⟨hu', hm⟩ := norm_regionState_sum_of_exteriorRecords R
    (fun g : Grid (period r m) n ↦ branchKet hq g ψ)
    (fun g ↦ norm_branchKet hq g ψ hu) Grid.coeff hc (branchKet_exterior hq ψ hR)
  rw [← A.scaled_vector hq he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)] at hu'
  have ht := (inv_mul_eq_one₀ hp.ne').mp hu'
  refine ⟨ht.symm, ?_⟩
  rw [Entry.normalized, ht.symm, A.scaled_vector hq he, hm]
  simp only [Grid.coeff_sq]

end Patch

end TNLean.PEPS.Approximation.Periodic
