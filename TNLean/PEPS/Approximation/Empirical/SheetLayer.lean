/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.SheetPlacement
public import TNLean.PEPS.Approximation.Empirical.SelectSheet

/-!
# Comparing projector counts after eliminating extra sheets

On one normalized pure ket, compare each unscaled layer sum to the
corresponding expectation of the folded mixed state.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace

namespace TNLean.PEPS.Approximation.Empirical

variable {W Z : Type} [Fintype W] [LinearOrder W] [Finite Z] [DecidableEq Z]
  {G : SimpleGraph W} {d q D : ℕ} (e : Fin q × Z ≃ Fin d)

namespace Layer

variable {R m : ℕ} {ρ : Matrix (W → Fin d) (W → Fin d) ℂ} (L : Layer G q R)

/-- The same projectors measured in the first sheet. -/
noncomputable def onSheet : Layer G d R where
  K := L.K
  finite := L.finite
  paths := L.paths
  size := L.size
  proj i := Sheet.extend e (L.proj i)
  orthogonal i := Sheet.extend_projection e (L.orthogonal i)

theorem onSheet_sum :
    (L.onSheet e).data.hamiltonian = Sheet.extend e L.data.hamiltonian := by
  unfold LocalInteraction.hamiltonian
  rw [Sheet.extend_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (Sheet.extend_place e (block L.paths i) (L.proj i)).symm

/-- The residual on the original alphabet, centered at the folded-state expectation. -/
noncomputable def residual (m : ℕ) (ρ : Matrix (W → Fin d) (W → Fin d) ℂ) :=
  centered L.data (rate m) ((L.onSheet e).center m ρ)

theorem onSheet_test (m : ℕ) (ρ : Matrix (W → Fin d) (W → Fin d) ℂ) :
    (L.onSheet e).test m ρ = Sheet.extend e (L.residual e m ρ) := by
  unfold test residual centered
  rw [Sheet.extend_centered]
  exact congrArg (fun X ↦ rate m • X - _)
    (L.onSheet_sum e)

theorem error_identity (hρ : ρ.IsHermitian) (m : ℕ)
    {u : EuclideanSpace ℂ (W → Fin q)} (hu : ‖u‖ = 1) :
    ⟪u, toEuclideanLin (L.residual e m ρ) u⟫_ℂ =
      (rate m : ℂ) * (⟪u, toEuclideanLin L.data.hamiltonian u⟫_ℂ -
        (Sheet.extend e L.data.hamiltonian * ρ).trace) := by
  change ⟪u, toEuclideanLin (rate m • L.data.hamiltonian -
    (L.onSheet e).center m ρ • 1) u⟫_ℂ = _
  rw [← Complex.coe_smul, ← Complex.coe_smul ((L.onSheet e).center m ρ),
    map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, toEuclideanLin_one_apply, inner_sub_right,
    inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one,
    one_pow, mul_one, (L.onSheet e).center_eq m hρ, onSheet_sum, smul_mul_assoc,
    trace_smul, Complex.real_smul, mul_sub]

theorem error_bound (hρ : ρ.IsHermitian) (hm : 0 < m)
    {u : EuclideanSpace ℂ (W → Fin q)} (hu : ‖u‖ = 1)
    {r : ℝ} (hr : ‖toEuclideanLin (L.residual e m ρ) u‖ ≤ r) :
    ‖⟪u, toEuclideanLin L.data.hamiltonian u⟫_ℂ -
      (Sheet.extend e L.data.hamiltonian * ρ).trace‖ ≤ 2 * (m : ℝ) ^ 2 * r := by
  have h := norm_inner_le_norm (𝕜 := ℂ) u (toEuclideanLin (L.residual e m ρ) u)
  rw [L.error_identity e hρ m hu, hu, one_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (rate_nonneg _), rate, one_div, inv_mul_le_iff₀
    (by positivity : 0 < 2 * (m : ℝ) ^ 2)] at h
  exact h.trans (mul_le_mul_of_nonneg_left hr (by positivity))

end Layer

end TNLean.PEPS.Approximation.Empirical
