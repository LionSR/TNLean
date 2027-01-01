/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusConstraints.Probe
import QICLean.Analysis.Exponential.CubicRemainder

/-!
# Summing probes with a common external center

The sum of all full filters is the Hamiltonian, regardless of the
reference state. We keep the resulting energy shift with its sign.
-/

@[expose] public section

open Matrix SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.TorusConstraints

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {H K A : Matrix ι ι ℂ} {δ J E Δ e ε c : ℝ}

/-- The cost of cutting the generator enters additively, before normalization. -/
theorem full_le_probe (hH : H.IsHermitian) (hK : K.IsHermitian) (hA : A.IsHermitian)
    (hd : ‖filterIntegral 1 δ H A - filterIntegral 1 δ K A‖ ≤ ε) :
    filterIntegral 1 δ H A ≤ positiveNormalization 1 δ J • probe δ J e K A +
      (ε + e) • 1 := by
  have hl : residual δ e K A ≤ positiveNormalization 1 δ J • probe δ J e K A := by
    have h := smul_le_smul_of_nonneg_left
      (residual_le_probe (δ := δ) (e := e) (J := J) hK hA) (positiveNormalization_pos 1 δ J).le
    rwa [smul_inv_smul₀ (positiveNormalization_pos 1 δ J).ne'] at h
  have hd' := ((isHermitian_filterIntegral 1 δ hH hA).sub
    (isHermitian_filterIntegral 1 δ hK hA)).le_smul_one_of_norm_le hd
  rw [residual, Complex.coe_smul] at hl
  rw [add_smul]
  exact le_trans (sub_le_iff_le_add.mp hd') ((add_le_add_right
    (sub_le_iff_le_add.mp hl) _).trans_eq (by abel))

variable {κ : Type} [Fintype κ] {a k : κ → Matrix ι ι ℂ}

/-- The operator comparison on the target uses no spectral assumption. -/
theorem sum_probes (hδ : 0 < δ) (hH : H.IsHermitian) (hs : ∑ i, a i = H)
    (ha : ∀ i, (a i).IsHermitian) (hk : ∀ i, (k i).IsHermitian)
    (hd : ∀ i, ‖filterIntegral 1 δ H (a i) - filterIntegral 1 δ (k i) (a i)‖ ≤ ε) :
    H ≤ positiveNormalization 1 δ J • (∑ i, probe δ J e (k i) (a i)) +
      (Fintype.card κ * (ε + e) : ℝ) • 1 := by
  have hb := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ full_le_probe (e := e) (J := J) hH (hk i) (ha i) (hd i))
  rw [← filterIntegral_finset_sum le_rfl hδ hH, hs, filterIntegral_self le_rfl hδ,
    Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ] at hb
  rwa [mul_smul, Nat.cast_smul_eq_nsmul]

end TNLean.PEPS.TorusConstraints
