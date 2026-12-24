/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Cluster.ClusterParentHamiltonian
import TNLean.MPS.Examples.Cluster.ClusterStabilizerOperator
import TNLean.MPS.ParentHamiltonian.ParentInteraction.KernelChainGroundSpace
import TNLean.MPS.ParentHamiltonian.ParentInteraction.ShiftedParentHamiltonian
import QICLean.Algebra.Word.OrderedProduct
import TNLean.MPS.Tensor.Words.CyclicTrace
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic
import TNLean.MPS.Tensor.GroundSpace.UniqueGroundState
import TNLean.MPS.Tensor.Words.ScaledNormality

/-!
# Ground state of the source cluster tensor

The matrices displayed for the one-dimensional cluster state in
Pérez-García--Verstraete--Wolf--Cirac, arXiv:quant-ph/0608197, local TeX lines
374--387, use the opposite stabilizer sign from `clusterTensor`. The two states
differ by the explicit virtual gauge below and the physical action of `Z` on every
site. The source tensor is itself injective after blocking two sites, so the general
theorem for normal tensors gives its unique ground state, and the stabilizer sum is a
shifted multiple of its parent Hamiltonian.

## Main statements

* `clusterSource_mpv_eq_globalZ` and `clusterSource_mpv_ne_zero` identify the
  source MPV with the globally `Z`-rotated cluster MPV and prove nonvanishing.
* `clusterSource_isNBlkInjective_two`: length-two products of the source matrices
  span the full matrix algebra.
* `clusterSource_iInf_eigenspace_eq_mpvSubmodule` identifies the common `-1` stabilizer
  eigenspace with the line through the source vector, which is nonzero.
* `clusterSource_hamiltonian_eigenspace_eq_mpvSubmodule` and
  `clusterSource_energy_lower_bound` identify the bottom eigenspace of the
  stabilizer sum and prove its energy lower bound.

## References

* Pérez-García--Verstraete--Wolf--Cirac 2007, arXiv:quant-ph/0608197, local
  TeX lines 374--387.
-/

@[expose] public section

open MPTensor

open scoped BigOperators Matrix ComplexConjugate

namespace MPSTensor

noncomputable section

/-- A virtual gauge relating the source and cluster tensors. -/
private def G : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; 1, 1]

/-- The inverse of `G`. -/
private def Ginv : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 1 / 2; -1 / 2, 1 / 2]

private lemma gauge_inv : G * Ginv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [G, Ginv, Matrix.mul_apply, Fin.sum_univ_two]

private lemma inv_gauge : Ginv * G = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [G, Ginv, Matrix.mul_apply, Fin.sum_univ_two]

/-- The pointwise gauge and physical-sign identity for the two tensors. -/
private lemma source_tensor_relation (t : Fin 2) :
    (↑(1 / Real.sqrt 2) : ℂ) • clusterSourceTensor t =
      (-1 : ℂ) ^ t.val • (G * clusterTensor t * Ginv) := by
  fin_cases t <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [G, Ginv, clusterSourceTensor, clusterTensor] <;> ring

/-- The invertible virtual gauge relating the source and cluster tensors. -/
private def Gunit : GL (Fin 2) ℂ where
  val := G
  inv := Ginv
  val_inv := gauge_inv
  inv_val := inv_gauge

/-- The normalized source tensor is gauge-equivalent to the physically
`Z`-rotated cluster tensor. -/
private lemma scaledSource_gauge_rotatedCluster :
    GaugeEquiv (fun t : Fin 2 => (-1 : ℂ) ^ t.val • clusterTensor t)
      (fun t : Fin 2 => (↑(1 / Real.sqrt 2) : ℂ) • clusterSourceTensor t) := by
  refine ⟨Gunit, fun t => ?_⟩
  change (↑(1 / Real.sqrt 2) : ℂ) • clusterSourceTensor t =
    G * (((-1 : ℂ) ^ t.val) • clusterTensor t) * Ginv
  rw [source_tensor_relation]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- The source MPV is `sqrt(2)^N` times the global on-site `Z` transform of the
normalized library cluster MPV.

See arXiv:quant-ph/0608197, local TeX lines 374--387. -/
theorem clusterSource_mpv_eq_globalZ {N : ℕ} (s : Fin N → Fin 2) :
    mpv clusterSourceTensor s = (↑(Real.sqrt 2) : ℂ) ^ N *
      (∏ i, (-1 : ℂ) ^ (s i).val) * mpv clusterTensor s := by
  have hsqrt : (↑(Real.sqrt 2) : ℂ) * ↑(1 / Real.sqrt 2) = 1 := by
    simp
  have hrot : mpv (fun t : Fin 2 => (-1 : ℂ) ^ t.val • clusterTensor t) s =
      (∏ i, (-1 : ℂ) ^ (s i).val) * mpv clusterTensor s := by
    simp only [mpv, coeff, evalWord_ofFn_eq_prod]
    rw [List.prod_ofFn_smul, Matrix.trace_smul]
    rfl
  have hgauge := scaledSource_gauge_rotatedCluster.sameMPV N s
  rw [mpv_smul, hrot] at hgauge
  rw [mul_assoc, hgauge, ← mul_assoc, ← mul_pow, hsqrt, one_pow, one_mul]

/-- The source tensor is injective after blocking two sites. -/
theorem clusterSource_isNBlkInjective_two : Kraus.IsNBlkInjective clusterSourceTensor 2 := by
  have hw (i j : Fin 2) : clusterSourceTensor i * clusterSourceTensor j ∈
      Kraus.wordSpan clusterSourceTensor 2 := by
    simpa [Kraus.evalWord] using Kraus.evalWord_mem_wordSpan clusterSourceTensor [i, j]
  rw [Kraus.IsNBlkInjective, eq_top_iff]
  intro M _
  have hM : M = ((M 1 0 + M 1 1) / 2) • (clusterSourceTensor 0 * clusterSourceTensor 0) +
      ((M 1 0 - M 1 1) / 2) • (clusterSourceTensor 0 * clusterSourceTensor 1) +
      (-(M 0 0 + M 0 1) / 2) • (clusterSourceTensor 1 * clusterSourceTensor 0) +
      ((M 0 0 - M 0 1) / 2) • (clusterSourceTensor 1 * clusterSourceTensor 1) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [clusterSourceTensor_zero, clusterSourceTensor_one] <;> ring
  rw [hM]
  exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (hw 0 0))
    (Submodule.smul_mem _ _ (hw 0 1))) (Submodule.smul_mem _ _ (hw 1 0)))
    (Submodule.smul_mem _ _ (hw 1 1))

/-- The source cluster vector is nonzero.

See arXiv:quant-ph/0608197, local TeX lines 374--387. -/
theorem clusterSource_mpv_ne_zero {N : ℕ} (hN : 3 ≤ N) :
    (mpv clusterSourceTensor : NSiteSpace (Fin 2) N) ≠ 0 :=
  mpv_ne_zero_of_isNBlkInjective clusterSource_isNBlkInjective_two (by norm_num) (by omega)

/-- The common `-1` eigenspace of the translated stabilizers is the line through the
source cluster vector.

See arXiv:quant-ph/0608197, local TeX lines 374--387. -/
theorem clusterSource_iInf_eigenspace_eq_mpvSubmodule {N : ℕ} (hN : 3 ≤ N) :
    (⨅ i : Fin N, Module.End.eigenspace (clusterChainStabilizer i) (-1)) =
      mpvSubmodule clusterSourceTensor N := by
  rw [clusterSource_iInf_eigenspace_eq_chainGroundSpace hN]
  exact chainGroundSpace_eq_mpvSubmodule_normal clusterSource_isNBlkInjective_two
    (by norm_num) (by norm_num) hN

/-- The bottom eigenspace of the stabilizer sum is the kernel of the parent Hamiltonian,
hence the span of the source cluster vector.

See arXiv:quant-ph/0608197, local TeX lines 374--387. -/
theorem clusterSource_hamiltonian_eigenspace_eq_mpvSubmodule {N : ℕ} (hN : 3 ≤ N) :
    Module.End.eigenspace (∑ i : Fin N, clusterChainStabilizer i) (-(N : ℂ)) =
      mpvSubmodule clusterSourceTensor N := by
  have : NeZero N := ⟨by omega⟩
  have h : (∑ i : Fin N, clusterChainStabilizer i) + (N : ℂ) • LinearMap.id =
      (2 : ℂ) • Matrix.toLin' (parentRingInteraction clusterSourceTensor 3 N).hamiltonian := by
    rw [← map_smul, ← neg_clusterHamiltonian_add_eq_source_parentHamiltonian hN,
      clusterHamiltonian_eq_neg_sum hN]
    simp
  rw [eigenspace_neg_eq_ker_of_add_eq_smul_parentHamiltonian h two_ne_zero,
    ker_hamiltonian_parentRingInteraction_eq_chainGroundSpace _ (by omega) hN]
  exact chainGroundSpace_eq_mpvSubmodule_normal clusterSource_isNBlkInjective_two
    (by norm_num) (by norm_num) hN

/-- The Hamiltonian expectation is bounded below by minus `N` times the
coefficient-space squared norm: each stabilizer changes signs and permutes the
computational basis.

See arXiv:quant-ph/0608197, local TeX lines 374--387. -/
theorem clusterSource_energy_lower_bound {N : ℕ} (v : NSiteSpace (Fin 2) N) :
    -(N : ℝ) * (∑ s, ‖v s‖ ^ 2) ≤
      (∑ s, star (v s) * ((∑ i : Fin N, clusterChainStabilizer i) v) s).re := by
  have hterm (i : Fin N) : -∑ s, ‖v s‖ ^ 2 ≤
      ∑ s, (star (v s) * clusterChainStabilizer i v s).re := by
    let e : (Fin N → Fin 2) → Fin N → Fin 2 := fun s =>
      Function.update s (cyclicForwardSite i 1) (s (cyclicForwardSite i 1) + 1)
    have he : Function.Involutive e := fun s => by
      have h2 (x : Fin 2) : x + 1 + 1 = x := by revert x; decide
      simp [e, h2]
    have hflip : ∑ s, ‖v (e s)‖ ^ 2 = ∑ s, ‖v s‖ ^ 2 :=
      he.bijective.sum_comp fun s => ‖v s‖ ^ 2
    have hs (s : Fin N → Fin 2) : -(‖v s‖ ^ 2 + ‖v (e s)‖ ^ 2) / 2 ≤
        (star (v s) * clusterChainStabilizer i v s).re := by
      have h1 := neg_le_of_abs_le
        (Complex.abs_re_le_norm (star (v s) * clusterChainStabilizer i v s))
      have h2 : ‖star (v s) * clusterChainStabilizer i v s‖ = ‖v s‖ * ‖v (e s)‖ := by
        simp [clusterChainStabilizer_apply, e]
      nlinarith [sq_nonneg (‖v s‖ - ‖v (e s)‖)]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun s _ => hs s)
    rw [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib, hflip]
    ring
  calc -(N : ℝ) * ∑ s, ‖v s‖ ^ 2 = ∑ _i : Fin N, -∑ s, ‖v s‖ ^ 2 := by simp
    _ ≤ ∑ i : Fin N, ∑ s, (star (v s) * clusterChainStabilizer i v s).re :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Complex.re_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.mul_sum]

end
end MPSTensor
