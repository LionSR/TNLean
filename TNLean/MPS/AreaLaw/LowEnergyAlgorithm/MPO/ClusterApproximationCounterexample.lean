/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalSupportClusterCounterexample
public import QICLean.ManyBody.Hamiltonian.Models
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import QICLean.Algebra.Matrix.MatrixAux

/-!
# The printed error of the truncated cluster expansion is false

Arad, Landau, Vazirani and Vidick, arXiv:1602.08828v2, Theorem `thm:cluster-approx`
(lines 1286–1291), assert that `‖exp (-β H) - M_r(H)‖ ≤ exp (n² (exp β - 1) ^ r) - 1` for
`0 < β < log 2`, where `M_r(H)` keeps the words of the expansion on whose support every connected
component has fewer than `r` sites. The proof bounds the number of interaction labels in a component
by `r`, but `r` consecutive sites carry only `r - 1` labels.

On two qubits with the single term `|00⟩⟨00|`, and `r = 2`, `exp β = 11 / 10`, every nonempty word
is omitted. The error is `1 / 11`, and the printed bound is `exp (1 / 25) - 1 < 1 / 24`.

See `docs/paper-gaps/alvv16_cluster_approximation.tex`.
-/

public section

open Matrix ManyBody SimpleGraph ClusterExpansion
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw

/-- The projection `|00⟩⟨00|` on two qubits as a chain with one bond. -/
def zeroZeroChain : BondInteraction 2 2 where
  term _ := diagonal fun σ ↦ if σ = 0 then 1 else 0
  mem i := diagonal_mem_supportedOperators fun σ τ h ↦ by
    have : σ = τ := funext fun v ↦ h v (mem_interval.mpr (by omega))
    rw [this]

/-- **Theorem `thm:cluster-approx` is false as printed** (ALVV, arXiv:1602.08828v2,
lines 1286–1291): two qubits, the positive term `|00⟩⟨00|`, `r = 2` and `β = log (11 / 10)`. -/
theorem printed_cluster_approximation_lt_error :
    let β := Real.log (11 / 10)
    0 < β ∧ β < Real.log 2 ∧
      (∀ i, 0 ≤ zeroZeroChain.term i ∧ zeroZeroChain.term i ≤ 1) ∧
      Real.exp ((2 : ℝ) ^ 2 * (Real.exp β - 1) ^ 2) - 1 <
        ‖NormedSpace.exp (-(β : ℂ) • zeroZeroChain.hamiltonian) -
          physicalSupportTruncatedExp 2 zeroZeroChain.term β‖ := by
  intro β
  have hβ : Real.exp β = 11 / 10 := Real.exp_log (by norm_num)
  let P : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := diagonal fun σ ↦ if σ = 0 then 1 else 0
  have hP : IsStarProjection P := ⟨by
    simp [IsIdempotentElem, P, diagonal_mul_diagonal], by
    simp [IsSelfAdjoint, P, star_eq_conjTranspose, diagonal_conjTranspose, Pi.star_def, apply_ite]⟩
  have hH : zeroZeroChain.hamiltonian = P := Fin.sum_univ_one _
  have hword (m : ℕ) (w : Fin (m + 1) → Fin (2 - 1)) :
      (List.ofFn fun j ↦ zeroZeroChain.term (w j)).prod = P := by
    change (List.ofFn fun _ : Fin (m + 1) ↦ P).prod = P
    rw [List.ofFn_const, List.prod_replicate, hP.isIdempotentElem.pow_succ_eq]
  -- Every site is in the support of `P`, so `{0, 1}` is a large cluster.
  have hsupp : minimalPhysicalSupport P = Finset.univ := by
    refine Finset.eq_univ_of_forall fun v ↦ ?_
    simp only [minimalPhysicalSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    have h1 : (Pi.single v 1 : Fin 2 → Fin 2) ≠ 0 := by simp
    have h2 := h.apply_eq (σ := 0) (τ := 0) (σ' := Pi.single v 1) (τ' := Pi.single v 1)
      (fun u hu ↦ by simp at hu; simp [hu]) (fun u hu ↦ by simp at hu; simp [hu]) (by simp)
    simp [P, h1] at h2
  have hlarge : ¬ NoLargeCluster (pathGraph 2) (fun C ↦ 2 ≤ C.card) (minimalPhysicalSupport P) := by
    rw [hsupp]
    refine fun h ↦ h Finset.univ ⟨subset_rfl, ?_, ?_⟩ (by simp)
    · rw [Finset.coe_univ]
      exact (SimpleGraph.induceUnivIso _).connected_iff.mpr (connected_pathGraph_add_one 1)
    · refine Finset.disjoint_left.mpr fun j _ hj ↦ ((mem_boundary _).mp hj).1 (Finset.mem_univ j)
  have hsmall : NoLargeCluster (pathGraph 2) (fun C ↦ 2 ≤ C.card)
      (minimalPhysicalSupport (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)) := by
    intro C hC h
    have := Finset.card_le_card (hC.1.trans (minimalPhysicalSupport_subset_of_isSupportedOn
      (D := ∅) (isSupportedOn_one _)))
    rw [Finset.card_empty] at this
    exact absurd (h.trans this) (by norm_num)
  have htrunc : physicalSupportTruncatedExp 2 zeroZeroChain.term β = 1 := by
    rw [physicalSupportTruncatedExp, tsum_eq_single 0]
    · simp [physicalSupportTruncatedExpTerm, hsmall]
    · intro m hm
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      rw [physicalSupportTruncatedExpTerm, Finset.sum_eq_zero, smul_zero]
      intro w _
      rw [hword m w]
      exact ite_eq_right hlarge
  refine ⟨Real.log_pos (by norm_num), Real.log_lt_log (by norm_num) (by norm_num),
    fun _ ↦ ⟨hP.nonneg, hP.le_one⟩, ?_⟩
  rw [htrunc, hH, hβ]
  have hentry : (NormedSpace.exp (-(β : ℂ) • P) - 1) 0 0 = -(1 / 11 : ℝ) := by
    rw [← diagonal_smul, Matrix.exp_diagonal]
    simp only [Matrix.sub_apply, diagonal_apply_eq, one_apply_eq, Pi.coe_exp]
    simp [← Complex.exp_eq_exp_ℂ, Complex.exp_neg, ← Complex.ofReal_exp, hβ]
    norm_num
  have hnorm : (1 / 11 : ℝ) ≤ ‖NormedSpace.exp (-(β : ℂ) • P) - 1‖ := by
    refine le_of_eq_of_le ?_ (Matrix.norm_apply_le_l2_opNorm _ 0 0)
    rw [hentry, norm_neg, Complex.norm_real]
    norm_num
  refine lt_of_lt_of_le ?_ hnorm
  -- `exp (1 / 25) < 12 / 11`.
  have h := Real.add_one_le_exp (-(1 / 25 : ℝ))
  rw [Real.exp_neg] at h
  have h2 : Real.exp (1 / 25) ≤ 25 / 24 := by
    have := inv_anti₀ (by norm_num) h
    rw [inv_inv] at this
    norm_num at this ⊢
    exact this
  norm_num at h2 ⊢
  linarith

end TNLean.MPS.AreaLaw
