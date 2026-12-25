/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.OperatorSchmidt.Basic
public import QICLean.Analysis.Norm.SchattenNorm
public import QICLean.ManyBody.Entropy.GibbsMarkov.Defs
public import QICLean.ManyBody.Dynamics.InteractionOperations
public import QICLean.ManyBody.Sites.Lattice.Chain
public import TNLean.MPS.Operator.Periodic.TraceChainOperator
import QICLean.Algebra.OperatorSchmidt.Bounds
import QICLean.ManyBody.Sites.OperatorSchmidtRank
import QICLean.ManyBody.Thermal.Chain.OrderedProduct
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.OperatorMPOFromCutRank

/-!
# Matrix product operators for Gibbs states of chains

At every temperature the Gibbs state of a chain of `L` sites with interactions of bounded range is
approximated in trace norm, up to an error `ε`, by a matrix product operator whose bond dimension
is at most a power of `L / ε`. The exponent depends only on the inverse temperature, the strength
and the range of the interaction and the local dimension.

The Gibbs state is close to a product `Q₀ Q₁ ⋯ Q_{L-1}` of operators on intervals of length
`w = O(log (L / ε))`, in the order of the chain. The factors that cross a given cut act together
on one interval of `2 w` sites around it. They therefore contribute at most `q ^ (2 w)` to the
operator Schmidt rank across the cut, however many they are.

## Main results

* `TNLean.MPS.AreaLaw.operatorSchmidtRank_cutOperator_ordered_prod_le`: the cut ranks of an
  ordered product of operators on intervals.
* `TNLean.MPS.AreaLaw.exists_gibbsState_mpo`: the matrix product operator.

## References

* M. B. Hastings, *Solving gapped Hamiltonians locally*, arXiv:cond-mat/0508554, approximates
  thermal states by matrix product operators. The statement here, for chains, and its proof are
  not taken from there.
-/

@[expose] public section

open Matrix ManyBody ManyBody.GlobalMarkov
open scoped Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

variable {L q : ℕ}

/-- **Cut ranks of an ordered product.** If `Q j` acts on the interval `[j r, j r + w)` of a chain
with local dimension `q ≥ 1`, then the operator Schmidt rank of `Q 0 * Q 1 * ⋯ * Q (n - 1)` across
every cut of the chain is at most `q ^ (2 w)`. -/
theorem operatorSchmidtRank_cutOperator_ordered_prod_le (hq : 1 ≤ q) {r w : ℕ} (hr : 0 < r)
    {Q : ℕ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hQ : ∀ j, Q j ∈ supportedOperators (fun _ : Fin L ↦ Fin q) (interval L (j * r) (j * r + w)))
    (n k : ℕ) :
    operatorSchmidtRank (cutOperator (X := fun _ : Fin L ↦ Fin q) (interval L 0 k)
      ((List.range n).map Q).prod) ≤ q ^ (2 * w) := by
  -- the factors `j < a` lie before the cut, the factors `a + b ≤ j` after it
  obtain ⟨a, b, c, rfl, ha, hb, hc⟩ : ∃ a b c, n = a + b + c ∧ (∀ j < a, j * r + w ≤ k) ∧
      (∀ j < b, k < (a + j) * r + w ∧ (a + j) * r < k) ∧ ∀ j < c, k ≤ (a + b + j) * r := by
    let m := min n ((k + r - 1) / r)
    let a := min m (if w ≤ k then (k - w) / r + 1 else 0)
    have hm {j : ℕ} : j < (k + r - 1) / r ↔ j * r < k := by
      rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hr, Nat.succ_mul]
      omega
    have ha {j : ℕ} : j < (if w ≤ k then (k - w) / r + 1 else 0) ↔ j * r + w ≤ k := by
      split_ifs with h
      · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hr]
        omega
      · omega
    refine ⟨a, m - a, n - m, by omega, fun j hj ↦ ha.1 (by omega), fun j hj ↦ ⟨?_, hm.1 (by omega)⟩,
      fun j hj ↦ ?_⟩
    · exact not_le.1 fun h ↦ by have := ha.2 h; omega
    · exact not_lt.1 fun h ↦ by have := hm.2 h; omega
  have hmem {s : List ℕ} {S : Finset (Fin L)}
      (h : ∀ j ∈ s, interval L (j * r) (j * r + w) ⊆ S) :
      (s.map Q).prod ∈ supportedOperators (fun _ : Fin L ↦ Fin q) S :=
    list_prod_mem fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact supportedOperators_mono (h j hj) (hQ j)
  have h1 : ((List.range a).map Q).prod ∈
      supportedOperators (fun _ : Fin L ↦ Fin q) (interval L 0 k) :=
    hmem fun j hj x hx ↦ by
      have := ha j (List.mem_range.1 hj)
      have := mem_interval.1 hx
      exact mem_interval.2 (by omega)
  have h2 : (((List.range b).map (a + ·)).map Q).prod ∈
      supportedOperators (fun _ : Fin L ↦ Fin q) (interval L (k - w) (k - w + 2 * w)) :=
    hmem fun i hi x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
      have := hb j (List.mem_range.1 hj)
      have := mem_interval.1 hx
      exact mem_interval.2 (by omega)
  have h3 : (((List.range c).map (a + b + ·)).map Q).prod ∈
      supportedOperators (fun _ : Fin L ↦ Fin q) (interval L 0 k)ᶜ :=
    hmem fun i hi x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
      have := hc j (List.mem_range.1 hj)
      have := mem_interval.1 hx
      exact Finset.mem_compl.2 fun h ↦ by have := mem_interval.1 h; omega
  have r1 := IsSupportedOn.operatorSchmidtRank_cutOperator_le_one h1 (.inl subset_rfl)
  have hcard : (interval L (k - w) (k - w + 2 * w)).card ≤ 2 * w :=
    (card_interval_le _ _).trans_eq (Nat.add_sub_cancel_left _ _)
  have r2 := (IsSupportedOn.operatorSchmidtRank_cutOperator_le_pow_card hq (A := interval L 0 k)
    h2).trans (Nat.pow_le_pow_right hq hcard)
  have r3 := IsSupportedOn.operatorSchmidtRank_cutOperator_le_one h3 (.inr disjoint_compl_left)
  rw [List.range_add, List.range_add, List.map_append, List.map_append, List.prod_append,
    List.prod_append]
  let φ := Matrix.reindexAlgEquiv ℂ ℂ (cutEquiv (fun _ : Fin L ↦ Fin q) (interval L 0 k))
  change operatorSchmidtRank (φ (_ * _ * _)) ≤ _
  rw [map_mul, map_mul]
  calc _ ≤ 1 * q ^ (2 * w) * 1 :=
        (operatorSchmidtRank_mul_le _ _).trans
          (Nat.mul_le_mul ((operatorSchmidtRank_mul_le _ _).trans (Nat.mul_le_mul r1 r2)) r3)
    _ = _ := by ring

/-- **Matrix product operators for Gibbs states of chains.** For every inverse temperature `β`,
strength `J`, range `r` and local dimension `q ≥ 1` there is an exponent `K` such that the Gibbs
state of every chain of `L ≥ 1` sites, with Hermitian terms of range `r` whose norms sum to at most
`J` at every site, is approximated for every `0 < ε ≤ 1` by a matrix product operator with
site-dependent tensors of bond dimension `D ≤ (L / ε) ^ K`. The error is relative: the operator is
`(1 + E) ρ` with `‖E‖ ≤ ε`, so its distance from the Gibbs state `ρ` in trace norm is at most `ε`.
The operator need not be Hermitian.

Hastings, arXiv:cond-mat/0508554, approximates thermal states by matrix product operators. This
statement, for chains, and its proof are not taken from there. -/
theorem exists_gibbsState_mpo (β : ℝ) {J : ℝ} (hJ0 : 0 ≤ J) (r : ℕ) (hq : 1 ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {L : ℕ} {κ : Type*} [Fintype κ] {T : κ → Finset (Fin L)}
        (Ψ : Interaction (fun _ : Fin L ↦ Fin q) T), 1 ≤ L →
        (∀ k, (Ψ.term k).IsHermitian) →
        (∀ k, ∀ x ∈ T k, ∀ y ∈ T k, y.val ≤ x.val + r) →
        (∀ x, ∑ k with x ∈ T k, ‖Ψ.term k‖ ≤ J) →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ D : ℕ, (D : ℝ) ≤ (L / ε) ^ K ∧
          ∃ A : Fin L → MPOTensor q D,
            (∃ E : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ, ‖E‖ ≤ ε ∧
              MPOTensor.traceChainOperator A 1 = (1 + E) * gibbsState β Ψ.hamiltonian) ∧
            traceNorm (MPOTensor.traceChainOperator A 1 - gibbsState β Ψ.hamiltonian) ≤ ε := by
  obtain ⟨C, hC, h⟩ := Interaction.exists_ordered_product_gibbsState β hJ0 r
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (Nat.one_le_cast.2 hq)
  refine ⟨6 * C * Real.log q, by positivity, ?_⟩
  intro L κ _ T Ψ hL hΨ hT hJ ε hε hε1
  obtain ⟨w, hw, Q, hQ, hE, htr⟩ := h Ψ hL hΨ hT hJ ε hε hε1
  have hLε : 1 ≤ L / ε := (one_le_div hε).2 (hε1.trans (Nat.one_le_cast.2 hL))
  suffices H : ∃ D : ℕ, (D : ℝ) ≤ (L / ε) ^ (6 * C * Real.log q) ∧
      ∃ A : Fin L → MPOTensor q D,
        ((List.range L).map Q).prod = MPOTensor.traceChainOperator A 1 by
    obtain ⟨D, hD, A, hA⟩ := H
    exact ⟨D, hD, A, hA ▸ hE, hA ▸ htr⟩
  rcases hL.eq_or_lt with rfl | hL2
  · -- a single site has no internal cut
    refine ⟨1, by simpa using Real.one_le_rpow hLε (by positivity), ?_⟩
    exact MPOTensor.exists_traceChainOperator_of_isOpenMPS_paired le_rfl le_rfl _
      ((MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le _).2
        fun k h1 h2 ↦ by omega)
  · refine ⟨q ^ (2 * w), ?_, MPOTensor.exists_traceChainOperator_of_operatorSchmidtRank_le hL
      (Nat.one_le_pow _ _ hq) _
      (operatorSchmidtRank_cutOperator_ordered_prod_le hq (by omega) hQ L)⟩
    have hx : 2 ≤ L / ε := by
      rw [le_div_iff₀ hε]
      have : (2 : ℝ) ≤ L := by exact_mod_cast hL2
      linarith
    have hlog : 1 / 2 ≤ Real.log (L / ε) :=
      (by linarith [Real.one_sub_inv_le_log_of_pos (two_pos (α := ℝ))] : 1 / 2 ≤ Real.log 2).trans
        (Real.log_le_log two_pos hx)
    have hw' : (w : ℝ) ≤ 3 * C * Real.log (L / ε) :=
      hw.trans (by nlinarith)
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 hq
    rw [Real.rpow_def_of_pos (by linarith), Nat.cast_pow, ← Real.rpow_natCast,
      Real.rpow_def_of_pos hq0]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hw' hlogq]

end TNLean.MPS.AreaLaw
