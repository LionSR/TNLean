/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.StripFunction
public import QICLean.ManyBody.Sites.RegionState
import QICLean.Analysis.FunctionalCalculus.TraceCFC

/-!
# Removing white noise in the recovery estimate

The logarithm is taken at a full-rank state, its expectation in the
original state. A zero eigenvalue contributes zero throughout. One
common noise parameter suffices for every region, including both sides
of a partial trace.
-/

@[expose] public section

open ManyBody ManyBody.GlobalMarkov Matrix Filter
open scoped ComplexOrder Topology Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusCover

theorem tendsto_regularized_log {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) :
    Tendsto (fun ε : ℝ ↦ (ρ * CFC.log (regularizedState ρ ε)).trace.re)
      (𝓝 0) (𝓝 (-vonNeumannEntropy ρ hρ.isHermitian)) := by
  let g := fun ε x : ℝ ↦ (1 - ε) * x + ε / (Fintype.card α : ℝ)
  have hs (ε : ℝ) : (ρ * CFC.log (regularizedState ρ ε)).trace.re =
      ∑ i, hρ.isHermitian.eigenvalues i * Real.log (g ε (hρ.isHermitian.eigenvalues i)) := by
    have hfin (f : ℝ → ℝ) := ρ.finite_real_spectrum.continuousOn f
    have hself := hρ.isHermitian.isSelfAdjoint
    have hreg : regularizedState ρ ε = cfc (g ε) ρ := by
      unfold g regularizedState
      rw [cfc_add_const _ (fun x : ℝ ↦ (1 - ε) * x) _ (hfin _) hself,
        cfc_const_mul (1 - ε) (fun x : ℝ ↦ x) ρ (hfin _), cfc_id' ℝ ρ,
        Algebra.algebraMap_eq_smul_one]
    rw [hreg, CFC.log, ← cfc_comp' Real.log (g ε) ρ
      ((ρ.finite_real_spectrum.image _).continuousOn _) (hfin _) hself]
    nth_rw 1 [← cfc_id' ℝ ρ]
    rw [← cfc_mul _ _ ρ (hfin _) (hfin _)]
    exact hρ.isHermitian.re_trace_cfc _
  rw [vonNeumannEntropy_eq_neg_trace_mul_log, neg_neg]
  have hz := hs 0
  rw [regularizedState_zero] at hz
  simp_rw [hs, hz]
  refine tendsto_finsetSum _ fun i _ ↦ ?_
  rcases (hρ.eigenvalues_nonneg i).eq_or_lt with hi | hi
  · simp [← hi]
  · apply ContinuousAt.tendsto
    refine continuousAt_const.mul (ContinuousAt.log ?_ ?_)
    · unfold g
      fun_prop
    · simpa [g] using hi.ne'

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]

theorem restrictLeft_noisy_marginal (Ω : EuclideanSpace ℂ (Config X)) {S B : Finset V}
    (h : Disjoint S B) (ε : ℝ) :
    restrictLeft h (regularizedState (regionState Ω (S ∪ B)) ε) =
      regularizedState (regionState Ω S) ε := by
  have hc : (Fintype.card (RegionConfig X (S ∪ B)) : ℝ) =
      (Fintype.card (RegionConfig X S) : ℝ) * (Fintype.card (RegionConfig X B) : ℝ) := by
    exact_mod_cast (Fintype.card_congr (regionUnionEquiv (β := X) h)).trans
      (Fintype.card_prod _ _)
  rw [restrictLeft, regularizedState, submatrix_add, submatrix_smul, submatrix_smul,
    Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    submatrix_one_equiv, partialTraceRight_add, partialTraceRight_real_smul,
    partialTraceRight_real_smul, partialTraceRight_regionState_union h, partialTraceRight_one,
    regularizedState]
  congr 1
  rw [← Complex.coe_smul (ε / _), smul_smul, ← Complex.coe_smul (ε / _),
    hc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  have hB : (Fintype.card (RegionConfig X B) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  congr 2
  field_simp

end TNLean.PEPS.TorusCover
