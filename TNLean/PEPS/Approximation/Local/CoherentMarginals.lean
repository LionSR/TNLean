/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Tensor.Network.CoherentSum
public import TNLean.PEPS.Tensor.SquareLattice.Basic
public import QICLean.ManyBody.Sites.CutMatrix
public import QICLean.Analysis.Norm.SchattenNorm
import TNLean.PEPS.Graph.Region.SquareLatticeConnectivity
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.TraceNormAbs
import QICLean.Channel.Schmidt.MaximalOverlap

/-!
# Marginals of a coherent sum with physical records

Fix a test region. A Hermitian operator on its complement distinguishes two branches if it
fixes the first cut matrix on the right and annihilates the second. Their cross term then
vanishes on tracing out the complement. If every good branch can be distinguished from every
other branch this way, the bad branches still contribute their *coherent* sum.

## Proof map

* `hasExteriorRecord_of_site` constructs the exterior projection for two distinct recorded symbols.
* `HasExteriorRecord.cross_eq_zero` and `orthonormal_of_exteriorRecords` give local cancellation
  and global orthogonality, respectively.
* `regionState_sum_of_exteriorRecords` identifies the positive remainder as the reduced state
  of the sum of the bad branches. `traceNorm_regionState_sum_sub_le` bounds its cost.
* `pepsVector_coherentSum_marginals` applies this estimate to the tensor built by
  `Tensor.coherentSum` on a single square. `exists_peps_marginals_le_badFraction` specializes to
  equally weighted branches with exact good marginals.
-/

@[expose] public section

open Matrix ManyBody
open scoped BigOperators Matrix ComplexConjugate InnerProductSpace

namespace TNLean.PEPS.Approximation

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {X : V → Type*} [∀ v, Fintype (X v)]

/-- An exterior record separating two pure branches. The operator acts only on physical
configurations of the complement of the test region. -/
def HasExteriorRecord (R : Finset V) (u v : EuclideanSpace ℂ (Config X)) : Prop :=
  ∃ P : Matrix (ComplConfig X R) (ComplConfig X R) ℂ, P.IsHermitian ∧
    cutMatrix R u * P = cutMatrix R u ∧ cutMatrix R v * P = 0

/-- Two distinct basis symbols recorded at one site outside the test give a separating
operator on the physical complement. The branches can be entangled on all other sites. -/
theorem hasExteriorRecord_of_site {R : Finset V} {t : V} (ht : t ∉ R) {a b : X t}
    (hab : a ≠ b) {u v : EuclideanSpace ℂ (Config X)}
    (hu : ∀ σ, σ t ≠ a → u σ = 0) (hv : ∀ σ, σ t ≠ b → v σ = 0) :
    HasExteriorRecord R u v := by
  classical
  let w (y : ComplConfig X R) : ℂ := if y ⟨t, ht⟩ = a then 1 else 0
  refine ⟨diagonal w, isHermitian_diagonal_of_self_adjoint _ ?_, ?_, ?_⟩
  · funext y
    by_cases h : y ⟨t, ht⟩ = a <;> simp [w, h, Pi.star_apply]
  · ext x y
    rw [mul_diagonal, cutMatrix_apply]
    by_cases h : y ⟨t, ht⟩ = a
    · simp [w, h]
    · rw [hu _ (by simpa only [cutEquiv_symm_apply_not_mem x y ht] using h), zero_mul]
  · ext x y
    rw [mul_diagonal, cutMatrix_apply, Matrix.zero_apply]
    by_cases h : y ⟨t, ht⟩ = a
    · rw [hv _ (by simpa only [cutEquiv_symm_apply_not_mem x y ht, h] using hab), zero_mul]
    · simp [w, h]

/-- An exterior record kills the mixed term in the partial trace. -/
theorem HasExteriorRecord.cross_eq_zero {R : Finset V} {u v : EuclideanSpace ℂ (Config X)}
    (h : HasExteriorRecord R u v) : cutMatrix R u * (cutMatrix R v)ᴴ = 0 := by
  obtain ⟨P, hP, hu, hv⟩ := h
  calc
    _ = (cutMatrix R u * P) * (cutMatrix R v)ᴴ := by rw [hu]
    _ = cutMatrix R u * (cutMatrix R v * P)ᴴ := by rw [conjTranspose_mul, hP.eq, Matrix.mul_assoc]
    _ = 0 := by rw [hv, conjTranspose_zero, Matrix.mul_zero]

omit [Fintype I] [DecidableEq I] in
/-- Pairwise physical records, even on different complements for different pairs, make
normalized branches globally orthonormal. -/
theorem orthonormal_of_exteriorRecords (u : I → EuclideanSpace ℂ (Config X))
    (hunit : ∀ i, ‖u i‖ = 1)
    (record : ∀ i j, i ≠ j → ∃ R, HasExteriorRecord R (u i) (u j)) : Orthonormal ℂ u := by
  refine ⟨hunit, fun i j hij ↦ ?_⟩
  obtain ⟨R, hR⟩ := record j i hij.symm
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cutEquiv X R)
  rw [← E.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
    star_dotProduct_eq_trace_conjTranspose_mul, trace_mul_comm]
  change (cutMatrix R (u j).ofLp * (cutMatrix R (u i).ofLp)ᴴ).trace = 0
  rw [hR.cross_eq_zero, trace_zero]

omit [Fintype V] [Fintype I] [DecidableEq I] [∀ v, Fintype (X v)] in
private theorem cutMatrix_sum (R : Finset V) (u : I → EuclideanSpace ℂ (Config X)) (s : Finset I) :
    cutMatrix R (∑ i ∈ s, u i).ofLp = ∑ i ∈ s, cutMatrix R (u i).ofLp := by
  ext a b
  simp only [cutMatrix_apply, WithLp.ofLp_sum, Finset.sum_apply, Matrix.sum_apply]

/-- The marginal is a sum of the good branch marginals and one positive remainder, the actual
marginal of the coherent sum over the other branches. The record may depend on the pair. -/
theorem regionState_sum_of_exteriorRecords (R : Finset V) (u : I → EuclideanSpace ℂ (Config X))
    (good : Finset I) (record : ∀ i ∈ good, ∀ j, i ≠ j → HasExteriorRecord R (u i) (u j)) :
    regionState (∑ i, u i) R =
      (∑ i ∈ good, regionState (u i) R) + regionState (∑ i ∈ goodᶜ, u i) R := by
  classical
  let C (i : I) := cutMatrix R (u i).ofLp
  have isolated (i : I) (hi : i ∈ good) : ∑ j, C i * (C j)ᴴ = C i * (C i)ᴴ :=
    Fintype.sum_eq_single i fun j hj ↦ (record i hi j hj.symm).cross_eq_zero
  have remaining (i : I) (hi : i ∈ goodᶜ) :
      ∑ j, C i * (C j)ᴴ = ∑ j ∈ goodᶜ, C i * (C j)ᴴ := by
    rw [← Finset.sum_add_sum_compl good, add_eq_right]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := fun h ↦ Finset.mem_compl.mp hi (h ▸ hj)
    simpa using congrArg Matrix.conjTranspose (record j hj i hji).cross_eq_zero
  simp only [regionState_eq_cutMatrix_mul_conjTranspose, cutMatrix_sum, conjTranspose_sum,
    Matrix.sum_mul, Matrix.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => right; rw [Finset.sum_comm]
  exact (Finset.sum_add_sum_compl good _).symm.trans
    (congrArg₂ (· + ·) (Finset.sum_congr rfl isolated) (Finset.sum_congr rfl remaining))

private theorem regionState_smul_weight (R : Finset V) (c : ℂ) (u : EuclideanSpace ℂ (Config X)) :
    regionState (c • u) R = ((‖c‖ ^ 2 : ℝ) : ℂ) • regionState u R := by
  simp only [regionState_eq_cutMatrix_mul_conjTranspose, WithLp.ofLp_smul, cutMatrix_smul,
    conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    mul_comm (conj _) _, Complex.mul_conj, Complex.normSq_eq_norm_sq]

omit [Fintype I] [DecidableEq I] in
private theorem norm_sq_sum_weights {u : I → EuclideanSpace ℂ (Config X)}
    (hu : Orthonormal ℂ u) (c : I → ℂ) (s : Finset I) :
    ‖∑ i ∈ s, c i • u i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, hu.inner_sum]
  simp only [mul_comm (conj _) _, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_sum]
  rfl

private theorem HasExteriorRecord.smul {R : Finset V} {u v : EuclideanSpace ℂ (Config X)}
    (h : HasExteriorRecord R u v) (a b : ℂ) : HasExteriorRecord R (a • u) (b • v) := by
  obtain ⟨P, hP, hu, hv⟩ := h
  refine ⟨P, hP, ?_, ?_⟩ <;>
    simp only [WithLp.ofLp_smul, cutMatrix_smul, Matrix.smul_mul, hu, hv, smul_zero]

omit [DecidableEq I] in
/-- When every pair is separated off the same test, the normalized coherent
sum has precisely the convex combination of the branch marginals. -/
theorem norm_regionState_sum_of_exteriorRecords (R : Finset V)
    (u : I → EuclideanSpace ℂ (Config X)) (hu : ∀ i, ‖u i‖ = 1)
    (c : I → ℂ) (hc : ∑ i, ‖c i‖ ^ 2 = 1)
    (record : ∀ i j, i ≠ j → HasExteriorRecord R (u i) (u j)) :
    ‖∑ i, c i • u i‖ = 1 ∧
    regionState (∑ i, c i • u i) R = ∑ i, (‖c i‖ ^ 2 : ℝ) • regionState (u i) R := by
  classical
  constructor
  · have h := orthonormal_of_exteriorRecords u hu fun i j hij ↦ ⟨R, record i j hij⟩
    apply (sq_eq_one_iff.mp ((norm_sq_sum_weights h c Finset.univ).trans hc)).resolve_right
    exact (neg_one_lt_zero.trans_le (norm_nonneg _)).ne'
  · rw [regionState_sum_of_exteriorRecords R _ Finset.univ
      (fun i _ j hij ↦ (record i j hij).smul (c i) (c j))]
    simp only [regionState_smul_weight, Complex.coe_smul, Finset.compl_univ, Finset.sum_empty]
    rw [regionState_eq_cutMatrix_mul_conjTranspose (0 : EuclideanSpace ℂ (Config X)) R,
      WithLp.ofLp_zero, cutMatrix_zero,
      Matrix.zero_mul, add_zero]

/-- The full trace-norm error is bounded by the weighted errors of the good branches and twice
the total probability of the bad branches. Global orthonormality computes the trace of the bad
remainder even when it retains off-diagonal terms. -/
theorem traceNorm_regionState_sum_sub_le [∀ v, DecidableEq (X v)] (R : Finset V)
    (u : I → EuclideanSpace ℂ (Config X)) (hu : Orthonormal ℂ u) (c : I → ℂ)
    (hc : ∑ i, ‖c i‖ ^ 2 = 1)
    (good : Finset I) (record : ∀ i ∈ good, ∀ j, i ≠ j → HasExteriorRecord R (u i) (u j))
    (Ω : EuclideanSpace ℂ (Config X)) (hΩ : ‖Ω‖ = 1) :
    traceNorm (regionState (∑ i, c i • u i) R - regionState Ω R) ≤
      (∑ i ∈ good, ‖c i‖ ^ 2 * traceNorm (regionState (u i) R - regionState Ω R)) +
      2 * ∑ i ∈ goodᶜ, ‖c i‖ ^ 2 := by
  classical
  let p (i : I) := ‖c i‖ ^ 2
  let m := ∑ i ∈ goodᶜ, p i
  let ρ := regionState Ω R
  let B := regionState (∑ i ∈ goodᶜ, c i • u i) R
  have hB : traceNorm B = m := by
    rw [traceNorm_eq_re_trace_of_posSemidef (regionState_posSemidef ..),
      trace_regionState, Complex.ofReal_re, norm_sq_sum_weights hu]
  have hρ : traceNorm ρ = 1 := by
    rw [traceNorm_eq_re_trace_of_posSemidef (regionState_posSemidef ..),
      trace_regionState_eq_one hΩ, Complex.one_re]
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have split : (∑ i ∈ good, p i) + m = 1 := (Finset.sum_add_sum_compl good p).trans hc
  have splitρ : (∑ i ∈ good, (p i : ℂ) • ρ) + (m : ℂ) • ρ = ρ := by
    rw [← Finset.sum_smul, ← add_smul, ← Complex.ofReal_sum, ← Complex.ofReal_add, split,
      Complex.ofReal_one, one_smul]
  have decomp : regionState (∑ i, c i • u i) R - ρ =
      (∑ i ∈ good, (p i : ℂ) • (regionState (u i) R - ρ)) + (B + (-(m : ℂ)) • ρ) := by
    rw [regionState_sum_of_exteriorRecords R _ good
      (fun i hi j hij ↦ (record i hi j hij).smul (c i) (c j))]
    simp only [regionState_smul_weight, smul_sub, Finset.sum_sub_distrib, neg_smul]
    change (∑ i ∈ good, (p i : ℂ) • regionState (u i) R) + B - ρ = _
    nth_rw 1 [← splitρ]
    abel
  change traceNorm (_ - ρ) ≤ _
  rw [decomp]
  refine (traceNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · apply (traceNorm_sum_le _ _).trans
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [traceNorm_smul, Complex.norm_of_nonneg (sq_nonneg _)]
  · apply (traceNorm_add_le _ _).trans
    rw [traceNorm_smul, norm_neg, Complex.norm_of_nonneg hm, hρ, hB]
    change m + m * 1 ≤ 2 * m
    linarith

/-- The coherent sum on the original open square has unit norm and simultaneously satisfies the
full trace-norm estimate for every tested region. The good branches and the physical exterior
records may vary with the region. The tensor and its virtual dimensions are fixed first. -/
theorem pepsVector_coherentSum_marginals {L q : ℕ} (hL : 0 < L)
    (A : I → Tensor (squareLatticeGraph L L) q) (hA : Orthonormal ℂ (fun i ↦ pepsVector (A i)))
    (c : I → ℂ) (hc : ∑ i, ‖c i‖ ^ 2 = 1) (root : SquareLatticeVertex L L)
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) (hΩ : ‖Ω‖ = 1)
    (tests : Set (Finset (SquareLatticeVertex L L))) (good : Finset (SquareLatticeVertex L L) →
      Finset I) (record : ∀ R ∈ tests, ∀ i ∈ good R, ∀ j, i ≠ j →
        HasExteriorRecord R (pepsVector (A i)) (pepsVector (A j))) :
    ‖pepsVector (Tensor.coherentSum A c root)‖ = 1 ∧ ∀ R ∈ tests,
      traceNorm (regionState (pepsVector (Tensor.coherentSum A c root)) R -
        regionState Ω R) ≤ (∑ i ∈ good R, ‖c i‖ ^ 2 *
          traceNorm (regionState (pepsVector (A i)) R - regionState Ω R)) +
        2 * ∑ i ∈ (good R)ᶜ, ‖c i‖ ^ 2 := by
  have hsum : pepsVector (Tensor.coherentSum A c root) = ∑ i, c i • pepsVector (A i) := by
    apply PiLp.ext
    intro σ
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact Tensor.stateCoeff_coherentSum (squareLatticeGraph_connected hL hL).preconnected A c root σ
  rw [hsum]
  constructor
  · have h := (norm_sq_sum_weights hA c Finset.univ).trans hc
    nlinarith [norm_nonneg (∑ i, c i • pepsVector (A i))]
  · intro R hR
    exact traceNorm_regionState_sum_sub_le R _ hA c hc (good R) (record R hR) Ω hΩ

/-- For equally weighted orthonormal branches whose good marginals match the target exactly,
one normalized PEPS has full trace-norm error at most twice the bad fraction for each test. -/
theorem exists_peps_marginals_le_badFraction [Nonempty I] {L q : ℕ} (hL : 0 < L)
    (A : I → Tensor (squareLatticeGraph L L) q) (hA : Orthonormal ℂ (fun i ↦ pepsVector (A i)))
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) (hΩ : ‖Ω‖ = 1)
    (tests : Set (Finset (SquareLatticeVertex L L))) (good : Finset (SquareLatticeVertex L L) →
      Finset I) (record : ∀ R ∈ tests, ∀ i ∈ good R, ∀ j, i ≠ j →
        HasExteriorRecord R (pepsVector (A i)) (pepsVector (A j)))
    (matchGood : ∀ R ∈ tests, ∀ i ∈ good R, regionState (pepsVector (A i)) R = regionState Ω R) :
    ∃ T : Tensor (squareLatticeGraph L L) q, (∀ e, T.bondDim e = ∑ i, (A i).bondDim e) ∧
      ‖pepsVector T‖ = 1 ∧ ∀ R ∈ tests,
        traceNorm (regionState (pepsVector T) R - regionState Ω R) ≤
          2 * ((good R)ᶜ.card : ℝ) / Fintype.card I := by
  let n : ℝ := Fintype.card I
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let c (_ : I) : ℂ := (Real.sqrt n : ℂ)⁻¹
  have hw (i : I) : ‖c i‖ ^ 2 = n⁻¹ := by
    simp only [c, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hn.le]
  have hc : ∑ i, ‖c i‖ ^ 2 = 1 := by
    simp only [hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  let root : SquareLatticeVertex L L := (⟨0, hL⟩, ⟨0, hL⟩)
  obtain ⟨hunit, htests⟩ :=
    pepsVector_coherentSum_marginals hL A hA c hc root Ω hΩ tests good record
  refine ⟨Tensor.coherentSum A c root, fun _ ↦ rfl, hunit, fun R hR ↦ (htests R hR).trans_eq ?_⟩
  have hz : (∑ i ∈ good R, ‖c i‖ ^ 2 *
      traceNorm (regionState (pepsVector (A i)) R - regionState Ω R)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [matchGood R hR i hi, sub_self, traceNorm_zero,
      mul_zero]
  rw [hz, zero_add]
  simp only [hw, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_assoc, n]

end

end TNLean.PEPS.Approximation
