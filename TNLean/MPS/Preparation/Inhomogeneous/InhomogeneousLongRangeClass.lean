/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousLongRangeRate
public import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousLongRangeSectorSum
public import TNLean.MPS.Tensor.Chain.Interval
public import QICLean.Channel.TransferMatrix.Basic
import TNLean.MPS.Preparation.Circuit.RemainderBlocks
import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousLongRangeOverlap
import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousLongRangeTree
import QICLean.Analysis.Norm.UnitNormalizationDistance
import QICLean.Analysis.Real.PowerExponential
import TNLean.MPS.Preparation.BlockSum.OrthogonalBlockSum
import TNLean.MPS.Preparation.BlockSum.OverlappingBlockError
import TNLean.MPS.Preparation.BlockSum.OverlappingBlockOverlap
import QICLean.Kraus.Transfer

/-!
# An intrinsic inhomogeneous long-range MPS class with a uniform coherent-pair rate

The concluding remark of arXiv:2307.01696, "Long-range MPS using measurements", extends
the coherent-pair measurement construction to inhomogeneous long-range correlated matrix
product states without separately defining an inhomogeneous class or proving a uniform
accuracy rate. `InhomogeneousRateObstruction` shows that qualitative convergence alone
cannot yield a uniform logarithmic preparation bound, so any such class must carry a
quantitative decay hypothesis.

This module specifies the intrinsic multi-sector ordered-mixing class
`MPSPreparation.IsInhomogeneousLongRangeSectorMixing`: a chain of ambient bond dimension `D`
decomposes as a site-dependent direct sum `inhomogeneousBlockSum Aj ι μ` along injective
coordinate embeddings with disjoint ranges, site weights `‖μ j i‖ ≤ 1` whose squared total
ring weights sum to at least `c₀ > 0`, and site-dependent density matrices `σ j i` such that
on every nonempty nonwrapping interval `[a, a + n)`:
1. each sector transfer matrix is within `K exp(-r n)` of the rank-one reset onto `σ j a`;
2. each inter-sector mixed transfer map (`j ≠ j'`) has operator norm at most `K exp(-r n)`.

The sector count `b`, sector bond dimensions `Dj j`, coordinate embeddings `ι j`, complex
weights `μ`, and density references `σ` (which may be singular) may all vary with the ring
length `N` and across sites. Local orthogonality and trace normalization automatically bound
`b ≤ D`. Combining the positive-part Hölder bound and ordered sector telescoping of
`InhomogeneousLongRangeSectorSum` with the whole-ring normalization estimate yields a
class-independent uniform coherent-pair approximation rate `C √K N exp(-(r / 2) q)`
(`MPSPreparation.IsCoherentPairApproximable`), discharging the uniform-rate hypothesis of both
the one-round `O(1 + log(N / ε))` theorem (`InhomogeneousLongRangeRate`) and the
double-logarithmic `O(log(log(N / ε) + 1))` measurement-tree theorem
(`InhomogeneousLongRangeTree`), as well as eventual-`N` corollaries requiring no short-ring
nonvanishing premise.

**Scope restriction (explicit ordered multi-sector mixing class):** the quantitative
multi-sector ordered-mixing conditions of `IsInhomogeneousLongRangeSectorMixing` are
sufficient conditions specifying an explicit inhomogeneous long-range class; they are not
derived from the single concluding sentence after eq. (19) of arXiv:2307.01696, which states
no class definition or uniform rate. See `docs/paper-gaps/mswc24_inhomogeneous_long_range.tex`.

## References

* arXiv:2307.01696v2, eq. (19) and concluding remark of "Long-range MPS using measurements",
  and Supplemental Material, eqs. (S2)–(S12).
* arXiv:2103.13367, Supplemental Material, eq. (26) and proof of Theorem MPS_classification.
-/

@[expose] public section

open Matrix MPSTensor QuantumCircuit
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Kronecker
  Matrix.Norms.L2Operator

namespace MPSPreparation

/-! ### The intrinsic multi-sector ordered-mixing long-range class -/

section IntrinsicClass

/-- An inhomogeneous chain `A` on `N` sites belongs to the multi-sector ordered-mixing
long-range class with parameters `(K, r, c₀)` when it decomposes as a site-dependent direct
sum `A = inhomogeneousBlockSum Aj ι μ` along injective embeddings with disjoint ranges,
site weights `‖μ j i‖ ≤ 1` whose squared total ring weights sum to at least `c₀`, and
site-dependent density matrices `σ j i` such that on every nonempty nonwrapping interval
`[a, a + n)`:
1. each sector transfer matrix is within `K exp(-r n)` of the rank-one reset onto `σ j a`;
2. each inter-sector mixed transfer map (`j ≠ j'`) has operator norm at most `K exp(-r n)`.

The sector count `b`, sector bond dimensions `Dj`, embeddings `ι`, complex weights `μ`, and
singular or nonsingular density matrices `σ` may all vary with `N` and across sites.
Source: explicit intrinsic class realizing the concluding inhomogeneous remark after eq. (19)
of arXiv:2307.01696v2. -/
def IsInhomogeneousLongRangeSectorMixing {d D N : ℕ}
    (A : MPSChainTensor (Fin d) (Fin D) N) (K r c₀ : ℝ) : Prop :=
  ∃ (b : ℕ) (Dj : Fin b → ℕ)
    (Aj : (j : Fin b) → MPSChainTensor (Fin d) (Fin (Dj j)) N)
    (ι : (j : Fin b) → Fin (Dj j) → Fin D)
    (μ : Fin b → Fin N → ℂ)
    (σ : (j : Fin b) → Fin N → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ),
    A = inhomogeneousBlockSum Aj ι μ ∧
    (∀ j, Function.Injective (ι j)) ∧
    (∀ j j', j ≠ j' → ∀ a a', ι j a ≠ ι j' a') ∧
    (∀ j i, ‖μ j i‖ ≤ 1) ∧
    c₀ ≤ ∑ j, ‖∏ i, μ j i‖ ^ 2 ∧
    (∀ j i, (σ j i).PosSemidef) ∧
    (∀ j i, (σ j i).trace = 1) ∧
    (∀ j a n (h : a + n ≤ N) (hn : 0 < n),
      ‖transferMatrix (Kraus.mapLM (MPSChainTensor.eval ((Aj j).interval a n h))) -
        transferMatrix (Kraus.mapLM (fixedPointTensor (σ j ⟨a, by omega⟩)))‖ ≤
        K * Real.exp (-(r * n))) ∧
    (∀ j j', j ≠ j' → ∀ a n (h : a + n ≤ N), 0 < n →
      ‖LinearMap.toContinuousLinearMap (Kraus.mixedMapLM
          (MPSChainTensor.eval ((Aj j).interval a n h))
          (MPSChainTensor.eval ((Aj j').interval a n h)))‖ ≤
        K * Real.exp (-(r * n)))

/-- Whole-ring normalization error for a multi-sector ordered-mixing chain: the squared norm of
`chainState A` matches the sum of squared total sector weights `∑ j, ‖∏ i, μ j i‖ ^ 2` up to
`D ^ 4 * δ`. -/
private theorem abs_norm_chainState_sq_sub_sum_weight_le {d D N b : ℕ} [NeZero N]
    {Dj : Fin b → ℕ}
    (Aj : (j : Fin b) → MPSChainTensor (Fin d) (Fin (Dj j)) N)
    {ι : (j : Fin b) → Fin (Dj j) → Fin D}
    (hι : ∀ j, Function.Injective (ι j))
    (hdisj : ∀ j j', j ≠ j' → ∀ a a', ι j a ≠ ι j' a')
    (hDj : ∀ j, 0 < Dj j)
    (μ : Fin b → Fin N → ℂ) (hμ : ∀ j i, ‖μ j i‖ ≤ 1)
    (σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)
    (hσ : ∀ j, (σ j).PosSemidef) (htr : ∀ j, (σ j).trace = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiag : ∀ j,
      ‖transferMatrix (Kraus.mapLM (MPSChainTensor.eval (Aj j))) -
        transferMatrix (Kraus.mapLM (fixedPointTensor (σ j)))‖ ≤ δ)
    (hoff : ∀ j k, j ≠ k →
      ‖LinearMap.toContinuousLinearMap
        (Kraus.mixedMapLM (MPSChainTensor.eval (Aj k)) (MPSChainTensor.eval (Aj j)))‖ ≤ δ) :
    |‖chainState (inhomogeneousBlockSum Aj ι μ)‖ ^ 2 - ∑ j, ‖∏ i, μ j i‖ ^ 2| ≤
      (D : ℝ) ^ 4 * δ := by
  let R : Fin b → ℂ := fun j => ∏ i, μ j i
  have hR : ∀ j, ‖R j‖ ≤ 1 := fun j => by
    dsimp [R]
    rw [norm_prod]
    exact prod_le_one_of_mem _ (fun i _ => norm_nonneg _) (fun i _ => hμ j i)
  have hbD : b ≤ D := card_sector_le_ambient hdisj hDj
  have hDjD : ∀ j, Dj j ≤ D := fun j => card_sector_dim_le_ambient hι j
  have hdiff :
      ((‖chainState (inhomogeneousBlockSum Aj ι μ)‖ ^ 2 - ∑ j, ‖R j‖ ^ 2 : ℝ) : ℂ) =
      ∑ j, ∑ k, if j = k then
        ((‖R j‖ ^ 2 : ℝ) : ℂ) * ((‖chainState (Aj j)‖ ^ 2 - 1 : ℝ) : ℂ)
      else
        (star (R j) * R k) * ⟪chainState (Aj j), chainState (Aj k)⟫_ℂ := by
    have hnorm_sq : ((‖chainState (inhomogeneousBlockSum Aj ι μ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ j, ∑ k, (star (R j) * R k) * ⟪chainState (Aj j), chainState (Aj k)⟫_ℂ := by
      have hself : ((‖chainState (inhomogeneousBlockSum Aj ι μ)‖ ^ 2 : ℝ) : ℂ) =
          ⟪chainState (inhomogeneousBlockSum Aj ι μ),
            chainState (inhomogeneousBlockSum Aj ι μ)⟫_ℂ := by
        push_cast
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
          (chainState (inhomogeneousBlockSum Aj ι μ))).symm
      rw [hself, chainState_inhomogeneousBlockSum hι hdisj Aj μ (NeZero.ne N), sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply]
      ring
    rw [Complex.ofReal_sub, hnorm_sq, Complex.ofReal_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsplit : ∀ f : Fin b → ℂ, ∑ k, f k = f j + ∑ k ∈ Finset.univ.erase j, f k := fun f =>
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)).symm
    rw [hsplit, hsplit (fun k => if j = k then _ else _)]
    simp only [↓reduceIte, add_sub_right_comm]
    congr 1
    · have hsc : star (R j) * R j = ((‖R j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      have hj_self : ⟪chainState (Aj j), chainState (Aj j)⟫_ℂ =
          ((‖chainState (Aj j)‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (chainState (Aj j))
      rw [hsc, hj_self, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hne : j ≠ k := (Finset.ne_of_mem_erase hk).symm
      simp only [hne, ↓reduceIte]
  have habs : |‖chainState (inhomogeneousBlockSum Aj ι μ)‖ ^ 2 - ∑ j, ‖R j‖ ^ 2| =
      ‖((‖chainState (inhomogeneousBlockSum Aj ι μ)‖ ^ 2 - ∑ j, ‖R j‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs, hdiff]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖∑ k, _‖
      ≤ ∑ j, ∑ k, ‖if j = k then
          ((‖R j‖ ^ 2 : ℝ) : ℂ) * ((‖chainState (Aj j)‖ ^ 2 - 1 : ℝ) : ℂ)
        else
          (star (R j) * R k) * ⟪chainState (Aj j), chainState (Aj k)⟫_ℂ‖ :=
        Finset.sum_le_sum fun j _ => norm_sum_le _ _
    _ ≤ ∑ _j : Fin b, ∑ _k : Fin b, (D : ℝ) ^ 2 * δ := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        split_ifs with hjk
        · subst hjk
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 : ‖R j‖ ^ 2 ≤ 1 := by
            nlinarith only [hR j, norm_nonneg (R j)]
          have h2 : |‖chainState (Aj j)‖ ^ 2 - 1| ≤ (D : ℝ) ^ 2 * δ := by
            refine (abs_norm_chainState_sq_sub_one_le_transferMatrix (Aj j) (σ j)
              (hσ j) (htr j)).trans ?_
            exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hDjD j)) 2)
              (hdiag j) (norm_nonneg _) (by positivity)
          calc ‖R j‖ ^ 2 * |‖chainState (Aj j)‖ ^ 2 - 1|
              ≤ 1 * ((D : ℝ) ^ 2 * δ) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = (D : ℝ) ^ 2 * δ := one_mul _
        · rw [norm_mul, norm_mul, norm_star]
          have h1 : ‖R j‖ * ‖R k‖ ≤ 1 :=
            (mul_le_mul (hR j) (hR k) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          have h2 : ‖⟪chainState (Aj j), chainState (Aj k)⟫_ℂ‖ ≤ (D : ℝ) ^ 2 * δ := by
            refine (norm_inner_chainState_le_mixedMapLM (Aj j) (Aj k)).trans ?_
            have hdim : (Dj k : ℝ) * (Dj j : ℝ) ≤ (D : ℝ) ^ 2 := by
              calc (Dj k : ℝ) * (Dj j : ℝ) ≤ (D : ℝ) * (D : ℝ) := by
                    gcongr
                    · exact hDjD k
                    · exact hDjD j
                _ = (D : ℝ) ^ 2 := by ring
            exact mul_le_mul hdim (hoff j k hjk) (ContinuousLinearMap.opNorm_nonneg _)
              (by positivity)
          calc ‖R j‖ * ‖R k‖ * ‖⟪chainState (Aj j), chainState (Aj k)⟫_ℂ‖
              ≤ 1 * ((D : ℝ) ^ 2 * δ) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
            _ = (D : ℝ) ^ 2 * δ := one_mul _
    _ = (b : ℝ) ^ 2 * ((D : ℝ) ^ 2 * δ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (D : ℝ) ^ 2 * ((D : ℝ) ^ 2 * δ) := by gcongr
    _ = (D : ℝ) ^ 4 * δ := by ring

/-- Every sufficiently long chain in `IsInhomogeneousLongRangeSectorMixing` is automatically
nonzero: once `D ^ 4 * K * exp(-r N) ≤ c₀ / 2`, the squared norm is at least `c₀ / 2 > 0`. -/
theorem chainState_ne_zero_of_isInhomogeneousLongRangeSectorMixing {d D N : ℕ} [NeZero N]
    {A : MPSChainTensor (Fin d) (Fin D) N} {K r c₀ : ℝ}
    (hK : 0 < K) (hc₀ : 0 < c₀)
    (hmix : IsInhomogeneousLongRangeSectorMixing A K r c₀)
    (hsmall : (D : ℝ) ^ 4 * (K * Real.exp (-(r * N))) ≤ c₀ / 2) :
    chainState A ≠ 0 := by
  obtain ⟨b, Dj, Aj, ι, μ, σ, rfl, hι, hdisj, hμ, hc₀_le, hσ, htr, hdiag, hoff⟩ := hmix
  have hDj : ∀ j, 0 < Dj j := fun j => by
    have := Matrix.neZero_of_trace_eq_one (htr j 0)
    exact Nat.pos_of_ne_zero (NeZero.ne (Dj j))
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hinter : ∀ j, (Aj j).interval 0 N (by omega) = Aj j := fun j => by
    funext i; simp [MPSChainTensor.interval]
  have hwhole := abs_norm_chainState_sq_sub_sum_weight_le Aj hι hdisj hDj μ hμ
    (fun j => σ j 0) (fun j => hσ j 0) (fun j => htr j 0)
    (show 0 ≤ K * Real.exp (-(r * N)) by positivity)
    (fun j => by
      have h0 := hdiag j 0 N (by omega) hNpos
      rw [hinter j] at h0
      exact h0)
    (fun j k hjk => by
      have h0 := hoff k j hjk.symm 0 N (by omega) hNpos
      rw [hinter j, hinter k] at h0
      exact h0)
  intro hz
  rw [hz, norm_zero, zero_pow two_ne_zero, zero_sub, abs_neg,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hwhole
  linarith only [hc₀, hsmall, hc₀_le, hwhole]

/-- For embeddings with disjoint ranges and density matrices `σ j`, the fixed-point pair vectors of
the embedded `σ j` are orthonormal. -/
private theorem sum_star_fixedPointPair_embeddedBlockState {D b : ℕ} {Dj : Fin b → ℕ}
    {ι : (j : Fin b) → Fin (Dj j) → Fin D} (hι : ∀ j, Function.Injective (ι j))
    (hdisj : ∀ j j', j ≠ j' → ∀ a a', ι j a ≠ ι j' a')
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ} (hσ : ∀ j, (σ j).PosSemidef)
    (htr : ∀ j, (σ j).trace = 1) :
    ∀ j j', ∑ p, star (fixedPointPair (embeddedBlockState (ι j) (σ j)) p) *
      fixedPointPair (embeddedBlockState (ι j') (σ j')) p = if j = j' then 1 else 0 := by
  intro j j'
  by_cases hjj' : j = j'
  · subst hjj'
    simp only [↓reduceIte]
    have hpsd : (embeddedBlockState (ι j) (σ j)).PosSemidef :=
      (hσ j).mul_mul_conjTranspose_same (coordEmbedding (ι j))
    rw [fixedPointPair_norm_sq hpsd, trace_embeddedBlockState (hι j), htr j]
  · simp only [hjj', ↓reduceIte]
    refine Finset.sum_eq_zero fun p _ => ?_
    have heq1 : fixedPointPair (embeddedBlockState (ι j) (σ j)) =
        embedPair (ι j) (fixedPointPair (σ j)) :=
      (embedPair_fixedPointPair (hι j) (hσ j)).symm
    have heq2 : fixedPointPair (embeddedBlockState (ι j') (σ j')) =
        embedPair (ι j') (fixedPointPair (σ j')) :=
      (embedPair_fixedPointPair (hι j') (hσ j')).symm
    rw [heq1, heq2]
    by_cases hp : p.1 ∈ Set.range (ι j)
    · obtain ⟨a, ha⟩ := hp
      have hp' : p.1 ∉ Set.range (ι j') := by
        rintro ⟨a', ha'⟩
        exact hdisj j j' hjj' a a' (ha.trans ha'.symm)
      rw [embedPair_eq_zero _ (Or.inl hp'), mul_zero]
    · rw [embedPair_eq_zero _ (Or.inl hp), star_zero, zero_mul]

/-- The moduli `‖R j‖` divided by the square root of `S = ∑ j, ‖R j‖ ^ 2` have squared sum one. -/
private theorem sum_star_normalized_mul_self {b : ℕ} (R : Fin b → ℂ) {S : ℝ}
    (hS : ∑ j, ‖R j‖ ^ 2 = S) (hS_pos : 0 < S) :
    ∑ j, star ((‖R j‖ / Real.sqrt S : ℝ) : ℂ) * ((‖R j‖ / Real.sqrt S : ℝ) : ℂ) = 1 := by
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS_pos.le
  calc _ = ∑ j, (((‖R j‖ ^ 2 / S : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Complex.star_def, Complex.conj_ofReal]
        norm_cast
        rw [div_mul_div_comm, ← sq, ← sq, hsq]
    _ = (((∑ j, ‖R j‖ ^ 2) / S : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sum, ← Finset.sum_div]
    _ = 1 := by
        rw [hS, div_self hS_pos.ne', Complex.ofReal_one]

/-- For weights `r j` with `S = ∑ r j ^ 2 > 0`, the overlap of the normalized combination
`∑ (r j / √S) • p j` with `v`, divided by `√S`, differs from one by the weighted sum of the
deviations `⟪p j, v⟫ - r j`. -/
private theorem inner_normalized_sum_div_sub_one {b : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (r : Fin b → ℝ) (p : Fin b → E) (v : E) (hS : 0 < ∑ j, r j ^ 2) :
    ⟪∑ j, ((r j / Real.sqrt (∑ j, r j ^ 2) : ℝ) : ℂ) • p j, v⟫_ℂ /
        (Real.sqrt (∑ j, r j ^ 2) : ℂ) - 1 =
      ∑ j, ((r j / ∑ j, r j ^ 2 : ℝ) : ℂ) * (⟪p j, v⟫_ℂ - (r j : ℂ)) := by
  generalize hSdef : ∑ j, r j ^ 2 = S at hS ⊢
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS.le
  have hsum_one : ∑ j, ((r j / S : ℝ) : ℂ) * (r j : ℂ) = 1 := by
    rw [← Complex.ofReal_one, ← div_self hS.ne']
    nth_rewrite 2 [← hSdef]
    rw [Finset.sum_div, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_mul]
    congr 1
    ring
  rw [sum_inner, Finset.sum_div, ← hsum_one, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, Complex.conj_ofReal, mul_sub, mul_div_right_comm, ← Complex.ofReal_div,
    div_div, ← sq, hsq]

/-- **Uniform coherent-pair approximation rate for the intrinsic multi-sector class.**
Given ambient bond dimension `D` and total-weight lower bound `c₀ > 0`, there is a constant
`C > 0` depending only on `D` and `c₀` such that every nonzero chain `A` in
`IsInhomogeneousLongRangeSectorMixing A K r c₀` satisfies `IsCoherentPairApproximable` on
every partition with minimum block length `q` at error `C √K N exp(-(r / 2) q)`.
The sector count `b` may vary with `N` and is bounded automatically by `D`. -/
theorem exists_isCoherentPairApproximable_of_isInhomogeneousLongRangeSectorMixing
    (D : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d N M : ℕ} [NeZero N] [NeZero M]
      (A : MPSChainTensor (Fin d) (Fin D) N) (ℓ : Fin M → ℕ) (hN : ∑ m, ℓ m = N)
      {K r : ℝ}, 0 < K → 0 < r → ∀ {q : ℕ}, 0 < q → (∀ m, q ≤ ℓ m) →
      chainState A ≠ 0 →
      IsInhomogeneousLongRangeSectorMixing A K r c₀ →
      ∃ b : ℕ, IsCoherentPairApproximable b A hN
        (C * Real.sqrt K * ((N : ℝ) ^ 1 * Real.exp (-((r / 2) * q)))) := by
  obtain ⟨C₁, hC₁, hover⟩ := exists_norm_sector_overlap_sub_weight_le D
  let C : ℝ := ((D : ℝ) / c₀) * C₁ * Real.exp C₁ + (D : ℝ) ^ 4 / c₀ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun {d N M} _ _ A ℓ hN {K r} hK hr {q} hq hℓq hAne hmix => ?_⟩
  obtain ⟨b, Dj, Aj, ι, μ, σ, rfl, hι, hdisj, hμ, hc₀_le, hσ, htr, hdiag, hoff⟩ := hmix
  have hDj : ∀ j, 0 < Dj j := fun j => by
    have := Matrix.neZero_of_trace_eq_one (htr j 0)
    exact Nat.pos_of_ne_zero (NeZero.ne (Dj j))
  have hℓpos : ∀ m, 0 < ℓ m := fun m => hq.trans_le (hℓq m)
  have hbD : b ≤ D := card_sector_le_ambient hdisj hDj
  let R : Fin b → ℂ := fun j => ∏ i, μ j i
  have hR : ∀ j, ‖R j‖ ≤ 1 := fun j => by
    dsimp [R]
    rw [norm_prod]
    exact prod_le_one_of_mem _ (fun i _ => norm_nonneg _) (fun i _ => hμ j i)
  let S : ℝ := ∑ j, ‖R j‖ ^ 2
  have hS_pos : 0 < S := hc₀.trans_le hc₀_le
  let σBlock : (j : Fin b) → Fin M → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ := fun j m =>
    σ j (blockSite hN m ⟨0, hℓpos m⟩)
  let ω : Fin b → Fin M → Fin D × Fin D → ℂ := fun j m =>
    fixedPointPair (embeddedBlockState (ι j) (σBlock j (finRotate M m)))
  let α : Fin b → ℂ := fun j => ((‖R j‖ / Real.sqrt S : ℝ) : ℂ)
  have hω : ∀ m j j', ∑ p, star (ω j m p) * ω j' m p = if j = j' then 1 else 0 :=
    fun _ => sum_star_fixedPointPair_embeddedBlockState hι hdisj (fun j => hσ j _) fun j => htr j _
  have hα : ∑ j, star (α j) * α j = 1 := sum_star_normalized_mul_self R rfl hS_pos
  refine ⟨b, hAne, ω, hω, α, hα, ?_⟩
  let δ : ℝ := K * Real.exp (-(r * q))
  have hδ : 0 ≤ δ := by positivity
  have hsqrtδ : Real.sqrt δ = Real.sqrt K * Real.exp (-((r / 2) * q)) := by
    dsimp [δ]
    rw [Real.sqrt_mul hK.le]
    congr 1
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2
    rw [← Real.exp_add]
    congr 1
    ring
  have hle_δ {n : ℕ} (hn : q ≤ n) : K * Real.exp (-(r * n)) ≤ δ :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hr.le))) hK.le
  clear_value δ
  have hMN : M ≤ N := by
    calc M = ∑ _ : Fin M, 1 := by simp
      _ ≤ ∑ m, ℓ m := Finset.sum_le_sum fun m _ => hℓpos m
      _ = N := hN
  have hstep : C * (M * Real.sqrt δ) ≤
      C * Real.sqrt K * ((N : ℝ) ^ 1 * Real.exp (-((r / 2) * q))) := by
    rw [hsqrtδ, pow_one]
    calc C * (M * (Real.sqrt K * Real.exp (-((r / 2) * q))))
        = C * Real.sqrt K * (M * Real.exp (-((r / 2) * q))) := by ring
      _ ≤ C * Real.sqrt K * (N * Real.exp (-((r / 2) * q))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hMN)
            (Real.exp_pos _).le) (mul_nonneg hC.le (Real.sqrt_nonneg K))
  refine le_trans ?_ hstep
  let Ω := ∑ j, α j • pairFamilyVector (ω j)
  let v := chainPosState (inhomogeneousBlockSum Aj ι μ) hN
  change 1 - ‖⟪Ω, (‖v‖ : ℂ)⁻¹ • v⟫_ℂ‖ ≤ C * (M * Real.sqrt δ)
  rcases le_or_gt (M * Real.sqrt δ) 1 with hy | hy
  · have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
    have hs1 : Real.sqrt δ ≤ 1 := by nlinarith only [hy, hM1]
    have hδs : δ ≤ Real.sqrt δ := by nlinarith only [hs1, Real.sq_sqrt hδ, Real.sqrt_nonneg δ]
    have hqN : q ≤ N := (hℓq 0).trans (by
      rw [← hN]
      exact Finset.single_le_sum (fun m _ => Nat.zero_le (ℓ m)) (Finset.mem_univ 0))
    have hbound : ∀ m : Fin M, blockOffset ℓ m.val + ℓ m ≤ N := fun m => by
      have h1 := blockOffset_succ ℓ m
      have h2 := blockOffset_mono ℓ (show m.val + 1 ≤ M from m.isLt)
      rw [blockOffset_of_le ℓ le_rfl, hN] at h2
      omega
    have hblock_interval : ∀ j (m : Fin M),
        chainBlockTensor (Aj j) hN m =
          MPSChainTensor.eval ((Aj j).interval (blockOffset ℓ m.val) (ℓ m) (hbound m)) :=
      fun _ _ => rfl
    have hdiag_b : ∀ j m,
        ‖transferMatrix (Kraus.mapLM (chainBlockTensor (Aj j) hN m)) -
          transferMatrix (Kraus.mapLM (fixedPointTensor (σBlock j m)))‖ ≤ δ := fun j m => by
      rw [hblock_interval j m]
      have hstart : (⟨blockOffset ℓ m.val, by
          have := blockOffset_add_lt hN m ⟨0, hℓpos m⟩; omega⟩ : Fin N) =
          blockSite hN m ⟨0, hℓpos m⟩ :=
        Fin.ext (by simp [blockSite_val])
      have h0 := hdiag j (blockOffset ℓ m.val) (ℓ m) (hbound m) (hℓpos m)
      rw [hstart] at h0
      exact h0.trans (hle_δ (hℓq m))
    have hoff_b : ∀ j k, j ≠ k → ∀ m,
        ‖LinearMap.toContinuousLinearMap
          (Kraus.mixedMapLM (chainBlockTensor (Aj k) hN m)
            (chainBlockTensor (Aj j) hN m))‖ ≤ δ := fun j k hjk m => by
      rw [hblock_interval k m, hblock_interval j m]
      exact (hoff k j hjk.symm (blockOffset ℓ m.val) (ℓ m) (hbound m) (hℓpos m)).trans
        (hle_δ (hℓq m))
    have hsect : ∀ j : Fin b,
        ‖⟪pairFamilyVector (ω j), v⟫_ℂ - (‖R j‖ : ℂ)‖ ≤
          C₁ * (M * Real.sqrt δ) * Real.exp C₁ := fun j => by
      have h0 := hover Aj ι μ σBlock ℓ hN hℓpos hι hdisj hμ
        (fun k m => hσ k _) (fun k m => htr k _) hδ hdiag_b hoff_b j
      refine h0.trans ?_
      gcongr
      exact mul_le_of_le_one_right hC₁.le hy
    have hinner_diff :
        ⟪Ω, v⟫_ℂ / (Real.sqrt S : ℂ) - 1 =
          ∑ j, ((‖R j‖ / S : ℝ) : ℂ) * (⟪pairFamilyVector (ω j), v⟫_ℂ - (‖R j‖ : ℂ)) :=
      inner_normalized_sum_div_sub_one (fun j => ‖R j‖) (fun j => pairFamilyVector (ω j)) v hS_pos
    have hS_err : ‖⟪Ω, v⟫_ℂ / (Real.sqrt S : ℂ) - 1‖ ≤
        ((D : ℝ) / c₀) * C₁ * Real.exp C₁ * (M * Real.sqrt δ) := by
      rw [hinner_diff]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j, ‖((‖R j‖ / S : ℝ) : ℂ) * (⟪pairFamilyVector (ω j), v⟫_ℂ - (‖R j‖ : ℂ))‖
          ≤ ∑ _j : Fin b, (1 / c₀) * (C₁ * (M * Real.sqrt δ) * Real.exp C₁) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg (norm_nonneg _) hS_pos.le)]
            have hfrac : ‖R j‖ / S ≤ 1 / c₀ :=
              div_le_div₀ zero_le_one (hR j) hc₀ hc₀_le
            exact mul_le_mul hfrac (hsect j) (norm_nonneg _) (by positivity)
        _ = (b : ℝ) * ((1 / c₀) * (C₁ * (M * Real.sqrt δ) * Real.exp C₁)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (D : ℝ) * ((1 / c₀) * (C₁ * (M * Real.sqrt δ) * Real.exp C₁)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbD) (by positivity)
        _ = ((D : ℝ) / c₀) * C₁ * Real.exp C₁ * (M * Real.sqrt δ) := by ring
    have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hinter : ∀ j, (Aj j).interval 0 N (by omega) = Aj j := fun j => by
      funext i; simp [MPSChainTensor.interval]
    have hwhole_δ : K * Real.exp (-(r * N)) ≤ δ := hle_δ hqN
    have hwhole := abs_norm_chainState_sq_sub_sum_weight_le Aj hι hdisj hDj μ hμ
      (fun j => σ j 0) (fun j => hσ j 0) (fun j => htr j 0) hδ
      (fun j => by
        have h0 := hdiag j 0 N (by omega) hNpos
        rw [hinter j] at h0
        exact h0.trans hwhole_δ)
      (fun j k hjk => by
        have h0 := hoff k j hjk.symm 0 N (by omega) hNpos
        rw [hinter j, hinter k] at h0
        exact h0.trans hwhole_δ)
    have ht_err : |(‖v‖ / Real.sqrt S) ^ 2 - 1| ≤ ((D : ℝ) ^ 4 / c₀) * (M * Real.sqrt δ) := by
      have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS_pos.le
      have hv : ‖v‖ = ‖chainState (inhomogeneousBlockSum Aj ι μ)‖ :=
        (norm_chainState_eq _ hN).symm
      rw [div_pow, hsq, hv, show ‖chainState (inhomogeneousBlockSum Aj ι μ)‖ ^ 2 / S - 1 =
          (‖chainState (inhomogeneousBlockSum Aj ι μ)‖ ^ 2 - S) / S by field_simp,
        abs_div, abs_of_pos hS_pos]
      calc |‖chainState (inhomogeneousBlockSum Aj ι μ)‖ ^ 2 - S| / S
          ≤ ((D : ℝ) ^ 4 * δ) / c₀ := div_le_div₀ (by positivity) hwhole hc₀ hc₀_le
        _ = ((D : ℝ) ^ 4 / c₀) * δ := by ring
        _ ≤ ((D : ℝ) ^ 4 / c₀) * (M * Real.sqrt δ) :=
            mul_le_mul_of_nonneg_left
              (hδs.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hM1)) (by positivity)
    have hcomb := one_sub_norm_div_le_of_norm_sub_le
      (div_nonneg (norm_nonneg v) (Real.sqrt_nonneg S)) hS_err ht_err
    have hratio : ‖⟪Ω, v⟫_ℂ / (Real.sqrt S : ℂ)‖ / (‖v‖ / Real.sqrt S) =
        ‖⟪Ω, (‖v‖ : ℂ)⁻¹ • v⟫_ℂ‖ := by
      rw [inner_smul_right, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hS_pos),
        div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hS_pos).ne', div_eq_inv_mul]
    rw [hratio] at hcomb
    refine hcomb.trans ?_
    have hnn : 0 ≤ M * Real.sqrt δ := by positivity
    dsimp [C]
    linarith only [hnn]
  · have htriv : 1 - ‖⟪Ω, (‖v‖ : ℂ)⁻¹ • v⟫_ℂ‖ ≤ 1 := by
      linarith only [norm_nonneg ⟪Ω, (‖v‖ : ℂ)⁻¹ • v⟫_ℂ]
    have hC1 : 1 ≤ C := le_add_of_nonneg_left (by positivity)
    exact htriv.trans (one_le_mul_of_one_le_of_one_le hC1 hy.le)

/-- Uniform coherent-pair approximation rate on remainder-absorbing partitions `q ≤ ℓ_m ≤ 2q`
for every nonzero chain sequence in `IsInhomogeneousLongRangeSectorMixing`. This directly
supplies the `hrate` hypothesis of both `InhomogeneousLongRangeRate` and
`InhomogeneousLongRangeTree`. -/
theorem exists_uniform_coherentPair_rate_of_isInhomogeneousLongRangeSectorMixing
    (d D : ℕ) (A : ∀ N, MPSChainTensor (Fin d) (Fin D) N)
    {K r c₀ : ℝ} (hK : 0 < K) (hr : 0 < r) (hc₀ : 0 < c₀)
    (hne : ∀ (N : ℕ) [NeZero N], chainState (A N) ≠ 0)
    (hmix : ∀ (N : ℕ) [NeZero N], IsInhomogeneousLongRangeSectorMixing (A N) K r c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (q : ℕ), 0 < q → q ≤ N →
      ∃ (M : ℕ) (_ : 0 < M) (ℓ : Fin M → ℕ) (hN : ∑ j, ℓ j = N),
        (∀ j, q ≤ ℓ j) ∧ (∀ j, ℓ j ≤ 2 * q) ∧
        ∃ b : ℕ, IsCoherentPairApproximable b (A N) hN
          (C * ((N : ℝ) ^ 1 * Real.exp (-((r / 2) * q)))) := by
  obtain ⟨Cp, hCp, happ⟩ :=
    exists_isCoherentPairApproximable_of_isInhomogeneousLongRangeSectorMixing D hc₀
  refine ⟨Cp * Real.sqrt K, by positivity, fun N _ q hq hqN => ?_⟩
  obtain ⟨m, ℓ, _, hsum, hℓq, hℓ2q⟩ := exists_remainderBlocks hq hqN
  exact ⟨m + 1, Nat.succ_pos m, ℓ, hsum, hℓq, hℓ2q,
    happ (A N) ℓ hsum hK hr hq hℓq (hne N) (hmix N)⟩

end IntrinsicClass

/-! ### Preparation depth corollaries (one-round `O(log(N / ε))` and tree `O(log log(N / ε))`) -/

section PreparationCorollaries

/-- **One-round `O(1 + log(N / ε))` preparation for the intrinsic inhomogeneous long-range
class** (all `N ≥ 1`, given nonvanishing chain states). Discharges the uniform-rate hypothesis
of `exists_inhomogeneousLongRange_depth_le_log_of_uniform_rate_varying_labels`. -/
theorem exists_inhomogeneousLongRange_depth_le_log_of_sectorMixing
    (d D : ℕ) (hd : 2 ≤ d) (hD : 0 < D) (A : ∀ N, MPSChainTensor (Fin d) (Fin D) N)
    {K r c₀ : ℝ} (hK : 0 < K) (hr : 0 < r) (hc₀ : 0 < c₀)
    (hne : ∀ (N : ℕ) [NeZero N], chainState (A N) ≠ 0)
    (hmix : ∀ (N : ℕ) [NeZero N], IsInhomogeneousLongRangeSectorMixing (A N) K r c₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧
        (T : ℝ) ≤ C * (1 + Real.log (N / ε)) ∧
        (∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ v : Fin N → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
            (fun s => ψ s)) ∧
        1 - ‖⟪ψ, (‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N)⟫_ℂ‖ ≤ ε := by
  obtain ⟨Cp, hCp, hrate⟩ :=
    exists_uniform_coherentPair_rate_of_isInhomogeneousLongRangeSectorMixing
      d D A hK hr hc₀ hne hmix
  exact exists_inhomogeneousLongRange_depth_le_log_of_uniform_rate_varying_labels
    d D hd hD A Cp (r / 2) 1 hCp (by positivity) hrate

/-- **Double-logarithmic `O(log(log(N / ε) + 1))` measurement-tree preparation for the
intrinsic inhomogeneous long-range class** (all `N ≥ 1`, given nonvanishing chain states).
Discharges the uniform-rate hypothesis of
`exists_inhomogeneousLongRange_depth_le_log_log_of_uniform_rate_varying_labels`. -/
theorem exists_inhomogeneousLongRange_depth_le_log_log_of_sectorMixing
    (d D : ℕ) (hd : 2 ≤ d) (hD : 0 < D) (A : ∀ N, MPSChainTensor (Fin d) (Fin D) N)
    {K r c₀ : ℝ} (hK : 0 < K) (hr : 0 < r) (hc₀ : 0 < c₀)
    (hne : ∀ (N : ℕ) [NeZero N], chainState (A N) ≠ 0)
    (hmix : ∀ (N : ℕ) [NeZero N], IsInhomogeneousLongRangeSectorMixing (A N) K r c₀) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (N : ℕ) [NeZero N] (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧
        (T : ℝ) ≤ c * Real.log (Real.log (N / ε) + 1) ∧
        (∃ v : Fin N → Fin d → ℂ,
          IsMeasurementConversion (Geometry.ring N) T
            (fun σ ↦ ∏ i, v i (σ i)) (fun s => ψ s)) ∧
        1 - ‖⟪ψ, (‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N)⟫_ℂ‖ ≤ ε := by
  obtain ⟨Cp, hCp, hrate⟩ :=
    exists_uniform_coherentPair_rate_of_isInhomogeneousLongRangeSectorMixing
      d D A hK hr hc₀ hne hmix
  exact exists_inhomogeneousLongRange_depth_le_log_log_of_uniform_rate_varying_labels
    d D hd hD A Cp (r / 2) 1 hCp (by positivity) hrate

/-- Trivial one-sector product chain `|0^N⟩` used to pad short rings `N < N₀` in eventual
corollaries. -/
private def trivialProductChain (d D : ℕ) (hd : 0 < d) (hD : 0 < D) (N : ℕ) :
    MPSChainTensor (Fin d) (Fin D) N :=
  inhomogeneousBlockSum (b := 1) (Dj := fun _ => 1)
    (fun _ _ a => if a = ⟨0, hd⟩ then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0)
    (fun _ _ => ⟨0, hD⟩) (fun _ _ => 1)

private theorem trivialProductChain_chainState_ne_zero (d D N : ℕ) [NeZero N]
    (hd : 0 < d) (hD : 0 < D) :
    chainState (trivialProductChain d D hd hD N) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun v : MPVSpace (Fin d) N => v (fun _ => ⟨0, hd⟩)) h0
  simp only [WithLp.ofLp_zero, Pi.zero_apply] at h1
  rw [trivialProductChain, chainState_inhomogeneousBlockSum (fun _ _ _ _ => Subsingleton.elim _ _)
    (fun j j' h => absurd (Subsingleton.elim j j') h) _ _ (NeZero.ne N)] at h1
  simp only [Fin.sum_univ_one, Finset.prod_const_one, one_smul, chainState_apply,
    MPSChainTensor.coeff_eq, MPSChainTensor.eval_eq_prod_ofFn, ↓reduceIte,
    List.ofFn_const, List.prod_replicate, one_pow, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_one, one_ne_zero] at h1

private theorem isInhomogeneousLongRangeSectorMixing_trivialProductChain
    (d D N : ℕ) (hd : 0 < d) (hD : 0 < D) {K r c₀ : ℝ} (hK : 0 < K) (hc₀1 : c₀ ≤ 1) :
    IsInhomogeneousLongRangeSectorMixing (trivialProductChain d D hd hD N) K r c₀ := by
  let B : MPSChainTensor (Fin d) (Fin 1) N :=
    fun _ x => if x = ⟨0, hd⟩ then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0
  refine ⟨1, fun _ => 1, fun _ => B, fun _ _ => ⟨0, hD⟩, fun _ _ => 1, fun _ _ => 1, rfl,
    fun _ _ _ _ => Subsingleton.elim _ _,
    fun j j' h => absurd (Subsingleton.elim j j') h,
    fun _ _ => by simp only [norm_one, Std.le_refl],
    by simpa using hc₀1,
    fun _ _ => Matrix.PosSemidef.one,
    fun _ _ => by simp only [trace_one, Fintype.card_unique,
      Nat.cast_one], ?_, fun j j' h => absurd (Subsingleton.elim j j') h⟩
  intro _ a n h _
  have heq : Kraus.mapLM (MPSChainTensor.eval (B.interval a n h)) =
      Kraus.mapLM (fixedPointTensor (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    ext X : 1
    rw [Kraus.transferMap_apply, transferMap_fixedPointTensor_apply Matrix.PosSemidef.one]
    have hprod : ∀ σ : Fin n → Fin d,
        MPSChainTensor.eval (B.interval a n h) σ =
          if σ = fun _ => ⟨0, hd⟩ then 1 else 0 := fun σ => by
      rw [MPSChainTensor.eval_eq_prod_ofFn]
      by_cases hσ : σ = fun _ => ⟨0, hd⟩
      · subst hσ
        simp [MPSChainTensor.interval, B]
      · obtain ⟨i, hi⟩ : ∃ i, σ i ≠ ⟨0, hd⟩ := by
          by_contra hall
          push Not at hall
          exact hσ (funext hall)
        rw [ite_eq_right hσ]
        refine List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, ?_⟩)
        simp [MPSChainTensor.interval, B, hi]
    rw [Finset.sum_eq_single (fun _ : Fin n => ⟨0, hd⟩)]
    · simp only [hprod, ↓reduceIte, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
      ext x y
      simp [Subsingleton.elim x 0, Subsingleton.elim y 0, Matrix.trace, Matrix.diag]
    · intro σ _ hσ
      rw [hprod, ite_eq_right hσ, Matrix.zero_mul, Matrix.zero_mul]
    · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
  rw [heq, sub_self, norm_zero]
  positivity

private theorem exists_eventual_cutoff_of_sectorMixing (D : ℕ) {K r c₀ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hc₀ : 0 < c₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (D : ℝ) ^ 4 * (K * Real.exp (-(r * N))) ≤ c₀ / 2 := by
  let L : ℝ := (D : ℝ) ^ 4 * K + 1
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((Real.log L - Real.log (c₀ / 2)) / r)
  refine ⟨N₀, fun N hN => ?_⟩
  have hsmall : L * Real.exp (-(r * N)) ≤ c₀ / 2 :=
    mul_exp_neg_mul_le_of_div_log_le hL hr (by positivity)
      (hN₀.trans (Nat.cast_le.mpr hN))
  calc (D : ℝ) ^ 4 * (K * Real.exp (-(r * N)))
      = ((D : ℝ) ^ 4 * K) * Real.exp (-(r * N)) := by ring
    _ ≤ L * Real.exp (-(r * N)) := by
        dsimp [L]; linarith only [Real.exp_pos (-(r * N))]
    _ ≤ c₀ / 2 := hsmall

/-- **Eventual one-round `O(1 + log(N / ε))` preparation with no short-ring nonvanishing
assumption.** Whole-ring multi-sector mixing automatically forces `chainState (A N) ≠ 0`
above an explicit cutoff `N₀`. -/
theorem exists_inhomogeneousLongRange_depth_le_log_eventually_of_sectorMixing
    (d D : ℕ) (hd : 2 ≤ d) (hD : 0 < D) (A : ∀ N, MPSChainTensor (Fin d) (Fin D) N)
    {K r c₀ : ℝ} (hK : 0 < K) (hr : 0 < r) (hc₀ : 0 < c₀)
    (hmix : ∀ (N : ℕ) [NeZero N], IsInhomogeneousLongRangeSectorMixing (A N) K r c₀) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (ε : ℝ), N₀ ≤ N → 0 < ε → ε ≤ 1 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧
        (T : ℝ) ≤ C * (1 + Real.log (N / ε)) ∧
        (∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ v : Fin N → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
            (fun s => ψ s)) ∧
        1 - ‖⟪ψ, (‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N)⟫_ℂ‖ ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := exists_eventual_cutoff_of_sectorMixing D hK hr hc₀
  let A' : ∀ N, MPSChainTensor (Fin d) (Fin D) N := fun N =>
    if N < N₀ then trivialProductChain d D (by omega) hD N else A N
  let c₀' : ℝ := min c₀ 1
  have hc₀' : 0 < c₀' := lt_min hc₀ zero_lt_one
  have hne' : ∀ (N : ℕ) [NeZero N], chainState (A' N) ≠ 0 := fun N _ => by
    dsimp [A']
    split_ifs with hlt
    · exact trivialProductChain_chainState_ne_zero d D N (by omega) hD
    · exact chainState_ne_zero_of_isInhomogeneousLongRangeSectorMixing
        hK hc₀ (hmix N) (hN₀ N (not_lt.mp hlt))
  have hmix' : ∀ (N : ℕ) [NeZero N], IsInhomogeneousLongRangeSectorMixing (A' N) K r c₀' :=
    fun N _ => by
      dsimp [A']
      split_ifs with hlt
      · exact isInhomogeneousLongRangeSectorMixing_trivialProductChain d D N (by omega) hD
          hK (min_le_right c₀ 1)
      · obtain ⟨b, Dj, Aj, ι, μ, σ, hA, hι, hdisj, hμ, hc, hσ, htr, hdiag, hoff⟩ := hmix N
        exact ⟨b, Dj, Aj, ι, μ, σ, hA, hι, hdisj, hμ, (min_le_left c₀ 1).trans hc, hσ, htr,
          hdiag, hoff⟩
  obtain ⟨C, hC, hprep⟩ := exists_inhomogeneousLongRange_depth_le_log_of_sectorMixing
    d D hd hD A' hK hr hc₀' hne' hmix'
  refine ⟨N₀, C, hC, fun N _ ε hcut hε hε1 => ?_⟩
  have hA' : A' N = A N := ite_eq_right (not_lt.mpr hcut)
  simpa only [hA'] using hprep N ε hε hε1

/-- **Eventual double-logarithmic `O(log(log(N / ε) + 1))` measurement-tree preparation with
no short-ring nonvanishing assumption.** Whole-ring multi-sector mixing automatically forces
`chainState (A N) ≠ 0` above an explicit cutoff `N₀`. -/
theorem exists_inhomogeneousLongRange_depth_le_log_log_eventually_of_sectorMixing
    (d D : ℕ) (hd : 2 ≤ d) (hD : 0 < D) (A : ∀ N, MPSChainTensor (Fin d) (Fin D) N)
    {K r c₀ : ℝ} (hK : 0 < K) (hr : 0 < r) (hc₀ : 0 < c₀)
    (hmix : ∀ (N : ℕ) [NeZero N], IsInhomogeneousLongRangeSectorMixing (A N) K r c₀) :
    ∃ N₀ : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ (N : ℕ) [NeZero N] (ε : ℝ), N₀ ≤ N → 0 < ε → ε ≤ 1 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧
        (T : ℝ) ≤ c * Real.log (Real.log (N / ε) + 1) ∧
        (∃ v : Fin N → Fin d → ℂ,
          IsMeasurementConversion (Geometry.ring N) T
            (fun σ ↦ ∏ i, v i (σ i)) (fun s => ψ s)) ∧
        1 - ‖⟪ψ, (‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N)⟫_ℂ‖ ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := exists_eventual_cutoff_of_sectorMixing D hK hr hc₀
  let A' : ∀ N, MPSChainTensor (Fin d) (Fin D) N := fun N =>
    if N < N₀ then trivialProductChain d D (by omega) hD N else A N
  let c₀' : ℝ := min c₀ 1
  have hc₀' : 0 < c₀' := lt_min hc₀ zero_lt_one
  have hne' : ∀ (N : ℕ) [NeZero N], chainState (A' N) ≠ 0 := fun N _ => by
    dsimp [A']
    split_ifs with hlt
    · exact trivialProductChain_chainState_ne_zero d D N (by omega) hD
    · exact chainState_ne_zero_of_isInhomogeneousLongRangeSectorMixing
        hK hc₀ (hmix N) (hN₀ N (not_lt.mp hlt))
  have hmix' : ∀ (N : ℕ) [NeZero N], IsInhomogeneousLongRangeSectorMixing (A' N) K r c₀' :=
    fun N _ => by
      dsimp [A']
      split_ifs with hlt
      · exact isInhomogeneousLongRangeSectorMixing_trivialProductChain d D N (by omega) hD
          hK (min_le_right c₀ 1)
      · obtain ⟨b, Dj, Aj, ι, μ, σ, hA, hι, hdisj, hμ, hc, hσ, htr, hdiag, hoff⟩ := hmix N
        exact ⟨b, Dj, Aj, ι, μ, σ, hA, hι, hdisj, hμ, (min_le_left c₀ 1).trans hc, hσ, htr,
          hdiag, hoff⟩
  obtain ⟨c, hc, hprep⟩ := exists_inhomogeneousLongRange_depth_le_log_log_of_sectorMixing
    d D hd hD A' hK hr hc₀' hne' hmix'
  refine ⟨N₀, c, hc, fun N _ ε hcut hε hε1 => ?_⟩
  have hA' : A' N = A N := ite_eq_right (not_lt.mpr hcut)
  simpa only [hA'] using hprep N ε hε hε1

end PreparationCorollaries

end MPSPreparation
