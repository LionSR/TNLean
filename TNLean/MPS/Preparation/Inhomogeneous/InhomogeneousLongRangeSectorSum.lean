/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Channel.Choi.OperatorNormFrobenius
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.Preparation.BlockSum.OverlappingBlockError
import TNLean.MPS.Preparation.Inhomogeneous.VaryingReferenceOverlap
import TNLean.MPS.Tensor.Chain.Interval

/-!
# Site-dependent multi-sector direct sums and ordered overlap estimates

This module supplies the algebraic and analytic building blocks for the intrinsic
inhomogeneous long-range class in `InhomogeneousLongRangeClass`:
* explicit ambient-dimension-uniform rectangular `L²` operator-norm bounds relating physical
  Gram matrices and chain overlaps to transfer and mixed transfer maps;
* `MPSPreparation.inhomogeneousBlockSum` — the site-dependent direct sum of `b` sector chains
  with site-dependent complex weights `μ j k`, along with its evaluation, physical matrix,
  Gram matrix, and periodic state decompositions;
* a global square-root positive-part Hölder estimate (`D^3 √δ`) requiring neither strict
  positivity of the sector references nor lower bounds on individual sector weights;
* ordered mixed-transfer telescoping for each sector against its varying embedded fixed-point
  reference, with constant depending only on the ambient bond dimension `D`.

## References

* arXiv:2307.01696v2, eq. (19), concluding remark of "Long-range MPS using measurements", and
  Supplemental Material, eqs. (S2)–(S12).
* arXiv:2103.13367, Supplemental Material, eq. (26) and proof of Theorem MPS_classification.
-/

open Matrix MPSTensor QuantumCircuit
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Kronecker
  Matrix.Norms.L2Operator

namespace MPSPreparation

/-! ### Elementary product and rectangular L² operator norm bounds -/

section RectangularNormBounds

/-- A finite product of numbers in `[0, 1]` is at most `1`. -/
theorem prod_le_one_of_mem {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    calc f a * ∏ i ∈ s, f i ≤ 1 * 1 := mul_le_mul ha1 hs1 hs0 zero_le_one
      _ = 1 := one_mul 1

/-- Every rectangular complex matrix unit has `L²` operator norm at most one. -/
theorem l2_opNorm_single_one_rect_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (i : m) (j : n) :
    ‖(Matrix.single i j (1 : ℂ) : Matrix m n ℂ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖(EuclideanSpace.equiv m ℂ).symm (Matrix.single i j 1 *ᵥ x)‖ ≤ 1 * ‖x‖
  rw [Matrix.single_mulVec]
  change ‖EuclideanSpace.single i ((1 : ℂ) * x.ofLp j)‖ ≤ 1 * ‖x‖
  simpa using PiLp.norm_apply_le x j

/-- Every entry of a rectangular complex matrix is bounded in modulus by its `L²` operator
norm. -/
theorem norm_entry_le_l2_opNorm_rect {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (i : m) (j : n) : ‖M i j‖ ≤ ‖M‖ := by
  classical
  have h1 := PiLp.norm_apply_le ((EuclideanSpace.equiv m ℂ).symm
    (M *ᵥ (EuclideanSpace.single j (1 : ℂ)))) i
  have h2 : ‖(EuclideanSpace.equiv m ℂ).symm (M *ᵥ (EuclideanSpace.single j (1 : ℂ)))‖ ≤
      ‖M‖ * ‖(EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ n)‖ := by
    rw [Matrix.l2_opNorm_def]
    exact (Matrix.toEuclideanLin M).toContinuousLinearMap.le_opNorm
      (EuclideanSpace.single j (1 : ℂ))
  have h3 : (M *ᵥ (EuclideanSpace.single j (1 : ℂ))) i = M i j := by
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
  have h4 : ‖(EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ n)‖ = 1 := by simp
  have h5 : ‖M i j‖ ≤ ‖(EuclideanSpace.equiv m ℂ).symm
      (M *ᵥ (EuclideanSpace.single j (1 : ℂ)))‖ := by
    simpa [h3] using h1
  calc ‖M i j‖ ≤ ‖M‖ * ‖(EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ n)‖ := h5.trans h2
    _ = ‖M‖ := by rw [h4, mul_one]

/-- The `L²` operator norm of a rectangular complex matrix is at most the sum of moduli of its
entries. -/
theorem l2_opNorm_le_sum_norm_entry_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) : ‖M‖ ≤ ∑ i, ∑ j, ‖M i j‖ := by
  classical
  refine (Matrix.l2_opNorm_le_sum_norm_entry M).trans ?_
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  calc ‖M i j‖ * ‖(Matrix.single i j (1 : ℂ) : Matrix m n ℂ)‖
      ≤ ‖M i j‖ * 1 := mul_le_mul_of_nonneg_left (l2_opNorm_single_one_rect_le i j) (norm_nonneg _)
    _ = ‖M i j‖ := mul_one _

/-- Uniform dimension-explicit Gram-to-transfer error bound for a tensor of bond dimension
`D₁`. -/
theorem norm_gram_sub_transpose_kronecker_le {α : Type*} [Fintype α] {D₁ : ℕ}
    (X : MPTensor α (Fin D₁)) (σ : Matrix (Fin D₁) (Fin D₁) ℂ) (hσ : σ.PosSemidef) :
    ‖(physicalMatrix X)ᴴ * physicalMatrix X - σᵀ ⊗ₖ (1 : Matrix (Fin D₁) (Fin D₁) ℂ)‖ ≤
      (D₁ : ℝ) ^ 4 * ‖transferMatrix (Kraus.mapLM X) -
        transferMatrix (Kraus.mapLM (fixedPointTensor σ))‖ := by
  set M := transferMatrix (Kraus.mapLM X) -
    transferMatrix (Kraus.mapLM (fixedPointTensor σ))
  refine (l2_opNorm_le_sum_norm_entry_one _).trans ?_
  have hent : ∀ a b : Fin D₁ × Fin D₁,
      ‖((physicalMatrix X)ᴴ * physicalMatrix X -
          σᵀ ⊗ₖ (1 : Matrix (Fin D₁) (Fin D₁) ℂ)) a b‖ ≤ ‖M‖ := fun a b => by
    have heq : ((physicalMatrix X)ᴴ * physicalMatrix X -
          σᵀ ⊗ₖ (1 : Matrix (Fin D₁) (Fin D₁) ℂ)) a b = M (a.1, b.1) (a.2, b.2) := by
      rw [Matrix.sub_apply, conjTranspose_physicalMatrix_mul_apply,
        transpose_kronecker_one_apply, ← transferMap_fixedPointTensor_apply hσ]
      rfl
    rw [heq]
    exact norm_entry_le_l2_opNorm_rect M (a.1, b.1) (a.2, b.2)
  calc ∑ a : Fin D₁ × Fin D₁, ∑ b : Fin D₁ × Fin D₁,
        ‖((physicalMatrix X)ᴴ * physicalMatrix X -
          σᵀ ⊗ₖ (1 : Matrix (Fin D₁) (Fin D₁) ℂ)) a b‖
      ≤ ∑ _a : Fin D₁ × Fin D₁, ∑ _b : Fin D₁ × Fin D₁, ‖M‖ :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hent a b
    _ = (D₁ : ℝ) ^ 4 * ‖M‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
        ring

/-- Uniform dimension-explicit off-diagonal Gram bound from the mixed transfer map. -/
theorem norm_gram_mixed_le {α : Type*} [Fintype α] {D₁ D₂ : ℕ}
    (X : MPTensor α (Fin D₁)) (Y : MPTensor α (Fin D₂)) :
    ‖(physicalMatrix X)ᴴ * physicalMatrix Y‖ ≤
      ((D₁ : ℝ) ^ 2 * (D₂ : ℝ) ^ 2) *
        ‖LinearMap.toContinuousLinearMap (Kraus.mixedMapLM Y X)‖ := by
  set Φ := LinearMap.toContinuousLinearMap (Kraus.mixedMapLM Y X)
  refine (l2_opNorm_le_sum_norm_entry_one _).trans ?_
  have hent : ∀ (a : Fin D₁ × Fin D₁) (b : Fin D₂ × Fin D₂),
      ‖((physicalMatrix X)ᴴ * physicalMatrix Y) a b‖ ≤ ‖Φ‖ := fun a b => by
    rw [conjTranspose_physicalMatrix_mul_physicalMatrix_apply]
    calc ‖Kraus.mixedMapLM Y X (Matrix.single b.2 a.2 1) b.1 a.1‖
        ≤ ‖Φ (Matrix.single b.2 a.2 1)‖ := norm_entry_le_l2_opNorm_rect _ b.1 a.1
      _ ≤ ‖Φ‖ * ‖(Matrix.single b.2 a.2 (1 : ℂ) : Matrix (Fin D₂) (Fin D₁) ℂ)‖ :=
          Φ.le_opNorm _
      _ ≤ ‖Φ‖ * 1 := mul_le_mul_of_nonneg_left (l2_opNorm_single_one_rect_le b.2 a.2)
          (ContinuousLinearMap.opNorm_nonneg Φ)
      _ = ‖Φ‖ := mul_one _
  calc ∑ a : Fin D₁ × Fin D₁, ∑ b : Fin D₂ × Fin D₂,
        ‖((physicalMatrix X)ᴴ * physicalMatrix Y) a b‖
      ≤ ∑ _a : Fin D₁ × Fin D₁, ∑ _b : Fin D₂ × Fin D₂, ‖Φ‖ :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hent a b
    _ = ((D₁ : ℝ) ^ 2 * (D₂ : ℝ) ^ 2) * ‖Φ‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
        ring

/-- Inner product of two periodic chain states expressed via the matrix-unit trace of their
mixed transfer map. -/
theorem inner_chainState_eq_sum_mixedMapLM {d D₁ D₂ N : ℕ}
    (X : MPSChainTensor (Fin d) (Fin D₁) N) (Y : MPSChainTensor (Fin d) (Fin D₂) N) :
    ⟪chainState X, chainState Y⟫_ℂ =
      ∑ a : Fin D₂, ∑ c : Fin D₁,
        Kraus.mixedMapLM (MPSChainTensor.eval Y) (MPSChainTensor.eval X)
          (Matrix.single a c 1) a c := by
  have hent : ∀ (s : Fin N → Fin d) (a : Fin D₂) (c : Fin D₁),
      (MPSChainTensor.eval Y s * Matrix.single a c (1 : ℂ) *
        (MPSChainTensor.eval X s)ᴴ) a c =
      star (MPSChainTensor.eval X s c c) * MPSChainTensor.eval Y s a a := fun s a c => by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [Matrix.single_mul_apply_same, one_mul, Matrix.conjTranspose_apply, mul_comm]
    · intro x _ hx
      rw [Matrix.single_mul_apply_of_ne (h := hx), mul_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, single_mul_apply_same, conjTranspose_apply,
        RCLike.star_def, one_mul, mul_eq_zero, map_eq_zero, IsEmpty.forall_iff]
  calc ⟪chainState X, chainState Y⟫_ℂ
      = ∑ s : Fin N → Fin d,
          star (MPSChainTensor.eval X s).trace * (MPSChainTensor.eval Y s).trace := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [RCLike.inner_apply, chainState_apply, MPSChainTensor.coeff_eq,
          starRingEnd_apply, mul_comm]
    _ = ∑ s : Fin N → Fin d, ∑ a : Fin D₂, ∑ c : Fin D₁,
          (MPSChainTensor.eval Y s * Matrix.single a c (1 : ℂ) *
            (MPSChainTensor.eval X s)ᴴ) a c := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simp_rw [hent s, Matrix.trace, Matrix.diag, star_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = ∑ a : Fin D₂, ∑ c : Fin D₁, ∑ s : Fin N → Fin d,
          (MPSChainTensor.eval Y s * Matrix.single a c (1 : ℂ) *
            (MPSChainTensor.eval X s)ᴴ) a c := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : Fin D₂, ∑ c : Fin D₁,
          Kraus.mixedMapLM (MPSChainTensor.eval Y) (MPSChainTensor.eval X)
            (Matrix.single a c 1) a c := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Kraus.mixedMapLM_apply, Matrix.sum_apply]

/-- Dimension-explicit upper bound on the overlap of two periodic chain states from their
mixed transfer map. -/
theorem norm_inner_chainState_le_mixedMapLM {d D₁ D₂ N : ℕ}
    (X : MPSChainTensor (Fin d) (Fin D₁) N) (Y : MPSChainTensor (Fin d) (Fin D₂) N) :
    ‖⟪chainState X, chainState Y⟫_ℂ‖ ≤
      ((D₂ : ℝ) * (D₁ : ℝ)) *
        ‖LinearMap.toContinuousLinearMap
          (Kraus.mixedMapLM (MPSChainTensor.eval Y) (MPSChainTensor.eval X))‖ := by
  set Φ := LinearMap.toContinuousLinearMap
    (Kraus.mixedMapLM (MPSChainTensor.eval Y) (MPSChainTensor.eval X))
  rw [inner_chainState_eq_sum_mixedMapLM]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a : Fin D₂, ‖∑ c : Fin D₁, Φ (Matrix.single a c 1) a c‖
      ≤ ∑ a : Fin D₂, ∑ c : Fin D₁, ‖Φ (Matrix.single a c 1) a c‖ :=
        Finset.sum_le_sum fun a _ => norm_sum_le _ _
    _ ≤ ∑ _a : Fin D₂, ∑ _c : Fin D₁, ‖Φ‖ := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => ?_
        calc ‖Φ (Matrix.single a c 1) a c‖ ≤ ‖Φ (Matrix.single a c 1)‖ :=
              norm_entry_le_l2_opNorm_rect _ a c
          _ ≤ ‖Φ‖ * ‖(Matrix.single a c (1 : ℂ) : Matrix (Fin D₂) (Fin D₁) ℂ)‖ :=
              Φ.le_opNorm _
          _ ≤ ‖Φ‖ * 1 := mul_le_mul_of_nonneg_left (l2_opNorm_single_one_rect_le a c)
              (ContinuousLinearMap.opNorm_nonneg Φ)
          _ = ‖Φ‖ := mul_one _
    _ = ((D₂ : ℝ) * (D₁ : ℝ)) * ‖Φ‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Dimension-explicit normalization error for one chain state relative to a density reset. -/
theorem abs_norm_chainState_sq_sub_one_le_transferMatrix {d D₁ N : ℕ}
    (X : MPSChainTensor (Fin d) (Fin D₁) N) (σ : Matrix (Fin D₁) (Fin D₁) ℂ)
    (hσ : σ.PosSemidef) (htr : σ.trace = 1) :
    |‖chainState X‖ ^ 2 - 1| ≤
      (D₁ : ℝ) ^ 2 * ‖transferMatrix (Kraus.mapLM (MPSChainTensor.eval X)) -
        transferMatrix (Kraus.mapLM (fixedPointTensor σ))‖ := by
  have := Matrix.neZero_of_trace_eq_one htr
  set M := transferMatrix (Kraus.mapLM (MPSChainTensor.eval X)) -
    transferMatrix (Kraus.mapLM (fixedPointTensor σ))
  have htrFix : Matrix.trace (transferMatrix (Kraus.mapLM (fixedPointTensor σ))) = 1 := by
    simpa only [pow_one] using
      (trace_transferMatrix_transferMap_pow_eq_mpvOverlap (fixedPointTensor σ) 1).trans
        (mpvOverlap_fixedPointTensor_self hσ htr 1)
  have heq : ((‖chainState X‖ ^ 2 - 1 : ℝ) : ℂ) = Matrix.trace M := by
    rw [Matrix.trace_sub, htrFix, Complex.ofReal_sub, Complex.ofReal_one,
      ofReal_norm_chainState_sq]
  have hnorm : |‖chainState X‖ ^ 2 - 1| = ‖Matrix.trace M‖ := by
    rw [← heq, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p : Fin D₁ × Fin D₁, ‖M p p‖
      ≤ ∑ _p : Fin D₁ × Fin D₁, ‖M‖ :=
        Finset.sum_le_sum fun p _ => norm_entry_le_l2_opNorm_rect M p p
    _ = (D₁ : ℝ) ^ 2 * ‖M‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
        ring

end RectangularNormBounds

/-! ### Site-dependent direct sums of chains -/

section InhomogeneousBlockSum

/-- The site-dependent direct sum `A_k^i = ∑ j, μ j k • E_j (Aj j k)^i E_jᴴ` of `b`
inhomogeneous sector chains `Aj j` of bond dimensions `Dj j`, embedded into the ambient bond
space `ℂ^D` along coordinate maps `ι j : Fin (Dj j) → Fin D` with site-dependent complex
weights `μ j k`. Source: inhomogeneous counterpart of arXiv:2307.01696, Supplemental Material,
eq. (S2) with multiplicity one. -/
def inhomogeneousBlockSum {d D N b : ℕ} {Dj : Fin b → ℕ}
    (Aj : (j : Fin b) → MPSChainTensor (Fin d) (Fin (Dj j)) N)
    (ι : (j : Fin b) → Fin (Dj j) → Fin D)
    (μ : Fin b → Fin N → ℂ) : MPSChainTensor (Fin d) (Fin D) N :=
  fun k => MPSTensor.blockSum (fun j => Aj j k) ι (fun j => μ j k)

/-- Evaluating a nonempty site-dependent direct-sum chain decomposes into the sector evaluations
weighted by the site-weight products `∏ k, μ j k`. -/
theorem eval_inhomogeneousBlockSum {d D b : ℕ} {Dj : Fin b → ℕ}
    {ι : (j : Fin b) → Fin (Dj j) → Fin D}
    (hι : ∀ j, Function.Injective (ι j))
    (hdisj : ∀ j j', j ≠ j' → ∀ a a', ι j a ≠ ι j' a') :
    ∀ {n : ℕ} (Aj : (j : Fin b) → MPSChainTensor (Fin d) (Fin (Dj j)) n)
      (μ : Fin b → Fin n → ℂ), n ≠ 0 → ∀ σ : Fin n → Fin d,
      MPSChainTensor.eval (inhomogeneousBlockSum Aj ι μ) σ =
        ∑ j, (∏ k, μ j k) • (coordEmbedding (ι j) *
          MPSChainTensor.eval (Aj j) σ * (coordEmbedding (ι j))ᴴ)
  | 0, _, _, hn, _ => absurd rfl hn
  | 1, Aj, μ, _, σ => by
    simp only [MPSChainTensor.eval_eq_prod_ofFn, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, Matrix.mul_one, inhomogeneousBlockSum, MPSTensor.blockSum, Fin.prod_univ_one]
  | n + 2, Aj, μ, _, σ => by
    have htail := eval_inhomogeneousBlockSum hι hdisj
      (fun j (k : Fin (n + 1)) => Aj j k.succ) (fun j (k : Fin (n + 1)) => μ j k.succ)
      (Nat.succ_ne_zero n) (fun k => σ k.succ)
    have hsplit : ∀ {D' : ℕ} (C : MPSChainTensor (Fin d) (Fin D') (n + 2)),
        MPSChainTensor.eval C σ =
          C 0 (σ 0) * MPSChainTensor.eval (fun k : Fin (n + 1) => C k.succ) (fun k => σ k.succ) :=
      fun C => by
        simp only [MPSChainTensor.eval_eq_prod_ofFn, List.ofFn_succ, List.prod_cons]
    rw [hsplit (inhomogeneousBlockSum Aj ι μ)]
    change MPSTensor.blockSum (fun j => Aj j 0) ι (fun j => μ j 0) (σ 0) *
        MPSChainTensor.eval (inhomogeneousBlockSum (fun j (k : Fin (n + 1)) => Aj j k.succ)
          ι (fun j (k : Fin (n + 1)) => μ j k.succ)) (fun k => σ k.succ) = _
    rw [htail, MPSTensor.blockSum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single j]
    · rw [smul_mul_smul_comm, ← Fin.prod_univ_succ, hsplit (Aj j)]
      simp only [Matrix.mul_assoc, conjTranspose_coordEmbedding_mul_mul_self (hι j)]
    · intro j' _ hj'
      rw [smul_mul_smul_comm]
      simp only [Matrix.mul_assoc,
        conjTranspose_coordEmbedding_mul_mul_eq_zero (hdisj j j' (Ne.symm hj')),
        Matrix.mul_zero, smul_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, MPSChainTensor.eval_succ, Fin.succ_zero_eq_one,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_eq_zero, IsEmpty.forall_iff]

/-- The physical matrix of a nonempty evaluated site-dependent direct sum decomposes along the
sector pair embeddings. -/
theorem physicalMatrix_eval_inhomogeneousBlockSum {d D n b : ℕ} {Dj : Fin b → ℕ}
    {ι : (j : Fin b) → Fin (Dj j) → Fin D}
    (hι : ∀ j, Function.Injective (ι j))
    (hdisj : ∀ j j', j ≠ j' → ∀ a a', ι j a ≠ ι j' a')
    (Aj : (j : Fin b) → MPSChainTensor (Fin d) (Fin (Dj j)) n)
    (μ : Fin b → Fin n → ℂ) (hn : n ≠ 0) :
    physicalMatrix (MPSChainTensor.eval (inhomogeneousBlockSum Aj ι μ)) =
      ∑ j, (∏ k, μ j k) •
        (physicalMatrix (MPSChainTensor.eval (Aj j)) * (pairEmbedding (ι j))ᴴ) := by
  ext w p
  simp only [physicalMatrix]
  rw [eval_inhomogeneousBlockSum hι hdisj Aj μ hn w, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply]
  congr 1
  simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rcases p with ⟨x, y⟩
  simp only [Matrix.conjTranspose_apply, pairEmbedding_apply, coordEmbedding, Matrix.of_apply,
    Prod.mk.injEq, physicalMatrix]
  by_cases h1 : x = ι j a <;> by_cases h2 : y = ι j c <;> simp [h1, h2]

/-- The Gram matrix of a nonempty evaluated site-dependent direct sum decomposes into the
sector diagonal and mixed Gram matrices. -/
theorem gram_eval_inhomogeneousBlockSum {d D n b : ℕ} {Dj : Fin b → ℕ}
    {ι : (j : Fin b) → Fin (Dj j) → Fin D}
    (hι : ∀ j, Function.Injective (ι j))
    (hdisj : ∀ j j', j ≠ j' → ∀ a a', ι j a ≠ ι j' a')
    (Aj : (j : Fin b) → MPSChainTensor (Fin d) (Fin (Dj j)) n)
    (μ : Fin b → Fin n → ℂ) (hn : n ≠ 0) :
    (physicalMatrix (MPSChainTensor.eval (inhomogeneousBlockSum Aj ι μ)))ᴴ *
        physicalMatrix (MPSChainTensor.eval (inhomogeneousBlockSum Aj ι μ)) =
      ∑ j, ∑ k, (star (∏ i, μ j i) * ∏ i, μ k i) • (pairEmbedding (ι j) *
        ((physicalMatrix (MPSChainTensor.eval (Aj j)))ᴴ *
          physicalMatrix (MPSChainTensor.eval (Aj k))) * (pairEmbedding (ι k))ᴴ) := by
  rw [physicalMatrix_eval_inhomogeneousBlockSum hι hdisj Aj μ hn, Matrix.conjTranspose_sum,
    Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mul_assoc, mul_comm (∏ i, μ k i)]

/-- The periodic state of a nonempty site-dependent direct-sum chain is the weighted sum of its
sector periodic states. -/
theorem chainState_inhomogeneousBlockSum {d D N b : ℕ} {Dj : Fin b → ℕ}
    {ι : (j : Fin b) → Fin (Dj j) → Fin D}
    (hι : ∀ j, Function.Injective (ι j))
    (hdisj : ∀ j j', j ≠ j' → ∀ a a', ι j a ≠ ι j' a')
    (Aj : (j : Fin b) → MPSChainTensor (Fin d) (Fin (Dj j)) N)
    (μ : Fin b → Fin N → ℂ) (hN : N ≠ 0) :
    chainState (inhomogeneousBlockSum Aj ι μ) =
      ∑ j, (∏ k, μ j k) • chainState (Aj j) := by
  ext σ
  simp only [chainState_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, MPSChainTensor.coeff_eq]
  rw [eval_inhomogeneousBlockSum hι hdisj Aj μ hN σ, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_smul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    conjTranspose_coordEmbedding_mul_self (hι j), Matrix.one_mul, smul_eq_mul]

/-- Disjoint embeddings of nonempty sectors bound the sector count by `D`. -/
theorem card_sector_le_ambient {D b : ℕ} {Dj : Fin b → ℕ}
    {ι : (j : Fin b) → Fin (Dj j) → Fin D}
    (hdisj : ∀ j j', j ≠ j' → ∀ a a', ι j a ≠ ι j' a')
    (hDj : ∀ j, 0 < Dj j) : b ≤ D := by
  let f : Fin b → Fin D := fun j => ι j ⟨0, hDj j⟩
  have hf : Function.Injective f := by
    intro j j' h
    by_contra hne
    exact hdisj j j' hne ⟨0, hDj j⟩ ⟨0, hDj j'⟩ h
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- Every injective sector embedding bounds the sector bond dimension by `D`. -/
theorem card_sector_dim_le_ambient {D b : ℕ} {Dj : Fin b → ℕ}
    {ι : (j : Fin b) → Fin (Dj j) → Fin D}
    (hι : ∀ j, Function.Injective (ι j)) (j : Fin b) : Dj j ≤ D := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (ι j) (hι j)

end InhomogeneousBlockSum

/-! ### Uniform positive-part Hölder bound and ordered sector telescoping -/

section SectorEstimates

private theorem posSemidef_blockSumPosLimit_local {D b : ℕ} {Dj : Fin b → ℕ}
    (ι : (j : Fin b) → Fin (Dj j) → Fin D)
    (σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ) :
    (blockSumPosLimit ι σ).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun j _ => ?_
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
  exact (Matrix.posSemidef_transpose_iff.2
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (σ j)))).kronecker Matrix.PosSemidef.one

private theorem blockSumPosLimit_mul_self_local {D b : ℕ} {Dj : Fin b → ℕ}
    {ι : (j : Fin b) → Fin (Dj j) → Fin D}
    (hι : ∀ j, Function.Injective (ι j))
    (hdisj : ∀ j j', j ≠ j' → ∀ a a', ι j a ≠ ι j' a')
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ}
    (hσ : ∀ j, (σ j).PosSemidef) :
    blockSumPosLimit ι σ * blockSumPosLimit ι σ = blockSumGramLimit ι σ := by
  rw [blockSumPosLimit,
    sum_mul_conjTranspose_mul_sum_of_isometry
      (fun j => conjTranspose_pairEmbedding_mul_self (hι j))
      (fun j k h => conjTranspose_pairEmbedding_mul_eq_zero (hdisj j k h)),
    blockSumGramLimit]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.transpose_mul,
    CFC.sqrt_mul_sqrt_self (σ j) (hσ j).nonneg]

/-- Uniform square-root positive-part error bound for a nonempty site-dependent block sum.
No strict positivity on the sector references `σ j` or lower bound on the block weights is
required, and the prefactor `D ^ 3` depends only on the ambient bond dimension. -/
theorem norm_polarPos_inhomogeneousBlockSum_sub_le {d D n b : ℕ} {Dj : Fin b → ℕ}
    {ι : (j : Fin b) → Fin (Dj j) → Fin D}
    (hι : ∀ j, Function.Injective (ι j))
    (hdisj : ∀ j j', j ≠ j' → ∀ a a', ι j a ≠ ι j' a')
    (hDj : ∀ j, 0 < Dj j)
    (Aj : (j : Fin b) → MPSChainTensor (Fin d) (Fin (Dj j)) n)
    (μ : Fin b → Fin n → ℂ) (hμ : ∀ j i, ‖μ j i‖ ≤ 1)
    (hn : n ≠ 0)
    (σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)
    (hσ : ∀ j, (σ j).PosSemidef)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiag : ∀ j,
      ‖transferMatrix (Kraus.mapLM (MPSChainTensor.eval (Aj j))) -
        transferMatrix (Kraus.mapLM (fixedPointTensor (σ j)))‖ ≤ δ)
    (hoff : ∀ j k, j ≠ k →
      ‖LinearMap.toContinuousLinearMap
        (Kraus.mixedMapLM (MPSChainTensor.eval (Aj k)) (MPSChainTensor.eval (Aj j)))‖ ≤ δ) :
    ‖Matrix.polarPos (physicalMatrix (MPSChainTensor.eval (inhomogeneousBlockSum Aj ι μ))) -
        blockSumPosLimit ι (fun j => (((‖∏ i, μ j i‖ ^ 2 : ℝ) : ℂ) • σ j))‖ ≤
      (D : ℝ) ^ 3 * Real.sqrt δ := by
  let c : Fin b → ℂ := fun j => ∏ i, μ j i
  have hc : ∀ j, ‖c j‖ ≤ 1 := fun j => by
    dsimp [c]
    rw [norm_prod]
    exact prod_le_one_of_mem _ (fun i _ => norm_nonneg _) (fun i _ => hμ j i)
  have hbD : b ≤ D := card_sector_le_ambient hdisj hDj
  have hDjD : ∀ j, Dj j ≤ D := fun j => card_sector_dim_le_ambient hι j
  let P_inf := blockSumPosLimit ι (fun j => (((‖c j‖ ^ 2 : ℝ) : ℂ) • σ j))
  have hσc : ∀ j, ((((‖c j‖ ^ 2 : ℝ) : ℂ) • σ j)).PosSemidef := fun j =>
    (hσ j).smul (Complex.zero_le_real.2 (sq_nonneg _))
  have hP_psd : P_inf.PosSemidef := posSemidef_blockSumPosLimit_local ι _
  have hP_sq : P_inf * P_inf = blockSumGramLimit ι (fun j => (((‖c j‖ ^ 2 : ℝ) : ℂ) • σ j)) :=
    blockSumPosLimit_mul_self_local hι hdisj hσc
  have hgram_eq :
      (physicalMatrix (MPSChainTensor.eval (inhomogeneousBlockSum Aj ι μ)))ᴴ *
          physicalMatrix (MPSChainTensor.eval (inhomogeneousBlockSum Aj ι μ)) -
        blockSumGramLimit ι (fun j => (((‖c j‖ ^ 2 : ℝ) : ℂ) • σ j)) =
      ∑ j, ∑ k, if j = k then
        (star (c j) * c j) • (pairEmbedding (ι j) *
          ((physicalMatrix (MPSChainTensor.eval (Aj j)))ᴴ *
              physicalMatrix (MPSChainTensor.eval (Aj j)) -
            (σ j)ᵀ ⊗ₖ (1 : Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)) * (pairEmbedding (ι j))ᴴ)
      else
        (star (c j) * c k) • (pairEmbedding (ι j) *
          ((physicalMatrix (MPSChainTensor.eval (Aj j)))ᴴ *
            physicalMatrix (MPSChainTensor.eval (Aj k))) * (pairEmbedding (ι k))ᴴ) := by
    rw [gram_eval_inhomogeneousBlockSum hι hdisj Aj μ hn]
    have hlim : blockSumGramLimit ι (fun j => (((‖c j‖ ^ 2 : ℝ) : ℂ) • σ j)) =
        ∑ j, (star (c j) * c j) • (pairEmbedding (ι j) *
          ((σ j)ᵀ ⊗ₖ (1 : Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)) * (pairEmbedding (ι j))ᴴ) := by
      rw [blockSumGramLimit]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsc : star (c j) * c j = ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      rw [hsc, Matrix.transpose_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]
    rw [hlim, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsplit : ∀ f : Fin b → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ,
        ∑ k, f k = f j + ∑ k ∈ Finset.univ.erase j, f k := fun f =>
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)).symm
    rw [hsplit, hsplit (fun k => if j = k then _ else _)]
    simp only [↓reduceIte, add_sub_right_comm]
    congr 1
    · rw [← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hne : j ≠ k := (Finset.ne_of_mem_erase hk).symm
      simp only [hne, ↓reduceIte]
      rfl
  have hKnorm : ∀ j, ‖pairEmbedding (ι j)‖ ≤ 1 := fun j =>
    Matrix.l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one
      (conjTranspose_pairEmbedding_mul_self (hι j))
  have hKHnorm : ∀ j, ‖(pairEmbedding (ι j))ᴴ‖ ≤ 1 := fun j => by
    rw [Matrix.l2_opNorm_conjTranspose]; exact hKnorm j
  have hgram_le :
      ‖(physicalMatrix (MPSChainTensor.eval (inhomogeneousBlockSum Aj ι μ)))ᴴ *
          physicalMatrix (MPSChainTensor.eval (inhomogeneousBlockSum Aj ι μ)) -
        P_inf * P_inf‖ ≤ (D : ℝ) ^ 6 * δ := by
    rw [hP_sq, hgram_eq]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖∑ k, _‖
        ≤ ∑ j, ∑ k, ‖if j = k then
            (star (c j) * c j) • (pairEmbedding (ι j) *
              ((physicalMatrix (MPSChainTensor.eval (Aj j)))ᴴ *
                  physicalMatrix (MPSChainTensor.eval (Aj j)) -
                (σ j)ᵀ ⊗ₖ (1 : Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)) * (pairEmbedding (ι j))ᴴ)
          else
            (star (c j) * c k) • (pairEmbedding (ι j) *
              ((physicalMatrix (MPSChainTensor.eval (Aj j)))ᴴ *
                physicalMatrix (MPSChainTensor.eval (Aj k))) * (pairEmbedding (ι k))ᴴ)‖ :=
          Finset.sum_le_sum fun j _ => norm_sum_le _ _
      _ ≤ ∑ _j : Fin b, ∑ _k : Fin b, (D : ℝ) ^ 4 * δ := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          split_ifs with hjk
          · subst hjk
            calc ‖(star (c j) * c j) • (pairEmbedding (ι j) *
                    ((physicalMatrix (MPSChainTensor.eval (Aj j)))ᴴ *
                        physicalMatrix (MPSChainTensor.eval (Aj j)) -
                      (σ j)ᵀ ⊗ₖ (1 : Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)) *
                    (pairEmbedding (ι j))ᴴ)‖
                ≤ ‖star (c j) * c j‖ * (‖pairEmbedding (ι j)‖ *
                    ‖(physicalMatrix (MPSChainTensor.eval (Aj j)))ᴴ *
                        physicalMatrix (MPSChainTensor.eval (Aj j)) -
                      (σ j)ᵀ ⊗ₖ (1 : Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)‖ *
                    ‖(pairEmbedding (ι j))ᴴ‖) := by
                  rw [norm_smul]
                  gcongr
                  exact (Matrix.l2_opNorm_mul _ _).trans
                    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
              _ ≤ 1 * (1 * ((D : ℝ) ^ 4 * δ) * 1) := by
                  have h1 : ‖star (c j) * c j‖ ≤ 1 := by
                    rw [norm_mul, norm_star]
                    calc ‖c j‖ * ‖c j‖ ≤ 1 * 1 :=
                          mul_le_mul (hc j) (hc j) (norm_nonneg _) zero_le_one
                      _ = 1 := one_mul 1
                  have h2 : ‖(physicalMatrix (MPSChainTensor.eval (Aj j)))ᴴ *
                        physicalMatrix (MPSChainTensor.eval (Aj j)) -
                      (σ j)ᵀ ⊗ₖ (1 : Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)‖ ≤ (D : ℝ) ^ 4 * δ := by
                    refine (norm_gram_sub_transpose_kronecker_le _ (σ j) (hσ j)).trans ?_
                    exact mul_le_mul
                      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hDjD j)) 4)
                      (hdiag j) (norm_nonneg _) (by positivity)
                  gcongr
                  · exact hKnorm j
                  · exact hKHnorm j
              _ = (D : ℝ) ^ 4 * δ := by ring
          · calc ‖(star (c j) * c k) • (pairEmbedding (ι j) *
                    ((physicalMatrix (MPSChainTensor.eval (Aj j)))ᴴ *
                      physicalMatrix (MPSChainTensor.eval (Aj k))) *
                    (pairEmbedding (ι k))ᴴ)‖
                ≤ ‖star (c j) * c k‖ * (‖pairEmbedding (ι j)‖ *
                    ‖(physicalMatrix (MPSChainTensor.eval (Aj j)))ᴴ *
                      physicalMatrix (MPSChainTensor.eval (Aj k))‖ *
                    ‖(pairEmbedding (ι k))ᴴ‖) := by
                  rw [norm_smul]
                  gcongr
                  exact (Matrix.l2_opNorm_mul _ _).trans
                    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
              _ ≤ 1 * (1 * ((D : ℝ) ^ 4 * δ) * 1) := by
                  have h1 : ‖star (c j) * c k‖ ≤ 1 := by
                    rw [norm_mul, norm_star]
                    calc ‖c j‖ * ‖c k‖ ≤ 1 * 1 :=
                          mul_le_mul (hc j) (hc k) (norm_nonneg _) zero_le_one
                      _ = 1 := one_mul 1
                  have h2 : ‖(physicalMatrix (MPSChainTensor.eval (Aj j)))ᴴ *
                        physicalMatrix (MPSChainTensor.eval (Aj k))‖ ≤ (D : ℝ) ^ 4 * δ := by
                    refine (norm_gram_mixed_le _ _).trans ?_
                    have hdim : (Dj j : ℝ) ^ 2 * (Dj k : ℝ) ^ 2 ≤ (D : ℝ) ^ 4 := by
                      calc (Dj j : ℝ) ^ 2 * (Dj k : ℝ) ^ 2
                          ≤ (D : ℝ) ^ 2 * (D : ℝ) ^ 2 := by
                            gcongr
                            · exact hDjD j
                            · exact hDjD k
                        _ = (D : ℝ) ^ 4 := by ring
                    exact mul_le_mul hdim (hoff j k hjk) (ContinuousLinearMap.opNorm_nonneg _)
                      (by positivity)
                  gcongr
                  · exact hKnorm j
                  · exact hKHnorm k
              _ = (D : ℝ) ^ 4 * δ := by ring
      _ = (b : ℝ) ^ 2 * ((D : ℝ) ^ 4 * δ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (D : ℝ) ^ 2 * ((D : ℝ) ^ 4 * δ) := by gcongr
      _ = (D : ℝ) ^ 6 * δ := by ring
  have hsqrt := CFC.norm_sqrt_sub_sqrt_le
    (Matrix.posSemidef_conjTranspose_mul_self
      (physicalMatrix (MPSChainTensor.eval (inhomogeneousBlockSum Aj ι μ)))).nonneg
    (by simpa only [hP_psd.isHermitian.eq] using
      (Matrix.posSemidef_conjTranspose_mul_self P_inf).nonneg)
  rw [CFC.sqrt_mul_self P_inf hP_psd.nonneg] at hsqrt
  refine hsqrt.trans ?_
  calc Real.sqrt ‖(physicalMatrix (MPSChainTensor.eval (inhomogeneousBlockSum Aj ι μ)))ᴴ *
          physicalMatrix (MPSChainTensor.eval (inhomogeneousBlockSum Aj ι μ)) - P_inf * P_inf‖
      ≤ Real.sqrt ((D : ℝ) ^ 6 * δ) := Real.sqrt_le_sqrt hgram_le
    _ = Real.sqrt (((D : ℝ) ^ 3) ^ 2 * δ) := by ring_nf
    _ = (D : ℝ) ^ 3 * Real.sqrt δ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end SectorEstimates

end MPSPreparation
