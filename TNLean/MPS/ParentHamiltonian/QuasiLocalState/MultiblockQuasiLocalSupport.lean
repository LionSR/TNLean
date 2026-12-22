/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.QuasiLocalState.PrimitiveQuasiLocalUniqueness
import TNLean.QCA.State.StateSpace
import QICLean.Analysis.Topology.MatrixRankClosed
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumIntervalSpaces
import TNLean.MPS.ParentHamiltonian.QuasiLocalState.IntervalStateProjection
import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalCommutatorLocality
import TNLean.MPS.ParentHamiltonian.BulkObservable.BoundaryObservableCompression
import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalObservableState
import QICLean.Analysis.Projection.ProjectorSumConvergence

/-!
# States supported in a finite sum of primitive MPS spaces

Let \(A_j\) be finitely many inequivalent primitive tensors with faithful
invariant matrices, and let all block coefficients be nonzero. A normalized
positive state satisfies \(\varphi(P_I)=1\) for the joint MPS support
projection of every nonempty interval exactly when
\(\varphi=\sum_j w_j\omega_j\), with \(w_j\geq0\) and
\(\sum_j w_j=1\). Its pure states are precisely the \(\omega_j\).

The forward implication follows from the centered-interval compression
argument. Each sector state has exact joint support, so every convex combination
has the same support. Extremality in the full state space then identifies
the pure supported states. No interaction or translation invariance is assumed.

**Scope restriction (primitive sector families):** The two classification
theorems concern primitive sectors with faithful invariant matrices. Identifying
an arbitrary periodic GVBS presentation with such a family after blocking is
separate; see
docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex.
The joint projection-expectation identity does not require primitivity.

Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.1,
lines 854--926, and the support and purity discussion in Section 3.

It also contains the following results.

* `MPSTensor.exists_convex_combination_quasiLocalExpectation_of_eventually_groundSpace_support`:
  convex decomposition of states with joint MPS support.
-/

open MPTensor

section

/-!
## Asymptotic sector decomposition of interior observables

For finitely many inequivalent primitive sectors, the compression of an
interior observable to the joint finite-chain MPS space approaches the sum
of sector projections weighted by their insertion expectations. The sector
projections need not be orthogonal at finite length. Their sum approaches
the joint projection as the chain grows, and the centered column limits
control the remaining error. Both free intervals tend to infinity.

This is a finite-sector consequence of Nachtergaele,
arXiv:cond-mat/9410110, equations (3.8)--(3.9), Lemma commutation (i),
and equation boundXm. It concerns finite-chain compressions and does not
assume or assert a classification of quasi-local ground states.
-/

open Filter
open scoped Topology Matrix ComplexOrder BigOperators

namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Finite ι]
  {D : ι → ℕ} [∀ i, NeZero (D i)]

/-- Each sector column of the full joint compression approaches its sector
expectation times the sector projection. Source: Nachtergaele,
arXiv:cond-mat/9410110, equations (3.8)--(3.9), combined with the full
centered projection limit in lines 2649--2675. -/
theorem bulkObservable_iSup_groundSpace_column_tendsto_scalar
    (A : ∀ i, MPTensor α (Fin (D i)))
    (ρ : ∀ i, Matrix (Fin (D i)) (Fin (D i)) ℂ)
    (hP : ∀ i, Kraus.HasComplementaryFixedPointGap (A i) (ρ i)) (hρ : ∀ i, (ρ i).PosDef)
    (hDistinct : ∀ i j, i ≠ j → ∀ h : D j = D i,
      ¬ GaugePhaseEquiv (h ▸ A j) (A i))
    (s : ι) {k : ℕ} (X : Matrix (Fin k → α) (Fin k → α) ℂ)
    {κ : Type*} {f : Filter κ} {ℓ r : κ → ℕ}
    (hℓ : Tendsto ℓ f atTop) (hr : Tendsto r f atTop) :
    Tendsto (fun n =>
      ‖(⨆ i, ((groundSpace (A i) ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap)).starProjection.comp
        ((Matrix.toEuclideanCLM (n := Fin ((ℓ n + k) + r n) → α) (𝕜 := ℂ)
          (bulkObservable X (ℓ n) (r n))).comp
            ((groundSpace (A s) ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
                _).symm.toLinearMap).starProjection) -
        observableInsertionExpectation (A s) (ρ s) X •
          ((groundSpace (A s) ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
              _).symm.toLinearMap).starProjection‖) f (𝓝 0) := by
  let c := observableInsertionExpectation (A s) (ρ s) X
  have hcenter : observableInsertionExpectation (A s) (ρ s) (X - c • 1) = 0 := by
    change (observableInsertionExpectationₗ (A s) (ρ s) k) (X - c • 1) = 0
    have hOne : (observableInsertionExpectationₗ (A s) (ρ s) k) 1 = 1 :=
      observableInsertionExpectation_one (A s) (ρ s)
        (hP s).fixedPoint_is_fixed (hP s).trace_ne_zero k
    rw [map_sub, map_smul, hOne, smul_eq_mul, mul_one]
    exact sub_self c
  have hbulk (n : κ) : bulkObservable (X - c • 1) (ℓ n) (r n) =
      bulkObservable X (ℓ n) (r n) - c • 1 := by
    rw [bulkObservable_eq_placeAlong_chainWindow, bulkObservable_eq_placeAlong_chainWindow,
      ManyBody.placeAlong_sub, ManyBody.placeAlong_smul, ManyBody.placeAlong_one]
  have hPP (n : κ) :
      (⨆ i, ((groundSpace (A i) ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap)).starProjection.comp
        ((groundSpace (A s) ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap).starProjection =
          ((groundSpace (A s) ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
              _).symm.toLinearMap).starProjection :=
    ContinuousLinearMap.ext fun v => by
      rw [ContinuousLinearMap.comp_apply]
      exact Submodule.starProjection_eq_self_iff.mpr
        ((le_iSup (fun i => ((groundSpace (A i) ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap)) s)
          (((groundSpace (A s) ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
              _).symm.toLinearMap).starProjection_apply_mem v))
  simpa only [hbulk, map_sub, map_smul, map_one,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, hPP] using
    bulkObservable_iSup_groundSpace_compression_tendsto_zero A ρ hP hρ hDistinct
      s (X - c • 1) hcenter hℓ hr
end MPSTensor

namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
  {D : ι → ℕ} [∀ i, NeZero (D i)]

/-- The joint compression of an interior observable approaches its finite
sector decomposition in operator norm as both free intervals grow.
Source: Nachtergaele, arXiv:cond-mat/9410110, equations (3.8)--(3.9)
and Lemma commutation (i), equation boundXm. -/
theorem bulkObservable_iSup_groundSpace_sector_decomposition_tendsto_zero
    (A : ∀ i, MPTensor α (Fin (D i)))
    (ρ : ∀ i, Matrix (Fin (D i)) (Fin (D i)) ℂ)
    (hP : ∀ i, Kraus.HasComplementaryFixedPointGap (A i) (ρ i)) (hρ : ∀ i, (ρ i).PosDef)
    (hDistinct : ∀ i j, i ≠ j → ∀ h : D j = D i,
      ¬ GaugePhaseEquiv (h ▸ A j) (A i))
    {k : ℕ} (X : Matrix (Fin k → α) (Fin k → α) ℂ)
    {κ : Type*} {f : Filter κ} {ℓ r : κ → ℕ}
    (hℓ : Tendsto ℓ f atTop) (hr : Tendsto r f atTop) :
    Tendsto (fun n =>
      ‖(⨆ i, ((groundSpace (A i) ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap)).starProjection.comp
        ((Matrix.toEuclideanCLM (n := Fin ((ℓ n + k) + r n) → α) (𝕜 := ℂ)
          (bulkObservable X (ℓ n) (r n))).comp
            (⨆ i, ((groundSpace (A i) ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
                _).symm.toLinearMap)).starProjection) -
        ∑ i, observableInsertionExpectation (A i) (ρ i) X •
          ((groundSpace (A i) ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
              _).symm.toLinearMap).starProjection‖) f (𝓝 0) := by
  let N := fun n => (ℓ n + k) + r n
  have hN : Tendsto N f atTop := tendsto_atTop_mono (fun n => by dsimp [N]; omega) hℓ
  refine Submodule.tendsto_norm_joint_compression_sub_sector_sum_zero
    (E := fun n => EuclideanSpace ℂ (Fin (N n) → α))
    (C := ‖Matrix.toEuclideanCLM (n := Fin k → α) (𝕜 := ℂ) X‖)
    (fun n i => ((groundSpace (A i) (N n)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap))
    (fun n => Matrix.toEuclideanCLM (n := Fin (N n) → α) (𝕜 := ℂ)
      (bulkObservable X (ℓ n) (r n)))
    (fun i => observableInsertionExpectation (A i) (ρ i) X) ?_ ?_ ?_
  · apply Submodule.tendsto_norm_sum_starProjection_sub_iSup_zero
    exact fun ε hε => hN.eventually (eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_all.2 fun hij =>
        (hP i).eventually_norm_inner_map_groundSpace_le_of_inequivalent
          (hP j) (hρ i) (hρ j) (hDistinct i j hij) hε)
  · exact Eventually.of_forall fun n => norm_toEuclideanCLM_bulkObservable_le X (ℓ n) (r n)
  · exact fun i => bulkObservable_iSup_groundSpace_column_tendsto_scalar
      A ρ hP hρ hDistinct i X hℓ hr
end MPSTensor

end

section MultiblockQuasiLocalFace

/-!
## Convex decomposition of states with joint MPS support

Let finitely many pairwise inequivalent primitive sectors have faithful
invariant density matrices. A normalized positive quasi-local state
supported in their joint finite-chain spaces on sufficiently large
centered intervals is a convex combination of the sector states.

The finite sector-projection expectations provide weights in \([0,1]\).
Their total mass tends to one by the projection-sum comparison. Joint
compression of an interior observable approaches its sector-diagonal
part. A convergent subsequence of the weights therefore identifies all
local evaluations simultaneously, and continuity identifies the states
on the completed algebra. The competing state need not be translation
invariant.

This supplies the support-to-convex-hull implication in the argument for
Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.1, lines 858--926. Its
hypothesis is eventual support on expanding intervals.
-/

open Filter SpinChain
open scoped Topology Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators
namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  {b : ℕ} {D : Fin b → ℕ} [∀ j, NeZero (D j)]

omit [Nonempty α] in
private theorem projection_sum_error_tendsto_zero
    (μ : Fin b → ℂ) (A : ∀ j, MPTensor α (Fin (D j))) (hμ : ∀ j, μ j ≠ 0)
    (ρ : ∀ j, Matrix (Fin (D j)) (Fin (D j)) ℂ)
    (hP : ∀ j, Kraus.HasComplementaryFixedPointGap (A j) (ρ j)) (hρ : ∀ j, (ρ j).PosDef)
    (hDistinct : ∀ i j, i ≠ j → ∀ h : D j = D i,
      ¬ GaugePhaseEquiv (h ▸ A j) (A i)) :
    Tendsto (fun n : ℕ =>
      ‖Matrix.toEuclideanCLM (n := Fin (2 * n + 1) → α) (𝕜 := ℂ)
        ((∑ j, groundSpaceProjectionMatrix (A j) (2 * n + 1)) -
          groundSpaceProjectionMatrix (toTensorFromBlocks (μ := μ) A) (2 * n + 1))‖)
      atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2 * n + 1; omega) tendsto_id
  have hError := Submodule.tendsto_norm_sum_starProjection_sub_iSup_zero
    (E := fun n : ℕ => EuclideanSpace ℂ (Fin (2 * n + 1) → α))
    (fun n j => ((groundSpace (A j) (2 * n + 1)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap))
    (fun ε hε => hN.eventually (eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_all.2 fun hij =>
        (hP i).eventually_norm_inner_map_groundSpace_le_of_inequivalent
          (hP j) (hρ i) (hρ j) (hDistinct i j hij) hε))
  simpa only [map_sub, map_sum, groundSpaceProjectionMatrix,
    StarAlgEquiv.apply_symm_apply, map_groundSpace_toTensorFromBlocks_eq_iSup μ A hμ]
    using hError

private noncomputable def sectorWeight
    (φ : QuasiLocalAlgebra α →L[ℂ] ℂ) (A : ∀ j, MPTensor α (Fin (D j)))
    (n : ℕ) (j : Fin b) : ℝ :=
  (φ (quasiLocalIntervalObservable α (-(n : ℤ)) (2 * n + 1)
    (groundSpaceProjectionMatrix (A j) (2 * n + 1)))).re

private theorem sectorWeight_sum_tendsto_one
    (μ : Fin b → ℂ) (A : ∀ j, MPTensor α (Fin (D j))) (hμ : ∀ j, μ j ≠ 0)
    (ρ : ∀ j, Matrix (Fin (D j)) (Fin (D j)) ℂ)
    (hP : ∀ j, Kraus.HasComplementaryFixedPointGap (A j) (ρ j)) (hρ : ∀ j, (ρ j).PosDef)
    (hDistinct : ∀ i j, i ≠ j → ∀ h : D j = D i,
      ¬ GaugePhaseEquiv (h ▸ A j) (A i))
    (φ : QuasiLocalAlgebra α →L[ℂ] ℂ) (hφ : φ ∈ quasiLocalStateSpace α)
    (hSupport : ∀ᶠ n : ℕ in atTop,
      φ (quasiLocalIntervalObservable α (-(n : ℤ)) (2 * n + 1)
        (groundSpaceProjectionMatrix (toTensorFromBlocks (μ := μ) A) (2 * n + 1))) = 1) :
    Tendsto (fun n => ∑ j, sectorWeight φ A n j) atTop (𝓝 1) := by
  have hError := projection_sum_error_tendsto_zero μ A hμ ρ hP hρ hDistinct
  let z := fun n : ℕ => ∑ j, φ (quasiLocalIntervalObservable α (-(n : ℤ)) (2 * n + 1)
    (groundSpaceProjectionMatrix (A j) (2 * n + 1)))
  have hbound : ∀ᶠ n : ℕ in atTop, ‖z n - 1‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin (2 * n + 1) → α) (𝕜 := ℂ)
        ((∑ j, groundSpaceProjectionMatrix (A j) (2 * n + 1)) -
          groundSpaceProjectionMatrix (toTensorFromBlocks (μ := μ) A) (2 * n + 1))‖ := by
    filter_upwards [hSupport] with n hn
    simpa only [z, map_sub, map_sum, hn] using norm_quasiLocalState_interval_le φ hφ
      (-(n : ℤ)) ((∑ j, groundSpaceProjectionMatrix (A j) (2 * n + 1)) -
        groundSpaceProjectionMatrix (toTensorFromBlocks (μ := μ) A) (2 * n + 1))
  have hnorm : Tendsto (fun n => ‖z n - 1‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hError
  simpa only [Function.comp_def, z, sectorWeight, Complex.re_sum, Complex.one_re] using
    (Complex.continuous_re.tendsto (1 : ℂ)).comp
      (tendsto_iff_norm_sub_tendsto_zero.mpr hnorm)

private theorem sectorWeight_centered_evaluation_tendsto_zero
    (μ : Fin b → ℂ) (A : ∀ j, MPTensor α (Fin (D j))) (hμ : ∀ j, μ j ≠ 0)
    (ρ : ∀ j, Matrix (Fin (D j)) (Fin (D j)) ℂ)
    (hP : ∀ j, Kraus.HasComplementaryFixedPointGap (A j) (ρ j)) (hρ : ∀ j, (ρ j).PosDef)
    (hDistinct : ∀ i j, i ≠ j → ∀ h : D j = D i,
      ¬ GaugePhaseEquiv (h ▸ A j) (A i))
    (φ : QuasiLocalAlgebra α →L[ℂ] ℂ) (hφ : φ ∈ quasiLocalStateSpace α)
    (hSupport : ∀ᶠ n : ℕ in atTop,
      φ (quasiLocalIntervalObservable α (-(n : ℤ)) (2 * n + 1)
        (groundSpaceProjectionMatrix (toTensorFromBlocks (μ := μ) A) (2 * n + 1))) = 1)
    (m : ℕ) (X : Matrix (Fin (2 * m + 1) → α) (Fin (2 * m + 1) → α) ℂ) :
    Tendsto (fun n => φ (quasiLocalIntervalObservable α (-(m : ℤ)) (2 * m + 1) X) -
      ∑ j, (sectorWeight φ A n j : ℂ) * observableInsertionExpectation (A j) (ρ j) X)
      atTop (𝓝 0) := by
  have hdec := bulkObservable_iSup_groundSpace_sector_decomposition_tendsto_zero
    A ρ hP hρ hDistinct X (tendsto_sub_atTop_nat m) (tendsto_sub_atTop_nat m)
  let N := fun n : ℕ => ((n - m) + (2 * m + 1)) + (n - m)
  let p := fun n => groundSpaceProjectionMatrix (toTensorFromBlocks (μ := μ) A) (N n)
  let Y := fun n => ∑ j, observableInsertionExpectation (A j) (ρ j) X •
    groundSpaceProjectionMatrix (A j) (N n)
  have hmat : Tendsto (fun n =>
      ‖Matrix.toEuclideanCLM (n := Fin (N n) → α) (𝕜 := ℂ)
        (p n * bulkObservable X (n - m) (n - m) * p n - Y n)‖) atTop (𝓝 0) := by
    simpa only [p, Y, N, groundSpaceProjectionMatrix, map_sub, map_mul, map_sum, map_smul,
      StarAlgEquiv.apply_symm_apply, map_groundSpace_toTensorFromBlocks_eq_iSup μ A hμ,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using hdec
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖φ (quasiLocalIntervalObservable α (-(m : ℤ)) (2 * m + 1) X) -
        ∑ j, (sectorWeight φ A n j : ℂ) * observableInsertionExpectation (A j) (ρ j) X‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin (N n) → α) (𝕜 := ℂ)
        (p n * bulkObservable X (n - m) (n - m) * p n - Y n)‖ := by
    filter_upwards [hSupport, eventually_ge_atTop m] with n hn hnm
    have hlength : N n = 2 * n + 1 := by dsimp [N]; omega
    have hstart : -(m : ℤ) - ((n - m : ℕ):ℤ) = -(n : ℤ) := by omega
    have hsupport : φ (quasiLocalIntervalObservable α
        (-(m : ℤ) - ((n - m : ℕ):ℤ)) (N n) (p n)) = 1 := by
      change φ (quasiLocalIntervalObservable α (-(m : ℤ) - ((n - m : ℕ):ℤ)) (N n)
        (groundSpaceProjectionMatrix (toTensorFromBlocks (μ := μ) A) (N n))) = 1
      rw [hstart, hlength]
      exact hn
    have hsector (j : Fin b) : φ (quasiLocalIntervalObservable α
        (-(m : ℤ) - ((n - m : ℕ):ℤ)) (N n) (groundSpaceProjectionMatrix (A j) (N n))) =
        (sectorWeight φ A n j : ℂ) := by
      rw [hstart, hlength]
      exact intervalStateFunctional_projection_eq_ofReal_re φ hφ (-(n : ℤ))
        (groundSpaceProjectionMatrix (A j) (2 * n + 1))
          (isStarProjection_groundSpaceProjectionMatrix (A j) (2 * n + 1))
    have hestimate := norm_quasiLocalState_interval_sub_le_projection_compression φ hφ
      (-(m : ℤ) - ((n - m : ℕ):ℤ)) (p n) (bulkObservable X (n - m) (n - m)) (Y n)
      (isStarProjection_groundSpaceProjectionMatrix (toTensorFromBlocks (μ := μ) A) (N n))
      hsupport
    have hbulk : quasiLocalIntervalObservable α (-(m : ℤ) - ((n - m : ℕ):ℤ)) (N n)
        (bulkObservable X (n - m) (n - m)) =
        quasiLocalIntervalObservable α (-(m : ℤ)) (2 * m + 1) X :=
      SpinChain.quasiLocalIntervalObservable_bulkObservable (-(m : ℤ)) X (n - m) (n - m)
    simpa only [Y, hbulk,
      map_sum, map_smul, hsector, smul_eq_mul, mul_comm] using hestimate
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hmat)

/-- Every normalized positive quasi-local state eventually supported in the
joint finite-chain spaces of finitely many inequivalent primitive sectors
is a convex combination of their constructed states. No translation
invariance is assumed. This is the support-to-convex-hull implication used
in Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.1, lines 858--926. -/
theorem exists_convex_combination_quasiLocalExpectation_of_eventually_groundSpace_support
    (μ : Fin b → ℂ) (A : ∀ j, MPTensor α (Fin (D j))) (hμ : ∀ j, μ j ≠ 0)
    (ρ : ∀ j, Matrix (Fin (D j)) (Fin (D j)) ℂ)
    (hP : ∀ j, Kraus.HasComplementaryFixedPointGap (A j) (ρ j)) (hρ : ∀ j, (ρ j).PosDef)
    (hDistinct : ∀ i j, i ≠ j → ∀ h : D j = D i,
      ¬ GaugePhaseEquiv (h ▸ A j) (A i))
    (φ : QuasiLocalAlgebra α →L[ℂ] ℂ) (hφ : φ ∈ quasiLocalStateSpace α)
    (hSupport : ∀ᶠ n : ℕ in atTop,
      φ (quasiLocalIntervalObservable α (-(n : ℤ)) (2 * n + 1)
        (groundSpaceProjectionMatrix (toTensorFromBlocks (μ := μ) A) (2 * n + 1))) = 1) :
    ∃ w : Fin b → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      φ = ∑ j, w j • quasiLocalExpectation (A j) (hP j).norm
        (hP j).fixedPoint_psd (hP j).fixedPoint_is_fixed (hP j).trace_ne_zero := by
  obtain ⟨w, hw, hsum, heval⟩ := exists_convex_weights_of_approximate_evaluations
    (fun t : (m : ℕ) × Matrix (Fin (2 * m + 1) → α) (Fin (2 * m + 1) → α) ℂ =>
      φ (quasiLocalIntervalObservable α (-(t.1 : ℤ)) (2 * t.1 + 1) t.2))
    (fun j t => observableInsertionExpectation (A j) (ρ j) t.2)
    (sectorWeight φ A)
    (Eventually.of_forall fun n j => intervalStateFunctional_projection_mem_unitInterval
      φ hφ (-(n : ℤ)) (groundSpaceProjectionMatrix (A j) (2 * n + 1))
      (isStarProjection_groundSpaceProjectionMatrix (A j) (2 * n + 1)))
    (sectorWeight_sum_tendsto_one μ A hμ ρ hP hρ hDistinct φ hφ hSupport)
    (fun t => sectorWeight_centered_evaluation_tendsto_zero μ A hμ ρ hP hρ hDistinct
      φ hφ hSupport t.1 t.2)
  refine ⟨w, hw, hsum, ?_⟩
  refine ContinuousLinearMap.ext fun Z => ?_
  refine UniformSpace.Completion.induction_on Z
    (isClosed_eq φ.continuous (∑ j, w j • quasiLocalExpectation (A j) (hP j).norm
      (hP j).fixedPoint_psd (hP j).fixedPoint_is_fixed (hP j).trace_ne_zero).continuous) ?_
  intro Y
  induction Y using DirectLimit.induction with
  | _ Λ X =>
    change φ (quasiLocalObservable α Λ X) =
      (∑ j, w j • quasiLocalExpectation (A j) (hP j).norm
        (hP j).fixedPoint_psd (hP j).fixedPoint_is_fixed (hP j).trace_ne_zero)
          (quasiLocalObservable α Λ X)
    simp only [sum_apply, smul_apply,
      Complex.real_smul, quasiLocalExpectation_quasiLocalObservable]
    change φ (quasiLocalObservable α Λ X) = ∑ j, (w j : ℂ) *
      observableInsertionExpectation (A j) (ρ j)
        (intervalCoordinates α (-((Λ.sup Int.natAbs : ℕ) : ℤ)) (2 * Λ.sup Int.natAbs + 1)
          (localInclusion _ X))
    rw [← heval ⟨Λ.sup Int.natAbs, _⟩]
    simp only [quasiLocalIntervalObservable_apply, StarAlgEquiv.symm_apply_apply,
      quasiLocalObservable_localInclusion]
end MPSTensor

end MultiblockQuasiLocalFace

section MultiblockQuasiLocalSupport

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology BigOperators
open SpinChain
namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  {b : ℕ} {D : Fin b → ℕ} [∀ j, NeZero (D j)]

omit [∀ j, NeZero (D j)] in
/-- Every normalized sector state has expectation one on the joint weighted
MPS support projection. No primitivity is needed. Source: Nachtergaele,
arXiv:cond-mat/9410110, Section 3, finite-interval support spaces and
Theorem 1.1, lines 906--926. -/
theorem quasiLocalExpectation_toTensorFromBlocks_groundSpaceProjection_eq_one
    (μ : Fin b → ℂ) (A : ∀ j, MPTensor α (Fin (D j))) (hμ : ∀ j, μ j ≠ 0)
    (j : Fin b) (hTP : ∑ i, (A j i)ᴴ * A j i = 1)
    {ρ : Matrix (Fin (D j)) (Fin (D j)) ℂ} (hρ : ρ.PosSemidef)
    (hfix : Kraus.mapLM (A j) ρ = ρ) (htr : Matrix.trace ρ ≠ 0)
    (a : ℤ) (N : ℕ) :
    quasiLocalExpectation (A j) hTP hρ hfix htr
      (quasiLocalIntervalObservable α a N
        (groundSpaceProjectionMatrix (toTensorFromBlocks (μ := μ) A) N)) = 1 := by
  have hX : ((groundSpace (A j) N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤ LinearMap.ker
      (Matrix.toEuclideanLin
        (1 - groundSpaceProjectionMatrix (toTensorFromBlocks (μ := μ) A) N)) := by
    intro v hv
    change Matrix.toEuclideanCLM (n := Fin N → α) (𝕜 := ℂ)
      (1 - groundSpaceProjectionMatrix (toTensorFromBlocks (μ := μ) A) N) v = 0
    simp only [map_sub, map_one, groundSpaceProjectionMatrix,
      StarAlgEquiv.apply_symm_apply, sub_apply, one_apply_eq_self,
      Submodule.starProjection_eq_self_iff.mpr
        (map_groundSpace_block_le_toTensorFromBlocks μ A hμ j N hv), sub_self]
  have hzero := quasiLocalExpectation_interval_eq_zero_of_map_groundSpace_le_ker
    (A j) hTP hρ hfix htr a
    (1 - groundSpaceProjectionMatrix (toTensorFromBlocks (μ := μ) A) N) hX
  rw [map_sub, map_one, map_sub,
    (quasiLocalExpectation_isState (A j) hTP hρ hfix htr).2.1] at hzero
  exact (sub_eq_zero.mp hzero).symm

/-- A normalized positive state is supported in all nonempty joint MPS
intervals exactly when it is a convex combination of the primitive sector
states. The coefficients are derived; translation invariance is unnecessary.
Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.1,
lines 854--926, and Section 3. -/
theorem groundSpace_supported_iff_convex_combination_of_hasComplementaryFixedPointGap
    (μ : Fin b → ℂ) (A : ∀ j, MPTensor α (Fin (D j))) (hμ : ∀ j, μ j ≠ 0)
    (ρ : ∀ j, Matrix (Fin (D j)) (Fin (D j)) ℂ)
    (hP : ∀ j, Kraus.HasComplementaryFixedPointGap (A j) (ρ j)) (hρ : ∀ j, (ρ j).PosDef)
    (hDistinct : ∀ i j, i ≠ j → ∀ h : D j = D i,
      ¬ GaugePhaseEquiv (h ▸ A j) (A i))
    (φ : QuasiLocalAlgebra α →L[ℂ] ℂ) (hφ : φ ∈ quasiLocalStateSpace α) :
    (∀ (a : ℤ) (N : ℕ), 0 < N → φ (quasiLocalIntervalObservable α a N
      (groundSpaceProjectionMatrix (toTensorFromBlocks (μ := μ) A) N)) = 1) ↔
      ∃ w : Fin b → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
        φ = ∑ j, w j • quasiLocalExpectation (A j) (hP j).norm
          (hP j).fixedPoint_psd (hP j).fixedPoint_is_fixed (hP j).trace_ne_zero := by
  constructor
  · exact fun hSupport =>
      exists_convex_combination_quasiLocalExpectation_of_eventually_groundSpace_support
        μ A hμ ρ hP hρ hDistinct φ hφ
        (Filter.Eventually.of_forall fun n => hSupport (-(n : ℤ)) (2 * n + 1) (by omega))
  · rintro ⟨w, hw, hsum, rfl⟩ a N hN
    simp only [sum_apply, smul_apply,
      quasiLocalExpectation_toTensorFromBlocks_groundSpaceProjection_eq_one μ A hμ]
    simp only [← Finset.sum_smul, hsum, one_smul]

/-- The pure states supported in all nonempty joint MPS intervals are
precisely the constructed primitive sector states. Purity is taken among all
states. Source: Nachtergaele, arXiv:cond-mat/9410110,
lines 854--887 and 1469--1482, and Theorem 1.1. -/
theorem isPure_groundSpace_supported_iff_sector_of_hasComplementaryFixedPointGap
    (μ : Fin b → ℂ) (A : ∀ j, MPTensor α (Fin (D j))) (hμ : ∀ j, μ j ≠ 0)
    (ρ : ∀ j, Matrix (Fin (D j)) (Fin (D j)) ℂ)
    (hP : ∀ j, Kraus.HasComplementaryFixedPointGap (A j) (ρ j)) (hρ : ∀ j, (ρ j).PosDef)
    (hDistinct : ∀ i j, i ≠ j → ∀ h : D j = D i,
      ¬ GaugePhaseEquiv (h ▸ A j) (A i))
    (φ : QuasiLocalAlgebra α →L[ℂ] ℂ) :
    ((∀ (a : ℤ) (N : ℕ), 0 < N → φ (quasiLocalIntervalObservable α a N
      (groundSpaceProjectionMatrix (toTensorFromBlocks (μ := μ) A) N)) = 1) ∧
      IsPureQuasiLocalState α φ) ↔
      ∃ j, φ = quasiLocalExpectation (A j) (hP j).norm
        (hP j).fixedPoint_psd (hP j).fixedPoint_is_fixed (hP j).trace_ne_zero := by
  constructor
  · rintro ⟨hSupport, hPure⟩
    obtain ⟨w, hw, hsum, hdecomp⟩ :=
      (groundSpace_supported_iff_convex_combination_of_hasComplementaryFixedPointGap
        μ A hμ ρ hP hρ hDistinct φ hPure.1).mp hSupport
    exact exists_eq_of_isPureQuasiLocalState_of_finite_decomposition φ hPure
      (fun j => quasiLocalExpectation (A j) (hP j).norm (hP j).fixedPoint_psd
        (hP j).fixedPoint_is_fixed (hP j).trace_ne_zero)
      (fun j => quasiLocalExpectation_isState (A j) (hP j).norm
        (hP j).fixedPoint_psd (hP j).fixedPoint_is_fixed (hP j).trace_ne_zero)
      w hw hsum hdecomp
  · rintro ⟨j, rfl⟩
    exact ⟨fun a N _ =>
      quasiLocalExpectation_toTensorFromBlocks_groundSpaceProjection_eq_one μ A hμ j
        (hP j).norm (hP j).fixedPoint_psd (hP j).fixedPoint_is_fixed
        (hP j).trace_ne_zero a N,
      TNLean.MPS.ParentHamiltonian.isPureQuasiLocalState_quasiLocalExpectation (hP j) (hρ j)⟩
end MPSTensor

end MultiblockQuasiLocalSupport
