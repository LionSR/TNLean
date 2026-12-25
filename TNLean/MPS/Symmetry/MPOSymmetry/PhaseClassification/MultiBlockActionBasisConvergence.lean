/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolSpectralReduction
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockBlockPermutation
public import TNLean.MPS.Tensor.Overlap
public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import QICLean.Analysis.Projection.PosSemidefSupport
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolSequenceStability
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionPointwiseSpectralBasis
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockMultiplicityLocking
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.CanonicalForm.Periodic.Overlap.PeriodicRayUnitOverlap
import TNLean.MPS.Operator.Boundary.BoundaryDecompositionIntertwining
import TNLean.MPS.Symmetry.ContinuousFamily.SupportPeriodicDecomposition
import TNLean.MPS.Symmetry.MPOSymmetry.OperatorInstances
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockLimitBlockMatching
import TNLean.MPS.Transfer.Irreducible.PerronGauge
import TNLean.MPS.Transfer.Primitivity.ImpliesStronglyIrreducible
import TNLean.MPS.Transfer.Spectrum.MPVOverlapTrace
import TNLean.Tactic.MatrixReciprocalSmul
import QICLean.Channel.FixedPoint.Stationary.SupportInvariance
import QICLean.Kraus.MixedMap.Gap

/-!
# Multi-block action fixed-point basis convergence

Constructs the convergent regauged multi-block action maps `(Vhat n, What n)` and dual right fixed
basis `w₀` for a convergent sequence of unital normal multi-block MPS ground-space tensors:

1. `fixedPoint_of_exact_multiBlock_action`: right/left fixed-point and trace-biorthogonality
   equations for exact multi-block biorthogonal action maps `(VA, WA)` on unital tensors.
2. `finrank_eigenspace_mixedMapLM_actTensor`: for normal, pairwise inequivalent unital blocks the
   right fixed space of `Kraus.mixedMapLM (actTensor (O a) (A x)) (A y)` has dimension `M a x y`.
3. `tendsto_norm_mpvState_sub_compression_zero`: the transient-corner residual
   `‖mpvState b N - mpvState C N‖` vanishes as `N → ∞` for any unital limit tensor `b` with simple
   unit eigenvalue and non-unit transfer spectrum strictly inside the open unit disk.
4. `exists_regauged_multiBlockActionBasis_tendsto`: given convergent unital normal blocks
   `B n x → b x` with stationary densities `σs n x → τ x`, exact action decompositions
   `(VA n, WA n)` of multiplicity `permuteMultiplicity σ M₀`, and support compressions `C x`
   `A₀ (σ x)` along a phase-locked bijection `σ : Equiv.Perm (Fin s)`, constructs invertible
   multiplicity gauges `G n` and dual right fixed matrices `w₀` such that the regauged synthesis
   maps converge to `w₀`, the density-weighted regauged analysis maps converge to the support-lifted
   left fixed points `Lsupp`, and the exact multi-block word-sandwiched reduction identity holds for
   every nonempty word.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §5 (lines 517–605, 1551–1650).
-/

@[expose] public section

noncomputable section

open Filter Topology MPOTensor MPSTensor MPTensor
open TNLean.MPS.LSymbolSpectralReduction
open TNLean.MPS.LSymbolSequenceStability
open scoped BigOperators Matrix ComplexOrder MatrixOrder InnerProductSpace Kronecker
open scoped Matrix.Norms.Operator

namespace MPSTensor.MPOSymmetry

open TNLean.MPS.LSymbolSequenceStability (tendsto_actTensor tendsto_evalWord
  tendsto_matrix_conjTranspose tendsto_matrix_mul tendsto_matrix_trace)

/-! ### Exact multi-block action fixed-point equations and transient residual vanishing -/

/-- For unital blocks `A` with trace-one adjoint stationary densities `ρ`, any exact multi-block
biorthogonal action decomposition `(VA, WA)` yields right fixed points `WA a x y μ` of
`Kraus.mixedMapLM (actTensor (O a) (A x)) (A y)`, density-weighted left fixed points
`ρ y * VA a x y μ` of `mixedAdjMapLM (actTensor (O a) (A x)) (A y)`, and trace biorthogonality. -/
theorem fixedPoint_of_exact_multiBlock_action {d r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
    {M : Fin r → Fin s → Fin s → ℕ} {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {A : ∀ x : Fin s, MPSTensor d (D x)} (hAU : ∀ y, Kraus.IsUnital (A y))
    {ρ : ∀ y : Fin s, Matrix (Fin (D y)) (Fin (D y)) ℂ}
    (hρTr : ∀ y, (ρ y).trace = 1) (hρFix : ∀ y, Kraus.adjointMap (A y) (ρ y) = ρ y)
    {VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hAct : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
    (a : Fin r) (x y : Fin s) :
    (∀ μ, Kraus.mixedMapLM (actTensor (O a) (A x)) (A y) (WA a x y μ) = WA a x y μ) ∧
    (∀ μ, mixedAdjMapLM (actTensor (O a) (A x)) (A y) (ρ y * VA a x y μ) = ρ y * VA a x y μ) ∧
    (∀ μ ν, Matrix.trace ((ρ y * VA a x y μ) * WA a x y ν) = if μ = ν then 1 else 0) := by
  refine ⟨fun μ ↦ ?_, fun μ ↦ ?_, fun μ ν ↦ ?_⟩
  · simp only [Kraus.mixedMapLM_apply]
    calc ∑ i, actTensor (O a) (A x) i * WA a x y μ * (A y i)ᴴ
        = ∑ i, WA a x y μ * (A y i * (A y i)ᴴ) := Finset.sum_congr rfl fun i _ ↦ by
            rw [(hAct a x).letter_mul_synthesis ⟨y, μ⟩ i, Matrix.mul_assoc]
      _ = WA a x y μ * (∑ i, A y i * (A y i)ᴴ) := (Matrix.mul_sum _ _ _).symm
      _ = WA a x y μ := by rw [show ∑ i, A y i * (A y i)ᴴ = 1 from hAU y, Matrix.mul_one]
  · simp only [mixedAdjMapLM_apply]
    calc ∑ i, (A y i)ᴴ * (ρ y * VA a x y μ) * actTensor (O a) (A x) i
        = ∑ i, ((A y i)ᴴ * ρ y * A y i) * VA a x y μ := Finset.sum_congr rfl fun i _ ↦ by
            calc (A y i)ᴴ * (ρ y * VA a x y μ) * actTensor (O a) (A x) i
                = (A y i)ᴴ * ρ y * (VA a x y μ * actTensor (O a) (A x) i) := by
                  simp only [Matrix.mul_assoc]
              _ = ((A y i)ᴴ * ρ y * A y i) * VA a x y μ := by
                  rw [(hAct a x).analysis_mul_letter ⟨y, μ⟩ i]; simp only [Matrix.mul_assoc]
      _ = (∑ i, (A y i)ᴴ * ρ y * A y i) * VA a x y μ := (Matrix.sum_mul _ _ _).symm
      _ = ρ y * VA a x y μ := by rw [show ∑ i, (A y i)ᴴ * ρ y * A y i = ρ y from hρFix y]
  · rw [Matrix.mul_assoc]
    by_cases h : μ = ν
    · subst h; simp [(hAct a x).retract ⟨y, μ⟩, hρTr y]
    · have hne : (⟨y, μ⟩ : (z : Fin s) × Fin (M a x z)) ≠ ⟨y, ν⟩ :=
        fun h0 ↦ h (by simpa using h0)
      simp [(hAct a x).orthogonal ⟨y, μ⟩ ⟨y, ν⟩ hne, h]

/-- For unital normal pairwise gauge-phase-inequivalent blocks, the fixed space of the mixed
transfer map of `O a · A x` with `A y` is spanned by the synthesis maps `WA a x y μ`, so its
dimension is the multiplicity `M a x y`. A fixed point `X` is the sum of `W * (V * X)` over the
summands of the exact action, and each `V * X` is a fixed point of the mixed transfer map of two
blocks: it vanishes for different blocks and is scalar for equal ones. -/
theorem finrank_eigenspace_mixedMapLM_actTensor {d r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
    (hD : ∀ y, 0 < D y) {M : Fin r → Fin s → Fin s → ℕ} {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {A : ∀ x : Fin s, MPSTensor d (D x)} (hAN : ∀ y, Kraus.IsNormal (A y))
    (hAU : ∀ y, Kraus.IsUnital (A y)) (hSep : BlocksNotGaugePhaseEquiv A)
    {VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hAct : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
    (a : Fin r) (x y : Fin s) :
    Module.finrank ℂ (Module.End.eigenspace
      (Kraus.mixedMapLM (actTensor (O a) (A x)) (A y)) 1) = M a x y := by
  have : ∀ z, NeZero (D z) := fun z ↦ ⟨(hD z).ne'⟩
  have hWfix : ∀ μ, Kraus.mixedMapLM (actTensor (O a) (A x)) (A y) (WA a x y μ) = WA a x y μ :=
    fun μ ↦ by
      rw [Kraus.mixedMapLM_apply]
      simp_rw [(hAct a x).letter_mul_synthesis ⟨y, μ⟩, Matrix.mul_assoc]
      rw [← Matrix.mul_sum, show ∑ i, A y i * (A y i)ᴴ = 1 from hAU y, Matrix.mul_one]
  have hVW : ∀ μ ν, VA a x y μ * WA a x y ν = if μ = ν then 1 else 0 := fun μ ν ↦ by
    split_ifs with hμν
    · subst hμν; exact (hAct a x).retract ⟨y, μ⟩
    · exact (hAct a x).orthogonal ⟨y, μ⟩ ⟨y, ν⟩ fun h0 ↦ hμν (by simpa using h0)
  have hli : LinearIndependent ℂ (WA a x y) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg μ
    have h1 := congrArg (VA a x y μ * ·) hg
    simp only [Matrix.mul_sum, Matrix.mul_smul, hVW, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Matrix.mul_zero] at h1
    simpa using congrFun (congrFun h1 ⟨0, hD y⟩) ⟨0, hD y⟩
  have hspan : Module.End.eigenspace (Kraus.mixedMapLM (actTensor (O a) (A x)) (A y)) 1 =
      Submodule.span ℂ (Set.range (WA a x y)) := by
    refine le_antisymm (fun X hX ↦ ?_) (Submodule.span_le.mpr ?_)
    · rw [Module.End.mem_eigenspace_iff, one_smul] at hX
      have hVfix : ∀ q : (z : Fin s) × Fin (M a x z),
          Kraus.mixedMapLM (A q.1) (A y) (VA a x q.1 q.2 * X) = VA a x q.1 q.2 * X := fun q ↦ by
        conv_rhs => rw [← hX]
        simp only [Kraus.mixedMapLM_apply, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Matrix.mul_assoc (A q.1 i), ← (hAct a x).analysis_mul_letter q i]
        simp only [Matrix.mul_assoc]
      have hXsum : X = ∑ q : (z : Fin s) × Fin (M a x z),
          WA a x q.1 q.2 * (VA a x q.1 q.2 * X) := by
        conv_lhs => rw [← hX]
        conv_rhs => enter [2, q]; rw [← hVfix q]
        simp only [Kraus.mixedMapLM_apply, Matrix.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(hAct a x).letter i]
        simp only [Matrix.sum_mul, Matrix.mul_assoc]
      rw [hXsum]
      refine Submodule.sum_mem _ fun ⟨z, μ⟩ _ ↦ ?_
      by_cases hzy : z = y
      · subst hzy
        obtain ⟨c, hc⟩ := fixed_eq_scalar_of_isIrreducibleFamily_unital (A z)
          (isIrreducibleFamily_of_isNormal _ (hAN z))
          (by simpa using Kraus.map_one_of_isUnital _ (hAU z)) (VA a x z μ * X)
          (by simpa only [Kraus.mapLM_apply, Kraus.map_apply, Kraus.mixedMapLM_apply]
            using hVfix ⟨z, μ⟩)
        rw [hc, Matrix.mul_smul, Matrix.mul_one]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨μ, rfl⟩)
      · have hrad := mixedMapSpectralRadius_lt_one_of_not_gaugePhase_unital (hAN y) (hAU y)
          (hAN z) (hAU z) fun hd hGP ↦ hSep y z (Ne.symm hzy) hd hGP
        have hpow : ∀ n : ℕ, (Kraus.mixedMapLM (A z) (A y) ^ n) (VA a x z μ * X) =
            VA a x z μ * X := fun n ↦ by
          rw [pow_apply_eq_iterate]; exact Function.IsFixedPt.iterate (hVfix ⟨z, μ⟩) n
        have h0 := Kraus.mixedMapLM_pow_tendsto_zero_of_spectralRadius_lt_one (A z) (A y) hrad
          (VA a x z μ * X)
        simp only [hpow] at h0
        rw [tendsto_const_nhds_iff.mp h0, Matrix.mul_zero]; exact Submodule.zero_mem _
    · rintro _ ⟨μ, rfl⟩
      exact Module.End.mem_eigenspace_iff.mpr (by rw [hWfix μ, one_smul])
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- Vanishing of the periodic-MPV transient corner `‖mpvState b N - mpvState C N‖ → 0` for a
unital tensor `b` with simple unit transfer eigenvalue, non-unit spectrum bounded by `q < 1`, and
stationary support compression `C i = Kᴴ * b i * K`. -/
theorem tendsto_norm_mpvState_sub_compression_zero {d k E : ℕ} [NeZero k]
    {b : MPSTensor d k} (hbU : Kraus.IsUnital b)
    (hbDim : Module.finrank ℂ (Module.End.eigenspace (Kraus.mapLM b) 1) = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbSpec : ∀ z ∈ spectrum ℂ (Kraus.mapLM b), z ≠ 1 → ‖z‖ ≤ q)
    {τ : Matrix (Fin k) (Fin k) ℂ} (hτPSD : τ.PosSemidef) (hτTr : τ.trace = 1)
    (hτFix : Kraus.adjointMap b τ = τ)
    {K : Matrix (Fin k) (Fin E) ℂ} (hK : K.IsIsometry) (hSupport : K * Kᴴ = hτPSD.supportProj)
    {C : MPSTensor d E} (hC : ∀ i, C i = Kᴴ * b i * K) :
    Tendsto (fun N : ℕ ↦ ‖mpvState b N - mpvState C N‖) atTop (𝓝 0) := by
  have hInv := Kraus.lowerZero_of_posSemidef_fixedPoint (fun i ↦ (b i)ᴴ) τ hτPSD
    (by simpa only [Kraus.map_apply, Matrix.conjTranspose_conjTranspose,
      Kraus.adjointMap_apply] using hτFix)
  have hP : IsOrthogonalProjection (K * Kᴴ) := by
    simpa only [← hSupport] using hInv.1
  have hUpper : ∀ i, (K * Kᴴ) * b i * (1 - K * Kᴴ) = 0 := fun i ↦ by
    simpa only [← hSupport, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.mul_assoc] using congrArg Matrix.conjTranspose (hInv.2 i)
  have hPne : K * Kᴴ ≠ 0 := by
    rw [hSupport]
    exact hτPSD.supportProj_ne_zero_of_ne_zero fun h0 ↦ by
      rw [h0, Matrix.trace_zero] at hτTr; exact zero_ne_one hτTr
  have hR := norm_mpvState_transientCorner_tendsto_zero_of_transfer_spectrum b hbU hbDim
    (K * Kᴴ) hP hPne hUpper q hq0 hq1 hbSpec
  refine hR.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  congr 1; apply PiLp.ext; intro s₀
  have h1 := mpv_eq_compression_add_transient_of_upperZero b C K hK hC hUpper hN s₀
  simp only [PiLp.sub_apply, mpvState_apply, h1, add_sub_cancel_left]

/-! ### Auxiliary matrix-convergence and intertwining lemmas -/

theorem evalWord_intertwine_left {α : Type*} {D₁ D₂ : ℕ}
    (B : MPTensor α (Fin D₁)) (C : MPTensor α (Fin D₂)) (P : Matrix (Fin D₂) (Fin D₁) ℂ)
    (h : ∀ i, P * B i = C i * P) (w : List α) :
    P * Kraus.evalWord B w = Kraus.evalWord C w * P :=
  (Kraus.evalWord_intertwine C B P (fun i ↦ (h i).symm) w).symm

/-- Compressing a nonempty word between two members of a biorthogonal decomposition gives the word
of the block on the diagonal and zero off it. -/
theorem evalWord_sandwiched {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℕ} {D' : ι → ℕ} {B : MPTensor α (Fin D)} {C : ∀ i, MPTensor α (Fin (D' i))}
    {V : ∀ i, Matrix (Fin (D' i)) (Fin D) ℂ} {W : ∀ i, Matrix (Fin D) (Fin (D' i)) ℂ}
    (h : IsBiorthogonalDecomposition B C V W) (i j : ι) {w : List α} (hw : w ≠ []) :
    V i * Kraus.evalWord B w * W j =
      if hij : i = j then hij ▸ Kraus.evalWord (C i) w else 0 := by
  rw [h.evalWord w hw, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single i]
  · rw [← Matrix.mul_assoc (V i), ← Matrix.mul_assoc (V i), h.retract i, Matrix.one_mul,
      Matrix.mul_assoc]
    split_ifs with hij
    · subst hij; rw [h.retract i, Matrix.mul_one]
    · rw [h.orthogonal i j hij, Matrix.mul_zero]
  · intro k _ hki
    rw [← Matrix.mul_assoc (V i), ← Matrix.mul_assoc (V i), h.orthogonal i k hki.symm,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem ab_li_of_tr_pair {p q m : ℕ} {U : Fin m → Matrix (Fin p) (Fin q) ℂ}
    {W : Fin m → Matrix (Fin q) (Fin p) ℂ}
    (h : ∀ μ ν, Matrix.trace (U μ * W ν) = if μ = ν then 1 else 0) :
    LinearIndependent ℂ U ∧ LinearIndependent ℂ W := by
  refine ⟨Fintype.linearIndependent_iff.mpr fun g hg μ ↦ ?_,
    Fintype.linearIndependent_iff.mpr fun g hg μ ↦ ?_⟩
  · have h0 := congrArg (fun X ↦ Matrix.trace (X * W μ)) hg
    rw [Matrix.zero_mul, Matrix.trace_zero, Matrix.sum_mul, Matrix.trace_sum] at h0
    simpa only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, h, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h0
  · have h0 := congrArg (fun X ↦ Matrix.trace (U μ * X)) hg
    rw [Matrix.mul_zero, Matrix.trace_zero, Matrix.mul_sum, Matrix.trace_sum] at h0
    simpa only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, h, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using h0

/-- An exact action on tensors gives the action of the periodic operators on the periodic vectors,
with the multiplicities as coefficients. -/
theorem mpo_mulVec_mpv_of_exact_action {d r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
    {M : Fin r → Fin s → Fin s → ℕ} {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {A : ∀ x : Fin s, MPSTensor d (D x)}
    {VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hAct : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
    (a : Fin r) (x : Fin s) {N : ℕ} (hN : 0 < N) :
    mpo (O a) N *ᵥ (fun s₀ : Fin N → Fin d ↦ mpv (A x) s₀) =
      ∑ y : Fin s, (M a x y : ℂ) • fun s₀ : Fin N → Fin d ↦ mpv (A y) s₀ := by
  ext s₀; rw [congrFun (mpo_mulVec_mpv (O a) (A x) N) s₀]
  have hne : List.ofFn s₀ ≠ [] := by rw [Ne, List.ofFn_eq_nil_iff]; omega
  simp only [mpv, coeff, (hAct a x).evalWord _ hne, Matrix.trace_sum, Fintype.sum_sigma,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  calc ∑ μ : Fin (M a x y), Matrix.trace (WA a x y μ * Kraus.evalWord (A y) (List.ofFn s₀) *
          VA a x y μ)
      = ∑ _μ : Fin (M a x y), Matrix.trace (Kraus.evalWord (A y) (List.ofFn s₀)) :=
        Finset.sum_congr rfl fun μ _ ↦ by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hAct a x).retract ⟨y, μ⟩, Matrix.one_mul]
    _ = (M a x y : ℂ) * Matrix.trace (Kraus.evalWord (A y) (List.ofFn s₀)) := by simp

/-! ### Multi-block regauged action-basis convergence and word-sandwiched reduction -/

/-- The exact action identity of the periodic operator on matrix product vectors passes to the
limit tensors. -/
private theorem ab_mpo_mulVec_mpv_of_tendsto {d s χ N : ℕ} {k : Fin s → ℕ} (O : MPOTensor d χ)
    {B : ℕ → ∀ x : Fin s, MPSTensor d (k x)} {b : ∀ x : Fin s, MPSTensor d (k x)}
    (hB : ∀ x, Tendsto (fun n ↦ B n x) atTop (𝓝 (b x))) (m : Fin s → ℕ) (x : Fin s)
    (hex : ∀ n, mpo O N *ᵥ (fun s₀ : Fin N → Fin d ↦ mpv (B n x) s₀) =
      ∑ y : Fin s, (m y : ℂ) • fun s₀ ↦ mpv (B n y) s₀) :
    mpo O N *ᵥ (fun s₀ : Fin N → Fin d ↦ mpv (b x) s₀) =
      ∑ y : Fin s, (m y : ℂ) • fun s₀ ↦ mpv (b y) s₀ := by
  ext s₀
  have hL : Tendsto (fun n ↦ (mpo O N *ᵥ fun t ↦ mpv (B n x) t) s₀) atTop
      (𝓝 ((mpo O N *ᵥ fun t ↦ mpv (b x) t) s₀)) := by
    simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum _ fun t _ ↦
      tendsto_const_nhds.mul (tendsto_matrix_trace (tendsto_evalWord (hB x) (List.ofFn t)))
  have hR : Tendsto (fun n ↦ (∑ y : Fin s, (m y : ℂ) • fun t ↦ mpv (B n y) t) s₀) atTop
      (𝓝 ((∑ y : Fin s, (m y : ℂ) • fun t ↦ mpv (b y) t) s₀)) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact tendsto_finsetSum _ fun y _ ↦
      tendsto_const_nhds.mul (tendsto_matrix_trace (tendsto_evalWord (hB y) (List.ofFn s₀)))
  exact tendsto_nhds_unique (hL.congr fun n ↦ congrFun (hex n) s₀) hR

/-- If two normalized periodic states are asymptotically close to two states with vanishing
overlap, then their own overlap vanishes asymptotically. -/
private theorem ab_mpvOverlap_tendsto_zero_of_close {d k₁ k₂ e₁ e₂ : ℕ}
    {b₁ : MPSTensor d k₁} {b₂ : MPSTensor d k₂} {c₁ : MPSTensor d e₁} {c₂ : MPSTensor d e₂}
    (hS₁ : Tendsto (fun N ↦ ‖mpvState b₁ N - mpvState c₁ N‖) atTop (𝓝 0))
    (hS₂ : Tendsto (fun N ↦ ‖mpvState b₂ N - mpvState c₂ N‖) atTop (𝓝 0))
    (hN₁ : Tendsto (fun N ↦ ‖mpvState b₁ N‖) atTop (𝓝 1))
    (hN₂ : Tendsto (fun N ↦ ‖mpvState b₂ N‖) atTop (𝓝 1))
    (hCov : Tendsto (fun N ↦ mpvOverlap c₁ c₂ N) atTop (𝓝 0)) :
    Tendsto (fun N ↦ mpvOverlap b₁ b₂ N) atTop (𝓝 0) := by
  have hNormC : Tendsto (fun N ↦ ‖mpvState c₂ N‖) atTop (𝓝 1) := by
    have h1 := hN₂.sub hS₂; rw [sub_zero] at h1
    have h2 := hN₂.add hS₂; rw [add_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
      (fun N ↦ by linarith [norm_sub_norm_le (mpvState b₂ N) (mpvState c₂ N)])
      (fun N ↦ by linarith [norm_sub_norm_le (mpvState c₂ N) (mpvState b₂ N),
        norm_sub_rev (mpvState b₂ N) (mpvState c₂ N)])
  have hInnerEq : ∀ {m₁ m₂ : ℕ} (T₁ : MPSTensor d m₁) (T₂ : MPSTensor d m₂) (N : ℕ),
      mpvOverlap T₁ T₂ N = ⟪mpvState T₂ N, mpvState T₁ N⟫_ℂ := fun T₁ T₂ N ↦ by
    simp only [mpvOverlap, PiLp.inner_apply, mpvState_apply, RCLike.inner_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.star_def, mul_comm]
  have hE1 : Tendsto (fun N ↦ ⟪mpvState b₂ N - mpvState c₂ N, mpvState b₁ N⟫_ℂ)
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun N ↦ norm_inner_le_norm (𝕜 := ℂ) _ _)
      (by simpa only [zero_mul] using hS₂.mul hN₁)
  have hE2 : Tendsto (fun N ↦ ⟪mpvState c₂ N, mpvState b₁ N - mpvState c₁ N⟫_ℂ)
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun N ↦ norm_inner_le_norm (𝕜 := ℂ) _ _)
      (by simpa only [mul_zero] using hNormC.mul hS₁)
  have hTot := (hE1.add hE2).add hCov; simp only [add_zero] at hTot
  exact hTot.congr fun N ↦ by
    rw [hInnerEq b₁ b₂ N, hInnerEq c₁ c₂ N, inner_sub_left, inner_sub_right]; ring

/-- Conjugating a left fixed point of a compressed mixed adjoint map by intertwining isometries
gives a left fixed point of the uncompressed mixed adjoint map. -/
private theorem ab_mixedAdjMapLM_conj_fixed {α : Type*} [Fintype α] {p q p' q' : ℕ}
    {T : MPTensor α (Fin p)} {S : MPTensor α (Fin q)} {Tc : MPTensor α (Fin p')}
    {Sc : MPTensor α (Fin q')} {Ky : Matrix (Fin q) (Fin q') ℂ} {J : Matrix (Fin p') (Fin p) ℂ}
    (hS : ∀ i, (S i)ᴴ * Ky = Ky * (Sc i)ᴴ) (hJ : ∀ i, J * T i = Tc i * J)
    {Z : Matrix (Fin q') (Fin p') ℂ} (hZ : mixedAdjMapLM Tc Sc Z = Z) :
    mixedAdjMapLM T S (Ky * Z * J) = Ky * Z * J := by
  simp only [mixedAdjMapLM_apply]
  calc ∑ i, (S i)ᴴ * (Ky * Z * J) * T i = ∑ i, Ky * ((Sc i)ᴴ * Z * Tc i) * J :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (S i)ᴴ Ky, hS i, hJ i]
          simp only [Matrix.mul_assoc]
    _ = Ky * (∑ i, (Sc i)ᴴ * Z * Tc i) * J := by rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = Ky * Z * J := by rw [← mixedAdjMapLM_apply, hZ]

/-- The trace pairing is unchanged by conjugating both factors with an isometry and a pair of
one-sided inverse matrices. -/
private theorem ab_trace_conj_isometry {p q p' q' : ℕ} {Ky : Matrix (Fin q) (Fin q') ℂ}
    (hKy : Kyᴴ * Ky = 1) {J : Matrix (Fin p') (Fin p) ℂ} {J' : Matrix (Fin p) (Fin p') ℂ}
    (hJ : J * J' = 1) (X : Matrix (Fin q') (Fin p') ℂ) (Y : Matrix (Fin p') (Fin q') ℂ) :
    Matrix.trace ((Ky * X * J) * (J' * Y * Kyᴴ)) = Matrix.trace (X * Y) := by
  rw [show (Ky * X * J) * (J' * Y * Kyᴴ) = (Ky * (X * J * J' * Y)) * Kyᴴ by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, ← Matrix.mul_assoc Kyᴴ Ky, hKy,
    Matrix.one_mul, Matrix.mul_assoc X J J', hJ, Matrix.mul_one]

/-- Removing the support isometry and the positive density from a support-lifted left fixed
point sandwiched around an intertwined word. -/
private theorem ab_support_lift_cancel {α : Type*} {p p' q q' r : ℕ}
    {P : Matrix (Fin q') (Fin q') ℂ} (hP : P⁻¹ * P = 1) {Kz : Matrix (Fin q) (Fin q') ℂ}
    (hKz : Kzᴴ * Kz = 1) {J : Matrix (Fin p') (Fin p) ℂ} {T : MPTensor α (Fin p)}
    {Tc : MPTensor α (Fin p')} (hJ : ∀ i, J * T i = Tc i * J)
    (V : Matrix (Fin q') (Fin p') ℂ) (w : Matrix (Fin p) (Fin r) ℂ) (u : List α) :
    P⁻¹ * Kzᴴ * (Kz * (P * V) * J * Kraus.evalWord T u * w) =
      V * Kraus.evalWord Tc u * (J * w) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Kzᴴ Kz, hKz, Matrix.one_mul, ← Matrix.mul_assoc P⁻¹ P, hP,
    Matrix.one_mul, ← Matrix.mul_assoc J, evalWord_intertwine_left _ _ _ hJ u]
  simp only [Matrix.mul_assoc]

/-- Regauged convergence of exact left and right fixed bases of convergent mixed maps: the
fixed right bases regauged by the inverse pairing matrix converge to the dual right basis, and
the fixed left bases regauged by the pairing matrix converge to the limit left basis. -/
private theorem ab_regauged_fixedBasis_pair_tendsto {α : Type*} [Fintype α] {p q m : ℕ}
    {T : ℕ → MPTensor α (Fin p)} {T₀ : MPTensor α (Fin p)} (hT : Tendsto T atTop (𝓝 T₀))
    {S : ℕ → MPTensor α (Fin q)} {S₀ : MPTensor α (Fin q)} (hS : Tendsto S atTop (𝓝 S₀))
    (hMult : (Kraus.mixedMapLM T₀ S₀).charpoly.rootMultiplicity 1 = m)
    {L : Fin m → Matrix (Fin q) (Fin p) ℂ} (hLfix : ∀ μ, mixedAdjMapLM T₀ S₀ (L μ) = L μ)
    {w₀ : Fin m → Matrix (Fin p) (Fin q) ℂ}
    (hw₀fix : ∀ μ, Kraus.mixedMapLM T₀ S₀ (w₀ μ) = w₀ μ)
    (hpair : ∀ μ ν, Matrix.trace (L μ * w₀ ν) = if μ = ν then 1 else 0)
    {W : ℕ → Fin m → Matrix (Fin p) (Fin q) ℂ} {V : ℕ → Fin m → Matrix (Fin q) (Fin p) ℂ}
    (hWfix : ∀ n μ, Kraus.mixedMapLM (T n) (S n) (W n μ) = W n μ)
    (hVfix : ∀ n μ, mixedAdjMapLM (T n) (S n) (V n μ) = V n μ)
    (hVW : ∀ n μ ν, Matrix.trace (V n μ * W n ν) = if μ = ν then 1 else 0) :
    let Cm : ℕ → Matrix (Fin m) (Fin m) ℂ := fun n μ ν ↦ Matrix.trace (L μ * W n ν)
    (∀ᶠ n in atTop, IsUnit (Cm n)) ∧
      (∀ μ, Tendsto (fun n ↦ ∑ ν, (Cm n)⁻¹ ν μ • W n ν) atTop (𝓝 (w₀ μ))) ∧
      (∀ μ, Tendsto (fun n ↦ ∑ ν, Cm n μ ν • V n ν) atTop (𝓝 (L μ))) := by
  intro Cm
  let φ : Fin m → (Matrix (Fin p) (Fin q) ℂ →ₗ[ℂ] ℂ) :=
    fun μ ↦
      { toFun := fun X ↦ Matrix.trace (L μ * X)
        map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }
  have hWconv := tendsto_regauged_fixedBasis_matrix_entrywise
    (fun n ↦ Kraus.mixedMapLM (T n) (S n)) (Kraus.mixedMapLM T₀ S₀)
    (fun X i j ↦ by
      simp only [Kraus.mixedMapLM_apply, Matrix.sum_apply]
      exact tendsto_finsetSum _ fun r _ ↦
        tendsto_matrix_entry (tendsto_matrix_mul (tendsto_matrix_mul (tendsto_pi_nhds.mp hT r)
          tendsto_const_nhds) (tendsto_matrix_conjTranspose (tendsto_pi_nhds.mp hS r))) i j)
    hMult w₀ hw₀fix φ
    (fun μ ↦ LinearMap.ext fun X ↦ by
      change Matrix.trace (L μ * Kraus.mixedMapLM _ _ X) = Matrix.trace (L μ * X)
      rw [trace_mul_mixedMapLM, hLfix μ])
    hpair W (fun n ↦ (ab_li_of_tr_pair (hVW n)).2) hWfix
  let ψ : Fin m → (Matrix (Fin q) (Fin p) ℂ →ₗ[ℂ] ℂ) :=
    fun ν ↦
      { toFun := fun Y ↦ Matrix.trace (Y * w₀ ν)
        map_add' := fun X Y ↦ by rw [Matrix.add_mul, Matrix.trace_add]
        map_smul' := fun c X ↦ by rw [Matrix.smul_mul, Matrix.trace_smul]; rfl }
  have hLconv := tendsto_regauged_fixedBasis_matrix_entrywise
    (fun n ↦ mixedAdjMapLM (T n) (S n)) (mixedAdjMapLM T₀ S₀)
    (fun Y i j ↦ by
      simp only [mixedAdjMapLM_apply, Matrix.sum_apply]
      exact tendsto_finsetSum _ fun r _ ↦
        tendsto_matrix_entry (tendsto_matrix_mul (tendsto_matrix_mul
          (tendsto_matrix_conjTranspose (tendsto_pi_nhds.mp hS r)) tendsto_const_nhds)
          (tendsto_pi_nhds.mp hT r)) i j)
    (by rw [mixedAdjMapLM_charpoly_eq, hMult]) L hLfix ψ
    (fun ν ↦ LinearMap.ext fun Y ↦ by
      change Matrix.trace (mixedAdjMapLM _ _ Y * w₀ ν) = Matrix.trace (Y * w₀ ν)
      rw [← trace_mul_mixedMapLM, hw₀fix ν])
    (fun ν μ ↦ by
      change Matrix.trace (L μ * w₀ ν) = if ν = μ then 1 else 0
      rw [hpair μ ν]; simp [eq_comm])
    V (fun n ↦ (ab_li_of_tr_pair (hVW n)).1) hVfix
  let Dmat : ℕ → Matrix (Fin m) (Fin m) ℂ := fun n ν μ ↦ Matrix.trace (V n μ * w₀ ν)
  have hWpi : ∀ μ, Tendsto (fun n ↦ ∑ ν, (Cm n)⁻¹ ν μ • W n ν) atTop (𝓝 (w₀ μ)) :=
    fun μ ↦ tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hWconv.2 μ i j
  have hLpi : ∀ μ, Tendsto (fun n ↦ ∑ ν, (Dmat n)⁻¹ ν μ • V n ν) atTop (𝓝 (L μ)) :=
    fun μ ↦ tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hLconv.2 μ i j
  let Pmat : ℕ → Matrix (Fin m) (Fin m) ℂ := fun n ↦ (Dmat n)⁻¹ᵀ * (Cm n)⁻¹
  have hP_tend : Tendsto Pmat atTop (𝓝 1) :=
    tendsto_pi_nhds.mpr fun α ↦ tendsto_pi_nhds.mpr fun β ↦ by
      have htr := tendsto_matrix_trace (tendsto_matrix_mul (hLpi α) (hWpi β))
      rw [hpair α β] at htr
      refine htr.congr fun n ↦ ?_
      simp only [Pmat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_mul, Matrix.mul_sum,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
        hVW n]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
  have hPdet : Tendsto (fun n ↦ (Pmat n).det) atTop (𝓝 1) := by
    simpa only [Function.comp_def, id_eq, Matrix.det_one] using
      continuous_id.matrix_det.continuousAt.tendsto.comp hP_tend
  have hPinv : Tendsto (fun n ↦ (Pmat n)⁻¹) atTop (𝓝 1) := by
    simpa only [Matrix.inv_def, Ring.inverse_eq_inv', Function.comp_def, id_eq, inv_one,
      Matrix.adjugate_one, one_smul] using
      (hPdet.inv₀ one_ne_zero).smul
        (continuous_id.matrix_adjugate.continuousAt.tendsto.comp hP_tend)
  have hCD_tend : Tendsto (fun n ↦ Cm n * (Dmat n)ᵀ) atTop (𝓝 1) := by
    refine hPinv.congr' ?_
    filter_upwards [hWconv.1, hLconv.1] with n hCn hDn
    have hPmul : Pmat n * (Cm n * (Dmat n)ᵀ) = 1 := by
      have hCmul : (Cm n)⁻¹ * Cm n = 1 :=
        Matrix.nonsing_inv_mul (Cm n) ((Matrix.isUnit_iff_isUnit_det (Cm n)).mp hCn)
      have hDmul : (Dmat n)⁻¹ᵀ * (Dmat n)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv (Dmat n)
          ((Matrix.isUnit_iff_isUnit_det (Dmat n)).mp hDn), Matrix.transpose_one]
      simp only [Pmat, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Cm n)⁻¹ (Cm n), hCmul, Matrix.one_mul, hDmul]
    have hPunit : IsUnit (Pmat n) := ⟨⟨Pmat n, Cm n * (Dmat n)ᵀ, hPmul,
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hPmul⟩, rfl⟩
    rw [← Matrix.mul_one (Pmat n)⁻¹, ← hPmul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hPunit), Matrix.one_mul]
  refine ⟨hWconv.1, hWpi, fun μ ↦ ?_⟩
  have hcomb : Tendsto (fun n ↦ ∑ α, (Cm n * (Dmat n)ᵀ) μ α • (∑ ν, (Dmat n)⁻¹ ν α • V n ν))
      atTop (𝓝 (∑ α, (1 : Matrix _ _ ℂ) μ α • L α)) :=
    tendsto_finsetSum _ fun α _ ↦ (tendsto_matrix_entry hCD_tend μ α).smul (hLpi α)
  rw [show ∑ α, (1 : Matrix _ _ ℂ) μ α • L α = L μ by simp [Matrix.one_apply]] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hLconv.1] with n hDn
  have hDmul : (Dmat n)ᵀ * (Dmat n)⁻¹ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul (Dmat n)
      ((Matrix.isUnit_iff_isUnit_det (Dmat n)).mp hDn), Matrix.transpose_one]
  simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1
  simpa only [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun
    (show (Cm n * (Dmat n)ᵀ) * (Dmat n)⁻¹ᵀ = Cm n by
      rw [Matrix.mul_assoc, hDmul, Matrix.mul_one]) μ) ν

/-- Limits of word sandwiches between density-weighted analysis maps and synthesis maps of a
convergent sequence of exact biorthogonal decompositions into blocks. -/
private theorem ab_limit_evalWord_sandwiched {α : Type*} {s p : ℕ} {k m : Fin s → ℕ}
    {T : ℕ → MPTensor α (Fin p)} {T₀ : MPTensor α (Fin p)} (hT : Tendsto T atTop (𝓝 T₀))
    {B : ℕ → ∀ y : Fin s, MPTensor α (Fin (k y))} {b : ∀ y : Fin s, MPTensor α (Fin (k y))}
    (hB : ∀ y, Tendsto (fun n ↦ B n y) atTop (𝓝 (b y)))
    {V : ℕ → ∀ y, Fin (m y) → Matrix (Fin (k y)) (Fin p) ℂ}
    {W : ℕ → ∀ y, Fin (m y) → Matrix (Fin p) (Fin (k y)) ℂ}
    (hAct : ∀ n, IsBiorthogonalDecomposition (T n) (fun q : (y : Fin s) × Fin (m y) ↦ B n q.1)
      (fun q ↦ V n q.1 q.2) (fun q ↦ W n q.1 q.2))
    {σs : ℕ → ∀ y : Fin s, Matrix (Fin (k y)) (Fin (k y)) ℂ}
    {τ : ∀ y : Fin s, Matrix (Fin (k y)) (Fin (k y)) ℂ}
    (hστ : ∀ y, Tendsto (fun n ↦ σs n y) atTop (𝓝 (τ y)))
    {L : ∀ y, Fin (m y) → Matrix (Fin (k y)) (Fin p) ℂ}
    (hL : ∀ y μ, Tendsto (fun n ↦ σs n y * V n y μ) atTop (𝓝 (L y μ)))
    {w : ∀ y, Fin (m y) → Matrix (Fin p) (Fin (k y)) ℂ}
    (hw : ∀ y μ, Tendsto (fun n ↦ W n y μ) atTop (𝓝 (w y μ))) {u : List α} (hu : u ≠ []) :
    (∀ z₀ μ ν, L z₀ μ * Kraus.evalWord T₀ u * w z₀ ν =
      (if μ = ν then (1 : ℂ) else 0) • (τ z₀ * Kraus.evalWord (b z₀) u)) ∧
    (∀ z₀ z, z₀ ≠ z → ∀ μ ν, L z₀ μ * Kraus.evalWord T₀ u * w z ν = 0) := by
  have htl := fun z₀ z μ ν ↦ tendsto_matrix_mul
    (tendsto_matrix_mul (hL z₀ μ) (tendsto_evalWord hT u)) (hw z ν)
  refine ⟨fun z₀ μ ν ↦ ?_, fun z₀ z hz μ ν ↦ ?_⟩
  · refine tendsto_nhds_unique ((htl z₀ z₀ μ ν).congr fun n ↦ ?_)
      (tendsto_const_nhds.smul (tendsto_matrix_mul (hστ z₀) (tendsto_evalWord (hB z₀) u)))
    have hred := evalWord_sandwiched (hAct n) ⟨z₀, μ⟩ ⟨z₀, ν⟩ hu
    rw [Matrix.mul_assoc (σs n z₀), Matrix.mul_assoc (σs n z₀), hred]
    by_cases hμν : μ = ν
    · subst hμν; simp
    · have hne : (⟨z₀, μ⟩ : (y : Fin s) × Fin (m y)) ≠ ⟨z₀, ν⟩ :=
        fun h0 ↦ hμν (by simpa using h0)
      simp [hμν, hne]
  · refine tendsto_nhds_unique ((htl z₀ z μ ν).congr fun n ↦ ?_) tendsto_const_nhds
    have hne : (⟨z₀, μ⟩ : (y : Fin s) × Fin (m y)) ≠ ⟨z, ν⟩ :=
      fun h0 ↦ hz (Sigma.mk.inj_iff.mp h0).1
    have hred := evalWord_sandwiched (hAct n) ⟨z₀, μ⟩ ⟨z, ν⟩ hu
    simp only [hne, ↓reduceDIte] at hred
    rw [Matrix.mul_assoc (σs n z₀), Matrix.mul_assoc (σs n z₀), hred, Matrix.mul_zero]

/-- Compressing a density-weighted word to the support of the density, using the intertwining of
the support isometry. -/
private theorem ab_support_density_cancel {α : Type*} {k e : ℕ} {P : Matrix (Fin e) (Fin e) ℂ}
    (hP : P⁻¹ * P = 1) {K : Matrix (Fin k) (Fin e) ℂ} {τ : Matrix (Fin k) (Fin k) ℂ}
    (hKτ : Kᴴ * τ = P * Kᴴ) {b : MPTensor α (Fin k)} {C : MPTensor α (Fin e)}
    (hinter : ∀ i, Kᴴ * b i = C i * Kᴴ) (u : List α) :
    P⁻¹ * Kᴴ * (τ * Kraus.evalWord b u) = Kraus.evalWord C u * Kᴴ := by
  rw [Matrix.mul_assoc P⁻¹, ← Matrix.mul_assoc Kᴴ τ, hKτ, ← Matrix.mul_assoc P⁻¹,
    ← Matrix.mul_assoc P⁻¹ P, hP, Matrix.one_mul]
  exact evalWord_intertwine_left _ _ _ hinter u

/-- **Regauged multi-block action-basis convergence:** constructs multiplicity gauges `G n` and
dual right fixed matrices `w₀` for a convergent sequence of unital normal multi-block tensors
`B n x → b x` matching `A₀ (σ x)` via support compressions `C x`, yielding entrywise convergence of
the regauged synthesis maps `What n → w₀` and exact multi-block word-sandwiched reduction for all
block pairs `(z₀, z)` and nonempty words `u`. -/
theorem exists_regauged_multiBlockActionBasis_tendsto
    {r s d : ℕ} {χ : Fin r → ℕ} {D₀ k E : Fin s → ℕ}
    (hχ : ∀ a, 0 < χ a) (hD₀ : ∀ y, 0 < D₀ y) (hk : ∀ x, 0 < k x)
    {M₀ : Fin r → Fin s → Fin s → ℕ} {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {A₀ : ∀ y : Fin s, MPSTensor d (D₀ y)} (hA₀Sep : BlocksNotGaugePhaseEquiv A₀)
    (σ : Equiv.Perm (Fin s))
    {B : ℕ → ∀ x : Fin s, MPSTensor d (k x)} {b : ∀ x : Fin s, MPSTensor d (k x)}
    (hB : ∀ x, Tendsto (fun n ↦ B n x) atTop (𝓝 (b x)))
    (hBU : ∀ n x, Kraus.IsUnital (B n x))
    {VA : ℕ → ∀ a x y, Fin (permuteMultiplicity σ M₀ a x y) →
      Matrix (Fin (k y)) (Fin (χ a * k x)) ℂ}
    {WA : ℕ → ∀ a x y, Fin (permuteMultiplicity σ M₀ a x y) →
      Matrix (Fin (χ a * k x)) (Fin (k y)) ℂ}
    (hActB : ∀ n a x, IsBiorthogonalDecomposition (actTensor (O a) (B n x))
      (fun q : (y : Fin s) × Fin (permuteMultiplicity σ M₀ a x y) ↦ B n q.1)
      (fun q ↦ VA n a x q.1 q.2) (fun q ↦ WA n a x q.1 q.2))
    (hbU : ∀ x, Kraus.IsUnital (b x))
    (hbDim : ∀ x, Module.finrank ℂ (Module.End.eigenspace (Kraus.mapLM (b x)) 1) = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbSpec : ∀ x, ∀ z ∈ spectrum ℂ (Kraus.mapLM (b x)), z ≠ 1 → ‖z‖ ≤ q)
    {σs : ℕ → ∀ x : Fin s, Matrix (Fin (k x)) (Fin (k x)) ℂ}
    (hσTr : ∀ n x, (σs n x).trace = 1)
    (hσFix : ∀ n x, Kraus.adjointMap (B n x) (σs n x) = σs n x)
    {τ : ∀ x : Fin s, Matrix (Fin (k x)) (Fin (k x)) ℂ}
    (hτPSD : ∀ x, (τ x).PosSemidef) (hτTr : ∀ x, (τ x).trace = 1)
    (hτFix : ∀ x, Kraus.adjointMap (b x) (τ x) = τ x)
    (hστ : ∀ x, Tendsto (fun n ↦ σs n x) atTop (𝓝 (τ x)))
    {K : ∀ x : Fin s, Matrix (Fin (k x)) (Fin (E x)) ℂ}
    (hK : ∀ x, (K x).IsIsometry) (hSupport : ∀ x, K x * (K x)ᴴ = (hτPSD x).supportProj)
    {C : ∀ x : Fin s, MPSTensor d (E x)} (hC : ∀ x i, C x i = (K x)ᴴ * b x i * K x)
    (hdim : ∀ x, E x = D₀ (σ x))
    (ω : Fin s → ℂ) (U : ∀ x, Matrix.unitaryGroup (Fin (D₀ (σ x))) ℂ)
    (hω : ∀ x, ‖ω x‖ = 1)
    (hRel : ∀ x i, cast (congrArg (MPSTensor d) (hdim x)) (C x) i =
      ω x • (U x : Matrix _ _ ℂ) * A₀ (σ x) i * (U x : Matrix _ _ ℂ)ᴴ)
    {VC : ∀ a x y, Fin (permuteMultiplicity σ M₀ a x y) →
      Matrix (Fin (E y)) (Fin (χ a * E x)) ℂ}
    {WC : ∀ a x y, Fin (permuteMultiplicity σ M₀ a x y) →
      Matrix (Fin (χ a * E x)) (Fin (E y)) ℂ}
    (hActC : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (C x))
      (fun q : (y : Fin s) × Fin (permuteMultiplicity σ M₀ a x y) ↦ C q.1)
      (fun q ↦ VC a x q.1 q.2) (fun q ↦ WC a x q.1 q.2)) :
    (∀ x i, (K x)ᴴ * b x i = C x i * (K x)ᴴ) ∧
    (∀ x, Kraus.IsNormal (C x)) ∧
    BlocksNotGaugePhaseEquiv C ∧
    ∃ (G : ℕ → ∀ a x y, GL (Fin (permuteMultiplicity σ M₀ a x y)) ℂ)
      (w₀ : ∀ a x y, Fin (permuteMultiplicity σ M₀ a x y) →
        Matrix (Fin (χ a * k x)) (Fin (k y)) ℂ),
      (∀ a x y μ, Tendsto (fun n ↦ blockMultGaugeSynthesis (G n) (WA n) a x y μ)
        atTop (𝓝 (w₀ a x y μ))) ∧
      (∀ (a : Fin r) (x z₀ : Fin s)
        (μ ν : Fin (permuteMultiplicity σ M₀ a x z₀)) (u : List (Fin d)), u ≠ [] →
        VC a x z₀ μ * Kraus.evalWord (actTensor (O a) (C x)) u *
            (idKron (χ a) (K x)ᴴ * w₀ a x z₀ ν) =
          (if μ = ν then (1 : ℂ) else 0) • (Kraus.evalWord (C z₀) u * (K z₀)ᴴ)) ∧
      (∀ (a : Fin r) (x z₀ z : Fin s), z₀ ≠ z →
        ∀ (μ : Fin (permuteMultiplicity σ M₀ a x z₀)) (ν : Fin (permuteMultiplicity σ M₀ a x z))
          (u : List (Fin d)), u ≠ [] →
        VC a x z₀ μ * Kraus.evalWord (actTensor (O a) (C x)) u *
            (idKron (χ a) (K x)ᴴ * w₀ a x z ν) = 0) := by
  classical
  have : ∀ x, NeZero (k x) := fun x ↦ ⟨(hk x).ne'⟩
  have hEpos : ∀ x, 0 < E x := fun x ↦ (hdim x).symm ▸ hD₀ (σ x)
  have : ∀ x, NeZero (E x) := fun x ↦ ⟨(hEpos x).ne'⟩
  have hKK : ∀ x, (K x)ᴴ * K x = 1 := fun x ↦ hK x
  have hSupp := fun x ↦ support_compression_properties (b x) (hbU x) (hbDim x)
    (fun z hz hne ↦ lt_of_le_of_lt (hbSpec x z hz hne) hq1) (τ x) (hτPSD x) (hτTr x) (hτFix x)
    (K x) (hK x) (hSupport x) (C x) (hC x)
  have hinter : ∀ x i, (K x)ᴴ * b x i = C x i * (K x)ᴴ := fun x ↦ (hSupp x).1
  have hinterAdj : ∀ x i, (b x i)ᴴ * K x = K x * (C x i)ᴴ := fun x ↦ (hSupp x).2.1
  have hCU : ∀ x, Kraus.IsUnital (C x) := fun x ↦ (hSupp x).2.2.1
  let τC : ∀ x, Matrix (Fin (E x)) (Fin (E x)) ℂ := fun x ↦ (K x)ᴴ * τ x * K x
  have hτC_pd : ∀ x, (τC x).PosDef := fun x ↦ (hSupp x).2.2.2.1
  have hτC_tr : ∀ x, (τC x).trace = 1 := fun x ↦ (hSupp x).2.2.2.2.1
  have hτC_fix : ∀ x, Kraus.adjointMap (C x) (τC x) = τC x := fun x ↦ (hSupp x).2.2.2.2.2.1
  have hKτ : ∀ x, (K x)ᴴ * τ x = τC x * (K x)ᴴ := fun x ↦ (hSupp x).2.2.2.2.2.2.1
  have hτC_inv : ∀ z, (τC z)⁻¹ * τC z = 1 := fun z ↦
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hτC_pd z).isUnit)
  have hCNorm : ∀ x, Kraus.IsNormal (C x) := fun x ↦
    (isNormalTensor_of_unital_stationary_support_compression (b x) (C x) (K x) (hK x)
      (hC x) (hbU x) (τ x) (hτPSD x) (hSupport x) (hτFix x) (hτTr x)
      (normalized_adjoint_fixed_unique_of_transfer_fixed_finrank_one (b x) (hbDim x) (τ x)
        (hτFix x) (hτTr x)) q hq1 (hbSpec x)).isNormal
  have hCSep : BlocksNotGaugePhaseEquiv C := hA₀Sep.of_match σ.injective hdim fun x ↦
    (gaugePhaseEquiv_of_unitary (hω x) (U x) (hRel x)).symm
  refine ⟨hinter, hCNorm, hCSep, ?_⟩
  have hCfix := fun a x y ↦ fixedPoint_of_exact_multiBlock_action hCU hτC_tr hτC_fix hActC a x y
  have hBfix := fun n a x y ↦
    fixedPoint_of_exact_multiBlock_action (hBU n) (hσTr n) (hσFix n) (hActB n) a x y
  have hbsym : ∀ a x (N : ℕ), 2 ≤ N →
      mpo (O a) N *ᵥ (fun s₀ : Fin N → Fin d ↦ mpv (b x) s₀) =
        ∑ y : Fin s, (permuteMultiplicity σ M₀ a x y : ℂ) • fun s₀ ↦ mpv (b y) s₀ :=
    fun a x N hN ↦ ab_mpo_mulVec_mpv_of_tendsto (O a) hB _ x fun n ↦
      mpo_mulVec_mpv_of_exact_action (hActB n) a x (by omega)
  have hCrossB : ∀ w y : Fin s, w ≠ y →
      Tendsto (fun N : ℕ ↦ mpvOverlap (b w) (b y) N) atTop (𝓝 0) := fun w y hwy ↦ by
    have hSplit : ∀ z : Fin s,
        Tendsto (fun N ↦ ‖mpvState (b z) N - mpvState (C z) N‖) atTop (𝓝 0) := fun z ↦
      tendsto_norm_mpvState_sub_compression_zero (hbU z) (hbDim z) hq0 hq1 (hbSpec z)
        (hτPSD z) (hτTr z) (hτFix z) (hK z) (hSupport z) (hC z)
    have hCrad := mixedMapSpectralRadius_lt_one_of_not_gaugePhase_unital (hCNorm y) (hCU y)
      (hCNorm w) (hCU w) fun hd hGP ↦ hCSep y w hwy.symm hd hGP
    have hNormB : ∀ z, Tendsto (fun N ↦ ‖mpvState (b z) N‖) atTop (𝓝 1) := fun z ↦
      norm_mpvState_tendsto_one_of_transfer_spectrum (b z) (hbU z) (hbDim z) q hq0 hq1 (hbSpec z)
    exact ab_mpvOverlap_tendsto_zero_of_close (hSplit w) (hSplit y) (hNormB w) (hNormB y)
      (mpvOverlap_tendsto_zero_of_mixedTransferSpectralRadius_lt_one (C w) (C y) hCrad)
  have hMb_mult : ∀ a x y,
      (Kraus.mixedMapLM (actTensor (O a) (b x)) (b y)).charpoly.rootMultiplicity 1 =
        permuteMultiplicity σ M₀ a x y := fun a x y ↦ by
    have : NeZero (χ a) := ⟨(hχ a).ne'⟩
    exact mixedMapLM_actTensor_charpoly_rootMultiplicity_eq_multiBlock hk (O a) b
      (permuteMultiplicity σ M₀ a x) x y (hbsym a x) (hbU y) (hbDim y) (fun w hwy ↦ hCrossB w y hwy)
  let Lsupp : ∀ a x y, Fin (permuteMultiplicity σ M₀ a x y) →
      Matrix (Fin (k y)) (Fin (χ a * k x)) ℂ :=
    fun a x y μ ↦ K y * (τC y * VC a x y μ) * idKron (χ a) (K x)ᴴ
  have hidK : ∀ a x i, idKron (χ a) (K x)ᴴ * actTensor (O a) (b x) i =
      actTensor (O a) (C x) i * idKron (χ a) (K x)ᴴ := fun a x i ↦ by
    rw [actTensor_apply, actTensor_apply, idKron_mul_submatrix_sum, submatrix_sum_mul_idKron]
    simp only [hinter x]
  have hLsupp_fix : ∀ a x y μ,
      mixedAdjMapLM (actTensor (O a) (b x)) (b y) (Lsupp a x y μ) = Lsupp a x y μ :=
    fun a x y μ ↦ ab_mixedAdjMapLM_conj_fixed (hinterAdj y) (hidK a x) ((hCfix a x y).2.1 μ)
  have hJ : ∀ a x, idKron (χ a) (K x)ᴴ * idKron (χ a) (K x) = 1 := fun a x ↦ by
    rw [idKron_mul, hKK x, idKron_one]
  have hLsupp_li : ∀ a x y, LinearIndependent ℂ (Lsupp a x y) := fun a x y ↦
    (ab_li_of_tr_pair (W := fun μ ↦ idKron (χ a) (K x) * WC a x y μ * (K y)ᴴ) fun ν μ ↦
      (ab_trace_conj_isometry (hKK y) (hJ a x) _ _).trans ((hCfix a x y).2.2 ν μ)).1
  choose w₀ hw₀_fix hw₀_pair using fun a x y ↦
    exists_dual_rightFixedBasis_of_leftFixedBasis (actTensor (O a) (b x)) (b y)
      (hMb_mult a x y) (Lsupp a x y) (hLsupp_fix a x y) (hLsupp_li a x y)
  let Cmat : ∀ a x y, ℕ → Matrix (Fin (permuteMultiplicity σ M₀ a x y))
      (Fin (permuteMultiplicity σ M₀ a x y)) ℂ :=
    fun a x y n μ ν ↦ Matrix.trace (Lsupp a x y μ * WA n a x y ν)
  have hconv : ∀ a x y,
      (∀ᶠ n in atTop, IsUnit (Cmat a x y n)) ∧
      (∀ μ, Tendsto (fun n ↦ ∑ ν, (Cmat a x y n)⁻¹ ν μ • WA n a x y ν) atTop (𝓝 (w₀ a x y μ))) ∧
      (∀ μ, Tendsto (fun n ↦ ∑ ν, Cmat a x y n μ ν • (σs n y * VA n a x y ν))
        atTop (𝓝 (Lsupp a x y μ))) := fun a x y ↦
    ab_regauged_fixedBasis_pair_tendsto (tendsto_actTensor (O a) (hB x)) (hB y) (hMb_mult a x y)
      (hLsupp_fix a x y) (hw₀_fix a x y) (hw₀_pair a x y)
      (V := fun n μ ↦ σs n y * VA n a x y μ) (fun n ↦ (hBfix n a x y).1)
      (fun n ↦ (hBfix n a x y).2.1) (fun n ↦ (hBfix n a x y).2.2)
  have hev_all : ∀ᶠ n in atTop, ∀ a x y, IsUnit (Cmat a x y n) :=
    Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun x ↦
      Filter.eventually_all.mpr fun y ↦ (hconv a x y).1
  let G : ℕ → ∀ a x y, GL (Fin (permuteMultiplicity σ M₀ a x y)) ℂ := fun n a x y ↦
    if h : IsUnit (Cmat a x y n) then h.unit else 1
  let Vhat := fun n ↦ blockMultGaugeAnalysis (G n) (VA n)
  let What := fun n ↦ blockMultGaugeSynthesis (G n) (WA n)
  have hG_eq : ∀ᶠ n in atTop, ∀ a x y, ((G n a x y : GL _ ℂ) : Matrix _ _ ℂ) = Cmat a x y n ∧
      (((G n a x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) = (Cmat a x y n)⁻¹ := by
    filter_upwards [hev_all] with n hn a x y
    have h1 : ((G n a x y : GL _ ℂ) : Matrix _ _ ℂ) = Cmat a x y n := by
      simp only [G, dite_eq_left (hn a x y), IsUnit.unit_spec]
    refine ⟨h1, ?_⟩
    have hmul : Cmat a x y n * (((G n a x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) = 1 := by
      rw [← h1]; exact Units.mul_inv (G n a x y)
    rw [← Matrix.mul_one (Cmat a x y n)⁻¹, ← hmul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hn a x y)), Matrix.one_mul]
  have hWhat_tend : ∀ a x y μ, Tendsto (fun n ↦ What n a x y μ) atTop (𝓝 (w₀ a x y μ)) :=
    fun a x y μ ↦ ((hconv a x y).2.1 μ).congr' (by
      filter_upwards [hG_eq] with n hn; simp only [What, blockMultGaugeSynthesis, (hn a x y).2])
  have hσVhat_tend : ∀ a x y μ,
      Tendsto (fun n ↦ σs n y * Vhat n a x y μ) atTop (𝓝 (Lsupp a x y μ)) :=
    fun a x y μ ↦ ((hconv a x y).2.2 μ).congr' (by
      filter_upwards [hG_eq] with n hn
      simp only [Vhat, blockMultGaugeAnalysis, (hn a x y).1, Matrix.mul_sum, Matrix.mul_smul])
  have hActHat : ∀ n a x, IsBiorthogonalDecomposition (actTensor (O a) (B n x))
      (fun q : (y : Fin s) × Fin (permuteMultiplicity σ M₀ a x y) ↦ B n q.1)
      (fun q ↦ Vhat n a x q.1 q.2) (fun q ↦ What n a x q.1 q.2) :=
    fun n a x ↦ IsBiorthogonalDecomposition.blockMultGauge (hActB n) (G n) a x
  have hLHS : ∀ (a : Fin r) (x z₀ z : Fin s)
      (μ : Fin (permuteMultiplicity σ M₀ a x z₀)) (ν : Fin (permuteMultiplicity σ M₀ a x z))
      (u : List (Fin d)),
      (τC z₀)⁻¹ * (K z₀)ᴴ *
          (Lsupp a x z₀ μ * Kraus.evalWord (actTensor (O a) (b x)) u * w₀ a x z ν) =
        VC a x z₀ μ * Kraus.evalWord (actTensor (O a) (C x)) u *
          (idKron (χ a) (K x)ᴴ * w₀ a x z ν) := fun a x z₀ z μ ν u ↦
    ab_support_lift_cancel (hτC_inv z₀) (hKK z₀) (hidK a x) _ _ u
  refine ⟨G, w₀, hWhat_tend, fun a x z₀ μ ν u hu ↦ ?_, fun a x z₀ z hz μ ν u hu ↦ ?_⟩ <;>
    have hlim := ab_limit_evalWord_sandwiched (tendsto_actTensor (O a) (hB x)) hB
      (fun n ↦ hActHat n a x) hστ (hσVhat_tend a x) (hWhat_tend a x) hu
  · rw [← hLHS a x z₀ z₀ μ ν u, hlim.1 z₀ μ ν, Matrix.mul_smul,
      ab_support_density_cancel (hτC_inv z₀) (hKτ z₀) (hinter z₀)]
  · rw [← hLHS a x z₀ z μ ν u, hlim.2 z₀ z hz μ ν, Matrix.mul_zero]

end MPSTensor.MPOSymmetry
