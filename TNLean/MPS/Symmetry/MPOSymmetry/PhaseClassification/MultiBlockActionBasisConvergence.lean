/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionPointwiseSequenceStability
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockMultiplicityLocking

/-!
# Multi-block action fixed-point basis convergence

Constructs the convergent regauged multi-block action maps `(Vhat n, What n)` and dual right fixed
basis `w₀` for a convergent sequence of unital normal multi-block MPS ground-space tensors:

1. `fixedPoint_of_exact_multiBlock_action`: right/left fixed-point and trace-biorthogonality
   equations for exact multi-block biorthogonal action maps `(VA, WA)` on unital tensors.
2. `tendsto_norm_mpvState_sub_compression_zero`: the transient-corner residual
   `‖mpvState b N - mpvState C N‖` vanishes as `N → ∞` for any unital limit tensor `b` with simple
   unit eigenvalue and non-unit transfer spectrum strictly inside the open unit disk.
3. `exists_regauged_multiBlockActionBasis_tendsto`: given convergent unital normal blocks
   `B n x → b x` with stationary densities `σs n x → τ x`, exact action decompositions
   `(VA n, WA n)` of multiplicity `permuteMultiplicity σ M₀`, and support compressions `C x`
   `A₀ (σ x)` along a phase-locked bijection `σ : Equiv.Perm (Fin s)`, constructs invertible
   multiplicity gauges `G n` and dual right fixed matrices `w₀` such that the regauged synthesis
   maps converge to `w₀`, the density-weighted regauged analysis maps converge to the support-lifted
   left fixed points `Lsupp`, and the exact multi-block word-sandwiched reduction identity holds for
   every nonempty word.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §5 (lines 517–605, 1551–1650).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter Topology MPOTensor MPSTensor MPTensor
open TNLean.MPS.MixedTransferSpectrum TNLean.MPS.LSymbolSpectralReduction
open TNLean.MPS.LSymbolSequenceStability
open scoped BigOperators Matrix ComplexOrder MatrixOrder InnerProductSpace Kronecker
open scoped Matrix.Norms.Operator

namespace MPSTensor.MPOSymmetry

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

/-- Vanishing of the periodic-MPV transient corner `‖mpvState b N - mpvState C N‖ → 0` for a
unital tensor `b` with simple unit transfer eigenvalue, non-unit spectrum bounded by `q < 1`, and
stationary support compression `C i = Kᴴ * b i * K`. -/
theorem tendsto_norm_mpvState_sub_compression_zero {d k E : ℕ} [NeZero k]
    {b : MPSTensor d k} (hbU : Kraus.IsUnital b)
    (hbDim : Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap b) 1) = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbSpec : ∀ z ∈ spectrum ℂ (Kraus.transferMap b), z ≠ 1 → ‖z‖ ≤ q)
    {τ : Matrix (Fin k) (Fin k) ℂ} (hτPSD : τ.PosSemidef) (hτTr : τ.trace = 1)
    (hτFix : Kraus.adjointMap b τ = τ)
    {K : Matrix (Fin k) (Fin E) ℂ} (hK : K.IsIsometry) (hSupport : K * Kᴴ = hτPSD.supportProj)
    {C : MPSTensor d E} (hC : ∀ i, C i = Kᴴ * b i * K) :
    Tendsto (fun N : ℕ ↦ ‖mpvState b N - mpvState C N‖) atTop (𝓝 0) := by
  have hInv := Kraus.lowerZero_of_posSemidef_fixedPoint (fun i ↦ (b i)ᴴ) τ hτPSD
    (by simpa only [Kraus.map_apply, Matrix.conjTranspose_conjTranspose,
      Kraus.adjointMap_apply] using hτFix)
  have hP : IsOrthogonalProjection (K * Kᴴ) := by
    simpa only [Kraus.stationaryProj, ← hSupport] using hInv.1
  have hUpper : ∀ i, (K * Kᴴ) * b i * (1 - K * Kᴴ) = 0 := fun i ↦ by
    simpa only [Kraus.stationaryProj, ← hSupport, Matrix.conjTranspose_mul,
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

private theorem ab_evalWord_intertwine_left {α : Type*} {D₁ D₂ : ℕ}
    (B : MPTensor α (Fin D₁)) (C : MPTensor α (Fin D₂)) (P : Matrix (Fin D₂) (Fin D₁) ℂ)
    (h : ∀ i, P * B i = C i * P) : ∀ w : List α, P * Kraus.evalWord B w = Kraus.evalWord C w * P
  | [] => by simp only [Kraus.evalWord_nil, Matrix.mul_one, Matrix.one_mul]
  | i :: w => by
    simp only [Kraus.evalWord_cons, ← Matrix.mul_assoc, h i]
    rw [Matrix.mul_assoc, ab_evalWord_intertwine_left B C P h w, ← Matrix.mul_assoc]

private theorem ab_evalWord_sandwiched {α ι : Type*} [Fintype ι] [DecidableEq ι]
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

private theorem ab_tendsto_entry {l m : Type*} {A : ℕ → Matrix l m ℂ} {A₀ : Matrix l m ℂ}
    (hA : Tendsto A atTop (𝓝 A₀)) (i : l) (j : m) : Tendsto (fun k ↦ A k i j) atTop (𝓝 (A₀ i j)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA i) j

private theorem ab_tendsto_mul {l m n : Type*} [Fintype m]
    {A : ℕ → Matrix l m ℂ} {A₀ : Matrix l m ℂ} {B : ℕ → Matrix m n ℂ} {B₀ : Matrix m n ℂ}
    (hA : Tendsto A atTop (𝓝 A₀)) (hB : Tendsto B atTop (𝓝 B₀)) :
    Tendsto (fun k ↦ A k * B k) atTop (𝓝 (A₀ * B₀)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun r _ ↦ (ab_tendsto_entry hA i r).mul (ab_tendsto_entry hB r j)

private theorem ab_tendsto_adj {l m : Type*} {A : ℕ → Matrix l m ℂ} {A₀ : Matrix l m ℂ}
    (hA : Tendsto A atTop (𝓝 A₀)) : Tendsto (fun k ↦ (A k)ᴴ) atTop (𝓝 A₀ᴴ) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    (continuous_star.tendsto (A₀ j i)).comp (ab_tendsto_entry hA j i)

private theorem ab_tendsto_tr {m : Type*} [Fintype m] {A : ℕ → Matrix m m ℂ} {A₀ : Matrix m m ℂ}
    (hA : Tendsto A atTop (𝓝 A₀)) : Tendsto (fun k ↦ (A k).trace) atTop (𝓝 A₀.trace) :=
  tendsto_finsetSum _ fun i _ ↦ ab_tendsto_entry hA i i

private theorem ab_tendsto_word {α : Type*} {D : ℕ} {A : ℕ → MPTensor α (Fin D)}
    {A₀ : MPTensor α (Fin D)} (hA : Tendsto A atTop (𝓝 A₀)) :
    ∀ w : List α, Tendsto (fun k ↦ Kraus.evalWord (A k) w) atTop (𝓝 (Kraus.evalWord A₀ w))
  | [] => by simpa only [Kraus.evalWord_nil] using tendsto_const_nhds
  | a :: w => by simpa only [Kraus.evalWord_cons] using
      ab_tendsto_mul (tendsto_pi_nhds.mp hA a) (ab_tendsto_word hA w)

private theorem ab_tendsto_act {α : Type*} [Fintype α] {D₁ D : ℕ} (T : MPTensor (α × α) (Fin D₁))
    {A : ℕ → MPTensor α (Fin D)} {A₀ : MPTensor α (Fin D)} (hA : Tendsto A atTop (𝓝 A₀)) :
    Tendsto (fun k ↦ actTensor T (A k)) atTop (𝓝 (actTensor T A₀)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun s ↦ by
    simp only [actTensor_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    exact tendsto_finsetSum _ fun x _ ↦
      tendsto_const_nhds.mul (ab_tendsto_entry (tendsto_pi_nhds.mp hA x) _ _)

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

private theorem ab_mpo_mulVec_mpv_of_exact_action {d r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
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
    (hbDim : ∀ x, Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap (b x)) 1) = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbSpec : ∀ x, ∀ z ∈ spectrum ℂ (Kraus.transferMap (b x)), z ≠ 1 → ‖z‖ ≤ q)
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
  have hCNorm : ∀ x, Kraus.IsNormal (C x) := fun x ↦
    (isNormalTensor_of_unital_stationary_support_compression (b x) (C x) (K x) (hK x)
      (hC x) (hbU x) (τ x) (hτPSD x) (hSupport x) (hτFix x) (hτTr x)
      (normalized_adjoint_fixed_unique_of_transfer_fixed_finrank_one (b x) (hbDim x) (τ x)
        (hτFix x) (hτTr x)) q hq1 (hbSpec x)).isNormal
  have hCSep : BlocksNotGaugePhaseEquiv C := fun x y hxy hExy hGP ↦ by
    have hDxy : D₀ (σ x) = D₀ (σ y) := (hdim x).symm.trans (hExy.trans (hdim y))
    have hT : ∀ {n₁ n₂ m₁ m₂ : ℕ} (h1 : n₁ = m₁) (h2 : n₂ = m₂) (h12 : n₁ = n₂) (hm : m₁ = m₂)
        (Cx : MPSTensor d n₁) (Cy : MPSTensor d n₂) (Ax : MPSTensor d m₁) (Ay : MPSTensor d m₂)
        (Ux : Matrix.unitaryGroup (Fin m₁) ℂ) (Uy : Matrix.unitaryGroup (Fin m₂) ℂ),
        ‖ω x‖ = 1 → ‖ω y‖ = 1 →
        (∀ i, cast (congrArg (MPSTensor d) h1) Cx i =
          ω x • (Ux : Matrix _ _ ℂ) * Ax i * (Ux : Matrix _ _ ℂ)ᴴ) →
        (∀ i, cast (congrArg (MPSTensor d) h2) Cy i =
          ω y • (Uy : Matrix _ _ ℂ) * Ay i * (Uy : Matrix _ _ ℂ)ᴴ) →
        GaugePhaseEquiv (cast (congrArg (MPSTensor d) h12) Cx) Cy →
        GaugePhaseEquiv (cast (congrArg (MPSTensor d) hm) Ax) Ay := by
      rintro n₁ _ _ _ rfl rfl rfl _ Cx Cy Ax Ay Ux Uy hωx hωy hrx hry ⟨X, c, hc, hX⟩
      have hωxne : ω x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hωx; exact zero_ne_one hωx
      have hωyne : ω y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hωy; exact zero_ne_one hωy
      let Uxm : Matrix (Fin n₁) (Fin n₁) ℂ := Ux
      let Uym : Matrix (Fin n₁) (Fin n₁) ℂ := Uy
      have hUxH : Uxmᴴ * Uxm = 1 := Matrix.mem_unitaryGroup_iff'.mp Ux.2
      have hUxH' : Uxm * Uxmᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp Ux.2
      have hUyH : Uymᴴ * Uym = 1 := Matrix.mem_unitaryGroup_iff'.mp Uy.2
      have hUyH' : Uym * Uymᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp Uy.2
      let G : GL (Fin n₁) ℂ :=
        ⟨Uymᴴ * X.val * Uxm, Uxmᴴ * (X⁻¹ : GL (Fin n₁) ℂ).val * Uym, by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uxm Uxmᴴ, hUxH', Matrix.one_mul,
            ← Matrix.mul_assoc X.val (X⁻¹ : GL _ ℂ).val, Units.mul_inv, hUyH], by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uym Uymᴴ, hUyH', Matrix.one_mul,
            ← Matrix.mul_assoc (X⁻¹ : GL _ ℂ).val X.val, Units.inv_mul, hUxH]⟩
      refine ⟨G, c * ω x / ω y, div_ne_zero (mul_ne_zero hc hωxne) hωyne, fun i ↦ ?_⟩
      have hrx' : Cx i = ω x • (Uxm * Ax i * Uxmᴴ) := by
        simpa only [cast_eq, Uxm, Matrix.smul_mul] using hrx i
      have hry' : Cy i = ω y • (Uym * Ay i * Uymᴴ) := by
        simpa only [cast_eq, Uym, Matrix.smul_mul] using hry i
      have h1 := congrArg (fun M ↦ (ω y)⁻¹ • (Uymᴴ * M * Uym)) (hX i)
      have hLHS : (ω y)⁻¹ • (Uymᴴ * Cy i * Uym) = Ay i := by
        rw [hry']
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hωyne,
          one_smul, Matrix.mul_assoc, ← Matrix.mul_assoc Uymᴴ Uym, hUyH, Matrix.one_mul,
          Matrix.mul_one]
      rw [cast_eq] at h1
      rw [hLHS, hrx'] at h1
      change Ay i = (c * ω x / ω y) •
        ((Uymᴴ * X.val * Uxm) * cast (congrArg (MPSTensor d) rfl) Ax i *
          (Uxmᴴ * (X⁻¹ : GL (Fin n₁) ℂ).val * Uym))
      rw [cast_eq, h1]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      congr 1; ring
    exact hA₀Sep (σ x) (σ y) (fun h0 ↦ hxy (σ.injective h0)) hDxy
      (hT (hdim x) (hdim y) hExy hDxy (C x) (C y) (A₀ (σ x)) (A₀ (σ y)) (U x) (U y)
        (hω x) (hω y) (hRel x) (hRel y) hGP)
  refine ⟨hinter, hCNorm, hCSep, ?_⟩
  have hCfix := fun a x y ↦ fixedPoint_of_exact_multiBlock_action hCU hτC_tr hτC_fix hActC a x y
  have hBfix := fun n a x y ↦
    fixedPoint_of_exact_multiBlock_action (hBU n) (hσTr n) (hσFix n) (hActB n) a x y
  have hbsym : ∀ a x (N : ℕ), 2 ≤ N →
      mpo (O a) N *ᵥ (fun s₀ : Fin N → Fin d ↦ mpv (b x) s₀) =
        ∑ y : Fin s, (permuteMultiplicity σ M₀ a x y : ℂ) • fun s₀ ↦ mpv (b y) s₀ := by
    intro a x N hN; ext s₀
    have hL : Tendsto (fun n ↦ (mpo (O a) N *ᵥ fun t ↦ mpv (B n x) t) s₀) atTop
        (𝓝 ((mpo (O a) N *ᵥ fun t ↦ mpv (b x) t) s₀)) := by
      simp only [Matrix.mulVec, dotProduct]
      exact tendsto_finsetSum _ fun t _ ↦
        tendsto_const_nhds.mul (ab_tendsto_tr (ab_tendsto_word (hB x) (List.ofFn t)))
    have hR : Tendsto (fun n ↦ (∑ y : Fin s, (permuteMultiplicity σ M₀ a x y : ℂ) •
        fun t ↦ mpv (B n y) t) s₀) atTop
        (𝓝 ((∑ y : Fin s, (permuteMultiplicity σ M₀ a x y : ℂ) • fun t ↦ mpv (b y) t) s₀)) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact tendsto_finsetSum _ fun y _ ↦
        tendsto_const_nhds.mul (ab_tendsto_tr (ab_tendsto_word (hB y) (List.ofFn s₀)))
    exact tendsto_nhds_unique
      (hL.congr fun n ↦ congrFun (ab_mpo_mulVec_mpv_of_exact_action (hActB n) a x (by omega)) s₀) hR
  have hCrossB : ∀ w y : Fin s, w ≠ y →
      Tendsto (fun N : ℕ ↦ mpvOverlap (b w) (b y) N) atTop (𝓝 0) := fun w y hwy ↦ by
    have hSplit : ∀ z : Fin s,
        Tendsto (fun N ↦ ‖mpvState (b z) N - mpvState (C z) N‖) atTop (𝓝 0) := fun z ↦
      tendsto_norm_mpvState_sub_compression_zero (hbU z) (hbDim z) hq0 hq1 (hbSpec z)
        (hτPSD z) (hτTr z) (hτFix z) (hK z) (hSupport z) (hC z)
    have hCrad := mixedMapSpectralRadius_lt_one_of_not_gaugePhase_unital (hCNorm y) (hCU y)
      (hCNorm w) (hCU w) fun hd hGP ↦ hCSep y w hwy.symm hd hGP
    have hCov : Tendsto (fun N ↦ mpvOverlap (C w) (C y) N) atTop (𝓝 0) :=
      mpvOverlap_tendsto_zero_of_mixedTransferSpectralRadius_lt_one (C w) (C y)
        (by simpa only [Kraus.mixedTransferSpectralRadius, Kraus.mixedMapSpectralRadius]
            using hCrad)
    have hNormB : ∀ z, Tendsto (fun N ↦ ‖mpvState (b z) N‖) atTop (𝓝 1) := fun z ↦
      norm_mpvState_tendsto_one_of_transfer_spectrum (b z) (hbU z) (hbDim z) q hq0 hq1 (hbSpec z)
    have hNormC : ∀ z, Tendsto (fun N ↦ ‖mpvState (C z) N‖) atTop (𝓝 1) := fun z ↦ by
      have h1 := (hNormB z).sub (hSplit z); rw [sub_zero] at h1
      have h2 := (hNormB z).add (hSplit z); rw [add_zero] at h2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
        (fun N ↦ by linarith [norm_sub_norm_le (mpvState (b z) N) (mpvState (C z) N)])
        (fun N ↦ by linarith [norm_sub_norm_le (mpvState (C z) N) (mpvState (b z) N),
          norm_sub_rev (mpvState (b z) N) (mpvState (C z) N)])
    have hInnerEq : ∀ {m₁ m₂ : ℕ} (T₁ : MPSTensor d m₁) (T₂ : MPSTensor d m₂) (N : ℕ),
        mpvOverlap T₁ T₂ N = ⟪mpvState T₂ N, mpvState T₁ N⟫_ℂ := fun T₁ T₂ N ↦ by
      simp only [mpvOverlap, PiLp.inner_apply, mpvState_apply, RCLike.inner_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.star_def, mul_comm]
    have hE1 : Tendsto (fun N ↦ ⟪mpvState (b y) N - mpvState (C y) N, mpvState (b w) N⟫_ℂ)
        atTop (𝓝 0) :=
      squeeze_zero_norm (fun N ↦ norm_inner_le_norm (𝕜 := ℂ) _ _)
        (by simpa only [zero_mul] using (hSplit y).mul (hNormB w))
    have hE2 : Tendsto (fun N ↦ ⟪mpvState (C y) N, mpvState (b w) N - mpvState (C w) N⟫_ℂ)
        atTop (𝓝 0) :=
      squeeze_zero_norm (fun N ↦ norm_inner_le_norm (𝕜 := ℂ) _ _)
        (by simpa only [mul_zero] using (hNormC y).mul (hSplit w))
    have hTot := (hE1.add hE2).add hCov; simp only [add_zero] at hTot
    exact hTot.congr fun N ↦ by
      rw [hInnerEq (b w) (b y) N, hInnerEq (C w) (C y) N, inner_sub_left, inner_sub_right]; ring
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
      mixedAdjMapLM (actTensor (O a) (b x)) (b y) (Lsupp a x y μ) = Lsupp a x y μ := by
    intro a x y μ; simp only [mixedAdjMapLM_apply, Lsupp]
    calc ∑ i, (b y i)ᴴ * (K y * (τC y * VC a x y μ) * idKron (χ a) (K x)ᴴ) *
            actTensor (O a) (b x) i
        = ∑ i, K y * ((C y i)ᴴ * (τC y * VC a x y μ) * actTensor (O a) (C x) i) *
            idKron (χ a) (K x)ᴴ := Finset.sum_congr rfl fun i _ ↦ by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (b y i)ᴴ (K y), hinterAdj y i, hidK a x i]
          simp only [Matrix.mul_assoc]
      _ = K y * (∑ i, (C y i)ᴴ * (τC y * VC a x y μ) * actTensor (O a) (C x) i) *
            idKron (χ a) (K x)ᴴ := by rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = K y * (τC y * VC a x y μ) * idKron (χ a) (K x)ᴴ := by
          rw [← mixedAdjMapLM_apply, (hCfix a x y).2.1 μ]
  have hLsupp_li : ∀ a x y, LinearIndependent ℂ (Lsupp a x y) := fun a x y ↦
    (ab_li_of_tr_pair (W := fun μ ↦ idKron (χ a) (K x) * WC a x y μ * (K y)ᴴ) fun ν μ ↦ by
      rw [show (K y * (τC y * VC a x y ν) * idKron (χ a) (K x)ᴴ) *
            (idKron (χ a) (K x) * WC a x y μ * (K y)ᴴ) =
          ((K y * (τC y * VC a x y ν) * idKron (χ a) (K x)ᴴ) *
            (idKron (χ a) (K x) * WC a x y μ)) * (K y)ᴴ by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm _ (K y)ᴴ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (K y)ᴴ (K y), hKK y, Matrix.one_mul,
        ← Matrix.mul_assoc (idKron (χ a) (K x)ᴴ) (idKron (χ a) (K x)), idKron_mul, hKK x,
        idKron_one, Matrix.one_mul, ← Matrix.mul_assoc (τC y), (hCfix a x y).2.2 ν μ]).1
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
        atTop (𝓝 (Lsupp a x y μ))) := by
    intro a x y
    have hBact_tend := ab_tendsto_act (O a) (hB x)
    let φ : Fin (permuteMultiplicity σ M₀ a x y) →
        (Matrix (Fin (χ a * k x)) (Fin (k y)) ℂ →ₗ[ℂ] ℂ) :=
      fun μ ↦
        { toFun := fun X ↦ Matrix.trace (Lsupp a x y μ * X)
          map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }
    have hWconv := tendsto_regauged_fixedBasis_matrix_entrywise
      (fun n ↦ Kraus.mixedMapLM (actTensor (O a) (B n x)) (B n y))
      (Kraus.mixedMapLM (actTensor (O a) (b x)) (b y))
      (fun X i j ↦ by
        simp only [Kraus.mixedMapLM_apply, Matrix.sum_apply]
        exact tendsto_finsetSum _ fun p _ ↦
          ab_tendsto_entry (ab_tendsto_mul (ab_tendsto_mul (tendsto_pi_nhds.mp hBact_tend p)
            tendsto_const_nhds) (ab_tendsto_adj (tendsto_pi_nhds.mp (hB y) p))) i j)
      (hMb_mult a x y) (w₀ a x y) (hw₀_fix a x y) φ
      (fun μ ↦ LinearMap.ext fun X ↦ by
        change Matrix.trace (Lsupp a x y μ * Kraus.mixedMapLM _ _ X) =
          Matrix.trace (Lsupp a x y μ * X)
        rw [trace_mul_mixedMapLM, hLsupp_fix a x y μ])
      (hw₀_pair a x y) (fun n ↦ WA n a x y) (fun n ↦ (ab_li_of_tr_pair (hBfix n a x y).2.2).2)
      (fun n ↦ (hBfix n a x y).1)
    let ψ : Fin (permuteMultiplicity σ M₀ a x y) →
        (Matrix (Fin (k y)) (Fin (χ a * k x)) ℂ →ₗ[ℂ] ℂ) :=
      fun ν ↦
        { toFun := fun Y ↦ Matrix.trace (Y * w₀ a x y ν)
          map_add' := fun X Y ↦ by rw [Matrix.add_mul, Matrix.trace_add]
          map_smul' := fun c X ↦ by rw [Matrix.smul_mul, Matrix.trace_smul]; rfl }
    have hLconv := tendsto_regauged_fixedBasis_matrix_entrywise
      (fun n ↦ mixedAdjMapLM (actTensor (O a) (B n x)) (B n y))
      (mixedAdjMapLM (actTensor (O a) (b x)) (b y))
      (fun Y i j ↦ by
        simp only [mixedAdjMapLM_apply, Matrix.sum_apply]
        exact tendsto_finsetSum _ fun p _ ↦
          ab_tendsto_entry (ab_tendsto_mul (ab_tendsto_mul (ab_tendsto_adj (tendsto_pi_nhds.mp
            (hB y) p)) tendsto_const_nhds) (tendsto_pi_nhds.mp hBact_tend p)) i j)
      (by rw [mixedAdjMapLM_charpoly_eq, hMb_mult a x y]) (Lsupp a x y) (hLsupp_fix a x y) ψ
      (fun ν ↦ LinearMap.ext fun Y ↦ by
        change Matrix.trace (mixedAdjMapLM _ _ Y * w₀ a x y ν) = Matrix.trace (Y * w₀ a x y ν)
        rw [← trace_mul_mixedMapLM, hw₀_fix a x y ν])
      (fun ν μ ↦ by
        change Matrix.trace (Lsupp a x y μ * w₀ a x y ν) = if ν = μ then 1 else 0
        rw [hw₀_pair a x y μ ν]; simp [eq_comm])
      (fun n μ ↦ σs n y * VA n a x y μ) (fun n ↦ (ab_li_of_tr_pair (hBfix n a x y).2.2).1)
      (fun n ↦ (hBfix n a x y).2.1)
    let Dmat : ℕ → Matrix (Fin (permuteMultiplicity σ M₀ a x y))
        (Fin (permuteMultiplicity σ M₀ a x y)) ℂ :=
      fun n ν μ ↦ Matrix.trace ((σs n y * VA n a x y μ) * w₀ a x y ν)
    have hWpi : ∀ μ, Tendsto (fun n ↦ ∑ ν, (Cmat a x y n)⁻¹ ν μ • WA n a x y ν)
        atTop (𝓝 (w₀ a x y μ)) :=
      fun μ ↦ tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hWconv.2 μ i j
    have hLpi : ∀ μ, Tendsto (fun n ↦ ∑ ν, (Dmat n)⁻¹ ν μ • (σs n y * VA n a x y ν))
        atTop (𝓝 (Lsupp a x y μ)) :=
      fun μ ↦ tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hLconv.2 μ i j
    let Pmat : ℕ → Matrix (Fin (permuteMultiplicity σ M₀ a x y))
        (Fin (permuteMultiplicity σ M₀ a x y)) ℂ := fun n ↦ (Dmat n)⁻¹ᵀ * (Cmat a x y n)⁻¹
    have hP_tend : Tendsto Pmat atTop (𝓝 1) :=
      tendsto_pi_nhds.mpr fun α ↦ tendsto_pi_nhds.mpr fun β ↦ by
        have htr := ab_tendsto_tr (ab_tendsto_mul (hLpi α) (hWpi β))
        rw [hw₀_pair a x y α β] at htr
        refine htr.congr fun n ↦ ?_
        simp only [Pmat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_mul, Matrix.mul_sum,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
          (hBfix n a x y).2.2]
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
    have hCD_tend : Tendsto (fun n ↦ Cmat a x y n * (Dmat n)ᵀ) atTop (𝓝 1) := by
      refine hPinv.congr' ?_
      filter_upwards [hWconv.1, hLconv.1] with n hCn hDn
      have hPmul : Pmat n * (Cmat a x y n * (Dmat n)ᵀ) = 1 := by
        have hCmul : (Cmat a x y n)⁻¹ * Cmat a x y n = 1 :=
          Matrix.nonsing_inv_mul (Cmat a x y n)
            ((Matrix.isUnit_iff_isUnit_det (Cmat a x y n)).mp hCn)
        have hDmul : (Dmat n)⁻¹ᵀ * (Dmat n)ᵀ = 1 := by
          rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv (Dmat n)
            ((Matrix.isUnit_iff_isUnit_det (Dmat n)).mp hDn), Matrix.transpose_one]
        simp only [Pmat, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Cmat a x y n)⁻¹ (Cmat a x y n), hCmul, Matrix.one_mul, hDmul]
      have hPunit : IsUnit (Pmat n) := ⟨⟨Pmat n, Cmat a x y n * (Dmat n)ᵀ, hPmul,
        (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hPmul⟩, rfl⟩
      rw [← Matrix.mul_one (Pmat n)⁻¹, ← hPmul, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hPunit), Matrix.one_mul]
    refine ⟨hWconv.1, hWpi, fun μ ↦ ?_⟩
    have hcomb : Tendsto (fun n ↦ ∑ α, (Cmat a x y n * (Dmat n)ᵀ) μ α •
          (∑ ν, (Dmat n)⁻¹ ν α • (σs n y * VA n a x y ν)))
        atTop (𝓝 (∑ α, (1 : Matrix _ _ ℂ) μ α • Lsupp a x y α)) :=
      tendsto_finsetSum _ fun α _ ↦ (ab_tendsto_entry hCD_tend μ α).smul (hLpi α)
    rw [show ∑ α, (1 : Matrix _ _ ℂ) μ α • Lsupp a x y α = Lsupp a x y μ by
      simp [Matrix.one_apply]] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hLconv.1] with n hDn
    have hDmul : (Dmat n)ᵀ * (Dmat n)⁻¹ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul (Dmat n)
        ((Matrix.isUnit_iff_isUnit_det (Dmat n)).mp hDn), Matrix.transpose_one]
    simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← Finset.sum_smul]; congr 1
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun
      (show (Cmat a x y n * (Dmat n)ᵀ) * (Dmat n)⁻¹ᵀ = Cmat a x y n by
        rw [Matrix.mul_assoc, hDmul, Matrix.mul_one]) μ) ν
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
          (idKron (χ a) (K x)ᴴ * w₀ a x z ν) := fun a x z₀ z μ ν u ↦ by
    have hτC_inv :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hτC_pd z₀).isUnit)
    simp only [Lsupp, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (K z₀)ᴴ (K z₀), hKK z₀, Matrix.one_mul,
      ← Matrix.mul_assoc (τC z₀)⁻¹ (τC z₀), hτC_inv, Matrix.one_mul,
      ← Matrix.mul_assoc (idKron (χ a) (K x)ᴴ),
      ab_evalWord_intertwine_left _ _ _ (hidK a x) u]
    simp only [Matrix.mul_assoc]
  refine ⟨G, w₀, hWhat_tend, fun a x z₀ μ ν u hu ↦ ?_, fun a x z₀ z hz μ ν u hu ↦ ?_⟩
  · have hτC_inv :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hτC_pd z₀).isUnit)
    have htl := ab_tendsto_mul
      (ab_tendsto_mul (hσVhat_tend a x z₀ μ) (ab_tendsto_word (ab_tendsto_act (O a) (hB x)) u))
      (hWhat_tend a x z₀ ν)
    have h1 : Lsupp a x z₀ μ * Kraus.evalWord (actTensor (O a) (b x)) u * w₀ a x z₀ ν =
        (if μ = ν then (1 : ℂ) else 0) • (τ z₀ * Kraus.evalWord (b z₀) u) := by
      refine tendsto_nhds_unique (htl.congr fun n ↦ ?_)
        (tendsto_const_nhds.smul (ab_tendsto_mul (hστ z₀) (ab_tendsto_word (hB z₀) u)))
      have hred := ab_evalWord_sandwiched (hActHat n a x) ⟨z₀, μ⟩ ⟨z₀, ν⟩ hu
      rw [Matrix.mul_assoc (σs n z₀), Matrix.mul_assoc (σs n z₀), hred]
      by_cases hμν : μ = ν
      · subst hμν; simp
      · have hne : (⟨z₀, μ⟩ : (y : Fin s) × Fin (permuteMultiplicity σ M₀ a x y)) ≠ ⟨z₀, ν⟩ :=
          fun h0 ↦ hμν (by simpa using h0)
        simp [hμν, hne]
    have hRHS : (τC z₀)⁻¹ * (K z₀)ᴴ *
          ((if μ = ν then (1 : ℂ) else 0) • (τ z₀ * Kraus.evalWord (b z₀) u)) =
        (if μ = ν then (1 : ℂ) else 0) • (Kraus.evalWord (C z₀) u * (K z₀)ᴴ) := by
      rw [Matrix.mul_smul]; congr 1
      rw [Matrix.mul_assoc (τC z₀)⁻¹, ← Matrix.mul_assoc (K z₀)ᴴ (τ z₀), hKτ z₀,
        ← Matrix.mul_assoc (τC z₀)⁻¹, ← Matrix.mul_assoc (τC z₀)⁻¹ (τC z₀), hτC_inv,
        Matrix.one_mul]
      exact ab_evalWord_intertwine_left _ _ _ (hinter z₀) u
    rw [← hLHS a x z₀ z₀ μ ν u, ← hRHS]; exact congrArg (fun M ↦ (τC z₀)⁻¹ * (K z₀)ᴴ * M) h1
  · have htl := ab_tendsto_mul
      (ab_tendsto_mul (hσVhat_tend a x z₀ μ) (ab_tendsto_word (ab_tendsto_act (O a) (hB x)) u))
      (hWhat_tend a x z ν)
    have h1 : Lsupp a x z₀ μ * Kraus.evalWord (actTensor (O a) (b x)) u * w₀ a x z ν = 0 := by
      refine tendsto_nhds_unique (htl.congr fun n ↦ ?_) tendsto_const_nhds
      have hne : (⟨z₀, μ⟩ : (y : Fin s) × Fin (permuteMultiplicity σ M₀ a x y)) ≠ ⟨z, ν⟩ :=
        fun h0 ↦ hz (Sigma.mk.inj_iff.mp h0).1
      have hred := ab_evalWord_sandwiched (hActHat n a x) ⟨z₀, μ⟩ ⟨z, ν⟩ hu
      simp only [hne, ↓reduceDIte] at hred
      rw [Matrix.mul_assoc (σs n z₀), Matrix.mul_assoc (σs n z₀), hred, Matrix.mul_zero]
    rw [← hLHS a x z₀ z μ ν u, h1, Matrix.mul_zero]

end MPSTensor.MPOSymmetry
