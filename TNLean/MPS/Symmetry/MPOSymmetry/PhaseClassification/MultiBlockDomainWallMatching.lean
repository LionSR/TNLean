/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockLimitBlockMatching
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockDomainWallEnergy

/-!
# Anti-translation-invariant domain-wall block non-collision and bijective limit matching

Proves that distinct blocks along a uniformly gapped multi-block ground-space sequence cannot
collide in the limit:

1. `supportProj_mul_transferRemainder_supportProj_eq_zero`: for a unital Kraus channel preserving
   an orthogonal support projection `P` (`P * b i * (1 - P) = 0`), the compressed transfer-map
   remainder `P * ((Kraus.transferMap b ^ a - unitalStationaryProj τ) P) * P` vanishes identically.
2. `domainWall_collision_contradiction`: if two distinct blocks `x₁ ≠ x₂` have gauge-phase
   equivalent stationary support compressions `C₁ ~_GP C₂`, the anti-translation-invariant
   domain-wall state `Ψ_{2m}^{(n)} = Φ_{2m}^{(n)} - T_{2m}^m Φ_{2m}^{(n)}` yields `2 Δ ≤ 0`
   after sending `m → ∞` at fixed `n` and then `n → ∞`, a contradiction.
3. `injective_limit_block_matching_of_uniform_gap`: upgrades the limit block matching `σ` of
   `exists_limit_block_match_of_groundSpace` to a permutation `σ : Equiv.Perm (Fin s)`.

Source: Schuch–Pérez-García–Cirac, `arXiv:1010.3732`, §II.F & Appendix C;
Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §5.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter Topology ManyBody MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix ComplexOrder MatrixOrder InnerProductSpace NNReal ENNReal
open scoped Matrix.Norms.Operator

namespace MPSTensor.MPOSymmetry

/-! ### Support-projection and Hamiltonian-shift lemmas -/

private theorem hamiltonian_translationInvariant_sub_smul_one {d N : ℕ} [NeZero N] (h2 : 2 ≤ N)
    (h : MPOTensor.ChainOperator d 2) (c : ℂ) :
    (Interaction.translationInvariant N (h - c • 1)).hamiltonian =
      (Interaction.translationInvariant N h).hamiltonian - ((N : ℂ) * c) • 1 := by
  simp only [Interaction.hamiltonian, Interaction.translationInvariant_term_of_le _ h2,
    placeAlong_sub, placeAlong_smul, placeAlong_one, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

private theorem trace_mul_transferMap_pow {d k : ℕ} {b : MPSTensor d k}
    {τ : Matrix (Fin k) (Fin k) ℂ} (hFix : Kraus.adjointMap b τ = τ) :
    ∀ (a : ℕ) (M : Matrix (Fin k) (Fin k) ℂ),
      (τ * (Kraus.transferMap b ^ a) M).trace = (τ * M).trace
  | 0, M => by simp
  | a + 1, M => by
    rw [pow_succ', mul_apply_eq_comp]
    have hstep : ∀ Z, (τ * Kraus.transferMap b Z).trace = (τ * Z).trace := fun Z ↦ by
      have h := Kraus.trace_mul_mapLM_adjoint b rfl τ Z
      simp only [Kraus.mapLM_apply, Kraus.map_apply, Matrix.conjTranspose_conjTranspose] at h
      rwa [show (∑ i, (b i)ᴴ * τ * b i) = τ from hFix] at h
    rw [hstep, trace_mul_transferMap_pow hFix a M]

/-- **Vanishing of the support-compressed transfer-map remainder:** if `b` is a unital Kraus
channel whose orthogonal support projection `P` satisfies the upper-triangularity condition
`P * b i * (1 - P) = 0`, and `τ` has trace one with `τ * P = τ`, then
`P * ((Kraus.transferMap b ^ a - unitalStationaryProj τ) P) * P = 0` for every `a : ℕ`. -/
theorem supportProj_mul_transferRemainder_supportProj_eq_zero {d k : ℕ}
    {b : MPSTensor d k} {τ P : Matrix (Fin k) (Fin k) ℂ}
    (hU : Kraus.IsUnital b) (hTr : τ.trace = 1) (hP : IsOrthogonalProjection P)
    (hUp : ∀ i, P * b i * (1 - P) = 0) (hτP : τ * P = τ) (a : ℕ) :
    P * ((Kraus.transferMap b ^ a - unitalStationaryProj τ) P) * P = 0 := by
  have hPb : ∀ i, P * b i * P = P * b i := fun i ↦ by
    have h := hUp i; rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h; exact h.symm
  have hPbH : ∀ i, P * (b i)ᴴ * P = (b i)ᴴ * P := fun i ↦ by
    simpa only [Matrix.conjTranspose_mul, hP.1.eq, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose (hPb i)
  have hCompress : ∀ Z : Matrix (Fin k) (Fin k) ℂ,
      P * Kraus.transferMap b Z * P = P * Kraus.transferMap b (P * Z * P) * P := fun Z ↦ by
    simp only [Kraus.transferMap_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc P * (b i * Z * (b i)ᴴ) * P = (P * b i * P) * Z * (P * (b i)ᴴ * P) := by
          rw [hPb i, hPbH i]; simp only [Matrix.mul_assoc]
      _ = P * (b i * (P * Z * P) * (b i)ᴴ) * P := by simp only [Matrix.mul_assoc]
  have h1U : Kraus.transferMap b 1 = 1 := Kraus.map_one_of_isUnital b hU
  have hPow : ∀ n : ℕ, P * ((Kraus.transferMap b ^ n) P) * P = P := fun n ↦ by
    induction n with
    | zero => simp only [pow_zero, one_apply_eq_self, hP.2]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, hCompress, ih]
      have h1 := hCompress 1
      rw [h1U, Matrix.mul_one, hP.2] at h1
      exact h1.symm
  simp only [LinearMap.sub_apply, Matrix.mul_sub, Matrix.sub_mul, hPow a, unitalStationaryProj,
    LinearMap.coe_mk, AddHom.coe_mk, hτP, hTr, one_smul, Matrix.mul_one, hP.2, sub_self]

private theorem trace_mul_bondTransfer_eq_zero_of_supportProj_eq_zero {d k : ℕ}
    {b : MPSTensor d k} {τ P Z : Matrix (Fin k) (Fin k) ℂ}
    (hP : IsOrthogonalProjection P) (hUp : ∀ i, P * b i * (1 - P) = 0)
    (hτL : P * τ = τ) (hτR : τ * P = τ) (hZ : P * Z * P = 0)
    (h : MPOTensor.ChainOperator d 2) :
    (τ * bondTransfer b b 1 h Z).trace = 0 := by
  have hPb : ∀ i, P * b i * P = P * b i := fun i ↦ by
    have h := hUp i; rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h; exact h.symm
  have hPb2 : ∀ i j, P * (b i * 1 * b j) * P = P * (b i * 1 * b j) := fun i j ↦ by
    simp only [Matrix.mul_one]
    calc P * (b i * b j) * P = (P * b i * P) * b j * P := by
          rw [hPb i]; simp only [Matrix.mul_assoc]
      _ = P * b i * (P * b j * P) := by simp only [Matrix.mul_assoc]
      _ = P * (b i * b j) := by rw [hPb j, ← Matrix.mul_assoc, hPb i, Matrix.mul_assoc]
  have hPb2H : ∀ i j, P * (b i * 1 * b j)ᴴ * P = (b i * 1 * b j)ᴴ * P := fun i j ↦ by
    simpa only [Matrix.conjTranspose_mul, hP.1.eq, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose (hPb2 i j)
  have hW : P * bondTransfer b b 1 h Z * P = 0 := by
    simp only [bondTransfer, LinearMap.sum_apply, LinearMap.smul_apply, conjLM, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    have hterm : P * ((b (t 0) * 1 * b (t 1)) * Z * (b (s 0) * 1 * b (s 1))ᴴ) * P = 0 := by
      calc P * ((b (t 0) * 1 * b (t 1)) * Z * (b (s 0) * 1 * b (s 1))ᴴ) * P
          = (P * (b (t 0) * 1 * b (t 1)) * P) * Z * (P * (b (s 0) * 1 * b (s 1))ᴴ * P) := by
            rw [hPb2, hPb2H]; simp only [Matrix.mul_assoc]
        _ = P * (b (t 0) * 1 * b (t 1)) * (P * Z * P) * (b (s 0) * 1 * b (s 1))ᴴ * P := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by simp only [hZ, Matrix.mul_zero, Matrix.zero_mul]
    rw [hterm, smul_zero]
  calc (τ * bondTransfer b b 1 h Z).trace
      = ((P * τ * P) * bondTransfer b b 1 h Z).trace := by rw [hτL, hτR]
    _ = (τ * (P * bondTransfer b b 1 h Z * P)).trace := by
        rw [show (P * τ * P) * bondTransfer b b 1 h Z = P * (τ * (P * bondTransfer b b 1 h Z)) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hW, Matrix.mul_zero, Matrix.trace_zero]

private theorem tendsto_transferCLM {d k : ℕ} {B : ℕ → MPSTensor d k} {b : MPSTensor d k}
    (hB : Tendsto B atTop (𝓝 b)) :
    Tendsto (fun n ↦ Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k) (Fin k) ℂ)
      (Kraus.transferMap (B n))) atTop
      (𝓝 (Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k) (Fin k) ℂ)
        (Kraus.transferMap b))) :=
  (show Continuous (fun A : MPSTensor d k ↦ Module.End.toContinuousLinearMap (𝕜 := ℂ)
      (Matrix (Fin k) (Fin k) ℂ) (Kraus.transferMap A)) from
    continuous_clm_apply.mpr fun _ ↦ continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).mul continuous_const).mul
        (continuous_id.matrix_conjTranspose.comp (continuous_apply i))).continuousAt.tendsto.comp hB

private theorem tendsto_unitalStationaryProjCLM {k : ℕ}
    {σ : ℕ → Matrix (Fin k) (Fin k) ℂ} {τ : Matrix (Fin k) (Fin k) ℂ}
    (hσ : Tendsto σ atTop (𝓝 τ)) :
    Tendsto (fun n ↦ Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k) (Fin k) ℂ)
      (unitalStationaryProj (σ n))) atTop
      (𝓝 (Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k) (Fin k) ℂ)
        (unitalStationaryProj τ))) :=
  (show Continuous (fun S : Matrix (Fin k) (Fin k) ℂ ↦ Module.End.toContinuousLinearMap (𝕜 := ℂ)
      (Matrix (Fin k) (Fin k) ℂ) (unitalStationaryProj S)) from
    continuous_clm_apply.mpr fun _ ↦
      ((continuous_id.matrix_trace.comp (continuous_id.mul continuous_const)).smul
        continuous_const)).continuousAt.tendsto.comp hσ

private theorem tendsto_rectMatMul {p q r : ℕ}
    {A : ℕ → Matrix (Fin p) (Fin q) ℂ} {A₀ : Matrix (Fin p) (Fin q) ℂ}
    {B : ℕ → Matrix (Fin q) (Fin r) ℂ} {B₀ : Matrix (Fin q) (Fin r) ℂ}
    (hA : Tendsto A atTop (𝓝 A₀)) (hB : Tendsto B atTop (𝓝 B₀)) :
    Tendsto (fun n ↦ A n * B n) atTop (𝓝 (A₀ * B₀)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun k _ ↦
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA i) k).mul
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hB k) j)

private theorem tendsto_bondTransfer_apply {d k₁ k₂ : ℕ}
    {A : ℕ → MPSTensor d k₁} {a : MPSTensor d k₁} (hA : Tendsto A atTop (𝓝 a))
    {B : ℕ → MPSTensor d k₂} {b : MPSTensor d k₂} (hB : Tendsto B atTop (𝓝 b))
    (M : Matrix (Fin k₁) (Fin k₂) ℂ)
    {h : ℕ → MPOTensor.ChainOperator d 2} {h₀ : MPOTensor.ChainOperator d 2}
    (hh : Tendsto h atTop (𝓝 h₀)) (Z : Matrix (Fin k₂) (Fin k₂) ℂ) :
    Tendsto (fun n ↦ bondTransfer (A n) (B n) M (h n) Z) atTop (𝓝 (bondTransfer a b M h₀ Z)) := by
  simp only [bondTransfer, LinearMap.sum_apply, LinearMap.smul_apply, conjLM, LinearMap.coe_mk,
    AddHom.coe_mk]
  refine tendsto_finsetSum Finset.univ fun s _ ↦ tendsto_finsetSum Finset.univ fun t _ ↦ ?_
  have hhst := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hh s) t
  have h1 := tendsto_rectMatMul (tendsto_rectMatMul (tendsto_pi_nhds.mp hA (t 0))
    (tendsto_const_nhds (x := M))) (tendsto_pi_nhds.mp hB (t 1))
  have h2 := continuous_id.matrix_conjTranspose.continuousAt.tendsto.comp
    (tendsto_rectMatMul (tendsto_rectMatMul (tendsto_pi_nhds.mp hA (s 0))
      (tendsto_const_nhds (x := M))) (tendsto_pi_nhds.mp hB (s 1)))
  exact hhst.smul (tendsto_rectMatMul (tendsto_rectMatMul h1 (tendsto_const_nhds (x := Z))) h2)

private theorem trace_mul_bondTransfer_sub_smul_one_eq_zero {d k : ℕ}
    {A : MPSTensor d k} (hU : Kraus.IsUnital A)
    {σ : Matrix (Fin k) (Fin k) ℂ} (hTr : σ.trace = 1)
    (h : MPOTensor.ChainOperator d 2) {c : ℂ} (hc : c = (σ * bondTransfer A A 1 h 1).trace) :
    (σ * bondTransfer A A 1 (h - c • 1) 1).trace = 0 := by
  have hW1 : bondTransfer A A 1 (1 : MPOTensor.ChainOperator d 2) 1 = 1 := by
    simp only [bondTransfer, LinearMap.sum_apply, LinearMap.smul_apply, conjLM, LinearMap.coe_mk,
      AddHom.coe_mk]
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Matrix.mul_one, Matrix.conjTranspose_mul]
    have heq : (∑ s : Fin 2 → Fin d, A (s 0) * A (s 1) * ((A (s 1))ᴴ * (A (s 0))ᴴ)) =
        ∑ a : Fin d, A a * (∑ b : Fin d, A b * (A b)ᴴ) * (A a)ᴴ := by
      rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin d))
        (fun s : Fin 2 → Fin d ↦ A (s 0) * A (s 1) * ((A (s 1))ᴴ * (A (s 0))ᴴ))
        (fun p : Fin d × Fin d ↦ A p.1 * A p.2 * ((A p.2)ᴴ * (A p.1)ᴴ)) (fun _ ↦ rfl),
        Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ ↦ by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    have hU' : ∑ b : Fin d, A b * (A b)ᴴ = 1 := hU
    rw [heq]; simp_rw [hU', Matrix.mul_one]; exact hU'
  have hsub : bondTransfer A A 1 (h - c • 1) 1 =
      bondTransfer A A 1 h 1 - c • bondTransfer A A 1 (1 : MPOTensor.ChainOperator d 2) 1 := by
    ext i j
    simp [bondTransfer, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  rw [hsub, hW1, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
    Matrix.trace_smul, hTr, smul_eq_mul, mul_one, hc, sub_self]

private theorem tendsto_tsum_PR_zero {d k₁ k₂ : ℕ}
    {B₁ : ℕ → MPSTensor d k₁} {b₁ : MPSTensor d k₁} (hb₁Lim : Tendsto B₁ atTop (𝓝 b₁))
    (hb₁U : Kraus.IsUnital b₁)
    {σ₁ : ℕ → Matrix (Fin k₁) (Fin k₁) ℂ} {τ₁ : Matrix (Fin k₁) (Fin k₁) ℂ}
    (hτ₁Lim : Tendsto σ₁ atTop (𝓝 τ₁)) (hτ₁Tr : τ₁.trace = 1)
    {σ₂ : ℕ → Matrix (Fin k₂) (Fin k₂) ℂ} {τ₂ : Matrix (Fin k₂) (Fin k₂) ℂ}
    (hτ₂Lim : Tendsto σ₂ atTop (𝓝 τ₂))
    {P₁ : Matrix (Fin k₁) (Fin k₁) ℂ} {P₂ : Matrix (Fin k₂) (Fin k₂) ℂ}
    (hP₁ : IsOrthogonalProjection P₁) (hUp₁ : ∀ i, P₁ * b₁ i * (1 - P₁) = 0)
    (hτ₁L : P₁ * τ₁ = τ₁) (hτ₁R : τ₁ * P₁ = τ₁)
    {hShift : ℕ → MPOTensor.ChainOperator d 2} {hShift₀ : MPOTensor.ChainOperator d 2}
    (hhShiftLim : Tendsto hShift atTop (𝓝 hShift₀))
    {N₀ : ℕ} {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hBound : ∀ n, N₀ ≤ n → ∀ a : ℕ, ‖Module.End.toContinuousLinearMap (𝕜 := ℂ)
      (Matrix (Fin k₁) (Fin k₁) ℂ) (Kraus.transferMap (B₁ n) ^ a - unitalStationaryProj (σ₁ n))‖ ≤
      C * r ^ a) :
    Tendsto (fun n ↦ ∑' a : ℕ, (σ₂ n * P₂).trace *
      (σ₁ n * bondTransfer (B₁ n) (B₁ n) 1 (hShift n)
        ((Kraus.transferMap (B₁ n) ^ a - unitalStationaryProj (σ₁ n)) P₁)).trace) atTop (𝓝 0) := by
  let g : ℕ → Matrix (Fin k₁) (Fin k₁) ℂ →ₗ[ℂ] ℂ := fun n ↦
    LinearMap.mk (AddHom.mk (fun Z ↦ (σ₂ n * P₂).trace *
      (σ₁ n * bondTransfer (B₁ n) (B₁ n) 1 (hShift n) Z).trace)
      (fun _ _ ↦ by simp [map_add, mul_add]))
      (fun _ _ ↦ by simp [map_smul, mul_left_comm])
  let g₀ : Matrix (Fin k₁) (Fin k₁) ℂ →ₗ[ℂ] ℂ :=
    LinearMap.mk (AddHom.mk (fun Z ↦ (τ₂ * P₂).trace *
      (τ₁ * bondTransfer b₁ b₁ 1 hShift₀ Z).trace)
      (fun _ _ ↦ by simp [map_add, mul_add]))
      (fun _ _ ↦ by simp [map_smul, mul_left_comm])
  have hg : ∀ Z, Tendsto (fun n ↦ g n Z) atTop (𝓝 (g₀ Z)) := fun Z ↦
    (continuous_id.matrix_trace.continuousAt.tendsto.comp
      (hτ₂Lim.mul tendsto_const_nhds)).mul
      (continuous_id.matrix_trace.continuousAt.tendsto.comp
        (hτ₁Lim.mul (tendsto_bondTransfer_apply hb₁Lim hb₁Lim 1 hhShiftLim Z)))
  have hres := tendsto_tsum_linear_stationaryRemainder_zero hg tendsto_const_nhds
    (fun a ↦ by
      have hsub := ((tendsto_transferCLM hb₁Lim).pow a).sub (tendsto_unitalStationaryProjCLM hτ₁Lim)
      rw [← map_pow, ← map_sub] at hsub
      exact hsub.congr fun n ↦ by rw [← map_pow, ← map_sub])
    hC hr0 hr1 hBound fun a ↦ by
      change (τ₂ * P₂).trace * (τ₁ * bondTransfer b₁ b₁ 1 hShift₀
        ((Kraus.transferMap b₁ ^ a - unitalStationaryProj τ₁) P₁)).trace = 0
      rw [trace_mul_bondTransfer_eq_zero_of_supportProj_eq_zero hP₁ hUp₁ hτ₁L hτ₁R
        (supportProj_mul_transferRemainder_supportProj_eq_zero hb₁U hτ₁Tr hP₁ hUp₁ hτ₁R a),
        mul_zero]
  exact hres.congr fun n ↦ tsum_congr fun a ↦ rfl

private theorem tendsto_tsum_RP_zero {d k₁ k₂ : ℕ}
    {B₁ : ℕ → MPSTensor d k₁} {b₁ : MPSTensor d k₁} (hb₁Lim : Tendsto B₁ atTop (𝓝 b₁))
    {σ₁ : ℕ → Matrix (Fin k₁) (Fin k₁) ℂ} {τ₁ : Matrix (Fin k₁) (Fin k₁) ℂ}
    (hτ₁Lim : Tendsto σ₁ atTop (𝓝 τ₁)) (hτ₁Fix : Kraus.adjointMap b₁ τ₁ = τ₁)
    (hτ₁Tr : τ₁.trace = 1)
    {σ₂ : ℕ → Matrix (Fin k₂) (Fin k₂) ℂ} {τ₂ : Matrix (Fin k₂) (Fin k₂) ℂ}
    (hτ₂Lim : Tendsto σ₂ atTop (𝓝 τ₂))
    (P₁ : Matrix (Fin k₁) (Fin k₁) ℂ) (Y : Matrix (Fin k₂) (Fin k₁) ℂ) (hYτ₂Y : Yᴴ * τ₂ * Y = τ₁)
    {hShift : ℕ → MPOTensor.ChainOperator d 2} {hShift₀ : MPOTensor.ChainOperator d 2}
    (hhShiftLim : Tendsto hShift atTop (𝓝 hShift₀))
    {N₀ : ℕ} {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hBound : ∀ n, N₀ ≤ n → ∀ a : ℕ, ‖Module.End.toContinuousLinearMap (𝕜 := ℂ)
      (Matrix (Fin k₁) (Fin k₁) ℂ) (Kraus.transferMap (B₁ n) ^ a - unitalStationaryProj (σ₁ n))‖ ≤
      C * r ^ a) :
    Tendsto (fun n ↦ ∑' a : ℕ, (σ₁ n * P₁).trace *
      (σ₂ n * (Y * (Kraus.transferMap (B₁ n) ^ a - unitalStationaryProj (σ₁ n))
        (bondTransfer (B₁ n) (B₁ n) 1 (hShift n) 1) * Yᴴ)).trace) atTop (𝓝 0) := by
  let g : ℕ → Matrix (Fin k₁) (Fin k₁) ℂ →ₗ[ℂ] ℂ := fun n ↦
    LinearMap.mk (AddHom.mk (fun Z ↦ (σ₁ n * P₁).trace * (σ₂ n * (Y * Z * Yᴴ)).trace)
      (fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul, mul_add]))
      (fun _ _ ↦ by simp [Matrix.mul_smul, Matrix.smul_mul, mul_left_comm])
  let g₀ : Matrix (Fin k₁) (Fin k₁) ℂ →ₗ[ℂ] ℂ :=
    LinearMap.mk (AddHom.mk (fun Z ↦ (τ₁ * P₁).trace * (τ₂ * (Y * Z * Yᴴ)).trace)
      (fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul, mul_add]))
      (fun _ _ ↦ by simp [Matrix.mul_smul, Matrix.smul_mul, mul_left_comm])
  have hg : ∀ Z, Tendsto (fun n ↦ g n Z) atTop (𝓝 (g₀ Z)) := fun Z ↦
    (continuous_id.matrix_trace.continuousAt.tendsto.comp (hτ₁Lim.mul tendsto_const_nhds)).mul
      (continuous_id.matrix_trace.continuousAt.tendsto.comp (hτ₂Lim.mul tendsto_const_nhds))
  have hres := tendsto_tsum_linear_stationaryRemainder_zero hg
    (tendsto_bondTransfer_apply hb₁Lim hb₁Lim 1 hhShiftLim 1)
    (fun a ↦ by
      have hsub := ((tendsto_transferCLM hb₁Lim).pow a).sub (tendsto_unitalStationaryProjCLM hτ₁Lim)
      rw [← map_pow, ← map_sub] at hsub
      exact hsub.congr fun n ↦ by rw [← map_pow, ← map_sub])
    hC hr0 hr1 hBound fun a ↦ by
      change (τ₁ * P₁).trace * (τ₂ * (Y * ((Kraus.transferMap b₁ ^ a - unitalStationaryProj τ₁)
        (bondTransfer b₁ b₁ 1 hShift₀ 1)) * Yᴴ)).trace = 0
      have hcyc : ∀ Z : Matrix (Fin k₁) (Fin k₁) ℂ, (τ₂ * (Y * Z * Yᴴ)).trace = (τ₁ * Z).trace :=
        fun Z ↦ by
          rw [← hYτ₂Y, show τ₂ * (Y * Z * Yᴴ) = (τ₂ * Y * Z) * Yᴴ by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      rw [hcyc, LinearMap.sub_apply, Matrix.mul_sub, Matrix.trace_sub,
        trace_mul_transferMap_pow hτ₁Fix]
      simp [unitalStationaryProj, hτ₁Tr]
  exact hres.congr fun n ↦ tsum_congr fun a ↦ rfl

/-! ### Anti-translation-invariant domain-wall contradiction and bijective limit matching -/

/-- The range projection of an isometry onto the support of a positive fixed point of the adjoint
channel is an orthogonal projection, invariant under the Kraus operators, fixing the state. -/
private theorem supportProj_invariant_of_adjointMap_fixed {d k E : ℕ} {b : MPSTensor d k}
    {τ : Matrix (Fin k) (Fin k) ℂ} (hτPSD : τ.PosSemidef) (hτFix : Kraus.adjointMap b τ = τ)
    {K : Matrix (Fin k) (Fin E) ℂ} (hSupp : K * Kᴴ = hτPSD.supportProj) :
    IsOrthogonalProjection (K * Kᴴ) ∧ (∀ i, (K * Kᴴ) * b i * (1 - K * Kᴴ) = 0) ∧
      (K * Kᴴ) * τ = τ ∧ τ * (K * Kᴴ) = τ := by
  have h0 := Kraus.lowerZero_of_posSemidef_fixedPoint (fun i ↦ (b i)ᴴ) τ hτPSD
    (by simpa only [Kraus.map_apply, Matrix.conjTranspose_conjTranspose,
      Kraus.adjointMap_apply] using hτFix)
  refine ⟨by simpa only [Kraus.stationaryProj, ← hSupp] using h0.1, fun i ↦ by
    simpa only [Kraus.stationaryProj, ← hSupp, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.mul_assoc] using congrArg Matrix.conjTranspose (h0.2 i),
    by rw [hSupp]; exact hτPSD.supportProj_mul_self,
    by rw [hSupp]; exact hτPSD.mul_supportProj_self⟩

/-- The partial isometry `X = K₁ U K₂ᴴ` built from a unitary `U` intertwining the compressed
stationary states carries each support projection and stationary state to the other. -/
private theorem partialIsometry_conj_stationary {k₁ k₂ E : ℕ}
    {K₁ : Matrix (Fin k₁) (Fin E) ℂ} {K₂ : Matrix (Fin k₂) (Fin E) ℂ}
    (hK₁ : K₁.IsIsometry) (hK₂ : K₂.IsIsometry) {U : Matrix (Fin E) (Fin E) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin E) ℂ)
    {τ₁ : Matrix (Fin k₁) (Fin k₁) ℂ} {τ₂ : Matrix (Fin k₂) (Fin k₂) ℂ}
    (hτ₁L : K₁ * K₁ᴴ * τ₁ = τ₁) (hτ₁R : τ₁ * (K₁ * K₁ᴴ) = τ₁)
    (hτ₂L : K₂ * K₂ᴴ * τ₂ = τ₂) (hτ₂R : τ₂ * (K₂ * K₂ᴴ) = τ₂)
    (hUρ : U * (K₂ᴴ * τ₂ * K₂) * Uᴴ = K₁ᴴ * τ₁ * K₁)
    {X : Matrix (Fin k₁) (Fin k₂) ℂ} {Y : Matrix (Fin k₂) (Fin k₁) ℂ}
    (hX : X = K₁ * U * K₂ᴴ) (hY : Y = Xᴴ) :
    X * Xᴴ = K₁ * K₁ᴴ ∧ Y * Yᴴ = K₂ * K₂ᴴ ∧ Yᴴ * τ₂ * Y = τ₁ ∧ Xᴴ * τ₁ * X = τ₂ := by
  subst hY; subst hX
  have hUHU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUUH : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hUρ' : Uᴴ * (K₁ᴴ * τ₁ * K₁) * U = K₂ᴴ * τ₂ * K₂ := by
    rw [← hUρ]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUHU,
      Matrix.one_mul, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc K₂ᴴ K₂, show K₂ᴴ * K₂ = 1 from hK₂, Matrix.one_mul,
      ← Matrix.mul_assoc U, hUUH]
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc K₁ᴴ K₁, show K₁ᴴ * K₁ = 1 from hK₁, Matrix.one_mul,
      ← Matrix.mul_assoc Uᴴ, hUHU]
  · calc (K₁ * U * K₂ᴴ)ᴴᴴ * τ₂ * (K₁ * U * K₂ᴴ)ᴴ = K₁ * (U * (K₂ᴴ * τ₂ * K₂) * Uᴴ) * K₁ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = K₁ * K₁ᴴ * τ₁ * (K₁ * K₁ᴴ) := by rw [hUρ]; simp only [Matrix.mul_assoc]
      _ = τ₁ := by rw [hτ₁L, hτ₁R]
  · calc (K₁ * U * K₂ᴴ)ᴴ * τ₁ * (K₁ * U * K₂ᴴ) = K₂ * (Uᴴ * (K₁ᴴ * τ₁ * K₁) * U) * K₂ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = K₂ * K₂ᴴ * τ₂ * (K₂ * K₂ᴴ) := by rw [hUρ']; simp only [Matrix.mul_assoc]
      _ = τ₂ := by rw [hτ₂L, hτ₂R]

/-- Inverting a unitary gauge-phase relation `C₁ i = ω U C₂ i Uᴴ` with `‖ω‖ = 1`. -/
private theorem unitPhase_unitary_relation_symm {d E : ℕ} {C₁ C₂ : MPSTensor d E} {ω : ℂ}
    (hω : ‖ω‖ = 1) (U : Matrix.unitaryGroup (Fin E) ℂ)
    (hRel : ∀ i, C₁ i =
      ω • (U : Matrix (Fin E) (Fin E) ℂ) * C₂ i * (U : Matrix (Fin E) (Fin E) ℂ)ᴴ) (i : Fin d) :
    C₂ i = ω⁻¹ • ((U⁻¹ : Matrix.unitaryGroup (Fin E) ℂ) : Matrix (Fin E) (Fin E) ℂ) * C₁ i *
      ((U⁻¹ : Matrix.unitaryGroup (Fin E) ℂ) : Matrix (Fin E) (Fin E) ℂ)ᴴ := by
  let Um : Matrix (Fin E) (Fin E) ℂ := U
  have hUHU : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hωne : ω ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hω; exact zero_ne_one hω
  rw [show ((U⁻¹ : Matrix.unitaryGroup (Fin E) ℂ) : Matrix (Fin E) (Fin E) ℂ) = Umᴴ from rfl,
    Matrix.conjTranspose_conjTranspose]
  simpa only [Um, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hωne, one_smul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Umᴴ Um, hUHU, Matrix.one_mul, Matrix.mul_one]
    using (congrArg (fun M ↦ ω⁻¹ • (Umᴴ * M * Um)) (hRel i)).symm

/-- Along convergent unital channels with convergent invariant states, whose limit has a
one-dimensional fixed space and non-unit spectrum in the disk of radius `q < 1`, the transfer-map
remainders are bounded by `C ((1 + q) / 2) ^ a` uniformly from some index on. -/
private theorem exists_uniform_transferRemainder_bound {d k : ℕ} [NeZero k]
    {Bk : ℕ → MPSTensor d k} {bk : MPSTensor d k}
    {σk : ℕ → Matrix (Fin k) (Fin k) ℂ} {τk : Matrix (Fin k) (Fin k) ℂ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hBkU : ∀ n, Kraus.IsUnital (Bk n)) (hσkFix : ∀ n, Kraus.adjointMap (Bk n) (σk n) = σk n)
    (hσkTr : ∀ n, (σk n).trace = 1) (hbkLim : Tendsto Bk atTop (𝓝 bk))
    (hτkLim : Tendsto σk atTop (𝓝 τk)) (hbkU : Kraus.IsUnital bk)
    (hτkFix : Kraus.adjointMap bk τk = τk) (hτkTr : τk.trace = 1)
    (hbkDim : Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap bk) 1) = 1)
    (hbkSpec : ∀ z ∈ spectrum ℂ (Kraus.transferMap bk), z ≠ 1 → ‖z‖ ≤ q) :
    ∃ N C, 0 < C ∧ ∀ n, N ≤ n → ∀ a : ℕ,
      ‖Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k) (Fin k) ℂ)
        (Kraus.transferMap (Bk n) ^ a - unitalStationaryProj (σk n))‖ ≤
          C * ((1 + q) / 2) ^ a := by
  have hq'0 : 0 ≤ (1 + q) / 2 := by linarith
  let Φ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k) (Fin k) ℂ)
  obtain ⟨N₁, C₀, hC₀, hQPow⟩ := exists_uniform_pow_bound_of_tendsto_spectralRadius_lt
    ((tendsto_transferCLM hbkLim).sub (tendsto_unitalStationaryProjCLM hτkLim)) hq0 hq1
    (spectralRadius_sub_unitalStationaryProj_le hbkU hτkFix hτkTr hbkDim hq0 hbkSpec)
  have hPEv : ∀ᶠ n in atTop, ‖Φ (unitalStationaryProj (σk n))‖ ≤
      ‖Φ (unitalStationaryProj τk)‖ + 1 :=
    ((tendsto_order.mp (tendsto_unitalStationaryProjCLM hτkLim).norm).2 _
      (lt_add_one _)).mono fun _ h ↦ h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop N₁).and hPEv)
  let C := max C₀ (‖Φ 1‖ + (‖Φ (unitalStationaryProj τk)‖ + 1))
  refine ⟨N, C, lt_of_lt_of_le hC₀ (le_max_left _ _), fun n hn a ↦ ?_⟩
  obtain ⟨hn1, hPn⟩ := hN n hn
  rcases a.eq_zero_or_pos with rfl | ha
  · rw [pow_zero, pow_zero, mul_one, map_sub]
    exact (norm_sub_le _ _).trans ((add_le_add le_rfl hPn).trans (le_max_right _ _))
  · rw [transferMap_pow_eq_unitalStationaryProj_add_pow (hBkU n) (hσkFix n) (hσkTr n) ha,
      add_sub_cancel_left, map_pow]
    exact (hQPow n hn1 a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq'0 a))

/-- A complex number `c` with `2 m c → 0` as `m → ∞` vanishes. -/
private theorem eq_zero_of_tendsto_two_mul_natCast {c : ℂ}
    (h : Tendsto (fun m : ℕ ↦ ((m + m : ℕ) : ℂ) * c) atTop (𝓝 0)) : c = 0 := by
  by_contra hne
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hne
  have hsubn : Tendsto (fun m : ℕ ↦ ‖((m + m : ℕ) : ℂ) * c‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using h.norm
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp hsubn).2 1 zero_lt_one)
  let m := max M (Nat.ceil (1 / ‖c‖) + 1)
  have hm := hM m (le_max_left _ _); rw [norm_mul, Complex.norm_natCast] at hm
  have hge : 1 / ‖c‖ + 1 ≤ (m : ℝ) := by
    have : (Nat.ceil (1 / ‖c‖) + 1 : ℝ) ≤ m := by exact_mod_cast le_max_right M _
    linarith [Nat.le_ceil (1 / ‖c‖)]
  have h2m : (m : ℝ) ≤ ((m + m : ℕ) : ℝ) := by push_cast; linarith
  nlinarith [div_mul_cancel₀ (1 : ℝ) hpos.ne']

/-- For a gapped multi-block ground space, the chosen ground energies describe the ground space
and are gapped, the first block's energy density gives their asymptotics, and two normal unital
blocks have equal energy densities. -/
private theorem groundEnergy_spec_and_energyDensity_eq {d s k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]
    {D : Fin s → ℕ} {h : MPOTensor.ChainOperator d 2} (hHerm : h.IsHermitian) {Δ : ℝ}
    (hΔ : 0 < Δ) {B : ∀ x : Fin s, MPSTensor d (D x)} (hBGS : IsMultiBlockGroundSpace h B)
    (hGap : ∀ (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩; ∃ E' : ℝ,
      IsGapped (Interaction.translationInvariant N h).hamiltonian E' Δ)
    {x₁ x₂ : Fin s} (hk₁ : D x₁ = k₁) (hk₂ : D x₂ = k₂)
    {B₁ : MPSTensor d k₁} {B₂ : MPSTensor d k₂}
    (hB₁eq : B₁ = cast (congrArg (MPSTensor d) hk₁) (B x₁))
    (hB₂eq : B₂ = cast (congrArg (MPSTensor d) hk₂) (B x₂))
    (hB₁Norm : Kraus.IsNormal B₁) (hB₁U : Kraus.IsUnital B₁)
    (hB₂Norm : Kraus.IsNormal B₂) (hB₂U : Kraus.IsUnital B₂)
    {σ₁ : Matrix (Fin k₁) (Fin k₁) ℂ} {σ₂ : Matrix (Fin k₂) (Fin k₂) ℂ}
    (hσ₁Fix : Kraus.adjointMap B₁ σ₁ = σ₁) (hσ₁Tr : σ₁.trace = 1)
    (hσ₂Fix : Kraus.adjointMap B₂ σ₂ = σ₂) (hσ₂Tr : σ₂.trace = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hSpec₁ : ∀ z ∈ spectrum ℂ (Kraus.transferMap B₁), z ≠ 1 → ‖z‖ ≤ q)
    (hSpec₂ : ∀ z ∈ spectrum ℂ (Kraus.transferMap B₂), z ≠ 1 → ‖z‖ ≤ q)
    (En : ℕ → ℝ) (hEn : ∀ (N : ℕ) (hN : 2 ≤ N), En N = (hBGS N hN).choose) :
    (∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      ManyBody.groundSpace (Interaction.translationInvariant N h).hamiltonian (En N) =
        (blockPeriodicMpvMapES B N).range) ∧
    (∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      IsGapped (Interaction.translationInvariant N h).hamiltonian (En N) Δ) ∧
    Tendsto (fun m : ℕ ↦ ((m + m : ℕ) : ℂ) * (σ₁ * bondTransfer B₁ B₁ 1 h 1).trace -
      (En (m + m) : ℂ)) atTop (𝓝 0) ∧
    (σ₁ * bondTransfer B₁ B₁ 1 h 1).trace = (σ₂ * bondTransfer B₂ B₂ 1 h 1).trace := by
  have hEnRange : ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      ManyBody.groundSpace (Interaction.translationInvariant N h).hamiltonian (En N) =
        (blockPeriodicMpvMapES B N).range := fun N hN ↦ by
    rw [hEn N hN]; exact (hBGS N hN).choose_spec.2.2
  have hEnGap : ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      IsGapped (Interaction.translationInvariant N h).hamiltonian (En N) Δ := fun N hN ↦ by
    have : NeZero N := ⟨by omega⟩
    obtain ⟨E', hE'⟩ := hGap N hN
    have hH := Interaction.isHermitian_hamiltonian
      (Interaction.isHermitian_translationInvariant_term (N := N) hHerm)
    have hEq : En N = E' := by
      rw [hEn N hN]
      have hspec := (hBGS N hN).choose_spec
      have h1 : E' ≤ (hBGS N hN).choose := by
        obtain ⟨k, hk⟩ := hH.hasEigenvalue_toEuclideanLin_iff.mp
          (Matrix.hasEigenvalue_toEuclideanLin_iff_mem_spectrum.mpr hspec.1)
        have hk' : (hBGS N hN).choose = hH.eigenvalues k := Complex.ofReal_injective hk
        have hgap := ((isGapped_iff_eigenvalues hH).mp hE').2 k
        rcases hgap with h0 | h0 <;> linarith
      have h2 : (hBGS N hN).choose ≤ E' := by
        obtain ⟨v, hv, hv0⟩ :=
          Submodule.exists_mem_ne_zero_of_ne_bot ((isGapped_iff_eigenvalues hH).mp hE').1
        have hmem : (E' : ℂ) ∈ spectrum ℂ (Interaction.translationInvariant N h).hamiltonian :=
          Matrix.hasEigenvalue_toEuclideanLin_iff_mem_spectrum.mp
            (Module.End.hasEigenvalue_of_hasEigenvector
              ⟨Module.End.mem_eigenspace_iff.mpr (ManyBody.mem_groundSpace_iff.mp hv), hv0⟩)
        simpa only [Complex.ofReal_re] using hspec.2.1 (E' : ℂ) hmem
      linarith
    rwa [hEq]
  have hDimOf : ∀ {k : ℕ} [NeZero k] (T : MPSTensor d k), Kraus.IsNormal T → Kraus.IsUnital T →
      Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap T) 1) = 1 := fun T hN hU ↦
    finrank_eigenspace_eq_one_of_irreducible_positive (Kraus.mapLM T)
      (Kraus.isPositiveMap_mapLM _)
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily _
        (isIrreducibleFamily_of_isNormal _ hN))
      zero_le_one Matrix.PosDef.one (by simpa using Kraus.map_one_of_isUnital _ hU)
  have hDens₁ := tendsto_two_mul_energyDensity_sub_groundEnergy x₁ hk₁ B₁ hB₁eq hB₁U hσ₁Fix
    hσ₁Tr hq0 hq1 (hDimOf B₁ hB₁Norm hB₁U) hSpec₁ En hEnRange
  have hDens₂ := tendsto_two_mul_energyDensity_sub_groundEnergy x₂ hk₂ B₂ hB₂eq hB₂U hσ₂Fix
    hσ₂Tr hq0 hq1 (hDimOf B₂ hB₂Norm hB₂U) hSpec₂ En hEnRange
  refine ⟨hEnRange, hEnGap, hDens₁, sub_eq_zero.mp (eq_zero_of_tendsto_two_mul_natCast ?_)⟩
  simpa only [sub_zero] using (hDens₁.sub hDens₂).congr fun m ↦ by ring

/-- A transfer-map power with geometrically decaying remainder converges to the stationary
projection. -/
private theorem tendsto_transferMap_pow_of_remainder_bound {d k : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (Bk : MPSTensor d k) (σk : Matrix (Fin k) (Fin k) ℂ) (Ck : ℝ)
    (hBd : ∀ m, ‖Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k) (Fin k) ℂ)
      (Kraus.transferMap Bk ^ m - unitalStationaryProj σk)‖ ≤ Ck * r ^ m) :
    Tendsto (fun m ↦ Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k) (Fin k) ℂ)
      (Kraus.transferMap Bk ^ m)) atTop
      (𝓝 (Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k) (Fin k) ℂ)
        (unitalStationaryProj σk))) := by
  let Φ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k) (Fin k) ℂ)
  have h0 := squeeze_zero_norm hBd (by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul Ck)
  have hadd := (tendsto_const_nhds (x := Φ (unitalStationaryProj σk))).add h0
  rw [add_zero] at hadd
  exact hadd.congr fun m ↦ by dsimp only [Φ]; rw [← map_add, add_sub_cancel]

/-- The squared norm of the domain-wall state converges to the product of the weights of the two
support projections in the stationary states. -/
private theorem tendsto_inner_domainWallState_self {d k₁ k₂ : ℕ} (B₁ : MPSTensor d k₁)
    (B₂ : MPSTensor d k₂) (σ₁ : Matrix (Fin k₁) (Fin k₁) ℂ) (σ₂ : Matrix (Fin k₂) (Fin k₂) ℂ)
    {X : Matrix (Fin k₁) (Fin k₂) ℂ} {Y : Matrix (Fin k₂) (Fin k₁) ℂ}
    {P₁ : Matrix (Fin k₁) (Fin k₁) ℂ} {P₂ : Matrix (Fin k₂) (Fin k₂) ℂ}
    (hXXH : X * Xᴴ = P₁) (hYYH : Y * Yᴴ = P₂) {r C₁ C₂ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hR₁ : ∀ a : ℕ, ‖Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k₁) (Fin k₁) ℂ)
      (Kraus.transferMap B₁ ^ a - unitalStationaryProj σ₁)‖ ≤ C₁ * r ^ a)
    (hR₂ : ∀ a : ℕ, ‖Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k₂) (Fin k₂) ℂ)
      (Kraus.transferMap B₂ ^ a - unitalStationaryProj σ₂)‖ ≤ C₂ * r ^ a) :
    Tendsto (fun m : ℕ ↦ ⟪domainWallState B₁ B₂ X Y m, domainWallState B₁ B₂ X Y m⟫_ℂ) atTop
      (𝓝 ((σ₁ * P₁).trace * (σ₂ * P₂).trace)) := by
  let Φ₁ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k₁) (Fin k₁) ℂ)
  let Φ₂ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k₂) (Fin k₂) ℂ)
  have hE1 := tendsto_transferMap_pow_of_remainder_bound hr0 hr1 B₁ σ₁ C₁ hR₁
  have hE2 := tendsto_transferMap_pow_of_remainder_bound hr0 hr1 B₂ σ₂ C₂ hR₂
  let cX := (conjLM X X).toContinuousLinearMap
  let pairMap : (Matrix (Fin k₁) (Fin k₁) ℂ →L[ℂ] Matrix (Fin k₁) (Fin k₁) ℂ) ×
      (Matrix (Fin k₂) (Fin k₂) ℂ →L[ℂ] Matrix (Fin k₂) (Fin k₂) ℂ) → ℂ :=
    fun p ↦ ∑ a : Fin k₁, ∑ b : Fin k₁,
      (p.1 (cX (p.2 (conjLM Y Y (Matrix.single a b 1))))) a b
  have hcont : Continuous pairMap := continuous_finsetSum _ fun a _ ↦
    continuous_finsetSum _ fun b _ ↦ (continuous_apply b).comp ((continuous_apply a).comp
      (isBoundedBilinearMap_apply.continuous.comp (continuous_fst.prodMk (cX.continuous.comp
        (isBoundedBilinearMap_apply.continuous.comp
          (continuous_snd.prodMk continuous_const))))))
  have hlim := hcont.continuousAt.tendsto.comp (hE1.prodMk_nhds hE2)
  have hval : pairMap (Φ₁ (unitalStationaryProj σ₁), Φ₂ (unitalStationaryProj σ₂)) =
      (σ₁ * P₁).trace * (σ₂ * P₂).trace := by
    have heq : pairMap (Φ₁ (unitalStationaryProj σ₁), Φ₂ (unitalStationaryProj σ₂)) =
        LinearMap.trace ℂ _ ((unitalStationaryProj σ₁).comp ((conjLM X X).comp
          ((unitalStationaryProj σ₂).comp (conjLM Y Y)))) := by
      rw [Matrix.linearMap_trace_eq_sum_apply_single]; rfl
    rw [heq, trace_comp_unitalStationaryProj]
    simp [unitalStationaryProj, conjLM, hXXH, hYYH, mul_comm]
  rw [hval] at hlim
  exact hlim.congr fun m ↦ by
    dsimp only [Function.comp_def, pairMap]
    rw [inner_domainWallState, Kraus.mixedMapLM_self, Kraus.mixedMapLM_self,
      Matrix.linearMap_trace_eq_sum_apply_single]; rfl

/-- The overlap of the domain-wall state with its half-translate tends to zero when the two
blocks are not gauge-phase equivalent. -/
private theorem tendsto_inner_domainWallState_swap_zero {d k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]
    {B₁ : MPSTensor d k₁} {B₂ : MPSTensor d k₂}
    (hB₁Norm : Kraus.IsNormal B₁) (hB₁U : Kraus.IsUnital B₁)
    (hB₂Norm : Kraus.IsNormal B₂) (hB₂U : Kraus.IsUnital B₂)
    (hNotGP : ∀ hdim : k₁ = k₂, ¬ GaugePhaseEquiv (cast (congrArg (MPSTensor d) hdim) B₁) B₂)
    (X : Matrix (Fin k₁) (Fin k₂) ℂ) (Y : Matrix (Fin k₂) (Fin k₁) ℂ) :
    Tendsto (fun m : ℕ ↦ ⟪domainWallState B₁ B₂ X Y m, domainWallState B₂ B₁ Y X m⟫_ℂ) atTop
      (𝓝 0) := by
  have hRad12 : Kraus.mixedMapSpectralRadius B₂ B₁ < 1 :=
    mixedMapSpectralRadius_lt_one_of_not_gaugePhase_unital hB₁Norm hB₁U hB₂Norm hB₂U hNotGP
  have hRad21 : Kraus.mixedMapSpectralRadius B₁ B₂ < 1 :=
    mixedMapSpectralRadius_lt_one_of_not_gaugePhase_unital hB₂Norm hB₂U hB₁Norm hB₁U
      fun hdim hGP' ↦ hNotGP hdim.symm (by subst hdim; exact gaugePhaseEquiv_symm_same_dim hGP')
  have hM12 := Kraus.mixedMapLM_pow_tendsto_zero_of_spectralRadius_lt_one B₂ B₁ hRad12
  have hM21 := Kraus.mixedMapLM_pow_tendsto_zero_of_spectralRadius_lt_one B₁ B₂ hRad21
  have hSum : Tendsto (fun m : ℕ ↦ ∑ a : Fin k₂, ∑ b : Fin k₁, ∑ p : Fin k₁, ∑ q : Fin k₂,
      ((Kraus.mixedMapLM B₁ B₂ ^ m) (conjLM X Y (Matrix.single a b 1))) p q *
      ((Kraus.mixedMapLM B₂ B₁ ^ m) (conjLM Y X (Matrix.single p q 1))) a b)
      atTop (𝓝 0) := by
    simpa only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun a _ ↦ tendsto_finsetSum Finset.univ fun b _ ↦
      tendsto_finsetSum Finset.univ fun p _ ↦ tendsto_finsetSum Finset.univ fun q _ ↦
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hM21 (conjLM X Y (Matrix.single a b 1))) p)
          q).mul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
          (hM12 (conjLM Y X (Matrix.single p q 1))) a) b)
  exact hSum.congr fun m ↦ by
    rw [inner_domainWallState, Matrix.linearMap_trace_eq_sum_apply_single]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    let Z := (Kraus.mixedMapLM B₁ B₂ ^ m) (conjLM X Y (Matrix.single a b 1))
    have hZ : Z = ∑ p : Fin k₁, ∑ q : Fin k₂, Z p q • Matrix.single p q (1 : ℂ) := by
      ext r s
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    change ∑ p, ∑ q, Z p q *
        ((Kraus.mixedMapLM B₂ B₁ ^ m) (conjLM Y X (Matrix.single p q 1))) a b =
      ((Kraus.mixedMapLM B₂ B₁ ^ m) (conjLM Y X Z)) a b
    conv_rhs => rw [hZ]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- The gap times the squared norm of the anti-translation-invariant combination of the
domain-wall state converges to `Δ (2 Re c)`, where `c` is the limit of the squared norm. -/
private theorem tendsto_gap_mul_norm_sq_sub_halfRotate {d k₁ k₂ : ℕ} {B₁ : MPSTensor d k₁}
    {B₂ : MPSTensor d k₂} {X : Matrix (Fin k₁) (Fin k₂) ℂ} {Y : Matrix (Fin k₂) (Fin k₁) ℂ}
    (Δ : ℝ) {c : ℂ}
    (hNormPhi : Tendsto (fun m : ℕ ↦ ⟪domainWallState B₁ B₂ X Y m,
      domainWallState B₁ B₂ X Y m⟫_ℂ) atTop (𝓝 c))
    (hCrossZero : Tendsto (fun m : ℕ ↦ ⟪domainWallState B₁ B₂ X Y m,
      domainWallState B₂ B₁ Y X m⟫_ℂ) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦
      let Φ := domainWallState B₁ B₂ X Y m
      let T := sitePermOp (α := Fin d) ((finRotate (m + m)) ^ m)
      Δ * ‖Φ - Matrix.toEuclideanLin T Φ‖ ^ 2) atTop (𝓝 (Δ * (2 * c.re))) := by
  have hnormSq : Tendsto (fun m : ℕ ↦
      2 * (⟪domainWallState B₁ B₂ X Y m, domainWallState B₁ B₂ X Y m⟫_ℂ).re -
      2 * (⟪domainWallState B₁ B₂ X Y m, domainWallState B₂ B₁ Y X m⟫_ℂ).re)
      atTop (𝓝 (2 * c.re)) := by
    simpa only [Function.comp_def, Complex.zero_re, mul_zero, sub_zero] using
      ((Complex.continuous_re.continuousAt.tendsto.comp hNormPhi).const_mul 2).sub
        ((Complex.continuous_re.continuousAt.tendsto.comp hCrossZero).const_mul 2)
  refine (hnormSq.const_mul Δ).congr fun m ↦ ?_
  dsimp only; congr 1
  let Φ := domainWallState B₁ B₂ X Y m
  let T := sitePermOp (α := Fin d) ((finRotate (m + m)) ^ m)
  have hTΦ : Matrix.toEuclideanLin T Φ = domainWallState B₂ B₁ Y X m :=
    sitePermOp_halfRotate_mulVec_domainWallState B₁ B₂ X Y m
  have hTnorm : ⟪domainWallState B₂ B₁ Y X m, domainWallState B₂ B₁ Y X m⟫_ℂ = ⟪Φ, Φ⟫_ℂ := by
    rw [inner_domainWallState, inner_domainWallState]
    have hc := LinearMap.ext_iff.mp (LinearMap.ext_iff.mp
      (LinearMap.trace_comp_comm ℂ (Matrix (Fin k₂) (Fin k₂) ℂ) (Matrix (Fin k₁) (Fin k₁) ℂ))
      ((Kraus.mixedMapLM B₂ B₂ ^ m).comp (conjLM Y Y)))
      ((Kraus.mixedMapLM B₁ B₁ ^ m).comp (conjLM X X))
    simpa only [LinearMap.compr₂_apply, LinearMap.flip_apply, LinearMap.llcomp_apply',
      LinearMap.comp_assoc] using hc
  have hSq : ∀ v : EuclideanSpace ℂ (Fin (m + m) → Fin d), ‖v‖ ^ 2 = (⟪v, v⟫_ℂ).re := fun v ↦
    by rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  rw [hTΦ, norm_sub_sq (𝕜 := ℂ), hSq, hSq, hTnorm, RCLike.re_to_complex]; ring

/-- A trace weight times a cut energy tends to zero when the limiting cut energy vanishes. -/
private theorem tendsto_trace_mul_cutEnergy_zero {d k₁ k₂ : ℕ}
    {B₁ : ℕ → MPSTensor d k₁} {b₁ : MPSTensor d k₁} (hb₁Lim : Tendsto B₁ atTop (𝓝 b₁))
    {B₂ : ℕ → MPSTensor d k₂} {b₂ : MPSTensor d k₂} (hb₂Lim : Tendsto B₂ atTop (𝓝 b₂))
    {σ₁ : ℕ → Matrix (Fin k₁) (Fin k₁) ℂ} {τ₁ : Matrix (Fin k₁) (Fin k₁) ℂ}
    (hτ₁Lim : Tendsto σ₁ atTop (𝓝 τ₁))
    {σ₂ : ℕ → Matrix (Fin k₂) (Fin k₂) ℂ} {τ₂ : Matrix (Fin k₂) (Fin k₂) ℂ}
    (hτ₂Lim : Tendsto σ₂ atTop (𝓝 τ₂)) (P₂ : Matrix (Fin k₂) (Fin k₂) ℂ)
    (X : Matrix (Fin k₁) (Fin k₂) ℂ)
    {hShift : ℕ → MPOTensor.ChainOperator d 2} {hShift₀ : MPOTensor.ChainOperator d 2}
    (hhShiftLim : Tendsto hShift atTop (𝓝 hShift₀))
    (hcut : (τ₁ * bondTransfer b₁ b₂ X hShift₀ 1).trace = 0) :
    Tendsto (fun n ↦ (σ₂ n * P₂).trace *
      (σ₁ n * bondTransfer (B₁ n) (B₂ n) X (hShift n) 1).trace) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq, hcut, mul_zero] using
    (continuous_id.matrix_trace.continuousAt.tendsto.comp
      (hτ₂Lim.mul (tendsto_const_nhds (x := P₂)))).mul
      (continuous_id.matrix_trace.continuousAt.tendsto.comp
        (hτ₁Lim.mul (tendsto_bondTransfer_apply hb₁Lim hb₂Lim X hhShiftLim 1)))

/-- The product of the weights of two support projections in convergent states tends to one. -/
private theorem tendsto_gap_mul_trace_supportProj {k₁ k₂ : ℕ}
    {σ₁ : ℕ → Matrix (Fin k₁) (Fin k₁) ℂ} {τ₁ P₁ : Matrix (Fin k₁) (Fin k₁) ℂ}
    (hτ₁Lim : Tendsto σ₁ atTop (𝓝 τ₁)) (hτ₁R : τ₁ * P₁ = τ₁) (hτ₁Tr : τ₁.trace = 1)
    {σ₂ : ℕ → Matrix (Fin k₂) (Fin k₂) ℂ} {τ₂ P₂ : Matrix (Fin k₂) (Fin k₂) ℂ}
    (hτ₂Lim : Tendsto σ₂ atTop (𝓝 τ₂)) (hτ₂R : τ₂ * P₂ = τ₂) (hτ₂Tr : τ₂.trace = 1) (Δ : ℝ) :
    Tendsto (fun n ↦ Δ * (2 * ((σ₁ n * P₁).trace * (σ₂ n * P₂).trace).re))
      atTop (𝓝 (2 * Δ)) := by
  have h1 := continuous_id.matrix_trace.continuousAt.tendsto.comp
    (hτ₁Lim.mul (tendsto_const_nhds (x := P₁)))
  have h2 := continuous_id.matrix_trace.continuousAt.tendsto.comp
    (hτ₂Lim.mul (tendsto_const_nhds (x := P₂)))
  simp only [Function.comp_def, id_eq, hτ₁R, hτ₁Tr] at h1
  simp only [Function.comp_def, id_eq, hτ₂R, hτ₂Tr] at h2
  simpa only [Function.comp_def, mul_one, Complex.one_re, mul_comm Δ 2] using
    ((Complex.continuous_re.continuousAt.tendsto.comp (h1.mul h2)).const_mul 2).const_mul Δ

/-- **Domain-wall block non-collision contradiction:** along a uniformly gapped multi-block
ground-space sequence `(h n, B n)` with uniform non-unit transfer bound `q < 1`, two distinct
blocks `x₁ ≠ x₂` cannot have gauge-phase-equivalent stationary support compressions `C₁, C₂`.
Source: SPC11, `arXiv:1010.3732`, §II.F & Appendix C; GLM23, `arXiv:2203.12563v3`, §5. -/
theorem domainWall_collision_contradiction {d s k₁ k₂ E : ℕ}
    [NeZero k₁] [NeZero k₂] [NeZero E] {D : Fin s → ℕ}
    {h : ℕ → MPOTensor.ChainOperator d 2} {h₀ : MPOTensor.ChainOperator d 2}
    (hHerm : ∀ n, (h n).IsHermitian) (hLim : Tendsto h atTop (𝓝 h₀))
    {Δ : ℝ} (hΔ : 0 < Δ)
    {B : ℕ → ∀ x : Fin s, MPSTensor d (D x)}
    (hBGS : ∀ n, IsMultiBlockGroundSpace (h n) (B n))
    (hGap : ∀ n (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩; ∃ E' : ℝ,
      IsGapped (Interaction.translationInvariant N (h n)).hamiltonian E' Δ)
    (x₁ x₂ : Fin s) (hk₁ : D x₁ = k₁) (hk₂ : D x₂ = k₂)
    (B₁ : ℕ → MPSTensor d k₁) (B₂ : ℕ → MPSTensor d k₂)
    (hB₁eq : ∀ n, B₁ n = cast (congrArg (MPSTensor d) hk₁) (B n x₁))
    (hB₂eq : ∀ n, B₂ n = cast (congrArg (MPSTensor d) hk₂) (B n x₂))
    (hB₁Norm : ∀ n, Kraus.IsNormal (B₁ n)) (hB₁U : ∀ n, Kraus.IsUnital (B₁ n))
    (hB₂Norm : ∀ n, Kraus.IsNormal (B₂ n)) (hB₂U : ∀ n, Kraus.IsUnital (B₂ n))
    (hNotGP : ∀ n, ∀ hdim : k₁ = k₂,
      ¬ GaugePhaseEquiv (cast (congrArg (MPSTensor d) hdim) (B₁ n)) (B₂ n))
    {σ₁ : ℕ → Matrix (Fin k₁) (Fin k₁) ℂ} {σ₂ : ℕ → Matrix (Fin k₂) (Fin k₂) ℂ}
    (hσ₁Fix : ∀ n, Kraus.adjointMap (B₁ n) (σ₁ n) = σ₁ n) (hσ₁Tr : ∀ n, (σ₁ n).trace = 1)
    (hσ₂Fix : ∀ n, Kraus.adjointMap (B₂ n) (σ₂ n) = σ₂ n) (hσ₂Tr : ∀ n, (σ₂ n).trace = 1)
    {b₁ : MPSTensor d k₁} {b₂ : MPSTensor d k₂}
    {τ₁ : Matrix (Fin k₁) (Fin k₁) ℂ} {τ₂ : Matrix (Fin k₂) (Fin k₂) ℂ}
    (hb₁Lim : Tendsto B₁ atTop (𝓝 b₁)) (hb₂Lim : Tendsto B₂ atTop (𝓝 b₂))
    (hτ₁Lim : Tendsto σ₁ atTop (𝓝 τ₁)) (hτ₂Lim : Tendsto σ₂ atTop (𝓝 τ₂))
    (hb₁U : Kraus.IsUnital b₁) (hb₂U : Kraus.IsUnital b₂)
    (hτ₁PSD : τ₁.PosSemidef) (hτ₂PSD : τ₂.PosSemidef)
    (hτ₁Fix : Kraus.adjointMap b₁ τ₁ = τ₁) (hτ₁Tr : τ₁.trace = 1)
    (hτ₂Fix : Kraus.adjointMap b₂ τ₂ = τ₂) (hτ₂Tr : τ₂.trace = 1)
    (hb₁Dim : Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap b₁) 1) = 1)
    (hb₂Dim : Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap b₂) 1) = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hSpec₁ : ∀ n, ∀ z ∈ spectrum ℂ (Kraus.transferMap (B₁ n)), z ≠ 1 → ‖z‖ ≤ q)
    (hSpec₂ : ∀ n, ∀ z ∈ spectrum ℂ (Kraus.transferMap (B₂ n)), z ≠ 1 → ‖z‖ ≤ q)
    (hb₁Spec : ∀ z ∈ spectrum ℂ (Kraus.transferMap b₁), z ≠ 1 → ‖z‖ ≤ q)
    (hb₂Spec : ∀ z ∈ spectrum ℂ (Kraus.transferMap b₂), z ≠ 1 → ‖z‖ ≤ q)
    {K₁ : Matrix (Fin k₁) (Fin E) ℂ} {K₂ : Matrix (Fin k₂) (Fin E) ℂ}
    (hK₁ : K₁.IsIsometry) (hK₂ : K₂.IsIsometry)
    (hSupp₁ : K₁ * K₁ᴴ = hτ₁PSD.supportProj) (hSupp₂ : K₂ * K₂ᴴ = hτ₂PSD.supportProj)
    {C₁ C₂ : MPSTensor d E} (hC₁ : ∀ i, C₁ i = K₁ᴴ * b₁ i * K₁)
    (hC₂ : ∀ i, C₂ i = K₂ᴴ * b₂ i * K₂)
    (hC₁Norm : Kraus.IsNormal C₁) (hC₁U : Kraus.IsUnital C₁)
    (hC₂Norm : Kraus.IsNormal C₂) (hC₂U : Kraus.IsUnital C₂)
    (hGP : GaugePhaseEquiv C₁ C₂) : False := by
  classical
  -- Unitary gauge and unit-modulus phase between `C₁` and `C₂`, preserving compressed densities.
  obtain ⟨ω, U, hω, hRel, hUτ⟩ := exists_unitary_unitPhase_of_gaugePhaseEquiv_isNormal_unital
    hC₁Norm hC₁U hC₂Norm hC₂U hGP
  let P₁ : Matrix (Fin k₁) (Fin k₁) ℂ := K₁ * K₁ᴴ
  let P₂ : Matrix (Fin k₂) (Fin k₂) ℂ := K₂ * K₂ᴴ
  obtain ⟨hP₁, hUp₁, hτ₁L, hτ₁R⟩ := supportProj_invariant_of_adjointMap_fixed hτ₁PSD hτ₁Fix hSupp₁
  obtain ⟨hP₂, hUp₂, hτ₂L, hτ₂R⟩ := supportProj_invariant_of_adjointMap_fixed hτ₂PSD hτ₂Fix hSupp₂
  let Um : Matrix (Fin E) (Fin E) ℂ := U
  let X : Matrix (Fin k₁) (Fin k₂) ℂ := K₁ * Um * K₂ᴴ
  let Y : Matrix (Fin k₂) (Fin k₁) ℂ := Xᴴ
  have hYeq : Y = K₂ * Umᴴ * K₁ᴴ := by
    simp only [Y, X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  -- Compressed stationary densities match under `U`.
  obtain ⟨_, _, _, hρ₁Tr, hρ₁Fix⟩ := prepare_stationary_support_compression b₁ C₁ K₁ hK₁ hC₁ hb₁U τ₁
    hτ₁PSD hSupp₁ hτ₁Fix hτ₁Tr
    (normalized_adjoint_fixed_unique_of_transfer_fixed_finrank_one b₁ hb₁Dim τ₁ hτ₁Fix hτ₁Tr)
  obtain ⟨_, _, _, hρ₂Tr, hρ₂Fix⟩ := prepare_stationary_support_compression b₂ C₂ K₂ hK₂ hC₂ hb₂U τ₂
    hτ₂PSD hSupp₂ hτ₂Fix hτ₂Tr
    (normalized_adjoint_fixed_unique_of_transfer_fixed_finrank_one b₂ hb₂Dim τ₂ hτ₂Fix hτ₂Tr)
  obtain ⟨hXXH, hYYH, hYτ₂Y, hXτ₁X⟩ :
      X * Xᴴ = P₁ ∧ Y * Yᴴ = P₂ ∧ Yᴴ * τ₂ * Y = τ₁ ∧ Xᴴ * τ₁ * X = τ₂ :=
    partialIsometry_conj_stationary hK₁ hK₂ U.property hτ₁L hτ₁R hτ₂L hτ₂R
      (hUτ (K₁ᴴ * τ₁ * K₁) (K₂ᴴ * τ₂ * K₂) hρ₁Fix hρ₁Tr hρ₂Fix hρ₂Tr) rfl rfl
  -- Uniform geometric remainder bounds `‖R_j n a‖ ≤ C_j * q'^a` for `n ≥ N₀, a : ℕ`.
  let Φ₁ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k₁) (Fin k₁) ℂ)
  let Φ₂ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k₂) (Fin k₂) ℂ)
  let q' := (1 + q) / 2
  have hq'0 : 0 ≤ q' := by dsimp only [q']; linarith
  have hq'1 : q' < 1 := by dsimp only [q']; linarith
  obtain ⟨N₁, C₁bd, hC₁bd, hR₁Bd0⟩ := exists_uniform_transferRemainder_bound hq0 hq1 hB₁U hσ₁Fix
    hσ₁Tr hb₁Lim hτ₁Lim hb₁U hτ₁Fix hτ₁Tr hb₁Dim hb₁Spec
  obtain ⟨N₂, C₂bd, hC₂bd, hR₂Bd0⟩ := exists_uniform_transferRemainder_bound hq0 hq1 hB₂U hσ₂Fix
    hσ₂Tr hb₂Lim hτ₂Lim hb₂U hτ₂Fix hτ₂Tr hb₂Dim hb₂Spec
  let N₀ := max N₁ N₂
  let R₁ : ℕ → ℕ → Matrix (Fin k₁) (Fin k₁) ℂ →L[ℂ] Matrix (Fin k₁) (Fin k₁) ℂ :=
    fun n a ↦ Φ₁ (Kraus.transferMap (B₁ n) ^ a - unitalStationaryProj (σ₁ n))
  let R₂ : ℕ → ℕ → Matrix (Fin k₂) (Fin k₂) ℂ →L[ℂ] Matrix (Fin k₂) (Fin k₂) ℂ :=
    fun n a ↦ Φ₂ (Kraus.transferMap (B₂ n) ^ a - unitalStationaryProj (σ₂ n))
  have hR₁Bd : ∀ n, N₀ ≤ n → ∀ a : ℕ, ‖R₁ n a‖ ≤ C₁bd * q' ^ a :=
    fun n hn ↦ hR₁Bd0 n ((le_max_left _ _).trans hn)
  have hR₂Bd : ∀ n, N₀ ≤ n → ∀ a : ℕ, ‖R₂ n a‖ ≤ C₂bd * q' ^ a :=
    fun n hn ↦ hR₂Bd0 n ((le_max_right _ _).trans hn)
  -- Energy densities `e₁ n = e₂ n` coincide identically for every `n`.
  let e₁ : ℕ → ℂ := fun n ↦ (σ₁ n * bondTransfer (B₁ n) (B₁ n) 1 (h n) 1).trace
  let hShift : ℕ → MPOTensor.ChainOperator d 2 := fun n ↦ h n - e₁ n • 1
  let e₀ : ℂ := (τ₁ * bondTransfer b₁ b₁ 1 h₀ 1).trace
  let hShift₀ : MPOTensor.ChainOperator d 2 := h₀ - e₀ • 1
  have he₁Lim : Tendsto e₁ atTop (𝓝 e₀) :=
    continuous_id.matrix_trace.continuousAt.tendsto.comp
      (hτ₁Lim.mul (tendsto_bondTransfer_apply hb₁Lim hb₁Lim 1 hLim 1))
  have hhShiftLim : Tendsto hShift atTop (𝓝 hShift₀) := hLim.sub (he₁Lim.smul tendsto_const_nhds)
  let Eg : ℕ → ℕ → ℝ := fun n N ↦ if hN : 2 ≤ N then (hBGS n N hN).choose else 0
  have hDensPair := fun n : ℕ ↦ groundEnergy_spec_and_energyDensity_eq (hHerm n) hΔ (hBGS n)
    (hGap n) hk₁ hk₂ (hB₁eq n) (hB₂eq n) (hB₁Norm n) (hB₁U n) (hB₂Norm n) (hB₂U n) (hσ₁Fix n)
    (hσ₁Tr n) (hσ₂Fix n) (hσ₂Tr n) hq0 hq1 (hSpec₁ n) (hSpec₂ n) (Eg n)
    fun _ hN ↦ dite_eq_left hN
  let L₁ : ℕ → ℂ := fun n ↦
    (σ₂ n * P₂).trace * (σ₁ n * bondTransfer (B₁ n) (B₂ n) X (hShift n) 1).trace +
    (∑' a : ℕ, (σ₂ n * P₂).trace * (σ₁ n * bondTransfer (B₁ n) (B₁ n) 1 (hShift n)
      ((Kraus.transferMap (B₁ n) ^ a - unitalStationaryProj (σ₁ n)) P₁)).trace) +
    (∑' a : ℕ, (σ₁ n * P₁).trace * (σ₂ n * (Y * (Kraus.transferMap (B₁ n) ^ a -
      unitalStationaryProj (σ₁ n)) (bondTransfer (B₁ n) (B₁ n) 1 (hShift n) 1) * Yᴴ)).trace)
  let L₂ : ℕ → ℂ := fun n ↦
    (σ₁ n * P₁).trace * (σ₂ n * bondTransfer (B₂ n) (B₁ n) Y (hShift n) 1).trace +
    (∑' a : ℕ, (σ₁ n * P₁).trace * (σ₂ n * bondTransfer (B₂ n) (B₂ n) 1 (hShift n)
      ((Kraus.transferMap (B₂ n) ^ a - unitalStationaryProj (σ₂ n)) P₂)).trace) +
    (∑' a : ℕ, (σ₂ n * P₂).trace * (σ₁ n * (X * (Kraus.transferMap (B₂ n) ^ a -
      unitalStationaryProj (σ₂ n)) (bondTransfer (B₂ n) (B₂ n) 1 (hShift n) 1) * Xᴴ)).trace)
  have hStep : ∀ n, N₀ ≤ n →
      Δ * (2 * ((σ₁ n * P₁).trace * (σ₂ n * P₂).trace).re) ≤ 4 * (L₁ n + L₂ n).re := by
    intro n hn
    obtain ⟨hEnRange, hEnGap, hDens₁, heEq⟩ := hDensPair n
    have hMean₁ : (σ₁ n * bondTransfer (B₁ n) (B₁ n) 1 (hShift n) 1).trace = 0 :=
      trace_mul_bondTransfer_sub_smul_one_eq_zero (hB₁U n) (hσ₁Tr n) (h n) rfl
    have hMean₂ : (σ₂ n * bondTransfer (B₂ n) (B₂ n) 1 (hShift n) 1).trace = 0 :=
      trace_mul_bondTransfer_sub_smul_one_eq_zero (hB₂U n) (hσ₂Tr n) (h n) heEq
    have hNormPhi := tendsto_inner_domainWallState_self (B₁ n) (B₂ n) (σ₁ n) (σ₂ n) hXXH hYYH
      hq'0 hq'1 (hR₁Bd n hn) (hR₂Bd n hn)
    have hCrossZero := tendsto_inner_domainWallState_swap_zero (hB₁Norm n) (hB₁U n) (hB₂Norm n)
      (hB₂U n) (hNotGP n) X Y
    have hHalf1 := tendsto_halfRingEnergy (B₁ n) (B₂ n) (σ₁ n) (σ₂ n) X Y (hShift n) hMean₁
      hq'0 hq'1 hC₁bd hC₂bd (hR₁Bd n hn) (hR₂Bd n hn)
    have hHalf2 := tendsto_halfRingEnergy (B₂ n) (B₁ n) (σ₂ n) (σ₁ n) Y X (hShift n) hMean₂
      hq'0 hq'1 hC₂bd hC₁bd (hR₂Bd n hn) (hR₁Bd n hn)
    have hHalf1' : Tendsto (fun m : ℕ ↦ if hm : 2 ≤ m then
        haveI : NeZero (m + m) := ⟨by omega⟩; halfRingEnergy (B₁ n) (B₂ n) X Y (hShift n) m else 0)
        atTop (𝓝 (L₁ n)) := by simpa only [L₁, hXXH, hYYH] using hHalf1
    have hHalf2' : Tendsto (fun m : ℕ ↦ if hm : 2 ≤ m then
        haveI : NeZero (m + m) := ⟨by omega⟩; halfRingEnergy (B₂ n) (B₁ n) Y X (hShift n) m else 0)
        atTop (𝓝 (L₂ n)) := by simpa only [L₂, hXXH, hYYH] using hHalf2
    have hLHS := tendsto_gap_mul_norm_sq_sub_halfRotate Δ hNormPhi hCrossZero
    have hRHS : Tendsto (fun m : ℕ ↦ if hm : 2 ≤ m then
        haveI : NeZero (m + m) := ⟨by omega⟩
        4 * (⟪domainWallState (B₁ n) (B₂ n) X Y m, Matrix.toEuclideanLin
          ((Interaction.translationInvariant (m + m) (h n)).hamiltonian -
            (Eg n (m + m) : ℂ) • 1) (domainWallState (B₁ n) (B₂ n) X Y m)⟫_ℂ).re else 0)
        atTop (𝓝 (4 * (L₁ n + L₂ n).re)) := by
      have htot := (Complex.continuous_re.continuousAt.tendsto.comp
        ((hHalf1'.add hHalf2').add (hDens₁.mul hNormPhi))).const_mul 4
      simp only [zero_mul, add_zero] at htot
      refine htot.congr' ((eventually_ge_atTop 2).mono fun m hm ↦ ?_)
      have : NeZero (m + m) := ⟨by omega⟩
      dsimp only [Function.comp_def]
      rw [dite_eq_left hm, dite_eq_left hm, dite_eq_left hm]; congr 2
      have hHsplit : (Interaction.translationInvariant (m + m) (h n)).hamiltonian -
            (Eg n (m + m) : ℂ) • 1 =
          (Interaction.translationInvariant (m + m) (hShift n)).hamiltonian +
            (((m + m : ℕ) : ℂ) * e₁ n - (Eg n (m + m) : ℂ)) • 1 := by
        rw [hamiltonian_translationInvariant_sub_smul_one (by omega) (h n) (e₁ n), sub_smul]; abel
      rw [hHsplit, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, inner_add_right,
        inner_smul_right, ← inner_domainWallState_hamiltonian_eq_add]
    refine le_of_tendsto_of_tendsto hLHS hRHS ((eventually_ge_atTop 2).mono fun m hm ↦ ?_)
    have : NeZero (m + m) := ⟨by omega⟩
    dsimp only; rw [dite_eq_left hm]
    exact gap_mul_norm_sq_domainWall_anti_le (hHerm n) hΔ (hEnGap (m + m) (by omega))
      (hEnRange (m + m) (by omega)) (B₁ n) (B₂ n) X Y
  -- Finally send `n → ∞`: LHS → `2 Δ > 0`, RHS → `0`.
  have hLHS_lim := tendsto_gap_mul_trace_supportProj (P₁ := P₁) (P₂ := P₂) hτ₁Lim hτ₁R hτ₁Tr
    hτ₂Lim hτ₂R hτ₂Tr Δ
  have hMean₀₁ := trace_mul_bondTransfer_sub_smul_one_eq_zero hb₁U hτ₁Tr h₀ rfl
  have hMean₀₂ : (τ₂ * bondTransfer b₂ b₂ 1 hShift₀ 1).trace = 0 :=
    trace_mul_bondTransfer_sub_smul_one_eq_zero hb₂U hτ₂Tr h₀ (tendsto_nhds_unique
      (he₁Lim.congr fun n ↦ (hDensPair n).2.2.2)
      (continuous_id.matrix_trace.continuousAt.tendsto.comp
        (hτ₂Lim.mul (tendsto_bondTransfer_apply hb₂Lim hb₂Lim 1 hLim 1))))
  have hCut1_zero : (τ₁ * bondTransfer b₁ b₂ X hShift₀ 1).trace = 0 := by
    rw [trace_bondTransfer_cut_eq_bulk hK₁ hK₂ hC₁ hC₂ hUp₁ hUp₂ hτ₁L hτ₁R hω U hRel hShift₀,
      hMean₀₁]
  have hCut2_zero : (τ₂ * bondTransfer b₂ b₁ Y hShift₀ 1).trace = 0 := by
    have hCut2 := trace_bondTransfer_cut_eq_bulk hK₂ hK₁ hC₂ hC₁ hUp₂ hUp₁ hτ₂L hτ₂R
      (by rw [norm_inv, hω, inv_one]) U⁻¹ (unitPhase_unitary_relation_symm hω U hRel) hShift₀
    rw [show K₂ * ((U⁻¹ : Matrix.unitaryGroup (Fin E) ℂ) : Matrix (Fin E) (Fin E) ℂ) * K₁ᴴ = Y
      from hYeq.symm] at hCut2
    rw [hCut2, hMean₀₂]
  have hCut1_lim := tendsto_trace_mul_cutEnergy_zero hb₁Lim hb₂Lim hτ₁Lim hτ₂Lim P₂ X
    hhShiftLim hCut1_zero
  have hCut2_lim := tendsto_trace_mul_cutEnergy_zero hb₂Lim hb₁Lim hτ₂Lim hτ₁Lim P₁ Y
    hhShiftLim hCut2_zero
  have hL1_lim : Tendsto L₁ atTop (𝓝 0) := by
    simpa only [add_zero] using (hCut1_lim.add (tendsto_tsum_PR_zero hb₁Lim hb₁U hτ₁Lim hτ₁Tr hτ₂Lim
      hP₁ hUp₁ hτ₁L hτ₁R hhShiftLim hC₁bd.le hq'0 hq'1 hR₁Bd)).add (tendsto_tsum_RP_zero hb₁Lim
      hτ₁Lim hτ₁Fix hτ₁Tr hτ₂Lim P₁ Y hYτ₂Y hhShiftLim hC₁bd.le hq'0 hq'1 hR₁Bd)
  have hL2_lim : Tendsto L₂ atTop (𝓝 0) := by
    simpa only [add_zero] using (hCut2_lim.add (tendsto_tsum_PR_zero hb₂Lim hb₂U hτ₂Lim hτ₂Tr hτ₁Lim
      hP₂ hUp₂ hτ₂L hτ₂R hhShiftLim hC₂bd.le hq'0 hq'1 hR₂Bd)).add (tendsto_tsum_RP_zero hb₂Lim
      hτ₂Lim hτ₂Fix hτ₂Tr hτ₁Lim P₂ X hXτ₁X hhShiftLim hC₂bd.le hq'0 hq'1 hR₂Bd)
  have hRHS_lim : Tendsto (fun n ↦ 4 * (L₁ n + L₂ n).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_zero, Complex.zero_re, mul_zero] using
      (Complex.continuous_re.continuousAt.tendsto.comp (hL1_lim.add hL2_lim)).const_mul 4
  linarith [le_of_tendsto_of_tendsto hLHS_lim hRHS_lim
    ((eventually_ge_atTop N₀).mono fun n hn ↦ hStep n hn)]

/-- **Bijective unitary limit-block matching under a uniform spectral gap:** along a uniformly
gapped sequence `(h n, B n)` with uniform non-unit transfer bound `q < 1`, the stationary support
compressions `C x` of the limit tensors `b x` match the limit ground-space blocks `A₀ (σ x)`
unitarily up to unit-modulus phases along a **bijection** `σ : Equiv.Perm (Fin s)`.
Source: SPC11, `arXiv:1010.3732`, §II.F & Appendix C; GLM23, `arXiv:2203.12563v3`, §5. -/
theorem injective_limit_block_matching_of_uniform_gap {d s : ℕ} {D₀ k E : Fin s → ℕ}
    (hD₀ : ∀ y, 0 < D₀ y) (hk : ∀ x, 0 < k x)
    {h : ℕ → MPOTensor.ChainOperator d 2} {h₀ : MPOTensor.ChainOperator d 2}
    (hHerm : ∀ n, (h n).IsHermitian) (hHerm₀ : h₀.IsHermitian)
    (hLim : Tendsto h atTop (𝓝 h₀))
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hGap : ∀ n (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩; ∃ E' : ℝ,
      IsGapped (Interaction.translationInvariant N (h n)).hamiltonian E' Δ)
    {A₀ : ∀ y : Fin s, MPSTensor d (D₀ y)}
    (hA₀Norm : ∀ y, Kraus.IsNormal (A₀ y)) (hA₀U : ∀ y, Kraus.IsUnital (A₀ y))
    (hA₀Sep : BlocksNotGaugePhaseEquiv A₀) (hA₀GS : IsMultiBlockGroundSpace h₀ A₀)
    {B : ℕ → ∀ x : Fin s, MPSTensor d (k x)}
    (hBNorm : ∀ n x, Kraus.IsNormal (B n x)) (hBU : ∀ n x, Kraus.IsUnital (B n x))
    (hBSep : ∀ n, BlocksNotGaugePhaseEquiv (B n))
    (hBGS : ∀ n, IsMultiBlockGroundSpace (h n) (B n))
    {σs : ℕ → ∀ x : Fin s, Matrix (Fin (k x)) (Fin (k x)) ℂ}
    (hσFix : ∀ n x, Kraus.adjointMap (B n x) (σs n x) = σs n x)
    (hσTr : ∀ n x, (σs n x).trace = 1)
    {b : ∀ x : Fin s, MPSTensor d (k x)}
    {τ : ∀ x : Fin s, Matrix (Fin (k x)) (Fin (k x)) ℂ}
    (hbLim : ∀ x, Tendsto (fun n ↦ B n x) atTop (𝓝 (b x)))
    (hτLim : ∀ x, Tendsto (fun n ↦ σs n x) atTop (𝓝 (τ x)))
    (hτPSD : ∀ x, (τ x).PosSemidef)
    {K : ∀ x : Fin s, Matrix (Fin (k x)) (Fin (E x)) ℂ}
    (hK : ∀ x, (K x).IsIsometry)
    (hSupport : ∀ x, K x * (K x)ᴴ = (hτPSD x).supportProj)
    {C : ∀ x : Fin s, MPSTensor d (E x)}
    (hC : ∀ x i, C x i = (K x)ᴴ * b x i * K x)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hSpecB : ∀ n x, ∀ z ∈ spectrum ℂ (Kraus.transferMap (B n x)), z ≠ 1 → ‖z‖ ≤ q) :
    ∃ (σ : Equiv.Perm (Fin s)) (hdim : ∀ x, E x = D₀ (σ x))
      (ω : Fin s → ℂ) (U : ∀ x, Matrix.unitaryGroup (Fin (D₀ (σ x))) ℂ),
      (∀ x, ‖ω x‖ = 1) ∧
      (∀ x i, cast (congrArg (MPSTensor d) (hdim x)) (C x) i =
        ω x • (U x : Matrix _ _ ℂ) * A₀ (σ x) i * (U x : Matrix _ _ ℂ)ᴴ) := by
  obtain ⟨hbProps, σ₀, hdim, ω, U, hω, hU⟩ := exists_limit_block_match_of_groundSpace hD₀ hk
    hHerm hHerm₀ hLim hA₀Norm hA₀U hA₀Sep hA₀GS hBNorm hBU hBGS hσFix hσTr hbLim hτLim hτPSD
    hK hSupport hC hq0 hq1 hSpecB
  have hInj : Function.Injective σ₀ := by
    intro x₁ x₂ hEq
    by_contra hne
    obtain ⟨hE₁, hC₁N, hC₁U, hb₁U, hτ₁Fix, hτ₁Tr, hb₁Dim, hb₁Spec⟩ := hbProps x₁
    obtain ⟨hE₂, hC₂N, hC₂U, hb₂U, hτ₂Fix, hτ₂Tr, hb₂Dim, hb₂Spec⟩ := hbProps x₂
    have : NeZero (k x₁) := ⟨(hk x₁).ne'⟩
    have : NeZero (k x₂) := ⟨(hk x₂).ne'⟩
    have : NeZero (D₀ (σ₀ x₁)) := ⟨(hD₀ (σ₀ x₁)).ne'⟩
    have hCast : ∀ {m n₁ n₂ : ℕ} (h12 : n₁ = n₂) (Kt : Matrix (Fin m) (Fin n₁) ℂ)
        (bt : MPSTensor d m) (Ct : MPSTensor d n₁) (τt : Matrix (Fin m) (Fin m) ℂ)
        (hτt : τt.PosSemidef), Kt.IsIsometry → Kt * Ktᴴ = hτt.supportProj →
        (∀ i, Ct i = Ktᴴ * bt i * Kt) → Kraus.IsNormal Ct → Kraus.IsUnital Ct →
        let Kt' := cast (congrArg (fun r ↦ Matrix (Fin m) (Fin r) ℂ) h12) Kt
        let Ct' := cast (congrArg (MPSTensor d) h12) Ct
        Kt'.IsIsometry ∧ Kt' * Kt'ᴴ = hτt.supportProj ∧ (∀ i, Ct' i = Kt'ᴴ * bt i * Kt') ∧
          Kraus.IsNormal Ct' ∧ Kraus.IsUnital Ct' := by
      rintro _ _ _ rfl _ _ _ _ _ h1 h2 h3 h4 h5; exact ⟨h1, h2, h3, h4, h5⟩
    have hd2 : E x₂ = D₀ (σ₀ x₁) := (hdim x₂).trans (congrArg D₀ hEq.symm)
    obtain ⟨hK₁', hS₁', hC₁'eq, hC₁'N, hC₁'U⟩ := hCast (hdim x₁) (K x₁) (b x₁) (C x₁) (τ x₁)
      (hτPSD x₁) (hK x₁) (hSupport x₁) (hC x₁) hC₁N hC₁U
    obtain ⟨hK₂', hS₂', hC₂'eq, hC₂'N, hC₂'U⟩ := hCast hd2 (K x₂) (b x₂) (C x₂) (τ x₂)
      (hτPSD x₂) (hK x₂) (hSupport x₂) (hC x₂) hC₂N hC₂U
    have hGP12 : ∀ {y₁ y₂ : Fin s} (hy : y₁ = y₂) (h1 : E x₁ = D₀ y₁) (h2 : E x₂ = D₀ y₂)
        (U₁ : Matrix.unitaryGroup (Fin (D₀ y₁)) ℂ) (U₂ : Matrix.unitaryGroup (Fin (D₀ y₂)) ℂ),
        (∀ i, cast (congrArg (MPSTensor d) h1) (C x₁) i =
          ω x₁ • (U₁ : Matrix _ _ ℂ) * A₀ y₁ i * (U₁ : Matrix _ _ ℂ)ᴴ) →
        (∀ i, cast (congrArg (MPSTensor d) h2) (C x₂) i =
          ω x₂ • (U₂ : Matrix _ _ ℂ) * A₀ y₂ i * (U₂ : Matrix _ _ ℂ)ᴴ) →
        GaugePhaseEquiv (cast (congrArg (MPSTensor d) h1) (C x₁))
          (cast (congrArg (MPSTensor d) (h2.trans (congrArg D₀ hy.symm))) (C x₂)) := by
      rintro y₁ _ rfl h1 h2 U₁ U₂ hU₁ hU₂
      have hωne : ∀ x, ω x ≠ 0 := fun x h0 ↦ by
        have h := hω x; rw [h0, norm_zero] at h; exact zero_ne_one h
      let M₁ : Matrix (Fin (D₀ y₁)) (Fin (D₀ y₁)) ℂ := U₁
      let M₂ : Matrix (Fin (D₀ y₁)) (Fin (D₀ y₁)) ℂ := U₂
      have hM₁ : M₁ᴴ * M₁ = 1 := Matrix.mem_unitaryGroup_iff'.mp U₁.property
      have hM₂ : M₂ᴴ * M₂ = 1 := Matrix.mem_unitaryGroup_iff'.mp U₂.property
      let G : GL (Fin (D₀ y₁)) ℂ := ⟨M₂ * M₁ᴴ, M₁ * M₂ᴴ,
        by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc M₁ᴴ M₁, hM₁, Matrix.one_mul,
          show M₂ * M₂ᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U₂.property],
        by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc M₂ᴴ M₂, hM₂, Matrix.one_mul,
          show M₁ * M₁ᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U₁.property]⟩
      refine ⟨G, ω x₂ / ω x₁, div_ne_zero (hωne x₂) (hωne x₁), fun i ↦ ?_⟩
      change cast (congrArg (MPSTensor d) (h2.trans (congrArg D₀ rfl))) (C x₂) i =
        (ω x₂ / ω x₁) • ((M₂ * M₁ᴴ) * cast (congrArg (MPSTensor d) h1) (C x₁) i * (M₁ * M₂ᴴ))
      rw [hU₂ i, hU₁ i]
      simp only [M₁, M₂, Matrix.mul_smul, Matrix.smul_mul, smul_smul, div_mul_cancel₀ _ (hωne x₁),
        Matrix.mul_assoc, ← Matrix.mul_assoc M₁ᴴ M₁, hM₁, Matrix.one_mul]
    exact domainWall_collision_contradiction hHerm hLim hΔ hBGS hGap x₁ x₂ rfl rfl
      (fun n ↦ B n x₁) (fun n ↦ B n x₂) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun n ↦ hBNorm n x₁) (fun n ↦ hBU n x₁) (fun n ↦ hBNorm n x₂) (fun n ↦ hBU n x₂)
      (fun n hdim' ↦ hBSep n x₁ x₂ hne hdim')
      (fun n ↦ hσFix n x₁) (fun n ↦ hσTr n x₁) (fun n ↦ hσFix n x₂) (fun n ↦ hσTr n x₂)
      (hbLim x₁) (hbLim x₂) (hτLim x₁) (hτLim x₂) hb₁U hb₂U (hτPSD x₁) (hτPSD x₂)
      hτ₁Fix hτ₁Tr hτ₂Fix hτ₂Tr hb₁Dim hb₂Dim hq0 hq1 (fun n ↦ hSpecB n x₁)
      (fun n ↦ hSpecB n x₂) hb₁Spec hb₂Spec hK₁' hK₂' hS₁' hS₂' hC₁'eq hC₂'eq hC₁'N hC₁'U
      hC₂'N hC₂'U (hGP12 hEq (hdim x₁) (hdim x₂) (U x₁) (U x₂) (hU x₁) (hU x₂))
  exact ⟨Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hInj), hdim, ω, U, hω, hU⟩

end MPSTensor.MPOSymmetry
