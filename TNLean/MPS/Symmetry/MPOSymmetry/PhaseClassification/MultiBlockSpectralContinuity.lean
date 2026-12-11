/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.ManyBody.Hamiltonian.Models
import QICLean.Spectral.Radius.PowerDecay
import TNLean.MPS.Symmetry.GroundPath.HermitianGroundLineLimit
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockDegenerateTransferBound

/-!
# Uniform operator power bounds, Weyl ground-energy continuity, and stationary projections

Provides the spectral-continuity primitives shared by limit-block matching and domain-wall
energy analysis along multi-block gapped MPS paths:

1. `exists_uniform_pow_bound_of_tendsto_spectralRadius_lt`: uniform geometric bound
   `‖Q_n^r‖ ≤ C * ((1 + q) / 2)^r` along a convergent operator sequence with `ρ(Q₀) ≤ q < 1`.
2. `continuousOn_groundEnergy_of_isMultiBlockGroundSpace`: Weyl continuity of the ground energy
   `E(γ)` on `[0, 1]` from continuity of `γ ↦ h γ`.
3. `unitalStationaryProj`, `trace_comp_unitalStationaryProj`, `unitalStationaryProj_idem`,
   `transferMap_pow_eq_unitalStationaryProj_add_pow`, and
   `spectralRadius_sub_unitalStationaryProj_le`: the unital rank-one stationary projection
   `Z ↦ Tr(σ Z) • 1` and spectral-radius bound on its complementary transfer operator.

Source: Schuch–Pérez-García–Cirac, `arXiv:1010.3732`, §II.F & Appendix C.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter Topology ManyBody MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix ComplexOrder MatrixOrder InnerProductSpace NNReal ENNReal

namespace MPSTensor.MPOSymmetry

/-! ### Uniform operator power decay and Weyl ground-energy continuity -/

section PowerBoundAndWeyl

/-- **Uniform geometric power bound along a convergent operator sequence:** if `Q n → Q₀` in a
complex Banach algebra and `spectralRadius ℂ Q₀ ≤ q < 1` (`0 ≤ q`), then for `q' = (1 + q) / 2 < 1`
there exist `N₀ : ℕ` and `C > 0` such that `‖Q n ^ r‖ ≤ C * q' ^ r` for all `n ≥ N₀` and all
`r : ℕ`. -/
theorem exists_uniform_pow_bound_of_tendsto_spectralRadius_lt
    {A : Type*} [NormedRing A] [CompleteSpace A] [NormedAlgebra ℂ A]
    {Q : ℕ → A} {Q₀ : A} (hQ : Tendsto Q atTop (𝓝 Q₀))
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hRad : spectralRadius ℂ Q₀ ≤ (q.toNNReal : ℝ≥0∞)) :
    let q' := (1 + q) / 2
    ∃ (N₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ n, N₀ ≤ n → ∀ r : ℕ, ‖Q n ^ r‖ ≤ C * q' ^ r := by
  intro q'
  have hq'0 : 0 < q' := by dsimp only [q']; linarith
  let r₀ : ℝ := (q + q') / 2
  have hr₀0 : 0 < r₀ := by dsimp only [r₀, q']; linarith
  have hqr₀ : q < r₀ := by dsimp only [r₀, q']; linarith
  have hr₀q' : r₀ < q' := by dsimp only [r₀, q']; linarith
  have hRad_lt : spectralRadius ℂ Q₀ < (r₀.toNNReal : ℝ≥0∞) := by
    refine lt_of_le_of_lt hRad ?_
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0,
      Real.coe_toNNReal _ hr₀0.le]
    exact hqr₀
  obtain ⟨C₀, _, hC₀pow⟩ := geometric_bound_of_spectralRadius_lt Q₀ r₀.toNNReal hRad_lt
  have htend : Tendsto (fun m : ℕ ↦ C₀ * (r₀ / q') ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C₀)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr₀0.le hq'0.le)
        ((div_lt_one hq'0).mpr hr₀q'))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 1 zero_lt_one)
  let p := max N₁ 1
  have hp1 : 1 ≤ p := le_max_right _ _
  have hp_lt : C₀ * (r₀ / q') ^ p < 1 := hN₁ p (le_max_left _ _)
  have hQ₀p_lt : ‖Q₀ ^ p‖ < q' ^ p := by
    calc ‖Q₀ ^ p‖ ≤ C₀ * (r₀.toNNReal : ℝ) ^ p := hC₀pow p
      _ = C₀ * r₀ ^ p := by rw [Real.coe_toNNReal _ hr₀0.le]
      _ = (C₀ * (r₀ / q') ^ p) * q' ^ p := by
          rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hq'0.ne']
      _ < 1 * q' ^ p := mul_lt_mul_of_pos_right hp_lt (pow_pos hq'0 p)
      _ = q' ^ p := one_mul _
  have hev_p : ∀ᶠ n in atTop, ‖Q n ^ p‖ ≤ q' ^ p :=
    ((tendsto_order.mp (hQ.pow p).norm).2 (q' ^ p) hQ₀p_lt).mono fun _ h ↦ h.le
  let M : ℝ := ‖Q₀‖ + 1
  have hMpos : 0 < M := by dsimp only [M]; positivity
  have hev_M : ∀ᶠ n in atTop, ‖Q n‖ ≤ M :=
    ((tendsto_order.mp hQ.norm).2 M (by dsimp only [M]; linarith)).mono fun _ h ↦ h.le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_p.and hev_M)
  let B : ℝ := max 1 (M / q')
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  let C : ℝ := max ‖(1 : A)‖ (B ^ p)
  refine ⟨N₀, C, lt_of_lt_of_le (pow_pos hBpos p) (le_max_right _ _), fun n hn r ↦ ?_⟩
  obtain ⟨hnp, hnM⟩ := hN₀ n hn
  rcases r.eq_zero_or_pos with rfl | hrpos
  · simpa only [pow_zero, mul_one] using le_max_left ‖(1 : A)‖ (B ^ p)
  · let k := r / p; let j := r % p
    have hr_eq : r = p * k + j := (Nat.div_add_mod r p).symm
    have hj_lt : j < p := Nat.mod_lt r (by omega)
    have hstep : ‖Q n ^ r‖ ≤ (q' ^ p) ^ k * M ^ j := by
      rcases k.eq_zero_or_pos with hk0 | hkpos
      · rw [hk0, pow_zero, one_mul, show r = j by rw [hr_eq, hk0]; omega]
        exact (norm_pow_le' _ (by rw [hr_eq, hk0] at hrpos; omega)).trans
          (pow_le_pow_left₀ (norm_nonneg _) hnM _)
      · rcases j.eq_zero_or_pos with hj0 | hjpos
        · rw [hj0, pow_zero, mul_one, show r = p * k by rw [hr_eq, hj0, add_zero], pow_mul]
          exact (norm_pow_le' _ hkpos).trans (pow_le_pow_left₀ (norm_nonneg _) hnp _)
        · rw [hr_eq, pow_add, pow_mul]
          exact (norm_mul_le _ _).trans (mul_le_mul
            ((norm_pow_le' _ hkpos).trans (pow_le_pow_left₀ (norm_nonneg _) hnp _))
            ((norm_pow_le' _ hjpos).trans (pow_le_pow_left₀ (norm_nonneg _) hnM _))
            (norm_nonneg _) (pow_nonneg (pow_nonneg hq'0.le p) _))
    calc ‖Q n ^ r‖ ≤ (q' ^ p) ^ k * M ^ j := hstep
      _ = (M / q') ^ j * q' ^ (p * k + j) := by
          rw [← pow_mul, pow_add, ← mul_assoc, mul_comm (q' ^ (p * k)), mul_assoc,
            mul_comm (q' ^ (p * k)), ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hq'0.ne', mul_comm]
      _ ≤ B ^ j * q' ^ r := by
          rw [← hr_eq]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (div_nonneg hMpos.le hq'0.le) (le_max_right 1 _) j)
            (pow_nonneg hq'0.le r)
      _ ≤ B ^ p * q' ^ r :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 hj_lt.le) (pow_nonneg hq'0.le r)
      _ ≤ C * q' ^ r := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hq'0.le r)

section WeylContinuity

open scoped Matrix.Norms.L2Operator

private theorem abs_groundEnergy_sub_le_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    {H₁ H₂ : Matrix n n ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    {E₁ E₂ : ℝ} (hE₁mem : (E₁ : ℂ) ∈ spectrum ℂ H₁) (hE₁min : ∀ z ∈ spectrum ℂ H₁, E₁ ≤ z.re)
    (hE₂mem : (E₂ : ℂ) ∈ spectrum ℂ H₂) (hE₂min : ∀ z ∈ spectrum ℂ H₂, E₂ ≤ z.re) :
    |E₁ - E₂| ≤ ‖H₁ - H₂‖ := by
  have hone : ∀ {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
      {Ea Eb : ℝ}, (Ea : ℂ) ∈ spectrum ℂ A → (∀ z ∈ spectrum ℂ B, Eb ≤ z.re) →
      Eb - Ea ≤ ‖B - A‖ := by
    intro A B hA hB Ea Eb hEamem hEbmin
    obtain ⟨k, hk⟩ := hA.hasEigenvalue_toEuclideanLin_iff.mp
      (Matrix.hasEigenvalue_toEuclideanLin_iff_mem_spectrum.mpr hEamem)
    let u := hA.eigenvectorBasis k
    have hu_norm : ‖u‖ = 1 := hA.eigenvectorBasis.orthonormal.1 k
    have hEa : (⟪u, Matrix.toEuclideanLin A u⟫_ℂ).re = Ea := by
      have hu_eig : Matrix.toEuclideanLin A u = (Ea : ℂ) • u := by
        ext i; simpa [u, ← hk, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Complex.real_smul]
          using congrFun (hA.mulVec_eigenvectorBasis k) i
      rw [hu_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]; simp
    have hEb : Eb ≤ (⟪u, Matrix.toEuclideanLin B u⟫_ℂ).re := by
      simpa only [hu_norm, one_pow, mul_one] using
        TNLean.MPS.HermitianGroundLineLimit.mul_norm_sq_le_re_inner_of_isHermitian hB hEbmin u
    have hle : (⟪u, Matrix.toEuclideanLin (B - A) u⟫_ℂ).re ≤ ‖B - A‖ := by
      have hmul : ‖Matrix.toEuclideanLin (B - A) u‖ ≤ ‖B - A‖ * ‖u‖ :=
        Matrix.l2_opNorm_mulVec (B - A) u
      exact (Complex.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <| by
        simpa only [hu_norm, one_mul, mul_one] using mul_le_mul_of_nonneg_left hmul (norm_nonneg u)
    have hdiff : (⟪u, Matrix.toEuclideanLin (B - A) u⟫_ℂ).re =
        (⟪u, Matrix.toEuclideanLin B u⟫_ℂ).re - (⟪u, Matrix.toEuclideanLin A u⟫_ℂ).re := by
      rw [map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re]
    linarith
  rw [abs_le]
  exact ⟨by linarith [hone hH₁ hH₂ hE₁mem hE₂min, norm_sub_rev H₂ H₁],
    hone hH₂ hH₁ hE₂mem hE₁min⟩

/-- **Weyl continuity of the ground energy:** along a continuous Hermitian nearest-neighbour
interaction path `γ ↦ h γ` on `[0, 1]`, any ground-energy function `E : ℝ → ℝ` on a fixed ring
`N ≥ 2` (in particular, the unique ground energy of `IsMultiBlockGroundSpace`) is continuous on
`[0, 1]`. Source: Weyl's inequality; SPC11, `arXiv:1010.3732`, §II.F. -/
theorem continuousOn_groundEnergy_of_isMultiBlockGroundSpace {d : ℕ}
    (h : ℝ → MPOTensor.ChainOperator d 2)
    (hHerm : ∀ γ ∈ Set.Icc (0 : ℝ) 1, (h γ).IsHermitian)
    (hCont : ContinuousOn h (Set.Icc (0 : ℝ) 1))
    {N : ℕ} [NeZero N] (E : ℝ → ℝ)
    (hE : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
      (E γ : ℂ) ∈ spectrum ℂ (Interaction.translationInvariant N (h γ)).hamiltonian ∧
      ∀ z ∈ spectrum ℂ (Interaction.translationInvariant N (h γ)).hamiltonian, E γ ≤ z.re) :
    ContinuousOn E (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro γ₀ hγ₀ ε hε
  obtain ⟨δ, hδ, hδH⟩ := Metric.continuousOn_iff.mp
    ((Interaction.continuous_hamiltonian_translationInvariant 2 N).comp_continuousOn hCont)
    γ₀ hγ₀ ε hε
  refine ⟨δ, hδ, fun γ hγ hdist ↦ ?_⟩
  have hlip := abs_groundEnergy_sub_le_opNorm
    (Interaction.isHermitian_hamiltonian
      (Interaction.isHermitian_translationInvariant_term (hHerm γ hγ)))
    (Interaction.isHermitian_hamiltonian
      (Interaction.isHermitian_translationInvariant_term (hHerm γ₀ hγ₀)))
    (hE γ hγ).1 (hE γ hγ).2 (hE γ₀ hγ₀).1 (hE γ₀ hγ₀).2
  simpa only [Real.dist_eq] using hlip.trans_lt
    (by simpa only [dist_eq_norm, Function.comp_apply] using hδH γ hγ hdist)

end WeylContinuity

end PowerBoundAndWeyl

/-! ### Unital stationary projection, unitary gauge upgrade, and limit block matching -/

section UnitaryGaugeAndBlockMatch

open scoped Matrix.Norms.Operator

/-- The rank-one stationary projection `Z ↦ Tr(σ * Z) • 1` associated to a trace-one adjoint fixed
density `σ` of a unital MPS transfer map. -/
def unitalStationaryProj {k : ℕ} (σ : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ where
  toFun Z := (σ * Z).trace • (1 : Matrix (Fin k) (Fin k) ℂ)
  map_add' _ _ := by simp [Matrix.mul_add, add_smul]
  map_smul' _ _ := by simp [smul_smul]

theorem trace_comp_unitalStationaryProj {k : ℕ} (σ : Matrix (Fin k) (Fin k) ℂ)
    (F : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) :
    LinearMap.trace ℂ _ ((unitalStationaryProj σ).comp F) = (σ * F 1).trace := by
  have h1 : (unitalStationaryProj σ).comp F =
      ((LinearMap.mk (AddHom.mk (fun Z ↦ (σ * F Z).trace) (fun _ _ ↦ by
        simp [map_add, Matrix.mul_add])) (fun _ _ ↦ by
        simp [map_smul])) : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] ℂ).smulRight 1 := by
    ext Z i j; simp [unitalStationaryProj]
  rw [h1, LinearMap.trace_smulRight]; rfl

theorem unitalStationaryProj_idem {d k : ℕ} {A : MPSTensor d k}
    {σ : Matrix (Fin k) (Fin k) ℂ}
    (hU : Kraus.IsUnital A) (hfix : Kraus.adjointMap A σ = σ) (htr : σ.trace = 1) :
    (unitalStationaryProj σ).comp (unitalStationaryProj σ) = unitalStationaryProj σ ∧
    (Kraus.transferMap A).comp (unitalStationaryProj σ) = unitalStationaryProj σ ∧
    (unitalStationaryProj σ).comp (Kraus.transferMap A) = unitalStationaryProj σ := by
  have h1 : Kraus.transferMap A 1 = 1 := Kraus.map_one_of_isUnital A hU
  refine ⟨?_, ?_, ?_⟩
  · ext Z i j; simp [unitalStationaryProj, htr]
  · ext Z i j; simp [unitalStationaryProj, map_smul, h1]
  · ext Z i j
    have hpair : (σ * Kraus.transferMap A Z).trace = (σ * Z).trace := by
      have h := Kraus.trace_mul_mapLM_adjoint A rfl σ Z
      simp only [Kraus.mapLM_apply, Kraus.map_apply, Matrix.conjTranspose_conjTranspose] at h
      have hfix' : (∑ i, (A i)ᴴ * σ * A i) = σ := by
        simpa only [Kraus.adjointMap_apply] using hfix
      rw [hfix'] at h; exact h
    change ((σ * Kraus.transferMap A Z).trace • (1 : Matrix (Fin k) (Fin k) ℂ)) i j =
      ((σ * Z).trace • (1 : Matrix (Fin k) (Fin k) ℂ)) i j
    rw [hpair]

/-- Positive powers of a unital transfer map split orthogonally into `unitalStationaryProj σ` plus
powers of the complementary operator `Kraus.transferMap A - unitalStationaryProj σ`. -/
theorem transferMap_pow_eq_unitalStationaryProj_add_pow {d k : ℕ} {A : MPSTensor d k}
    {σ : Matrix (Fin k) (Fin k) ℂ}
    (hU : Kraus.IsUnital A) (hfix : Kraus.adjointMap A σ = σ) (htr : σ.trace = 1)
    {a : ℕ} (ha : 1 ≤ a) :
    Kraus.transferMap A ^ a =
      unitalStationaryProj σ + (Kraus.transferMap A - unitalStationaryProj σ) ^ a := by
  obtain ⟨hPP, hEP, hPE⟩ := unitalStationaryProj_idem hU hfix htr
  let E := Kraus.transferMap A; let P := unitalStationaryProj σ; let Q := E - P
  have hPQ : P * Q = 0 := by
    change P.comp (E - P) = 0; rw [LinearMap.comp_sub, hPE, hPP, sub_self]
  have hQP : Q * P = 0 := by
    change (E - P).comp P = 0; rw [LinearMap.sub_comp, hEP, hPP, sub_self]
  have ha0 : a ≠ 0 := by omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
  clear ha ha0
  induction n with
  | zero => change E ^ 1 = P + Q ^ 1; simp [Q]
  | succ n ih =>
    have hEq : E = P + Q := by simp [Q]
    change E ^ (n + 2) = P + Q ^ (n + 2)
    rw [pow_succ, ih]
    calc (P + Q ^ (n + 1)) * E = (P + Q ^ (n + 1)) * (P + Q) := by rw [← hEq]
      _ = P * P + P * Q + Q ^ (n + 1) * P + Q ^ (n + 1) * Q := by noncomm_ring
      _ = P + Q ^ (n + 2) := by
          have hQnP : Q ^ (n + 1) * P = 0 := by rw [pow_succ, mul_assoc, hQP, mul_zero]
          rw [show P * P = P from hPP, hPQ, hQnP, add_zero, add_zero, ← pow_succ]

/-- Spectral radius of `Kraus.transferMap b - unitalStationaryProj τ` is bounded by `q` whenever
`1` is a simple fixed point of `Kraus.transferMap b` and all other eigenvalues lie in the closed
disk of radius `q`. -/
theorem spectralRadius_sub_unitalStationaryProj_le {d k : ℕ} [NeZero k]
    {b : MPSTensor d k} {τ : Matrix (Fin k) (Fin k) ℂ}
    (hU : Kraus.IsUnital b) (hfix : Kraus.adjointMap b τ = τ) (htr : τ.trace = 1)
    (hDim : Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap b) 1) = 1)
    {q : ℝ} (hq0 : 0 ≤ q)
    (hSpec : ∀ z ∈ spectrum ℂ (Kraus.transferMap b), z ≠ 1 → ‖z‖ ≤ q) :
    spectralRadius ℂ
      (Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k) (Fin k) ℂ)
        (Kraus.transferMap b - unitalStationaryProj τ)) ≤ (q.toNNReal : ℝ≥0∞) := by
  let Φ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k) (Fin k) ℂ)
  let Q := Kraus.transferMap b - unitalStationaryProj τ
  have hPQ : (unitalStationaryProj τ).comp Q = 0 := by
    obtain ⟨hPP, _, hPE⟩ := unitalStationaryProj_idem hU hfix htr
    rw [LinearMap.comp_sub, hPE, hPP, sub_self]
  have hspecQ : ∀ z ∈ spectrum ℂ (Φ Q), ‖z‖ ≤ q := by
    intro z hz; rw [AlgEquiv.spectrum_eq] at hz
    by_cases hz0 : z = 0
    · simpa only [hz0, norm_zero] using hq0
    · obtain ⟨Z, hZ⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz).exists_hasEigenvector
      have hQZ : Q Z = z • Z := hZ.apply_eq_smul
      have hPZ : unitalStationaryProj τ Z = 0 := by
        have h0 : unitalStationaryProj τ (Q Z) = 0 := by
          simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
            congrArg (fun f : _ →ₗ[ℂ] _ ↦ f Z) hPQ
        rw [hQZ, map_smul] at h0; exact (smul_eq_zero.mp h0).resolve_left hz0
      have hEZ : Kraus.transferMap b Z = z • Z := by
        have hsub : Kraus.transferMap b Z - unitalStationaryProj τ Z = z • Z := hQZ
        rwa [hPZ, sub_zero] at hsub
      have hzSpec : z ∈ spectrum ℂ (Kraus.transferMap b) :=
        Module.End.hasEigenvalue_iff_mem_spectrum.mp
          (Module.End.hasEigenvalue_of_hasEigenvector
            ⟨Module.End.mem_eigenspace_iff.mpr hEZ, hZ.2⟩)
      have hzNe1 : z ≠ 1 := by
        rintro rfl
        have h1fix : Kraus.transferMap b 1 = 1 := Kraus.map_one_of_isUnital b hU
        have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hDim
          (Module.End.mem_eigenspace_iff.mpr (by rw [one_smul]; exact h1fix)) one_ne_zero
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
          (hspan ▸ Module.End.mem_eigenspace_iff.mpr hEZ)
        have hcne : c ≠ 0 := fun h0 ↦ hZ.2 (by rw [← hc, h0, zero_smul])
        have hP1 : unitalStationaryProj τ Z = c • 1 := by
          rw [← hc, map_smul]; simp [unitalStationaryProj, htr]
        rw [hPZ] at hP1
        exact hcne ((smul_eq_zero.mp hP1.symm).resolve_right one_ne_zero)
      exact hSpec z hzSpec hzNe1
  refine iSup₂_le fun z hz ↦ ?_
  have hle : ‖z‖ ≤ q := by
    rcases (quasispectrum_eq_spectrum_union_zero ℂ (Φ Q) ▸ hz) with hmem | h0
    · exact hspecQ z hmem
    · simp only [Set.mem_singleton_iff.mp h0, norm_zero]; exact hq0
  rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]
  exact hle

end UnitaryGaugeAndBlockMatch

end MPSTensor.MPOSymmetry
