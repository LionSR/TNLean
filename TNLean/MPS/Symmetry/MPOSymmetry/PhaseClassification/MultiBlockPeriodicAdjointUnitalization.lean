/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockPointwisePhaseInvariance
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockWordSpanNormalization

/-!
# Periodic-adjoint unitalization and path combinators for multi-block MPO paths

Provides two building blocks for constructive multi-block phase classification:

1. **Periodic-adjoint unitalization (`exists_unital_normal_exact_action_of_periodicAdjoint`):**
   if a finite MPO family `O` satisfies `(mpo (O a) N)ᴴ = mpo (O (dual a)) N` (`N ≥ 2`) with
   `0 < M a x y → 0 < M (dual a) y x`, then any normal positive-bond pairwise
   gauge-phase-inequivalent block family `C` with exact biorthogonal action under `O` has equal
   Perron–Frobenius spectral radii along every transition `0 < M a x y`, so its unital normal gauge
   `B` preserves `SamePositiveMpvRay`, `BlocksNotGaugePhaseEquiv`, and exact biorthogonal action.
2. **Block separation from one-site spanning (`blocksNotGaugePhaseEquiv_of_wordTupleSpanTop_one`):**
   simultaneous one-site spanning with positive bond dimensions implies `BlocksNotGaugePhaseEquiv`.
3. **Path combinators (`FusionMPOSymmetricGappedPath.reverse`, `FusionMPOSymmetricGappedPath.trans`,
   `FusionMPOSymmetricGappedPath.trans_mem`):** reversal and concatenation of
   `FusionMPOSymmetricGappedPath`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331,
1690–1777).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter Topology ManyBody ManyBody.Interaction MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix ComplexOrder MatrixOrder Kronecker InnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace MPSTensor.MPOSymmetry

section PeriodicAdjointUnitalization

private theorem mb_exists_unital_normal_pos {d D : ℕ} [NeZero D] {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) :
    ∃ (B : MPSTensor d D) (X : GL (Fin D) ℂ) (ρ : ℝ),
      Kraus.IsNormal B ∧ Kraus.IsUnital B ∧ 0 < ρ ∧
      (∀ i, B i = ((ρ⁻¹ : ℝ) : ℂ) •
        ((X : Matrix _ _ ℂ) * A i * ((X⁻¹ : GL (Fin D) ℂ) : Matrix _ _ ℂ))) ∧
      SamePositiveMpvRay A B := by
  have hLetter : ∃ i, A i ≠ 0 := by
    by_contra! hZero; rcases hA with ⟨L, hL, hInj⟩
    obtain ⟨s, hs⟩ := exists_evalWord_ne_zero_of_isNBlkInjective (NeZero.ne D) hInj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
    exact hs (by simp [List.ofFn_succ, Kraus.evalWord_cons, hZero])
  obtain ⟨B, r, _, _, hr, _, hBU, X, hX⟩ :=
    exists_unital_data_of_irreducible A (isIrreducibleFamily_of_isNormal A hA) hLetter
  let ρ : ℝ := Real.sqrt r
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hr
  have hc : ((ρ⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hρ.ne')
  have hEq : ∀ i, B i = ((ρ⁻¹ : ℝ) : ℂ) •
      ((X : Matrix _ _ ℂ) * A i * ((X⁻¹ : GL _ ℂ) : Matrix _ _ ℂ)) :=
    fun i ↦ by simpa only [ρ, Matrix.mul_smul, Matrix.smul_mul] using hX i
  exact ⟨B, X, ρ, isNormal_of_gaugeEquiv ((isNormal_smul_iff hc A).2 hA) ⟨X, hX⟩, hBU, hρ, hEq,
    samePositiveMpvRay_of_smul_gaugeEquiv _ hc ⟨X, hX⟩⟩

private theorem mb_gaugePhaseEquiv_symm_aux {d D : ℕ} {A B : MPSTensor d D}
    (h : GaugePhaseEquiv A B) : GaugePhaseEquiv B A := by
  obtain ⟨X, c, hc, hX⟩ := h
  let Xm : Matrix (Fin D) (Fin D) ℂ := X.val
  let Xi : Matrix (Fin D) (Fin D) ℂ := (X⁻¹ : GL (Fin D) ℂ).val
  have hXinv : Xi * Xm = 1 := Units.inv_mul X
  refine ⟨X⁻¹, c⁻¹, inv_ne_zero hc, fun i ↦ ?_⟩
  have h1 := congrArg (fun Z ↦ c⁻¹ • (Xi * Z * Xm)) (hX i)
  have hL : c⁻¹ • (Xi * (c • (Xm * A i * Xi)) * Xm) = A i := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Xi Xm, hXinv, Matrix.one_mul, Matrix.mul_one]
  exact hL.symm.trans h1.symm

private theorem mb_mpv_conj_smul {d D : ℕ} {A B : MPSTensor d D}
    (X : GL (Fin D) ℂ) (c : ℂ) (hRel : ∀ i, B i = c • (X.val * A i * ((X⁻¹ : GL _ ℂ).val)))
    (N : ℕ) (s₀ : Fin N → Fin d) : mpv B s₀ = c ^ N * mpv A s₀ := by
  have hXinv : ((X⁻¹ : GL _ ℂ).val) * X.val = 1 := Units.inv_mul X
  have hXmul : X.val * ((X⁻¹ : GL _ ℂ).val) = 1 := Units.mul_inv X
  have heval : ∀ w : List (Fin d),
      Kraus.evalWord B w = c ^ w.length • (X.val * Kraus.evalWord A w * ((X⁻¹ : GL _ ℂ).val)) :=
    fun w ↦ by
      induction w with
      | nil => simp only [Kraus.evalWord_nil, List.length_nil, pow_zero, one_smul, Matrix.mul_one,
          hXmul]
      | cons a tl ih =>
        rw [Kraus.evalWord_cons, Kraus.evalWord_cons, hRel a, ih, List.length_cons, pow_succ]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
          ← Matrix.mul_assoc ((X⁻¹ : GL _ ℂ).val) X.val, hXinv, Matrix.one_mul]
  rw [mpv, coeff, mpv, coeff, heval, List.length_ofFn, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_cycle, hXinv, Matrix.one_mul]

/-- **Periodic-adjoint unitalization preserving exact multi-block action:** if a finite MPO family
`O` satisfies `(mpo (O a) N)ᴴ = mpo (O (dual a)) N` (`N ≥ 2`) with
`0 < M a x y → 0 < M (dual a) y x`, then any normal positive-bond pairwise gauge-phase-inequivalent
block family `C` with exact biorthogonal action under `O` admits a unital normal gauge `B`
preserving `SamePositiveMpvRay`, `BlocksNotGaugePhaseEquiv`, and exact biorthogonal action. -/
theorem exists_unital_normal_exact_action_of_periodicAdjoint {d r s : ℕ} {χ : Fin r → ℕ}
    {D : Fin s → ℕ} {M : Fin r → Fin s → Fin s → ℕ} (hD : ∀ x, 0 < D x)
    {O : ∀ a : Fin r, MPOTensor d (χ a)} (dual : Fin r → Fin r)
    (hAdj : ∀ a (N : ℕ), 2 ≤ N → (mpo (O a) N)ᴴ = mpo (O (dual a)) N)
    (hDualM : ∀ a x y, 0 < M a x y → 0 < M (dual a) y x)
    {C : ∀ x : Fin s, MPSTensor d (D x)} (hNorm : ∀ x, Kraus.IsNormal (C x))
    (hSep : BlocksNotGaugePhaseEquiv C)
    {VC : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {WC : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hAct : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (C x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ C q.1)
      (fun q ↦ VC a x q.1 q.2) (fun q ↦ WC a x q.1 q.2)) :
    ∃ (B : ∀ x : Fin s, MPSTensor d (D x))
      (VB : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
      (WB : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ),
      (∀ x, Kraus.IsNormal (B x) ∧ Kraus.IsUnital (B x)) ∧
      BlocksNotGaugePhaseEquiv B ∧
      (∀ x, SamePositiveMpvRay (C x) (B x)) ∧
      (∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (B x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ B q.1)
        (fun q ↦ VB a x q.1 q.2) (fun q ↦ WB a x q.1 q.2)) := by
  classical
  have : ∀ x, NeZero (D x) := fun x ↦ ⟨(hD x).ne'⟩
  choose B X ρ hBN hBU hρ hBeq hRay using fun x ↦ mb_exists_unital_normal_pos (hNorm x)
  have hBSep : BlocksNotGaugePhaseEquiv B := fun x y hxy hdim hGP ↦ by
    apply hSep x y hxy hdim
    have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (S T : MPSTensor d n₁),
        GaugePhaseEquiv S T →
        GaugePhaseEquiv (cast (congrArg (MPSTensor d) h) S)
          (cast (congrArg (MPSTensor d) h) T) := by rintro _ _ rfl _ _ h; exact h
    have hcx : ((ρ x)⁻¹ : ℂ) ≠ 0 := by exact_mod_cast (inv_ne_zero (hρ x).ne')
    have hcy : ((ρ y)⁻¹ : ℂ) ≠ 0 := by exact_mod_cast (inv_ne_zero (hρ y).ne')
    exact gaugePhaseEquiv_trans_same_dim
      (hcast hdim (C x) (B x) ⟨X x, ((ρ x)⁻¹ : ℂ), hcx, fun i ↦ by simpa using hBeq x i⟩)
      (gaugePhaseEquiv_trans_same_dim hGP
        (mb_gaugePhaseEquiv_symm_aux ⟨X y, ((ρ y)⁻¹ : ℂ), hcy, fun i ↦ by simpa using hBeq y i⟩))
  let G : ℕ → Matrix (Fin s) (Fin s) ℂ :=
    fun N ↦ Matrix.of fun y z ↦ ⟪mpvState (B y) N, mpvState (B z) N⟫_ℂ
  have hG : ∀ y z, Tendsto (fun N ↦ G N y z) atTop
      (𝓝 ((1 : Matrix (Fin s) (Fin s) ℂ) y z)) := fun y z ↦ by
    by_cases hyz : y = z
    · subst hyz; rw [Matrix.one_apply_eq]
      have hNT : IsNormalTensor (B y) :=
        (isNormalTensor_iff_isNormal_and_spectralRadius_eq_one (B y)).mpr ⟨hBN y,
          (Kraus.isPositiveMap_mapLM (B y)).spectralRadius_eq_one_of_map_one_eq_one
            (Kraus.map_one_of_isUnital (B y) (hBU y))⟩
      exact hNT.selfOverlap_tendsto_one.congr fun N ↦ by
        simp only [G, Matrix.of_apply, mpvOverlap, PiLp.inner_apply, mpvState_apply,
          RCLike.inner_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.star_def, mul_comm]
    · rw [Matrix.one_apply_ne hyz]
      have hRad := mixedMapSpectralRadius_lt_one_of_not_gaugePhase_unital
        (hBN y) (hBU y) (hBN z) (hBU z) fun hdim ↦ hBSep y z hyz hdim
      have hOv := mpvOverlap_tendsto_zero_of_mixedTransferSpectralRadius_lt_one (B z) (B y)
        (by simpa only [Kraus.mixedTransferSpectralRadius, Kraus.mixedMapSpectralRadius] using hRad)
      exact hOv.congr fun N ↦ by
        simp only [G, Matrix.of_apply, mpvOverlap, PiLp.inner_apply, mpvState_apply,
          RCLike.inner_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.star_def, mul_comm]
  have hmpvB : ∀ x N s₀, mpv (B x) s₀ = ((ρ x : ℂ)⁻¹) ^ N * mpv (C x) s₀ := fun x N s₀ ↦ by
    simpa only [Complex.ofReal_inv] using mb_mpv_conj_smul (X x) ((ρ x)⁻¹ : ℝ) (hBeq x) N s₀
  let T : Fin r → ℕ → Matrix (Fin s) (Fin s) ℂ :=
    fun a N ↦ Matrix.of fun z x ↦ (M a x z : ℂ) * (((ρ z / ρ x : ℝ) : ℂ) ^ N)
  have hMpoB : ∀ a x (N : ℕ), 1 ≤ N →
      Matrix.toEuclideanLin (mpo (O a) N) (mpvState (B x) N) =
        ∑ z : Fin s, T a N z x • mpvState (B z) N := fun a x N hN ↦ by
    apply PiLp.ext; intro s₀
    have hne : List.ofFn s₀ ≠ [] := by rw [Ne, List.ofFn_eq_nil_iff]; omega
    have hactC : (mpo (O a) N *ᵥ fun t ↦ mpv (C x) t) s₀ =
        ∑ z : Fin s, (M a x z : ℂ) * mpv (C z) s₀ := by
      rw [congrFun (mpo_mulVec_mpv (O a) (C x) N) s₀]
      simp only [mpv, coeff, (hAct a x).evalWord _ hne, Matrix.trace_sum, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      calc ∑ μ : Fin (M a x z), Matrix.trace (WC a x z μ * Kraus.evalWord (C z) (List.ofFn s₀) *
              VC a x z μ)
          = ∑ _μ : Fin (M a x z), Matrix.trace (Kraus.evalWord (C z) (List.ofFn s₀)) :=
            Finset.sum_congr rfl fun μ _ ↦ by
              rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hAct a x).retract ⟨z, μ⟩,
                Matrix.one_mul]
        _ = (M a x z : ℂ) * Matrix.trace (Kraus.evalWord (C z) (List.ofFn s₀)) := by simp
    change (mpo (O a) N *ᵥ fun t ↦ mpv (B x) t) s₀ =
      (∑ z : Fin s, T a N z x • mpvState (B z) N) s₀
    have hscaled : (mpo (O a) N *ᵥ fun t ↦ mpv (B x) t) s₀ =
        ((ρ x : ℂ)⁻¹) ^ N * (mpo (O a) N *ᵥ fun t ↦ mpv (C x) t) s₀ := by
      simp only [Matrix.mulVec, dotProduct, hmpvB x N, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hscaled, hactC, Finset.mul_sum]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, mpvState_apply,
      smul_eq_mul, T, Matrix.of_apply, Complex.ofReal_div]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hmpvB z N s₀, inv_pow, inv_pow, div_pow]
    have hρx : (ρ x : ℂ) ^ N ≠ 0 := pow_ne_zero N (Complex.ofReal_ne_zero.mpr (hρ x).ne')
    have hρz : (ρ z : ℂ) ^ N ≠ 0 := pow_ne_zero N (Complex.ofReal_ne_zero.mpr (hρ z).ne')
    field_simp [hρx, hρz]
  have hAdjGT : ∀ a (N : ℕ), 2 ≤ N → G N * T a N = (T (dual a) N)ᴴ * G N := fun a N hN ↦ by
    ext y x
    have h1 : ⟪mpvState (B y) N, Matrix.toEuclideanLin (mpo (O a) N) (mpvState (B x) N)⟫_ℂ =
        (G N * T a N) y x := by
      rw [hMpoB a x N (by omega), inner_sum]
      simp only [inner_smul_right, Matrix.mul_apply, G, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h2 : ⟪mpvState (B y) N, Matrix.toEuclideanLin (mpo (O a) N) (mpvState (B x) N)⟫_ℂ =
        ((T (dual a) N)ᴴ * G N) y x := by
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hAdj a N hN, hMpoB (dual a) y N (by omega), sum_inner]
      simp only [inner_smul_left, Matrix.mul_apply, Matrix.conjTranspose_apply, G, Matrix.of_apply,
        RCLike.star_def]
    exact h1.symm.trans h2
  have hLe : ∀ a x z, 0 < M a x z → ρ z ≤ ρ x := by
    by_contra! hex
    let S : Finset (Fin r × Fin s × Fin s) := Finset.univ.filter fun p ↦ 0 < M p.1 p.2.1 p.2.2
    have hSne : S.Nonempty := by
      rcases hex with ⟨a, x, z, hm, _⟩
      exact ⟨(a, x, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
    obtain ⟨⟨a₀, x₀, z₀⟩, hmem₀, hmax₀⟩ := S.exists_max_image (fun p ↦ ρ p.2.2 / ρ p.2.1) hSne
    have hm₀ : 0 < M a₀ x₀ z₀ := (Finset.mem_filter.mp hmem₀).2
    let lam : ℝ := ρ z₀ / ρ x₀
    have hlam_gt : 1 < lam := by
      rcases hex with ⟨a, x, z, hm, hgt⟩
      have h1 : 1 < ρ z / ρ x := (one_lt_div (hρ x)).mpr hgt
      exact h1.trans_le (hmax₀ (a, x, z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))
    have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt
    have hbound : ∀ a u v, 0 < M a u v → ρ v / (ρ u * lam) ≤ 1 := fun a u v hm ↦ by
      have h1 : ρ v / ρ u ≤ lam := hmax₀ (a, u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      rw [div_le_one (mul_pos (hρ u) hlam_pos)]
      exact (div_le_iff₀ (hρ u)).mp h1 |>.trans_eq (mul_comm _ _)
    have hLlim : Tendsto (fun N ↦ ((lam⁻¹ : ℝ) : ℂ) ^ N * (G N * T a₀ N) z₀ x₀) atTop
        (𝓝 (M a₀ x₀ z₀ : ℂ)) := by
      have hsum : Tendsto (fun N ↦ ∑ w : Fin s,
            G N z₀ w * ((M a₀ x₀ w : ℂ) * (((ρ w / (ρ x₀ * lam) : ℝ) : ℂ) ^ N))) atTop
          (𝓝 (∑ w : Fin s, if w = z₀ then (M a₀ x₀ z₀ : ℂ) else 0)) := by
        refine tendsto_finsetSum Finset.univ fun w _ ↦ ?_
        by_cases hw : w = z₀
        · rw [hw]
          have h1 : ρ z₀ / (ρ x₀ * lam) = 1 := by
            dsimp only [lam]; field_simp [(hρ x₀).ne', (hρ z₀).ne']
          simp only [↓reduceIte, h1, Complex.ofReal_one, one_pow, mul_one]
          simpa only [Matrix.one_apply_eq, one_mul] using (hG z₀ z₀).mul_const (M a₀ x₀ z₀ : ℂ)
        · simp only [hw, ↓reduceIte]
          by_cases hmw : M a₀ x₀ w = 0
          · simpa only [hmw, Nat.cast_zero, zero_mul, mul_zero] using tendsto_const_nhds
          · have hle1 : ρ w / (ρ x₀ * lam) ≤ 1 := hbound a₀ x₀ w (Nat.pos_of_ne_zero hmw)
            have hnn : 0 ≤ ρ w / (ρ x₀ * lam) :=
              div_nonneg (hρ w).le (mul_pos (hρ x₀) hlam_pos).le
            refine squeeze_zero_norm (fun N ↦ ?_) (by
              simpa only [Matrix.one_apply_ne (Ne.symm hw), norm_zero, zero_mul] using
                (hG z₀ w).norm.mul_const (M a₀ x₀ w : ℝ))
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
              Real.norm_of_nonneg hnn]
            calc ‖G N z₀ w‖ * ((M a₀ x₀ w : ℝ) * (ρ w / (ρ x₀ * lam)) ^ N)
                ≤ ‖G N z₀ w‖ * ((M a₀ x₀ w : ℝ) * 1) := by
                  gcongr; exact pow_le_one₀ hnn hle1
              _ = ‖G N z₀ w‖ * (M a₀ x₀ w : ℝ) := by rw [mul_one]
      have heq_sum : (∑ w : Fin s, if w = z₀ then (M a₀ x₀ z₀ : ℂ) else 0) = (M a₀ x₀ z₀ : ℂ) := by
        simp
      rw [heq_sum] at hsum
      refine hsum.congr fun N ↦ ?_
      simp only [Matrix.mul_apply, T, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [show (ρ w / (ρ x₀ * lam) : ℝ) = lam⁻¹ * (ρ w / ρ x₀) by ring, Complex.ofReal_mul,
        mul_pow]
      ring
    have hRlim : Tendsto (fun N ↦ ((lam⁻¹ : ℝ) : ℂ) ^ N * ((T (dual a₀) N)ᴴ * G N) z₀ x₀) atTop
        (𝓝 0) := by
      have hsum : Tendsto (fun N ↦ ∑ w : Fin s,
            ((M (dual a₀) z₀ w : ℂ) * (((ρ w / (ρ z₀ * lam) : ℝ) : ℂ) ^ N)) * G N w x₀) atTop
          (𝓝 (∑ _w : Fin s, (0 : ℂ))) := by
        refine tendsto_finsetSum Finset.univ fun w _ ↦ ?_
        by_cases hmw : M (dual a₀) z₀ w = 0
        · simpa only [hmw, Nat.cast_zero, zero_mul] using tendsto_const_nhds
        · by_cases hw : w = x₀
          · rw [hw]
            have hlt1 : ρ x₀ / (ρ z₀ * lam) < 1 := by
              rw [div_lt_one (mul_pos (hρ z₀) hlam_pos)]
              have h1 : ρ x₀ < ρ z₀ := (one_lt_div (hρ x₀)).mp hlam_gt
              have h2 : ρ z₀ < ρ z₀ * lam := lt_mul_of_one_lt_right (hρ z₀) hlam_gt
              linarith
            have hnn : 0 ≤ ρ x₀ / (ρ z₀ * lam) :=
              div_nonneg (hρ x₀).le (mul_pos (hρ z₀) hlam_pos).le
            have hpow : Tendsto (fun N ↦ (((ρ x₀ / (ρ z₀ * lam) : ℝ) : ℂ) ^ N)) atTop (𝓝 0) := by
              have hR := tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt1
              simpa only [Function.comp_def, Complex.ofReal_pow, Complex.ofReal_zero] using
                (Complex.continuous_ofReal.tendsto 0).comp hR
            simpa only [mul_zero, zero_mul] using
              (tendsto_const_nhds.mul hpow).mul (hG x₀ x₀)
          · have hle1 : ρ w / (ρ z₀ * lam) ≤ 1 := hbound (dual a₀) z₀ w (Nat.pos_of_ne_zero hmw)
            have hnn : 0 ≤ ρ w / (ρ z₀ * lam) :=
              div_nonneg (hρ w).le (mul_pos (hρ z₀) hlam_pos).le
            refine squeeze_zero_norm (fun N ↦ ?_) (by
              simpa only [Matrix.one_apply_ne hw, norm_zero, mul_zero] using
                tendsto_const_nhds.mul (hG w x₀).norm :
                Tendsto (fun N ↦ (M (dual a₀) z₀ w : ℝ) * ‖G N w x₀‖) atTop (𝓝 0))
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
              Real.norm_of_nonneg hnn]
            calc (M (dual a₀) z₀ w : ℝ) * (ρ w / (ρ z₀ * lam)) ^ N * ‖G N w x₀‖
                ≤ (M (dual a₀) z₀ w : ℝ) * 1 * ‖G N w x₀‖ := by
                  gcongr; exact pow_le_one₀ hnn hle1
              _ = (M (dual a₀) z₀ w : ℝ) * ‖G N w x₀‖ := by rw [mul_one]
      simp only [Finset.sum_const_zero] at hsum
      refine hsum.congr fun N ↦ ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, T, Matrix.of_apply, Finset.mul_sum,
        star_mul', star_pow, Complex.star_def, Complex.conj_ofReal, Complex.conj_natCast]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [show (ρ w / (ρ z₀ * lam) : ℝ) = lam⁻¹ * (ρ w / ρ z₀) by ring, Complex.ofReal_mul,
        mul_pow]
      ring
    have hEq0 : (M a₀ x₀ z₀ : ℂ) = 0 := tendsto_nhds_unique hLlim
      (hRlim.congr' ((eventually_ge_atTop 2).mono fun N hN ↦ by
        dsimp only; rw [hAdjGT a₀ N hN]))
    exact Nat.cast_ne_zero.mpr hm₀.ne' hEq0
  have hLock : ∀ a x y, 0 < M a x y → ρ x = ρ y := fun a x y hm ↦
    le_antisymm (hLe (dual a) y x (hDualM a x y hm)) (hLe a x y hm)
  let VB : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ :=
    fun a x y μ ↦ (X y).val * VC a x y μ * idKron (χ a) ((X x)⁻¹ : GL _ ℂ).val
  let WB : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ :=
    fun a x y μ ↦ idKron (χ a) (X x).val * WC a x y μ * ((X y)⁻¹ : GL _ ℂ).val
  have hXinv : ∀ x, ((X x)⁻¹ : GL _ ℂ).val * (X x).val = 1 := fun x ↦ Units.inv_mul (X x)
  have hXmul : ∀ x, (X x).val * ((X x)⁻¹ : GL _ ℂ).val = 1 := fun x ↦ Units.mul_inv (X x)
  refine ⟨B, VB, WB, fun x ↦ ⟨hBN x, hBU x⟩, hBSep, hRay,
    fun a x ↦ ⟨fun ⟨y, μ⟩ ↦ ?_, fun ⟨y₁, μ₁⟩ ⟨y₂, μ₂⟩ hne ↦ ?_, fun p ↦ ?_⟩⟩
  · simp only [VB, WB, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (idKron (χ a) ((X x)⁻¹).val), idKron_mul, hXinv x, idKron_one,
      Matrix.one_mul, ← Matrix.mul_assoc (VC a x y μ), (hAct a x).retract ⟨y, μ⟩,
      Matrix.one_mul, hXmul y]
  · simp only [VB, WB, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (idKron (χ a) ((X x)⁻¹).val), idKron_mul, hXinv x, idKron_one,
      Matrix.one_mul, ← Matrix.mul_assoc (VC a x y₁ μ₁),
      (hAct a x).orthogonal ⟨y₁, μ₁⟩ ⟨y₂, μ₂⟩ hne, Matrix.zero_mul, Matrix.mul_zero]
  · have hact : actTensor (O a) (B x) p =
        (((ρ x)⁻¹ : ℝ) : ℂ) • (idKron (χ a) (X x).val * actTensor (O a) (C x) p *
          idKron (χ a) ((X x)⁻¹).val) := by
      rw [show B x = fun i ↦ (((ρ x)⁻¹ : ℝ) : ℂ) • ((X x).val * C x i * ((X x)⁻¹).val) from
        funext (hBeq x), actTensor_apply, actTensor_apply, idKron_mul_submatrix_sum,
        submatrix_sum_mul_idKron]
      ext u v; simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.kroneckerMap_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hact, (hAct a x).letter p, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum,
      Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [hLock a x y (Nat.pos_of_ne_zero (Fin.pos μ).ne'), hBeq y p]
    simp only [VB, WB, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((X y)⁻¹).val (X y).val, hXinv y, Matrix.one_mul]

/-- Simultaneous one-site spanning `WordTupleSpanTop A 1` with positive bond dimensions implies
`BlocksNotGaugePhaseEquiv A`. -/
theorem blocksNotGaugePhaseEquiv_of_wordTupleSpanTop_one {d s : ℕ} {D : Fin s → ℕ}
    (hD : ∀ x, 0 < D x) {A : ∀ x : Fin s, MPSTensor d (D x)} (hSpan : WordTupleSpanTop A 1) :
    BlocksNotGaugePhaseEquiv A := fun x y hxy hdim ↦ by
  have : ∀ z, NeZero (D z) := fun z ↦ ⟨(hD z).ne'⟩
  simpa only [eqRec_eq_cast] using
    MPSTensor.not_gaugePhaseEquiv_of_wordTupleSpanTop A hSpan y x (Ne.symm hxy) hdim

end PeriodicAdjointUnitalization

/-! ### Reversal and concatenation of `FusionMPOSymmetricGappedPath` -/

section PathCombinators

/-- Reversing a `FusionMPOSymmetricGappedPath` exchanges its endpoints while preserving the uniform
gap, norm bound, continuity, and periodic MPO symmetry. -/
def FusionMPOSymmetricGappedPath.reverse {r d : ℕ} {χ : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    (P : FusionMPOSymmetricGappedPath O h₀ h₁) :
    FusionMPOSymmetricGappedPath O h₁ h₀ where
  interaction γ := P.interaction (1 - γ)
  interaction_zero := by simpa using P.interaction_one
  interaction_one := by simpa using P.interaction_zero
  hermitian γ hγ := P.hermitian _ (Set.Icc.one_sub_mem hγ)
  norm_le_one γ hγ := P.norm_le_one _ (Set.Icc.one_sub_mem hγ)
  continuous := P.continuous.comp (continuous_const.sub continuous_id).continuousOn
    (fun _ hγ ↦ Set.Icc.one_sub_mem hγ)
  gap := let ⟨δ, hδ, hgap⟩ := P.gap; ⟨δ, hδ, fun γ hγ ↦ hgap _ (Set.Icc.one_sub_mem hγ)⟩
  symmetric γ hγ := P.symmetric _ (Set.Icc.one_sub_mem hγ)

/-- Concatenation of two `FusionMPOSymmetricGappedPath`s with matching middle endpoint. -/
def FusionMPOSymmetricGappedPath.trans {r d : ℕ} {χ : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {h₀ h₁ h₂ : MPOTensor.ChainOperator d 2}
    (P : FusionMPOSymmetricGappedPath O h₀ h₁) (Q : FusionMPOSymmetricGappedPath O h₁ h₂) :
    FusionMPOSymmetricGappedPath O h₀ h₂ := by
  let pP : Path h₀ h₁ := Path.ofLine P.continuous P.interaction_zero P.interaction_one
  let pQ : Path h₁ h₂ := Path.ofLine Q.continuous Q.interaction_zero Q.interaction_one
  have hmem : ∀ γ : ℝ,
      (∃ t ∈ Set.Icc (0 : ℝ) 1, (pP.trans pQ).extend γ = P.interaction t) ∨
      (∃ t ∈ Set.Icc (0 : ℝ) 1, (pP.trans pQ).extend γ = Q.interaction t) := fun γ ↦ by
    have h : (pP.trans pQ).extend γ ∈ Set.range pP ∪ Set.range pQ := by
      rw [← Path.trans_range, ← Path.extend_range]; exact Set.mem_range_self γ
    exact h.imp (fun ⟨t, ht⟩ ↦ ⟨t, t.property, ht.symm⟩) (fun ⟨t, ht⟩ ↦ ⟨t, t.property, ht.symm⟩)
  exact
    { interaction := (pP.trans pQ).extend
      interaction_zero := Path.extend_zero _
      interaction_one := Path.extend_one _
      hermitian := fun γ _ ↦ (hmem γ).elim (fun ⟨t, ht, h⟩ ↦ h ▸ P.hermitian t ht)
        (fun ⟨t, ht, h⟩ ↦ h ▸ Q.hermitian t ht)
      norm_le_one := fun γ _ ↦ (hmem γ).elim (fun ⟨t, ht, h⟩ ↦ h ▸ P.norm_le_one t ht)
        (fun ⟨t, ht, h⟩ ↦ h ▸ Q.norm_le_one t ht)
      continuous := (pP.trans pQ).continuous_extend.continuousOn
      gap := by
        obtain ⟨δ₀, hδ₀, hgap₀⟩ := P.gap; obtain ⟨δ₁, hδ₁, hgap₁⟩ := Q.gap
        refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun γ _ N hN ↦ ?_⟩
        rcases hmem γ with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
        · rw [h]; obtain ⟨E, hE⟩ := hgap₀ t ht N hN; exact ⟨E, hE.mono (min_le_left _ _)⟩
        · rw [h]; obtain ⟨E, hE⟩ := hgap₁ t ht N hN; exact ⟨E, hE.mono (min_le_right _ _)⟩
      symmetric := fun γ _ a N hN ↦ (hmem γ).elim
        (fun ⟨t, ht, h⟩ ↦ h ▸ P.symmetric t ht a N hN)
        (fun ⟨t, ht, h⟩ ↦ h ▸ Q.symmetric t ht a N hN) }

/-- Every point of `P.trans Q` coincides with a point of `P` or `Q` on `[0, 1]`. -/
theorem FusionMPOSymmetricGappedPath.trans_mem {r d : ℕ} {χ : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {h₀ h₁ h₂ : MPOTensor.ChainOperator d 2}
    (P : FusionMPOSymmetricGappedPath O h₀ h₁) (Q : FusionMPOSymmetricGappedPath O h₁ h₂) (γ : ℝ) :
    (∃ t ∈ Set.Icc (0 : ℝ) 1, (P.trans Q).interaction γ = P.interaction t) ∨
    (∃ t ∈ Set.Icc (0 : ℝ) 1, (P.trans Q).interaction γ = Q.interaction t) := by
  let pP : Path h₀ h₁ := Path.ofLine P.continuous P.interaction_zero P.interaction_one
  let pQ : Path h₁ h₂ := Path.ofLine Q.continuous Q.interaction_zero Q.interaction_one
  have h : (pP.trans pQ).extend γ ∈ Set.range pP ∪ Set.range pQ := by
    rw [← Path.trans_range, ← Path.extend_range]; exact Set.mem_range_self γ
  exact h.imp (fun ⟨t, ht⟩ ↦ ⟨t, t.property, ht.symm⟩) (fun ⟨t, ht⟩ ↦ ⟨t, t.property, ht.symm⟩)

end PathCombinators

/-! ### Three-stage canonical parent path on `JointMixedPhysical` -/

end MPSTensor.MPOSymmetry
