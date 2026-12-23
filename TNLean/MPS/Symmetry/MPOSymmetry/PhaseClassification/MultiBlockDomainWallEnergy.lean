/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Analysis.Normed.Group.Tannery
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockDomainWallAlgebra

/-!
# Asymptotic bulk energy density, half-ring domain-wall energy, and cut-bond identity

Establishes the `m → ∞` asymptotic formulas needed to pass from the finite-ring gap bound on the
anti-translation-invariant domain-wall state to the `n → ∞` contradiction:

1. `tendsto_two_mul_energyDensity_sub_groundEnergy`: asymptotic bulk energy density identity
   `2m Tr(σ W₁(1)) - E(2m) → 0` for a unital block inside a multi-block ground space.
2. `tendsto_halfRingEnergy`: exact `m → ∞` limit of the shifted half-ring energy as one cut-bond
   expectation plus two geometric series in `Kraus.mapLM B₁ ^ a - unitalStationaryProj σ₁`.
3. `trace_bondTransfer_cut_eq_bulk`: when the stationary support compressions `C₁, C₂` of two
   limit blocks satisfy `C₁ i = ω • U * C₂ i * Uᴴ` (`‖ω‖ = 1`, `U` unitary), the dressed cut-bond
   expectation with `X = K₁ * U * K₂ᴴ` equals the bulk expectation of `b₁`.
4. `tendsto_tsum_linear_stationaryRemainder_zero`: dominated convergence for geometric series of
   linear functionals evaluated on stationary transfer-map remainders.

Source: Schuch–Pérez-García–Cirac, `arXiv:1010.3732`, §II.F & Appendix C.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter Topology ManyBody MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix ComplexOrder MatrixOrder InnerProductSpace NNReal ENNReal
open scoped Matrix.Norms.Operator

namespace MPSTensor.MPOSymmetry

private theorem norm_entry_le_opNorm {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (a b : Fin k) :
    ‖M a b‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖M a b‖₊ ≤ ∑ j : Fin k, ‖M a j‖₊ :=
    Finset.single_le_sum (f := fun j ↦ ‖M a j‖₊) (fun _ _ ↦ bot_le) (Finset.mem_univ b)
  exact_mod_cast h1.trans (Finset.le_sup (f := fun i : Fin k ↦ ∑ j : Fin k, ‖M i j‖₊)
    (Finset.mem_univ a))

private theorem opNorm_single_one_le {k : ℕ} (a b : Fin k) :
    ‖Matrix.single a b (1 : ℂ)‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  have hsup : Finset.univ.sup (fun i : Fin k ↦ ∑ j : Fin k, ‖Matrix.single a b (1 : ℂ) i j‖₊) ≤
      (1 : ℝ≥0) := Finset.sup_le fun i _ ↦ by
    by_cases hi : a = i
    · subst hi; simp [Matrix.single_apply, apply_ite]
    · simp [hi]
  exact_mod_cast hsup

private theorem norm_trace_mul_le {k : ℕ} (A Z : Matrix (Fin k) (Fin k) ℂ) :
    ‖(A * Z).trace‖ ≤ (k : ℝ) * ‖A‖ * ‖Z‖ := by
  rw [Matrix.trace]
  calc ‖∑ i : Fin k, (A * Z) i i‖ ≤ ∑ i : Fin k, ‖(A * Z) i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin k, ‖A * Z‖ := Finset.sum_le_sum fun i _ ↦ norm_entry_le_opNorm _ i i
    _ = (k : ℝ) * ‖A * Z‖ := by simp
    _ ≤ (k : ℝ) * (‖A‖ * ‖Z‖) :=
        mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mul A Z) (Nat.cast_nonneg k)
    _ = (k : ℝ) * ‖A‖ * ‖Z‖ := by ring

private theorem norm_linearMap_trace_le_of_bound {k : ℕ}
    (F : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ Z, ‖F Z‖ ≤ M * ‖Z‖) :
    ‖LinearMap.trace ℂ _ F‖ ≤ ((k * k : ℕ) : ℝ) * M := by
  rw [Matrix.linearMap_trace_eq_sum_apply_single]
  calc ‖∑ a : Fin k, ∑ b : Fin k, F (Matrix.single a b 1) a b‖
      ≤ ∑ a : Fin k, ∑ b : Fin k, ‖F (Matrix.single a b 1) a b‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, M := Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
        (norm_entry_le_opNorm _ a b).trans ((hM _).trans (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (opNorm_single_one_le a b) hM0))
    _ = ((k * k : ℕ) : ℝ) * M := by simp [Nat.cast_mul, mul_assoc]

private theorem norm_conjLM_apply_le {k₁ k₂ : ℕ} (X : Matrix (Fin k₁) (Fin k₂) ℂ)
    (Z : Matrix (Fin k₂) (Fin k₂) ℂ) :
    ‖conjLM X X Z‖ ≤ ‖X‖ * ‖Xᴴ‖ * ‖Z‖ := by
  dsimp only [conjLM, LinearMap.coe_mk, AddHom.coe_mk]
  calc ‖X * Z * Xᴴ‖ ≤ ‖X * Z‖ * ‖Xᴴ‖ := Matrix.linfty_opNorm_mul _ _
    _ ≤ (‖X‖ * ‖Z‖) * ‖Xᴴ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖X‖ * ‖Xᴴ‖ * ‖Z‖ := by ring

private theorem norm_trace_comp6_le {k₁ k₂ : ℕ}
    (A B C : Matrix (Fin k₁) (Fin k₁) ℂ →ₗ[ℂ] Matrix (Fin k₁) (Fin k₁) ℂ)
    (D : Matrix (Fin k₂) (Fin k₂) ℂ →ₗ[ℂ] Matrix (Fin k₁) (Fin k₁) ℂ)
    (E : Matrix (Fin k₂) (Fin k₂) ℂ →ₗ[ℂ] Matrix (Fin k₂) (Fin k₂) ℂ)
    (F : Matrix (Fin k₁) (Fin k₁) ℂ →ₗ[ℂ] Matrix (Fin k₂) (Fin k₂) ℂ)
    {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : 0 ≤ f) (hA : ∀ Z, ‖A Z‖ ≤ a * ‖Z‖) (hB : ∀ Z, ‖B Z‖ ≤ b * ‖Z‖)
    (hC : ∀ Z, ‖C Z‖ ≤ c * ‖Z‖) (hD : ∀ Z, ‖D Z‖ ≤ d * ‖Z‖) (hE : ∀ Z, ‖E Z‖ ≤ e * ‖Z‖)
    (hF : ∀ Z, ‖F Z‖ ≤ f * ‖Z‖) :
    ‖LinearMap.trace ℂ _ (A.comp (B.comp (C.comp (D.comp (E.comp F)))))‖ ≤
      ((k₁ * k₁ : ℕ) : ℝ) * (a * b * c * d * e * f) :=
  norm_linearMap_trace_le_of_bound _ (by positivity) fun Z ↦ by
    calc ‖A (B (C (D (E (F Z)))))‖
        ≤ a * (b * (c * (d * (e * (f * ‖Z‖))))) :=
          (hA _).trans (mul_le_mul_of_nonneg_left ((hB _).trans (mul_le_mul_of_nonneg_left
            ((hC _).trans (mul_le_mul_of_nonneg_left ((hD _).trans (mul_le_mul_of_nonneg_left
              ((hE _).trans (mul_le_mul_of_nonneg_left (hF Z) he)) hd)) hc)) hb)) ha)
      _ = (a * b * c * d * e * f) * ‖Z‖ := by ring

private theorem inner_toEuclideanLin_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (u v : EuclideanSpace ℂ α) :
    ⟪Matrix.toEuclideanLin Mᴴ u, v⟫_ℂ = ⟪u, Matrix.toEuclideanLin M v⟫_ℂ := by
  change ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Mᴴ u, v⟫_ℂ = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) M v⟫_ℂ
  rw [← Matrix.star_eq_conjTranspose, map_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

/-! ### Bulk energy density and half-ring energy `m → ∞` limits -/

/-- For a unital block `A` inside a multi-block ground space with spectral gap `q < 1` on its
transfer map, the bulk energy `2m Tr(σ W₁(1))` tracks the ground energy `E(2m)` to `o(1)`. -/
theorem tendsto_two_mul_energyDensity_sub_groundEnergy {d s k : ℕ} [NeZero k]
    {D : Fin s → ℕ} {h : MPOTensor.ChainOperator d 2}
    {B : ∀ x : Fin s, MPSTensor d (D x)} (x : Fin s) (hdim : D x = k)
    (A : MPSTensor d k) (hAeq : A = cast (congrArg (MPSTensor d) hdim) (B x))
    (hAU : Kraus.IsUnital A) {σ : Matrix (Fin k) (Fin k) ℂ}
    (hσFix : Kraus.adjointMap A σ = σ) (hσTr : σ.trace = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hDim : Module.finrank ℂ (Module.End.eigenspace (Kraus.mapLM A) 1) = 1)
    (hSpec : ∀ z ∈ spectrum ℂ (Kraus.mapLM A), z ≠ 1 → ‖z‖ ≤ q)
    (E : ℕ → ℝ) (hE : ∀ (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      ManyBody.groundSpace (Interaction.translationInvariant N h).hamiltonian (E N) =
        (blockPeriodicMpvMapES B N).range) :
    let e : ℂ := (σ * bondTransfer A A 1 h 1).trace
    Tendsto (fun m : ℕ ↦ ((m + m : ℕ) : ℂ) * e - (E (m + m) : ℂ)) atTop (𝓝 0) := by
  intro e
  let Φ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k) (Fin k) ℂ)
  let Q := Kraus.mapLM A - unitalStationaryProj σ
  obtain ⟨N₀, C, hC, hQpow⟩ := exists_uniform_pow_bound_of_tendsto_spectralRadius_lt
    (tendsto_const_nhds (x := Φ Q)) hq0 hq1
    (spectralRadius_sub_unitalStationaryProj_le hAU hσFix hσTr hDim hq0 hSpec)
  let q' := (1 + q) / 2
  have hq'0 : 0 ≤ q' := by dsimp only [q']; linarith
  have hq'1 : q' < 1 := by dsimp only [q']; linarith
  let trBd : ℝ := ((k * k : ℕ) : ℝ)
  have htr_le : ∀ F G, ‖LinearMap.trace ℂ _ (F * G)‖ ≤ trBd * ‖Φ F‖ * ‖Φ G‖ := fun F G ↦ by
    have h1 := norm_linearMap_trace_le_of_bound (F * G) (M := ‖Φ F‖ * ‖Φ G‖) (by positivity)
      fun Z ↦ by
        change ‖Φ F (Φ G Z)‖ ≤ (‖Φ F‖ * ‖Φ G‖) * ‖Z‖
        calc ‖Φ F (Φ G Z)‖ ≤ ‖Φ F‖ * ‖Φ G Z‖ := (Φ F).le_opNorm _
          _ ≤ ‖Φ F‖ * (‖Φ G‖ * ‖Z‖) := mul_le_mul_of_nonneg_left ((Φ G).le_opNorm _) (norm_nonneg _)
          _ = (‖Φ F‖ * ‖Φ G‖) * ‖Z‖ := by ring
    dsimp only [trBd]; linarith
  have hmq_zero : Tendsto (fun m : ℕ ↦ (m : ℝ) * q' ^ (m + m - 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) * q' ^ m) atTop (𝓝 0) := by
      simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 hq'0 hq'1
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h1
    filter_upwards [eventually_ge_atTop 2] with m hm
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hq'0 hq'1.le (by omega)) (Nat.cast_nonneg m)
  have hNormLim : Tendsto (fun m : ℕ ↦ ⟪mpvState A (m + m), mpvState A (m + m)⟫_ℂ)
      atTop (𝓝 1) := by
    have htrQ0 : Tendsto (fun m : ℕ ↦ LinearMap.trace ℂ _ (1 * Q ^ (m + m))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq'0 hq'1).const_mul (trBd * ‖Φ 1‖ * C))
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hQ1 : ‖Φ (Q ^ (m + m))‖ ≤ C * q' ^ m := by
        rw [map_pow]
        exact (hQpow N₀ le_rfl (m + m)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hq'0 hq'1.le (by omega)) hC.le)
      calc ‖LinearMap.trace ℂ _ (1 * Q ^ (m + m))‖ ≤ trBd * ‖Φ 1‖ * ‖Φ (Q ^ (m + m))‖ := htr_le _ _
        _ ≤ trBd * ‖Φ 1‖ * (C * q' ^ m) := mul_le_mul_of_nonneg_left hQ1 (by positivity)
        _ = trBd * ‖Φ 1‖ * C * q' ^ m := by ring
    have h1add : Tendsto (fun m : ℕ ↦ (1 : ℂ) + LinearMap.trace ℂ _ (1 * Q ^ (m + m)))
        atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add htrQ0
    refine h1add.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [inner_mpvState_self_eq_trace,
      transferMap_pow_eq_unitalStationaryProj_add_pow hAU hσFix hσTr (by omega), map_add, one_mul]
    congr 1
    simpa only [LinearMap.comp_id, LinearMap.id_apply, hσTr, Matrix.mul_one] using
      (trace_comp_unitalStationaryProj σ (LinearMap.id : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] _)).symm
  have hNumZero : Tendsto (fun m : ℕ ↦
      (((m + m : ℕ) : ℂ) * e - (E (m + m) : ℂ)) *
        ⟪mpvState A (m + m), mpvState A (m + m)⟫_ℂ) atTop (𝓝 0) := by
    let K : ℝ := 2 * trBd * C * (‖e‖ * ‖Φ 1‖ + ‖Φ (bondTransfer A A 1 h)‖)
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hmq_zero.const_mul K)
    filter_upwards [eventually_ge_atTop 2] with m hm
    have : NeZero (m + m) := ⟨by omega⟩
    have hψmem : mpvState A (m + m) ∈ ManyBody.groundSpace
        (Interaction.translationInvariant (m + m) h).hamiltonian (E (m + m)) := by
      rw [hE (m + m) (by omega)]; refine ⟨EuclideanSpace.single x 1, ?_⟩
      apply PiLp.ext; intro σ
      change (blockPeriodicMpvMapES B (m + m) (EuclideanSpace.single x 1)) σ = mpv A σ
      rw [blockPeriodicMpvMapES_apply]
      simp only [EuclideanSpace.single, PiLp.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hcastMpv : ∀ {n₁ n₂ : ℕ} (hd : n₁ = n₂) (T : MPSTensor d n₁),
          mpv (cast (congrArg (MPSTensor d) hd) T) σ = mpv T σ := by rintro _ _ rfl _; rfl
      rw [hAeq, hcastMpv hdim (B x)]
    have hHeig := ManyBody.mem_groundSpace_iff.mp hψmem
    have hHval : (E (m + m) : ℂ) * ⟪mpvState A (m + m), mpvState A (m + m)⟫_ℂ =
        ((m + m : ℕ) : ℂ) * LinearMap.trace ℂ _
          (bondTransfer A A 1 h * Kraus.mapLM A ^ (m + m - 2)) := by
      rw [show (E (m + m) : ℂ) * ⟪mpvState A (m + m), mpvState A (m + m)⟫_ℂ =
          ⟪mpvState A (m + m), Matrix.toEuclideanLin
            (Interaction.translationInvariant (m + m) h).hamiltonian (mpvState A (m + m))⟫_ℂ by
        rw [hHeig, inner_smul_right]]
      simp only [Interaction.hamiltonian, map_sum, LinearMap.sum_apply, inner_sum]
      have hconst : ∀ i : Fin (m + m),
          ⟪mpvState A (m + m), Matrix.toEuclideanLin
            ((Interaction.translationInvariant (m + m) h).term i) (mpvState A (m + m))⟫_ℂ =
          ⟪mpvState A (m + m), Matrix.toEuclideanLin
            ((Interaction.translationInvariant (m + m) h).term 0) (mpvState A (m + m))⟫_ℂ := by
        intro i
        have hshift : ∀ r : ℕ,
            (Interaction.translationInvariant (m + m) h).term (Fin.ofNat (m + m) r) =
              sitePermOp ((finRotate (m + m)) ^ r) *
                (Interaction.translationInvariant (m + m) h).term 0 *
                (sitePermOp ((finRotate (m + m)) ^ r))ᴴ := fun r ↦ by
          induction r with
          | zero => simp [sitePermOp_one]
          | succ r ih =>
            have hstep : Fin.ofNat (m + m) (r + 1) = Fin.ofNat (m + m) r + 1 :=
              Fin.ext (by simp [Fin.val_add, Nat.add_mod])
            rw [hstep, Interaction.translationInvariant_term_add_one, ih, pow_succ',
              ← sitePermOp_mul, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        rw [show i = Fin.ofNat (m + m) i.val from Fin.ext (by simp), hshift i.val]
        let S := sitePermOp (α := Fin d) ((finRotate (m + m)) ^ i.val)
        have hSHS : Sᴴ * S = 1 := by
          rw [conjTranspose_sitePermOp, sitePermOp_mul, inv_mul_cancel, sitePermOp_one]
        have hSHψ : Matrix.toEuclideanLin Sᴴ (mpvState A (m + m)) = mpvState A (m + m) := by
          calc Matrix.toEuclideanLin Sᴴ (mpvState A (m + m))
              = Matrix.toEuclideanLin Sᴴ (Matrix.toEuclideanLin S (mpvState A (m + m))) := by
                rw [sitePermOp_finRotate_mulVec_mpvState A i.val]
            _ = Matrix.toEuclideanLin (Sᴴ * S) (mpvState A (m + m)) := by
                rw [← LinearMap.comp_apply, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same]
            _ = mpvState A (m + m) := by
                rw [hSHS, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
        have hmul : Matrix.toEuclideanLin (S *
              (Interaction.translationInvariant (m + m) h).term 0 * Sᴴ) (mpvState A (m + m)) =
            Matrix.toEuclideanLin S (Matrix.toEuclideanLin
              ((Interaction.translationInvariant (m + m) h).term 0) (mpvState A (m + m))) := by
          rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same,
            LinearMap.comp_apply, LinearMap.comp_apply, hSHψ]
        rw [hmul, ← inner_toEuclideanLin_conjTranspose S, hSHψ]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      have hdw : mpvState A (m + m) = domainWallState A A 1 1 m := by
        apply PiLp.ext; intro σ
        simp only [mpvState_apply, mpv, coeff, domainWallState, PiLp.toLp_apply, Matrix.mul_one]
        rw [← Kraus.evalWord_append, ← List.ofFn_fin_append]
        congr 2; apply List.ext_getElem (by simp) fun j hj _ ↦ by
          simp only [List.getElem_ofFn, Fin.append]
          by_cases hjm : j < m
          · have hfin : (⟨j, by simp at hj; omega⟩ : Fin (m + m)) = Fin.castAdd m ⟨j, hjm⟩ := rfl
            rw [hfin, Fin.addCases_left]
            exact congrArg σ (Fin.ext rfl)
          · have hj' : j - m < m := by simp at hj; omega
            have hfin : (⟨j, by simp at hj; omega⟩ : Fin (m + m)) =
                Fin.natAdd m ⟨j - m, hj'⟩ := Fin.ext (by simp; omega)
            rw [hfin, Fin.addCases_right]
            exact congrArg σ (Fin.ext rfl)
      have hbulk := inner_domainWallState_term_bulk A A 1 1 h (m := m) (j := 0) (by omega)
      have h0eq : (⟨0, by omega⟩ : Fin (m + m)) = 0 := rfl
      rw [h0eq] at hbulk
      rw [hdw, hbulk]
      congr 1
      have hconj1 : conjLM (1 : Matrix (Fin k) (Fin k) ℂ) (1 : Matrix (Fin k) (Fin k) ℂ) =
          LinearMap.id := by ext Z i j; simp [conjLM]
      rw [pow_zero, Module.End.one_eq_id, hconj1, LinearMap.id_comp, LinearMap.id_comp,
        LinearMap.comp_id]
      change bondTransfer A A 1 h * (Kraus.mapLM A ^ (m - 2) * Kraus.mapLM A ^ m) =
        bondTransfer A A 1 h * Kraus.mapLM A ^ (m + m - 2)
      rw [← pow_add, show m - 2 + m = m + m - 2 by omega]
    have hSelf : ⟪mpvState A (m + m), mpvState A (m + m)⟫_ℂ =
        1 + LinearMap.trace ℂ _ (1 * Q ^ (m + m)) := by
      rw [inner_mpvState_self_eq_trace,
        transferMap_pow_eq_unitalStationaryProj_add_pow hAU hσFix hσTr (by omega), map_add,
        one_mul]
      congr 1
      simpa only [LinearMap.comp_id, LinearMap.id_apply, hσTr, Matrix.mul_one] using
        trace_comp_unitalStationaryProj σ (LinearMap.id : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] _)
    have hTerm : LinearMap.trace ℂ _ (bondTransfer A A 1 h * Kraus.mapLM A ^ (m + m - 2)) =
        e + LinearMap.trace ℂ _ (bondTransfer A A 1 h * Q ^ (m + m - 2)) := by
      rw [transferMap_pow_eq_unitalStationaryProj_add_pow hAU hσFix hσTr (by omega), mul_add,
        map_add]
      congr 1; rw [LinearMap.trace_mul_comm]; exact trace_comp_unitalStationaryProj σ _
    have hdiff : (((m + m : ℕ) : ℂ) * e - (E (m + m) : ℂ)) *
          ⟪mpvState A (m + m), mpvState A (m + m)⟫_ℂ =
        ((m + m : ℕ) : ℂ) * (e * LinearMap.trace ℂ _ (1 * Q ^ (m + m)) -
          LinearMap.trace ℂ _ (bondTransfer A A 1 h * Q ^ (m + m - 2))) := by
      rw [sub_mul, mul_assoc, hHval, hSelf, hTerm]; ring
    rw [hdiff, norm_mul, show ‖((m + m : ℕ) : ℂ)‖ = 2 * (m : ℝ) by
      rw [Complex.norm_natCast]; push_cast; ring]
    have hQ1 : ‖Φ (Q ^ (m + m))‖ ≤ C * q' ^ (m + m - 2) := by
      rw [map_pow]; exact (hQpow N₀ le_rfl (m + m)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hq'0 hq'1.le (by omega)) hC.le)
    have hQ2 : ‖Φ (Q ^ (m + m - 2))‖ ≤ C * q' ^ (m + m - 2) := by
      rw [map_pow]; exact hQpow N₀ le_rfl (m + m - 2)
    calc 2 * (m : ℝ) * ‖e * LinearMap.trace ℂ _ (1 * Q ^ (m + m)) -
            LinearMap.trace ℂ _ (bondTransfer A A 1 h * Q ^ (m + m - 2))‖
        ≤ 2 * (m : ℝ) * (‖e‖ * (trBd * ‖Φ 1‖ * (C * q' ^ (m + m - 2))) +
            trBd * ‖Φ (bondTransfer A A 1 h)‖ * (C * q' ^ (m + m - 2))) := by
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
            (by positivity)
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              ((htr_le 1 (Q ^ (m + m))).trans (mul_le_mul_of_nonneg_left hQ1 (by positivity)))
              (norm_nonneg _)
          · exact (htr_le _ _).trans (mul_le_mul_of_nonneg_left hQ2 (by positivity))
      _ = K * ((m : ℝ) * q' ^ (m + m - 2)) := by dsimp only [K]; ring
  have hdiv := hNumZero.div hNormLim one_ne_zero; rw [zero_div] at hdiv
  refine hdiv.congr' ((tendsto_order.mp (hNormLim.norm)).1 0 (by simp) |>.mono fun m hm ↦ ?_)
  exact mul_div_cancel_right₀ _ fun h0 ↦ by rw [h0, norm_zero] at hm; exact lt_irrefl 0 hm

/-- The half-ring energy is the term on the cut bond plus the terms on the bonds inside the first
half, each written as a trace of transfer maps. -/
private theorem halfRingEnergy_eq_cut_add_sum {d k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]
    (B₁ : MPSTensor d k₁) (B₂ : MPSTensor d k₂)
    (X : Matrix (Fin k₁) (Fin k₂) ℂ) (Y : Matrix (Fin k₂) (Fin k₁) ℂ)
    (hShift : MPOTensor.ChainOperator d 2) {m : ℕ} [NeZero (m + m)] (hm : 2 ≤ m) :
    halfRingEnergy B₁ B₂ X Y hShift m =
      LinearMap.trace ℂ _ ((Kraus.mapLM B₁ ^ (m - 1)).comp ((bondTransfer B₁ B₂ X hShift).comp
        ((Kraus.mapLM B₂ ^ (m - 1)).comp (conjLM Y Y)))) +
      ∑ j ∈ Finset.range (m - 1), LinearMap.trace ℂ _
        ((Kraus.mapLM B₁ ^ j).comp ((bondTransfer B₁ B₁ 1 hShift).comp
          ((Kraus.mapLM B₁ ^ (m - 2 - j)).comp
            ((conjLM X X).comp ((Kraus.mapLM B₂ ^ m).comp (conjLM Y Y)))))) := by
  have hsum : halfRingEnergy B₁ B₂ X Y hShift m =
      (∑ j : Fin (m - 1), ⟪domainWallState B₁ B₂ X Y m, Matrix.toEuclideanLin
        ((Interaction.translationInvariant (m + m) hShift).term ⟨j.val, by omega⟩)
        (domainWallState B₁ B₂ X Y m)⟫_ℂ) +
      ⟪domainWallState B₁ B₂ X Y m, Matrix.toEuclideanLin
        ((Interaction.translationInvariant (m + m) hShift).term ⟨m - 1, by omega⟩)
        (domainWallState B₁ B₂ X Y m)⟫_ℂ := by
    rw [halfRingEnergy]
    have heq := Fintype.sum_equiv (finCongr (by omega : m = m - 1 + 1))
      (fun i : Fin m ↦ ⟪domainWallState B₁ B₂ X Y m, Matrix.toEuclideanLin
        ((Interaction.translationInvariant (m + m) hShift).term ⟨i.val, by omega⟩)
        (domainWallState B₁ B₂ X Y m)⟫_ℂ)
      (fun i : Fin (m - 1 + 1) ↦ ⟪domainWallState B₁ B₂ X Y m, Matrix.toEuclideanLin
        ((Interaction.translationInvariant (m + m) hShift).term ⟨i.val, by omega⟩)
        (domainWallState B₁ B₂ X Y m)⟫_ℂ) fun _ ↦ rfl
    rw [heq, Fin.sum_univ_castSucc]; rfl
  rw [hsum, add_comm, inner_domainWallState_term_cut B₁ B₂ X Y hShift hm]
  congr 1
  let g : ℕ → ℂ := fun j ↦ if hj : j < m - 1 then
    ⟪domainWallState B₁ B₂ X Y m, Matrix.toEuclideanLin
      ((Interaction.translationInvariant (m + m) hShift).term ⟨j, by omega⟩)
      (domainWallState B₁ B₂ X Y m)⟫_ℂ else 0
  have htr : (∑ j : Fin (m - 1), ⟪domainWallState B₁ B₂ X Y m, Matrix.toEuclideanLin
        ((Interaction.translationInvariant (m + m) hShift).term ⟨j.val, by omega⟩)
        (domainWallState B₁ B₂ X Y m)⟫_ℂ) = ∑ j ∈ Finset.range (m - 1), g j := by
    rw [← Fin.sum_univ_eq_sum_range g]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [g]; rw [dite_eq_left j.isLt]
  rw [htr]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj; dsimp only [g]; rw [dite_eq_left hj]
  exact inner_domainWallState_term_bulk B₁ B₂ X Y hShift (by omega)

/-- The trace on the cut bond converges to its value on the stationary projections. -/
private theorem tendsto_trace_cut {d k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]
    (B₁ : MPSTensor d k₁) (B₂ : MPSTensor d k₂)
    (σ₁ : Matrix (Fin k₁) (Fin k₁) ℂ) (σ₂ : Matrix (Fin k₂) (Fin k₂) ℂ)
    (X : Matrix (Fin k₁) (Fin k₂) ℂ) (Y : Matrix (Fin k₂) (Fin k₁) ℂ)
    (hShift : MPOTensor.ChainOperator d 2)
    (hR₁0 : Tendsto (fun m : ℕ ↦ Module.End.toContinuousLinearMap (𝕜 := ℂ)
      (Matrix (Fin k₁) (Fin k₁) ℂ) (Kraus.mapLM B₁ ^ m - unitalStationaryProj σ₁)) atTop (𝓝 0))
    (hR₂0 : Tendsto (fun m : ℕ ↦ Module.End.toContinuousLinearMap (𝕜 := ℂ)
      (Matrix (Fin k₂) (Fin k₂) ℂ) (Kraus.mapLM B₂ ^ m - unitalStationaryProj σ₂)) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ LinearMap.trace ℂ _
        ((Kraus.mapLM B₁ ^ (m - 1)).comp ((bondTransfer B₁ B₂ X hShift).comp
          ((Kraus.mapLM B₂ ^ (m - 1)).comp (conjLM Y Y)))))
      atTop (𝓝 ((σ₂ * (Y * Yᴴ)).trace * (σ₁ * bondTransfer B₁ B₂ X hShift 1).trace)) := by
  let Φ₁ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k₁) (Fin k₁) ℂ)
  let Φ₂ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k₂) (Fin k₂) ℂ)
  let P₁ := unitalStationaryProj σ₁; let P₂ := unitalStationaryProj σ₂
  have hE₁ : Tendsto (fun m : ℕ ↦ Φ₁ (Kraus.mapLM B₁ ^ (m - 1))) atTop (𝓝 (Φ₁ P₁)) := by
    have h0 := (tendsto_const_nhds (x := Φ₁ P₁)).add (hR₁0.comp (tendsto_sub_atTop_nat 1))
    rw [add_zero] at h0
    exact h0.congr fun m ↦ by
      dsimp only [Function.comp_def, P₁]; rw [← map_add, add_sub_cancel]
  have hE₂ : Tendsto (fun m : ℕ ↦ Φ₂ (Kraus.mapLM B₂ ^ (m - 1))) atTop (𝓝 (Φ₂ P₂)) := by
    have h0 := (tendsto_const_nhds (x := Φ₂ P₂)).add (hR₂0.comp (tendsto_sub_atTop_nat 1))
    rw [add_zero] at h0
    exact h0.congr fun m ↦ by
      dsimp only [Function.comp_def, P₂]; rw [← map_add, add_sub_cancel]
  let b1 := (bondTransfer B₁ B₂ X hShift).toContinuousLinearMap
  let cutMap : (Matrix (Fin k₁) (Fin k₁) ℂ →L[ℂ] Matrix (Fin k₁) (Fin k₁) ℂ) ×
      (Matrix (Fin k₂) (Fin k₂) ℂ →L[ℂ] Matrix (Fin k₂) (Fin k₂) ℂ) → ℂ :=
    fun p ↦ ∑ a : Fin k₁, ∑ b : Fin k₁,
      (p.1 (b1 (p.2 (conjLM Y Y (Matrix.single a b 1))))) a b
  have hcont : Continuous cutMap := continuous_finsetSum _ fun a _ ↦
    continuous_finsetSum _ fun b _ ↦
      (continuous_apply b).comp ((continuous_apply a).comp
        (isBoundedBilinearMap_apply.continuous.comp
          (continuous_fst.prodMk (b1.continuous.comp
            (isBoundedBilinearMap_apply.continuous.comp
              (continuous_snd.prodMk continuous_const))))))
  have hlim := hcont.continuousAt.tendsto.comp (hE₁.prodMk_nhds hE₂)
  have hval : cutMap (Φ₁ P₁, Φ₂ P₂) =
      (σ₂ * (Y * Yᴴ)).trace * (σ₁ * bondTransfer B₁ B₂ X hShift 1).trace := by
    have heq : cutMap (Φ₁ P₁, Φ₂ P₂) = LinearMap.trace ℂ _
        (P₁.comp ((bondTransfer B₁ B₂ X hShift).comp (P₂.comp (conjLM Y Y)))) := by
      rw [Matrix.linearMap_trace_eq_sum_apply_single]; rfl
    rw [heq, trace_comp_unitalStationaryProj]
    simp [P₂, unitalStationaryProj, conjLM, map_smul]
  rw [hval] at hlim
  exact hlim.congr fun m ↦ by
    dsimp only [Function.comp_def, cutMap]
    rw [Matrix.linearMap_trace_eq_sum_apply_single]; rfl

/-- The bulk terms with a remainder on both sides of the interaction sum to a quantity that
tends to zero, since the two remainders decay with total length `m - 2`. -/
private theorem tendsto_sum_trace_two_remainders {k₁ k₂ : ℕ}
    (W₁ : Matrix (Fin k₁) (Fin k₁) ℂ →ₗ[ℂ] Matrix (Fin k₁) (Fin k₁) ℂ)
    (R₁ : ℕ → Matrix (Fin k₁) (Fin k₁) ℂ →ₗ[ℂ] Matrix (Fin k₁) (Fin k₁) ℂ)
    (E₂ P₂ : Matrix (Fin k₂) (Fin k₂) ℂ →ₗ[ℂ] Matrix (Fin k₂) (Fin k₂) ℂ)
    (X : Matrix (Fin k₁) (Fin k₂) ℂ) (Y : Matrix (Fin k₂) (Fin k₁) ℂ)
    {r C₁ C₂ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hR₁ : ∀ a : ℕ, ‖Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k₁) (Fin k₁) ℂ)
        (R₁ a)‖ ≤ C₁ * r ^ a)
    (hR₂ : ∀ a : ℕ, ‖Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k₂) (Fin k₂) ℂ)
        (E₂ ^ a - P₂)‖ ≤ C₂ * r ^ a) :
    Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range (m - 1),
      LinearMap.trace ℂ _ ((R₁ j).comp (W₁.comp ((R₁ (m - 2 - j)).comp
        ((conjLM X X).comp ((E₂ ^ m).comp (conjLM Y Y))))))) atTop (𝓝 0) := by
  let Φ₁ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k₁) (Fin k₁) ℂ)
  let Φ₂ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k₂) (Fin k₂) ℂ)
  let trBd₁ : ℝ := ((k₁ * k₁ : ℕ) : ℝ)
  let wCLM := W₁.toContinuousLinearMap
  let cXY : ℝ := (‖X‖ * ‖Xᴴ‖) * (‖Y‖ * ‖Yᴴ‖)
  let B₂bd := ‖Φ₂ P₂‖ + C₂
  let M₃ := trBd₁ * ‖wCLM‖ * cXY * C₁ * C₁ * B₂bd
  have hmr : Tendsto (fun m : ℕ ↦ M₃ * ((m - 1 : ℕ) : ℝ) * r ^ (m - 2)) atTop (𝓝 0) := by
    have h1a : Tendsto (fun k : ℕ ↦ (k : ℝ) * r ^ k) atTop (𝓝 0) := by
      simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0 hr1
    have h1 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ k) atTop (𝓝 0) := by
      simpa only [add_mul, one_mul, add_zero, Nat.cast_add, Nat.cast_one] using
        h1a.add (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    have h2 := (h1.comp (tendsto_sub_atTop_nat 2)).const_mul M₃; rw [mul_zero] at h2
    refine h2.congr' ((eventually_ge_atTop 2).mono fun m hm ↦ ?_)
    dsimp only [Function.comp_def]; rw [show m - 2 + 1 = m - 1 by omega, ← mul_assoc]
  refine squeeze_zero_norm' ?_ hmr
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hE₂bd : ‖Φ₂ (E₂ ^ m)‖ ≤ B₂bd := by
    rw [show E₂ ^ m = P₂ + (E₂ ^ m - P₂) by simp, map_add]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ((hR₂ m).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1.le) hC₂.le)))
  calc ‖∑ j ∈ Finset.range (m - 1), _‖
      ≤ ∑ j ∈ Finset.range (m - 1), ‖LinearMap.trace ℂ _ ((R₁ j).comp (W₁.comp
          ((R₁ (m - 2 - j)).comp ((conjLM X X).comp
            ((E₂ ^ m).comp (conjLM Y Y))))))‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (m - 1), M₃ * r ^ (m - 2) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hpow : r ^ j * r ^ (m - 2 - j) = r ^ (m - 2) := by
          rw [← pow_add, show j + (m - 2 - j) = m - 2 by omega]
        have hbd := norm_trace_comp6_le (R₁ j) W₁ (R₁ (m - 2 - j)) (conjLM X X)
          (E₂ ^ m) (conjLM Y Y) (by positivity) (norm_nonneg _) (by positivity)
          (by positivity) (by positivity) (by positivity)
          (fun Z ↦ ((Φ₁ (R₁ j)).le_opNorm Z).trans
            (mul_le_mul_of_nonneg_right (hR₁ j) (norm_nonneg _)))
          (fun Z ↦ wCLM.le_opNorm Z)
          (fun Z ↦ ((Φ₁ (R₁ (m - 2 - j))).le_opNorm Z).trans
            (mul_le_mul_of_nonneg_right (hR₁ _) (norm_nonneg _)))
          (norm_conjLM_apply_le X)
          (fun Z ↦ ((Φ₂ (E₂ ^ m)).le_opNorm Z).trans
            (mul_le_mul_of_nonneg_right hE₂bd (norm_nonneg _)))
          (norm_conjLM_apply_le Y)
        have hrhs : ((k₁ * k₁ : ℕ) : ℝ) * ((C₁ * r ^ j) * ‖wCLM‖ * (C₁ * r ^ (m - 2 - j)) *
            (‖X‖ * ‖Xᴴ‖) * B₂bd * (‖Y‖ * ‖Yᴴ‖)) = M₃ * r ^ (m - 2) := by
          dsimp only [M₃, trBd₁, cXY]; rw [← hpow]; ring
        exact hbd.trans_eq hrhs
    _ = M₃ * ((m - 1 : ℕ) : ℝ) * r ^ (m - 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Expansion of one bulk term in the stationary projections and the remainders. The term with
both stationary projections in the first half vanishes because the interaction has mean zero. -/
private theorem trace_bulk_eq {d k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]
    (B₁ : MPSTensor d k₁) (B₂ : MPSTensor d k₂)
    (σ₁ : Matrix (Fin k₁) (Fin k₁) ℂ) (σ₂ : Matrix (Fin k₂) (Fin k₂) ℂ)
    (X : Matrix (Fin k₁) (Fin k₂) ℂ) (Y : Matrix (Fin k₂) (Fin k₁) ℂ)
    (hShift : MPOTensor.ChainOperator d 2)
    (hMean : (σ₁ * bondTransfer B₁ B₁ 1 hShift 1).trace = 0) (m j : ℕ) :
    let W₁ := bondTransfer B₁ B₁ 1 hShift
    let P₁ := unitalStationaryProj σ₁; let P₂ := unitalStationaryProj σ₂
    let R₁ : ℕ → Matrix (Fin k₁) (Fin k₁) ℂ →ₗ[ℂ] Matrix (Fin k₁) (Fin k₁) ℂ :=
      fun a ↦ Kraus.mapLM B₁ ^ a - P₁
    let R₂ : ℕ → Matrix (Fin k₂) (Fin k₂) ℂ →ₗ[ℂ] Matrix (Fin k₂) (Fin k₂) ℂ :=
      fun a ↦ Kraus.mapLM B₂ ^ a - P₂
    let f₁ : ℕ → ℂ := fun a ↦ (σ₂ * (Y * Yᴴ)).trace * (σ₁ * W₁ (R₁ a (X * Xᴴ))).trace
    let f₂ : ℕ → ℂ := fun a ↦ (σ₁ * (X * Xᴴ)).trace * (σ₂ * (Y * R₁ a (W₁ 1) * Yᴴ)).trace
    LinearMap.trace ℂ _ ((Kraus.mapLM B₁ ^ j).comp (W₁.comp
      ((Kraus.mapLM B₁ ^ (m - 2 - j)).comp ((conjLM X X).comp
        ((Kraus.mapLM B₂ ^ m).comp (conjLM Y Y)))))) =
    f₁ (m - 2 - j) + f₂ j +
    LinearMap.trace ℂ _ (P₁.comp (W₁.comp ((R₁ (m - 2 - j)).comp
      ((conjLM X X).comp ((R₂ m).comp (conjLM Y Y)))))) +
    LinearMap.trace ℂ _ ((R₁ j).comp (W₁.comp (P₁.comp
      ((conjLM X X).comp ((R₂ m).comp (conjLM Y Y)))))) +
    LinearMap.trace ℂ _ ((R₁ j).comp (W₁.comp ((R₁ (m - 2 - j)).comp
      ((conjLM X X).comp ((Kraus.mapLM B₂ ^ m).comp (conjLM Y Y)))))) := by
  intro W₁ P₁ P₂ R₁ R₂ f₁ f₂
  have hPWP : P₁.comp (W₁.comp P₁) = 0 := by
    ext Z i j
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Matrix.zero_apply, P₁,
      unitalStationaryProj, LinearMap.coe_mk, AddHom.coe_mk, map_smul]
    rw [hMean]; simp
  have h1 : LinearMap.trace ℂ _ (P₁.comp (W₁.comp ((R₁ (m - 2 - j)).comp
      ((conjLM X X).comp (P₂.comp (conjLM Y Y)))))) = f₁ (m - 2 - j) := by
    rw [trace_comp_unitalStationaryProj]
    simp [f₁, P₂, unitalStationaryProj, conjLM, map_smul, Matrix.mul_smul]
  have h2 : LinearMap.trace ℂ _ ((R₁ j).comp (W₁.comp (P₁.comp
      ((conjLM X X).comp (P₂.comp (conjLM Y Y)))))) = f₂ j := by
    have hcomm : LinearMap.trace ℂ _ ((R₁ j).comp (W₁.comp (P₁.comp
          ((conjLM X X).comp (P₂.comp (conjLM Y Y)))))) =
        LinearMap.trace ℂ _ (P₁.comp ((conjLM X X).comp (P₂.comp ((conjLM Y Y).comp
          ((R₁ j).comp W₁))))) := by
      simpa only [Module.End.mul_eq_comp, LinearMap.comp_assoc] using
        LinearMap.trace_mul_comm (R := ℂ) ((R₁ j).comp W₁)
          (P₁.comp ((conjLM X X).comp (P₂.comp (conjLM Y Y))))
    rw [hcomm, trace_comp_unitalStationaryProj]
    simp [f₂, P₂, unitalStationaryProj, conjLM, Matrix.mul_smul, mul_comm]
  have hE1j : Kraus.mapLM B₁ ^ j = P₁ + R₁ j := by simp [R₁, P₁]
  have hE1k : Kraus.mapLM B₁ ^ (m - 2 - j) = P₁ + R₁ (m - 2 - j) := by simp [R₁, P₁]
  have hE2m : Kraus.mapLM B₂ ^ m = P₂ + R₂ m := by simp [R₂, P₂]
  have h0 : LinearMap.trace ℂ _ (P₁.comp (W₁.comp (P₁.comp ((conjLM X X).comp
      ((Kraus.mapLM B₂ ^ m).comp (conjLM Y Y)))))) = 0 := by
    have hz : P₁.comp (W₁.comp (P₁.comp ((conjLM X X).comp
        ((Kraus.mapLM B₂ ^ m).comp (conjLM Y Y))))) = 0 := by
      ext Z a b
      change (P₁.comp (W₁.comp P₁))
        (conjLM X X ((Kraus.mapLM B₂ ^ m) (conjLM Y Y Z))) a b = 0
      rw [hPWP]; rfl
    rw [hz, map_zero]
  have hA : LinearMap.trace ℂ _ (P₁.comp (W₁.comp ((R₁ (m - 2 - j)).comp ((conjLM X X).comp
      ((Kraus.mapLM B₂ ^ m).comp (conjLM Y Y)))))) =
      f₁ (m - 2 - j) + LinearMap.trace ℂ _ (P₁.comp (W₁.comp ((R₁ (m - 2 - j)).comp
        ((conjLM X X).comp ((R₂ m).comp (conjLM Y Y)))))) := by
    rw [hE2m]; simp only [LinearMap.add_comp, LinearMap.comp_add, map_add, h1]
  have hB : LinearMap.trace ℂ _ ((R₁ j).comp (W₁.comp (P₁.comp ((conjLM X X).comp
      ((Kraus.mapLM B₂ ^ m).comp (conjLM Y Y)))))) =
      f₂ j + LinearMap.trace ℂ _ ((R₁ j).comp (W₁.comp (P₁.comp
        ((conjLM X X).comp ((R₂ m).comp (conjLM Y Y)))))) := by
    rw [hE2m]; simp only [LinearMap.add_comp, LinearMap.comp_add, map_add, h2]
  rw [hE1j, hE1k]
  simp only [LinearMap.add_comp, LinearMap.comp_add, map_add, h0, zero_add, hA, hB]; ring

/-- **Half-ring domain-wall energy limit as `m → ∞`:** for a mean-zero shifted interaction `hShift`
satisfying `Tr(σ₁ W₁(1)) = 0` and geometric transfer-map remainder bounds `‖R_j a‖ ≤ C_j r^a`,
the half-ring energy converges to the cut-bond term plus two convergent geometric series. -/
theorem tendsto_halfRingEnergy {d k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]
    (B₁ : MPSTensor d k₁) (B₂ : MPSTensor d k₂)
    (σ₁ : Matrix (Fin k₁) (Fin k₁) ℂ) (σ₂ : Matrix (Fin k₂) (Fin k₂) ℂ)
    (X : Matrix (Fin k₁) (Fin k₂) ℂ) (Y : Matrix (Fin k₂) (Fin k₁) ℂ)
    (hShift : MPOTensor.ChainOperator d 2)
    (hMean : (σ₁ * bondTransfer B₁ B₁ 1 hShift 1).trace = 0)
    {r C₁ C₂ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hR₁ : ∀ a : ℕ, ‖Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k₁) (Fin k₁) ℂ)
        (Kraus.mapLM B₁ ^ a - unitalStationaryProj σ₁)‖ ≤ C₁ * r ^ a)
    (hR₂ : ∀ a : ℕ, ‖Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k₂) (Fin k₂) ℂ)
        (Kraus.mapLM B₂ ^ a - unitalStationaryProj σ₂)‖ ≤ C₂ * r ^ a) :
    let W₁ := bondTransfer B₁ B₁ 1 hShift
    let R₁ : ℕ → Matrix (Fin k₁) (Fin k₁) ℂ →ₗ[ℂ] Matrix (Fin k₁) (Fin k₁) ℂ :=
      fun a ↦ Kraus.mapLM B₁ ^ a - unitalStationaryProj σ₁
    Tendsto (fun m : ℕ ↦ if hm : 2 ≤ m then
        haveI : NeZero (m + m) := ⟨by omega⟩
        halfRingEnergy B₁ B₂ X Y hShift m else 0)
      atTop (𝓝 (
        (σ₂ * (Y * Yᴴ)).trace * (σ₁ * bondTransfer B₁ B₂ X hShift 1).trace +
        (∑' a : ℕ, (σ₂ * (Y * Yᴴ)).trace * (σ₁ * W₁ (R₁ a (X * Xᴴ))).trace) +
        (∑' a : ℕ, (σ₁ * (X * Xᴴ)).trace * (σ₂ * (Y * R₁ a (W₁ 1) * Yᴴ)).trace))) := by
  intro W₁ R₁
  let Φ₁ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k₁) (Fin k₁) ℂ)
  let Φ₂ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin k₂) (Fin k₂) ℂ)
  let P₁ := unitalStationaryProj σ₁; let P₂ := unitalStationaryProj σ₂
  let R₂ : ℕ → Matrix (Fin k₂) (Fin k₂) ℂ →ₗ[ℂ] Matrix (Fin k₂) (Fin k₂) ℂ :=
    fun a ↦ Kraus.mapLM B₂ ^ a - P₂
  let trBd₁ : ℝ := ((k₁ * k₁ : ℕ) : ℝ)
  have hR₁0 : Tendsto (fun m : ℕ ↦ Φ₁ (R₁ m)) atTop (𝓝 0) :=
    squeeze_zero_norm hR₁ (by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C₁)
  have hR₂0 : Tendsto (fun m : ℕ ↦ Φ₂ (R₂ m)) atTop (𝓝 0) :=
    squeeze_zero_norm hR₂ (by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C₂)
  let wCLM := W₁.toContinuousLinearMap; let p₁CLM := Φ₁ P₁
  let f₁ : ℕ → ℂ := fun a ↦ (σ₂ * (Y * Yᴴ)).trace * (σ₁ * W₁ (R₁ a (X * Xᴴ))).trace
  let f₂ : ℕ → ℂ := fun a ↦ (σ₁ * (X * Xᴴ)).trace * (σ₂ * (Y * R₁ a (W₁ 1) * Yᴴ)).trace
  have hSummableOfBound : ∀ (g : Matrix (Fin k₁) (Fin k₁) ℂ → ℂ) (Mg : ℝ), 0 ≤ Mg →
      (∀ Z, ‖g Z‖ ≤ Mg * ‖Z‖) → ∀ M : Matrix (Fin k₁) (Fin k₁) ℂ,
      Summable (fun a : ℕ ↦ g (R₁ a M)) := fun g Mg hMg0 hMg M ↦
    Summable.of_norm_bounded (g := fun a ↦ Mg * C₁ * ‖M‖ * r ^ a)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left _) fun a ↦ by
      calc ‖g (R₁ a M)‖ ≤ Mg * (‖Φ₁ (R₁ a)‖ * ‖M‖) :=
            (hMg _).trans (mul_le_mul_of_nonneg_left ((Φ₁ (R₁ a)).le_opNorm M) hMg0)
        _ ≤ Mg * (C₁ * r ^ a * ‖M‖) := by gcongr; exact hR₁ a
        _ = _ := by ring
  have hf₁_sum : Summable f₁ := hSummableOfBound
    (fun Z ↦ (σ₂ * (Y * Yᴴ)).trace * (σ₁ * W₁ Z).trace)
    (‖(σ₂ * (Y * Yᴴ)).trace‖ * (k₁ : ℝ) * ‖σ₁‖ * ‖wCLM‖) (by positivity)
    (fun Z ↦ by
      rw [norm_mul]
      calc ‖(σ₂ * (Y * Yᴴ)).trace‖ * ‖(σ₁ * W₁ Z).trace‖
          ≤ ‖(σ₂ * (Y * Yᴴ)).trace‖ * ((k₁ : ℝ) * ‖σ₁‖ * (‖wCLM‖ * ‖Z‖)) :=
            mul_le_mul_of_nonneg_left ((norm_trace_mul_le σ₁ (W₁ Z)).trans
              (mul_le_mul_of_nonneg_left (wCLM.le_opNorm Z) (by positivity))) (norm_nonneg _)
        _ = _ := by ring) (X * Xᴴ)
  have hf₂_sum : Summable f₂ := hSummableOfBound
    (fun Z ↦ (σ₁ * (X * Xᴴ)).trace * (σ₂ * (Y * Z * Yᴴ)).trace)
    (‖(σ₁ * (X * Xᴴ)).trace‖ * (k₂ : ℝ) * ‖σ₂‖ * (‖Y‖ * ‖Yᴴ‖)) (by positivity)
    (fun Z ↦ by
      rw [norm_mul]
      calc ‖(σ₁ * (X * Xᴴ)).trace‖ * ‖(σ₂ * (Y * Z * Yᴴ)).trace‖
          ≤ ‖(σ₁ * (X * Xᴴ)).trace‖ * ((k₂ : ℝ) * ‖σ₂‖ * (‖Y‖ * ‖Yᴴ‖ * ‖Z‖)) :=
            mul_le_mul_of_nonneg_left ((norm_trace_mul_le σ₂ (Y * Z * Yᴴ)).trans
              (mul_le_mul_of_nonneg_left (norm_conjLM_apply_le Y Z) (by positivity)))
              (norm_nonneg _)
        _ = _ := by ring) (W₁ 1)
  have hCut := tendsto_trace_cut B₁ B₂ σ₁ σ₂ X Y hShift hR₁0 hR₂0
  have hSeries1 := (hf₁_sum.hasSum.tendsto_sum_nat).comp (tendsto_sub_atTop_nat 1)
  have hSeries2 := (hf₂_sum.hasSum.tendsto_sum_nat).comp (tendsto_sub_atTop_nat 1)
  have hGeoSum : ∀ n : ℕ, ∑ j ∈ Finset.range n, r ^ j ≤ (1 - r)⁻¹ := fun n ↦
    ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun _ _ ↦ pow_nonneg hr0 _)).trans_eq
      (tsum_geometric_of_lt_one hr0 hr1)
  let cXY : ℝ := (‖X‖ * ‖Xᴴ‖) * (‖Y‖ * ‖Yᴴ‖)
  have hErr1 : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range (m - 1),
      LinearMap.trace ℂ _ (P₁.comp (W₁.comp ((R₁ (m - 2 - j)).comp
        ((conjLM X X).comp ((R₂ m).comp (conjLM Y Y))))))) atTop (𝓝 0) := by
    let K := trBd₁ * ‖p₁CLM‖ * ‖wCLM‖ * cXY * C₁ * C₂
    refine squeeze_zero_norm (fun m ↦ ?_)
      (by simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (K * (1 - r)⁻¹))
    calc ‖∑ j ∈ Finset.range (m - 1), _‖
        ≤ ∑ j ∈ Finset.range (m - 1), ‖LinearMap.trace ℂ _ (P₁.comp (W₁.comp
            ((R₁ (m - 2 - j)).comp ((conjLM X X).comp ((R₂ m).comp (conjLM Y Y))))))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (m - 1), K * r ^ (m - 2 - j) * r ^ m := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hbd := norm_trace_comp6_le P₁ W₁ (R₁ (m - 2 - j)) (conjLM X X) (R₂ m) (conjLM Y Y)
            (norm_nonneg _) (norm_nonneg _) (by positivity) (by positivity) (by positivity)
            (by positivity) (fun Z ↦ p₁CLM.le_opNorm Z) (fun Z ↦ wCLM.le_opNorm Z)
            (fun Z ↦ ((Φ₁ (R₁ (m - 2 - j))).le_opNorm Z).trans
              (mul_le_mul_of_nonneg_right (hR₁ _) (norm_nonneg _)))
            (norm_conjLM_apply_le X)
            (fun Z ↦ ((Φ₂ (R₂ m)).le_opNorm Z).trans
              (mul_le_mul_of_nonneg_right (hR₂ m) (norm_nonneg _)))
            (norm_conjLM_apply_le Y)
          have hrhs : ((k₁ * k₁ : ℕ) : ℝ) * (‖p₁CLM‖ * ‖wCLM‖ * (C₁ * r ^ (m - 2 - j)) *
              (‖X‖ * ‖Xᴴ‖) * (C₂ * r ^ m) * (‖Y‖ * ‖Yᴴ‖)) = K * r ^ (m - 2 - j) * r ^ m := by
            dsimp only [K, trBd₁, cXY]; ring
          exact hbd.trans_eq hrhs
      _ = K * (∑ j ∈ Finset.range (m - 1), r ^ (m - 2 - j)) * r ^ m := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ K * (1 - r)⁻¹ * r ^ m := by
          have hrefl : ∑ j ∈ Finset.range (m - 1), r ^ (m - 2 - j) =
              ∑ a ∈ Finset.range (m - 1), r ^ a := by
            rw [← Finset.sum_range_reflect (fun a ↦ r ^ a) (m - 1)]
            exact Finset.sum_congr rfl fun j _ ↦ by congr 1
          rw [hrefl]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hGeoSum _) (by positivity)) (pow_nonneg hr0 m)
  have hErr2 : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range (m - 1),
      LinearMap.trace ℂ _ ((R₁ j).comp (W₁.comp (P₁.comp
        ((conjLM X X).comp ((R₂ m).comp (conjLM Y Y))))))) atTop (𝓝 0) := by
    let K := trBd₁ * ‖p₁CLM‖ * ‖wCLM‖ * cXY * C₁ * C₂
    refine squeeze_zero_norm (fun m ↦ ?_)
      (by simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (K * (1 - r)⁻¹))
    calc ‖∑ j ∈ Finset.range (m - 1), _‖
        ≤ ∑ j ∈ Finset.range (m - 1), ‖LinearMap.trace ℂ _ ((R₁ j).comp (W₁.comp (P₁.comp
            ((conjLM X X).comp ((R₂ m).comp (conjLM Y Y))))))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (m - 1), K * r ^ j * r ^ m := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hbd := norm_trace_comp6_le (R₁ j) W₁ P₁ (conjLM X X) (R₂ m) (conjLM Y Y)
            (by positivity) (norm_nonneg _) (norm_nonneg _) (by positivity) (by positivity)
            (by positivity)
            (fun Z ↦ ((Φ₁ (R₁ j)).le_opNorm Z).trans
              (mul_le_mul_of_nonneg_right (hR₁ j) (norm_nonneg _)))
            (fun Z ↦ wCLM.le_opNorm Z) (fun Z ↦ p₁CLM.le_opNorm Z) (norm_conjLM_apply_le X)
            (fun Z ↦ ((Φ₂ (R₂ m)).le_opNorm Z).trans
              (mul_le_mul_of_nonneg_right (hR₂ m) (norm_nonneg _)))
            (norm_conjLM_apply_le Y)
          have hrhs : ((k₁ * k₁ : ℕ) : ℝ) * ((C₁ * r ^ j) * ‖wCLM‖ * ‖p₁CLM‖ * (‖X‖ * ‖Xᴴ‖) *
              (C₂ * r ^ m) * (‖Y‖ * ‖Yᴴ‖)) = K * r ^ j * r ^ m := by
            dsimp only [K, trBd₁, cXY]; ring
          exact hbd.trans_eq hrhs
      _ = K * (∑ j ∈ Finset.range (m - 1), r ^ j) * r ^ m := by rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ K * (1 - r)⁻¹ * r ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hGeoSum _) (by positivity))
            (pow_nonneg hr0 m)
  have hErr3 := tendsto_sum_trace_two_remainders W₁ R₁ (Kraus.mapLM B₂) P₂ X Y hr0 hr1 hC₁ hC₂
    hR₁ hR₂
  have hTot := ((((hCut.add hSeries1).add hSeries2).add hErr1).add hErr2).add hErr3
  simp only [add_zero] at hTot
  refine hTot.congr' ((eventually_ge_atTop 2).mono fun m hm ↦ ?_)
  dsimp only; rw [dite_eq_left hm]; have : NeZero (m + m) := ⟨by omega⟩
  rw [halfRingEnergy_eq_cut_add_sum B₁ B₂ X Y hShift hm]
  have hBulk : ∀ j ∈ Finset.range (m - 1),
      LinearMap.trace ℂ _ ((Kraus.mapLM B₁ ^ j).comp (W₁.comp
        ((Kraus.mapLM B₁ ^ (m - 2 - j)).comp ((conjLM X X).comp
          ((Kraus.mapLM B₂ ^ m).comp (conjLM Y Y)))))) =
      f₁ (m - 2 - j) + f₂ j +
      LinearMap.trace ℂ _ (P₁.comp (W₁.comp ((R₁ (m - 2 - j)).comp
        ((conjLM X X).comp ((R₂ m).comp (conjLM Y Y)))))) +
      LinearMap.trace ℂ _ ((R₁ j).comp (W₁.comp (P₁.comp
        ((conjLM X X).comp ((R₂ m).comp (conjLM Y Y)))))) +
      LinearMap.trace ℂ _ ((R₁ j).comp (W₁.comp ((R₁ (m - 2 - j)).comp
        ((conjLM X X).comp ((Kraus.mapLM B₂ ^ m).comp (conjLM Y Y)))))) :=
    fun j _ ↦ trace_bulk_eq B₁ B₂ σ₁ σ₂ X Y hShift hMean m j
  rw [Finset.sum_congr rfl hBulk]
  simp only [Finset.sum_add_distrib]
  have hrefl : ∑ j ∈ Finset.range (m - 1), f₁ (m - 2 - j) =
      ∑ a ∈ Finset.range (m - 1), f₁ a := by
    rw [← Finset.sum_range_reflect f₁ (m - 1)]
    exact Finset.sum_congr rfl fun j _ ↦ by congr 1
  rw [hrefl]; dsimp only [Function.comp_def]; ring

/-- **Cut-bond reduction on gauge-phase-colliding support compressions:** if the stationary support
compressions `C₁, C₂` of two upper-triangularized limit blocks `b₁, b₂` are related by a unitary
`U` and unit-modulus phase `ω`, then dressing the cut bond by `X = K₁ * U * K₂ᴴ` yields the same
expectation value against any support-localized `τ₁` as the bulk bond of `b₁`. -/
theorem trace_bondTransfer_cut_eq_bulk {d k₁ k₂ E : ℕ}
    {b₁ : MPSTensor d k₁} {b₂ : MPSTensor d k₂} {C₁ C₂ : MPSTensor d E}
    {K₁ : Matrix (Fin k₁) (Fin E) ℂ} {K₂ : Matrix (Fin k₂) (Fin E) ℂ}
    (hK₁ : K₁.IsIsometry) (hK₂ : K₂.IsIsometry)
    (hC₁ : ∀ i, C₁ i = K₁ᴴ * b₁ i * K₁) (hC₂ : ∀ i, C₂ i = K₂ᴴ * b₂ i * K₂)
    (hUp₁ : ∀ i, (K₁ * K₁ᴴ) * b₁ i * (1 - K₁ * K₁ᴴ) = 0)
    (hUp₂ : ∀ i, (K₂ * K₂ᴴ) * b₂ i * (1 - K₂ * K₂ᴴ) = 0)
    {τ₁ : Matrix (Fin k₁) (Fin k₁) ℂ}
    (hτL : K₁ * K₁ᴴ * τ₁ = τ₁) (hτR : τ₁ * (K₁ * K₁ᴴ) = τ₁)
    {ω : ℂ} (hω : ‖ω‖ = 1) (U : Matrix.unitaryGroup (Fin E) ℂ)
    (hRel : ∀ i, C₁ i = ω • (U : Matrix (Fin E) (Fin E) ℂ) * C₂ i *
        (U : Matrix (Fin E) (Fin E) ℂ)ᴴ)
    (h : MPOTensor.ChainOperator d 2) :
    (τ₁ * bondTransfer b₁ b₂ (K₁ * (U : Matrix (Fin E) (Fin E) ℂ) * K₂ᴴ) h 1).trace =
      (τ₁ * bondTransfer b₁ b₁ 1 h 1).trace := by
  have hUHU : (U : Matrix (Fin E) (Fin E) ℂ)ᴴ * (U : Matrix (Fin E) (Fin E) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.property
  have hUUH : (U : Matrix (Fin E) (Fin E) ℂ) * (U : Matrix (Fin E) (Fin E) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.property
  have hK₁iso : K₁ᴴ * K₁ = 1 := hK₁
  have hK₂iso : K₂ᴴ * K₂ = 1 := hK₂
  have hPull₁ : ∀ i, K₁ᴴ * b₁ i = C₁ i * K₁ᴴ := fun i ↦ by
    have h0 : K₁ * K₁ᴴ * b₁ i = K₁ * K₁ᴴ * b₁ i * (K₁ * K₁ᴴ) := by
      have h1 := hUp₁ i; rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1; exact h1
    have h2 := congrArg (K₁ᴴ * ·) h0
    simpa only [hC₁ i, Matrix.mul_assoc, ← Matrix.mul_assoc K₁ᴴ K₁, hK₁iso, Matrix.one_mul] using h2
  have hPull₂ : ∀ i, K₂ᴴ * b₂ i = C₂ i * K₂ᴴ := fun i ↦ by
    have h0 : K₂ * K₂ᴴ * b₂ i = K₂ * K₂ᴴ * b₂ i * (K₂ * K₂ᴴ) := by
      have h1 := hUp₂ i; rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1; exact h1
    have h2 := congrArg (K₂ᴴ * ·) h0
    simpa only [hC₂ i, Matrix.mul_assoc, ← Matrix.mul_assoc K₂ᴴ K₂, hK₂iso, Matrix.one_mul] using h2
  have hUC₂ : ∀ i, (U : Matrix (Fin E) (Fin E) ℂ) * C₂ i =
      ω⁻¹ • (C₁ i * (U : Matrix (Fin E) (Fin E) ℂ)) := fun i ↦ by
    have h1 := congrArg (fun M ↦ ω⁻¹ • (M * (U : Matrix (Fin E) (Fin E) ℂ))) (hRel i)
    have hωne : ω ≠ 0 := by intro h0; rw [h0, norm_zero] at hω; exact zero_ne_one hω
    simpa only [Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hωne, one_smul, Matrix.mul_assoc,
      hUHU, Matrix.mul_one] using h1.symm
  have hωinv : star ω⁻¹ * ω⁻¹ = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', norm_inv, hω]; simp
  have hPair : ∀ (s t : Fin 2 → Fin d),
      K₁ᴴ * ((b₁ (t 0) * (K₁ * (U : Matrix (Fin E) (Fin E) ℂ) * K₂ᴴ) * b₂ (t 1)) *
        (1 : Matrix (Fin k₂) (Fin k₂) ℂ) *
        (b₁ (s 0) * (K₁ * (U : Matrix (Fin E) (Fin E) ℂ) * K₂ᴴ) * b₂ (s 1))ᴴ) * K₁ =
      K₁ᴴ * ((b₁ (t 0) * (1 : Matrix (Fin k₁) (Fin k₁) ℂ) * b₁ (t 1)) *
        (1 : Matrix (Fin k₁) (Fin k₁) ℂ) *
        (b₁ (s 0) * (1 : Matrix (Fin k₁) (Fin k₁) ℂ) * b₁ (s 1))ᴴ) * K₁ := by
    intro s t
    have hCut : ∀ u : Fin 2 → Fin d,
        K₁ᴴ * (b₁ (u 0) * (K₁ * (U : Matrix (Fin E) (Fin E) ℂ) * K₂ᴴ) * b₂ (u 1)) =
          ω⁻¹ • (C₁ (u 0) * C₁ (u 1) * (U : Matrix (Fin E) (Fin E) ℂ) * K₂ᴴ) := fun u ↦ by
      calc K₁ᴴ * (b₁ (u 0) * (K₁ * (U : Matrix (Fin E) (Fin E) ℂ) * K₂ᴴ) * b₂ (u 1))
          = (K₁ᴴ * b₁ (u 0)) * K₁ * (U : Matrix (Fin E) (Fin E) ℂ) * (K₂ᴴ * b₂ (u 1)) := by
            simp only [Matrix.mul_assoc]
        _ = C₁ (u 0) * (K₁ᴴ * K₁) * ((U : Matrix (Fin E) (Fin E) ℂ) * C₂ (u 1)) * K₂ᴴ := by
            rw [hPull₁, hPull₂]; simp only [Matrix.mul_assoc]
        _ = ω⁻¹ • (C₁ (u 0) * C₁ (u 1) * (U : Matrix (Fin E) (Fin E) ℂ) * K₂ᴴ) := by
            rw [hK₁iso, Matrix.mul_one, hUC₂]
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    have hBulk : ∀ u : Fin 2 → Fin d,
        K₁ᴴ * (b₁ (u 0) * 1 * b₁ (u 1)) = C₁ (u 0) * C₁ (u 1) * K₁ᴴ := fun u ↦ by
      calc K₁ᴴ * (b₁ (u 0) * 1 * b₁ (u 1)) = (K₁ᴴ * b₁ (u 0)) * b₁ (u 1) := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = C₁ (u 0) * (K₁ᴴ * b₁ (u 1)) := by rw [hPull₁, Matrix.mul_assoc]
        _ = C₁ (u 0) * C₁ (u 1) * K₁ᴴ := by rw [hPull₁, Matrix.mul_assoc]
    have hCutH : (b₁ (s 0) * (K₁ * (U : Matrix (Fin E) (Fin E) ℂ) * K₂ᴴ) * b₂ (s 1))ᴴ * K₁ =
        star ω⁻¹ • (K₂ * (U : Matrix (Fin E) (Fin E) ℂ)ᴴ * (C₁ (s 0) * C₁ (s 1))ᴴ) := by
      have h1 := congrArg Matrix.conjTranspose (hCut s)
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h1
    have hBulkH : (b₁ (s 0) * 1 * b₁ (s 1))ᴴ * K₁ = K₁ * (C₁ (s 0) * C₁ (s 1))ᴴ := by
      have h1 := congrArg Matrix.conjTranspose (hBulk s)
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc] using h1
    rw [Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc K₁ᴴ, Matrix.mul_assoc (K₁ᴴ * _), hCut t,
      hCutH, ← Matrix.mul_assoc K₁ᴴ, Matrix.mul_assoc (K₁ᴴ * _), hBulk t, hBulkH]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hωinv, one_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc K₂ᴴ K₂, hK₂iso, Matrix.one_mul,
      ← Matrix.mul_assoc (U : Matrix (Fin E) (Fin E) ℂ), hUUH, ← Matrix.mul_assoc K₁ᴴ K₁, hK₁iso]
  have hTrEq : ∀ M N : Matrix (Fin k₁) (Fin k₁) ℂ, K₁ᴴ * M * K₁ = K₁ᴴ * N * K₁ →
      (τ₁ * M).trace = (τ₁ * N).trace := fun M N hMN ↦ by
    have h1 : ∀ Z : Matrix (Fin k₁) (Fin k₁) ℂ,
        (τ₁ * Z).trace = ((K₁ᴴ * τ₁ * K₁) * (K₁ᴴ * Z * K₁)).trace := fun Z ↦ by
      calc (τ₁ * Z).trace = ((K₁ * K₁ᴴ * τ₁ * (K₁ * K₁ᴴ)) * Z).trace := by rw [hτL, hτR]
        _ = (K₁ * ((K₁ᴴ * τ₁ * K₁) * (K₁ᴴ * Z))).trace := by simp only [Matrix.mul_assoc]
        _ = ((K₁ᴴ * τ₁ * K₁) * (K₁ᴴ * Z * K₁)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [h1 M, h1 N, hMN]
  simp only [bondTransfer, LinearMap.sum_apply, LinearMap.smul_apply, conjLM, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦
    congrArg (h s t • ·) (hTrEq _ _ (hPair s t))

/-- **Dominated convergence for stationary-remainder geometric series:** if linear functionals
`g n → g₀` pointwise, matrices `M n → M₀`, and operator remainders `R n a → R₀ a` satisfy
`‖R n a‖ ≤ C * r^a` (`0 ≤ r < 1`) for `n ≥ N₀`, and every limit term vanishes
(`g₀ (R₀ a M₀) = 0`), then `∑' a, g n (R n a (M n)) → 0`. -/
theorem tendsto_tsum_linear_stationaryRemainder_zero {k : ℕ}
    {g : ℕ → Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] ℂ} {g₀ : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] ℂ}
    (hg : ∀ Z, Tendsto (fun n ↦ g n Z) atTop (𝓝 (g₀ Z)))
    {M : ℕ → Matrix (Fin k) (Fin k) ℂ} {M₀ : Matrix (Fin k) (Fin k) ℂ}
    (hM : Tendsto M atTop (𝓝 M₀))
    {R : ℕ → ℕ → Matrix (Fin k) (Fin k) ℂ →L[ℂ] Matrix (Fin k) (Fin k) ℂ}
    {R₀ : ℕ → Matrix (Fin k) (Fin k) ℂ →L[ℂ] Matrix (Fin k) (Fin k) ℂ}
    (hR : ∀ a, Tendsto (fun n ↦ R n a) atTop (𝓝 (R₀ a)))
    {N₀ : ℕ} {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hBound : ∀ n, N₀ ≤ n → ∀ a : ℕ, ‖R n a‖ ≤ C * r ^ a)
    (hZero : ∀ a : ℕ, g₀ (R₀ a M₀) = 0) :
    Tendsto (fun n ↦ ∑' a : ℕ, g n (R n a (M n))) atTop (𝓝 0) := by
  have hMEv : ∀ᶠ n in atTop, ‖M n‖ ≤ ‖M₀‖ + 1 :=
    ((tendsto_order.mp hM.norm).2 (‖M₀‖ + 1) (lt_add_one _)).mono fun _ h ↦ h.le
  have hApply : ∀ (f : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] ℂ) (Z : Matrix (Fin k) (Fin k) ℂ),
      f Z = ∑ i : Fin k, ∑ j : Fin k, Z i j * f (Matrix.single i j 1) := fun f Z ↦ by
    have hZ : Z = ∑ i : Fin k, ∑ j : Fin k, Z i j • Matrix.single i j (1 : ℂ) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    conv_lhs => rw [hZ]
    simp only [map_sum, map_smul, smul_eq_mul]
  let Cg : ℝ := ∑ i : Fin k, ∑ j : Fin k, (‖g₀ (Matrix.single i j 1)‖ + 1)
  have hCg : 0 ≤ Cg := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hgBd : ∀ᶠ n in atTop, ∀ Z, ‖g n Z‖ ≤ Cg * ‖Z‖ := by
    have hall : ∀ᶠ n in atTop, ∀ i j : Fin k,
        ‖g n (Matrix.single i j 1)‖ ≤ ‖g₀ (Matrix.single i j 1)‖ + 1 :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
        ((tendsto_order.mp (hg (Matrix.single i j 1)).norm).2 _ (lt_add_one _)).mono fun _ h ↦ h.le
    filter_upwards [hall] with n hn Z
    rw [hApply (g n) Z]
    calc ‖∑ i, ∑ j, Z i j * g n (Matrix.single i j 1)‖
        ≤ ∑ i, ∑ j, ‖Z i j‖ * ‖g n (Matrix.single i j 1)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ by rw [norm_mul]))
      _ ≤ ∑ i, ∑ j, ‖Z‖ * (‖g₀ (Matrix.single i j 1)‖ + 1) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul (norm_entry_le_opNorm Z i j) (hn i j) (norm_nonneg _) (norm_nonneg _)
      _ = Cg * ‖Z‖ := by
          dsimp only [Cg]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  let bound : ℕ → ℝ := fun a ↦ Cg * C * (‖M₀‖ + 1) * r ^ a
  have hSum : Summable bound := (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hLim : Tendsto (fun n ↦ ∑' a : ℕ, g n (R n a (M n))) atTop
      (𝓝 (∑' a : ℕ, g₀ (R₀ a M₀))) :=
    tendsto_tsum_of_dominated_convergence hSum
      (fun a ↦ by
        have hRM : Tendsto (fun n ↦ R n a (M n)) atTop (𝓝 (R₀ a M₀)) :=
          isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp ((hR a).prodMk_nhds hM)
        rw [hApply g₀]
        refine (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
          ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hRM i) j).mul
            (hg (Matrix.single i j 1)))).congr fun n ↦ (hApply (g n) _).symm)
      (by
        filter_upwards [eventually_ge_atTop N₀, hgBd, hMEv] with n hn hgn hMn a
        calc ‖g n (R n a (M n))‖ ≤ Cg * (‖R n a‖ * ‖M n‖) :=
              (hgn _).trans (mul_le_mul_of_nonneg_left ((R n a).le_opNorm _) hCg)
          _ ≤ Cg * (C * r ^ a * (‖M₀‖ + 1)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (hBound n hn a) hMn (norm_nonneg _) (mul_nonneg hC (pow_nonneg hr0 a)))
                hCg
          _ = bound a := by dsimp only [bound]; ring)
  simpa only [hZero, tsum_zero] using hLim

end MPSTensor.MPOSymmetry
