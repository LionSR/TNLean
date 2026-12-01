/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import QICLean.Spectral.Radius.PowerDecay
import TNLean.MPS.Symmetry.ContinuousFamily.CompactMinimalClassStability
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolPathInvariance
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.MixedTransferSpectrum
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.SingleBlockLSymbolGauge

/-!
# Discrete finite-group cohomology, gauge transport, and spectral action reductions

This module supplies the three algebraic-analytic ingredients for relative `L`-symbol stability
across varying minimal bond dimensions:

1. **Discrete `H²(G, ℂˣ)`:** any sequence of multiplicative scalar two-cocycles of a finite
   group converging pointwise to one is eventually a coboundary (via logarithmic averaging).
2. **Gauge-phase invariance & right-dressed `L`-symbols:** `GaugePhaseEquiv` transports
   `ActionData` without changing `lSymbol`, and the paired right reductions `(actW, fuseW)`
   satisfy the right-dressed proportionality law with scalar `(lSymbol)⁻¹`.
3. **Spectral action reductions:** for any normal unital `F`-invariant tensor `A` with simple
   eigenvalue one, non-unit transfer spectrum strictly inside the open unit disk, and faithful
   stationary density `ρ`, iterating the rectangular mixed transfer operator
   `Kraus.mixedMapLM (actTensor (F.tensor g) A) A` and its trace-dual projects any reduction
   onto an actual `ActionData F A` whose right caps `W g` are fixed points of the mixed
   transfer operator and whose weighted left caps `ρ * V g` are fixed points of its trace-dual.

Source context: arXiv:2203.12563, Section 4, lines 1361--1390; arXiv:2502.20257, line 3970.
-/

noncomputable section

open Filter Topology MPTensor MPOTensor MPOTensor.GroupFamily TNLean.Algebra ScalarCohomology
open TNLean.MPS.MixedTransferSpectrum
open scoped Matrix BigOperators Kronecker ComplexOrder ScalarCohomology

namespace TNLean.MPS.LSymbolSpectralReduction

section DiscreteH2

private theorem abs_arg_lt_pi_div_four_of_norm_sub_one_lt {z : ℂ}
    (hz : ‖z - 1‖ < 1 / 4) : |z.arg| < Real.pi / 4 := by
  have hre : 3 / 4 < z.re := by
    have h1 : |z.re - 1| ≤ ‖z - 1‖ := by
      simpa only [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (z - 1)
    linarith [(abs_lt.mp (lt_of_le_of_lt h1 hz)).1]
  have him : |z.im| < 1 / 4 := by
    have h1 : |z.im| ≤ ‖z - 1‖ := by
      simpa only [Complex.sub_im, Complex.one_im, sub_zero] using Complex.abs_im_le_norm (z - 1)
    exact lt_of_le_of_lt h1 hz
  have hre_pos : 0 < z.re := by linarith
  have hnorm_gt : 3 / 4 < ‖z‖ :=
    lt_of_lt_of_le hre ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
  have hnorm_pos : 0 < ‖z‖ := by linarith
  have harg : z.arg = Real.arcsin (z.im / ‖z‖) := by
    rw [Complex.arg, ite_eq_left hre_pos.le]
  rw [harg]
  have hdiv : |z.im / ‖z‖| < 1 / 2 := by
    rw [abs_div, abs_of_pos hnorm_pos, div_lt_iff₀ hnorm_pos]
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_lt : |z.im / ‖z‖| < Real.sin (Real.pi / 6) := by
    simpa only [Real.sin_pi_div_six] using hdiv
  rw [abs_lt] at hsin_lt ⊢
  have hlt1 : -(Real.pi / 6) < Real.arcsin (z.im / ‖z‖) := by
    have h1 : Real.arcsin (-(Real.sin (Real.pi / 6))) < Real.arcsin (z.im / ‖z‖) :=
      Real.arcsin_lt_arcsin (by rw [Real.sin_pi_div_six]; norm_num) hsin_lt.1
        (by rw [Real.sin_pi_div_six] at hsin_lt; linarith)
    rw [Real.arcsin_neg, Real.arcsin_sin (by linarith) (by linarith)] at h1
    exact h1
  have hlt2 : Real.arcsin (z.im / ‖z‖) < Real.pi / 6 := by
    have h2 : Real.arcsin (z.im / ‖z‖) < Real.arcsin (Real.sin (Real.pi / 6)) :=
      Real.arcsin_lt_arcsin (by rw [Real.sin_pi_div_six] at hsin_lt; linarith) hsin_lt.2
        (by rw [Real.sin_pi_div_six]; norm_num)
    rw [Real.arcsin_sin (by linarith) (by linarith)] at h2
    exact h2
  constructor <;> linarith

/-- Any sequence of finite-group scalar two-cocycles converging pointwise to one is eventually
a two-coboundary. -/
theorem eventually_isMulCoboundary₂_of_tendsto_one
    {G : Type} [Group G] [Finite G]
    (ω : ℕ → ScalarCocycle G)
    (hω : ∀ n, groupCohomology.IsMulCocycle₂ (ω n))
    (htend : ∀ g h : G, Tendsto (fun n ↦ (ω n (g, h) : ℂ)) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, groupCohomology.IsMulCoboundary₂ (ω n) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hev_pair : ∀ p : G × G, ∀ᶠ n in atTop, ‖(ω n p : ℂ) - 1‖ < 1 / 4 := fun p ↦ by
    have h := (Metric.tendsto_atTop.mp (htend p.1 p.2)) (1 / 4) (by norm_num)
    filter_upwards [Filter.eventually_atTop.mpr h] with n hn
    simpa only [dist_eq_norm] using hn
  have hev : ∀ᶠ n in atTop, ∀ g h : G, ‖(ω n (g, h) : ℂ) - 1‖ < 1 / 4 := by
    have hfin := Filter.eventually_all.mpr hev_pair
    filter_upwards [hfin] with n hn g h
    exact hn (g, h)
  filter_upwards [hev] with n hn
  let L : G → G → ℂ := fun g h ↦ Complex.log (ω n (g, h) : ℂ)
  have hL_exp : ∀ g h, Complex.exp (L g h) = (ω n (g, h) : ℂ) := fun g h ↦
    Complex.exp_log (ω n (g, h)).ne_zero
  have hL_im : ∀ g h, |(L g h).im| < Real.pi / 4 := fun g h ↦ by
    simpa only [L, Complex.log_im] using abs_arg_lt_pi_div_four_of_norm_sub_one_lt (hn g h)
  have hcoc : ∀ g h k : G, L g h + L (g * h) k = L h k + L g (h * k) := by
    intro g h k
    have hexp_eq : Complex.exp (L g h + L (g * h) k) = Complex.exp (L h k + L g (h * k)) := by
      rw [Complex.exp_add, Complex.exp_add, hL_exp, hL_exp, hL_exp, hL_exp]
      have hc := (isMulCocycle₂_iff (ω n)).1 (hω n) g h k
      have hc' := congrArg Units.val hc
      simp only [Units.val_mul] at hc'
      rw [hc', mul_comm]
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have him_eq : (L g h).im + (L (g * h) k).im - (L h k).im - (L g (h * k)).im =
        (m : ℝ) * (2 * Real.pi) := by
      have h1 := congrArg Complex.im hm
      have hterm : ((m : ℂ) * (2 * ↑Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
        have : (m : ℂ) * (2 * ↑Real.pi * Complex.I) =
            ↑((m : ℝ) * (2 * Real.pi)) * Complex.I := by
          push_cast; ring
        rw [this, Complex.mul_I_im, Complex.ofReal_re]
      simp only [Complex.add_im, hterm] at h1
      linarith
    have hbound : |(m : ℝ) * (2 * Real.pi)| < Real.pi := by
      rw [← him_eq]
      have h1 := hL_im g h
      have h2 := hL_im (g * h) k
      have h3 := hL_im h k
      have h4 := hL_im g (h * k)
      rw [abs_lt] at h1 h2 h3 h4 ⊢
      constructor <;> linarith
    have hm0 : m = 0 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * Real.pi)] at hbound
      have habs : |(m : ℝ)| < 1 / 2 := by nlinarith
      have hlt : (|m| : ℝ) < 1 := by
        have hcast : (|m| : ℝ) = |(m : ℝ)| := by simp
        linarith
      have habs_int : |m| < 1 := by exact_mod_cast hlt
      have hnn : 0 ≤ |m| := abs_nonneg m
      exact abs_eq_zero.mp (by omega)
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
    exact hm
  let cardG : ℂ := (Fintype.card G : ℂ)
  have hcardG : cardG ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let f : G → ℂ := fun g ↦ cardG⁻¹ * ∑ k : G, L g k
  have hf_cob : ∀ g h : G, f g + f h - f (g * h) = L g h := by
    intro g h
    have hshift : ∑ k : G, L g k = ∑ k : G, L g (h * k) :=
      (Equiv.sum_comp (Equiv.mulLeft h) (fun k ↦ L g k)).symm
    have hsum : ∑ k : G, (L g (h * k) + L h k - L (g * h) k) = ∑ _k : G, L g h := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := hcoc g h k
      linear_combination -hk
    calc f g + f h - f (g * h)
        = cardG⁻¹ * ((∑ k : G, L g (h * k)) + (∑ k : G, L h k) - (∑ k : G, L (g * h) k)) := by
          simp only [f, hshift]; ring
      _ = cardG⁻¹ * ∑ k : G, (L g (h * k) + L h k - L (g * h) k) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      _ = cardG⁻¹ * (cardG * L g h) := by
          rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = L g h := by rw [← mul_assoc, inv_mul_cancel₀ hcardG, one_mul]
  have hdiv : groupCohomology.IsMulCoboundary₂ (ω n / (1 : ScalarCocycle G)) := by
    apply (isMulCoboundary₂_div_iff (ω n) 1).2
    refine ⟨fun g ↦ Units.mk0 (Complex.exp (f g)) (Complex.exp_ne_zero _), fun g h ↦ ?_⟩
    apply Units.ext
    simp only [Pi.one_apply, mul_one, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [← hL_exp g h, ← hf_cob g h, Complex.exp_sub, Complex.exp_add, div_eq_mul_inv]
  simpa only [div_one] using hdiv

end DiscreteH2

section GaugeAndRightDressed

private theorem gl_mul_inv {D : ℕ} (X : GL (Fin D) ℂ) :
    (X : Matrix (Fin D) (Fin D) ℂ) * ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) = 1 :=
  Units.mul_inv X

private theorem gl_inv_mul {D : ℕ} (X : GL (Fin D) ℂ) :
    ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * (X : Matrix (Fin D) (Fin D) ℂ) = 1 :=
  Units.inv_mul X

private theorem evalWord_smul_conj {α : Type*} {D : ℕ}
    (A C : MPTensor α (Fin D)) (X : GL (Fin D) ℂ) (c : ℂ)
    (hAC : ∀ i, C i = c • ((X : Matrix (Fin D) (Fin D) ℂ) * A i *
      ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))) :
    ∀ w : List α,
      Kraus.evalWord C w =
        c ^ w.length • ((X : Matrix (Fin D) (Fin D) ℂ) * Kraus.evalWord A w *
          ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
  intro w
  induction w with
  | nil =>
    simp only [Kraus.evalWord_nil, List.length_nil, pow_zero, one_smul, Matrix.mul_one, gl_mul_inv]
  | cons i w ih =>
    simp only [Kraus.evalWord_cons, List.length_cons, pow_succ, hAC i, ih,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
      (X : Matrix (Fin D) (Fin D) ℂ), gl_inv_mul, Matrix.one_mul]

private theorem evalWord_actTensor_smul_conj {α : Type*} [Fintype α] {D₁ D : ℕ}
    (T : MPTensor (α × α) (Fin D₁)) (A C : MPTensor α (Fin D))
    (X : GL (Fin D) ℂ) (c : ℂ)
    (hAC : ∀ i, C i = c • ((X : Matrix (Fin D) (Fin D) ℂ) * A i *
      ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))) :
    ∀ w : List α,
      Kraus.evalWord (actTensor T C) w =
        c ^ w.length •
          (idKron D₁ (X : Matrix (Fin D) (Fin D) ℂ) * Kraus.evalWord (actTensor T A) w *
            idKron D₁ ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
  have h1 : ∀ i, actTensor T C i =
      c • (idKron D₁ (X : Matrix (Fin D) (Fin D) ℂ) * actTensor T A i *
        idKron D₁ ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := fun i ↦ by
    simp only [actTensor_apply, hAC, idKron_mul_submatrix_sum, submatrix_sum_mul_idKron]
    have hsum : (∑ x : α, T (i, x) ⊗ₖ (c • ((X : Matrix (Fin D) (Fin D) ℂ) * A x *
          ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)))) =
        c • ∑ x : α, T (i, x) ⊗ₖ ((X : Matrix (Fin D) (Fin D) ℂ) * A x *
          ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.kronecker_smul]
    rw [hsum]
    rfl
  intro w
  induction w with
  | nil =>
    simp only [Kraus.evalWord_nil, List.length_nil, pow_zero, one_smul, Matrix.mul_one,
      idKron_mul, gl_mul_inv, idKron_one]
  | cons i w ih =>
    simp only [Kraus.evalWord_cons, List.length_cons, pow_succ, h1 i, ih,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc (idKron D₁ ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))
      (idKron D₁ (X : Matrix (Fin D) (Fin D) ℂ)), idKron_mul, gl_inv_mul, idKron_one,
      Matrix.one_mul]

/-- Gauge-phase equivalence preserves `FixesMPV`. -/
theorem fixesMPV_of_gaugePhaseEquiv {α : Type*} [Fintype α] {D₁ D : ℕ}
    (T : MPTensor (α × α) (Fin D₁)) {A C : MPTensor α (Fin D)}
    (hG : MPTensor.GaugePhaseEquiv A C) (hinv : FixesMPV T A) : FixesMPV T C := by
  obtain ⟨X, c, _, hAC⟩ := hG
  intro N hN
  have hmpv : (fun τ : Fin N → α ↦ MPTensor.mpv C τ) =
      c ^ N • (fun τ : Fin N → α ↦ MPTensor.mpv A τ) := by
    funext τ
    simp only [Pi.smul_apply, smul_eq_mul, MPTensor.mpv, MPTensor.coeff]
    rw [evalWord_smul_conj A C X c hAC (List.ofFn τ), List.length_ofFn, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_mul_cycle, gl_inv_mul, Matrix.one_mul]
  rw [hmpv, Matrix.mulVec_smul, hinv N hN]

/-- Transporting `ActionData F A` across a `GaugePhaseEquiv A C` yields `ActionData F C` with
identically equal `L`-symbols. -/
theorem exists_actionData_lSymbol_eq_of_gaugePhaseEquiv
    {G : Type} [Group G] {α : Type*} [Fintype α] {D : ℕ} {F : GroupFamily G α}
    {A C : MPTensor α (Fin D)} (hA : Kraus.IsNormal A) (hD : 0 < D)
    (hinvA : ∀ g, FixesMPV (F.tensor g) A)
    (hG : MPTensor.GaugePhaseEquiv A C) (fd : FusionData F) (ad : ActionData F A) :
    ∃ cd : ActionData F C, ∀ g h : G,
      PermutationCochains.twoCochainEquiv.symm (cd.lSymbol fd) () g h =
        PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) () g h := by
  obtain ⟨X, c, hc, hAC⟩ := hG
  let Xm : Matrix (Fin D) (Fin D) ℂ := (X : Matrix (Fin D) (Fin D) ℂ)
  let Xim : Matrix (Fin D) (Fin D) ℂ := ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
  have hXXi : Xm * Xim = 1 := gl_mul_inv X
  have hXiX : Xim * Xm = 1 := gl_inv_mul X
  have hCnorm : Kraus.IsNormal C := by
    obtain ⟨L, hL, hInj⟩ := hA
    refine ⟨L, hL, ?_⟩
    rw [Kraus.IsNBlkInjective, eq_top_iff]
    have hmap : ∀ Y ∈ Kraus.wordSpan A L, Xm * Y * Xim ∈ Kraus.wordSpan C L := by
      intro Y hY
      rw [Kraus.wordSpan] at hY ⊢
      induction hY using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨σ, rfl⟩ := hy
        have hcw : Kraus.evalWord C (List.ofFn σ) =
            c ^ L • (Xm * Kraus.evalWord A (List.ofFn σ) * Xim) := by
          simpa only [List.length_ofFn, Xm, Xim] using evalWord_smul_conj A C X c hAC (List.ofFn σ)
        have heq : Xm * Kraus.evalWord A (List.ofFn σ) * Xim =
            (c ^ L)⁻¹ • Kraus.evalWord C (List.ofFn σ) := by
          rw [hcw, smul_smul, inv_mul_cancel₀ (pow_ne_zero L hc), one_smul]
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
      | zero =>
        simp only [Matrix.mul_zero, Matrix.zero_mul, Submodule.zero_mem]
      | add y₁ y₂ _ _ ih₁ ih₂ =>
        rw [Matrix.mul_add, Matrix.add_mul]
        exact Submodule.add_mem _ ih₁ ih₂
      | smul a y _ ih =>
        rw [Matrix.mul_smul, Matrix.smul_mul]
        exact Submodule.smul_mem _ a ih
    intro Z _
    have hmem : Xim * Z * Xm ∈ Kraus.wordSpan A L := by
      rw [hInj]; exact Submodule.mem_top
    have hZ : Xm * (Xim * Z * Xm) * Xim = Z := by
      simp only [Matrix.mul_assoc, hXXi, Matrix.mul_one]
      rw [← Matrix.mul_assoc Xm Xim Z, hXXi, Matrix.one_mul]
    rw [← hZ]
    exact hmap _ hmem
  have hinvC : ∀ g, FixesMPV (F.tensor g) C := fun g ↦
    fixesMPV_of_gaugePhaseEquiv (F.tensor g) ⟨X, c, hc, hAC⟩ (hinvA g)
  let cd : ActionData F C :=
    { V := fun g ↦ Xm * ad.V g * idKron (F.bondDim g) Xim
      W := fun g ↦ idKron (F.bondDim g) Xm * ad.W g * Xim
      isReduction := fun g ↦ by
        rw [MPTensor.IsReduction.iff_forall_evalWord]
        intro w
        rw [evalWord_actTensor_smul_conj (F.tensor g) A C X c hAC w,
          evalWord_smul_conj A C X c hAC w]
        simp only [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        have hL : idKron (F.bondDim g) Xim * idKron (F.bondDim g) Xm = 1 := by
          rw [idKron_mul, hXiX, idKron_one]
        calc Xm * ad.V g * idKron (F.bondDim g) Xim *
              (idKron (F.bondDim g) Xm * Kraus.evalWord (actTensor (F.tensor g) A) w *
                idKron (F.bondDim g) Xim) *
              (idKron (F.bondDim g) Xm * ad.W g * Xim)
            = Xm * ad.V g * (idKron (F.bondDim g) Xim * idKron (F.bondDim g) Xm) *
              Kraus.evalWord (actTensor (F.tensor g) A) w *
              (idKron (F.bondDim g) Xim * idKron (F.bondDim g) Xm) * ad.W g * Xim := by
                simp only [Matrix.mul_assoc]
          _ = Xm * (ad.V g * Kraus.evalWord (actTensor (F.tensor g) A) w * ad.W g) * Xim := by
                simp only [hL, Matrix.mul_one, Matrix.mul_assoc]
          _ = Xm * Kraus.evalWord A w * Xim := by rw [(ad.isReduction g).evalWord w] }
  refine ⟨cd, fun g h ↦ ?_⟩
  have hactV : cd.actV g h = Xm * ad.actV g h * idKron (F.bondDim g * F.bondDim h) Xim := by
    simp only [ActionData.actV, cd]
    have h1 : idKron (F.bondDim g) Xim *
        idKron (F.bondDim g) (Xm * ad.V h * idKron (F.bondDim h) Xim) =
        idKron (F.bondDim g) (ad.V h) * idKron (F.bondDim g) (idKron (F.bondDim h) Xim) := by
      rw [idKron_mul, idKron_mul]
      congr 1
      simp only [← Matrix.mul_assoc, hXiX, Matrix.one_mul]
    calc Xm * ad.V g * idKron (F.bondDim g) Xim *
          idKron (F.bondDim g) (Xm * ad.V h * idKron (F.bondDim h) Xim) *
          mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h) D
        = Xm * ad.V g * (idKron (F.bondDim g) Xim *
            idKron (F.bondDim g) (Xm * ad.V h * idKron (F.bondDim h) Xim)) *
          mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h) D := by
          simp only [Matrix.mul_assoc]
      _ = Xm * ad.V g * idKron (F.bondDim g) (ad.V h) *
          (idKron (F.bondDim g) (idKron (F.bondDim h) Xim) *
            mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h) D) := by
          rw [h1]; simp only [Matrix.mul_assoc]
      _ = Xm * ad.V g * idKron (F.bondDim g) (ad.V h) *
          (mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h) D *
            idKron (F.bondDim g * F.bondDim h) Xim) := by
          rw [← assocInv_mul_idKron]
      _ = Xm * (ad.V g * idKron (F.bondDim g) (ad.V h) *
            mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h) D) *
          idKron (F.bondDim g * F.bondDim h) Xim := by
          simp only [Matrix.mul_assoc]
  have hfuseV : cd.fuseV fd g h =
      Xm * ad.fuseV fd g h * idKron (F.bondDim g * F.bondDim h) Xim := by
    simp only [ActionData.fuseV, cd, Matrix.mul_assoc]
    rw [← kronId_mul_idKron (fd.V g h) Xim]
  have hprop : MPTensor.IsDressedProportional
      (actTensor (mulTensor (F.tensor g) (F.tensor h)) C)
      (cd.actV g h) (cd.fuseV fd g h)
      (PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) () g h).val := by
    obtain ⟨N₀, hN₀⟩ := ad.isDressedProportional_lSymbol (fd := fd) hA hinvA () g h
    refine ⟨N₀, fun w hw ↦ ?_⟩
    rw [hactV, hfuseV,
      evalWord_actTensor_smul_conj (mulTensor (F.tensor g) (F.tensor h)) A C X c hAC w]
    simp only [Matrix.mul_smul]
    rw [smul_comm]
    congr 1
    have hL : idKron (F.bondDim g * F.bondDim h) Xim *
        idKron (F.bondDim g * F.bondDim h) Xm = 1 := by
      rw [idKron_mul, hXiX, idKron_one]
    calc Xm * ad.actV g h * idKron (F.bondDim g * F.bondDim h) Xim *
          (idKron (F.bondDim g * F.bondDim h) Xm *
            Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) A) w *
            idKron (F.bondDim g * F.bondDim h) Xim)
        = Xm * (ad.actV g h *
            Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) A) w) *
          idKron (F.bondDim g * F.bondDim h) Xim := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (idKron _ Xim) (idKron _ Xm), hL, Matrix.one_mul]
      _ = Xm * ((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) () g h).val •
            (ad.fuseV fd g h *
              Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) A) w)) *
          idKron (F.bondDim g * F.bondDim h) Xim := by rw [hN₀ w hw]
      _ = (PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) () g h).val •
          (Xm * ad.fuseV fd g h * idKron (F.bondDim g * F.bondDim h) Xim *
          (idKron (F.bondDim g * F.bondDim h) Xm *
            Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) A) w *
            idKron (F.bondDim g * F.bondDim h) Xim)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (idKron _ Xim) (idKron _ Xm), hL, Matrix.one_mul]
  exact Units.ext
    (ActionData.eq_lSymbol_of_isDressedProportional fd cd hCnorm hD hinvC g h hprop).symm

/-- The right boundary paired with `ActionData.actV g h`. -/
def actW {G : Type} [Group G] {α : Type*} [Fintype α] {D : ℕ} {F : GroupFamily G α}
    {A : MPTensor α (Fin D)} (ad : ActionData F A) (g h : G) :
    Matrix (Fin (F.bondDim g * F.bondDim h * D)) (Fin D) ℂ :=
  mulTensorAssocMatrix (F.bondDim g) (F.bondDim h) D *
    (idKron (F.bondDim g) (ad.W h) * ad.W g)

/-- The right boundary paired with `ActionData.fuseV fd g h`. -/
def fuseW {G : Type} [Group G] {α : Type*} [Fintype α] {D : ℕ} {F : GroupFamily G α}
    {A : MPTensor α (Fin D)} (fd : FusionData F) (ad : ActionData F A) (g h : G) :
    Matrix (Fin (F.bondDim g * F.bondDim h * D)) (Fin D) ℂ :=
  kronId (fd.W g h) D * ad.W (g * h)

/-- `(ad.actV g h, actW ad g h)` is a reduction of `(O_g O_h) · A` onto `A`. -/
theorem isReduction_actV_actW {G : Type} [Group G] {α : Type*} [Fintype α] {D : ℕ}
    {F : GroupFamily G α} {A : MPTensor α (Fin D)} (ad : ActionData F A) (g h : G) :
    MPTensor.IsReduction (actTensor (mulTensor (F.tensor g) (F.tensor h)) A) A
      (ad.actV g h) (actW ad g h) :=
  (((ad.isReduction h).actTensor_idKron (F.tensor g)).trans
    (ad.isReduction g)).actTensor_assoc_left

/-- `(ad.fuseV fd g h, fuseW fd ad g h)` is a reduction of `(O_g O_h) · A` onto `A`. -/
theorem isReduction_fuseV_fuseW {G : Type} [Group G] {α : Type*} [Fintype α] {D : ℕ}
    {F : GroupFamily G α} {A : MPTensor α (Fin D)} (fd : FusionData F) (ad : ActionData F A)
    (g h : G) :
    MPTensor.IsReduction (actTensor (mulTensor (F.tensor g) (F.tensor h)) A) A
      (ad.fuseV fd g h) (fuseW fd ad g h) :=
  (((fd.isReduction g h)).actTensor_kronId A).trans (ad.isReduction (g * h))

/-- Right-dressed proportionality for `(actW, fuseW)` on words longer than twice the ambient
action bond dimension, with exact inverse scalar `(ad.lSymbol fd () g h)⁻¹`. -/
theorem evalWord_mul_actW_eq_inv_lSymbol_smul
    {G : Type} [Group G] {α : Type*} [Fintype α] {D : ℕ} {F : GroupFamily G α}
    {A : MPTensor α (Fin D)} (fd : FusionData F) (ad : ActionData F A)
    (hA : Kraus.IsNormal A) (hD : 0 < D) (hinv : ∀ g, FixesMPV (F.tensor g) A)
    (g h : G) (w : List α) (hw : 2 * (F.bondDim g * F.bondDim h * D) < w.length) :
    Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) A) w * actW ad g h =
      ((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) () g h).val⁻¹) •
        (Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) A) w *
          fuseW fd ad g h) := by
  have hr1 := isReduction_actV_actW ad g h
  have hr2 := isReduction_fuseV_fuseW fd ad g h
  have hSame : MPTensor.SameMPV₂Pos (actTensor (mulTensor (F.tensor g) (F.tensor h)) A) A :=
    ((hinv g).mulTensor (hinv h)).sameMPV₂Pos_actTensor (MPTensor.SameMPV₂Pos.refl A)
  obtain ⟨z, _, hwords⟩ := hr1.exists_boundary_dressed_proportional hr2 hA
    (hr1.bondDim_isReductionResidualNilpotencyBound hSame)
    (hr2.bondDim_isReductionResidualNilpotencyBound hSame)
  have hrel : MPTensor.IsDressedProportional
      (actTensor (mulTensor (F.tensor g) (F.tensor h)) A) (ad.actV g h) (ad.fuseV fd g h) z :=
    ⟨2 * (F.bondDim g * F.bondDim h * D) + 1, fun u hu ↦ (hwords u (by omega)).1⟩
  have hz : z = (PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) () g h).val :=
    ActionData.eq_lSymbol_of_isDressedProportional fd ad hA hD hinv g h hrel
  simpa only [hz] using (hwords w hw).2

end GaugeAndRightDressed

section SpectralActionReduction

/-- The trace-dual of the rectangular mixed transfer operator `Kraus.mixedMapLM A B`,
sending `Y ↦ ∑ i, (B i)ᴴ * Y * A i`. -/
def mixedAdjMapLM {α : Type*} [Fintype α] {D₁ D₂ : ℕ}
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) :
    Matrix (Fin D₂) (Fin D₁) ℂ →ₗ[ℂ] Matrix (Fin D₂) (Fin D₁) ℂ :=
  Kraus.mixedMapLM (fun i ↦ (B i)ᴴ) (fun i ↦ (A i)ᴴ)

/-- Evaluation formula for `mixedAdjMapLM A B`. -/
@[simp]
theorem mixedAdjMapLM_apply {α : Type*} [Fintype α] {D₁ D₂ : ℕ}
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) (Y : Matrix (Fin D₂) (Fin D₁) ℂ) :
    mixedAdjMapLM A B Y = ∑ i : α, (B i)ᴴ * Y * A i := by
  simp only [mixedAdjMapLM, Kraus.mixedMapLM_apply, Matrix.conjTranspose_conjTranspose]

/-- Bilinear trace duality between `Kraus.mixedMapLM A B` and `mixedAdjMapLM A B`. -/
theorem trace_mul_mixedMapLM {α : Type*} [Fintype α] {D₁ D₂ : ℕ}
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (Y : Matrix (Fin D₂) (Fin D₁) ℂ) (X : Matrix (Fin D₁) (Fin D₂) ℂ) :
    Matrix.trace (Y * Kraus.mixedMapLM A B X) = Matrix.trace (mixedAdjMapLM A B Y * X) := by
  simp only [Kraus.mixedMapLM_apply, mixedAdjMapLM_apply, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc Matrix.trace (Y * (A i * X * (B i)ᴴ))
      = Matrix.trace (Y * A i * X * (B i)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((B i)ᴴ * (Y * A i) * X) := by
          rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = Matrix.trace ((B i)ᴴ * Y * A i * X) := by simp only [Matrix.mul_assoc]

/-- The trace-dual `mixedAdjMapLM A B` has the exact same characteristic polynomial as
`Kraus.mixedMapLM A B`. -/
theorem mixedAdjMapLM_charpoly_eq {α : Type*} [Fintype α] {D₁ D₂ : ℕ}
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) :
    (mixedAdjMapLM A B).charpoly = (Kraus.mixedMapLM A B).charpoly := by
  classical
  let b₁ := Matrix.stdBasis ℂ (Fin D₁) (Fin D₂)
  let b₂ := (Matrix.stdBasis ℂ (Fin D₂) (Fin D₁)).reindex (Equiv.prodComm (Fin D₂) (Fin D₁))
  have hmat : LinearMap.toMatrix b₂ b₂ (mixedAdjMapLM A B) =
      (LinearMap.toMatrix b₁ b₁ (Kraus.mixedMapLM A B))ᵀ := by
    ext ⟨r, s⟩ ⟨p, q⟩
    have hb₁ : ∀ i j, b₁ (i, j) = Matrix.single i j (1 : ℂ) :=
      fun i j ↦ Matrix.stdBasis_eq_single (R := ℂ) i j
    have hb₂ : ∀ i j, b₂ (i, j) = Matrix.single j i (1 : ℂ) := fun i j ↦ by
      simp only [b₂, Module.Basis.reindex_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
        Prod.swap_prod_mk, Matrix.stdBasis_eq_single]
    have htr := trace_mul_mixedMapLM A B (Matrix.single q p (1 : ℂ)) (Matrix.single r s (1 : ℂ))
    have hL : Matrix.trace (Matrix.single q p (1 : ℂ) *
        Kraus.mixedMapLM A B (Matrix.single r s (1 : ℂ))) =
        (Kraus.mixedMapLM A B (Matrix.single r s (1 : ℂ))) p q := by
      rw [Matrix.trace_mul_comm, Matrix.trace_mul_single]
      simp
    have hR : Matrix.trace (mixedAdjMapLM A B (Matrix.single q p (1 : ℂ)) *
        Matrix.single r s (1 : ℂ)) =
        (mixedAdjMapLM A B (Matrix.single q p (1 : ℂ))) s r := by
      rw [Matrix.trace_mul_single]
      simp
    have hM₁ : LinearMap.toMatrix b₁ b₁ (Kraus.mixedMapLM A B) (p, q) (r, s) =
        (Kraus.mixedMapLM A B (Matrix.single r s (1 : ℂ))) p q := by
      rw [LinearMap.toMatrix_apply, hb₁]
      change (Matrix.stdBasis ℂ (Fin D₁) (Fin D₂)).repr
        (Kraus.mixedMapLM A B (Matrix.single r s (1 : ℂ))) (p, q) = _
      simp [Matrix.stdBasis, Matrix.sum_apply]
    have hM₂ : LinearMap.toMatrix b₂ b₂ (mixedAdjMapLM A B) (r, s) (p, q) =
        (mixedAdjMapLM A B (Matrix.single q p (1 : ℂ))) s r := by
      rw [LinearMap.toMatrix_apply, hb₂]
      change ((Matrix.stdBasis ℂ (Fin D₂) (Fin D₁)).reindex
        (Equiv.prodComm (Fin D₂) (Fin D₁))).repr
        (mixedAdjMapLM A B (Matrix.single q p (1 : ℂ))) (r, s) = _
      simp [Matrix.stdBasis, Matrix.sum_apply]
    rw [Matrix.transpose_apply, hM₁, hM₂, ← hL, ← hR, htr]
  rw [← LinearMap.charpoly_toMatrix (mixedAdjMapLM A B) b₂,
    ← LinearMap.charpoly_toMatrix (Kraus.mixedMapLM A B) b₁, hmat, Matrix.charpoly_transpose]

/-- Word-sum expansion for iterates of `mixedAdjMapLM A B`. -/
theorem mixedAdjMapLM_pow_apply {α : Type*} [Fintype α] {D₁ D₂ : ℕ}
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) (N : ℕ)
    (Y : Matrix (Fin D₂) (Fin D₁) ℂ) :
    ((mixedAdjMapLM A B) ^ N) Y =
      ∑ σ : Fin N → α,
        (Kraus.evalWord B (List.ofFn σ))ᴴ * Y * Kraus.evalWord A (List.ofFn σ) := by
  classical
  induction N generalizing Y with
  | zero => simp [Finset.univ_unique]
  | succ n ih =>
    rw [pow_succ]
    change ((mixedAdjMapLM A B) ^ n) (mixedAdjMapLM A B Y) = _
    rw [ih]
    simp only [mixedAdjMapLM_apply, Matrix.mul_sum, Matrix.sum_mul]
    rw [Finset.sum_comm]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)).sum_comp]
    rw [Fintype.sum_prod_type]
    congr 1
    funext i
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hcons : (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)) (i, τ) = Fin.cons i τ := rfl
    simp only [hcons, List.ofFn_cons, Kraus.evalWord_cons, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]

/-- Power iteration of any finite-dimensional complex operator with algebraically simple
eigenvalue one and all other eigenvalues strictly inside the open unit disk converges to its
rank-one spectral projection `x ↦ φ x • R`. -/
theorem tendsto_pow_rankOne_of_simpleEigenvalue_one
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (M : V →ₗ[ℂ] V) (hSimple : M.charpoly.rootMultiplicity 1 = 1)
    (hSpec : ∀ z : ℂ, Module.End.HasEigenvalue M z → z ≠ 1 → ‖z‖ < 1)
    {R : V} (hMR : M R = R) {φ : V →ₗ[ℂ] ℂ} (hφM : φ.comp M = φ) (hpair : φ R = 1) (x : V) :
    Tendsto (fun n : ℕ ↦ (M ^ n) x) atTop (𝓝 (φ x • R)) := by
  have hRne : R ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hpair
    exact zero_ne_one hpair
  have : Nontrivial V := ⟨⟨R, 0, hRne⟩⟩
  let P : V →ₗ[ℂ] V := φ.smulRight R
  let Q : V →ₗ[ℂ] V := M - P
  have hPP : P * P = P := by
    ext v
    change φ (φ v • R) • R = φ v • R
    rw [map_smul, hpair, smul_eq_mul, mul_one]
  have hMP : M * P = P := by
    ext v
    change M (φ v • R) = φ v • R
    rw [map_smul, hMR]
  have hPM : P * M = P := by
    ext v
    change φ (M v) • R = φ v • R
    rw [show φ (M v) = φ v from DFunLike.congr_fun hφM v]
  have hQP : Q * P = 0 := by
    change (M - P) * P = 0
    rw [sub_mul, hMP, hPP, sub_self]
  have hPQ : P * Q = 0 := by
    change P * (M - P) = 0
    rw [mul_sub, hPM, hPP, sub_self]
  have hpow : ∀ n : ℕ, 1 ≤ n → M ^ n = P + Q ^ n := by
    intro n hn
    cases n with
    | zero => omega
    | succ m =>
      induction m with
      | zero =>
        simp only [Nat.zero_add, pow_one, Q, add_sub_cancel]
      | succ k ih =>
        have hk : 1 ≤ k + 1 := by omega
        calc M ^ (k + 1 + 1)
            = M ^ (k + 1) * M := pow_succ M (k + 1)
          _ = (P + Q ^ (k + 1)) * (P + Q) := by rw [ih hk]; simp only [Q, add_sub_cancel]
          _ = P * P + P * Q + Q ^ (k + 1) * P + Q ^ (k + 1) * Q := by noncomm_ring
          _ = P + Q ^ (k + 1 + 1) := by
              have hQkP : Q ^ (k + 1) * P = 0 := by
                rw [pow_succ, mul_assoc, hQP, mul_zero]
              rw [hPP, hPQ, hQkP, add_zero, add_zero, ← pow_succ]
  have hQev : ∀ ν : ℂ, Module.End.HasEigenvalue Q ν → ‖ν‖ < 1 := by
    intro ν hν
    obtain ⟨v, hv_mem, hv_ne⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hν
    have hQv : Q v = ν • v := Module.End.mem_eigenspace_iff.mp hv_mem
    have hφQ : φ (Q v) = 0 := by
      change φ (M v - φ v • R) = 0
      rw [map_sub, map_smul, hpair, smul_eq_mul, mul_one,
        show φ (M v) = φ v from DFunLike.congr_fun hφM v, sub_self]
    rw [hQv, map_smul, smul_eq_mul] at hφQ
    by_cases hν0 : ν = 0
    · simp [hν0]
    · have hφv : φ v = 0 := (mul_eq_zero.mp hφQ).resolve_left hν0
      have hMv : M v = ν • v := by
        have hPv : P v = 0 := by change φ v • R = 0; rw [hφv, zero_smul]
        calc M v = Q v + P v := by change M v = (M v - P v) + P v; abel
          _ = ν • v := by rw [hQv, hPv, add_zero]
      have hν_ev : Module.End.HasEigenvalue M ν :=
        Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hMv, hv_ne⟩
      have hν1 : ν ≠ 1 := by
        intro h1
        subst h1
        rw [one_smul] at hMv
        have hv_gen : v ∈ Module.End.maxGenEigenspace M 1 :=
          Module.End.eigenspace_le_maxGenEigenspace
            (Module.End.mem_eigenspace_iff.mpr (by simpa only [one_smul] using hMv))
        rw [← LinearMap.span_singleton_eq_maxGenEigenspace_one_of_simple M R hRne hMR hSimple]
          at hv_gen
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_gen
        rw [map_smul, hpair, smul_eq_mul, mul_one] at hφv
        exact hv_ne (by rw [hφv, zero_smul])
      exact hSpec ν hν_ev hν1
  have hQrad : spectralRadius ℂ ((Module.End.toContinuousLinearMap V) Q) < 1 :=
    spectralRadius_lt_one_of_eigenvalues_lt_one Q hQev
  have hQtend : Tendsto (fun n : ℕ ↦ (((Module.End.toContinuousLinearMap V) Q) ^ n) x)
      atTop (𝓝 0) := by
    have h0 := pow_tendsto_zero_of_spectralRadius_lt_one
      ((Module.End.toContinuousLinearMap V) Q) hQrad
    have h1 := (ContinuousLinearMap.apply ℂ V x).continuous.continuousAt.tendsto.comp h0
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, map_zero] using h1
  have hsum : Tendsto (fun n : ℕ ↦ P x + (Q ^ n) x) atTop (𝓝 (P x + 0)) := by
    refine tendsto_const_nhds.add ?_
    refine hQtend.congr fun n ↦ ?_
    have heq : ((Module.End.toContinuousLinearMap V) Q) ^ n =
        (Module.End.toContinuousLinearMap V) (Q ^ n) :=
      (map_pow (Module.End.toContinuousLinearMap V) Q n).symm
    rw [heq]
    rfl
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hpow n hn]
  rfl

open scoped Matrix.Norms.Frobenius in
/-- Spectral action reduction: for any normal unital `F`-invariant tensor `A` with simple
eigenvalue one, non-unit transfer spectrum strictly inside the unit disk, and faithful stationary
density `ρ`, there exists `ActionData F A` whose right caps `W g` are fixed points of
`Kraus.mixedMapLM (actTensor (F.tensor g) A) A` and whose weighted left caps `ρ * V g` are fixed
points of `mixedAdjMapLM (actTensor (F.tensor g) A) A`. -/
theorem exists_spectral_actionData
    {G : Type} [Group G] {α : Type*} [Fintype α] {D : ℕ} [NeZero D]
    {F : GroupFamily G α} {A : MPTensor α (Fin D)}
    (hA : Kraus.IsNormal A) (hAU : Kraus.IsUnital A)
    (hSimple : (Kraus.transferMap A).charpoly.rootMultiplicity 1 = 1)
    (hSpec : ∀ z ∈ spectrum ℂ (Kraus.transferMap A), z ≠ 1 → ‖z‖ < 1)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) (hρTr : ρ.trace = 1)
    (hρFix : Kraus.adjointMap A ρ = ρ)
    (hinv : ∀ g, FixesMPV (F.tensor g) A) :
    ∃ ad : ActionData F A, ∀ g : G,
      Kraus.mixedMapLM (actTensor (F.tensor g) A) A (ad.W g) = ad.W g ∧
      mixedAdjMapLM (actTensor (F.tensor g) A) A (ρ * ad.V g) = ρ * ad.V g ∧
      Matrix.trace ((ρ * ad.V g) * ad.W g) = 1 := by
  classical
  have hD : 0 < D := NeZero.pos D
  obtain ⟨ad₀⟩ := nonempty_actionData (F := F) hA hD hinv
  have hρInvMul : ρ⁻¹ * ρ = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hρ.isUnit)
  have hρMulInv : ρ * ρ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hρ.isUnit)
  have hSpec_ev : ∀ z : ℂ, Module.End.HasEigenvalue (Kraus.transferMap A) z → z ≠ 1 → ‖z‖ < 1 :=
    fun z hz h1 ↦ hSpec z (Module.End.hasEigenvalue_iff_mem_spectrum.mp hz) h1
  have hperG : ∀ g : G, ∃ (V : Matrix (Fin D) (Fin (F.bondDim g * D)) ℂ)
      (W : Matrix (Fin (F.bondDim g * D)) (Fin D) ℂ),
      MPTensor.IsReduction (actTensor (F.tensor g) A) A V W ∧
      Kraus.mixedMapLM (actTensor (F.tensor g) A) A W = W ∧
      mixedAdjMapLM (actTensor (F.tensor g) A) A (ρ * V) = ρ * V ∧
      Matrix.trace ((ρ * V) * W) = 1 := by
    intro g
    let _ : NeZero (F.bondDim g) := ⟨(F.bondDim_pos g).ne'⟩
    let T := F.tensor g
    let B := actTensor T A
    let M := Kraus.mixedMapLM B A
    let Madj := mixedAdjMapLM B A
    have hMmult : ∀ z : ℂ, z ≠ 0 →
        M.charpoly.rootMultiplicity z = (Kraus.transferMap A).charpoly.rootMultiplicity z :=
      fun z hz ↦ mixedMapLM_actTensor_charpoly_rootMultiplicity_eq T A (hinv g) hz
    have hMsimple : M.charpoly.rootMultiplicity 1 = 1 := by
      rw [hMmult 1 one_ne_zero, hSimple]
    have hMadj_char : Madj.charpoly = M.charpoly := mixedAdjMapLM_charpoly_eq B A
    have hMadj_simple : Madj.charpoly.rootMultiplicity 1 = 1 := by
      rw [hMadj_char, hMsimple]
    have hMspec : ∀ z : ℂ, Module.End.HasEigenvalue M z → z ≠ 1 → ‖z‖ < 1 := by
      intro z hz h1
      by_cases hz0 : z = 0
      · simp [hz0]
      · have hpos : 0 < M.charpoly.rootMultiplicity z := by
          rw [Polynomial.rootMultiplicity_pos M.charpoly_monic.ne_zero]
          exact (Module.End.hasEigenvalue_iff_isRoot_charpoly M z).mp hz
        rw [hMmult z hz0] at hpos
        have hroot : (Kraus.transferMap A).charpoly.IsRoot z :=
          (Polynomial.rootMultiplicity_pos (Kraus.transferMap A).charpoly_monic.ne_zero).mp hpos
        exact hSpec_ev z ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ z).mpr hroot) h1
    have hMadj_spec : ∀ z : ℂ, Module.End.HasEigenvalue Madj z → z ≠ 1 → ‖z‖ < 1 := by
      intro z hz h1
      have hroot : M.charpoly.IsRoot z := by
        rw [← hMadj_char]
        exact (Module.End.hasEigenvalue_iff_isRoot_charpoly Madj z).mp hz
      exact hMspec z ((Module.End.hasEigenvalue_iff_isRoot_charpoly M z).mpr hroot) h1
    have hM_ev1 : Module.End.HasEigenvalue M 1 := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
        ← Polynomial.rootMultiplicity_pos M.charpoly_monic.ne_zero, hMsimple]
      exact Nat.zero_lt_one
    have hMadj_ev1 : Module.End.HasEigenvalue Madj 1 := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, hMadj_char]
      exact (Module.End.hasEigenvalue_iff_isRoot_charpoly M 1).mp hM_ev1
    obtain ⟨R, hR_mem, hR_ne⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hM_ev1
    have hMR : M R = R := by simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp hR_mem
    obtain ⟨L₀, hL₀_mem, hL₀_ne⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hMadj_ev1
    have hMadjL₀ : Madj L₀ = L₀ := by
      simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp hL₀_mem
    let φ₀ : Matrix (Fin (F.bondDim g * D)) (Fin D) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun X ↦ Matrix.trace (L₀ * X)
        map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }
    have hφ₀_ne : φ₀ ≠ 0 := by
      intro h0
      have htr : Matrix.trace (L₀ * L₀ᴴ) = 0 := by
        simpa only [φ₀, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] using
          DFunLike.congr_fun h0 L₀ᴴ
      have hsq : ∑ i, ∑ j, ‖L₀ i j‖ ^ 2 = 0 := by
        have hre := congrArg Complex.re htr
        simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.normSq_apply, Complex.norm_mul_self_eq_normSq, pow_two, mul_neg,
          sub_neg_eq_add, Complex.zero_re] using hre
      apply hL₀_ne
      ext i j
      have hi : ∑ j', ‖L₀ i j'‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
          hsq i (Finset.mem_univ i)
      have hij : ‖L₀ i j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hi j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
    have hφ₀M : φ₀.comp M = φ₀ := by
      ext X
      change Matrix.trace (L₀ * M X) = Matrix.trace (L₀ * X)
      rw [trace_mul_mixedMapLM, hMadjL₀]
    have hpair0 : Matrix.trace (L₀ * R) ≠ 0 :=
      simpleEigenvalue_one_pairing_ne_zero M hMsimple hR_ne hMR hφ₀_ne hφ₀M
    let L : Matrix (Fin D) (Fin (F.bondDim g * D)) ℂ := (Matrix.trace (L₀ * R))⁻¹ • L₀
    have hMadjL : Madj L = L := by rw [map_smul, hMadjL₀]
    have hpair : Matrix.trace (L * R) = 1 := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hpair0]
    let φ : Matrix (Fin (F.bondDim g * D)) (Fin D) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun X ↦ Matrix.trace (L * X)
        map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }
    have hφM : φ.comp M = φ := by
      ext X
      change Matrix.trace (L * M X) = Matrix.trace (L * X)
      rw [trace_mul_mixedMapLM, hMadjL]
    let ψ : Matrix (Fin D) (Fin (F.bondDim g * D)) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun Y ↦ Matrix.trace (Y * R)
        map_add' := fun X Y ↦ by rw [Matrix.add_mul, Matrix.trace_add]
        map_smul' := fun c X ↦ by rw [Matrix.smul_mul, Matrix.trace_smul]; rfl }
    have hψM : ψ.comp Madj = ψ := by
      ext Y
      change Matrix.trace (Madj Y * R) = Matrix.trace (Y * R)
      rw [← trace_mul_mixedMapLM, hMR]
    let Wtilde : Matrix (Fin (F.bondDim g * D)) (Fin D) ℂ := φ (ad₀.W g) • R
    let Ltilde : Matrix (Fin D) (Fin (F.bondDim g * D)) ℂ := ψ (ρ * ad₀.V g) • L
    have hWtend : Tendsto (fun n : ℕ ↦ (M ^ n) (ad₀.W g)) atTop (𝓝 Wtilde) :=
      tendsto_pow_rankOne_of_simpleEigenvalue_one M hMsimple hMspec hMR hφM hpair (ad₀.W g)
    have hLtend : Tendsto (fun n : ℕ ↦ (Madj ^ n) (ρ * ad₀.V g)) atTop (𝓝 Ltilde) :=
      tendsto_pow_rankOne_of_simpleEigenvalue_one Madj hMadj_simple hMadj_spec hMadjL hψM hpair
        (ρ * ad₀.V g)
    have hconst : ∀ (n : ℕ) (u : List α),
        ((Madj ^ n) (ρ * ad₀.V g)) * Kraus.evalWord B u * ((M ^ n) (ad₀.W g)) =
          ρ * Kraus.evalWord A u := by
      intro n u
      rw [mixedAdjMapLM_pow_apply, Kraus.mixedMapLM_pow_apply]
      have hleft_fix :
          ∑ σ : Fin n → α,
            (Kraus.evalWord A (List.ofFn σ))ᴴ * ρ * Kraus.evalWord A (List.ofFn σ) = ρ := by
        have h1 : mixedAdjMapLM A A ρ = ρ := by
          simpa only [mixedAdjMapLM_apply, Kraus.adjointMap_apply] using hρFix
        have h2 : ((mixedAdjMapLM A A) ^ n) ρ = ρ := by
          rw [Module.End.pow_apply]
          exact Function.iterate_fixed h1 n
        simpa only [mixedAdjMapLM_pow_apply] using h2
      have hright_fix :
          ∑ τ : Fin n → α,
            Kraus.evalWord A (List.ofFn τ) * (Kraus.evalWord A (List.ofFn τ))ᴴ = 1 := by
        have h1 : Kraus.mixedMapLM A A 1 = 1 := by
          simpa only [Kraus.mixedMapLM_self, Kraus.mapLM_apply] using
            Kraus.map_one_of_isUnital A hAU
        have h2 : ((Kraus.mixedMapLM A A) ^ n) 1 = 1 := by
          rw [Module.End.pow_apply]
          exact Function.iterate_fixed h1 n
        simpa only [Kraus.mixedMapLM_pow_apply, Matrix.mul_one] using h2
      calc (∑ σ : Fin n → α,
              (Kraus.evalWord A (List.ofFn σ))ᴴ * (ρ * ad₀.V g) *
                Kraus.evalWord B (List.ofFn σ)) *
            Kraus.evalWord B u *
            (∑ τ : Fin n → α,
              Kraus.evalWord B (List.ofFn τ) * ad₀.W g *
                (Kraus.evalWord A (List.ofFn τ))ᴴ)
          = ∑ τ : Fin n → α, ∑ σ : Fin n → α,
              (Kraus.evalWord A (List.ofFn σ))ᴴ * ρ *
                (ad₀.V g * Kraus.evalWord B (List.ofFn σ ++ u ++ List.ofFn τ) * ad₀.W g) *
                (Kraus.evalWord A (List.ofFn τ))ᴴ := by
            simp only [Matrix.sum_mul, Matrix.mul_sum, Kraus.evalWord_append, Matrix.mul_assoc]
        _ = ∑ τ : Fin n → α, ∑ σ : Fin n → α,
              ((Kraus.evalWord A (List.ofFn σ))ᴴ * ρ * Kraus.evalWord A (List.ofFn σ)) *
                Kraus.evalWord A u *
                (Kraus.evalWord A (List.ofFn τ) * (Kraus.evalWord A (List.ofFn τ))ᴴ) := by
            refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [(ad₀.isReduction g).evalWord (List.ofFn σ ++ u ++ List.ofFn τ),
              Kraus.evalWord_append, Kraus.evalWord_append]
            simp only [Matrix.mul_assoc]
        _ = (∑ σ : Fin n → α,
              (Kraus.evalWord A (List.ofFn σ))ᴴ * ρ * Kraus.evalWord A (List.ofFn σ)) *
            Kraus.evalWord A u *
            (∑ τ : Fin n → α,
              Kraus.evalWord A (List.ofFn τ) * (Kraus.evalWord A (List.ofFn τ))ᴴ) := by
            simp only [Matrix.sum_mul, Matrix.mul_sum]
        _ = ρ * Kraus.evalWord A u := by rw [hleft_fix, hright_fix, Matrix.mul_one]
    have hlim_word : ∀ u : List α,
        Ltilde * Kraus.evalWord B u * Wtilde = ρ * Kraus.evalWord A u := by
      intro u
      have hLentry : ∀ i k, Tendsto (fun n : ℕ ↦ ((Madj ^ n) (ρ * ad₀.V g)) i k)
          atTop (𝓝 (Ltilde i k)) := fun i k ↦ by
        let ev : Matrix (Fin D) (Fin (F.bondDim g * D)) ℂ →ₗ[ℂ] ℂ :=
          { toFun := fun X ↦ X i k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        exact (ev.continuous_of_finiteDimensional.tendsto Ltilde).comp hLtend
      have hWentry : ∀ l j, Tendsto (fun n : ℕ ↦ ((M ^ n) (ad₀.W g)) l j)
          atTop (𝓝 (Wtilde l j)) := fun l j ↦ by
        let ev : Matrix (Fin (F.bondDim g * D)) (Fin D) ℂ →ₗ[ℂ] ℂ :=
          { toFun := fun X ↦ X l j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        exact (ev.continuous_of_finiteDimensional.tendsto Wtilde).comp hWtend
      ext i j
      have hterm : Tendsto (fun n : ℕ ↦
          (((Madj ^ n) (ρ * ad₀.V g)) * Kraus.evalWord B u * ((M ^ n) (ad₀.W g))) i j)
          atTop (𝓝 ((Ltilde * Kraus.evalWord B u * Wtilde) i j)) := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        refine tendsto_finsetSum _ fun l _ ↦ tendsto_finsetSum _ fun k _ ↦ ?_
        exact ((hLentry i k).mul tendsto_const_nhds).mul (hWentry l j)
      exact tendsto_nhds_unique hterm
        (by simpa only [hconst] using (tendsto_const_nhds (x := (ρ * Kraus.evalWord A u) i j)))
    let Vtilde : Matrix (Fin D) (Fin (F.bondDim g * D)) ℂ := ρ⁻¹ * Ltilde
    have hρV : ρ * Vtilde = Ltilde := by
      simp only [Vtilde, ← Matrix.mul_assoc, hρMulInv, Matrix.one_mul]
    have hred : MPTensor.IsReduction B A Vtilde Wtilde := by
      rw [MPTensor.IsReduction.iff_forall_evalWord]
      intro u
      calc Vtilde * Kraus.evalWord B u * Wtilde
          = ρ⁻¹ * (Ltilde * Kraus.evalWord B u * Wtilde) := by simp only [Vtilde, Matrix.mul_assoc]
        _ = ρ⁻¹ * (ρ * Kraus.evalWord A u) := by rw [hlim_word u]
        _ = Kraus.evalWord A u := by rw [← Matrix.mul_assoc, hρInvMul, Matrix.one_mul]
    refine ⟨Vtilde, Wtilde, hred, ?_, ?_, ?_⟩
    · change M Wtilde = Wtilde
      simp only [Wtilde, map_smul, hMR]
    · change Madj (ρ * Vtilde) = ρ * Vtilde
      rw [hρV]
      simp only [Ltilde, map_smul, hMadjL]
    · rw [Matrix.mul_assoc, hred.1, Matrix.mul_one, hρTr]
  choose V W hred hWfix hVfix htr using hperG
  exact ⟨⟨V, W, hred⟩, fun g ↦ ⟨hWfix g, hVfix g, htr g⟩⟩

end SpectralActionReduction

end TNLean.MPS.LSymbolSpectralReduction
