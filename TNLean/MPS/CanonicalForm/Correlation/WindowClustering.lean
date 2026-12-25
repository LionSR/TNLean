/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Correlation.WindowCorrelator
public import TNLean.MPS.CanonicalForm.Correlation.DecayingCorrelations
import TNLean.MPS.CanonicalForm.Correlation.ObservableTransferBound
import TNLean.MPS.CanonicalForm.Correlation.CorrelatorFiniteSize
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Clustering of block observables in a normal matrix product state

For a normal tensor in the gauge `∑ (A^i)† A^i = 1`, `E_A(ρ) = ρ`, `ρ > 0`, `Tr ρ = 1`, the
connected correlation in the normalized vector `φ_N` of two operators `X`, `Y` of norm at
most `M` on windows of `w` consecutive sites, separated by `g` sites on one side and `h'`
sites on the other side of the ring, is at most `C (r^g + r^{h'})`, where `r < 1` is any
rate above `|λ₂|` and `C` depends on `A`, `r` and `M` but not on `w`, `g`, `h'` or `N`.

This is the second estimate of the chapter's proof of `thm:ldp_depth_lower_bound` (the
chapter's version of arXiv:2307.01696, Theorem 1): "the connected correlation in `φ_N` of
two operators of norm at most `4` on intervals separated by `g` and `g'` sites around the
ring is at most `C(r^g + r^{g'})`, with `C` and `r < 1` depending only on `A`". The
source's proof of Theorem 1 uses instead the approximation of `φ_N` by a product state
(arXiv:2307.01696, Lemma 1); see the chapter comment after `thm:ldp_depth_lower_bound`.

## Main results

* `inner_mpvState_placeAlong_chainWindow_offset`,
  `inner_mpvState_placeAlong_chainWindow_mul_offset`: the trace formulas for windows at an
  arbitrary offset, which make `φ_N` translation invariant on windows.
* `exists_norm_mpvConnectedCorrelator_sub_limitCorrelator_le`: the connected correlator on a finite
  ring differs from the limit correlator by at most `C r^{h'}`.
* `exists_norm_mpvExpectation_mul_sub_mul_le`: the clustering estimate.
-/

@[expose] public section

open scoped Matrix BigOperators InnerProductSpace Matrix.Norms.Operator ComplexOrder

namespace MPSTensor

variable {d D : ℕ}

/-! ### Trace formulas at an arbitrary offset -/

/-- The inserted transfer map of two windows, `E_{X_1 Y_{L+m+1}} = E_X E_A^m E_Y E_A^n`
on a chain of `L + m + L + n` sites (arXiv:2307.01696, Supplemental Material, proof of
Lemma 2, trace expansion of the correlator). -/
theorem physicalObservableTransfer_placeAlong_chainWindow_mul (A : MPSTensor d D) {L : ℕ}
    (m n : ℕ) (X Y : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    physicalObservableTransfer A (L + m + L + n)
        (ManyBody.placeAlong (X := fun _ ↦ Fin d)
            (ManyBody.chainWindow 0 (by omega : 0 + L ≤ L + m + L + n)) X *
          ManyBody.placeAlong (X := fun _ ↦ Fin d)
            (ManyBody.chainWindow (L + m) (by omega : L + m + L ≤ L + m + L + n)) Y) =
      physicalObservableTransfer A L X * Kraus.mapLM A ^ m *
        physicalObservableTransfer A L Y * Kraus.mapLM A ^ n := by
  rw [placeAlong_chainWindow_zero_eq_appendObservable,
    placeAlong_chainWindow_add_eq_appendObservable, appendObservable_mul, appendObservable_mul,
    appendObservable_mul, mul_one, mul_one, one_mul, mul_one,
    physicalObservableTransfer_appendObservable,
    physicalObservableTransfer_appendObservable, physicalObservableTransfer_appendObservable,
    physicalObservableTransfer_one, physicalObservableTransfer_one]

/-- **One window at any offset.** On a chain of `a + (L + n)` sites, the expectation of an
operator `X` on the window `a, …, a + L - 1` is `tr(E_X E_A^{n+a})`, independent of the
offset `a`. This is the translation invariance of the vectors `φ_N` of arXiv:2307.01696,
eq. (TI-MPS2), used in the chapter's proof of `thm:ldp_depth_lower_bound`. -/
theorem inner_mpvState_placeAlong_chainWindow_offset (A : MPSTensor d D) {L : ℕ}
    (a n : ℕ) (X : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    ⟪mpvState A (a + (L + n)),
        Matrix.toEuclideanLin (ManyBody.placeAlong (X := fun _ ↦ Fin d)
            (ManyBody.chainWindow a (by omega : a + L ≤ a + (L + n))) X)
          (mpvState A (a + (L + n)))⟫_ℂ =
      LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
        (physicalObservableTransfer A L X * Kraus.mapLM A ^ (n + a)) := by
  rw [placeAlong_chainWindow_add_right (p := a) (q := L + n) le_rfl]
  simp only [Nat.sub_self]
  rw [placeAlong_chainWindow_add_left (p := L) (q := n) (a := 0) (by omega),
    placeAlong_chainWindow_self,
    inner_mpvState_toEuclideanLin, physicalObservableTransfer_appendObservable,
    physicalObservableTransfer_appendObservable, physicalObservableTransfer_one,
    physicalObservableTransfer_one, LinearMap.trace_mul_comm, mul_assoc, ← pow_add]

/-- **Two windows at any offset.** On a chain of `a + (L + m + L + n)` sites, with `X` on
the window starting at `a` and `Y` on the window starting at `a + L + m`,
`⟨φ|X Y|φ⟩ = tr(E_X E_A^m E_Y E_A^{n+a})`. This is the trace expansion of arXiv:2307.01696,
Supplemental Material, proof of Lemma 2, at an arbitrary position on the ring, used in
the chapter's proof of `thm:ldp_depth_lower_bound`. -/
theorem inner_mpvState_placeAlong_chainWindow_mul_offset (A : MPSTensor d D) {L : ℕ}
    (a m n : ℕ) (X Y : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    ⟪mpvState A (a + (L + m + L + n)),
        Matrix.toEuclideanLin (ManyBody.placeAlong (X := fun _ ↦ Fin d)
            (ManyBody.chainWindow a (by omega : a + L ≤ a + (L + m + L + n))) X *
          ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow (a + (L + m))
            (by omega : a + (L + m) + L ≤ a + (L + m + L + n))) Y)
          (mpvState A (a + (L + m + L + n)))⟫_ℂ =
      LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
        (physicalObservableTransfer A L X * Kraus.mapLM A ^ m *
          physicalObservableTransfer A L Y * Kraus.mapLM A ^ (n + a)) := by
  rw [placeAlong_chainWindow_add_right (p := a) (q := L + m + L + n) (a := a) le_rfl,
    placeAlong_chainWindow_add_right (p := a) (q := L + m + L + n) (a := a + (L + m))
      (by omega)]
  simp only [Nat.sub_self, Nat.add_sub_cancel_left]
  rw [appendObservable_mul, one_mul, inner_mpvState_toEuclideanLin,
    physicalObservableTransfer_appendObservable, physicalObservableTransfer_one,
    physicalObservableTransfer_placeAlong_chainWindow_mul A, LinearMap.trace_mul_comm,
    pow_add]
  simp only [mul_assoc]

/-! ### Bounds on normalized expectations -/

/-- The normalized expectation of an operator is at most its operator norm. This bounds the
one-point values `e = ⟨𝒪_1⟩_φ` in the chapter's proof of `thm:ldp_depth_lower_bound` (the
chapter's version of arXiv:2307.01696, Supplemental Material, proof of Theorem 1). -/
theorem norm_mpvExpectation_le (A : MPSTensor d D) (N : ℕ)
    (O : Matrix (Cfg d N) (Cfg d N) ℂ) :
    ‖mpvExpectation A N O‖ ≤ ‖Matrix.toEuclideanCLM (n := Cfg d N) (𝕜 := ℂ) O‖ := by
  set u : MPVSpace (Fin d) N := ((‖mpvState A N‖ : ℂ)⁻¹) • mpvState A N
  have hu : ‖u‖ ≤ 1 := by
    simp only [u, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)
  have hO : Matrix.toEuclideanLin O u = Matrix.toEuclideanCLM (n := Cfg d N) (𝕜 := ℂ) O u :=
    rfl
  change ‖⟪u, Matrix.toEuclideanLin O u⟫_ℂ‖ ≤ _
  rw [hO]
  calc ‖⟪u, Matrix.toEuclideanCLM (n := Cfg d N) (𝕜 := ℂ) O u⟫_ℂ‖
      ≤ ‖u‖ * (‖Matrix.toEuclideanCLM (n := Cfg d N) (𝕜 := ℂ) O‖ * ‖u‖) :=
        (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ ≤ 1 * (‖Matrix.toEuclideanCLM (n := Cfg d N) (𝕜 := ℂ) O‖ * 1) := by
        gcongr
    _ = _ := by ring

/-! ### Translation invariance -/

/-- The numerator of the expectation of an operator `X` on the window `a, …, a + L - 1` of a
chain of `N` sites is `tr(E_X E_A^{N-L})`, independent of `a` (arXiv:2307.01696, Supplemental
Material, proof of Lemma 2, trace expansion). -/
theorem inner_mpvState_placeAlong_chainWindow_eq_trace (A : MPSTensor d D) {L N a : ℕ}
    (haL : a + L ≤ N) (X : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    ⟪mpvState A N, Matrix.toEuclideanLin
        (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow a haL) X)
        (mpvState A N)⟫_ℂ =
      LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
        (physicalObservableTransfer A L X * Kraus.mapLM A ^ (N - L)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = a + (L + n) := ⟨N - a - L, by omega⟩
  rw [inner_mpvState_placeAlong_chainWindow_offset A a n X]
  congr 3
  omega

/-- The numerator of the two-window expectation, with `X` on the window starting at `a` and
`Y` on the window starting at `a + L + m`, is `tr(E_X E_A^m E_Y E_A^{N-2L-m})`, independent of
`a` (arXiv:2307.01696, Supplemental Material, proof of Lemma 2, trace expansion). -/
theorem inner_mpvState_placeAlong_chainWindow_mul_eq_trace (A : MPSTensor d D) {L N a m : ℕ}
    (haL : a + (L + m + L) ≤ N) (X Y : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    ⟪mpvState A N, Matrix.toEuclideanLin
        (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow a (by omega)) X *
          ManyBody.placeAlong (X := fun _ ↦ Fin d)
            (ManyBody.chainWindow (a + (L + m)) (by omega)) Y) (mpvState A N)⟫_ℂ =
      LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
        (physicalObservableTransfer A L X * Kraus.mapLM A ^ m *
          physicalObservableTransfer A L Y * Kraus.mapLM A ^ (N - (L + m + L))) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = a + (L + m + L + n) := ⟨N - a - (L + m + L), by omega⟩
  rw [inner_mpvState_placeAlong_chainWindow_mul_offset A a m n X Y]
  congr 3
  omega

/-- **Translation invariance of one-window expectations** (arXiv:2307.01696, eq. (TI-MPS2):
the vectors `φ_N` are translation invariant). -/
theorem mpvExpectation_placeAlong_chainWindow_eq (A : MPSTensor d D) {L N a : ℕ}
    (haL : a + L ≤ N) (X : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    mpvExpectation A N
        (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow a haL) X) =
      mpvExpectation A N (ManyBody.placeAlong (X := fun _ ↦ Fin d)
        (ManyBody.chainWindow 0 (by omega : 0 + L ≤ N)) X) := by
  rw [mpvExpectation_eq_div, mpvExpectation_eq_div,
    inner_mpvState_placeAlong_chainWindow_eq_trace A haL,
    inner_mpvState_placeAlong_chainWindow_eq_trace A (by omega)]

/-- **Translation invariance of two-window expectations** (arXiv:2307.01696, eq. (TI-MPS2)). -/
theorem mpvExpectation_placeAlong_chainWindow_mul_eq (A : MPSTensor d D) {L N a m : ℕ}
    (haL : a + (L + m + L) ≤ N) (X Y : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    mpvExpectation A N
        (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow a (by omega)) X *
          ManyBody.placeAlong (X := fun _ ↦ Fin d)
            (ManyBody.chainWindow (a + (L + m)) (by omega)) Y) =
      mpvExpectation A N
        (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow 0 (by omega)) X *
          ManyBody.placeAlong (X := fun _ ↦ Fin d)
            (ManyBody.chainWindow (L + m) (by omega : L + m + L ≤ N)) Y) := by
  have h0 := inner_mpvState_placeAlong_chainWindow_mul_eq_trace A (a := 0) (m := m) (N := N)
    (by omega) X Y
  simp only [zero_add] at h0
  rw [mpvExpectation_eq_div, mpvExpectation_eq_div,
    inner_mpvState_placeAlong_chainWindow_mul_eq_trace A haL, h0]

/-- The connected correlation of two window operators is invariant under translating both
windows (arXiv:2307.01696, eq. (TI-MPS2)). -/
theorem mpvExpectation_mul_sub_mul_eq_mpvConnectedCorrelator (A : MPSTensor d D) {L N a m : ℕ}
    (haL : a + (L + m + L) ≤ N) (X Y : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    mpvExpectation A N
        (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow a (by omega)) X *
          ManyBody.placeAlong (X := fun _ ↦ Fin d)
            (ManyBody.chainWindow (a + (L + m)) (by omega)) Y) -
        mpvExpectation A N
            (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow a (by omega)) X) *
          mpvExpectation A N (ManyBody.placeAlong (X := fun _ ↦ Fin d)
            (ManyBody.chainWindow (a + (L + m)) (by omega : a + (L + m) + L ≤ N)) Y) =
      mpvConnectedCorrelator A N 0 (L + m) X Y := by
  rw [mpvConnectedCorrelator, mpvExpectation_placeAlong_chainWindow_mul_eq A haL,
    mpvExpectation_placeAlong_chainWindow_eq A (a := a) (by omega),
    mpvExpectation_placeAlong_chainWindow_eq A (a := a + (L + m)) (by omega),
    mpvExpectation_placeAlong_chainWindow_eq A (a := L + m) (by omega)]

/-! ### The clustering estimate -/

/-- A connected correlation of operators of norm at most `M` is at most `2M²`. -/
theorem norm_mpvExpectation_mul_sub_mul_le (A : MPSTensor d D) {N : ℕ}
    {O O' : Matrix (Cfg d N) (Cfg d N) ℂ} {M : ℝ}
    (hO : ‖Matrix.toEuclideanCLM (n := Cfg d N) (𝕜 := ℂ) O‖ ≤ M)
    (hO' : ‖Matrix.toEuclideanCLM (n := Cfg d N) (𝕜 := ℂ) O'‖ ≤ M) :
    ‖mpvExpectation A N (O * O') - mpvExpectation A N O * mpvExpectation A N O'‖ ≤
      2 * M ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hO
  have h1 := (norm_mpvExpectation_le A N (O * O')).trans
    ((Matrix.norm_toEuclideanCLM_mul_le _ _).trans (mul_le_mul hO hO' (norm_nonneg _) hM))
  have h2 := (norm_mpvExpectation_le A N O).trans hO
  have h3 := (norm_mpvExpectation_le A N O').trans hO'
  calc _ ≤ ‖mpvExpectation A N (O * O')‖ +
        ‖mpvExpectation A N O‖ * ‖mpvExpectation A N O'‖ := by
        rw [← norm_mul]; exact norm_sub_le _ _
    _ ≤ M * M + M * M := add_le_add h1 (mul_le_mul h2 h3 (norm_nonneg _) hM)
    _ = 2 * M ^ 2 := by ring

/-- **Convergence of the correlator on a finite ring.** For operators `X`, `Y` of norm at most `M`
on windows of `w` sites separated by `g ≥ 1` and `h ≥ 1` sites around the ring, the limit
correlator is at most `C r^g`, and the connected correlator differs from it by at most `C r^h`.
Here `r` is any rate above `|λ₂|`, and `C` does not depend on `w`, `g`, `h`, `X` or `Y`.

This is the substitution `E_A^k = P + (E_A - P)^k` of arXiv:2307.01696, Supplemental Material,
proof of Lemma 2, with constants uniform in the length of the windows. -/
theorem exists_norm_mpvConnectedCorrelator_sub_limitCorrelator_le [NeZero D] {A : MPSTensor d D}
    {L₀ : ℕ} (hL1 : 1 ≤ L₀) (hL : Kraus.IsNBlkInjective A L₀) (hA : ∑ i, (A i)ᴴ * A i = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hρfix : Kraus.mapLM A ρ = ρ)
    (hρtr : Matrix.trace ρ = 1) (htr : Matrix.trace ρ ≠ 0) {lam₂ : ℂ}
    (hmax : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖lam₂‖)
    {r : ℝ} (hr : ‖lam₂‖ < r) (hr1 : r ≤ 1) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℕ, ∀ X Y : Matrix (Fin w → Fin d) (Fin w → Fin d) ℂ,
      ‖Matrix.toEuclideanCLM (n := Fin w → Fin d) (𝕜 := ℂ) X‖ ≤ M →
      ‖Matrix.toEuclideanCLM (n := Fin w → Fin d) (𝕜 := ℂ) Y‖ ≤ M →
      ∀ g h : ℕ, 1 ≤ g → 1 ≤ h →
        ‖limitCorrelator A ρ htr w X Y g‖ ≤ C * r ^ g ∧
        ‖mpvConnectedCorrelator A (w + g + w + h) 0 (w + g) X Y -
            limitCorrelator A ρ htr w X Y g‖ ≤ C * r ^ h := by
  classical
  obtain ⟨CQ, hCQ, hQ⟩ := exists_compl_pow_bound hL1 hL hA hρ hρfix hρtr htr hmax hr
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr.le
  set E := Kraus.mapLM A with hE_def
  set P := fixedPointProj ρ htr with hP_def
  set Φ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin D) (Fin D) ℂ)
  set κ : ℝ := ∑ p : Fin D, ∑ q : Fin D, ‖Matrix.single p q (1 : ℂ)‖
  have hκ : 0 ≤ κ := by positivity
  /- One constant `B` bounding every factor and `K` bounding every trace. -/
  obtain ⟨B, hB0, hBM, hBQ, hBP, hBE, hB1⟩ : ∃ B : ℝ, 0 ≤ B ∧ (D : ℝ) ^ 3 * M ≤ B ∧ CQ ≤ B ∧
      ‖Φ P‖ ≤ B ∧ ‖Φ P‖ + CQ ≤ B ∧ ‖Φ 1‖ ≤ B := by
    refine ⟨D ^ 3 * M + CQ + ‖Φ P‖ + ‖Φ 1‖, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [norm_nonneg (Φ P), norm_nonneg (Φ 1), (by positivity : 0 ≤ (D : ℝ) ^ 3 * M)]
  have htrace : ∀ F₁ F₂ F₃ F₄ : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ), ∀ {b₁ b₂ b₃ b₄ : ℝ},
      ‖Φ F₁‖ ≤ b₁ → ‖Φ F₂‖ ≤ b₂ → ‖Φ F₃‖ ≤ b₃ → ‖Φ F₄‖ ≤ b₄ →
      ‖LinearMap.trace ℂ _ (F₁ * F₂ * F₃ * F₄)‖ ≤ κ * (b₁ * b₂ * b₃ * b₄) := by
    intro F₁ F₂ F₃ F₄ b₁ b₂ b₃ b₄ h₁ h₂ h₃ h₄
    have := (norm_nonneg _).trans h₁
    have := (norm_nonneg _).trans h₂
    have := (norm_nonneg _).trans h₃
    refine (Matrix.norm_linearMap_trace_le_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_ hκ)
    change ‖Φ _‖ ≤ _
    rw [map_mul, map_mul, map_mul]
    exact norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le h₁ h₂) h₃) h₄
  set K := κ * B ^ 4
  have hK0 : 0 ≤ K := by positivity
  have hQk : ∀ k, ‖Φ ((E - P) ^ k)‖ ≤ B * r ^ k := fun k ↦ (hQ k).trans (by gcongr)
  have hrle : ∀ k, r ^ k ≤ 1 := fun k ↦ pow_le_one₀ hr0 hr1
  have hEk : ∀ k, 1 ≤ k → ‖Φ (E ^ k)‖ ≤ B := fun k hk ↦ by
    rw [pow_eq_fixedPointProj_add_compl_pow E htr (Kraus.isTracePreservingMap_mapLM_of_isTP A hA)
      hρfix hk, map_add]
    exact ((norm_add_le _ _).trans (add_le_add_right
      ((hQ k).trans (mul_le_of_le_one_right hCQ.le (hrle k))) _)).trans hBE
  have htrP : ∀ F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
      LinearMap.trace ℂ _ (F * P) = Matrix.trace (F ρ) := fun F ↦ by
    have hFP : F * P = (Matrix.traceLinearMap (Fin D) ℂ ℂ).smulRight (F ρ) :=
      LinearMap.ext fun Z ↦ by simp [hP_def, fixedPointProj, hρtr]
    rw [hFP, LinearMap.trace_smulRight, Matrix.traceLinearMap_apply]
  refine ⟨K + (2 * M ^ 2 + K) * (2 * K) + 4 * (K + 2) ^ 2 * K + 1, by positivity,
    fun w X Y hX hY g h hg hh ↦ ?_⟩
  have hEX (X : Matrix (Fin w → Fin d) (Fin w → Fin d) ℂ)
      (hX : ‖Matrix.toEuclideanCLM (n := Fin w → Fin d) (𝕜 := ℂ) X‖ ≤ M) :
      ‖Φ (physicalObservableTransfer A w X)‖ ≤ B :=
    (norm_toContinuousLinearMap_physicalObservableTransfer_le hA w X).trans
      ((mul_le_mul_of_nonneg_left hX (by positivity)).trans hBM)
  have hx (X : Matrix (Fin w → Fin d) (Fin w → Fin d) ℂ)
      (hX : ‖Matrix.toEuclideanCLM (n := Fin w → Fin d) (𝕜 := ℂ) X‖ ≤ M) :
      ‖Matrix.trace (physicalObservableTransfer A w X ρ)‖ ≤ K := by
    have := htrace 1 1 _ _ hB1 hB1 (hEX X hX) hBP
    rw [one_mul, one_mul, htrP] at this
    exact this.trans_eq (by ring)
  have hlim : ‖limitCorrelator A ρ htr w X Y g‖ ≤ K * r ^ g := by
    have := htrace _ _ _ _ (hEX X hX) (hQk g) (hEX Y hY) hBP
    rw [htrP] at this
    rw [limitCorrelator_eq_compl_pow_of_pos A ρ htr hA hρfix w X Y hg]
    exact this.trans_eq (by ring)
  have hlim' : ‖limitCorrelator A ρ htr w X Y g‖ ≤ K :=
    hlim.trans (mul_le_of_le_one_right hK0 (hrle g))
  refine ⟨hlim.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 g)), ?_⟩
  · linarith [(by positivity : 0 ≤ (2 * M ^ 2 + K) * (2 * K) + 4 * (K + 2) ^ 2 * K)]
  rcases le_or_gt (K * r ^ h) (1 / 2) with hsmall | hlarge
  · /- Every remainder is a trace against a power of `E - P` of exponent at least `h`. -/
    have hrem : ∀ F₁ F₂ F₃ : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ), ‖Φ F₁‖ ≤ B → ‖Φ F₂‖ ≤ B →
        ‖Φ F₃‖ ≤ B → ∀ k, h ≤ k →
        ‖LinearMap.trace ℂ _ (F₁ * F₂ * F₃ * (E - P) ^ k)‖ ≤ K * r ^ h := by
      intro F₁ F₂ F₃ h₁ h₂ h₃ k hk
      refine (htrace _ _ _ _ h₁ h₂ h₃ (hQk k)).trans ?_
      calc κ * (B * B * B * (B * r ^ k)) = K * r ^ k := by ring
        _ ≤ K * r ^ h := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 hk) hK0
    have h1 := hrem 1 1 1 hB1 hB1 hB1 (w + g + w + h) (by omega)
    have h2 := hrem _ 1 1 (hEX X hX) hB1 hB1 (g + (w + h)) (by omega)
    have h3 := hrem _ 1 1 (hEX Y hY) hB1 hB1 (h + (w + g)) (by omega)
    simp only [mul_one, one_mul] at h1 h2 h3
    rw [mpvConnectedCorrelator_eq_of_compl hA hρfix hρtr htr X Y hg hh]
    refine (Complex.norm_div_sub_div_mul_div_sub_le (M := K) (by positivity) hsmall hK0
      (by rwa [add_sub_cancel_left])
      (by rw [add_sub_cancel_left]; exact hrem _ _ _ (hEX X hX) (hEk g hg) (hEX Y hY) h le_rfl)
      (by rwa [add_sub_cancel_left]) (by rwa [add_sub_cancel_left])
      (hx X hX) (hx Y hY) hlim').trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 h)
    linarith [(by positivity : 0 ≤ K + (2 * M ^ 2 + K) * (2 * K))]
  · /- Otherwise the trivial bound `2M² + K` suffices. -/
    refine ((norm_sub_le _ _).trans (add_le_add (norm_mpvExpectation_mul_sub_mul_le A
      ((ManyBody.norm_placeAlong_le (X := fun _ ↦ Fin d) _ X).trans hX)
      ((ManyBody.norm_placeAlong_le (X := fun _ ↦ Fin d) _ Y).trans hY)) hlim')).trans ?_
    calc 2 * M ^ 2 + K ≤ (2 * M ^ 2 + K) * (2 * (K * r ^ h)) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
      _ = (2 * M ^ 2 + K) * (2 * K) * r ^ h := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 h)
          linarith [(by positivity : 0 ≤ K + 4 * (K + 2) ^ 2 * K)]

/-- **Clustering of block observables.** For a normal tensor in the gauge
`eq:ldp_normal_gauge` and a rate `r` above `|λ₂|`, there is `C` such that for operators
`X`, `Y` of norm at most `M` on windows of `w` sites, placed at the offsets `a` and
`a + w + g` of a chain of `N = a + (w + g + w + h)` sites, the connected correlation in
`φ_N` is at most `C (r^g + r^{h+a})`, whatever the window length `w`.

This is the estimate "the connected correlation in `φ_N` of two operators of norm at most
`4` on intervals separated by `g` and `g'` sites around the ring is at most
`C(r^g + r^{g'})`" of the chapter's proof of `thm:ldp_depth_lower_bound` (the chapter's
version of arXiv:2307.01696, Theorem 1). -/
theorem exists_norm_mpvExpectation_mul_sub_mul_le [NeZero D] {A : MPSTensor d D} {L₀ : ℕ}
    (hL1 : 1 ≤ L₀) (hL : Kraus.IsNBlkInjective A L₀) (hA : ∑ i, (A i)ᴴ * A i = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hρfix : Kraus.mapLM A ρ = ρ)
    (hρtr : Matrix.trace ρ = 1) {lam₂ : ℂ}
    (hmax : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖lam₂‖)
    {r : ℝ} (hr : ‖lam₂‖ < r) (hr1 : r ≤ 1) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℕ,
      ∀ X Y : Matrix (Fin w → Fin d) (Fin w → Fin d) ℂ,
        ‖Matrix.toEuclideanCLM (n := Fin w → Fin d) (𝕜 := ℂ) X‖ ≤ M →
        ‖Matrix.toEuclideanCLM (n := Fin w → Fin d) (𝕜 := ℂ) Y‖ ≤ M →
        ∀ (a g h N : ℕ) (_ : a + (w + g + w + h) = N), 1 ≤ g → 1 ≤ h + a →
          ‖mpvExpectation A N
                (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow a (by omega)) X *
                  ManyBody.placeAlong (X := fun _ ↦ Fin d)
                    (ManyBody.chainWindow (a + (w + g)) (by omega)) Y) -
              mpvExpectation A N (ManyBody.placeAlong (X := fun _ ↦ Fin d)
                  (ManyBody.chainWindow a (by omega : a + w ≤ N)) X) *
                mpvExpectation A N (ManyBody.placeAlong (X := fun _ ↦ Fin d)
                  (ManyBody.chainWindow (a + (w + g)) (by omega : a + (w + g) + w ≤ N)) Y)‖ ≤
            C * (r ^ g + r ^ (h + a)) := by
  have htr : Matrix.trace ρ ≠ 0 := by rw [hρtr]; exact one_ne_zero
  obtain ⟨C, hC0, hC⟩ := exists_norm_mpvConnectedCorrelator_sub_limitCorrelator_le
    hL1 hL hA hρ hρfix hρtr htr hmax hr hr1 hM
  refine ⟨C, hC0, ?_⟩
  intro w X Y hX hY a g h N hN hg hh
  rw [mpvExpectation_mul_sub_mul_eq_mpvConnectedCorrelator A (by omega)]
  obtain rfl : N = w + g + w + (h + a) := by omega
  obtain ⟨h1, h2⟩ := hC w X Y hX hY g (h + a) hg hh
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h2 h1).trans_eq (by ring))

end MPSTensor
