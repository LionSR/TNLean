/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Correlation.WindowCorrelator
public import QICLean.Analysis.Norm.MatrixOperatorSpace
public import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Kraus.BlockingTransfer
import TNLean.MPS.CanonicalForm.Correlation.CorrelatorFiniteSize
import QICLean.Channel.KrausMap.KrausMap

/-!
# Clustering between two windows from one trace

For a tensor in the trace-preserving gauge let `E_X` be the transfer map with the operator `X`
inserted on `w` consecutive sites. On a ring of `w + g + w + h` sites the inner product of the
periodic state with `X Y` applied to it, for operators on two windows separated by `g` and `h`
sites, is `τ(X, Y) = tr (E_X E^g E_Y E^h)`. It is within `O(r^g + r^h)` of `tr (E_X ρ) tr (E_Y ρ)`,
uniformly in `w`. The expectations of `X` and of `Y` alone and the norm of the state are the values
of `τ` with one or both operators equal to the identity, so this one estimate gives the decay of the
connected correlation.

## Main results

* `MPSTensor.exists_norm_physicalObservableTransfer_le`: `E_X` is bounded by a multiple of `‖X‖`,
  uniformly in the number of sites.
* `MPSTensor.exists_norm_trace_transfer_sub_mul_le`: the estimate of `τ`.
* `MPSTensor.exists_norm_mpvExpectation_windows_le`: clustering between the two windows.

## References

* arXiv:2307.01696, Supplemental Material, proof of Theorem 1, for the uniform bound on `E_X`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder Matrix.Norms.Operator
open MPTensor Matrix ManyBody

namespace MPSTensor

variable {d D : ℕ}

/-- In the trace-preserving gauge the entries at `(a, e)` of the products along words of length `m`
form a vector of norm at most one. -/
private theorem norm_toLp_evalWord_le_one {A : MPSTensor d D} (hA : ∑ i, (A i)ᴴ * A i = 1) (m : ℕ)
    (a e : Fin D) :
    ‖WithLp.toLp 2 (fun τ : Fin m → Fin d ↦ Kraus.evalWord A (List.ofFn τ) a e)‖ ≤ 1 := by
  have h := congrFun₂ (Kraus.sum_evalWord_conjTranspose_mul_evalWord A hA m) e e
  have h' : ∑ τ : Fin m → Fin d, ∑ b, ‖Kraus.evalWord A (List.ofFn τ) b e‖ ^ 2 = 1 := by
    rw [Matrix.one_apply_eq] at h
    apply Complex.ofReal_injective
    rw [Complex.ofReal_one, ← h, Matrix.sum_apply]
    push_cast
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul']
  rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, ← h']
  exact Finset.sum_le_sum fun τ _ ↦ Finset.single_le_sum
    (f := fun b ↦ ‖Kraus.evalWord A (List.ofFn τ) b e‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ a)

/-- **Uniform bound on the transfer maps with an inserted operator.** In the trace-preserving gauge
the transfer map with the operator `X` inserted on `m` sites is bounded by a multiple of the norm
of `X`, with a constant independent of `m`. -/
theorem exists_norm_physicalObservableTransfer_le {A : MPSTensor d D}
    (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (X : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ),
      ‖Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)
        (physicalObservableTransfer A m X)‖ ≤
          C * ‖toEuclideanCLM (n := Fin m → Fin d) (𝕜 := ℂ) X‖ := by
  have hentry : ∀ (Z : Matrix (Fin D) (Fin D) ℂ) (p q : Fin D), ‖Z p q‖ ≤ ‖Z‖ := fun Z p q ↦ by
    rw [← coe_nnNorm, ← coe_nnNorm, NNReal.coe_le_coe, Matrix.linfty_opNNNorm_def]
    exact (Finset.single_le_sum (f := fun j ↦ ‖Z p j‖₊) (fun _ _ ↦ zero_le)
      (Finset.mem_univ q)).trans
        (Finset.le_sup (f := fun i ↦ ∑ j, ‖Z i j‖₊) (Finset.mem_univ p))
  refine ⟨D * (D * D), by positivity, fun m X ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Z ↦ ?_⟩
  set x := ‖toEuclideanCLM (n := Fin m → Fin d) (𝕜 := ℂ) X‖
  change ‖physicalObservableTransfer A m X Z‖ ≤ _
  let q : Fin D → Fin D → EuclideanSpace ℂ (Fin m → Fin d) := fun a e ↦
    WithLp.toLp 2 fun τ ↦ Kraus.evalWord A (List.ofFn τ) a e
  have hq : ∀ a e, ‖q a e‖ ≤ 1 := norm_toLp_evalWord_le_one hA m
  have key : ∀ b a, physicalObservableTransfer A m X Z b a =
      ∑ c, ∑ e, Z c e * ⟪q a e, toEuclideanCLM (n := Fin m → Fin d) (𝕜 := ℂ) X (q b c)⟫_ℂ := by
    intro b a
    have h : ∀ c e, ⟪q a e, toEuclideanCLM (n := Fin m → Fin d) (𝕜 := ℂ) X (q b c)⟫_ℂ =
        ∑ σ : Fin m → Fin d, ∑ τ : Fin m → Fin d, X τ σ * Kraus.evalWord A (List.ofFn σ) b c *
          star (Kraus.evalWord A (List.ofFn τ) a e) := fun c e ↦ by
      rw [PiLp.inner_apply, Finset.sum_comm]
      simp only [toEuclideanCLM_toLp, Matrix.mulVec, dotProduct, q, RCLike.inner_apply,
        PiLp.toLp_apply, Finset.sum_mul, RCLike.star_def]
    simp only [h, physicalObservableTransfer_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    calc _ = ∑ x : (Fin m → Fin d) × (Fin m → Fin d), ∑ y : Fin D × Fin D, Z y.1 y.2 *
          (X x.2 x.1 * Kraus.evalWord A (List.ofFn x.1) b y.1 *
            star (Kraus.evalWord A (List.ofFn x.2) a y.2)) := by
          simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
      _ = _ := by rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
  have hx : ∀ a e b c,
      ‖⟪q a e, toEuclideanCLM (n := Fin m → Fin d) (𝕜 := ℂ) X (q b c)⟫_ℂ‖ ≤ x := by
    intro a e b c
    calc _ ≤ ‖q a e‖ * (x * ‖q b c‖) := (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ 1 * (x * 1) := by gcongr <;> exact hq _ _
      _ = x := by ring
  have hb : ∀ b a, ‖physicalObservableTransfer A m X Z b a‖ ≤ D * D * x * ‖Z‖ := by
    intro b a
    rw [key]
    calc _ ≤ ∑ _c : Fin D, ∑ _e : Fin D, ‖Z‖ * x := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_))
          rw [norm_mul]
          exact mul_le_mul (hentry Z c e) (hx a e b c) (norm_nonneg _) (norm_nonneg _)
      _ = D * D * x * ‖Z‖ := by simp; ring
  calc _ ≤ D * (D * D * x * ‖Z‖) :=
        Matrix.linfty_opNorm_le_of_forall_norm_apply_le (by positivity) hb
    _ = _ := by ring

/-- **The estimate of the trace with two insertions.** In the trace-preserving gauge of an injective
tensor with fixed point `ρ`, and for a rate `r ≤ 1` above the other eigenvalues of the transfer map,
the trace of `E_X E^g E_Y E^h` is within a multiple of `r ^ g + r ^ h` of
`tr (E_X ρ) tr (E_Y ρ)`, uniformly in the length `w` of the windows and in operators of norm at most
one. -/
theorem exists_norm_trace_transfer_sub_mul_le [NeZero D] {A : MPSTensor d D}
    (hinj : Kraus.IsNBlkInjective A 1) (hA : ∑ i, (A i)ᴴ * A i = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hρfix : Kraus.mapLM A ρ = ρ)
    (hρtr : Matrix.trace ρ = 1) {t : ℂ}
    (hmax : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖t‖)
    {r : ℝ} (hr : ‖t‖ < r) (hr1 : r ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (w g h : ℕ), 1 ≤ g → 1 ≤ h →
      ∀ X Y : Matrix (Fin w → Fin d) (Fin w → Fin d) ℂ,
        ‖toEuclideanCLM (n := Fin w → Fin d) (𝕜 := ℂ) X‖ ≤ 1 →
        ‖toEuclideanCLM (n := Fin w → Fin d) (𝕜 := ℂ) Y‖ ≤ 1 →
        ‖Matrix.trace (physicalObservableTransfer A w X ρ)‖ ≤ K ∧
        ‖LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ) (physicalObservableTransfer A w X *
            Kraus.mapLM A ^ g * physicalObservableTransfer A w Y * Kraus.mapLM A ^ h) -
          Matrix.trace (physicalObservableTransfer A w X ρ) *
            Matrix.trace (physicalObservableTransfer A w Y ρ)‖ ≤ K * (r ^ g + r ^ h) := by
  have htr : Matrix.trace ρ ≠ 0 := by rw [hρtr]; exact one_ne_zero
  obtain ⟨CQ, hCQ, hQ⟩ := exists_compl_pow_bound le_rfl hinj hA hρ hρfix hρtr htr hmax hr
  obtain ⟨CX, hCX, hX⟩ := exists_norm_physicalObservableTransfer_le hA
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr.le
  set E := Kraus.mapLM A
  set P := fixedPointProj ρ htr with hP
  set Φ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin D) (Fin D) ℂ)
  set κ : ℝ := ∑ p : Fin D, ∑ q : Fin D, ‖Matrix.single p q (1 : ℂ)‖
  have hκ : 0 ≤ κ := by positivity
  have hE : ∀ k, 1 ≤ k → E ^ k = P + (E - P) ^ k := fun k hk ↦
    pow_eq_fixedPointProj_add_compl_pow E htr (Kraus.isTracePreservingMap_mapLM_of_isTP A hA)
      hρfix hk
  have hFP : ∀ F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
      F * P = (Matrix.traceLinearMap (Fin D) ℂ ℂ).smulRight (F ρ) := fun F ↦ by
    refine LinearMap.ext fun Z ↦ ?_
    simp [hP, fixedPointProj, hρtr]
  have htrP : ∀ F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
      LinearMap.trace ℂ _ (F * P) = Matrix.trace (F ρ) := fun F ↦ by
    rw [hFP, LinearMap.trace_smulRight, Matrix.traceLinearMap_apply]
  have htrPP : ∀ F F' : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
      LinearMap.trace ℂ _ (F * P * F' * P) = Matrix.trace (F ρ) * Matrix.trace (F' ρ) :=
    fun F F' ↦ by
      rw [htrP, mul_apply_eq_comp, hFP, LinearMap.smulRight_apply, Matrix.trace_smul,
        Matrix.traceLinearMap_apply, smul_eq_mul, mul_comm]
  set p := ‖Φ P‖
  have hp : 0 ≤ p := norm_nonneg _
  have hmul : ∀ F₁ F₂ F₃ F₄ : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
      ‖LinearMap.trace ℂ _ (F₁ * F₂ * F₃ * F₄)‖ ≤ κ * (‖Φ F₁‖ * ‖Φ F₂‖ * ‖Φ F₃‖ * ‖Φ F₄‖) := by
    intro F₁ F₂ F₃ F₄
    refine (Matrix.norm_linearMap_trace_le_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_ hκ)
    change ‖Φ _‖ ≤ _
    rw [map_mul, map_mul, map_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
  refine ⟨κ * (CX * p) + κ * (CX * CX * CQ * (p + CQ)), by positivity,
    fun w g h hg hh X Y nX nY ↦ ?_⟩
  have hX' : ‖Φ (physicalObservableTransfer A w X)‖ ≤ CX :=
    (hX w X).trans (mul_le_of_le_one_right hCX nX)
  have hY' : ‖Φ (physicalObservableTransfer A w Y)‖ ≤ CX :=
    (hX w Y).trans (mul_le_of_le_one_right hCX nY)
  set F := physicalObservableTransfer A w X
  set F' := physicalObservableTransfer A w Y
  have hrh : r ^ h ≤ 1 := pow_le_one₀ hr0 hr1
  have h0 : 0 ≤ r ^ g := pow_nonneg hr0 _
  have h0' : 0 ≤ r ^ h := pow_nonneg hr0 _
  constructor
  · rw [← htrP]
    refine ((Matrix.norm_linearMap_trace_le_mul_norm _).trans
      (mul_le_mul_of_nonneg_left ?_ hκ)).trans (le_add_of_nonneg_right (by positivity))
    change ‖Φ _‖ ≤ _
    rw [map_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hX' hp)
  · have e : F * E ^ g * F' * E ^ h - F * P * F' * P =
        F * P * F' * (E - P) ^ h + F * (E - P) ^ g * F' * E ^ h := by
      rw [hE g hg, hE h hh]; noncomm_ring
    have hEh : ‖Φ (E ^ h)‖ ≤ p + CQ := by
      rw [hE h hh, map_add]
      exact (norm_add_le _ _).trans (by
        have := (hQ h).trans (mul_le_of_le_one_right hCQ.le hrh)
        gcongr)
    rw [← htrPP, ← map_sub, e, map_add]
    have b1 : ‖LinearMap.trace ℂ _ (F * P * F' * (E - P) ^ h)‖ ≤
        κ * (CX * p * CX * (CQ * r ^ h)) :=
      (hmul _ _ _ _).trans (by gcongr; exact hQ h)
    have b2 : ‖LinearMap.trace ℂ _ (F * (E - P) ^ g * F' * E ^ h)‖ ≤
        κ * (CX * (CQ * r ^ g) * CX * (p + CQ)) :=
      (hmul _ _ _ _).trans (by gcongr; exact hQ g)
    refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
    have c1 : 0 ≤ κ * (CX * p) * (r ^ g + r ^ h) := by positivity
    have c2 : 0 ≤ κ * (CX * CX * CQ * CQ) * r ^ h := by positivity
    have c3 : 0 ≤ κ * (CX * CX * CQ * p) * r ^ g := by positivity
    have c4 : 0 ≤ κ * (CX * CX * CQ * CQ) * r ^ g := by positivity
    linarith

/-- The connected correlation, from its four entries. -/
private theorem norm_div_sub_div_mul_div_le {m a b z x y : ℂ} {K ε : ℝ} (hx : ‖x‖ ≤ K)
    (hy : ‖y‖ ≤ K) (hε : ε ≤ 1 / 2) (hm : ‖m - x * y‖ ≤ ε) (ha : ‖a - x‖ ≤ ε) (hb : ‖b - y‖ ≤ ε)
    (hz : ‖z - 1‖ ≤ ε) : ‖m / z - a / z * (b / z)‖ ≤ 4 * ((K + 1) ^ 2 + 1) * ε := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hz
  have hK : 0 ≤ K := (norm_nonneg _).trans hx
  have hz1 : 1 / 2 ≤ ‖z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hz2 : ‖z‖ ≤ 3 / 2 := by
    have := norm_sub_norm_le z 1
    rw [norm_one] at this
    linarith
  have hb2 : ‖b‖ ≤ K + 1 / 2 := by linarith [norm_sub_norm_le b y]
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have e : m / z - a / z * (b / z) =
      ((m - x * y) * z + x * y * (z - 1) - ((a - x) * b + x * (b - y))) / z ^ 2 := by
    field_simp
    ring
  rw [e, norm_div, norm_pow, div_le_iff₀ (by positivity)]
  calc _ ≤ ε * (3 / 2) + K * K * ε + (ε * (K + 1 / 2) + K * ε) := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_)
          ((norm_add_le _ _).trans ?_)) <;> simp only [norm_mul] <;> gcongr
    _ = 4 * ((K + 1) ^ 2 + 1) * ε * (1 / 2) ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- An expectation is at most the norm of the operator. -/
private theorem norm_mpvExpectation_le_norm (A : MPSTensor d D) (N : ℕ)
    (O : Matrix (Cfg d N) (Cfg d N) ℂ) :
    ‖mpvExpectation A N O‖ ≤ ‖toEuclideanCLM (n := Cfg d N) (𝕜 := ℂ) O‖ := by
  set ψ : MPVSpace (Fin d) N := ((‖mpvState A N‖ : ℂ)⁻¹) • mpvState A N
  have hψ : ‖ψ‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm]
    exact inv_mul_le_one
  change ‖⟪ψ, toEuclideanCLM (n := Cfg d N) (𝕜 := ℂ) O ψ⟫_ℂ‖ ≤ _
  calc _ ≤ ‖ψ‖ * (‖toEuclideanCLM (n := Cfg d N) (𝕜 := ℂ) O‖ * ‖ψ‖) :=
        (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ ≤ 1 * (‖toEuclideanCLM (n := Cfg d N) (𝕜 := ℂ) O‖ * 1) := by gcongr
    _ = _ := by ring

/-- **Clustering between two windows.** Under the hypotheses of
`MPSTensor.exists_norm_trace_transfer_sub_mul_le`, the connected correlation of two operators of
norm at most one, on windows of `w` sites separated by `g` and `h` sites around the ring, is at most
`C (r ^ g + r ^ h)`, uniformly in `w`. -/
theorem exists_norm_mpvExpectation_windows_le [NeZero D] {A : MPSTensor d D}
    (hinj : Kraus.IsNBlkInjective A 1) (hA : ∑ i, (A i)ᴴ * A i = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hρfix : Kraus.mapLM A ρ = ρ)
    (hρtr : Matrix.trace ρ = 1) {t : ℂ}
    (hmax : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖t‖)
    {r : ℝ} (hr : ‖t‖ < r) (hr1 : r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w g h N : ℕ) (_ : w + g + w + h = N), 1 ≤ g → 1 ≤ h →
      ∀ X Y : Matrix (Fin w → Fin d) (Fin w → Fin d) ℂ,
        ‖toEuclideanCLM (n := Fin w → Fin d) (𝕜 := ℂ) X‖ ≤ 1 →
        ‖toEuclideanCLM (n := Fin w → Fin d) (𝕜 := ℂ) Y‖ ≤ 1 →
        ‖mpvExpectation A N
              (placeAlong (X := fun _ ↦ Fin d) (chainWindow 0 (by omega : 0 + w ≤ N)) X *
                placeAlong (X := fun _ ↦ Fin d) (chainWindow (w + g) (by omega)) Y) -
            mpvExpectation A N
                (placeAlong (X := fun _ ↦ Fin d) (chainWindow 0 (by omega : 0 + w ≤ N)) X) *
              mpvExpectation A N
                (placeAlong (X := fun _ ↦ Fin d) (chainWindow (w + g) (by omega)) Y)‖ ≤
          C * (r ^ g + r ^ h) := by
  obtain ⟨K, hK, hτ⟩ := exists_norm_trace_transfer_sub_mul_le hinj hA hρ hρfix hρtr hmax hr hr1
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr.le
  refine ⟨4 * ((K + 1) ^ 2 + 1) * K + 4 * K + 1, by positivity, ?_⟩
  rintro w g h _ rfl hg hh X Y nX nY
  set τ : Matrix (Fin w → Fin d) (Fin w → Fin d) ℂ → Matrix (Fin w → Fin d) (Fin w → Fin d) ℂ → ℂ :=
    fun X Y ↦ LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ) (physicalObservableTransfer A w X *
      Kraus.mapLM A ^ g * physicalObservableTransfer A w Y * Kraus.mapLM A ^ h)
  set f : Matrix (Fin w → Fin d) (Fin w → Fin d) ℂ → ℂ := fun X ↦
    Matrix.trace (physicalObservableTransfer A w X ρ)
  have hin := fun X Y ↦ inner_mpvState_placeAlong_chainWindow_mul A (L := w) g h X Y
  have n1 : ‖toEuclideanCLM (n := Fin w → Fin d) (𝕜 := ℂ) 1‖ ≤ 1 := by
    rw [map_one]; exact ContinuousLinearMap.norm_id_le
  have f1 : f 1 = 1 := by
    have : ∀ n : ℕ, (Kraus.mapLM A ^ n) ρ = ρ := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_apply_eq_comp, hρfix, ih]
    simp only [f, physicalObservableTransfer_one, this, hρtr]
  have p1 : ∀ (a : ℕ) (ha : a + w ≤ w + g + w + h),
      placeAlong (X := fun _ ↦ Fin d) (chainWindow a ha)
        (1 : Matrix (Fin w → Fin d) (Fin w → Fin d) ℂ) = 1 := fun a ha ↦
    placeAlong_one (X := fun _ ↦ Fin d) (chainWindow a ha)
  have hX := hin X 1
  have hY := hin 1 Y
  have h1 := hin 1 1
  rw [p1, mul_one] at hX
  rw [p1, one_mul] at hY
  rw [p1, p1, mul_one] at h1
  have h1' : ⟪mpvState A (w + g + w + h), mpvState A (w + g + w + h)⟫_ℂ = τ 1 1 := by
    refine Eq.trans ?_ h1
    simp [toEuclideanLin]
  set S := r ^ g + r ^ h
  have hS : 0 ≤ S := by positivity
  rcases le_or_gt (K * S) (1 / 2) with hsmall | hlarge
  · obtain ⟨x0, e1⟩ := hτ w g h hg hh X Y nX nY
    obtain ⟨-, e2⟩ := hτ w g h hg hh X 1 nX n1
    obtain ⟨y0, -⟩ := hτ w g h hg hh Y 1 nY n1
    obtain ⟨-, e3⟩ := hτ w g h hg hh 1 Y n1 nY
    obtain ⟨-, e4⟩ := hτ w g h hg hh 1 1 n1 n1
    change ‖_ - _ * f 1‖ ≤ _ at e2 e4
    change ‖_ - f 1 * _‖ ≤ _ at e3
    rw [f1, mul_one] at e2 e4
    rw [f1, one_mul] at e3
    change ‖τ 1 1 - f 1‖ ≤ _ at e4
    rw [f1] at e4
    have key := norm_div_sub_div_mul_div_le x0 y0 hsmall e1 e2 e3 e4
    rw [mpvExpectation_eq_div, mpvExpectation_eq_div, mpvExpectation_eq_div, hin X Y, hX, hY, h1']
    refine key.trans ?_
    have : 0 ≤ (4 * K + 1) * S := by positivity
    linarith
  · have nP : ∀ (a : ℕ) (ha : a + w ≤ w + g + w + h) (Z : Matrix (Fin w → Fin d) (Fin w → Fin d) ℂ),
        ‖toEuclideanCLM (n := Fin w → Fin d) (𝕜 := ℂ) Z‖ ≤ 1 →
        ‖toEuclideanCLM (n := Cfg d (w + g + w + h)) (𝕜 := ℂ)
          (placeAlong (X := fun _ ↦ Fin d) (chainWindow a ha) Z)‖ ≤ 1 := fun a ha Z hZ ↦
      (norm_placeAlong_le (X := fun _ ↦ Fin d) _ Z).trans hZ
    have b1 := (norm_mpvExpectation_le_norm A _ _).trans (nP 0 (by omega) X nX)
    have b2 := (norm_mpvExpectation_le_norm A _ _).trans (nP (w + g) (by omega) Y nY)
    have b3 := norm_mpvExpectation_le_norm A (w + g + w + h)
      (placeAlong (X := fun _ ↦ Fin d) (chainWindow 0 (by omega : 0 + w ≤ w + g + w + h)) X *
        placeAlong (X := fun _ ↦ Fin d) (chainWindow (w + g) (by omega)) Y)
    rw [map_mul] at b3
    have b4 := b3.trans ((norm_mul_le _ _).trans ((mul_le_mul (nP 0 (by omega) X nX)
      (nP (w + g) (by omega) Y nY) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)))
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have b5 := (mul_le_mul b1 b2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have : 0 ≤ (4 * ((K + 1) ^ 2 + 1) * K + 1) * S := by positivity
    linarith

end MPSTensor
