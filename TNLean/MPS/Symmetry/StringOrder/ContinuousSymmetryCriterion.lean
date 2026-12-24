/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Kronecker.PiKronecker
public import TNLean.MPS.Symmetry.StringOrder.InfinitesimalPhysicalCovariance
public import TNLean.MPS.Symmetry.StringOrder.PureCanonicalStringOrder
import QICLean.Probability.Haar.UnitaryHaar
import TNLean.MPS.Symmetry.StringOrder.ContinuousStringEndpoints
import TNLean.MPS.Symmetry.StringOrder.PureTwistedSpectrum

/-!
# The infinitesimal criterion for continuous symmetries

Pérez-García, Wolf, Sanz, Verstraete, and Cirac (arXiv:0802.0447, lines 331-359) consider the
matrix `E = ∑_j A_j ⊗ conj A_j` of a pure finitely correlated state and state that the state has
a continuous local symmetry if and only if `[E, H ⊗ 1 - 1 ⊗ conj H] = 0` has a nontrivial
Hermitian solution `H`. This module proves both directions.

**Local fix (nontrivial):** a scalar `H` always solves the equation, and `u(t) = e^{it}`, or any
unitary acting as a scalar on the physical vectors of `A`, always fixes the state. As in the
source (lines 331-336), where the virtual unitaries represent the symmetry group by matrices
"different from the identity", a solution is nontrivial when `H` is not a scalar, and a
continuous symmetry is a continuous family of on-site symmetries `u(t)`, `u(0) = 1`, whose
virtual unitary is not a scalar for some `t`. The family need not be a one-parameter group. See
docs/paper-gaps/pgwsvc08_string_order_virtual_boundary.tex.

For the direction from the family to `H`, let `V(t)` be the virtual unitary, which is unique up
to a phase and commutes with `E` in the form `V ⊗ conj V`. The parameters with scalar `V(t)` form
a closed set, which is neither empty nor everything, so there is a boundary point; near it there
are nonscalar `V` which, after a change of phase, tend to `1`. With the phase chosen such that
`tr V > 0`, a limit point of `(V - 1) / ‖V - 1‖` is antihermitian, not zero, and has trace zero;
it is `i H`.

## Main results

* `MPSTensor.exists_generator_of_tendsto_one`: nonscalar unitaries `V → 1` for which
  `V ⊗ conj V` commutes with `E` yield a nonscalar Hermitian `H` with
  `[E, H ⊗ 1 - 1 ⊗ conj H] = 0`.
* `MPSTensor.IsPureCanonical.exists_generator_iff_continuous_symmetry`: the criterion.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder Kronecker Topology
open Filter

namespace MPSTensor

variable {d D : ℕ}
local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

section Tangent

/-- The linearization of `X ↦ (1 + X) ⊗ conj (1 + X) - 1` with its quadratic term. -/
private def tangentGenerator (X Y : Mat) : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
  Y ⊗ₖ 1 + 1 ⊗ₖ Y.map (starRingEnd ℂ) + X ⊗ₖ Y.map (starRingEnd ℂ)

private lemma tangentGenerator_smul (X Y : Mat) (r : ℝ) :
    tangentGenerator X (r • Y) = r • tangentGenerator X Y := by
  ext i j
  simp only [tangentGenerator, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.map_apply,
    Matrix.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

private lemma tendsto_tangentGenerator {ι : Type*} {l : Filter ι} {X Y : ι → Mat} {X₀ Y₀ : Mat}
    (hX : Tendsto X l (𝓝 X₀)) (hY : Tendsto Y l (𝓝 Y₀)) :
    Tendsto (fun t => tangentGenerator (X t) (Y t)) l (𝓝 (tangentGenerator X₀ Y₀)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => by
    have hXij := fun a b => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hX a) b
    have hYij := fun a b => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hY a) b
    have hc := fun a b => (Complex.continuous_conj.tendsto _).comp (hYij a b)
    exact (((hYij i.1 j.1).mul_const _).add ((hc i.2 j.2).const_mul _)).add
      ((hXij i.1 j.1).mul (hc i.2 j.2))

open Matrix.Norms.Elementwise in
/-- A limit point `K` of `X / ‖X‖` as `X → 0`, where `1 + X` is unitary, `tr X` is real, and
`(1 + X) ⊗ conj (1 + X)` commutes with `E`. -/
private lemma exists_tangent {ι : Type*} {l : Filter ι} [l.NeBot] {X : ι → Mat}
    (hX : Tendsto X l (𝓝 0)) (hXne : ∀ᶠ t in l, X t ≠ 0)
    (hXunit : ∀ᶠ t in l, X t + (X t)ᴴ + X t * (X t)ᴴ = 0)
    (hXtr : ∀ᶠ t in l, (X t).trace.im = 0)
    {E : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ}
    (hXE : ∀ᶠ t in l, Commute (tangentGenerator (X t) (X t)) E) :
    ∃ K : Mat, K ≠ 0 ∧ K + Kᴴ = 0 ∧ K.trace.im = 0 ∧ Commute (tangentGenerator 0 K) E := by
  let Y : ι → Mat := fun t => ‖X t‖⁻¹ • X t
  let F : Ultrafilter ι := Ultrafilter.of l
  have hFl : (F : Filter ι) ≤ l := Ultrafilter.of_le l
  have hYsphere : ∀ᶠ t in l, Y t ∈ Metric.sphere (0 : Mat) 1 := hXne.mono fun t ht => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht)]
  have : ProperSpace Mat := FiniteDimensional.proper ℂ Mat
  obtain ⟨K, hKs, hK⟩ := (isCompact_sphere (0 : Mat) 1).ultrafilter_le_nhds' (F.map Y)
    (hFl hYsphere)
  have hYK : Tendsto Y F (𝓝 K) := hK
  have hXF : Tendsto X F (𝓝 0) := hX.mono_left hFl
  have hKanti : K + Kᴴ = 0 := by
    have hlim : Tendsto (fun t => Y t + (Y t)ᴴ + X t * (Y t)ᴴ) F (𝓝 (K + Kᴴ + 0 * Kᴴ)) := by
      have hYH : Tendsto (fun t => (Y t)ᴴ) F (𝓝 Kᴴ) :=
        (continuous_id.matrix_conjTranspose.tendsto K).comp hYK
      exact (hYK.add hYH).add (hXF.mul hYH)
    rw [Matrix.zero_mul, add_zero] at hlim
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [hFl hXunit] with t ht
    simp only [Y, Matrix.conjTranspose_smul, star_trivial, Matrix.mul_smul, ← smul_add]
    rw [ht, smul_zero]
  have hKtr : K.trace.im = 0 := by
    have hlim : Tendsto (fun t => (Y t).trace.im) F (𝓝 K.trace.im) :=
      ((Complex.continuous_im.comp (continuous_id.matrix_trace (n := Fin D) (R := ℂ))).tendsto
        K).comp hYK
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [hFl hXtr] with t ht
    simp [Y, Matrix.trace_smul, ht]
  have hKE : Commute (tangentGenerator 0 K) E := by
    have hlim : Tendsto (fun t => tangentGenerator (X t) (Y t)) F (𝓝 (tangentGenerator 0 K)) :=
      tendsto_tangentGenerator hXF hYK
    refine tendsto_nhds_unique (hlim.mul_const E) ((hlim.const_mul E).congr' ?_)
    filter_upwards [hFl hXE] with t ht
    simp only [Y, tangentGenerator_smul]
    exact ((ht.smul_left _).eq).symm
  refine ⟨K, ?_, hKanti, hKtr, hKE⟩
  rintro rfl
  rw [mem_sphere_zero_iff_norm, norm_zero] at hKs
  exact zero_ne_one hKs

/-- Nonscalar unitary matrices `V → 1` for which `V ⊗ conj V` commutes with `E` yield a nonscalar
Hermitian matrix `H` for which `H ⊗ 1 - 1 ⊗ conj H` commutes with `E`. This replaces the
first-order expansion of arXiv:0802.0447, lines 352-359, and needs neither differentiability nor
a group law. -/
theorem exists_generator_of_tendsto_one {ι : Type*} {l : Filter ι} [l.NeBot] {V : ι → Mat}
    (hV : Tendsto V l (𝓝 1)) (hU : ∀ᶠ t in l, V t * (V t)ᴴ = 1)
    (hns : ∀ᶠ t in l, ∀ c : ℂ, V t ≠ c • 1)
    {E : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ}
    (hE : ∀ᶠ t in l, Commute (V t ⊗ₖ (V t).map (starRingEnd ℂ)) E) :
    ∃ H : Mat, H.IsHermitian ∧ (∀ c : ℂ, H ≠ c • 1) ∧ Commute (rowAdjointGenerator H) E := by
  have hD : (D : ℂ) ≠ 0 := by
    obtain ⟨t, ht⟩ := hns.exists
    rintro hD
    obtain rfl : D = 0 := by exact_mod_cast hD
    exact ht 0 (Subsingleton.elim _ _)
  -- Choose the phase of `V` such that its trace is positive.
  let τ : ι → ℂ := fun t => (V t).trace
  let p : ι → ℂ := fun t => starRingEnd ℂ (τ t) / ‖τ t‖
  let X : ι → Mat := fun t => p t • V t - 1
  have hτ : Tendsto τ l (𝓝 (D : ℂ)) := by
    have := ((continuous_id.matrix_trace (n := Fin D) (R := ℂ)).tendsto 1).comp hV
    simpa [Function.comp_def, τ] using this
  have hτ0 : ∀ᶠ t in l, τ t ≠ 0 := hτ.eventually_ne hD
  have hp : Tendsto p l (𝓝 1) := by
    have : Tendsto p l (𝓝 (starRingEnd ℂ (D : ℂ) / ‖(D : ℂ)‖)) :=
      ((Complex.continuous_conj.tendsto _).comp hτ).div
        ((Complex.continuous_ofReal.tendsto _).comp hτ.norm) (by simpa using hD)
    simpa [div_self hD] using this
  have hX : Tendsto X l (𝓝 0) := by
    have := (hp.smul hV).sub_const (1 : Mat)
    simpa using this
  have hpnorm : ∀ᶠ t in l, starRingEnd ℂ (p t) * p t = 1 := hτ0.mono fun t ht => by
    have hn : ‖τ t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
    rw [Complex.conj_mul']
    simp only [p, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self hn]
    simp
  have hXne : ∀ᶠ t in l, X t ≠ 0 := by
    filter_upwards [hns, hpnorm] with t ht hpt h0
    refine ht (starRingEnd ℂ (p t)) ?_
    rw [← sub_eq_zero.mp h0, smul_smul, hpt, one_smul]
  have hXunit : ∀ᶠ t in l, X t + (X t)ᴴ + X t * (X t)ᴴ = 0 := by
    filter_upwards [hU, hpnorm] with t ht hpt
    have h1 : (1 + X t) * (1 + X t)ᴴ = 1 := by
      simp only [X, add_sub_cancel, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ht, Complex.star_def, hpt, one_smul]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one] at h1
    rw [← sub_eq_zero.mpr h1]
    abel
  have hXtr : ∀ᶠ t in l, (X t).trace.im = 0 := hτ0.mono fun t ht => by
    have hn : (‖τ t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ht
    have : p t * (V t).trace = ‖τ t‖ := by
      change starRingEnd ℂ (τ t) / ‖τ t‖ * τ t = _
      rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn, sq]
    simp only [X, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, this, Matrix.trace_one,
      Fintype.card_fin, Complex.sub_im, Complex.ofReal_im, Complex.natCast_im, sub_zero]
  have hXE : ∀ᶠ t in l, Commute (tangentGenerator (X t) (X t)) E := by
    filter_upwards [hE, hpnorm] with t ht hpt
    have h1 : tangentGenerator (X t) (X t) = V t ⊗ₖ (V t).map (starRingEnd ℂ) - 1 := by
      have h2 : V t ⊗ₖ (V t).map (starRingEnd ℂ) =
          (1 + X t) ⊗ₖ (1 + X t).map (starRingEnd ℂ) := by
        ext i j
        simp only [X, add_sub_cancel, Matrix.kroneckerMap_apply, Matrix.map_apply,
          Matrix.smul_apply, smul_eq_mul, map_mul]
        linear_combination -(V t i.1 j.1 * starRingEnd ℂ (V t i.2 j.2)) * hpt
      rw [h2, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.add_kronecker, Matrix.kronecker_add, Matrix.kronecker_add, Matrix.one_kronecker_one,
        tangentGenerator]
      abel
    rw [h1]
    exact ht.sub_left (Commute.one_left E)
  obtain ⟨K, hK0, hKanti, hKtr, hKE⟩ := exists_tangent hX hXne hXunit hXtr hXE
  refine ⟨(-Complex.I) • K, ?_, fun c hc => ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, eq_neg_of_add_eq_zero_right hKanti]
    simp
  · have hKc : K = (Complex.I * c) • 1 := by
      rw [mul_smul, ← hc, smul_smul]
      simp
    set z := Complex.I * c
    have hz : z = 0 := by
      apply Complex.ext
      · have i : Fin D := ⟨0, Nat.pos_of_ne_zero fun h => hD (by simp [h])⟩
        have := congrArg Complex.re (congrFun (congrFun hKanti i) i)
        rw [hKc] at this
        simp only [Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.star_def, Complex.add_re,
          Complex.conj_re, Matrix.zero_apply, Complex.zero_re] at this
        simpa using this
      · rw [hKc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
          Complex.mul_im, Complex.natCast_im, Complex.natCast_re, mul_zero, zero_add] at hKtr
        exact (mul_eq_zero.mp hKtr).resolve_right (by exact_mod_cast hD)
    exact hK0 (by rw [hKc, hz, zero_smul])
  · have : rowAdjointGenerator ((-Complex.I) • K) = (-Complex.I) • tangentGenerator 0 K := by
      ext i j
      simp only [rowAdjointGenerator, tangentGenerator, Matrix.sub_apply, Matrix.add_apply,
        Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
        map_neg, Complex.conj_I, Matrix.zero_apply]
      ring
    rw [this]
    exact hKE.smul_left _

end Tangent

/-- If `∑_j u_{ij} A_j = μ V A_i V†` with `u` and `V` unitary and `|μ| = 1`, then `V ⊗ conj V`
commutes with `E = ∑_j A_j ⊗ conj A_j`. Source: arXiv:0802.0447, condition C3, line 340. -/
theorem commute_kronecker_rowTransferMatrix (A : MPSTensor d D)
    {u : Matrix (Fin d) (Fin d) ℂ} (hu : u * uᴴ = 1) {V : Mat} (hV : V * Vᴴ = 1) {μ : ℂ}
    (hμ : ‖μ‖ = 1) (hInter : ∀ i, ∑ j, u i j • A j = μ • (V * A i * Vᴴ)) :
    Commute (V ⊗ₖ V.map (starRingEnd ℂ)) (rowTransferMatrix A) := by
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.mp hV
  have hu' : uᴴ * u = 1 := mul_eq_one_comm.mp hu
  have hμμ : μ * starRingEnd ℂ μ = 1 := by rw [Complex.mul_conj', hμ]; simp
  have hF : ∀ i, μ • (V * A i) = ∑ j, u i j • (A j * V) := fun i => by
    rw [← Matrix.mul_one (V * A i), ← hV', ← Matrix.mul_assoc, ← Matrix.smul_mul, ← hInter i,
      Finset.sum_mul]
    simp only [Matrix.smul_mul]
  change _ * _ = _ * _
  rw [rowTransferMatrix, Finset.mul_sum, Finset.sum_mul]
  simp only [← Matrix.mul_kronecker_mul, ← Matrix.map_mul]
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.map_apply]
  have hterm : ∀ i a c, μ * (V * A i) a c = (u *ᵥ fun j => (A j * V) a c) i := fun i a c => by
    simpa [Matrix.sum_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun (hF i) a) c
  calc ∑ i, (V * A i) a c * starRingEnd ℂ ((V * A i) b e)
      = ∑ i, (u *ᵥ fun j => (A j * V) a c) i *
          starRingEnd ℂ ((u *ᵥ fun j => (A j * V) b e) i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hterm, ← hterm, map_mul]
        linear_combination (-((V * A i) a c * starRingEnd ℂ ((V * A i) b e))) * hμμ
    _ = (u *ᵥ fun j => (A j * V) a c) ⬝ᵥ star (u *ᵥ fun j => (A j * V) b e) := rfl
    _ = (fun j => (A j * V) a c) ⬝ᵥ star fun j => (A j * V) b e := by
        rw [Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          hu', Matrix.one_mulVec, dotProduct_comm]
    _ = _ := rfl

/-- **The criterion for continuous symmetries.** Source: arXiv:0802.0447, lines 352-359: a pure
finitely correlated state has a continuous local symmetry if and only if
`[E, H ⊗ 1 - 1 ⊗ conj H] = 0` has a nontrivial Hermitian solution.

A solution is nontrivial if it is not a scalar. A continuous local symmetry is a continuous family
`u(t)` of unitaries with `u(0) = 1` that leaves every reduced density matrix invariant and whose
virtual unitary `V` is not a scalar for some `t`. No differentiability or group law is assumed. -/
theorem IsPureCanonical.exists_generator_iff_continuous_symmetry {A : MPSTensor d D} {Λ : Mat}
    (h : IsPureCanonical A Λ) :
    (∃ H : Mat, H.IsHermitian ∧ (∀ c : ℂ, H ≠ c • 1) ∧
      Commute (rowAdjointGenerator H) (rowTransferMatrix A)) ↔
    ∃ u : ℝ → Matrix (Fin d) (Fin d) ℂ, Continuous u ∧ u 0 = 1 ∧ (∀ t, u t * (u t)ᴴ = 1) ∧
      (∀ t N, (Matrix.piKronecker fun _ : Fin N ↦ u t) * stationaryBlockDensity A Λ N *
        (Matrix.piKronecker fun _ : Fin N ↦ u t)ᴴ = stationaryBlockDensity A Λ N) ∧
      ∃ (t : ℝ) (V : Mat) (μ : ℂ), V * Vᴴ = 1 ∧ ‖μ‖ = 1 ∧ (∀ c : ℂ, V ≠ c • 1) ∧
        ∀ i, ∑ j, u t i j • A j = μ • (V * A i * Vᴴ) := by
  classical
  have := h.neZero
  obtain ⟨hIrr, hPrim⟩ := h.isIrreducibleMap_and_isPrimitive
  constructor
  · rintro ⟨H, hH, hHns, hcomm⟩
    obtain ⟨K, hK, -, hC1, hKu, -⟩ := pureCanonical_continuous_generator_identity_endpoints A Λ
      h.posDef h.trace_eq_one h.adjoint_fixed h.unital h.simple_peripheral H hH hHns hcomm
    have hinter : ∀ t i, ∑ j, Matrix.hermitianUnitaryPath K t i j • A j = (1 : ℂ) •
        (Matrix.hermitianUnitaryPath H t * A i * (Matrix.hermitianUnitaryPath H t)ᴴ) :=
      fun t i => by rw [one_smul]; exact hC1 t i
    refine ⟨Matrix.hermitianUnitaryPath K, Matrix.continuous_hermitianUnitaryPath K,
      Matrix.hermitianUnitaryPath_zero K, hKu, fun t => ?_, ?_⟩
    · refine ((h.stringOrder_tfae (hKu t)).out 5 6).mp ?_
      exact (twistedTransfer_spectralRadius_eq_one_iff_intertwiner A hIrr _ (hKu t) h.unital).mpr
        ⟨_, 1, Matrix.hermitianUnitaryPath_mul_conjTranspose H hH t, norm_one, hinter t⟩
    · obtain ⟨t, ht⟩ := (Matrix.eventually_hermitianUnitaryPath_nonscalar H hHns).exists
      exact ⟨t, _, 1, Matrix.hermitianUnitaryPath_mul_conjTranspose H hH t, norm_one, ht, hinter t⟩
  · rintro ⟨u, hucont, hu0, huu, hinv, t₁, V₁, μ₁, hV₁, hμ₁, hV₁ns, hInter₁⟩
    have hvirt : ∀ t, ∃ (V : Mat) (μ : ℂ), V * Vᴴ = 1 ∧ ‖μ‖ = 1 ∧
        ∀ i, ∑ j, u t i j • A j = μ • (V * A i * Vᴴ) := fun t =>
      (twistedTransfer_spectralRadius_eq_one_iff_intertwiner A hIrr _ (huu t) h.unital).mp
        (((h.stringOrder_tfae (huu t)).out 6 5).mp (hinv t))
    choose V μ hV hμ hInter using hvirt
    -- The parameters at which `u` acts on the tensor by a phase.
    let S : Set ℝ := {t | ∃ ν : ℂ, ‖ν‖ = 1 ∧ ∀ i, ∑ j, u t i j • A j = ν • A i}
    -- Two virtual unitaries of the same `u t` agree up to a scalar.
    have huniq : ∀ t (W : Mat) (ν : ℂ), W * Wᴴ = 1 → ‖ν‖ = 1 →
        (∀ i, ∑ j, u t i j • A j = ν • (W * A i * Wᴴ)) →
        ∀ (W' : Mat) (ν' : ℂ), W' * W'ᴴ = 1 → ‖ν'‖ = 1 →
        (∀ i, ∑ j, u t i j • A j = ν' • (W' * A i * W'ᴴ)) → ∃ c : ℂ, W' = c • W := by
      intro t W ν hW hν hWi W' ν' hW' hν' hW'i
      have hne : W' ≠ 0 := by rintro rfl; simp at hW'
      have hfix : twistedTransferMap A (u t) W' = ν' • W' := by
        rw [twistedTransfer_eq_phase_mul_transfer A (u t) W' ν' hW'i, mul_eq_one_comm.mp hW',
          h.unital, Matrix.mul_one]
      obtain ⟨-, c, -, hc⟩ := twistedTransfer_peripheral_eq_of_primitive A hIrr hPrim h.unital
        (u t) W ν hW hν hWi ν' W' hne hν' hfix
      exact ⟨c, hc⟩
    have hSscalar : ∀ t ∈ S, ∀ (W : Mat) (ν : ℂ), W * Wᴴ = 1 → ‖ν‖ = 1 →
        (∀ i, ∑ j, u t i j • A j = ν • (W * A i * Wᴴ)) → ∃ c : ℂ, W = c • 1 := by
      rintro t ⟨ν₀, hν₀, ht⟩ W ν hW hν hWi
      exact huniq t 1 ν₀ (by simp) hν₀ (by simpa using ht) W ν hW hν hWi
    have hSclosed : IsClosed S := by
      have hS : S = Prod.snd '' {p : Metric.sphere (0 : ℂ) 1 × ℝ |
          ∀ i, ∑ j, u p.2 i j • A j = (p.1 : ℂ) • A i} := by
        ext t
        simp [S]
      rw [hS]
      refine isClosedMap_snd_of_compactSpace _ ?_
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_eq ?_ ?_
      · exact continuous_finsetSum _ fun j _ =>
          ((hucont.comp continuous_snd).matrix_elem i j).smul continuous_const
      · exact (continuous_subtypeVal.comp continuous_fst).smul continuous_const
    have h0 : (0 : ℝ) ∈ S := ⟨1, norm_one, fun i => by simp [hu0, Matrix.one_apply]⟩
    have hSopen : ¬ IsOpen S := fun hopen => by
      have huniv := IsClopen.eq_univ ⟨hSclosed, hopen⟩ ⟨0, h0⟩
      obtain ⟨c, hc⟩ := hSscalar t₁ (huniv ▸ Set.mem_univ _) V₁ μ₁ hV₁ hμ₁ hInter₁
      exact hV₁ns c hc
    obtain ⟨t₀, ht₀, hnhds⟩ : ∃ t₀ ∈ S, S ∉ 𝓝 t₀ := by
      by_contra! hall
      exact hSopen (isOpen_iff_mem_nhds.mpr hall)
    have hfreq : ∃ᶠ t in 𝓝 t₀, t ∈ Sᶜ := by
      intro hev
      exact hnhds (by simpa using hev)
    have hne : (𝓝 t₀ ⊓ 𝓟 Sᶜ).NeBot := frequently_mem_iff_neBot.mp hfreq
    let F : Ultrafilter ℝ := Ultrafilter.of (𝓝 t₀ ⊓ 𝓟 Sᶜ)
    have hFn : (F : Filter ℝ) ≤ 𝓝 t₀ := (Ultrafilter.of_le _).trans inf_le_left
    have hFS : ∀ᶠ t in (F : Filter ℝ), t ∈ Sᶜ :=
      ((Ultrafilter.of_le _).trans inf_le_right) (mem_principal_self _)
    -- Limits of the virtual unitaries and phases at the boundary point `t₀`.
    obtain ⟨V₀, hV₀U, hV₀⟩ := (Matrix.isCompact_unitaryGroup (Fin D)).ultrafilter_le_nhds'
      (F.map V) (Ultrafilter.mem_map.mpr
        (univ_mem' fun t => Matrix.mem_unitaryGroup_iff.mpr (hV t)))
    obtain ⟨μ₀, hμ₀U, hμ₀⟩ := (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds'
      (F.map μ) (Ultrafilter.mem_map.mpr
        (univ_mem' fun t => mem_sphere_zero_iff_norm.mpr (hμ t)))
    have hVlim : Tendsto V F (𝓝 V₀) := hV₀
    have hμlim : Tendsto μ F (𝓝 μ₀) := hμ₀
    have hV₀1 : V₀ * V₀ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV₀U
    have hInter₀ : ∀ i, ∑ j, u t₀ i j • A j = μ₀ • (V₀ * A i * V₀ᴴ) := fun i => by
      have hl : Tendsto (fun t => ∑ j, u t i j • A j) F (𝓝 (∑ j, u t₀ i j • A j)) :=
        ((continuous_finsetSum _ fun j _ =>
          (hucont.matrix_elem i j).smul continuous_const).tendsto t₀).mono_left hFn
      have hr : Tendsto (fun t => μ t • (V t * A i * (V t)ᴴ)) F
          (𝓝 (μ₀ • (V₀ * A i * V₀ᴴ))) :=
        hμlim.smul ((hVlim.mul_const _).mul
          ((continuous_id.matrix_conjTranspose.tendsto V₀).comp hVlim))
      exact tendsto_nhds_unique hl (hr.congr fun t => (hInter t i).symm)
    obtain ⟨c, hc⟩ := hSscalar t₀ ht₀ V₀ μ₀ hV₀1 (mem_sphere_zero_iff_norm.mp hμ₀U) hInter₀
    have hcc : c * starRingEnd ℂ c = 1 := by
      have := congrFun (congrFun hV₀1 0) 0
      rw [hc] at this
      simpa [mul_comm] using this
    -- After the change of phase the virtual unitaries tend to `1` and stay nonscalar.
    refine exists_generator_of_tendsto_one (l := (F : Filter ℝ))
      (V := fun t => starRingEnd ℂ c • V t) ?_ (.of_forall fun t => ?_)
      (hFS.mono fun t ht k hk => ?_) (.of_forall fun t => ?_)
    · have := hVlim.const_smul (starRingEnd ℂ c)
      rwa [hc, smul_smul, mul_comm, hcc, one_smul] at this
    · simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hV t,
        Complex.star_def, Complex.conj_conj, hcc, one_smul]
    · refine ht ⟨μ t, hμ t, fun i => ?_⟩
      have hVk : V t = (c * k) • 1 := by
        rw [mul_smul, ← hk, smul_smul, hcc, one_smul]
      have hkk : (c * k) * starRingEnd ℂ (c * k) = 1 := by
        have := congrFun (congrFun (hV t) 0) 0
        rw [hVk] at this
        simpa [mul_comm] using this
      rw [hInter t i, hVk]
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, Complex.star_def]
      rw [mul_comm (starRingEnd ℂ (c * k)), hkk, mul_one]
    · refine commute_kronecker_rowTransferMatrix A (huu t) (μ := μ t) ?_ (hμ t) fun i => ?_
      · simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hV t,
          Complex.star_def, Complex.conj_conj, hcc, one_smul]
      · rw [hInter t i]
        simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Complex.star_def, Complex.conj_conj]
        rw [mul_assoc, hcc, mul_one]

end MPSTensor
