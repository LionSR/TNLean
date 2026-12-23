/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.ChebyshevNestedViability
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeAsymptotics
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.EfficientSoftLowDensityFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.ShortRegionViableFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.IntervalMPOTransfer
import QICLean.Spectral.LowEnergy.ShiftedLowEnergyCoordinates

/-!
# Long-interval fourth-order soft-truncated `Generate` MPO word family for the low-density tree

This file lifts the fourth-order soft-truncation polynomial core
(`exists_soft_low_density_polynomial_core`, `m = 4`, `t = 3 ℓ`, `k = ℓ²`) to arbitrary long
intervals `[p, r)` (`4 ℓ < r - p`) at the tightened `1 / 10000` calibration of
`SoftLDTreeCalibration.lean` and `SoftLDTreeAsymptotics.lean`, establishing:

1. **`IsSoftLDLongIntervalWordFamily`**: per-interval certificate predicate for a family
   `W : Fin n → Matrix ...` chosen before admissible bulk estimates `e_j - 10 ≤ pc_j ≤ e_j` and
   cutoffs `0 ≤ η ≤ η_max`, witnessing `1 / 10000` window bracketing, strict contraction
   `D_single⁶ Δ < 10⁻⁵`, and multi-round word-power viability improvement.
2. **`soft_ld_tree_window_closeness_and_viability`**: per-cutoff (`0 ≤ η ≤ η_max`) `1 / 10000`
   window bracketing, strict contraction `D_single⁶ Δ < 10⁻⁵`, and multi-round word-power
   viability improvement from a common polynomial decomposition of the soft approximant `Ghat`.
3. **`exists_long_interval_fourthOrder_soft_ld_word_family`**: for every `L, q ≥ 2`, `w > 0`,
   `η_max ≥ 0`, and every long interval `[p, r)` (`4 ℓ < r - p`), inward effective cuts and
   `exists_common_collar_mpo_tensor_family` extend the core family to a single family of
   `n ≤ D_single = Dc²` middle operators `W` satisfying `IsSoftLDLongIntervalWordFamily` with
   explicit open-boundary MPO bond certificate `IsOpenMPS (r - p) (q * q) ((bond + 2)^k)`.

This supports ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` (lines 1424–1437) and
`t:alg2` (lines 1869–1878).

**Scope restriction (long intervals, running time, and lower-estimate convention):** long intervals
satisfy `4 ℓ < r - p`, computational running time is outside scope, and soft-truncation centers
satisfy the one-sided lower-estimate convention `e_j - 10 ≤ pc_j ≤ e_j`. See
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex` and
`docs/paper-gaps/alvv16_low_energy_family_scope.tex`.
-/

open ManyBody (interval)
open Matrix TNLean.MPS.AreaLaw
open scoped BigOperators Kronecker TensorProduct Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

/-! ## Long-interval soft word-family certificate predicate -/

/-- Per-interval certificate for a fourth-order soft-truncated `Generate` MPO word family
`W : Fin n → Matrix ...` on `[p0, r0)` (`m = 4`, `t = 3 ℓ`, `k = ℓ²`, `D_single = Dc²`):
five-region cuts with attained regional minima `e_j` exist such that `W` (chosen before every
admissible regional bulk estimate `pc : Fin 5 → ℝ` with `e_j - 10 ≤ pc_j ≤ e_j` and every
`0 ≤ η ≤ η_max`) witnesses a Hermitian soft approximant `Ghat` (`‖Gsoft - Ghat‖ ≤ ξ`,
`‖Ghat‖ ≤ Msoft + ξ ≤ 31 ℓ`), `1 / 10000`-close spectral windows `Tlo ≤ Thi` bracketing `G(η)` and
`G(η - 3 w)`, strict contraction `D_single⁶ Δ < 10⁻⁵`, and multi-round (`∀ pow : ℕ`) ordered-word
viability improvement. ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` (lines 1424–1437)
and `t:alg2` (lines 1869–1878). -/
def IsSoftLDLongIntervalWordFamily {L q : ℕ} (hq : 2 ≤ q) (w etaMax : ℝ)
    (p0 r0 : ℕ) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    {n : ℕ} (W : Fin n → Matrix (interval L p0 r0 → Fin q) (interval L p0 r0 → Fin q) ℂ) : Prop :=
  let g := min w 1
  let ell := softLDTreeEll q w etaMax
  let m : ℕ := 4
  let t := 3 * (ell : ℝ)
  let k := ell ^ 2
  let Dc := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
  let Dsingle := Dc ^ 2
  let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
  let xi := min 1 (g ^ 4 / (4000000 * (Msoft + 8)))
  let J := interval L p0 r0
  let midConfig := J → Fin q
  let extConfig := {v // v ∉ J} → Fin q
  let split := (ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) J).trans (Equiv.prodComm _ _)
  let Tm := ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split).trans
    ((EuclideanSpace.basisFun extConfig ℂ).tensorProduct
      (EuclideanSpace.basisFun midConfig ℂ)).repr.symm).trans
    (TensorProduct.commIsometry ℂ (EuclideanSpace ℂ extConfig)
      (EuclideanSpace ℂ midConfig))
  let _ : Nonempty (Fin L → Fin q) :=
    ⟨fun _ ↦ ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hq⟩⟩
  let hRaw : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
    hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
  ∃ (a b : ℕ) (_hab : a + 2 * ell ≤ b) (_hb : b + 2 * ell ≤ L - 1),
    let Sbulk : Finset (Fin 5) := {0, 2, 4}
    let cuts : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, L]
    let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
      fun j ↦ Φ.partialHamiltonian (Finset.univ.filter
        (fun i : Fin (L - 1) ↦ cuts j.castSucc ≤ i.val ∧ i.val + 1 < cuts j.succ))
    let crossings := Finset.univ.filter
      (fun i : Fin (L - 1) ↦ i.val + 1 ∈
        ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
    let Y := Φ.partialHamiltonian crossings
    ∃ (e : Fin 5 → ℝ) (x : (Fin L → Fin q) → ℂ) (E : ℝ),
      star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧ 0 ≤ E ∧ E ≤ 4 ∧
      ∀ (pc : Fin 5 → ℝ),
        (∀ j : Fin 5, j ∈ Sbulk → e j - 10 ≤ pc j) →
        (∀ j : Fin 5, j ∈ Sbulk → pc j ≤ e j) →
        let Fraw : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
          fun j ↦ (pc j : ℂ) • 1 + cfc (Real.softTruncation t m) (A j - (pc j : ℂ) • 1)
        let Gsoft : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
          (∑ j, ((if j ∈ Sbulk then Fraw j else A j) - (e j : ℂ) • 1)) + Y
        ∃ (Ghat : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
          (_hGhat : Ghat.IsHermitian),
          ‖Gsoft - Ghat‖ ≤ xi ∧ ‖Ghat‖ ≤ Msoft + xi ∧ ‖Ghat‖ ≤ 31 * (ell : ℝ) ∧
          ∀ eta : ℝ, 0 ≤ eta → eta ≤ etaMax →
            ∃ (Thi Tlo : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (Delta : ℝ),
              0 ≤ Delta ∧ Tlo ≤ Thi ∧
              Submodule.IsCloseTo (1 / 10000) (G eta) Thi ∧
              Submodule.IsCloseTo (1 / 10000) Tlo (G (eta - 3 * w)) ∧
              (Dsingle : ℝ) ^ 6 * Delta < 1 / 100000 ∧
              ∀ (pow : ℕ) (Ssub : Submodule ℂ (EuclideanSpace ℂ midConfig)) (delta : ℝ),
                Submodule.IsViable (F := EuclideanSpace ℂ extConfig) delta Ssub
                  (Thi.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
                let grow := ⨆ u : Fin pow → Fin n, Ssub.map
                  ((List.ofFn (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := midConfig)
                    (W (u j)))).prod : _ →ₗ[ℂ] _)
                Module.finrank ℂ grow ≤ n ^ pow * Module.finrank ℂ Ssub ∧
                  Submodule.IsViable (F := EuclideanSpace ℂ extConfig)
                    (Delta ^ pow / (1 - delta) ^ 2) grow
                    (Tlo.map Tm.toLinearEquiv.toLinearMap)

/-! ## Per-cutoff window bracketing and word-power viability -/

private lemma spectralSpanLE_eq_bot_of_lt_minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {c : ℝ}
    (hc : c < minEigenvalue hH) :
    Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues c = ⊥ := by
  unfold Submodule.spectralSpanLE
  rw [Submodule.span_eq_bot]
  rintro x ⟨v, hv, rfl⟩
  exact absurd (hv.trans_lt hc) (not_lt.mpr (minEigenvalue_le hH v))

private lemma trivial_word_window_of_lt_three_w
    {ι mid ext : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype mid] [DecidableEq mid]
    [Fintype ext] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {eta w : ℝ} {Dsingle n : ℕ}
    (h3w : eta < 3 * w)
    (Tm : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ mid ⊗[ℂ] EuclideanSpace ℂ ext)
    (W : Fin n → Matrix mid mid ℂ) :
    ∃ (Thi Tlo : Submodule ℂ (EuclideanSpace ℂ ι)) (Delta : ℝ),
      0 ≤ Delta ∧ Tlo ≤ Thi ∧
      Submodule.IsCloseTo (1 / 10000)
        (Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH + eta))
        Thi ∧
      Submodule.IsCloseTo (1 / 10000) Tlo
        (Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues
          (minEigenvalue hH + (eta - 3 * w))) ∧
      (Dsingle : ℝ) ^ 6 * Delta < 1 / 100000 ∧
      ∀ (pow : ℕ) (Ssub : Submodule ℂ (EuclideanSpace ℂ mid)) (delta : ℝ),
        Submodule.IsViable (F := EuclideanSpace ℂ ext) delta Ssub
          (Thi.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
        let grow := ⨆ u : Fin pow → Fin n, Ssub.map
          ((List.ofFn (fun j ↦
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := mid) (W (u j)))).prod : _ →ₗ[ℂ] _)
        Module.finrank ℂ grow ≤ n ^ pow * Module.finrank ℂ Ssub ∧
          Submodule.IsViable (F := EuclideanSpace ℂ ext)
            (Delta ^ pow / (1 - delta) ^ 2) grow
            (Tlo.map Tm.toLinearEquiv.toLinearMap) := by
  have hbot : Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues
      (minEigenvalue hH + (eta - 3 * w)) = ⊥ :=
    spectralSpanLE_eq_bot_of_lt_minEigenvalue hH (by linarith only [h3w])
  refine ⟨Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH + eta),
    ⊥, 0, le_rfl, bot_le, ?_, ?_, by norm_num, ?_⟩
  · rw [Submodule.isCloseTo_iff]
    intro v hv; rw [Submodule.starProjection_eq_self_iff.mpr hv]
    nlinarith only [sq_nonneg ‖v‖]
  · rw [hbot, Submodule.isCloseTo_iff]; intro v hv; rw [Submodule.mem_bot] at hv; simp only
      [one_div, hv, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Submodule.starProjection_bot, zero_apply, Std.le_refl]
  · intro pow Ssub _ _ _ grow
    refine ⟨?_, ?_⟩
    · let f : (Fin pow → Fin n) → Submodule ℂ (EuclideanSpace ℂ mid) := fun u ↦
        Ssub.map ((List.ofFn (fun j ↦
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := mid) (W (u j)))).prod).toLinearMap
      calc Module.finrank ℂ (⨆ u, f u : Submodule ℂ (EuclideanSpace ℂ mid))
          ≤ ∑ u, Module.finrank ℂ (f u) := Submodule.finrank_iSup_le_sum f
        _ ≤ ∑ _u : Fin pow → Fin n, Module.finrank ℂ Ssub :=
            Finset.sum_le_sum fun _ _ ↦ Submodule.finrank_map_le _ _
        _ = n ^ pow * Module.finrank ℂ Ssub := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              smul_eq_mul]
    · change Submodule.IsCloseTo _ _ (Submodule.map Tm.toLinearEquiv.toLinearMap ⊥)
      rw [Submodule.map_bot, Submodule.isCloseTo_iff]
      intro v hv; rw [Submodule.mem_bot] at hv; simp only [hv, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, map_zero, Std.le_refl]

/-- Per-cutoff (`0 ≤ η ≤ η_max`) tightened `1 / 10000` window bracketing, strict contraction
`D_single⁶ Δ < 10⁻⁵`, and multi-round word-power viability improvement from a common degree-`ℓ²`
polynomial decomposition of the fourth-order soft approximant `Ghat` (handling `η < 3 w` via the
trivial zero lower window). Auxiliary to ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient`
(lines 1424–1437) and `t:alg2` (lines 1869–1878). -/
theorem soft_ld_tree_window_closeness_and_viability
    {L q p0 r0 n : ℕ} (hq : 2 ≤ q) {w etaMax : ℝ} (hw : 0 < w) (hetaMax : 0 ≤ etaMax)
    {Φ : ManyBody.BondInteraction L q}
    (hRaw : Φ.hamiltonian.IsHermitian)
    {bH : OrthonormalBasis (Fin L → Fin q) ℂ (EuclideanSpace ℂ (Fin L → Fin q))}
    {aH : (Fin L → Fin q) → ℝ}
    {E mu0 cc : ℝ}
    (hraw_eq : ∀ u : ℝ, Submodule.spectralSpanLE bH aH (E + u) =
      Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
        (let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hq⟩⟩
         minEigenvalue hRaw + u))
    (hE4 : E ≤ 4) (hmu30 : -30 ≤ mu0) (hmuE : mu0 ≤ E) (hcc0 : 0 ≤ cc) (hcc4 : cc ≤ 4)
    {Gsoft Ghat : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hG : Gsoft.IsHermitian) (hGhat : Ghat.IsHermitian)
    (W : Fin n → Matrix (interval L p0 r0 → Fin q) (interval L p0 r0 → Fin q) ℂ)
    (hError : ‖Gsoft - Ghat‖ ≤
      let g := min w 1
      let ell := softLDTreeEll q w etaMax
      let Msoft := 3 * (3 * (ell : ℝ)) * (1 + Real.log (4 : ℝ)) + 4 * (ell : ℝ) + 34
      min 1 (g ^ 4 / (4000000 * (Msoft + 8))))
    (hNorm : ‖Ghat‖ ≤
      let g := min w 1
      let ell := softLDTreeEll q w etaMax
      let Msoft := 3 * (3 * (ell : ℝ)) * (1 + Real.log (4 : ℝ)) + 4 * (ell : ℝ) + 34
      Msoft + min 1 (g ^ 4 / (4000000 * (Msoft + 8))))
    (hpoly : ∀ Q : Polynomial ℂ, Q.natDegree ≤ (softLDTreeEll q w etaMax) ^ 2 →
      ∃ M : Fin n → Matrix ({v // v ∉ interval L p0 r0} → Fin q)
          ({v // v ∉ interval L p0 r0} → Fin q) ℂ,
        Polynomial.aeval Ghat Q = (∑ i, M i ⊗ₖ W i).submatrix
          ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) (interval L p0 r0)).trans
            (Equiv.prodComm _ _))
          ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) (interval L p0 r0)).trans
            (Equiv.prodComm _ _)))
    (hwindows : ∀ (eta T hwin wbuf : ℝ), 0 ≤ eta → 0 < hwin → 0 < wbuf →
      let ell := softLDTreeEll q w etaMax
      let t := 3 * (ell : ℝ)
      let U := 2 * (eta + 30 + 3 * cc + 2)
      U ≤ t → U ≤ T → eta + 3 * cc + 12 ≤ T →
      let rhoH := 3 * ((8 * cc) * Real.exp (-(T - eta - 3 * cc - 12) / 8) +
        (t / ((4 : ℕ) : ℝ)) * (T / t) ^ (4 : ℕ))
      let rhoG := 3 * ((8 * cc) * Real.exp (-(T - U) / 8) +
        (t / ((4 : ℕ) : ℝ)) * (T / t) ^ (4 : ℕ))
      let count := ⌈(eta + hwin) / (2 * hwin)⌉₊
      0 ≤ E - mu0 ∧ E - mu0 ≤ rhoG ∧
        Submodule.IsCloseTo ((count : ℝ) * (rhoH + hwin) ^ 2 / (wbuf + hwin) ^ 2)
          (Submodule.spectralSpanLE hG.eigenvectorBasis hG.eigenvalues (mu0 + eta + rhoG + wbuf))
          (Submodule.spectralSpanLE bH aH (E + eta)) ∧
        Submodule.IsCloseTo ((count : ℝ) * (rhoG + hwin) ^ 2 / (wbuf + hwin) ^ 2)
          (Submodule.spectralSpanLE bH aH (E + eta + wbuf))
          (Submodule.spectralSpanLE hG.eigenvectorBasis hG.eigenvalues (mu0 + eta)))
    {eta : ℝ} (heta0 : 0 ≤ eta) (hetaMax_le : eta ≤ etaMax) :
    let ell := softLDTreeEll q w etaMax
    let k := ell ^ 2
    let Dc := (4 * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
    let Dsingle := Dc ^ 2
    let J := interval L p0 r0
    let midConfig := J → Fin q
    let extConfig := {v // v ∉ J} → Fin q
    let split := (ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) J).trans (Equiv.prodComm _ _)
    let Tm := ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split).trans
      ((EuclideanSpace.basisFun extConfig ℂ).tensorProduct
        (EuclideanSpace.basisFun midConfig ℂ)).repr.symm).trans
      (TensorProduct.commIsometry ℂ (EuclideanSpace ℂ extConfig)
        (EuclideanSpace ℂ midConfig))
    let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hq⟩⟩
    ∃ (Thi Tlo : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (Delta : ℝ),
      0 ≤ Delta ∧ Tlo ≤ Thi ∧
      Submodule.IsCloseTo (1 / 10000)
        (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
          (minEigenvalue hRaw + eta)) Thi ∧
      Submodule.IsCloseTo (1 / 10000) Tlo
        (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
          (minEigenvalue hRaw + (eta - 3 * w))) ∧
      (Dsingle : ℝ) ^ 6 * Delta < 1 / 100000 ∧
      ∀ (pow : ℕ) (Ssub : Submodule ℂ (EuclideanSpace ℂ midConfig)) (delta : ℝ),
        Submodule.IsViable (F := EuclideanSpace ℂ extConfig) delta Ssub
          (Thi.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
        let grow := ⨆ u : Fin pow → Fin n, Ssub.map
          ((List.ofFn (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := midConfig)
            (W (u j)))).prod : _ →ₗ[ℂ] _)
        Module.finrank ℂ grow ≤ n ^ pow * Module.finrank ℂ Ssub ∧
          Submodule.IsViable (F := EuclideanSpace ℂ extConfig)
            (Delta ^ pow / (1 - delta) ^ 2) grow
            (Tlo.map Tm.toLinearEquiv.toLinearMap) := by
  intro ell k Dc Dsingle J midConfig extConfig split Tm config
  have : Nonempty (Fin L → Fin q) := config
  by_cases h3w : 3 * w ≤ eta
  · let g := min w 1
    let t := 3 * (ell : ℝ)
    let Msoft := 3 * t * (1 + Real.log (4 : ℝ)) + 4 * (ell : ℝ) + 34
    let xi := min 1 (g ^ 4 / (4000000 * (Msoft + 8)))
    have hGnorm : ‖Gsoft‖ ≤ Msoft + 2 := by
      have htri : ‖Gsoft‖ ≤ ‖Ghat‖ + ‖Gsoft - Ghat‖ := by
        simpa [sub_add_cancel] using norm_add_le (Gsoft - Ghat) Ghat |>.trans_eq (add_comm _ _)
      have hxi1 : xi ≤ 1 := min_le_left _ _
      linarith only [htri, hNorm, hError, hxi1]
    with_reducible_and_instances
      obtain ⟨hxi_pos, hhwin, ⟨heta1_nn, hU1t, hU1T, hT1⟩, ⟨heta2_nn, hU2t, hU2T, hT2⟩,
        hL2_nn, hL1, hL2, hP1, hP0, hsep, hend, hstrict⟩ :=
        softLDTree_window_scalar_bounds hq hw hetaMax hE4 hmu30 hmuE hcc0 hcc4
          heta0 hetaMax_le h3w hGnorm
    let Bres := g ^ 2 / (100000000 * (8 * etaMax + 24))
    let T := 2 * (etaMax + 44) + 8 * Real.log (192 / Bres)
    let hwin := g ^ 2 / (50000 * (8 * eta + 24))
    let eta1 := eta - 3 * w
    let eta2 := eta - w / 2
    let rhoH1 := 3 * ((8 * cc) * Real.exp (-(T - eta1 - 3 * cc - 12) / 8) +
      (t / ((4 : ℕ) : ℝ)) * (T / t) ^ (4 : ℕ))
    let rho1 := 3 * ((8 * cc) * Real.exp (-(T - 2 * (eta1 + 30 + 3 * cc + 2)) / 8) +
      (t / ((4 : ℕ) : ℝ)) * (T / t) ^ (4 : ℕ))
    let rho2 := 3 * ((8 * cc) * Real.exp (-(T - 2 * (eta2 + 30 + 3 * cc + 2)) / 8) +
      (t / ((4 : ℕ) : ℝ)) * (T / t) ^ (4 : ℕ))
    let L1 := (⌈(eta1 + hwin) / (2 * hwin)⌉₊ : ℝ) * (rhoH1 + hwin) ^ 2 / (w / 2 + hwin) ^ 2
    let L2 := (⌈(eta2 + hwin) / (2 * hwin)⌉₊ : ℝ) * (rho2 + hwin) ^ 2 / (w / 2 + hwin) ^ 2
    let c1 := mu0 + eta - w
    let c0 := mu0 + eta - 2 * w + rho1
    with_reducible_and_instances
      obtain ⟨-, -, hR1, -⟩ := hwindows eta1 T hwin (w / 2) heta1_nn hhwin (by positivity)
        hU1t hU1T hT1
    with_reducible_and_instances
      obtain ⟨-, -, -, hR2⟩ := hwindows eta2 T hwin (w / 2) heta2_nn hhwin (by positivity)
        hU2t hU2T hT2
    with_reducible_and_instances
      obtain ⟨hHi_raw, hLo_raw⟩ := soft_low_density_window_closeness hG hGhat bH aH E mu0 eta w
        rho1 xi L1 L2 hxi_pos hw hL2_nn hError hR1 hR2
    change L1 ≤ 1 / 50000 at hL1
    change L2 ≤ 1 / 50000 at hL2
    change softWindowPerturbationLoss ‖Gsoft‖ xi w (mu0 + eta - w) ≤ 1 / 50000 at hP1
    change softWindowPerturbationLoss ‖Gsoft‖ xi w (mu0 + eta - 2 * w + rho1 - w / 2) ≤
      1 / 50000 at hP0
    refine ⟨Submodule.spectralSpanLE hGhat.eigenvectorBasis hGhat.eigenvalues c1,
      Submodule.spectralSpanLE hGhat.eigenvectorBasis hGhat.eigenvalues c0,
      (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2,
      sq_nonneg _, Submodule.spectralSpanLE_mono_cutoff _ _ hsep.le,
      by
        rw [← hraw_eq eta]
        exact hHi_raw.of_le ((mul_le_mul_of_nonneg_left (add_le_add hL2 hP1) two_pos.le).trans
          (by norm_num)),
      by
        rw [← hraw_eq (eta - 3 * w)]
        exact hLo_raw.of_le ((mul_le_mul_of_nonneg_left (add_le_add hP0 hL1) two_pos.le).trans
          (by norm_num)),
      hstrict, ?_⟩
    exact soft_low_density_chebyshev_word_power_viability split Ghat hGhat W hpoly c0 c1
      (Msoft + xi) hsep hend hNorm
  · push Not at h3w
    exact trivial_word_window_of_lt_three_w (Dsingle := Dsingle) hRaw h3w Tm W

/-! ## Long-interval fourth-order soft `Generate` word family -/

/-- **Long-interval fourth-order soft-truncated `Generate` MPO word family (`1 / 10000` closeness,
single-base `D_single = Dc²`):** for every `L, q ≥ 2`, `w > 0`, `η_max ≥ 0`, and every long
interval `[p0, r0)` (`4 ℓ < r0 - p0`), constructs a single family of `n ≤ D_single = Dc²` middle
operators `W : Fin n → Matrix ...` satisfying `IsSoftLDLongIntervalWordFamily` with explicit
open-boundary MPO bond certificate `IsOpenMPS (r0 - p0) (q * q) ((bond + 2)^k)`, chosen before
every admissible regional energy estimate `pc : Fin 5 → ℝ` (`e_j - 10 ≤ pc_j ≤ e_j`) and every
`0 ≤ η ≤ η_max`. ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` (lines 1424–1437) and
`t:alg2` (lines 1869–1878). -/
theorem exists_long_interval_fourthOrder_soft_ld_word_family
    (q : ℕ) (hq : 2 ≤ q) (w : ℝ) (hw : 0 < w) (etaMax : ℝ) (hetaMax : 0 ≤ etaMax)
    (L p0 r0 : ℕ) (hpr : p0 ≤ r0) (hrL : r0 ≤ L)
    (hlong : 4 * softLDTreeEll q w etaMax < r0 - p0)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let g := min w 1
    let S := fourthOrderLogScale q g etaMax
    let ell := softLDTreeEll q w etaMax
    let m : ℕ := 4
    let t := 3 * (ell : ℝ)
    let k := ell ^ 2
    let Dc := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
    let Dsingle := Dc ^ 2
    let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
    let xi := min 1 (g ^ 4 / (4000000 * (Msoft + 8)))
    let heatWeight := t * (2 : ℝ) ^ (m + 1)
    let clusterBase := 2 * (Real.exp (1 / 3 : ℝ) - 1)
    let order := max 1 ⌈(Real.log (max 1 (((L - 1 : ℕ) : ℝ) ^ 2)) -
      Real.log (Real.log (1 + xi / heatWeight))) / (-Real.log clusterBase)⌉₊
    let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
    let J := interval L p0 r0
    let eJ := intervalShiftOrderIso hpr hrL
    let midConfig := J → Fin q
    100 ≤ ell ∧ 2 ≤ Dsingle ∧ 0 < xi ∧
      Real.log (Dsingle : ℝ) ≤ 1162 * (ell : ℝ) * S ∧
      (Dsingle : ℝ) ≤ Real.exp (1162 * (ell : ℝ) * S) ∧
      Msoft + xi ≤ 31 * (ell : ℝ) ∧
      (((bond + 2) ^ k : ℕ) : ℝ) ≤
        Real.exp (11 * (ell : ℝ) ^ 2 * (10 * Real.log ((L : ℝ) + 2) + 101 * S) *
          Real.log (q : ℝ)) ∧
      ∃ (n : ℕ) (W : Fin n → Matrix midConfig midConfig ℂ),
        n ≤ Dsingle ∧
        (∀ i, IsOpenMPS (r0 - p0) (q * q) ((bond + 2) ^ k) (fun x ↦ W i
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (x (eJ.symm v))).1)
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (x (eJ.symm v))).2))) ∧
        IsSoftLDLongIntervalWordFamily hq w etaMax p0 r0 Φ h0 W := by
  cases L with
  | zero => omega
  | succ N =>
    intro g S ell m t k Dc Dsingle Msoft xi heatWeight clusterBase order bond J eJ midConfig
    obtain ⟨hell100, _, hDsingle2, hxi_pos, hlogDsingle, hDsingle_exp, hMxi, hbond_bound⟩ :=
      softLDTree_parameter_summary (L := N + 1) hq hw hetaMax
    have hell1 : 1 ≤ ell := by omega
    have hk1 : 1 ≤ k := Nat.one_le_pow 2 ell hell1
    have hell100R : (100 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell100
    have hscale : 3 * (m : ℝ) ≤ t := by
      change 3 * ((4 : ℕ) : ℝ) ≤ 3 * (ell : ℝ); push_cast; linarith only [hell100R]
    refine ⟨hell100, hDsingle2, hxi_pos, hlogDsingle, hDsingle_exp, hMxi, hbond_bound, ?_⟩
    let a := max p0 ell - ell
    let b := min r0 (N + 1 - ell) - ell - 1
    obtain ⟨haEnd, hbEnd, hab, hb0, hpc0, _, hrd0, _, _, _, _, _, hcard⟩ :=
      inward_effective_cuts (N + 1) ell p0 r0 hell1 hpr hrL hlong
    have hb : b + 2 * ell ≤ N := by simpa only [Nat.add_sub_cancel] using hb0
    have hpc : p0 ≤ a + ell := hpc0.trans_eq haEnd.symm
    have hcd : a + ell ≤ b + ell + 1 := by omega
    have hdr : b + ell + 1 ≤ r0 := hbEnd.trans_le hrd0
    with_reducible_and_instances
      obtain ⟨e, x, E, hx, hxe, he, hE0, hE4, hground, bH, aH, hEigH, Acore, C, hrest⟩ :=
        exists_soft_low_density_polynomial_core q ell m k t xi hq hell1 (by decide) hk1 hscale
          hxi_pos N a b hab hb Φ h0 h1
    obtain ⟨n0, W0, hn0, hW0bond, hcenter0⟩ := hrest
    obtain ⟨n, W, hn, hWbond_max, hTransfer⟩ := exists_common_collar_mpo_tensor_family
      (L := N + 1) (q := q) (c := a + ell) (d := b + ell + 1)
      (p := p0) (r := r0) (n := n0) (B := (bond + 2) ^ k)
      (by omega) hpc hcd hdr hrL W0 hW0bond
    have hnD : n ≤ Dsingle := by
      rw [hn]
      exact common_collar_count_le_precenter_square q m k ell n0 _
        (by omega) hk1 (hcard.trans (Nat.mul_le_mul_right ell (by decide : 2 ≤ 4))) hn0
    have hWbond : ∀ i, IsOpenMPS (r0 - p0) (q * q) ((bond + 2) ^ k) (fun x ↦ W i
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (x (eJ.symm v))).1)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (x (eJ.symm v))).2)) := by
      simpa only [max_eq_right (one_le_pow₀ (by omega : 1 ≤ bond + 2))] using hWbond_max
    refine ⟨n, W, hnD, hWbond, ?_⟩
    unfold IsSoftLDLongIntervalWordFamily
    intro g' ell' m' t' k' Dc' Dsingle' Msoft' xi' J' midConfig' extConfig' split' Tm'
      config hRaw G
    have : Nonempty (Fin (N + 1) → Fin q) := config
    refine ⟨a, b, hab, hb, ?_⟩
    intro Sbulk cuts A crossings Y
    -- Identify shifted Hamiltonian spectral spans with raw Hamiltonian spectral spans.
    let Hshift := Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1
    with_reducible_and_instances
      have hHshift : Hshift.IsHermitian :=
        hRaw.sub (Matrix.isHermitian_one.smul (by simp [isSelfAdjoint_iff]))
    obtain ⟨z0, hz0, hHz0, hHmin⟩ := hground
    have hraw_eq (u : ℝ) : Submodule.spectralSpanLE bH aH (E + u) =
        Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
          (minEigenvalue hRaw + u) :=
      (Submodule.spectralSpanLE_eq_of_eigenbases bH hHshift.eigenvectorBasis aH
        hHshift.eigenvalues hEigH hHshift.toEuclideanCLM_eigenvectorBasis (E + u)).trans
        ((hRaw.spectralSpanLE_centered_ground_of_eq hHshift (∑ j, e j) E z0 rfl
          hz0 hHz0 hHmin).2 u)
    have hCc4 : (crossings.card : ℝ) ≤ 4 := by
      have hc : crossings.card ≤ 4 := by
        calc crossings.card
            ≤ ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ).card :=
              Finset.card_le_card_of_injOn (fun i : Fin N ↦ i.val + 1)
                (fun i hi ↦ by simpa only [Finset.coe_insert, Finset.coe_singleton,
                    Set.mem_insert_iff, Nat.add_right_cancel_iff, Set.mem_singleton_iff,
                    Nat.add_one_sub_one, Finset.mem_insert, Finset.mem_singleton, Finset.coe_filter,
                    Finset.mem_univ, true_and, Set.mem_ofPred_eq, crossings] using hi)
                (fun i _ j _ hij ↦ Fin.ext (by simpa using hij))
          _ ≤ 4 := Finset.card_le_four
      exact_mod_cast hc
    refine ⟨e, x, E, hx, hxe, he, hE0, hE4, ?_⟩
    intro pc hpl hpu Fraw Gsoft
    obtain ⟨hG, hGhat, hError, hNorm, hpoly0, mu0, hmu30, hmuE, hwindows⟩ := hcenter0 pc hpl hpu
    let Ksites := interval (N + 1) (a + 2 * ell) (b + 1)
    let eK := intervalShiftOrderIso
      (hab.trans (Nat.le_succ b))
      (Nat.succ_le_succ ((Nat.le_add_right b (2 * ell)).trans hb))
    let Ghat : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
      Gsoft - Fraw 2 + (pc 2 : ℂ) • 1 +
        ManyBody.place (X := fun _ ↦ Fin q) Ksites
          (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding
            (MPOTensor.traceChainOperator Acore
              (∑ j : Fin (m + 1), (Real.exp ((pc 2 - e 2) / t) : ℂ) ^ j.val • C j)))
    refine ⟨Ghat, hGhat, hError, hNorm, hNorm.trans hMxi, ?_⟩
    intro eta heta0 hetaMax_le
    have hwindow := soft_ld_tree_window_closeness_and_viability hq hw hetaMax hRaw hraw_eq hE4
      hmu30 hmuE (Nat.cast_nonneg _) hCc4 hG hGhat W hError hNorm (fun Q hQ ↦
        (hTransfer (Polynomial.aeval Ghat Q) (hpoly0 Q hQ)).imp fun _ h ↦ h.1)
      hwindows heta0 hetaMax_le
    exact hwindow

end TNLean.MPS.AreaLaw.ALVV
