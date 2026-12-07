/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeAsymptotics
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.EfficientSoftLowDensityFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.PrecenterCollarCount
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.IntervalMPOTransfer
import QICLean.Spectral.LowEnergy.ShiftedLowEnergyCoordinates

/-!
# Long-interval fourth-order soft-truncated `Generate` MPO word family for the low-density tree

This file lifts the fourth-order soft-truncation polynomial core
(`exists_soft_low_density_polynomial_core`, `m = 4`, `t = 3 ℓ`, `k = ℓ²`) to arbitrary long
intervals `[p, r)` (`4 ℓ < r - p`) at the tightened `1 / 10000` calibration of
`SoftLDTreeCalibration.lean` and `SoftLDTreeAsymptotics.lean`, establishing:

1. **`soft_low_density_chebyshev_word_power_viability`**: multi-round (`∀ a : ℕ`) ordered-word
   viability improvement between nested spectral windows `Tlo ≤ Thi` from a common degree-`k`
   conjugated polynomial decomposition, combining `TensorProduct.pow_sum_mapL_eq_sum_words` with
   `Submodule.IsViable.spectralProjector_between_cutoffs`.
2. **`soft_ld_tree_window_closeness_and_viability`**: per-cutoff (`0 ≤ η ≤ η_max`) `1 / 10000`
   window bracketing, strict contraction `D_single⁶ Δ < 10⁻⁵`, and multi-round word-power
   viability improvement from a common polynomial decomposition of the soft approximant `Ghat`.
3. **`exists_long_interval_fourthOrder_soft_ld_word_family`**: for every `L, q ≥ 2`, `w > 0`,
   `η_max ≥ 0`, and every long interval `[p, r)` (`4 ℓ < r - p`), inward effective cuts and
   `exists_common_collar_mpo_tensor_family` extend the core family to a single family of
   `n ≤ D_single = Dc²` middle operators `W : Fin n → Matrix ...` chosen **before** every
   admissible regional energy estimate `pc : Fin 5 → ℝ` (`e_j - 10 ≤ pc_j ≤ e_j`) and every
   `0 ≤ η ≤ η_max`, with explicit open-boundary MPO bond certificate
   `IsOpenMPS (r - p) (q * q) ((bond + 2)^k)`.

This supports ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` (lines 1424–1437) and
`t:alg2` (lines 1869–1878).

**Scope restriction (long intervals, running time, and lower-estimate convention):** long intervals
satisfy `4 ℓ < r - p`, computational running time is outside scope, and soft-truncation centers
satisfy the one-sided lower-estimate convention `e_j - 10 ≤ pc_j ≤ e_j`. See
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex` and
`docs/paper-gaps/alvv16_low_energy_family_scope.tex`.
-/

open ManyBody (interval)
open Matrix QuantumCircuit TNLean.MPS.AreaLaw
open scoped BigOperators Kronecker TensorProduct Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

/-! ## Multi-round nested Chebyshev word-power viability -/

/-- Multi-round (`∀ pow : ℕ`) ordered-word viability improvement between nested spectral windows
`Tlo ≤ Thi` from a common degree-`k` Kronecker polynomial decomposition of a Hermitian matrix `B`.
Combines `Submodule.exists_isSpectralProjector_chebyshev`,
`TensorProduct.pow_sum_mapL_eq_sum_words`, and
`Submodule.IsViable.spectralProjector_between_cutoffs`. ALVV, arXiv:1602.08828v2, Theorems
`t:aisgapless` (lines 1037–1041) and `t:alg1` (lines 1777–1817). -/
theorem soft_low_density_chebyshev_word_power_viability
    {σ e m : Type*} [Fintype σ] [DecidableEq σ] [Fintype e]
    [Fintype m] [DecidableEq m] {n k : ℕ}
    (split : σ ≃ e × m) (B : Matrix σ σ ℂ) (hB : B.IsHermitian)
    (W : Fin n → Matrix m m ℂ)
    (hpoly : ∀ Q : Polynomial ℂ, Q.natDegree ≤ k →
      ∃ M : Fin n → Matrix e e ℂ,
        Polynomial.aeval B Q = (∑ i, M i ⊗ₖ W i).submatrix split split)
    (c0 c1 upper : ℝ) (hsep : c0 < c1) (hend : c1 ≤ upper) (hNorm : ‖B‖ ≤ upper) :
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split
    let Phi := ((EuclideanSpace.basisFun e ℂ).tensorProduct
      (EuclideanSpace.basisFun m ℂ)).repr
    let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
      (EuclideanSpace ℂ e) (EuclideanSpace ℂ m))
    let A : Fin n → EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m :=
      fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W r)
    let lower := (Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues c0).map
      Tm.toLinearEquiv.toLinearMap
    let higher := (Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues c1).map
      Tm.toLinearEquiv.toLinearMap
    let Delta := (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((c1 - c0) / (upper - c0)))) ^ 2
    ∀ (pow : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ m)) (delta : ℝ),
      Submodule.IsViable (F := EuclideanSpace ℂ e) delta S higher → delta < 1 →
      let grow := ⨆ w : Fin pow → Fin n,
        S.map ((List.ofFn (fun j ↦ A (w j))).prod : _ →ₗ[ℂ] _)
      Module.finrank ℂ grow ≤ n ^ pow * Module.finrank ℂ S ∧
        Submodule.IsViable (F := EuclideanSpace ℂ e)
          (Delta ^ pow / (1 - delta) ^ 2) grow lower := by
  classical
  intro U Phi Tm A lower higher Delta
  obtain ⟨hK, _, hupper, hmap⟩ :=
    Matrix.exists_canonical_isometric_spectral_data B hB hB.eigenvectorBasis hB.eigenvalues
      hB.toEuclideanCLM_eigenvectorBasis c0 c0 upper rfl hNorm Tm
  let Hm : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →L[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) :=
    Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) B ∘L
      Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hHm : (Hm : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →ₗ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e)).IsSymmetric := hK
  obtain ⟨p, hdeg, _, hp⟩ :=
    Submodule.exists_isSpectralProjector_chebyshev Hm hHm rfl k hsep hend hupper
  obtain ⟨M, hMmat⟩ := hpoly (p.map (algebraMap ℝ ℂ)) (Polynomial.natDegree_map_le.trans hdeg.le)
  have hM := Matrix.toEuclideanCLM_middleFirst_conjugation_of_kronecker_sum
    split M W (Polynomial.aeval B (p.map (algebraMap ℝ ℂ))) hMmat
  let Bops : Fin n → EuclideanSpace ℂ e →L[ℂ] EuclideanSpace ℂ e :=
    fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r)
  have hfilter : Polynomial.aeval Hm (p.map (algebraMap ℝ ℂ)) =
      ∑ r, TensorProduct.mapL (A r) (Bops r) :=
    ((Polynomial.aeval_algHom_apply
      Tm.toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgEquiv.toAlgHom
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) B) (p.map (algebraMap ℝ ℂ))).trans
      (congrArg Tm.toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgEquiv.toAlgHom
        (Polynomial.aeval_algHom_apply
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ)).toAlgEquiv.toAlgHom B
          (p.map (algebraMap ℝ ℂ))))).trans hM
  have hhigher : higher = Submodule.span ℂ
      (hHm.eigenvectorBasis rfl '' {j | hHm.eigenvalues rfl j ≤ c1}) := hmap c1
  have hlower : lower = Submodule.span ℂ
      (hHm.eigenvectorBasis rfl '' {j | hHm.eigenvalues rfl j ≤ c0}) := hmap c0
  intro pow S delta hS hdelta grow
  have hpower : (Polynomial.aeval Hm (p.map (algebraMap ℝ ℂ))) ^ pow =
      ∑ w : Fin pow → Fin n, TensorProduct.mapL (List.ofFn (fun j ↦ A (w j))).prod
        (List.ofFn (fun j ↦ Bops (w j))).prod :=
    (congrArg (· ^ pow) hfilter).trans (TensorProduct.pow_sum_mapL_eq_sum_words A Bops pow)
  have hspec := Submodule.IsViable.spectralProjector_between_cutoffs
    (𝕜 := ℂ) (M := EuclideanSpace ℂ m) (R := EuclideanSpace ℂ e) (hp.pow pow) hsep.le
    (fun w : Fin pow → Fin n ↦ (List.ofFn (fun j ↦ A (w j))).prod)
    (fun w : Fin pow → Fin n ↦ (List.ofFn (fun j ↦ Bops (w j))).prod)
    hpower (hhigher ▸ hS) hdelta (pow_nonneg (sq_nonneg _) pow)
  exact ⟨by simpa only [Fintype.card_fun, Fintype.card_fin] using hspec.1,
    hlower.symm ▸ hspec.2⟩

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
          (minEigenvalue hH + eta - 3 * w)) ∧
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
      (minEigenvalue hH + eta - 3 * w) = ⊥ :=
    spectralSpanLE_eq_bot_of_lt_minEigenvalue hH (by linarith only [h3w])
  refine ⟨Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH + eta),
    ⊥, 0, le_rfl, bot_le, ?_, ?_, by norm_num, ?_⟩
  · rw [Submodule.isCloseTo_iff]
    intro v hv; rw [Submodule.starProjection_eq_self_iff.mpr hv]
    nlinarith only [sq_nonneg ‖v‖]
  · rw [hbot, Submodule.isCloseTo_iff]; intro v hv; rw [Submodule.mem_bot] at hv; simp [hv]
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
      intro v hv; rw [Submodule.mem_bot] at hv; simp [hv]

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
          (minEigenvalue hRaw + eta - 3 * w)) ∧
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
    obtain ⟨hg, hg1, hgw, _, _, _, _, hM_lo, _, hxi_pos, hxi_one, hxi_eq,
      ht_floor, hT_floor, _, hres, hcontr⟩ := softLDTree_scalar_calibration hq hw hetaMax
    change etaMax + 34 ≤ Msoft at hM_lo
    change 0 < xi at hxi_pos
    change xi ≤ 1 at hxi_one
    change xi = g ^ 4 / (4000000 * (Msoft + 8)) at hxi_eq
    let Bres := g ^ 2 / (100000000 * (8 * etaMax + 24))
    let T := 2 * (etaMax + 44) + 8 * Real.log (192 / Bres)
    let hwin := g ^ 2 / (50000 * (8 * eta + 24))
    change 2 * (etaMax + 44) ≤ t at ht_floor
    change 2 * (etaMax + 44) ≤ T at hT_floor
    have hhwin : 0 < hwin := div_pos (by positivity) (by linarith only [heta0])
    have hU : 2 * (eta + 30 + 3 * cc + 2) ≤ 2 * (etaMax + 44) := by
      linarith only [hetaMax_le, hcc4]
    have hTorig : eta + 3 * cc + 12 ≤ T := by linarith only [hetaMax_le, hcc4, hT_floor, hetaMax]
    have hsmall_win : Bres ≤ hwin := div_le_div_of_nonneg_left (by positivity)
      (by linarith only [heta0]) (by linarith only [hetaMax_le, hetaMax])
    have hsmall_num : Bres ≤ g ^ 2 / 100000000 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hetaMax])
    let eta1 := eta - 3 * w
    let eta2 := eta - w / 2
    let rhoH1 := 3 * ((8 * cc) * Real.exp (-(T - eta1 - 3 * cc - 12) / 8) +
      (t / ((4 : ℕ) : ℝ)) * (T / t) ^ (4 : ℕ))
    let rho1 := 3 * ((8 * cc) * Real.exp (-(T - 2 * (eta1 + 30 + 3 * cc + 2)) / 8) +
      (t / ((4 : ℕ) : ℝ)) * (T / t) ^ (4 : ℕ))
    let rho2 := 3 * ((8 * cc) * Real.exp (-(T - 2 * (eta2 + 30 + 3 * cc + 2)) / 8) +
      (t / ((4 : ℕ) : ℝ)) * (T / t) ^ (4 : ℕ))
    have hrho1_le : rho1 ≤ Bres :=
      hres _ _ hcc0 hcc4 (by dsimp only [eta1]; linarith only [hetaMax_le, hcc4, hw])
    have hrho2_le : rho2 ≤ Bres :=
      hres _ _ hcc0 hcc4 (by dsimp only [eta2]; linarith only [hetaMax_le, hcc4, hw])
    have hrhoH1_le : rhoH1 ≤ Bres := by
      have harg : -(T - eta1 - 3 * cc - 12) / 8 = -(T - (eta1 + 3 * cc + 12)) / 8 := by ring
      change 3 * ((8 * cc) * Real.exp (-(T - eta1 - 3 * cc - 12) / 8) +
          (t / (4 : ℝ)) * (T / t) ^ 4) ≤ Bres
      rw [harg]
      exact hres _ _ hcc0 hcc4 (by dsimp only [eta1]; linarith only [hetaMax_le, hetaMax, hcc4, hw])
    have hpow_nn : 0 ≤ (t / ((4 : ℕ) : ℝ)) * (T / t) ^ (4 : ℕ) := by
      have hT0 : 0 ≤ T := by linarith only [hT_floor, hetaMax]
      have ht0 : 0 ≤ t := by linarith only [ht_floor, hetaMax]
      positivity
    have hrho1_nn : 0 ≤ rho1 := mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcc0) (Real.exp_pos _).le) hpow_nn)
    have hrho2_nn : 0 ≤ rho2 := mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcc0) (Real.exp_pos _).le) hpow_nn)
    have hrhoH1_nn : 0 ≤ rhoH1 := mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcc0) (Real.exp_pos _).le) hpow_nn)
    have hg2 : g ^ 2 ≤ g := by nlinarith only [hg, hg1]
    have hrho1_num : rho1 ≤ g ^ 2 / 100000000 := hrho1_le.trans hsmall_num
    have hrho1_lt : rho1 < w := by linarith only [hrho1_num, hg2, hg, hgw]
    obtain ⟨-, -, hR1, -⟩ := hwindows eta1 T hwin (w / 2)
      (by dsimp only [eta1]; linarith only [h3w]) hhwin (by positivity)
      (by dsimp only [eta1]; linarith only [hU, ht_floor, hw])
      (by dsimp only [eta1]; linarith only [hU, hT_floor, hw])
      (by dsimp only [eta1]; linarith only [hTorig, hw])
    obtain ⟨-, -, -, hR2⟩ := hwindows eta2 T hwin (w / 2)
      (by dsimp only [eta2]; linarith only [h3w, hw]) hhwin (by positivity)
      (by dsimp only [eta2]; linarith only [hU, ht_floor, hw])
      (by dsimp only [eta2]; linarith only [hU, hT_floor, hw])
      (by dsimp only [eta2]; linarith only [hTorig, hw])
    let L1 := (⌈(eta1 + hwin) / (2 * hwin)⌉₊ : ℝ) * (rhoH1 + hwin) ^ 2 / (w / 2 + hwin) ^ 2
    let L2 := (⌈(eta2 + hwin) / (2 * hwin)⌉₊ : ℝ) * (rho2 + hwin) ^ 2 / (w / 2 + hwin) ^ 2
    obtain ⟨hHi_raw, hLo_raw⟩ := soft_low_density_window_closeness hG hGhat bH aH E mu0 eta w
      rho1 xi L1 L2 hxi_pos hw (by dsimp only [L2]; positivity) hError hR1 hR2
    have hL1 : L1 ≤ 1 / 50000 := soft_window_loss_tight_le hw
      (by dsimp only [eta1]; linarith only [h3w]) (by dsimp only [eta1]; linarith only [hw])
      hrhoH1_nn (hrhoH1_le.trans hsmall_win)
    have hL2 : L2 ≤ 1 / 50000 := soft_window_loss_tight_le hw
      (by dsimp only [eta2]; linarith only [h3w, hw]) (by dsimp only [eta2]; linarith only [hw])
      hrho2_nn (hrho2_le.trans hsmall_win)
    have hGnorm : ‖Gsoft‖ ≤ Msoft + 2 := by
      have htri : ‖Gsoft‖ ≤ ‖Ghat‖ + ‖Gsoft - Ghat‖ := by
        simpa [sub_add_cancel] using norm_add_le (Gsoft - Ghat) Ghat |>.trans_eq (add_comm _ _)
      linarith only [htri, hNorm, hError, hxi_one]
    have hP1 : softWindowPerturbationLoss ‖Gsoft‖ xi w (mu0 + eta - w) ≤ 1 / 50000 :=
      softWindowPerturbationLoss_tight_le hw hetaMax hM_lo hGnorm
        (by rw [abs_le]; constructor <;>
          linarith only [hmu30, hmuE, hE4, h3w, hetaMax_le, hw, hetaMax])
        hxi_pos hxi_one hxi_eq.le
    have hP0 : softWindowPerturbationLoss ‖Gsoft‖ xi w (mu0 + eta - 2 * w + rho1 - w / 2) ≤
        1 / 50000 :=
      softWindowPerturbationLoss_tight_le hw hetaMax hM_lo hGnorm
        (by rw [abs_le]; constructor <;>
          linarith only [hmu30, hmuE, hE4, h3w, hetaMax_le, hw, hrho1_nn, hrho1_lt, hetaMax])
        hxi_pos hxi_one hxi_eq.le
    let c1 := mu0 + eta - w
    let c0 := mu0 + eta - 2 * w + rho1
    have hsep : c0 < c1 := by dsimp only [c0, c1]; linarith only [hrho1_lt]
    have hgap : g / 2 ≤ c1 - c0 := by dsimp only [c0, c1]; linarith only [hrho1_num, hg2, hg, hgw]
    have hend : c1 ≤ Msoft + xi := by
      dsimp only [c1]; linarith only [hmuE, hE4, hetaMax_le, hM_lo, hxi_pos, hw]
    have hstrict : (Dsingle : ℝ) ^ 6 *
        (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2 <
        1 / 100000 := by
      have hD6 : (Dsingle : ℝ) ^ 6 = (Dc : ℝ) ^ 12 := by
        dsimp only [Dsingle]; rw [Nat.cast_pow, ← pow_mul]
      rw [hD6]
      exact hcontr c0 c1 (by dsimp only [c0]; linarith only [hmu30, h3w, hw, hrho1_nn])
        (by dsimp only [c0]; linarith only [hmuE, hE4, hetaMax_le, hw, hrho1_lt]) hgap
    refine ⟨Submodule.spectralSpanLE hGhat.eigenvectorBasis hGhat.eigenvalues c1,
      Submodule.spectralSpanLE hGhat.eigenvectorBasis hGhat.eigenvalues c0,
      (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2,
      sq_nonneg _, Submodule.spectralSpanLE_mono_cutoff _ _ hsep.le,
      by rw [← hraw_eq eta]; exact hHi_raw.of_le (by linarith only [hL2, hP1]),
      by
        rw [add_sub_assoc, ← hraw_eq (eta - 3 * w)]
        exact hLo_raw.of_le (by linarith only [hL1, hP0]),
      hstrict,
      soft_low_density_chebyshev_word_power_viability split Ghat hGhat W hpoly c0 c1
        (Msoft + xi) hsep hend hNorm⟩
  · push Not at h3w
    exact trivial_word_window_of_lt_three_w (Dsingle := Dsingle) hRaw h3w Tm W

/-! ## Long-interval fourth-order soft `Generate` word family -/

/-- **Long-interval fourth-order soft-truncated `Generate` MPO word family (`1 / 10000` closeness,
single-base `D_single = Dc²`):** for every `L, q ≥ 2`, `w > 0`, `η_max ≥ 0`, and every long
interval `[p0, r0)` (`4 ℓ < r0 - p0`), constructs a single family of `n ≤ D_single = Dc²` middle
operators `W : Fin n → Matrix ...` with explicit open-boundary MPO bond certificate
`IsOpenMPS (r0 - p0) (q * q) ((bond + 2)^k)`, chosen before every admissible regional energy
estimate `pc : Fin 5 → ℝ` (`e_j - 10 ≤ pc_j ≤ e_j`) and every `0 ≤ η ≤ η_max`. For each
admissible `pc` and `η`, two spectral windows `Tlo ≤ Thi` of the soft approximant `Ghat` bracket
the raw Hamiltonian bands `G(η)` and `G(η - 3 w)` within `1 / 10000`, satisfy strict contraction
`D_single⁶ Δ < 10⁻⁵`, and improve viability across all word lengths `pow : ℕ`. ALVV,
arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` (lines 1424–1437) and `t:alg2`
(lines 1869–1878). -/
theorem exists_long_interval_fourthOrder_soft_ld_word_family
    (q : ℕ) (hq : 2 ≤ q) (w : ℝ) (hw : 0 < w) (etaMax : ℝ) (hetaMax : 0 ≤ etaMax)
    (L p0 r0 : ℕ) (hpr : p0 ≤ r0) (hrL : r0 ≤ L)
    (hlong : 4 * softLDTreeEll q w etaMax < r0 - p0)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
  (by
    exact (show Prop from
    let g := min w 1
    let S := softLDTreeLogScale q g etaMax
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
    100 ≤ ell ∧ 2 ≤ Dsingle ∧ 0 < xi ∧
      Real.log (Dsingle : ℝ) ≤ 1162 * (ell : ℝ) * S ∧
      (Dsingle : ℝ) ≤ Real.exp (1162 * (ell : ℝ) * S) ∧
      Msoft + xi ≤ 31 * (ell : ℝ) ∧
      (((bond + 2) ^ k : ℕ) : ℝ) ≤
        Real.exp (11 * (ell : ℝ) ^ 2 * (10 * Real.log ((L : ℝ) + 2) + 101 * S) *
          Real.log (q : ℝ)) ∧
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
          ∃ (n : ℕ) (W : Fin n → Matrix midConfig midConfig ℂ),
            n ≤ Dsingle ∧
            (∀ i, IsOpenMPS (r0 - p0) (q * q) ((bond + 2) ^ k) (fun x ↦ W i
              (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (x (eJ.symm v))).1)
              (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (x (eJ.symm v))).2))) ∧
            ∀ (pc : Fin 5 → ℝ)
              (_hp0 : ∀ j : Fin 5, j ∈ Sbulk → e j - 10 ≤ pc j)
              (_hp1 : ∀ j : Fin 5, j ∈ Sbulk → pc j ≤ e j),
              let Fraw : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
                fun j ↦ (pc j : ℂ) • 1 + cfc (Real.softTruncation t m) (A j - (pc j : ℂ) • 1)
              let Gsoft : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
                (∑ j, ((if j ∈ Sbulk then Fraw j else A j) - (e j : ℂ) • 1)) + Y
              ∃ (Ghat : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
                (hGhat : Ghat.IsHermitian),
                ‖Gsoft - Ghat‖ ≤ xi ∧ ‖Ghat‖ ≤ Msoft + xi ∧ ‖Ghat‖ ≤ 31 * (ell : ℝ) ∧
                ∀ eta : ℝ, 0 ≤ eta → eta ≤ etaMax →
                  ∃ (Thi Tlo : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (Delta : ℝ),
                    0 ≤ Delta ∧ Tlo ≤ Thi ∧
                    Submodule.IsCloseTo (1 / 10000)
                      (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
                        (minEigenvalue hRaw + eta)) Thi ∧
                    Submodule.IsCloseTo (1 / 10000) Tlo
                      (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
                        (minEigenvalue hRaw + eta - 3 * w)) ∧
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
                          (Tlo.map Tm.toLinearEquiv.toLinearMap))) := by
  cases L with
  | zero => omega
  | succ N =>
    intro resultType
    unfold resultType
    intro g S ell m t k Dc Dsingle Msoft xi heatWeight clusterBase order bond
      J eJ midConfig extConfig split Tm config hRaw
    have : Nonempty (Fin (N + 1) → Fin q) := config
    obtain ⟨_, _, _, _, hell100, _, _, _, hM_hi, hxi_pos, hxi_one, _, _, _, hlogDc, _, _⟩ :=
      softLDTree_scalar_calibration hq hw hetaMax
    change Msoft ≤ 30 * (ell : ℝ) at hM_hi
    change 0 < xi at hxi_pos
    change xi ≤ 1 at hxi_one
    change Real.log (Dc : ℝ) ≤ 581 * (ell : ℝ) * S at hlogDc
    have hell1 : 1 ≤ ell := by omega
    have hk1 : 1 ≤ k := Nat.one_le_pow 2 ell hell1
    have hell100R : (100 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell100
    have hscale : 3 * (m : ℝ) ≤ t := by
      change 3 * ((4 : ℕ) : ℝ) ≤ 3 * (ell : ℝ); push_cast; linarith only [hell100R]
    have hDc2 : 2 ≤ Dc := by
      have hqk : 2 ≤ q * k := by nlinarith only [hq, hk1]
      have hexp : 1 ≤ 36 * ell + 4 * (k / ell) := by omega
      have hpow : 2 ≤ (q * k) ^ (36 * ell + 4 * (k / ell)) :=
        hqk.trans (Nat.le_self_pow (by omega) _)
      have h1 : 1 ≤ m * k + 1 := Nat.succ_pos _
      dsimp only [Dc]; nlinarith only [h1, hpow]
    have hDsingle2 : 2 ≤ Dsingle := by dsimp only [Dsingle]; nlinarith only [hDc2]
    have hDsingle_pos : (0 : ℝ) < (Dsingle : ℝ) := by exact_mod_cast (by omega : 0 < Dsingle)
    have hlogDsingle : Real.log (Dsingle : ℝ) ≤ 1162 * (ell : ℝ) * S := by
      dsimp only [Dsingle]; rw [Nat.cast_pow, Real.log_pow]; norm_num; linarith only [hlogDc]
    have hDsingle_exp : (Dsingle : ℝ) ≤ Real.exp (1162 * (ell : ℝ) * S) := by
      rw [← Real.exp_log hDsingle_pos]; exact Real.exp_le_exp.mpr hlogDsingle
    have hMxi : Msoft + xi ≤ 31 * (ell : ℝ) := by linarith only [hM_hi, hxi_one, hell100R]
    have hbond_raw := (softLDTree_cluster_order_and_bond (N := N) hq hw hetaMax).2
    have hbond_bound : (((bond + 2) ^ k : ℕ) : ℝ) ≤
        Real.exp (11 * (ell : ℝ) ^ 2 * (10 * Real.log (((N + 1 : ℕ) : ℝ) + 2) + 101 * S) *
          Real.log (q : ℝ)) := by
      refine hbond_raw.trans (Real.exp_le_exp.mpr ?_)
      have hlogN : Real.log ((N : ℝ) + 2) ≤ Real.log (((N + 1 : ℕ) : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by push_cast; linarith)
      have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith only [hqR])
      gcongr
    refine ⟨hell100, hDsingle2, hxi_pos, hlogDsingle, hDsingle_exp, hMxi, hbond_bound, ?_⟩
    let a := max p0 ell - ell
    let b := min r0 (N + 1 - ell) - ell - 1
    obtain ⟨haEnd, hbEnd, hab, hb0, hpc0, _, hrd0, _, _, _, _, _, hcard⟩ :=
      inward_effective_cuts (N + 1) ell p0 r0 hell1 hpr hrL hlong
    have hb : b + 2 * ell ≤ N := by simpa only [Nat.add_sub_cancel] using hb0
    have hpc : p0 ≤ a + ell := hpc0.trans_eq haEnd.symm
    have hcd : a + ell ≤ b + ell + 1 := by omega
    have hdr : b + ell + 1 ≤ r0 := hbEnd.trans_le hrd0
    refine ⟨a, b, hab, hb, ?_⟩
    intro Sbulk cuts A crossings Y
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
    -- Bridge shifted Hamiltonian spectral spans to raw Hamiltonian spectral spans.
    let Hshift := Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1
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
                (fun i hi ↦ by simpa [crossings] using hi)
                (fun i _ j _ hij ↦ Fin.ext (by simpa using hij))
          _ ≤ 4 := Finset.card_le_four
      exact_mod_cast hc
    refine ⟨e, x, E, hx, hxe, he, hE0, hE4, n, W, hnD, hWbond, ?_⟩
    intro pc hpl hpu Fraw Gsoft
    obtain ⟨hG, hGhat, hError, hNorm, hpoly0, mu0, hmu30, hmuE, hwindows⟩ := hcenter0 pc hpl hpu
    refine ⟨_, hGhat, hError, hNorm, hNorm.trans hMxi, fun eta heta0 hetaMax_le ↦
      soft_ld_tree_window_closeness_and_viability hq hw hetaMax hRaw hraw_eq hE4 hmu30 hmuE
        (Nat.cast_nonneg _) hCc4 hG hGhat W hError hNorm (fun Q hQ ↦
          let ⟨M0, hM0⟩ := hpoly0 Q hQ
          let ⟨M, hmat, _⟩ := hTransfer (Polynomial.aeval _ Q) ⟨M0, hM0⟩
          ⟨M, hmat⟩) hwindows heta0 hetaMax_le⟩

end TNLean.MPS.AreaLaw.ALVV
