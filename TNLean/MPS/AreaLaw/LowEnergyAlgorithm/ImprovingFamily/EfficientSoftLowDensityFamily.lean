/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Spectral.LowEnergy.ChebyshevViability
public import QICLean.Analysis.Real.SoftTruncation
public import QICLean.ManyBody.Entropy.Cut.RegionalViability
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalIntervalTransport
public import QICLean.ManyBody.Hamiltonian.Models
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.EfficientSoftLowDensityParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.SoftTruncation.SoftFamilyResiduals
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.UniformPhysicalSoftImprovingFamily
import QICLean.Spectral.Perturbation.ResidualComparison
import TNLean.Algebra.RegionTensorCoordinates
import QICLean.ManyBody.Hamiltonian.Chain.ConsecutiveRegions
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.UniformSoftMiddleMPO
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.SoftTruncation.SoftClusterPrecision
import QICLean.Spectral.Eigenvalue.GroundEnergyBounds
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Spectral.LowEnergy.Coordinates

/-!
# An efficient soft improving family for low-density spectra

The original interactions construct one family of middle operators, each a matrix product
operator of open bond `(bond + 2) ^ k` with `bond = 2 (m + 1) ℓ_c² q^{ℓ_c}` for the
logarithmic cluster order `ℓ_c`, and at most
`(m k + 1)(q k)^{36 ℓ + 4 ⌊k / ℓ⌋}` members. The family is chosen before the three
estimated bulk energies, and before the band width `η`, the buffer `w` and the residual
scale. For each admissible estimate, the represented soft approximant `Ghat` has two windows
that bracket the original band `[E, E + η]` from above and the band `[E, E + η - 3 w]` from
below, with explicit losses, and the family improves every subspace viable for the upper
window into one viable for the lower window, with the Chebyshev contraction
`(2 e^{-2 k √((c₁ - c₀) / (M - c₀))})²`. No spectral gap is assumed.

This is the soft-truncated, matrix-product-operator version of the low-density improving
family of ALVV, arXiv:1602.08828v2, `t:aisgapless`, lines 1027–1041, as used in
`t:aisgaplessefficient`, lines 1424–1437.

**Local fix (cluster estimate, residuals and parameters):** the middle operator uses the
corrected interaction-label cluster estimate at an independent scale `t ≥ 3 m`, the window
comparisons use the corrected regional soft residuals, and the losses and contraction are
stated for explicit parameters rather than the source's parameter choice. The geometry is the
two-window five-region chain of the gapped family. See
`docs/paper-gaps/alvv16_cluster_approximation.tex` and
`docs/paper-gaps/alvv16_soft_regional_residuals.tex`.

It also contains the following results.

* `TNLean.MPS.AreaLaw.ALVV.exists_soft_low_density_polynomial_core`: a soft polynomial family with
  windowed spectral comparisons.
* `TNLean.MPS.AreaLaw.ALVV.global_groundEnergy_error_of_five_region_soft_approximant`: global
  ground-energy approximation for any Hermitian operator within `ξ` of the five-region soft
  Hamiltonian.
-/

@[expose] public section

open ManyBody (interval)
open Matrix QuantumCircuit
open scoped BigOperators Kronecker TensorProduct Matrix.Norms.L2Operator MatrixOrder ComplexOrder

section EfficientSoftLowDensityCore

/-!
## A soft polynomial family with windowed spectral comparisons

One construction of the original regional minima determines the native soft middle
operator, its polynomial closing matrices and a common family of middle operators with
open matrix product bond. For every admissible estimate of the three bulk energies, the
represented approximant `Ghat` has a polynomial matrix decomposition through this family, and
the exact soft Hamiltonian `G` it approximates has the buffered windowed comparisons with
the original Hamiltonian. No spectral gap is assumed: these are the inputs of the efficient
low-density improving family.

This is a corrected auxiliary to ALVV, arXiv:1602.08828v2, `t:aisgaplessefficient`,
lines 1424–1437, built as the gapped family of `t:aisefficient`, lines 1373–1420.

**Local fix (cluster estimate and soft residuals):** the middle operator uses the corrected
interaction-label cluster estimate and an independent scale `t ≥ 3 m`, and the residuals are
the corrected regional ones. See `docs/paper-gaps/alvv16_cluster_approximation.tex` and
`docs/paper-gaps/alvv16_soft_regional_residuals.tex`.
-/

open ManyBody.BondInteraction (isSupportedOn_sum_internal_bonds)

namespace TNLean.MPS.AreaLaw.ALVV

/-- A shifted soft truncation of the internal bonds of an interval is supported on it. -/
private lemma soft_shifted_partial_isSupportedOn {N q : ℕ}
    (Φ : ManyBody.BondInteraction (N + 1) q) (l r m : ℕ) (c t : ℝ) :
    ManyBody.IsSupportedOn ((c : ℂ) • 1 + cfc (Real.softTruncation t m)
      (Φ.partialHamiltonian (Finset.univ.filter
        (fun i : Fin N ↦ l ≤ i.val ∧ i.val + 1 < r)) - (c : ℂ) • 1))
      (interval (N + 1) l r) := by
  change _ ∈ ManyBody.supportedOperators _ _
  let V := ManyBody.supportedOperators (fun _ ↦ Fin q)
    (interval (N + 1) l r : Finset (Fin (N + 1)))
  have hAmem : Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin N ↦ l ≤ i.val ∧ i.val + 1 < r)) ∈ V :=
    isSupportedOn_sum_internal_bonds (N + 1) q l r Φ
  exact add_mem (SMulMemClass.smul_mem _ (one_mem (ManyBody.supportedOperators _ _)))
    (ManyBody.cfc_mem_supportedOperators _
      (sub_mem hAmem (SMulMemClass.smul_mem _ (one_mem (ManyBody.supportedOperators _ _)))))

open Classical in
/-- The original interactions determine one common polynomial matrix family before every
admissible soft center. For each center, the represented approximant has a polynomial
decomposition through the family, and the exact soft Hamiltonian it approximates has both
buffered windowed comparisons with the original Hamiltonian. No gap is assumed. Auxiliary to
ALVV, arXiv:1602.08828v2, `t:aisgaplessefficient`, lines 1424–1437. -/
theorem exists_soft_low_density_polynomial_core
    (q ell m k : ℕ) (t xi : ℝ)
    (hq : 2 ≤ q) (hell : 1 ≤ ell) (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hscale : 3 * (m : ℝ) ≤ t) (hxi : 0 < xi)
    (N a b : ℕ) (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ N)
    (Φ : ManyBody.BondInteraction (N + 1) q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
  (by
    exact (show Prop from
    let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
    let D := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
    let Sbulk : Finset (Fin 5) := {0, 2, 4}
    let cuts : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, N + 1]
    let A : Fin 5 → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
      fun j ↦ Φ.partialHamiltonian (Finset.univ.filter
        (fun i : Fin N ↦ cuts j.castSucc ≤ i.val ∧ i.val + 1 < cuts j.succ))
    let crossings := Finset.univ.filter
      (fun i : Fin N ↦ i.val + 1 ∈
        ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
    let Y := Φ.partialHamiltonian crossings
    let Ksites := interval (N + 1) (a + 2 * ell) (b + 1)
    let eK := intervalShiftOrderIso
      (hab.trans (Nat.le_succ b))
      (Nat.succ_le_succ ((Nat.le_add_right b (2 * ell)).trans hb))
    let J := interval (N + 1) (a + ell) (b + ell + 1)
    let eJ := intervalShiftOrderIso
      ((Nat.add_le_add_right ((Nat.le_add_right a (2 * ell)).trans hab) ell).trans
        (Nat.le_succ (b + ell)))
      (Nat.succ_le_succ ((Nat.add_le_add_left
        (Nat.le_mul_of_pos_left ell (by decide : 0 < 2)) b).trans hb))
    let beta := fun _ : Fin (N + 1) ↦ Fin q
    let midConfig := ManyBody.RegionConfig beta J
    let extConfig := ManyBody.ComplConfig beta J
    let split := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
    let heatWeight := t * (2 : ℝ) ^ (m + 1)
    let clusterBase := 2 * (Real.exp (1 / 3 : ℝ) - 1)
    let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
      Real.log (Real.log (1 + xi / heatWeight))) / (-Real.log clusterBase)⌉₊
    let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
    ∃ (e : Fin 5 → ℝ) (x : (Fin (N + 1) → Fin q) → ℂ) (E : ℝ),
      star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧ 0 ≤ E ∧ E ≤ 4 ∧
      let H := Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1
      (∃ z : (Fin (N + 1) → Fin q) → ℂ, star z ⬝ᵥ z = 1 ∧ H *ᵥ z = (E : ℂ) • z ∧
        (H - (E : ℂ) • 1).PosSemidef) ∧
      ∃ (bH : OrthonormalBasis (Fin (N + 1) → Fin q) ℂ
          (EuclideanSpace ℂ (Fin (N + 1) → Fin q)))
        (aH : (Fin (N + 1) → Fin q) → ℝ),
        (∀ v, toEuclideanCLM (n := Fin (N + 1) → Fin q) (𝕜 := ℂ) H (bH v) =
          (aH v : ℂ) • bH v) ∧
      ∃ (Acore : Fin ((b + 1) - (a + 2 * ell)) → MPOTensor q bond)
        (C : Fin (m + 1) → Matrix (Fin bond) (Fin bond) ℂ),
        let Z := fun z : ℂ ↦ MPOTensor.traceChainOperator Acore
          (∑ j : Fin (m + 1), z ^ j.val • C j)
        let Zphys := fun z : ℂ ↦ ManyBody.place (X := fun _ ↦ Fin q) Ksites
          (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding (Z z))
        ∃ (n : ℕ) (W : Fin n → Matrix midConfig midConfig ℂ),
          n ≤ D ∧
          (∀ i, IsOpenMPS ((b + ell + 1) - (a + ell)) (q * q)
            ((bond + 2) ^ k) (fun w ↦ W i
              (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).1)
              (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).2))) ∧
          ∀ (p : Fin 5 → ℝ)
            (_hp0 : ∀ j : Fin 5, j ∈ Sbulk → e j - 10 ≤ p j)
            (_hp1 : ∀ j : Fin 5, j ∈ Sbulk → p j ≤ e j),
            let z := Real.exp ((p 2 - e 2) / t)
            let Fraw : Fin 5 → Matrix (Fin (N + 1) → Fin q)
                (Fin (N + 1) → Fin q) ℂ := fun j ↦ (p j : ℂ) • 1 +
              cfc (Real.softTruncation t m) (A j - (p j : ℂ) • 1)
            let G : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
              (∑ j, ((if j ∈ Sbulk then Fraw j else A j) - (e j : ℂ) • 1)) + Y
            let Ghat : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
              G - Fraw 2 + (p 2 : ℂ) • 1 + Zphys (z : ℂ)
            ∃ (hG : G.IsHermitian) (hGhat : Ghat.IsHermitian),
              ‖G - Ghat‖ ≤ xi ∧ ‖Ghat‖ ≤ Msoft + xi ∧
              (∀ Q : Polynomial ℂ, Q.natDegree ≤ k →
                ∃ M : Fin n → Matrix extConfig extConfig ℂ,
                  Polynomial.aeval Ghat Q = (∑ i, M i ⊗ₖ W i).submatrix split split) ∧
              ∃ mu : ℝ, -30 ≤ mu ∧ mu ≤ E ∧
                ∀ (eta T hwin wbuf : ℝ), 0 ≤ eta → 0 < hwin → 0 < wbuf →
                  let U := 2 * (eta + 30 + 3 * (crossings.card : ℝ) + 2)
                  U ≤ t → U ≤ T → eta + 3 * (crossings.card : ℝ) + 12 ≤ T →
                  let rhoH := 3 * ((8 * (crossings.card : ℝ)) *
                    Real.exp (-(T - eta - 3 * (crossings.card : ℝ) - 12) / 8) +
                    (t / (m : ℝ)) * (T / t) ^ m)
                  let rhoG := 3 * ((8 * (crossings.card : ℝ)) * Real.exp (-(T - U) / 8) +
                    (t / (m : ℝ)) * (T / t) ^ m)
                  let count := ⌈(eta + hwin) / (2 * hwin)⌉₊
                  0 ≤ E - mu ∧ E - mu ≤ rhoG ∧
                    Submodule.IsCloseTo ((count : ℝ) * (rhoH + hwin) ^ 2 / (wbuf + hwin) ^ 2)
                      (Submodule.spectralSpanLE hG.eigenvectorBasis hG.eigenvalues
                        (mu + eta + rhoG + wbuf))
                      (Submodule.spectralSpanLE bH aH (E + eta)) ∧
                    Submodule.IsCloseTo ((count : ℝ) * (rhoG + hwin) ^ 2 / (wbuf + hwin) ^ 2)
                      (Submodule.spectralSpanLE bH aH (E + eta + wbuf))
                      (Submodule.spectralSpanLE hG.eigenvectorBasis hG.eigenvalues
                        (mu + eta)))) := by
  classical
  intro resultType
  unfold resultType
  intro Msoft D Sbulk cuts A crossings Y Ksites eK J eJ
    beta midConfig extConfig split heatWeight clusterBase order bond
  have ht : 0 < t := lt_of_lt_of_le (by positivity : 0 < 3 * (m : ℝ)) hscale
  with_reducible_and_instances
    obtain ⟨hJ, e, x, z0, E, hx, hxe, he, hz0, hHz0, hE, hE0, hEC, _hH, bH, aH, hEigH, hfam⟩ :=
      exists_five_region_soft_representation (N := N) (q := q)
        (k1 := a + 1) (k2 := a + 2 * ell) (k3 := b + 1) (k4 := b + 2 * ell)
        (by omega) (by omega) (by omega) (by omega) (by omega) Φ h0 h1
  with_reducible_and_instances have hE4 : E ≤ 4 := hEC.trans (by exact_mod_cast hJ)
  have hlo : (e 2 : ℂ) • 1 ≤ ∑ i ∈ Finset.univ.filter
      (fun i : Fin N ↦ a + 2 * ell ≤ i.val ∧ i.val + 1 < b + 1), Φ.term i := by
    exact Matrix.le_iff.mpr (he 2)
  obtain ⟨Acore, C, hZopen, hZherm, hZerror⟩ := exists_uniform_native_soft_middle_mpo
    (N := N) (q := q) (l := a + 2 * ell) (r := b + 1) (m := m)
    (by omega) (by omega) (by omega) (by omega) Φ h0 h1 (e 2) t xi hlo hscale hxi
  let WL : Fin (2 * ell) → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
    fun r ↦ Φ.term ⟨a + r.val, by omega⟩
  let WR : Fin (2 * ell) → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
    fun r ↦ Φ.term ⟨b + r.val, by omega⟩
  have hWL (r : Fin (2 * ell)) : ManyBody.IsSupportedOn (WL r)
      (interval (N + 1) (a + r.val) (a + r.val + 2)) := Φ.mem ⟨a + r.val, by omega⟩
  have hWR (r : Fin (2 * ell)) : ManyBody.IsSupportedOn (WR r)
      (interval (N + 1) (b + r.val) (b + r.val + 2)) := Φ.mem ⟨b + r.val, by omega⟩
  with_reducible_and_instances
    obtain ⟨n, W, hn, hWbond, hWpoly⟩ :=
      exists_common_physical_polynomial_closing_family_fin
        (L := N + 1) (q := q) (ell := ell) (a := a) (b := b) (B := bond) (k := k)
        WL WR hWL hWR hab (by simpa using hb) hell hq hk Acore C hZopen
  have hnD : n ≤ D := by
    convert hn using 1
    dsimp only [D]
    rw [← pow_mul]
    congr 2
    omega
  refine ⟨e, x, E, hx, hxe, he, hE0, hE4, ⟨z0, hz0, hHz0, hE⟩, bH, aH, hEigH, Acore, C, ?_⟩
  intro Z Zphys
  refine ⟨n, W, hnD, hWbond, ?_⟩
  intro p hpl hpu z Fraw G Ghat
  with_reducible_and_instances
    obtain ⟨mu, w, hG, _hBpos, _hGH, hw, hGw, hGlow, hmuD, hmuE, _hmuC,
        bG, aG, hEigG, _hforward, _hreverse, hwindows, _hmpo⟩ :=
      hfam Sbulk p t m hpl hpu ht hm
  change G.IsHermitian at hG
  have hGnorm : ‖G‖ ≤ Msoft :=
    norm_five_region_soft_three_bulk_le (L := N + 1) (q := q)
      (k1 := a + 1) (k2 := a + 2 * ell) (k3 := b + 1) (k4 := b + 2 * ell) (ell := ell)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      Φ h0 h1 e x hx hxe he p t m hpl hpu ht (by omega)
  have hp2upper : p 2 ≤ e 2 :=
    hpu 2 (by exact (by decide : (2 : Fin 5) ∈ ({0, 2, 4} : Finset (Fin 5))))
  obtain ⟨_hz0, _hz1, _hNativeError, hPlacedError⟩ := hZerror (p 2) hp2upper
  change ‖cfc (Real.softTruncation t m) (A 2 - (p 2 : ℂ) • 1) - Zphys (z : ℂ)‖ ≤ xi
    at hPlacedError
  have hp2 : ((p 2 : ℂ) • (1 : Matrix (Fin (N + 1) → Fin q)
      (Fin (N + 1) → Fin q) ℂ)).IsHermitian :=
    isHermitian_one.smul (by simp [isSelfAdjoint_iff])
  have hF2 : (Fraw 2).IsHermitian := hp2.add
    (cfc_predicate (Real.softTruncation t m) (A 2 - (p 2 : ℂ) • 1))
  have hGhat : Ghat.IsHermitian := ((hG.sub hF2).add hp2).add (hZherm z).2
  have hError : ‖G - Ghat‖ ≤ xi := by
    refine (congrArg norm ?_).trans_le hPlacedError
    dsimp only [Ghat, Fraw]
    abel
  have hNorm : ‖Ghat‖ ≤ Msoft + xi :=
    (norm_le_norm_add_norm_sub G Ghat).trans (add_le_add hGnorm hError)
  have hSbulk : (Sbulk.card : ℝ) = 3 := by norm_num [Sbulk]
  have hDbulk : 10 * (Sbulk.card : ℝ) = 30 := by rw [hSbulk]; norm_num
  refine ⟨hG, hGhat, hError, hNorm, ?_, mu, by linarith only [hmuD, hDbulk, hSbulk], hmuE, ?_⟩
  · let PL := Fraw 0 - ∑ j, (e j : ℂ) • (1 : Matrix (Fin (N + 1) → Fin q)
      (Fin (N + 1) → Fin q) ℂ) + (p 2 : ℂ) • 1
    have hFsupport (j : Fin 5) : ManyBody.IsSupportedOn (Fraw j)
        (interval (N + 1) (cuts j.castSucc) (cuts j.succ)) :=
      soft_shifted_partial_isSupportedOn Φ _ _ m (p j) t
    have hPL : ManyBody.IsSupportedOn PL (interval (N + 1) 0 (a + 1)) := by
      change _ ∈ ManyBody.supportedOperators _ _
      exact add_mem (sub_mem (hFsupport 0) (sum_mem fun j _ ↦
        SMulMemClass.smul_mem _ (one_mem (ManyBody.supportedOperators _ _))))
        (SMulMemClass.smul_mem _ (one_mem (ManyBody.supportedOperators _ _)))
    have hAlphabet :
        (∑ i, Sum.elim (Sum.elim WL WR) ![PL, Zphys (z : ℂ), Fraw 4] i) = Ghat :=
      actual_three_bulk_replacement_sum (N + 1) a b ell hell hab (by simpa using hb) Φ.term
        Fraw (fun j ↦ (e j : ℂ) • 1) (Zphys (z : ℂ)) ((p 2 : ℂ) • 1)
    intro Q hQ
    obtain ⟨M, hMatrix, _hTensor⟩ := hWpoly (z : ℂ) PL (Fraw 4) hPL (hFsupport 4) Q hQ
    refine ⟨M, ?_⟩
    have hEval := congrArg (fun B : Matrix (Fin (N + 1) → Fin q)
        (Fin (N + 1) → Fin q) ℂ ↦ Polynomial.aeval B Q) hAlphabet.symm
    exact hEval.trans hMatrix
  · intro eta T hwin wbuf heta hhwin hwbuf U hUt hUT hTorig rhoH rhoG count
    have hG' (c : ℝ) := Submodule.spectralSpanLE_eq_of_eigenbases
      bG hG.eigenvectorBasis aG hG.eigenvalues hEigG hG.toEuclideanCLM_eigenvectorBasis c
    have h30 : (10 : ℝ) * 3 = 30 := by norm_num
    have hwins := hwindows eta T hwin wbuf heta hhwin hwbuf
    simp only [hSbulk, h30] at hwins
    obtain ⟨h1', h2', h3', h4'⟩ := hwins hUt hUT hTorig
    refine ⟨h1', h2', ?_, ?_⟩
    · rw [← hG']; exact h3'
    · rw [← hG']
      exact h4'

end TNLean.MPS.AreaLaw.ALVV

end EfficientSoftLowDensityCore

namespace TNLean.MPS.AreaLaw.ALVV

section EfficientSoftLowDensityFamily

open Classical in
/-- **Efficient soft improving family for low-density spectra.** The original
interactions construct one family of middle matrix product operators of explicit bond and
count, before every admissible estimate of the bulk energies and every band width. For each
estimate, two windows of the represented soft approximant bracket the original low-energy
bands from both sides with explicit losses, and the family improves viability from the upper
window to the lower one with the Chebyshev contraction. No gap is assumed. Corrected
version of ALVV, arXiv:1602.08828v2, `t:aisgaplessefficient`, lines 1424–1437. -/
theorem exists_efficient_soft_low_density_family
    (q ell m k : ℕ) (t xi : ℝ)
    (hq : 2 ≤ q) (hell : 1 ≤ ell) (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hscale : 3 * (m : ℝ) ≤ t) (hxi : 0 < xi)
    (N a b : ℕ) (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ N)
    (Φ : ManyBody.BondInteraction (N + 1) q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
  (by
    exact (show Prop from
    let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
    let D := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
    let Sbulk : Finset (Fin 5) := {0, 2, 4}
    let cuts : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, N + 1]
    let A : Fin 5 → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
      fun j ↦ Φ.partialHamiltonian (Finset.univ.filter
        (fun i : Fin N ↦ cuts j.castSucc ≤ i.val ∧ i.val + 1 < cuts j.succ))
    let crossings := Finset.univ.filter
      (fun i : Fin N ↦ i.val + 1 ∈
        ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
    let Y := Φ.partialHamiltonian crossings
    let Ksites := interval (N + 1) (a + 2 * ell) (b + 1)
    let eK := intervalShiftOrderIso
      (hab.trans (Nat.le_succ b))
      (Nat.succ_le_succ ((Nat.le_add_right b (2 * ell)).trans hb))
    let J := interval (N + 1) (a + ell) (b + ell + 1)
    let eJ := intervalShiftOrderIso
      ((Nat.add_le_add_right ((Nat.le_add_right a (2 * ell)).trans hab) ell).trans
        (Nat.le_succ (b + ell)))
      (Nat.succ_le_succ ((Nat.add_le_add_left
        (Nat.le_mul_of_pos_left ell (by decide : 0 < 2)) b).trans hb))
    let beta := fun _ : Fin (N + 1) ↦ Fin q
    let midConfig := ManyBody.RegionConfig beta J
    let extConfig := ManyBody.ComplConfig beta J
    let Tm := Entropy.regionTensorCoordinates q J
    let heatWeight := t * (2 : ℝ) ^ (m + 1)
    let clusterBase := 2 * (Real.exp (1 / 3 : ℝ) - 1)
    let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
      Real.log (Real.log (1 + xi / heatWeight))) / (-Real.log clusterBase)⌉₊
    let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
    ∃ (e : Fin 5 → ℝ) (x : (Fin (N + 1) → Fin q) → ℂ) (E : ℝ),
      star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧ 0 ≤ E ∧ E ≤ 4 ∧
      let H := Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1
      (∃ z : (Fin (N + 1) → Fin q) → ℂ, star z ⬝ᵥ z = 1 ∧ H *ᵥ z = (E : ℂ) • z ∧
        (H - (E : ℂ) • 1).PosSemidef) ∧
      ∃ (bH : OrthonormalBasis (Fin (N + 1) → Fin q) ℂ
          (EuclideanSpace ℂ (Fin (N + 1) → Fin q)))
        (aH : (Fin (N + 1) → Fin q) → ℝ),
        (∀ v, toEuclideanCLM (n := Fin (N + 1) → Fin q) (𝕜 := ℂ) H (bH v) =
          (aH v : ℂ) • bH v) ∧
      ∃ (Acore : Fin ((b + 1) - (a + 2 * ell)) → MPOTensor q bond)
        (C : Fin (m + 1) → Matrix (Fin bond) (Fin bond) ℂ),
        let Z := fun z : ℂ ↦ MPOTensor.traceChainOperator Acore
          (∑ j : Fin (m + 1), z ^ j.val • C j)
        let Zphys := fun z : ℂ ↦ ManyBody.place (X := fun _ ↦ Fin q) Ksites
          (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding (Z z))
        ∃ (n : ℕ) (W : Fin n → Matrix midConfig midConfig ℂ),
          n ≤ D ∧
          (∀ i, IsOpenMPS ((b + ell + 1) - (a + ell)) (q * q)
            ((bond + 2) ^ k) (fun w ↦ W i
              (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).1)
              (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).2))) ∧
          ∀ (p : Fin 5 → ℝ)
            (_hp0 : ∀ j : Fin 5, j ∈ Sbulk → e j - 10 ≤ p j)
            (_hp1 : ∀ j : Fin 5, j ∈ Sbulk → p j ≤ e j),
            let z := Real.exp ((p 2 - e 2) / t)
            let Fraw : Fin 5 → Matrix (Fin (N + 1) → Fin q)
                (Fin (N + 1) → Fin q) ℂ := fun j ↦ (p j : ℂ) • 1 +
              cfc (Real.softTruncation t m) (A j - (p j : ℂ) • 1)
            let G : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
              (∑ j, ((if j ∈ Sbulk then Fraw j else A j) - (e j : ℂ) • 1)) + Y
            let Ghat : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
              G - Fraw 2 + (p 2 : ℂ) • 1 + Zphys (z : ℂ)
            ∃ (hGhat : Ghat.IsHermitian),
              ‖G - Ghat‖ ≤ xi ∧ ‖Ghat‖ ≤ Msoft + xi ∧
              ∃ mu : ℝ, -30 ≤ mu ∧ mu ≤ E ∧
                ∀ (eta T hwin w : ℝ), 0 < hwin → 0 < w → 3 * w ≤ eta →
                  let C := (crossings.card : ℝ)
                  let U := 2 * (eta + 30 + 3 * C + 2)
                  U ≤ t → U ≤ T → eta + 3 * C + 12 ≤ T →
                  let eta1 := eta - 3 * w
                  let eta2 := eta - w / 2
                  let rhoH1 := 3 * ((8 * C) * Real.exp (-(T - eta1 - 3 * C - 12) / 8) +
                    (t / (m : ℝ)) * (T / t) ^ m)
                  let rho1 := 3 * ((8 * C) * Real.exp (-(T - 2 * (eta1 + 30 + 3 * C + 2)) / 8) +
                    (t / (m : ℝ)) * (T / t) ^ m)
                  let rho2 := 3 * ((8 * C) * Real.exp (-(T - 2 * (eta2 + 30 + 3 * C + 2)) / 8) +
                    (t / (m : ℝ)) * (T / t) ^ m)
                  let L1 := (⌈(eta1 + hwin) / (2 * hwin)⌉₊ : ℝ) *
                    (rhoH1 + hwin) ^ 2 / (w / 2 + hwin) ^ 2
                  let L2 := (⌈(eta2 + hwin) / (2 * hwin)⌉₊ : ℝ) *
                    (rho2 + hwin) ^ 2 / (w / 2 + hwin) ^ 2
                  let c1 := mu + eta - w
                  let c0 := mu + eta - 2 * w + rho1
                  let Thi := Submodule.spectralSpanLE hGhat.eigenvectorBasis hGhat.eigenvalues c1
                  let Tlo := Submodule.spectralSpanLE hGhat.eigenvectorBasis hGhat.eigenvalues c0
                  let Delta := (2 * Real.exp (-2 * (k : ℝ) *
                    Real.sqrt ((c1 - c0) / (Msoft + xi - c0)))) ^ 2
                  rho1 < w →
                  Tlo ≤ Thi ∧
                  Submodule.IsCloseTo (2 * (L2 + softWindowPerturbationLoss ‖G‖ xi w c1))
                    (Submodule.spectralSpanLE bH aH (E + eta)) Thi ∧
                  Submodule.IsCloseTo
                    (2 * (softWindowPerturbationLoss ‖G‖ xi w (c0 - w / 2) + L1))
                    Tlo (Submodule.spectralSpanLE bH aH (E + eta1)) ∧
                  ∀ (S : Submodule ℂ (EuclideanSpace ℂ midConfig)) (delta : ℝ),
                    Submodule.IsViable (F := EuclideanSpace ℂ extConfig) delta S
                      (Thi.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
                    let grow := ⨆ i : Fin n, S.map
                      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := midConfig) (W i)).toLinearMap
                    Module.finrank ℂ grow ≤ n * Module.finrank ℂ S ∧
                      Submodule.IsViable (F := EuclideanSpace ℂ extConfig)
                        (Delta / (1 - delta) ^ 2) grow
                        (Tlo.map Tm.toLinearEquiv.toLinearMap))) := by
  classical
  intro resultType
  unfold resultType
  intro Msoft D Sbulk cuts A crossings Y Ksites eK J eJ
    beta midConfig extConfig Tm heatWeight clusterBase order bond
  with_reducible_and_instances
    obtain ⟨e, x, E, hx, hxe, he, hE0, hE4, hground, bH, aH, hEigH, Acore, C, hrest⟩ :=
      exists_soft_low_density_polynomial_core q ell m k t xi hq hell hm hk hscale hxi
        N a b hab hb Φ h0 h1
  refine ⟨e, x, E, hx, hxe, he, hE0, hE4, hground, bH, aH, hEigH, Acore, C, ?_⟩
  intro Z Zphys
  obtain ⟨n, W, hnD, hWbond, hcenter⟩ := hrest
  refine ⟨n, W, hnD, hWbond, ?_⟩
  intro p hpl hpu z Fraw G Ghat
  obtain ⟨hG, hGhat, hError, hNorm, hpoly, mu, hmu30, hmuE, hwindows⟩ := hcenter p hpl hpu
  refine ⟨hGhat, hError, hNorm, mu, hmu30, hmuE, ?_⟩
  intro eta T hwin w hhwin hw h3w Cc U hUt hUT hTorig eta1 eta2 rhoH1 rho1 rho2 L1 L2
    c1 c0 Thi Tlo Delta hrho
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hC0 : 0 ≤ Cc := Nat.cast_nonneg _
  have hW1 := hwindows eta1 T hwin (w / 2) (by dsimp only [eta1]; linarith only [h3w]) hhwin
    (by positivity) (by dsimp only [U, eta1] at hUt ⊢; linarith only [hw, hUt])
    (by dsimp only [U, eta1] at hUT ⊢; linarith only [hw, hUT])
    (by dsimp only [eta1]; linarith only [hw, h3w, hUT])
  have hW2 := hwindows eta2 T hwin (w / 2) (by dsimp only [eta2]; linarith only [hw, h3w]) hhwin
    (by positivity) (by dsimp only [U, eta2] at hUt ⊢; linarith only [hw, hUt])
    (by dsimp only [U, eta2] at hUT ⊢; linarith only [hw, hUT])
    (by dsimp only [eta2]; linarith only [hw, h3w, hUT])
  obtain ⟨-, -, hR1, -⟩ := hW1
  obtain ⟨-, -, -, hR2⟩ := hW2
  have hL2 : 0 ≤ L2 := by dsimp only [L2]; positivity
  obtain ⟨hHi, hLo⟩ := soft_low_density_window_closeness hG hGhat bH aH E mu eta w rho1 xi
    L1 L2 hxi hw hL2 hError hR1 hR2
  have hsep : c0 < c1 := by dsimp only [c0, c1]; linarith only [hrho]
  have hupper : c1 ≤ Msoft + xi := by
    have hU0 : 0 ≤ (ell : ℝ) := Nat.cast_nonneg _
    have ht3 : 2 * (eta + 30 + 3 * Cc + 2) ≤ t := hUt
    have hMs : 3 * t ≤ Msoft := by
      dsimp only [Msoft]
      nlinarith only [hscale, hlogm]
    dsimp only [c1]
    linarith only [hxi, hE4, hmuE, hw, h3w, hUt, hC0, hMs]
  refine ⟨Submodule.spectralSpanLE_mono_cutoff _ _ hsep.le, hHi, hLo, ?_⟩
  obtain ⟨_, _, _, _, _, hview⟩ := exists_chebyshev_nested_viability_of_polynomial_family
    (degree := k) Ghat hGhat hGhat.eigenvectorBasis hGhat.eigenvalues
    hGhat.toEuclideanCLM_eigenvectorBasis W (Entropy.regionTensorCoordinates q J)
    (fun Q hQ ↦ (hpoly Q hQ).imp fun M hM ↦
      Entropy.regionTensorCoordinates_conj_eq_sum_mapL J M W hM)
    c0 c1 (Msoft + xi) hsep hupper hNorm
  exact hview

end EfficientSoftLowDensityFamily

section FiveRegionSoftGroundEnergy

private lemma opNorm_toEuclideanCLM_domRestrict_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (S : Submodule ℂ (EuclideanSpace ℂ n)) :
    ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M).domRestrict S‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) (fun v ↦ ?_)
  have h := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M).le_opNorm v.val
  rwa [Matrix.l2_opNorm_toEuclideanCLM] at h

open Classical in
/-- **Global ground-energy approximation for the represented five-region soft approximant.**
Under the five-region three-bulk soft replacement, if the barrier cutoff `T` and scale `t`
satisfy `88 ≤ t, T` and control the `η = 0` reverse residual by `ρ`, then every Hermitian
operator `Ghat` within operator norm `ξ` of the exact soft Hamiltonian `G` has an attained
minimum eigenvalue `μ̂` satisfying `|E - μ̂| ≤ ρ + ξ`, where `E` is the attained ground energy
of the centered original Hamiltonian `H`. Auxiliary to ALVV, arXiv:1602.08828v2,
`t:aisgaplessefficient`, lines 1424–1457. -/
theorem global_groundEnergy_error_of_five_region_soft_approximant
    {N q ell m : ℕ} {t T xi rho E : ℝ}
    (hq : 2 ≤ q) (hell : 1 ≤ ell) (hm : 2 ≤ m)
    (ht88 : 88 ≤ t) (hT88 : 88 ≤ T)
    {a b : ℕ} (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ N)
    (Φ : ManyBody.BondInteraction (N + 1) q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (e : Fin 5 → ℝ) (x z : (Fin (N + 1) → Fin q) → ℂ)
    (hx : star x ⬝ᵥ x = 1)
    (hxe : ∀ j : Fin 5,
      let cuts : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, N + 1]
      Φ.partialHamiltonian (Finset.univ.filter
        (fun i : Fin N ↦ cuts j.castSucc ≤ i.val ∧ i.val + 1 < cuts j.succ)) *ᵥ x =
        (e j : ℂ) • x)
    (he : ∀ j : Fin 5,
      let cuts : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, N + 1]
      (Φ.partialHamiltonian (Finset.univ.filter
        (fun i : Fin N ↦ cuts j.castSucc ≤ i.val ∧ i.val + 1 < cuts j.succ)) -
        (e j : ℂ) • 1).PosSemidef)
    (hz : star z ⬝ᵥ z = 1)
    (hHz : (Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1) *ᵥ z = (E : ℂ) • z)
    (hE : ((Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1) - (E : ℂ) • 1).PosSemidef)
    (p : Fin 5 → ℝ)
    (hp0 : ∀ j : Fin 5, j ∈ ({0, 2, 4} : Finset (Fin 5)) → e j - 10 ≤ p j)
    (hp1 : ∀ j : Fin 5, j ∈ ({0, 2, 4} : Finset (Fin 5)) → p j ≤ e j)
    (Ghat : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hGhat : Ghat.IsHermitian)
    (hR : 3 * (32 * Real.exp (-(T - 88) / 8) + (t / (m : ℝ)) * (T / t) ^ m) ≤ rho)
    (herr :
      let Sbulk : Finset (Fin 5) := {0, 2, 4}
      let cuts : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, N + 1]
      let A : Fin 5 → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
        fun j ↦ Φ.partialHamiltonian (Finset.univ.filter
          (fun i : Fin N ↦ cuts j.castSucc ≤ i.val ∧ i.val + 1 < cuts j.succ))
      let crossings := Finset.univ.filter
        (fun i : Fin N ↦ i.val + 1 ∈
          ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
      let Y := Φ.partialHamiltonian crossings
      let Fraw : Fin 5 → Matrix (Fin (N + 1) → Fin q)
          (Fin (N + 1) → Fin q) ℂ := fun j ↦ (p j : ℂ) • 1 +
        cfc (Real.softTruncation t m) (A j - (p j : ℂ) • 1)
      let G := (∑ j, ((if j ∈ Sbulk then Fraw j else A j) - (e j : ℂ) • 1)) + Y
      ‖G - Ghat‖ ≤ xi) :
    ∃ muHat : ℝ,
      (∃ v : (Fin (N + 1) → Fin q) → ℂ, star v ⬝ᵥ v = 1 ∧ Ghat *ᵥ v = (muHat : ℂ) • v ∧
        (Ghat - (muHat : ℂ) • 1).PosSemidef) ∧
      |E - muHat| ≤ rho + xi := by
  let _ : Nonempty (Fin (N + 1) → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have ht : 0 < t := by linarith only [ht88]
  with_reducible_and_instances
    obtain ⟨hJ, e', x', z', E', hx', hxe', he', hz', hHz', hE', _hE0', _hEC', _hH',
        _bH', _aH', _hEigH', hfamily⟩ :=
      exists_five_region_soft_representation (N := N) (q := q)
        (k1 := a + 1) (k2 := a + 2 * ell) (k3 := b + 1) (k4 := b + 2 * ell)
        (by omega) (by omega) (by omega) (by omega) (by omega) Φ h0 h1
  have he_eq : e' = e := by
    funext j
    exact Matrix.groundEnergy_eq_of_normalized_eigenvectors _ (e' j) (e j) x' x
      (hxe' j) hx' (hxe j) hx (he' j) (he j)
  subst he_eq
  have hE_eq : E' = E :=
    Matrix.groundEnergy_eq_of_normalized_eigenvectors _ E' E z' z hHz' hz' hHz hz hE' hE
  subst hE_eq
  let Sbulk : Finset (Fin 5) := {0, 2, 4}
  with_reducible_and_instances
    obtain ⟨mu, w, hG, _hBpos, _hGH, hw, hGw, hGlow, _hmuD, _hmuE, _hmuC,
        _bG, _aG, _hEigG, _hfwd, _hrev, hwins, _hmpo⟩ :=
      hfamily Sbulk p t m hp0 hp1 ht hm
  have hSbulk : (Sbulk.card : ℝ) = 3 := by norm_num [Sbulk]
  have hC4 : ((Finset.univ.filter (fun i : Fin N ↦ i.val + 1 ∈
      ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))).card : ℝ) ≤ 4 := by
    exact_mod_cast hJ
  have hU88 : 2 * (0 + 10 * (Sbulk.card : ℝ) + 3 * ((Finset.univ.filter (fun i : Fin N ↦
      i.val + 1 ∈ ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))).card : ℝ) + 2) ≤ 88 := by
    rw [hSbulk]; linarith only [hC4]
  obtain ⟨hEmu0, hEmu_raw, -, -⟩ := hwins 0 T 1 1 le_rfl one_pos one_pos
    (hU88.trans ht88) (hU88.trans hT88) (by linarith only [hC4, hT88])
  have hEmu : E' - mu ≤ rho := by
    rw [hSbulk] at hEmu_raw
    exact hEmu_raw.trans (soft_residual_le_of_floor_le hC4 (by linarith only [hC4]) hR)
  have hGmin : minEigenvalue hG = mu := by
    have h0' := hG.minEigenvalue_eq_add_of_centered_ground 0 mu w hw
      (by simpa only [Complex.ofReal_zero, zero_smul, sub_zero] using hGw)
      (by simpa only [Complex.ofReal_zero, zero_smul, sub_zero] using hGlow)
    simpa only [add_zero] using h0'
  have hdiff1 : minEigenvalue hG - minEigenvalue hGhat ≤ xi := by
    refine Matrix.IsHermitian.minEigenvalue_sub_le_of_spectralSpanLE_residual _ Ghat hG hGhat
      0 xi le_rfl ?_
    exact (opNorm_toEuclideanCLM_domRestrict_le _ _).trans herr
  have hdiff2 : minEigenvalue hGhat - minEigenvalue hG ≤ xi := by
    refine Matrix.IsHermitian.minEigenvalue_sub_le_of_spectralSpanLE_residual Ghat _ hGhat hG
      0 xi le_rfl ?_
    refine (opNorm_toEuclideanCLM_domRestrict_le _ _).trans ?_
    rwa [norm_sub_rev]
  obtain ⟨i, hi⟩ := minEigenvalue_achieved hGhat
  refine ⟨minEigenvalue hGhat, ⟨⇑(hGhat.eigenvectorBasis i), ?_, ?_,
    sub_minEigenvalue_smul_one_posSemidef hGhat⟩, ?_⟩
  · have h := hGhat.eigenvectorBasis.inner_eq_one i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa only [dotProduct_comm] using h
  · change Ghat *ᵥ ⇑(hGhat.eigenvectorBasis i) =
      (minEigenvalue hGhat : ℂ) • ⇑(hGhat.eigenvectorBasis i)
    rw [hGhat.mulVec_eigenvectorBasis, hi, Complex.coe_smul]
  · rw [abs_le]
    constructor <;> linarith only [hEmu0, hEmu, hGmin, hdiff1, hdiff2]

end FiveRegionSoftGroundEnergy

end TNLean.MPS.AreaLaw.ALVV
