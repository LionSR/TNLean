/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Real.SoftTruncation
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.UniformPhysicalSoftImprovingFamily
public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.Analysis.Subspace.ViableSubspace
public import QICLean.Analysis.Order.LowEnergyPerturbation
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.SoftTruncation.SoftFamilyResiduals
import QICLean.ManyBody.Hamiltonian.Chain.ConsecutiveRegions
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.SoftTruncation.SoftClusterPrecision
import QICLean.Spectral.LowEnergy.Coordinates
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp

/-!
# The soft polynomial family on a five-region chain

`TNLean.MPS.AreaLaw.ALVV.exists_soft_low_density_polynomial_core` constructs, from the original
interactions alone, one family of middle operators, each a matrix product operator of open bond
`(bond + 2) ^ k` with `bond = 2 (m + 1) ℓ_c² q^{ℓ_c}` for the logarithmic cluster order `ℓ_c`,
with at most `(m k + 1)(q k)^{36 ℓ + 4 ⌊k / ℓ⌋}` members. It is chosen before the three estimated
bulk energies. For each admissible estimate, every polynomial of degree at most `k` in the soft
approximant decomposes over this family, and the exact soft Hamiltonian has windowed comparisons
with the original one. No spectral gap is assumed.

This is the construction of ALVV, arXiv:1602.08828v2, `t:aisefficient`, lines 1373–1420, and
`t:aisgaplessefficient`, lines 1439–1457. The parameters are chosen, and the restriction to the
five-region geometry removed, in `SoftLDTreeFamily` and `RegionalImprovingMPOFamily`.

**Local fix (cluster estimate and soft residuals):** the middle operator uses the corrected
interaction-label cluster estimate at a scale `t ≥ 3 m`, and the residuals are the corrected
regional ones. See `docs/paper-gaps/alvv16_cluster_approximation.tex` and
`docs/paper-gaps/alvv16_soft_regional_residuals.tex`.
-/

@[expose] public section

open ManyBody (interval)
open Matrix QuantumCircuit
open scoped BigOperators Kronecker TensorProduct Matrix.Norms.L2Operator MatrixOrder ComplexOrder

section EfficientSoftLowDensityCore

namespace TNLean.MPS.AreaLaw.ALVV

/-- Comparison of the low-energy spaces `VH` below `E + ·` of a Hamiltonian and `VG` below `mu + ·`
of its replacement by three soft truncations of order `m` and scale `t`, with `c` crossing terms:
in windows of step `hwin` and buffer `wbuf`, up to energy `eta` and with tail cutoff `T`, each space
is close to the other, with loss set by the two residuals, and `mu` is at most the residual below
`E`. ALVV, arXiv:1602.08828v2, `t:aisgaplessefficient`, lines 1424–1437. -/
abbrev HasSoftWindows {ι : Type*} [Fintype ι] (m : ℕ) (t c E mu : ℝ)
    (VH VG : ℝ → Submodule ℂ (EuclideanSpace ℂ ι)) : Prop :=
  ∀ (eta T hwin wbuf : ℝ), 0 ≤ eta → 0 < hwin → 0 < wbuf →
    let U := 2 * (eta + 30 + 3 * c + 2)
    U ≤ t → U ≤ T → eta + 3 * c + 12 ≤ T →
    let rhoH := 3 * ((8 * c) * Real.exp (-(T - eta - 3 * c - 12) / 8) +
      (t / (m : ℝ)) * (T / t) ^ m)
    let rhoG := 3 * ((8 * c) * Real.exp (-(T - U) / 8) + (t / (m : ℝ)) * (T / t) ^ m)
    let count := ⌈(eta + hwin) / (2 * hwin)⌉₊
    0 ≤ E - mu ∧ E - mu ≤ rhoG ∧
      Submodule.IsCloseTo ((count : ℝ) * (rhoH + hwin) ^ 2 / (wbuf + hwin) ^ 2)
        (VG (mu + eta + rhoG + wbuf)) (VH (E + eta)) ∧
      Submodule.IsCloseTo ((count : ℝ) * (rhoG + hwin) ^ 2 / (wbuf + hwin) ^ 2)
        (VH (E + eta + wbuf)) (VG (mu + eta))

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
    let cuts : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, N + 1]
    let A : Fin 5 → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
      fun j ↦ Φ.partialHamiltonian (Finset.univ.filter
        (fun i : Fin N ↦ cuts j.castSucc ≤ i.val ∧ i.val + 1 < cuts j.succ))
    let crossings := Finset.univ.filter
      (fun i : Fin N ↦ i.val + 1 ∈
        ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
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
        HasSoftApproximants ell m k t xi a b hab hb Φ e fun _ G _ _ ↦
          ∃ (hG : G.IsHermitian) (mu : ℝ), -30 ≤ mu ∧ mu ≤ E ∧
            HasSoftWindows m t (crossings.card : ℝ) E mu (Submodule.spectralSpanLE bH aH)
              (Submodule.spectralSpanLE hG.eigenvectorBasis hG.eigenvalues) := by
  intro cuts A crossings
  have ht : 0 < t := lt_of_lt_of_le (by positivity : 0 < 3 * (m : ℝ)) hscale
  obtain ⟨hJ, e, x, z0, E, hx, hxe, he, hz0, hHz0, hE, hE0, hEC, _hH, bH, aH, hEigH, hfam⟩ :=
    exists_five_region_soft_representation (N := N) (q := q)
      (k1 := a + 1) (k2 := a + 2 * ell) (k3 := b + 1) (k4 := b + 2 * ell)
      (by omega) (by omega) (by omega) (by omega) (by omega) Φ h0 h1
  refine ⟨e, x, E, hx, hxe, he, hE0, hEC.trans (by exact_mod_cast hJ), ⟨z0, hz0, hHz0, hE⟩,
    bH, aH, hEigH, hasSoftApproximants_of_minima hq hell hm hk hscale hxi hab hb Φ h0 h1 e
      (Matrix.le_iff.mpr (he 2)) ?_⟩
  intro p hpl hpu Msoft G
  obtain ⟨mu, w, hG, _hBpos, _hGH, _hw, _hGw, _hGlow, hmuD, hmuE, _hmuC,
      bG, aG, hEigG, _hforward, _hreverse, hwindows, _hmpo⟩ :=
    hfam {0, 2, 4} p t m hpl hpu ht hm
  refine ⟨hG, norm_five_region_soft_three_bulk_le (L := N + 1) (q := q)
    (k1 := a + 1) (k2 := a + 2 * ell) (k3 := b + 1) (k4 := b + 2 * ell) (ell := ell)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    Φ h0 h1 e x hx hxe he p t m hpl hpu ht (by omega), ?_⟩
  intro n W Ghat hGhat _ _ _ _
  have hcard : ((({0, 2, 4} : Finset (Fin 5)).card : ℕ) : ℝ) = 3 := by norm_num
  have h30 : (10 : ℝ) * 3 = 30 := by norm_num
  refine ⟨hG, mu, by linarith only [hmuD, hcard], hmuE, ?_⟩
  intro eta T hwin wbuf heta hhwin hwbuf U hUt hUT hTorig rhoH rhoG count
  have hG' (c : ℝ) := Submodule.spectralSpanLE_eq_of_eigenbases
    bG hG.eigenvectorBasis aG hG.eigenvalues hEigG hG.toEuclideanCLM_eigenvectorBasis c
  have hwins := hwindows eta T hwin wbuf heta hhwin hwbuf
  simp only [hcard, h30] at hwins
  obtain ⟨h1', h2', h3', h4'⟩ := hwins hUt hUT hTorig
  refine ⟨h1', h2', ?_, ?_⟩
  · rw [← hG']; exact h3'
  · rw [← hG']; exact h4'

end TNLean.MPS.AreaLaw.ALVV

end EfficientSoftLowDensityCore
