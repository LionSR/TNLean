/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Real.SoftTruncation
public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.HardTruncationResidual
import QICLean.Spectral.Filter.SoftTruncationRemainder
import QICLean.Spectral.Perturbation.ResidualComparison
import QICLean.Spectral.Filter.SoftTruncationAccuracy
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import QICLean.ManyBody.Hamiltonian.Chain.ConsecutiveRegions
import QICLean.Spectral.Eigenvalue.GroundEnergyBounds
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Spectral.Filter.ShiftedSoftHardTruncation
import QICLean.Spectral.Filter.SoftTruncationCoercivity
import QICLean.Spectral.LowEnergy.ExponentialWeightRestriction

/-!
# The physical residual at independent soft-truncation scale and order

The actual regional exponential moment controls the defining soft-truncation
operator on the whole original low-energy window. The scalar remainder is
factored through an exponential of the same regional operator. No moment or
residual estimate is assumed in the physical theorem.

## The physical soft-truncation residual on the soft spectral window

The actual soft Hamiltonian is compared with a hard truncation only in matrix
order. The resulting high-projection coercivity controls an exponential moment
on its own low-energy space. The scalar remainder then bounds the difference
from the original Hamiltonian on that same space.

## Two residuals with the same regional and ground energies

The original-window and soft-window constructions have the same attained
regional minima. Equality follows from their normalized ground witnesses;
the corresponding centered original ground energies then agree as well.
Thus both estimates apply to one literal soft Hamiltonian, with its own
actual eigenbasis and ground energy.

## Directed physical soft spectral comparisons at prescribed accuracy

One logarithmic order is chosen before all chain and Hamiltonian data. The
two residuals, with their common regional minima, control the displacement
of the actual ground energies and both enlarged spectral windows. Neither
a residual estimate nor a spectral comparison is supplied as a hypothesis.

**Local fix (corrected residual comparison):** These theorems are corrected
auxiliaries to ALVV, arXiv:1602.08828v2, `def:soft-trunc` and `lem:exp-approx`,
lines 1175–1255, rather than the false printed uniform energy estimate or the
source's gap prescription. `exists_interval_physical_scaled_soft_truncation_residual`,
`exists_interval_physical_scaled_soft_reverse_residual`, and
`exists_interval_physical_scaled_soft_residuals` take positive scale `t ≤ 4 * m`
(with the explicit reverse cutoff condition and correction `(t / 2) * (1 / 2) ^ m`
in the reverse-residual statements);
`exists_interval_physical_scaled_soft_low_energy_closeness` takes `t = 3 * m`
with positive bandwidth and enlargement; and the equal-scale theorems below
take `t = m`. See `docs/paper-gaps/alvv16_soft_truncation_energy_estimate.tex`.

**Scope restriction (one interval and equal scale and order):** These equal-scale
auxiliaries (`t = m`, a single positive integer) retain the explicit reverse scale
condition (`m / 2 ≥ 17 + eta + alpha`, with `alpha = (m / 2) * 2 ^ (-m)`, in
`exists_interval_physical_soft_residuals` and
`exists_interval_physical_soft_reverse_residual`) and positive bandwidth and
enlargement (in `exists_interval_physical_soft_low_energy_closeness`). See
`docs/paper-gaps/alvv16_soft_truncation_energy_estimate.tex`. Applies to
`exists_interval_physical_soft_residuals`,
`exists_interval_physical_soft_low_energy_closeness`,
`exists_interval_physical_soft_truncation_residual`, and
`exists_interval_physical_soft_reverse_residual`.

It also contains the following results.

* `TNLean.MPS.AreaLaw.exists_interval_physical_soft_low_energy_closeness`: directed physical soft
  spectral comparisons at prescribed accuracy.
-/

@[expose] public section

section PhysicalScaledSoftTruncationResidualSection

section PhysicalScaledSoftTruncationResidual

section

open ManyBody (interval)

open Matrix
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- The actual soft-truncated Hamiltonian has an exponentially small residual
on the actual original low-energy window. Regional minima and original ground
data are constructed before the approximate energy, bandwidth and order. No
moment or residual bound is supplied. ALVV, arXiv:1602.08828v2,
`def:soft-trunc` and `lem:exp-approx`, lines 1175–1255; this is the corrected
independent-scale residual, rather than the reverse spectral comparison. -/
theorem exists_interval_physical_scaled_soft_truncation_residual
    (L q p r : ℕ) (hq : 0 < q) (hpr : p ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let k : Fin 6 → ℕ := ![0, p, r, r, r, L]
    let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
    ∃ (e : Fin 5 → ℝ) (E0 : ℝ) (x z : (Fin L → Fin q) → ℂ),
      let H := Φ.hamiltonian
      let Hc := H - (((∑ j, e j) : ℝ) : ℂ) • 1
      ∃ hHc : Hc.IsHermitian,
        star x ⬝ᵥ x = 1 ∧
        (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
        (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
        star z ⬝ᵥ z = 1 ∧ Hc *ᵥ z = (E0 : ℂ) • z ∧
        (Hc - (E0 : ℂ) • 1).PosSemidef ∧ 0 ≤ E0 ∧ E0 ≤ 2 ∧
        ∀ (eps eta : ℝ) (m : ℕ) (t : ℝ), e 1 - 10 ≤ eps → eps ≤ e 1 →
          0 ≤ eta → 0 < m → 0 < t → t ≤ 4 * m →
          let G := Submodule.spectralSpanLE hHc.eigenvectorBasis hHc.eigenvalues (E0 + eta)
          let Hsoft := H - A 1 + (eps : ℂ) • 1 +
            cfc (Real.softTruncation t m) (A 1 - (eps : ℂ) • 1)
          Hsoft.IsHermitian ∧ Hsoft ≤ H ∧
            ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
              (H - Hsoft)).domRestrict G‖ ≤
              80 * Real.exp ((17 + eta) / 8 - t / 16) := by
  intro k A
  obtain ⟨e, E0, x, z, hHc, hxunit, hx, he, hzunit, hz, hElow, hE0, hE2, hmoment⟩ :=
    exists_interval_regional_exponential_moment L q p r hq hpr hrL Φ h0 h1
  refine ⟨e, E0, x, z, ?_⟩
  intro H Hc
  refine ⟨hHc, hxunit, hx, he, hzunit, hz, hElow, hE0, hE2, ?_⟩
  intro eps eta m t hepslo hepshi heta hm ht htm G Hsoft
  let U := A 1 - (eps : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
  have hmin : (e 1 : ℝ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) ≤ A 1 := by
    simpa only [Complex.coe_smul] using Matrix.le_iff.mpr (he 1)
  have heps : eps • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) ≤ (e 1 : ℝ) • 1 :=
    smul_le_smul_of_nonneg_right hepshi zero_le_one
  have hU : U.PosSemidef := by
    apply Matrix.le_iff.mp
    simpa only [Complex.coe_smul] using heps.trans hmin
  have hdiff : H - Hsoft = U - cfc (Real.softTruncation t m) U := by
    dsimp only [Hsoft, U]
    abel
  have hdpos : (H - Hsoft).PosSemidef := by
    rw [hdiff]
    exact Matrix.le_iff.mp
      (hU.softTruncation_hard_bounds t m ht hm).2
  have hH : H.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  have hsoft : Hsoft.IsHermitian := by
    have heq : H - (H - Hsoft) = Hsoft := by abel
    exact heq ▸ hH.sub hdpos.isHermitian
  refine ⟨hsoft, Matrix.le_iff.mpr hdpos, ?_⟩
  rw [hdiff]
  have hweight : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
      (NormedSpace.exp ((1 / 8 : ℝ) • U))).domRestrict G‖ ≤
      5 * Real.exp ((17 + eta) / 8) := by
    have h := hmoment eps eta hepslo hepshi heta
    simp only [U, Complex.coe_smul]
    convert h using 0
  refine (Matrix.norm_softTruncation_remainder_domRestrict_le_exp_weight_of_scale_le
    U hU m hm t ht htm G).trans ?_
  calc
    _ ≤ (16 * Real.exp (-t / 16)) * (5 * Real.exp ((17 + eta) / 8)) :=
      mul_le_mul_of_nonneg_left hweight (by positivity)
    _ = 80 * (Real.exp (-t / 16) * Real.exp ((17 + eta) / 8)) := by ring
    _ = 80 * Real.exp ((17 + eta) / 8 - t / 16) := by
      rw [← Real.exp_add]
      congr 2
      ring

end TNLean.MPS.AreaLaw

end

section

open ManyBody (interval)

open Matrix
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open ManyBody.BondInteraction (five_region_original_bond_data
  pairwise_commute_sum_internal_consecutive_regions)

namespace TNLean.MPS.AreaLaw

/-- At most two bonds of the chain end at one of the cuts `p, r, r, r`. -/
private lemma card_filter_bond_mem_cuts_le_two (L p r : ℕ) :
    (Finset.univ.filter
      (fun i : Fin (L - 1) ↦ i.val + 1 ∈ ({p, r, r, r} : Finset ℕ))).card ≤ 2 := by
  have hc := Finset.card_le_card_of_injOn (fun i : Fin (L - 1) ↦ i.val + 1)
    (s := Finset.univ.filter
      (fun i : Fin (L - 1) ↦ i.val + 1 ∈ ({p, r, r, r} : Finset ℕ))) (t := {p, r})
    (fun i hi ↦ by
      change i.val + 1 ∈ ({p, r} : Finset ℕ)
      have hm := (Finset.mem_filter.mp hi).2
      simpa only [Finset.mem_insert, Finset.mem_singleton, or_self] using hm)
    (by intro i _ j _ hij; apply Fin.ext; change i.val + 1 = j.val + 1 at hij; omega)
  exact hc.trans Finset.card_le_two

/-- The actual soft Hamiltonian has an attained ground energy and an
exponentially small residual on its own low-energy window. Original regional
minima are chosen before the approximate regional energy and order; the soft
ground data are chosen before the bandwidth. No moment, residual, gap or
ground-space-rank hypothesis is supplied. Corrected auxiliary to ALVV,
arXiv:1602.08828v2, `def:soft-trunc` and `lem:exp-approx`, lines 1178–1255. -/
theorem exists_interval_physical_scaled_soft_reverse_residual
    (L q p r : ℕ) (hq : 0 < q) (hpr : p ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let k : Fin 6 → ℕ := ![0, p, r, r, r, L]
    let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
    ∃ (e : Fin 5 → ℝ) (E0 : ℝ) (x z : (Fin L → Fin q) → ℂ),
      let H := Φ.hamiltonian
      let Hc := H - (((∑ j, e j) : ℝ) : ℂ) • 1
      ∃ _hHc : Hc.IsHermitian,
        star x ⬝ᵥ x = 1 ∧
        (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
        (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
        star z ⬝ᵥ z = 1 ∧ Hc *ᵥ z = (E0 : ℂ) • z ∧
        (Hc - (E0 : ℂ) • 1).PosSemidef ∧ 0 ≤ E0 ∧ E0 ≤ 2 ∧
        ∀ (eps : ℝ) (m : ℕ) (t : ℝ), e 1 - 10 ≤ eps → eps ≤ e 1 → 0 < m → 0 < t → t ≤ 4 * m →
          10 ≤ t / 2 →
          let alpha := t / 2 * (1 / 2 : ℝ) ^ m
          let Hsoft := H - A 1 + (eps : ℂ) • 1 +
            cfc (Real.softTruncation t m) (A 1 - (eps : ℂ) • 1)
          let Hsc := Hsoft - (((∑ j, e j) : ℝ) : ℂ) • 1
          ∃ (Es : ℝ) (zs : (Fin L → Fin q) → ℂ) (hHsc : Hsc.IsHermitian),
            Hsoft ≤ H ∧ star zs ⬝ᵥ zs = 1 ∧ Hsc *ᵥ zs = (Es : ℂ) • zs ∧
            (Hsc - (Es : ℂ) • 1).PosSemidef ∧ -alpha ≤ Es ∧ Es ≤ E0 ∧
            ∀ eta : ℝ, 0 ≤ eta → 17 + eta + alpha ≤ t / 2 →
              let G := Submodule.spectralSpanLE hHsc.eigenvectorBasis
                hHsc.eigenvalues (Es + eta)
              ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
                (H - Hsoft)).domRestrict G‖ ≤
                  80 * Real.exp ((17 + eta + alpha) / 8 - t / 16) := by
  classical
  intro k A
  let I : Fin 5 → Finset (Fin (L - 1)) := fun j ↦ Finset.univ.filter
    (fun i ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ)
  let J : Finset (Fin (L - 1)) := Finset.univ.filter
    (fun i ↦ i.val + 1 ∈ ({p, r, r, r} : Finset ℕ))
  let Y : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := ∑ i ∈ J, Φ.term i
  obtain ⟨hk, _hR, _hAs, hAcap, hY, _hYC, _hJ4, hH⟩ :=
    five_region_original_bond_data L q p r r r hpr le_rfl le_rfl hrL Φ h0 h1
  have hJ2 : J.card ≤ 2 := card_filter_bond_mem_cuts_le_two L p r
  obtain ⟨e, E0, x, z, hHc, hxunit, hx, he, hzunit, hz, hElow, hE0, hE2, hforward⟩ :=
    exists_interval_physical_scaled_soft_truncation_residual L q p r hq hpr hrL Φ h0 h1
  refine ⟨e, E0, x, z, ?_⟩
  intro H Hc
  refine ⟨hHc, hxunit, hx, he, hzunit, hz, hElow, hE0, hE2, ?_⟩
  intro eps m t hepslo hepshi hm ht htm htau alpha Hsoft Hsc
  let F := (eps : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) +
    cfc (Real.softTruncation t m) (A 1 - (eps : ℂ) • 1)
  let Xs : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
    ∑ j, ((if j = 1 then F else A j) - (e j : ℂ) • 1)
  have hsplit : Xs + Y = Hsc := by
    have hreplace : (∑ j : Fin 5, (if j = 1 then F else A j)) = ∑ j, A j + F - A 1 := by
      have hf : (fun j : Fin 5 ↦ if j = 1 then F else A j) =
          (fun j ↦ A j + if j = 1 then F - A 1 else 0) := by
        funext j
        by_cases hj : j = 1 <;> simp [hj]
      rw [hf, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      abel
    dsimp only [Xs]
    have heq : (∑ j, (e j : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)) =
        (((∑ j, e j) : ℝ) : ℂ) • 1 := by
      push_cast
      exact Finset.sum_smul.symm
    rw [Finset.sum_sub_distrib, hreplace, heq]
    change (∑ j, A j) + F - A 1 - (((∑ j, e j) : ℝ) : ℂ) • 1 + Y = _
    dsimp only [Hsc, Hsoft, F, H]
    rw [hH]
    abel
  have hcoerce (u : ℝ) (hu : 0 ≤ u) (hut : u ≤ t / 2 - 10) :=
    Matrix.softTruncation_centered_coercivity A e 1 eps t u m
      (fun j ↦ (hAcap j).1.isHermitian) (fun j ↦ Matrix.le_iff.mpr (he j))
      hepslo hepshi ht hm hu hut
  have hXpos : (Xs + (alpha : ℂ) • 1).PosSemidef :=
    (hcoerce 0 le_rfl (by linarith only [htau])).1
  obtain ⟨hsoft, hsoftH, _hres⟩ := hforward eps 0 m t hepslo hepshi le_rfl hm ht htm
  have hHsc : Hsc.IsHermitian := hsoft.sub (isHermitian_one.smul (by simp [isSelfAdjoint_iff]))
  let : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
  obtain ⟨Es, zs, hzs, hzsunit, hEslow⟩ := exists_unit_eigenvector_minEigenvalue hHsc
  have hElowsoft : -alpha ≤ Es := by
    have hpos : (Hsc + (alpha : ℂ) • 1).PosSemidef := by
      have heq : Xs + (alpha : ℂ) • 1 + Y = Hsc + (alpha : ℂ) • 1 := by rw [← hsplit]; abel
      exact heq ▸ hXpos.add hY
    have hev : (Hsc + (alpha : ℂ) • 1) *ᵥ zs = ((Es + alpha : ℝ) : ℂ) • zs := by
      rw [add_mulVec, smul_mulVec, one_mulVec, hzs, Complex.ofReal_add, add_smul]
    have hb := hpos.nonneg_of_normalized_eigenvector (Es + alpha) zs hev hzsunit
    linarith only [hb]
  have hEs0 : Es ≤ E0 := by
    have hd : (Hc - Hsc).PosSemidef := by
      have hd : (H - Hsoft).PosSemidef := Matrix.le_iff.mp hsoftH
      have heq : Hc - Hsc = H - Hsoft := by dsimp only [Hc, Hsc]; abel
      exact heq.symm ▸ hd
    have hp : (Hc - (Es : ℂ) • 1).PosSemidef := by
      convert hd.add hEslow using 1
      abel
    have hv : (Hc - (Es : ℂ) • 1) *ᵥ z = ((E0 - Es : ℝ) : ℂ) • z := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, hz, Complex.ofReal_sub, sub_smul]
    exact sub_nonneg.mp (hp.nonneg_of_normalized_eigenvector (E0 - Es) z hv hzunit)
  refine ⟨Es, zs, hHsc, hsoftH, hzsunit, hzs, hEslow, hElowsoft, hEs0, ?_⟩
  intro eta heta hscale G
  let C : ℝ := 2 * (J.card : ℝ)
  let u : ℝ := Es + alpha + eta + C + 1
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hC4 : C ≤ 4 := by
    have hc : (J.card : ℝ) ≤ 2 := by exact_mod_cast hJ2
    dsimp only [C]
    linarith only [hc]
  obtain ⟨hu0, hut, hu, hgap, hden⟩ := Real.softTruncation_reverse_cutoff_bounds_of_scale
    m t Es eta C hElowsoft (hEs0.trans hE2) heta hC0 hC4 hscale
  have hpair := pairwise_commute_sum_internal_consecutive_regions k hk Φ
  have hscalar (a : ℂ) : Commute (a • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)) (A 1) := by
    change (a • 1) * A 1 = A 1 * (a • 1)
    simpa only [Algebra.algebraMap_eq_smul_one] using Algebra.commutes a (A 1)
  have hF : Commute F (A 1) :=
    (hscalar eps).add_left (((Commute.refl (A 1)).sub_left (hscalar eps)).cfc_real _)
  have hcomm : Commute (Xs + (alpha : ℂ) • 1) (A 1) := by
    apply Commute.add_left ?_ (hscalar alpha)
    apply Commute.sum_left
    intro j _
    apply Commute.sub_left ?_ (hscalar (e j))
    by_cases hj : j = 1
    · simpa only [hj, ite_true] using hF
    · simpa only [hj, ite_false] using hpair hj
  let a := fun j ↦ hHsc.eigenvalues j + alpha
  have hEigen : ∀ j, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
      (Xs + (alpha : ℂ) • 1 + Y) (hHsc.eigenvectorBasis j) =
        (a j : ℂ) • hHsc.eigenvectorBasis j := by
    intro j
    have heq : Xs + (alpha : ℂ) • 1 + Y = Hsc + (alpha : ℂ) • 1 := by rw [← hsplit]; abel
    rw [heq, toEuclideanCLM_add_smul_one_apply]
    exact (congrArg (· + (alpha : ℂ) • hHsc.eigenvectorBasis j)
      (hHsc.toEuclideanCLM_eigenvectorBasis j)).trans
        (by rw [← add_smul]; exact congrArg (· • _) (Complex.ofReal_add _ _).symm)
  have hGeq : Submodule.spectralSpanLE hHsc.eigenvectorBasis a (Es + alpha + eta) = G := by
    apply Submodule.ext
    intro v
    change v ∈ Submodule.spectralSpanLE hHsc.eigenvectorBasis a (Es + alpha + eta) ↔
      v ∈ Submodule.spectralSpanLE hHsc.eigenvectorBasis hHsc.eigenvalues (Es + eta)
    rw [Submodule.mem_spectralSpanLE_iff, Submodule.mem_spectralSpanLE_iff]
    constructor <;> intro hv j hj <;> apply hv j <;> dsimp only [a] at * <;> linarith only [hHsc,
        hj]
  obtain ⟨Z, hZ, hZn⟩ := ManyBody.BondInteraction.exists_weighted_low_restriction
    (I 1) J Φ (fun i _ ↦ h0 i) (fun i _ ↦ h1 i)
    (Xs + (alpha : ℂ) • 1) (e 1) u (Es + alpha + eta) (1 / 8)
    (by norm_num) (by norm_num) hcomm (hcoerce u hu0 hut).2
    hHsc.eigenvectorBasis a hEigen hgap
  change ‖Z‖ ≤ C / (u - (Es + alpha + eta) - C) at hZn
  rw [hden, div_one] at hZn
  have hA : (A 1).IsHermitian := (hAcap 1).1.isHermitian
  have hweight := Matrix.norm_exp_domRestrict_le_of_high_restriction
    (A 1) hA (e 1) u (1 / 8) C (by norm_num) _ Z hZ hZn
  rw [hGeq] at hweight
  have hshift := Matrix.norm_shifted_exp_domRestrict_le
    (A 1) (e 1) u eps (1 / 8) (1 + C) G hweight
  have hexp : Real.exp ((1 / 8 : ℝ) * (e 1 + u - eps)) ≤
      Real.exp ((17 + eta + alpha) / 8) := by
    apply Real.exp_le_exp.mpr
    linarith only [hepslo, hu]
  have hmoment : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
      (NormedSpace.exp ((1 / 8 : ℝ) • (A 1 - (eps : ℂ) • 1)))).domRestrict G‖ ≤
      5 * Real.exp ((17 + eta + alpha) / 8) := by
    simp only [Complex.coe_smul] at *
    refine hshift.trans ?_
    calc
      _ ≤ Real.exp ((17 + eta + alpha) / 8) * 5 :=
        mul_le_mul hexp (by linarith only [hC4]) (by linarith only [hC0])
          (Real.exp_nonneg _)
      _ = 5 * Real.exp ((17 + eta + alpha) / 8) := mul_comm _ _
  let U := A 1 - (eps : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
  have hU : U.PosSemidef := by
    have hmin : (e 1 : ℝ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) ≤ A 1 := by
      simpa only [Complex.coe_smul] using Matrix.le_iff.mpr (he 1)
    have hep : eps • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) ≤ (e 1 : ℝ) • 1 :=
      smul_le_smul_of_nonneg_right hepshi zero_le_one
    apply Matrix.le_iff.mp
    simpa only [Complex.coe_smul] using hep.trans hmin
  have hdiff : H - Hsoft = U - cfc (Real.softTruncation t m) U := by
    dsimp only [Hsoft, U]
    abel
  rw [hdiff]
  refine (Matrix.norm_softTruncation_remainder_domRestrict_le_exp_weight_of_scale_le
    U hU m hm t ht htm G).trans ?_
  calc
    _ ≤ (16 * Real.exp (-t / 16)) *
        (5 * Real.exp ((17 + eta + alpha) / 8)) :=
      mul_le_mul_of_nonneg_left hmoment (by positivity)
    _ = 80 * Real.exp ((17 + eta + alpha) / 8 - t / 16) := by
      rw [show (16 * Real.exp (-t / 16)) *
          (5 * Real.exp ((17 + eta + alpha) / 8)) =
          80 * (Real.exp (-t / 16) * Real.exp ((17 + eta + alpha) / 8)) by ring,
        ← Real.exp_add]
      congr 2
      ring

end TNLean.MPS.AreaLaw

end

section

open ManyBody (interval)

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- Both actual residuals can be obtained with the same original regional
minima and the same original ground energy. The returned ground energies are
identified with the canonical minima of the actual centered matrices.
Supporting ALVV, arXiv:1602.08828v2, `lem:exp-approx`, lines 1195–1255. -/
theorem exists_interval_physical_scaled_soft_residuals
    (L q p r : ℕ) (hq : 0 < q) (hpr : p ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
    let k : Fin 6 → ℕ := ![0, p, r, r, r, L]
    let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
    ∃ (e : Fin 5 → ℝ) (E0 : ℝ) (x : (Fin L → Fin q) → ℂ),
      let H := Φ.hamiltonian
      let Hc := H - (((∑ j, e j) : ℝ) : ℂ) • 1
      ∃ hHc : Hc.IsHermitian,
        star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
        (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
        E0 = minEigenvalue hHc ∧ 0 ≤ E0 ∧ E0 ≤ 2 ∧
        ∀ (eps : ℝ) (m : ℕ) (t : ℝ), e 1 - 10 ≤ eps → eps ≤ e 1 → 0 < m → 0 < t → t ≤ 4 * m →
          10 ≤ t / 2 →
          let alpha := t / 2 * (1 / 2 : ℝ) ^ m
          let Hsoft := H - A 1 + (eps : ℂ) • 1 +
            cfc (Real.softTruncation t m) (A 1 - (eps : ℂ) • 1)
          let Hsc := Hsoft - (((∑ j, e j) : ℝ) : ℂ) • 1
          ∃ (Es : ℝ) (hHsc : Hsc.IsHermitian),
            Es = minEigenvalue hHsc ∧ Hsoft ≤ H ∧ -alpha ≤ Es ∧ Es ≤ E0 ∧
            ∀ eta : ℝ, 0 ≤ eta → 17 + eta + alpha ≤ t / 2 →
              ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
                (H - Hsoft)).domRestrict (Submodule.spectralSpanLE hHc.eigenvectorBasis
                  hHc.eigenvalues (E0 + eta))‖ ≤
                    80 * Real.exp ((17 + eta) / 8 - t / 16) ∧
              ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
                (H - Hsoft)).domRestrict (Submodule.spectralSpanLE hHsc.eigenvectorBasis
                  hHsc.eigenvalues (Es + eta))‖ ≤
                    80 * Real.exp ((17 + eta + alpha) / 8 - t / 16) := by
  classical
  intro _inst k A
  obtain ⟨e, E0, x, z, hO, hxunit, hx, he, hzunit, hz, hElow, hE0, hE2, hforward⟩ :=
    exists_interval_physical_scaled_soft_truncation_residual L q p r hq hpr hrL Φ h0 h1
  obtain ⟨er, Er, xr, zr, hOr, hxrunit, hxr, her, hzrunit, hzr, hErlow,
    _hEr0, _hEr2, hreverse⟩ :=
    exists_interval_physical_scaled_soft_reverse_residual L q p r hq hpr hrL Φ h0 h1
  have heq : er = e := by
    funext j
    exact Matrix.groundEnergy_eq_of_normalized_eigenvectors (A j) (er j) (e j)
      xr x (hxr j) hxrunit (hx j) hxunit (her j) (he j)
  subst er
  have hEq : Er = E0 := Matrix.groundEnergy_eq_of_normalized_eigenvectors
    (Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1) Er E0 zr z
      hzr hzrunit hz hzunit hErlow hElow
  subst Er
  refine ⟨e, E0, x, ?_⟩
  intro H Hc
  refine ⟨hO, hxunit, hx, he, ?_, hE0, hE2, ?_⟩
  · have hc := hO.minEigenvalue_eq_add_of_centered_ground 0 E0 z hzunit
      (by simpa only [Complex.ofReal_zero, zero_smul, sub_zero] using hz)
      (by simpa only [Complex.ofReal_zero, zero_smul, sub_zero] using hElow)
    simpa only [add_zero] using hc.symm
  intro eps m t hepslo hepshi hm ht htm htau alpha Hsoft Hsc
  obtain ⟨Es, zs, hS, hsoftH, hzsunit, hzs, hEslow, hElowsoft, hEs0, hres⟩ :=
    hreverse eps m t hepslo hepshi hm ht htm htau
  refine ⟨Es, hS, ?_, hsoftH, hElowsoft, hEs0, ?_⟩
  · have hc := hS.minEigenvalue_eq_add_of_centered_ground 0 Es zs hzsunit
      (by simpa only [Complex.ofReal_zero, zero_smul, sub_zero] using hzs)
      (by simpa only [Complex.ofReal_zero, zero_smul, sub_zero] using hEslow)
    simpa only [add_zero] using hc.symm
  intro eta heta hscale
  exact ⟨by convert (hforward eps eta m t hepslo hepshi heta hm ht htm).2.2 using 0,
    by convert hres eta heta hscale using 0⟩

end TNLean.MPS.AreaLaw

end

section

open ManyBody (interval)

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- Directed spectral comparisons between the original and the soft Hamiltonian for any order `m`
and scale `t` whose residual budget is at most the prescribed error. Regional minima and the
actual ground data are constructed. Auxiliary to ALVV, arXiv:1602.08828v2, `lem:exp-approx`,
lines 1195–1255. -/
private theorem exists_interval_soft_low_energy_closeness_of_scale
    (eta w delta : ℝ) (heta : 0 < eta) (hw : 0 < w) (hdelta : 0 < delta) (m : ℕ) (t : ℝ)
    (hm : 0 < m) (ht : 0 < t) (htm : t ≤ 4 * m) (htau : 10 ≤ t / 2)
    (hscale : 17 + eta + t / 2 * (1 / 2 : ℝ) ^ m ≤ t / 2) :
    let rho := min 1 (min (w / 2) (delta * w ^ 2 / (2 * (eta + 2))))
    80 * Real.exp ((17 + eta + t / 2 * (1 / 2 : ℝ) ^ m) / 8 - t / 16) ≤ rho →
  ∀ (L q p r : ℕ) (hq : 0 < q) (_hpr : p ≤ r) (_hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q),
    (∀ i, 0 ≤ Φ.term i) → (∀ i, Φ.term i ≤ 1) →
    let : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
    let k : Fin 6 → ℕ := ![0, p, r, r, r, L]
    let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
    ∃ (e : Fin 5 → ℝ) (E0 : ℝ) (x : (Fin L → Fin q) → ℂ),
      let H := Φ.hamiltonian
      let Hc := H - (((∑ j, e j) : ℝ) : ℂ) • 1
      ∃ hHc : Hc.IsHermitian,
        star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
        (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
        E0 = minEigenvalue hHc ∧ 0 ≤ E0 ∧ E0 ≤ 2 ∧
        ∀ eps : ℝ, e 1 - 10 ≤ eps → eps ≤ e 1 →
          let Hsoft := H - A 1 + (eps : ℂ) • 1 +
            cfc (Real.softTruncation t m) (A 1 - (eps : ℂ) • 1)
          let Hsc := Hsoft - (((∑ j, e j) : ℝ) : ℂ) • 1
          ∃ (Es : ℝ) (hHsc : Hsc.IsHermitian),
            Es = minEigenvalue hHsc ∧ Hsoft ≤ H ∧
            0 ≤ E0 - Es ∧ E0 - Es ≤ rho ∧
            Submodule.IsCloseTo delta
              (Submodule.spectralSpanLE hHsc.eigenvectorBasis hHsc.eigenvalues
                (Es + eta + w))
              (Submodule.spectralSpanLE hHc.eigenvectorBasis hHc.eigenvalues
                (E0 + eta)) ∧
            Submodule.IsCloseTo delta
              (Submodule.spectralSpanLE hHc.eigenvectorBasis hHc.eigenvalues
                (E0 + eta + w))
              (Submodule.spectralSpanLE hHsc.eigenvectorBasis hHsc.eigenvalues
                (Es + eta)) := by
  intro rho hbudget
  have hden : 0 < 2 * (eta + 2) := by linarith only [heta]
  have hrho : 0 < rho := lt_min (by norm_num)
    (lt_min (div_pos hw (by norm_num)) (div_pos (by positivity) hden))
  have hrho1 : rho ≤ 1 := min_le_left _ _
  have hrhow : rho ≤ w / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hsmall : 2 * (eta + 2) * rho ≤ delta * w ^ 2 := by
    have hb := (le_div_iff₀ hden).mp ((min_le_right 1 _).trans
      (min_le_right (w / 2) (delta * w ^ 2 / (2 * (eta + 2)))))
    linarith only [hb]
  have ha0 : 0 ≤ t / 2 * (1 / 2 : ℝ) ^ m := by positivity
  intro L q p r hq hpr hrL Φ h0 h1 _inst k A
  obtain ⟨e, E0, x, hO, hxunit, hx, he, hEcan, hE0, hE2, hresiduals⟩ :=
    exists_interval_physical_scaled_soft_residuals L q p r hq hpr hrL Φ h0 h1
  refine ⟨e, E0, x, ?_⟩
  intro H Hc
  refine ⟨hO, hxunit, hx, he, hEcan, hE0, hE2, ?_⟩
  intro eps hepslo hepshi Hsoft Hsc
  obtain ⟨Es, hS, hEscan, hsoftH, _hElowsoft, hEs0, hres⟩ :=
    hresiduals eps m t hepslo hepshi hm ht htm htau
  obtain ⟨hresA, hresB⟩ := hres eta heta.le hscale
  have hforwardBudget : 80 * Real.exp ((17 + eta) / 8 - t / 16) ≤ rho := by
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)).trans hbudget
    linarith only [ha0]
  have hdiff : Hc - Hsc = H - Hsoft := by dsimp only [Hc, Hsc]; abel
  have hA : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
      (Hc - Hsc)).domRestrict (Submodule.spectralSpanLE hO.eigenvectorBasis
        hO.eigenvalues (minEigenvalue hO + eta))‖ ≤ rho := by
    rw [hdiff, ← hEcan]
    exact hresA.trans hforwardBudget
  have hB : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
      (Hc - Hsc)).domRestrict (Submodule.spectralSpanLE hS.eigenvectorBasis
        hS.eigenvalues (minEigenvalue hS + eta))‖ ≤ rho := by
    rw [hdiff, ← hEscan]
    exact hresB.trans hbudget
  have hclose := Matrix.isCloseTo_spectralSpanLE_pair_of_residuals
    Hc Hsc hO hS eta rho w delta heta hrho hrho1 hw.le hrhow hdelta.le hsmall
    (by convert hA using 0) (by convert hB using 0)
  rw [← hEcan, ← hEscan] at hclose
  exact ⟨Es, hS, hEscan, hsoftH, sub_nonneg.mpr hEs0,
    (le_abs_self _).trans hclose.1, hclose.2⟩

/-- A uniform explicit order gives both directed physical spectral comparisons
relative to the actual original and soft ground energies. Regional minima and
the actual ground data are constructed; no gap, residual, rank or closeness is
assumed. Corrected scale-three-times-order auxiliary to ALVV,
arXiv:1602.08828v2, `lem:exp-approx`, lines 1195–1255. -/
theorem exists_interval_physical_scaled_soft_low_energy_closeness
    (eta w delta : ℝ) (heta : 0 < eta) (hw : 0 < w) (hdelta : 0 < delta) :
    let rho := min 1 (min (w / 2) (delta * w ^ 2 / (2 * (eta + 2))))
    ∃ m : ℕ, m = ⌈12 + (2 / 3 : ℝ) * eta + (16 / 3 : ℝ) * Real.log (80 / rho)⌉₊ ∧ 0 < m ∧
      ∀ (L q p r : ℕ) (hq : 0 < q) (_hpr : p ≤ r) (_hrL : r ≤ L)
        (Φ : ManyBody.BondInteraction L q),
        (∀ i, 0 ≤ Φ.term i) → (∀ i, Φ.term i ≤ 1) →
        let : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
        let k : Fin 6 → ℕ := ![0, p, r, r, r, L]
        let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
          ∑ i ∈ Finset.univ.filter
            (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
        ∃ (e : Fin 5 → ℝ) (E0 : ℝ) (x : (Fin L → Fin q) → ℂ),
          let H := Φ.hamiltonian
          let Hc := H - (((∑ j, e j) : ℝ) : ℂ) • 1
          ∃ hHc : Hc.IsHermitian,
            star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
            (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
            E0 = minEigenvalue hHc ∧ 0 ≤ E0 ∧ E0 ≤ 2 ∧
            ∀ eps : ℝ, e 1 - 10 ≤ eps → eps ≤ e 1 →
              let Hsoft := H - A 1 + (eps : ℂ) • 1 +
                cfc (Real.softTruncation (3 * (m : ℝ)) m) (A 1 - (eps : ℂ) • 1)
              let Hsc := Hsoft - (((∑ j, e j) : ℝ) : ℂ) • 1
              ∃ (Es : ℝ) (hHsc : Hsc.IsHermitian),
                Es = minEigenvalue hHsc ∧ Hsoft ≤ H ∧
                0 ≤ E0 - Es ∧ E0 - Es ≤ rho ∧
                Submodule.IsCloseTo delta
                  (Submodule.spectralSpanLE hHsc.eigenvectorBasis hHsc.eigenvalues
                    (Es + eta + w))
                  (Submodule.spectralSpanLE hHc.eigenvectorBasis hHc.eigenvalues
                    (E0 + eta)) ∧
                Submodule.IsCloseTo delta
                  (Submodule.spectralSpanLE hHc.eigenvectorBasis hHc.eigenvalues
                    (E0 + eta + w))
                  (Submodule.spectralSpanLE hHsc.eigenvectorBasis hHsc.eigenvalues
                    (Es + eta)) := by
  intro rho
  have hrho : 0 < rho := lt_min one_pos (lt_min (by positivity) (by positivity))
  obtain ⟨m, hmformula, hm, htau, _ha0, _ha4, hscale, hbudget⟩ :=
    Real.exists_softTruncation_scaled_order_of_residual_budget eta rho heta.le hrho
      (min_le_left _ _)
  exact ⟨m, hmformula, hm, exists_interval_soft_low_energy_closeness_of_scale eta w delta heta hw
    hdelta m (3 * (m : ℝ)) hm (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 4) (Nat.cast_nonneg m)) htau hscale
    hbudget⟩

end TNLean.MPS.AreaLaw

end

section

open ManyBody (interval)

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- Both actual residuals can be obtained with the same original regional
minima and the same original ground energy. The returned ground energies are
identified with the canonical minima of the actual centered matrices.
Supporting ALVV, arXiv:1602.08828v2, `lem:exp-approx`, lines 1195–1255. -/
theorem exists_interval_physical_soft_residuals
    (L q p r : ℕ) (hq : 0 < q) (hpr : p ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
    let k : Fin 6 → ℕ := ![0, p, r, r, r, L]
    let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
    ∃ (e : Fin 5 → ℝ) (E0 : ℝ) (x : (Fin L → Fin q) → ℂ),
      let H := Φ.hamiltonian
      let Hc := H - (((∑ j, e j) : ℝ) : ℂ) • 1
      ∃ hHc : Hc.IsHermitian,
        star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
        (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
        E0 = minEigenvalue hHc ∧ 0 ≤ E0 ∧ E0 ≤ 2 ∧
        ∀ (eps : ℝ) (m : ℕ), e 1 - 10 ≤ eps → eps ≤ e 1 → 0 < m →
          10 ≤ (m : ℝ) / 2 →
          let alpha := (m : ℝ) / 2 * (1 / 2 : ℝ) ^ m
          let Hsoft := H - A 1 + (eps : ℂ) • 1 +
            cfc (Real.softTruncation (m : ℝ) m) (A 1 - (eps : ℂ) • 1)
          let Hsc := Hsoft - (((∑ j, e j) : ℝ) : ℂ) • 1
          ∃ (Es : ℝ) (hHsc : Hsc.IsHermitian),
            Es = minEigenvalue hHsc ∧ Hsoft ≤ H ∧ -alpha ≤ Es ∧ Es ≤ E0 ∧
            ∀ eta : ℝ, 0 ≤ eta → 17 + eta + alpha ≤ (m : ℝ) / 2 →
              ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
                (H - Hsoft)).domRestrict (Submodule.spectralSpanLE hHc.eigenvectorBasis
                  hHc.eigenvalues (E0 + eta))‖ ≤
                    80 * Real.exp ((17 + eta) / 8 - (m : ℝ) / 16) ∧
              ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
                (H - Hsoft)).domRestrict (Submodule.spectralSpanLE hHsc.eigenvectorBasis
                  hHsc.eigenvalues (Es + eta))‖ ≤
                    80 * Real.exp ((17 + eta + alpha) / 8 - (m : ℝ) / 16) := by
  intro _inst k A
  obtain ⟨e, E0, x, hHc, hxunit, hx, he, hEcan, hE0, hE2, hres⟩ :=
    exists_interval_physical_scaled_soft_residuals L q p r hq hpr hrL Φ h0 h1
  refine ⟨e, E0, x, hHc, hxunit, hx, he, hEcan, hE0, hE2, ?_⟩
  intro eps m hepslo hepshi hm htau
  convert hres eps m (m : ℝ) hepslo hepshi hm (Nat.cast_pos.mpr hm)
    (le_mul_of_one_le_left (Nat.cast_nonneg m) (by norm_num)) htau using 0

end TNLean.MPS.AreaLaw

end

end PhysicalScaledSoftTruncationResidual

section PhysicalSoftTruncationCloseness

/-!
## Directed physical soft spectral comparisons at prescribed accuracy

One logarithmic order is chosen before all chain and Hamiltonian data. The
two residuals, with their common regional minima, control the displacement
of the actual ground energies and both enlarged spectral windows. Neither
a residual estimate nor a spectral comparison is supplied as a hypothesis.
-/

open ManyBody (interval)

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- A uniform explicit order gives both directed physical spectral comparisons
relative to the actual original and soft ground energies. Regional minima and
the actual ground data are constructed; no gap, residual, rank or closeness is
assumed. Corrected equal-order-and-scale auxiliary to ALVV,
arXiv:1602.08828v2, `lem:exp-approx`, lines 1195–1255. -/
theorem exists_interval_physical_soft_low_energy_closeness
    (eta w delta : ℝ) (heta : 0 < eta) (hw : 0 < w) (hdelta : 0 < delta) :
    let rho := min 1 (min (w / 2) (delta * w ^ 2 / (2 * (eta + 2))))
    ∃ m : ℕ, m = ⌈35 + 2 * eta + 16 * Real.log (80 / rho)⌉₊ ∧ 0 < m ∧
      ∀ (L q p r : ℕ) (hq : 0 < q) (_hpr : p ≤ r) (_hrL : r ≤ L)
        (Φ : ManyBody.BondInteraction L q),
        (∀ i, 0 ≤ Φ.term i) → (∀ i, Φ.term i ≤ 1) →
        let : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
        let k : Fin 6 → ℕ := ![0, p, r, r, r, L]
        let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
          ∑ i ∈ Finset.univ.filter
            (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
        ∃ (e : Fin 5 → ℝ) (E0 : ℝ) (x : (Fin L → Fin q) → ℂ),
          let H := Φ.hamiltonian
          let Hc := H - (((∑ j, e j) : ℝ) : ℂ) • 1
          ∃ hHc : Hc.IsHermitian,
            star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
            (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
            E0 = minEigenvalue hHc ∧ 0 ≤ E0 ∧ E0 ≤ 2 ∧
            ∀ eps : ℝ, e 1 - 10 ≤ eps → eps ≤ e 1 →
              let Hsoft := H - A 1 + (eps : ℂ) • 1 +
                cfc (Real.softTruncation (m : ℝ) m) (A 1 - (eps : ℂ) • 1)
              let Hsc := Hsoft - (((∑ j, e j) : ℝ) : ℂ) • 1
              ∃ (Es : ℝ) (hHsc : Hsc.IsHermitian),
                Es = minEigenvalue hHsc ∧ Hsoft ≤ H ∧
                0 ≤ E0 - Es ∧ E0 - Es ≤ rho ∧
                Submodule.IsCloseTo delta
                  (Submodule.spectralSpanLE hHsc.eigenvectorBasis hHsc.eigenvalues
                    (Es + eta + w))
                  (Submodule.spectralSpanLE hHc.eigenvectorBasis hHc.eigenvalues
                    (E0 + eta)) ∧
                Submodule.IsCloseTo delta
                  (Submodule.spectralSpanLE hHc.eigenvectorBasis hHc.eigenvalues
                    (E0 + eta + w))
                  (Submodule.spectralSpanLE hHsc.eigenvectorBasis hHsc.eigenvalues
                    (Es + eta)) := by
  intro rho
  have hrho : 0 < rho := lt_min one_pos (lt_min (by positivity) (by positivity))
  obtain ⟨m, hmformula, hm, htau, _ha0, _ha4, hscale, hbudget⟩ :=
    Real.exists_softTruncation_order_of_residual_budget eta rho heta.le hrho (min_le_left _ _)
  exact ⟨m, hmformula, hm, exists_interval_soft_low_energy_closeness_of_scale eta w delta heta hw
    hdelta m m hm (Nat.cast_pos.mpr hm)
    (le_mul_of_one_le_left (Nat.cast_nonneg m) (by norm_num)) htau hscale hbudget⟩

end TNLean.MPS.AreaLaw

end PhysicalSoftTruncationCloseness

end PhysicalScaledSoftTruncationResidualSection

section PhysicalSoftTruncationResidual

/-!
## The physical soft-truncation residual on the original spectral window

The actual regional exponential moment controls the defining soft-truncation
operator on the whole original low-energy window. The scalar remainder is
factored through an exponential of the same regional operator. No moment or
residual estimate is assumed in the physical theorem.
-/

open ManyBody (interval)

open Matrix
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- The actual soft-truncated Hamiltonian has an exponentially small residual
on the actual original low-energy window. Regional minima and original ground
data are constructed before the approximate energy, bandwidth and order. No
moment or residual bound is supplied. ALVV, arXiv:1602.08828v2,
`def:soft-trunc` and `lem:exp-approx`, lines 1175–1255; this is the corrected
equal-order-and-scale residual, rather than the reverse spectral comparison. -/
theorem exists_interval_physical_soft_truncation_residual
    (L q p r : ℕ) (hq : 0 < q) (hpr : p ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let k : Fin 6 → ℕ := ![0, p, r, r, r, L]
    let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
    ∃ (e : Fin 5 → ℝ) (E0 : ℝ) (x z : (Fin L → Fin q) → ℂ),
      let H := Φ.hamiltonian
      let Hc := H - (((∑ j, e j) : ℝ) : ℂ) • 1
      ∃ hHc : Hc.IsHermitian,
        star x ⬝ᵥ x = 1 ∧
        (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
        (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
        star z ⬝ᵥ z = 1 ∧ Hc *ᵥ z = (E0 : ℂ) • z ∧
        (Hc - (E0 : ℂ) • 1).PosSemidef ∧ 0 ≤ E0 ∧ E0 ≤ 2 ∧
        ∀ (eps eta : ℝ) (m : ℕ), e 1 - 10 ≤ eps → eps ≤ e 1 → 0 ≤ eta → 0 < m →
          let G := Submodule.spectralSpanLE hHc.eigenvectorBasis hHc.eigenvalues (E0 + eta)
          let Hsoft := H - A 1 + (eps : ℂ) • 1 +
            cfc (Real.softTruncation (m : ℝ) m) (A 1 - (eps : ℂ) • 1)
          Hsoft.IsHermitian ∧ Hsoft ≤ H ∧
            ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
              (H - Hsoft)).domRestrict G‖ ≤
              80 * Real.exp ((17 + eta) / 8 - (m : ℝ) / 16) := by
  intro k A
  obtain ⟨e, E0, x, z, hHc, hxunit, hx, he, hzunit, hz, hElow, hE0, hE2, hres⟩ :=
    exists_interval_physical_scaled_soft_truncation_residual L q p r hq hpr hrL Φ h0 h1
  refine ⟨e, E0, x, z, hHc, hxunit, hx, he, hzunit, hz, hElow, hE0, hE2, ?_⟩
  intro eps eta m hepslo hepshi heta hm
  exact hres eps eta m (m : ℝ) hepslo hepshi heta hm (Nat.cast_pos.mpr hm)
    (le_mul_of_one_le_left (Nat.cast_nonneg m) (by norm_num))

end TNLean.MPS.AreaLaw

end PhysicalSoftTruncationResidual

section PhysicalSoftTruncationReverse

/-!
## The physical soft-truncation residual on the soft spectral window

The actual soft Hamiltonian is compared with a hard truncation only in matrix
order. The resulting high-projection coercivity controls an exponential moment
on its own low-energy space. The scalar remainder then bounds the difference
from the original Hamiltonian on that same space.
-/

open ManyBody (interval)

open Matrix
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- The actual soft Hamiltonian has an attained ground energy and an
exponentially small residual on its own low-energy window. Original regional
minima are chosen before the approximate regional energy and order; the soft
ground data are chosen before the bandwidth. No moment, residual, gap or
ground-space-rank hypothesis is supplied. Corrected auxiliary to ALVV,
arXiv:1602.08828v2, `def:soft-trunc` and `lem:exp-approx`, lines 1178–1255. -/
theorem exists_interval_physical_soft_reverse_residual
    (L q p r : ℕ) (hq : 0 < q) (hpr : p ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let k : Fin 6 → ℕ := ![0, p, r, r, r, L]
    let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
    ∃ (e : Fin 5 → ℝ) (E0 : ℝ) (x z : (Fin L → Fin q) → ℂ),
      let H := Φ.hamiltonian
      let Hc := H - (((∑ j, e j) : ℝ) : ℂ) • 1
      ∃ _hHc : Hc.IsHermitian,
        star x ⬝ᵥ x = 1 ∧
        (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
        (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
        star z ⬝ᵥ z = 1 ∧ Hc *ᵥ z = (E0 : ℂ) • z ∧
        (Hc - (E0 : ℂ) • 1).PosSemidef ∧ 0 ≤ E0 ∧ E0 ≤ 2 ∧
        ∀ (eps : ℝ) (m : ℕ), e 1 - 10 ≤ eps → eps ≤ e 1 → 0 < m →
          10 ≤ (m : ℝ) / 2 →
          let alpha := (m : ℝ) / 2 * (1 / 2 : ℝ) ^ m
          let Hsoft := H - A 1 + (eps : ℂ) • 1 +
            cfc (Real.softTruncation (m : ℝ) m) (A 1 - (eps : ℂ) • 1)
          let Hsc := Hsoft - (((∑ j, e j) : ℝ) : ℂ) • 1
          ∃ (Es : ℝ) (zs : (Fin L → Fin q) → ℂ) (hHsc : Hsc.IsHermitian),
            Hsoft ≤ H ∧ star zs ⬝ᵥ zs = 1 ∧ Hsc *ᵥ zs = (Es : ℂ) • zs ∧
            (Hsc - (Es : ℂ) • 1).PosSemidef ∧ -alpha ≤ Es ∧ Es ≤ E0 ∧
            ∀ eta : ℝ, 0 ≤ eta → 17 + eta + alpha ≤ (m : ℝ) / 2 →
              let G := Submodule.spectralSpanLE hHsc.eigenvectorBasis
                hHsc.eigenvalues (Es + eta)
              ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
                (H - Hsoft)).domRestrict G‖ ≤
                  80 * Real.exp ((17 + eta + alpha) / 8 - (m : ℝ) / 16) := by
  intro k A
  obtain ⟨e, E0, x, z, hHc, hxunit, hx, he, hzunit, hz, hElow, hE0, hE2, hres⟩ :=
    exists_interval_physical_scaled_soft_reverse_residual L q p r hq hpr hrL Φ h0 h1
  refine ⟨e, E0, x, z, hHc, hxunit, hx, he, hzunit, hz, hElow, hE0, hE2, ?_⟩
  intro eps m hepslo hepshi hm htau
  convert hres eps m (m : ℝ) hepslo hepshi hm (Nat.cast_pos.mpr hm)
    (le_mul_of_one_le_left (Nat.cast_nonneg m) (by norm_num)) htau using 0

end TNLean.MPS.AreaLaw

end PhysicalSoftTruncationReverse
