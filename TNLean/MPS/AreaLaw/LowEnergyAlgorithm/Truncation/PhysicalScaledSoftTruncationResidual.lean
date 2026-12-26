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
import TNLean.Algebra.MinEigenvalueOrder
import QICLean.Algebra.Combinatorics.FinSum
import QICLean.Spectral.Filter.SoftTruncationRemainder
import QICLean.Spectral.LowEnergy.ShiftedLowEnergyCoordinates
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
source's gap prescription. They concern one interval, take positive scale
`t ≤ 4 * m`, and keep the explicit reverse cutoff condition with the correction
`(t / 2) * (1 / 2) ^ m`. The two comparisons of spectral windows take `t = 3 * m`
and `t = m`, with positive bandwidth and enlargement. See
`docs/paper-gaps/alvv16_soft_truncation_energy_estimate.tex`.
-/

@[expose] public section

section PhysicalScaledSoftTruncationResidualSection

section PhysicalScaledSoftTruncationResidual

section

open ManyBody (interval)

open Matrix
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- Replacing a summand `A ≥ e` of `H` by its soft truncation above `eps ≤ e` lowers `H`, and an
exponential moment of `A - eps` on a subspace bounds the difference there.
ALVV, arXiv:1602.08828v2, `lem:exp-approx`, lines 1195–1255. -/
private theorem soft_replacement_residual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H A : Matrix ι ι ℂ) (e eps t : ℝ) (m : ℕ) (hA : (A - (e : ℂ) • 1).PosSemidef)
    (heps : eps ≤ e) (hm : 0 < m) (ht : 0 < t) (htm : t ≤ 4 * m) :
    let D := H - (H - A + (eps : ℂ) • 1 + cfc (Real.softTruncation t m) (A - (eps : ℂ) • 1))
    D.PosSemidef ∧ ∀ (G : Submodule ℂ (EuclideanSpace ℂ ι)) (c : ℝ),
      ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)
        (NormedSpace.exp ((1 / 8 : ℝ) • (A - (eps : ℂ) • 1)))).domRestrict G‖ ≤
          5 * Real.exp (c / 8) →
      ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) D).domRestrict G‖ ≤
        80 * Real.exp (c / 8 - t / 16) := by
  intro D
  let U := A - (eps : ℂ) • (1 : Matrix ι ι ℂ)
  have hU : U.PosSemidef := by
    have h := hA.add (PosSemidef.one.smul (sub_nonneg.mpr heps))
    rw [← Complex.coe_smul, Complex.ofReal_sub, sub_smul] at h
    convert h using 1
    dsimp only [U]
    abel
  have hD : D = U - cfc (Real.softTruncation t m) U := by
    dsimp only [D, U]
    abel
  refine hD ▸ ⟨Matrix.le_iff.mp (hU.softTruncation_hard_bounds t m ht hm).2, fun G c hG ↦ ?_⟩
  refine (Matrix.norm_softTruncation_remainder_domRestrict_le_exp_weight_of_scale_le
    U hU m hm t ht htm G).trans ((mul_le_mul_of_nonneg_left hG (by positivity)).trans_eq ?_)
  rw [mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  · norm_num
  · ring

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
  obtain ⟨hdpos, hbound⟩ :=
    soft_replacement_residual H (A 1) (e 1) eps t m (he 1) hepshi hm ht htm
  have hH : H.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  have hsoft : Hsoft.IsHermitian := by
    have h := hH.sub hdpos.isHermitian
    rwa [sub_sub_cancel] at h
  refine ⟨hsoft, Matrix.le_iff.mpr hdpos, hbound G (17 + eta) ?_⟩
  have h := hmoment eps eta hepslo hepshi heta
  simp only [Complex.coe_smul]
  convert h using 0

end TNLean.MPS.AreaLaw

end

section

open ManyBody (interval)

open Matrix
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open ManyBody.BondInteraction (five_region_original_bond_data
  pairwise_commute_sum_internal_consecutive_regions)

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
  let J : Finset (Fin (L - 1)) := Finset.univ.filter
    (fun i ↦ i.val + 1 ∈ ({p, r, r, r} : Finset ℕ))
  let Y : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := ∑ i ∈ J, Φ.term i
  obtain ⟨hk, -, -, hAcap, hY, -, -, hH⟩ :=
    five_region_original_bond_data L q p r r r hpr le_rfl le_rfl hrL Φ h0 h1
  have hJ2 : J.card ≤ 2 := by simpa [J] using Fin.card_filter_two_cut_crossing_le L p r
  obtain ⟨e, E0, x, z, hHc, hxunit, hx, he, hzunit, hz, hElow, hE0, hE2, hforward⟩ :=
    exists_interval_physical_scaled_soft_truncation_residual L q p r hq hpr hrL Φ h0 h1
  refine ⟨e, E0, x, ?_⟩
  intro H Hc
  have hEmin : E0 = minEigenvalue hHc := by
    simpa using (hHc.minEigenvalue_eq_add_of_centered_ground 0 E0 z hzunit
      (by simpa using hz) (by simpa using hElow)).symm
  refine ⟨hHc, hxunit, hx, he, hEmin, hE0, hE2, ?_⟩
  intro eps m t hepslo hepshi hm ht htm htau alpha Hsoft Hsc
  let F := (eps : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) +
    cfc (Real.softTruncation t m) (A 1 - (eps : ℂ) • 1)
  let Xs : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
    ∑ j, ((if j = 1 then F else A j) - (e j : ℂ) • 1)
  have hsplit : Xs + Y = Hsc := by
    dsimp only [Hsc, Hsoft]
    rw [show H = ∑ j, A j + Y from hH]
    simp only [Xs, F, Fin.sum_univ_five, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    push_cast
    simp only [add_smul]
    abel
  have hcoerce (u : ℝ) (hu : 0 ≤ u) (hut : u ≤ t / 2 - 10) :=
    Matrix.softTruncation_centered_coercivity A e 1 eps t u m
      (fun j ↦ (hAcap j).1.isHermitian) (fun j ↦ Matrix.le_iff.mpr (he j))
      hepslo hepshi ht hm hu hut
  have hXpos : (Xs + (alpha : ℂ) • 1).PosSemidef :=
    (hcoerce 0 le_rfl (by linarith only [htau])).1
  obtain ⟨hsoft, hsoftH, _hres⟩ := hforward eps 0 m t hepslo hepshi le_rfl hm ht htm
  have hHsc : Hsc.IsHermitian := hsoft.sub (isHermitian_one.smul (by simp [isSelfAdjoint_iff]))
  let Es := minEigenvalue hHsc
  have hElowsoft : -alpha ≤ Es := hHsc.smul_one_le_iff_le_minEigenvalue.mp <| by
    rw [← hsplit, Matrix.le_iff]
    convert hXpos.add hY using 1
    push_cast
    rw [neg_smul]
    abel
  have hEs0 : Es ≤ E0 := hEmin ▸ hHsc.minEigenvalue_mono hHc (sub_le_sub_right hsoftH _)
  refine ⟨Es, hHsc, rfl, hsoftH, hElowsoft, hEs0, ?_⟩
  intro eta heta hscale
  refine ⟨by convert (hforward eps eta m t hepslo hepshi heta hm ht htm).2.2 using 0, ?_⟩
  let G := Submodule.spectralSpanLE hHsc.eigenvectorBasis hHsc.eigenvalues (Es + eta)
  let C : ℝ := 2 * (J.card : ℝ)
  let u : ℝ := Es + alpha + eta + C + 1
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hJ2' : (J.card : ℝ) ≤ 2 := by exact_mod_cast hJ2
  have hC4 : 2 * (J.card : ℝ) ≤ 4 := by linarith only [hJ2']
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
  have hEigen (j) : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
      (Xs + (alpha : ℂ) • 1 + Y) (hHsc.eigenvectorBasis j) =
        ((hHsc.eigenvalues j + alpha : ℝ) : ℂ) • hHsc.eigenvectorBasis j := by
    rw [show Xs + (alpha : ℂ) • 1 + Y = Hsc + (alpha : ℂ) • 1 by rw [← hsplit]; abel,
      toEuclideanCLM_add_smul_one_apply, Complex.ofReal_add, add_smul]
    exact congrArg (· + _) (hHsc.toEuclideanCLM_eigenvectorBasis j)
  have hGeq : Submodule.spectralSpanLE hHsc.eigenvectorBasis
      (fun j ↦ hHsc.eigenvalues j + alpha) (Es + alpha + eta) = G := by
    rw [add_right_comm]
    simpa only [sub_neg_eq_add] using Submodule.spectralSpanLE_sub
      hHsc.eigenvectorBasis hHsc.eigenvalues (-alpha) (Es + eta)
  have hmoment := norm_regional_exp_low_of_barrier (Finset.univ.filter
      (fun i : Fin (L - 1) ↦ k 1 ≤ i.val ∧ i.val + 1 < k 2)) J Φ h0 h1
    (Xs + (alpha : ℂ) • 1) (e 1) (Es + alpha + eta) eps hcomm (hcoerce u hu0 hut).2
    hHsc.eigenvectorBasis _ hEigen
  rw [hGeq] at hmoment
  replace hmoment := hmoment.trans (mul_le_mul (by linarith only [hC4] : _ ≤ (5 : ℝ))
    (Real.exp_le_exp.mpr (by linarith only [hepslo, hu] : _ ≤ (17 + eta + alpha) / 8))
    (Real.exp_nonneg _) (by norm_num))
  refine (soft_replacement_residual H (A 1) (e 1) eps t m (he 1) hepshi hm ht htm).2 G _ ?_
  simp only [Complex.coe_smul]
  exact hmoment

end TNLean.MPS.AreaLaw

end

section

open ManyBody (interval)

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- The comparison of the spectral windows of an open chain with those of its soft truncation on
one interval, at order `m` and scale `t`, uniformly in the chain, the interval `[p, r)` and the
Hamiltonian. The regional energies `e` and the ground energy `E0` are attained; the soft truncation
is taken above any `eps` with `e 1 - 10 ≤ eps ≤ e 1`; its ground energy `Es` lies at most `rho`
below `E0`; and each window of width `eta` is `delta`-close to the other window of width `eta + w`.
ALVV, arXiv:1602.08828v2, `lem:exp-approx`, lines 1195–1255. -/
def SoftWindowComparison (eta w delta rho t : ℝ) (m : ℕ) : Prop :=
  ∀ (L q p r : ℕ) (hq : 0 < q), p ≤ r → r ≤ L → ∀ Φ : ManyBody.BondInteraction L q,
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
                (Es + eta))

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
  SoftWindowComparison eta w delta rho t m := by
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
      SoftWindowComparison eta w delta rho (3 * (m : ℝ)) m := by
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
      SoftWindowComparison eta w delta rho m m := by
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
