/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Real.SoftTruncation
public import QICLean.ManyBody.Hamiltonian.Models
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalIntervalTransport
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import QICLean.ManyBody.Hamiltonian.Chain.ConsecutiveRegions
import TNLean.Algebra.MinEigenvalueOrder
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.SoftTruncationMPOAccuracy
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.UniformSoftMiddleMPO
import TNLean.MPS.Tensor.OpenMPS.OpenMPSProduct
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Regional energies from a rough two-sided estimate

ALVV, arXiv:1602.08828v2, Theorems `t:aisefficient` and `t:aisgaplessefficient`
(lines 1360–1457), take as input an estimate `ε'` of the least energy `ε_M` of the restriction
`H_M` of the Hamiltonian to an interval `M`, accurate only up to `|ε' - ε_M| ≤ 10`, and return a
matrix product operator whose least energy determines `ε_M` up to an error below `1 / 2`.

The mechanism is that soft truncation is increasing and almost the identity near zero. With
`p = ε' - 10`, the number `x = ε_M - p` lies in `[0, 20]`, the operator `H_M - p` is
nonnegative, and `h_{4,t}(H_M - p)` has least eigenvalue `h_{4,t}(x)`, within
`(t / 4) (x / t)⁴ < 1 / 4` of `x` once `t ≥ 60`. Its norm is at most `t (1 + log 4)`, whatever
the length of `M`.

The norm bound concerns the operator centred at `p`; no such bound holds for an operator whose
least energy approximates the uncentred `ε_M`
(`TNLean.MPS.AreaLaw.ALVV.regionalEnergyChain_norm_gt`); see
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`.

## Main definitions

* `TNLean.MPS.AreaLaw.ALVV.regionalHamiltonian`: the restriction `H_M` as a matrix on the
  sites of `M`.
* `TNLean.MPS.AreaLaw.ALVV.IsRegionalEnergyOperator`: the approximations of
  `h_{4,60}(H_M - (ε' - 10))`.

## Main results

* `Matrix.IsHermitian.softTruncation_minEigenvalue`: the energy and norm of any approximation of
  `h_{4,t}(A - p)`.
* `TNLean.MPS.AreaLaw.ALVV.exists_centered_regional_energy_mpo`: the matrix product operator.
-/

@[expose] public section

open ManyBody (interval)
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- Let `p ≤ λ₁(A) ≤ p + 20` and `t ≥ 60`. Every Hermitian matrix within `ξ` of the soft
truncation `h_{4,t}(A - p)` has least eigenvalue within `1 / 4 + ξ` of `λ₁(A) - p` and norm at
most `t (1 + log 4) + ξ`. Auxiliary to ALVV, arXiv:1602.08828v2, Theorems `t:aisefficient` and
`t:aisgaplessefficient`, lines 1360–1457. -/
theorem Matrix.IsHermitian.softTruncation_minEigenvalue
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {A Z : Matrix n n ℂ}
    (hA : A.IsHermitian) (hZ : Z.IsHermitian) {p t xi : ℝ} (hp0 : p ≤ minEigenvalue hA)
    (hp1 : minEigenvalue hA ≤ p + 20) (ht : 60 ≤ t)
    (hxi : ‖cfc (Real.softTruncation t 4) (A - (p : ℂ) • 1) - Z‖ ≤ xi) :
    |minEigenvalue hZ - (minEigenvalue hA - p)| < 1 / 4 + xi ∧
      ‖Z‖ ≤ t * (1 + Real.log 4) + xi := by
  have ht0 : 0 < t := by linarith only [ht]
  have hB : (A - (p : ℂ) • 1).IsHermitian :=
    hA.sub (isHermitian_one.smul (by simp [isSelfAdjoint_iff]))
  have hBmin : minEigenvalue hB = minEigenvalue hA - p := hA.minEigenvalue_sub_smul_one hB
  have hP : (cfc (Real.softTruncation t 4) (A - (p : ℂ) • 1)).IsHermitian :=
    IsSelfAdjoint.cfc.isHermitian
  set x := minEigenvalue hA - p with hx
  have hx0 : 0 ≤ x := by linarith only [hx, hp0]
  have hx20 : x ≤ 20 := by linarith only [hx, hp1]
  have hPmin : minEigenvalue hP = Real.softTruncation t 4 x := by
    rw [hB.minEigenvalue_cfc ((Real.monotoneOn_softTruncation t 4 ht0).mono
      (Set.Ici_subset_Ici.mpr (hBmin ▸ hx0))) hP, hBmin]
  obtain ⟨_, hle, hrem, _⟩ := Real.softTruncation_bounds t 4 x ht0 (by norm_num) hx0
  have hquart : (t / ((4 : ℕ) : ℝ)) * (x / t) ^ 4 < 1 / 4 := by
    have hpow : x ^ 4 ≤ 20 ^ 4 := pow_le_pow_left₀ hx0 hx20 4
    have ht3 : (60 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht 3
    have heq : (t / ((4 : ℕ) : ℝ)) * (x / t) ^ 4 = x ^ 4 / (4 * t ^ 3) := by
      push_cast; field_simp
    rw [heq, div_lt_iff₀ (by positivity)]
    linarith only [hpow, ht3]
  have hdiff := (hZ.abs_minEigenvalue_sub_le hP).trans ((norm_sub_rev _ _).trans_le hxi)
  rw [hPmin, abs_le] at hdiff
  refine ⟨by rw [abs_lt]; constructor <;> linarith only [hdiff.1, hdiff.2, hle, hrem, hquart], ?_⟩
  have hPnorm : ‖cfc (Real.softTruncation t 4) (A - (p : ℂ) • 1)‖ ≤ t * (1 + Real.log 4) := by
    have hcap : 0 ≤ t * (1 + Real.log 4) :=
      mul_nonneg ht0.le (add_nonneg zero_le_one (Real.log_nonneg (by norm_num)))
    refine norm_cfc_le hcap fun y hy ↦ ?_
    obtain ⟨i, rfl⟩ := hB.spectrum_real_eq_range_eigenvalues ▸ hy
    obtain ⟨h0, _, _, h1⟩ := Real.softTruncation_bounds t 4 (hB.eigenvalues i) ht0 (by norm_num)
      (hx0.trans (hBmin ▸ minEigenvalue_le hB i))
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact_mod_cast h1
  calc ‖Z‖ = ‖cfc (Real.softTruncation t 4) (A - (p : ℂ) • 1) -
        (cfc (Real.softTruncation t 4) (A - (p : ℂ) • 1) - Z)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hPnorm hxi)

namespace TNLean.MPS.AreaLaw.ALVV

section Regional

variable {L q l r : ℕ}

/-- The increasing inclusion of the `r - l` sites of the interval `[l, r)` into the chain. -/
def intervalSites (hlr : l ≤ r) (hrL : r ≤ L) : Fin (r - l) ↪ Fin L :=
  (intervalShiftOrderIso hlr hrL).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)

private theorem univ_map_intervalSites (hlr : l ≤ r) (hrL : r ≤ L) :
    Finset.univ.map (intervalSites hlr hrL) = interval L l r := by
  rw [intervalSites, ← Finset.map_map, Finset.map_univ_equiv, Finset.univ_eq_attach,
    Finset.attach_map_val]

/-- The sum of the bond terms internal to an interval comes from a matrix on its sites. -/
theorem exists_regionalHamiltonian (hlr : l ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q) :
    ∃ K : Matrix (Fin (r - l) → Fin q) (Fin (r - l) → Fin q) ℂ,
      Φ.partialHamiltonian (Finset.univ.filter
        (fun i : Fin (L - 1) ↦ l ≤ i.val ∧ i.val + 1 < r)) =
      ManyBody.placeAlong (X := fun _ ↦ Fin q) (intervalSites hlr hrL) K :=
  ManyBody.exists_eq_placeAlong_of_mem_supportedOperators (X := fun _ ↦ Fin q)
    (intervalSites hlr hrL) (univ_map_intervalSites hlr hrL ▸
      ManyBody.BondInteraction.isSupportedOn_sum_internal_bonds L q l r Φ)

/-- The restriction `H_M` of a nearest-neighbour Hamiltonian to the interval `M = [l, r)`: the
matrix on the sites of `M` whose extension by the identity is the sum of the bond terms internal
to `M`. ALVV, arXiv:1602.08828v2, Section `sec:agsp-const-eff`, lines 1360–1457. -/
noncomputable def regionalHamiltonian (hlr : l ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q) :
    Matrix (Fin (r - l) → Fin q) (Fin (r - l) → Fin q) ℂ :=
  (exists_regionalHamiltonian hlr hrL Φ).choose

/-- The restriction to an interval, extended by the identity, is the sum of the internal bond
terms. -/
theorem placeAlong_regionalHamiltonian (hlr : l ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q) :
    ManyBody.placeAlong (X := fun _ ↦ Fin q) (intervalSites hlr hrL)
        (regionalHamiltonian hlr hrL Φ) =
      Φ.partialHamiltonian (Finset.univ.filter
        (fun i : Fin (L - 1) ↦ l ≤ i.val ∧ i.val + 1 < r)) :=
  (exists_regionalHamiltonian hlr hrL Φ).choose_spec.symm

/-- The restriction of a sum of nonnegative bond terms is nonnegative. -/
theorem posSemidef_regionalHamiltonian [NeZero q] (hlr : l ≤ r) (hrL : r ≤ L)
    {Φ : ManyBody.BondInteraction L q} (h0 : ∀ i, 0 ≤ Φ.term i) :
    (regionalHamiltonian hlr hrL Φ).PosSemidef := by
  rw [← ManyBody.posSemidef_placeAlong_iff (X := fun _ ↦ Fin q) (intervalSites hlr hrL),
    placeAlong_regionalHamiltonian, ← Matrix.nonneg_iff_posSemidef]
  exact Finset.sum_nonneg fun i _ ↦ h0 i

end Regional

/-- Extending a Hermitian matrix by the identity on further sites preserves its least
eigenvalue. -/
theorem minEigenvalue_placeAlong {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {q : ℕ} [Nonempty (V → Fin q)] [Nonempty (W → Fin q)] [Nonempty (Fin q)]
    (w : W ↪ V) {K : Matrix (W → Fin q) (W → Fin q) ℂ} (hK : K.IsHermitian)
    (hw : (ManyBody.placeAlong (X := fun _ ↦ Fin q) w K).IsHermitian) :
    minEigenvalue hw = minEigenvalue hK := by
  refine eq_of_forall_le_iff fun c ↦ ?_
  rw [← hw.smul_one_le_iff_le_minEigenvalue, ← hK.smul_one_le_iff_le_minEigenvalue,
    ← ManyBody.placeAlong_le_placeAlong_iff (X := fun _ ↦ Fin q) w, ManyBody.placeAlong_smul,
    ManyBody.placeAlong_one]

/-- At the fixed scale `t = 60` and accuracy `ξ = 1 / 8` the logarithmic cluster bond is at most
`q ^ (30 log(L + 2) + 160)`. Numerical auxiliary to ALVV, arXiv:1602.08828v2, Theorems
`t:aisefficient` and `t:aisgaplessefficient`, lines 1360–1457. -/
private theorem log_regional_energy_bond_le {L q : ℕ} (hq : 2 ≤ q) :
    let order := max 1 ⌈(Real.log (max 1 (((L - 1 : ℕ) : ℝ) ^ 2)) -
      Real.log (Real.log (1 + (1 / 8 : ℝ) / (60 * (2 : ℝ) ^ (4 + 1))))) /
        (-Real.log (2 * (Real.exp (1 / 3 : ℝ) - 1)))⌉₊
    Real.log ((((order ^ 2 * q ^ order) * 2) * (4 + 1) : ℕ) : ℝ) ≤
      (30 * Real.log ((L : ℝ) + 2) + 160) * Real.log q := by
  intro order
  have hbase := neg_log_clusterBase_ge
  have hLL : 0 ≤ Real.log ((L : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) L])
  have hsq : Real.log (max 1 (((L - 1 : ℕ) : ℝ) ^ 2)) ≤ 2 * Real.log ((L : ℝ) + 2) := by
    have h : max 1 (((L - 1 : ℕ) : ℝ) ^ 2) ≤ ((L : ℝ) + 2) ^ 2 := by
      have hL : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
      refine max_le (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) L])) ?_
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [hL]) 2
    simpa [Real.log_pow] using Real.log_le_log (by positivity) h
  have hinner : -10 ≤ Real.log (Real.log (1 + (1 / 8 : ℝ) / (60 * (2 : ℝ) ^ (4 + 1)))) := by
    have h1 : (1 / 15361 : ℝ) ≤ Real.log (1 + (1 / 8 : ℝ) / (60 * (2 : ℝ) ^ (4 + 1))) := by
      have h := Real.one_sub_inv_le_log_of_pos
        (by norm_num : (0 : ℝ) < 1 + (1 / 8 : ℝ) / (60 * (2 : ℝ) ^ (4 + 1)))
      exact (by norm_num : (1 / 15361 : ℝ) ≤ _).trans h
    refine le_trans ?_ (Real.log_le_log (by norm_num) h1)
    rw [Real.le_log_iff_exp_le (by norm_num), Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    calc (15361 : ℝ) ≤ 2.7 ^ 10 := by norm_num
      _ ≤ Real.exp 1 ^ 10 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 10
      _ = Real.exp 10 := by rw [← Real.exp_natCast_mul]; norm_num
  have horder : (order : ℝ) ≤ 10 * Real.log ((L : ℝ) + 2) + 51 := by
    have hnum : (Real.log (max 1 (((L - 1 : ℕ) : ℝ) ^ 2)) -
        Real.log (Real.log (1 + (1 / 8 : ℝ) / (60 * (2 : ℝ) ^ (4 + 1))))) /
        (-Real.log (2 * (Real.exp (1 / 3 : ℝ) - 1))) ≤ 10 * Real.log ((L : ℝ) + 2) + 50 := by
      rw [div_le_iff₀ (by linarith only [hbase])]
      calc _ ≤ (10 * Real.log ((L : ℝ) + 2) + 50) * (1 / 5) := by linarith only [hsq, hinner]
        _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by linarith only [hLL])
    dsimp only [order]
    rw [Nat.cast_max, Nat.cast_one]
    refine max_le (by linarith only [hLL]) ?_
    have h1 : ((⌈(Real.log (max 1 (((L - 1 : ℕ) : ℝ) ^ 2)) -
        Real.log (Real.log (1 + (1 / 8 : ℝ) / (60 * (2 : ℝ) ^ (4 + 1))))) /
        (-Real.log (2 * (Real.exp (1 / 3 : ℝ) - 1)))⌉₊ : ℕ) : ℝ) ≤
        (⌈10 * Real.log ((L : ℝ) + 2) + 50⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_mono hnum
    linarith only [h1, Nat.ceil_lt_add_one
      (by linarith only [hLL] : 0 ≤ 10 * Real.log ((L : ℝ) + 2) + 50)]
  have hbond : ((order ^ 2 * q ^ order) * 2) * (4 + 1) ≤ q ^ (3 * order + 4) := by
    have h2 : order ≤ q ^ order := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hq _)
    calc ((order ^ 2 * q ^ order) * 2) * (4 + 1)
        ≤ (((q ^ order) ^ 2 * q ^ order) * 2) * (4 + 1) := by gcongr
      _ = (q ^ order) ^ 3 * 10 := by ring
      _ ≤ (q ^ order) ^ 3 * q ^ 4 := Nat.mul_le_mul_left _
          ((by norm_num : 10 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hq 4))
      _ = q ^ (3 * order + 4) := by ring
  have hpos : 0 < ((order ^ 2 * q ^ order) * 2) * (4 + 1) := by
    have : 0 < order := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  calc Real.log ((((order ^ 2 * q ^ order) * 2) * (4 + 1) : ℕ) : ℝ)
      ≤ Real.log ((q ^ (3 * order + 4) : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hbond)
    _ = (3 * order + 4) * Real.log q := by push_cast; rw [Real.log_pow]; push_cast; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [horder])
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q)))

/-- A function of configurations over a one-letter alphabet is a matrix product vector of bond
dimension one. -/
private theorem isOpenMPS_one_of_subsingleton {n q : ℕ} [Subsingleton (Fin q)]
    (f : (Fin n → Fin q) → ℂ) : IsOpenMPS n q 1 f := by
  rcases isEmpty_or_nonempty (Fin n → Fin q) with h | ⟨⟨x⟩⟩
  · rw [show f = fun x ↦ ∏ v : Fin n, (fun _ _ ↦ (1 : ℂ)) v (x v) from
      funext fun x ↦ (h.false x).elim]
    exact isOpenMPS_prod fun _ _ ↦ 1
  · have h : f = f x • fun x ↦ ∏ v : Fin n, (fun _ _ ↦ (1 : ℂ)) v (x v) := by
      funext y; rw [Subsingleton.elim y x]; simp
    rw [h]
    exact (isOpenMPS_prod fun _ _ ↦ 1).smul _

/-- The operators `Z` on the sites of `M = [l, r)` from which the energy of `M` is read off, given
the estimate `ε'`: Hermitian matrices within `1 / 8` of the soft truncation
`h_{4,60}(H_M - (ε' - 10))`, both extended by the identity to the chain. ALVV,
arXiv:1602.08828v2, the operator `H̃_M` of Theorems `t:aisefficient` and `t:aisgaplessefficient`
(lines 1360–1457), centred at `ε' - 10`. -/
structure IsRegionalEnergyOperator {L q l r : ℕ} (hlr : l ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q) (epsHat : ℝ)
    (Z : Matrix (Fin (r - l) → Fin q) (Fin (r - l) → Fin q) ℂ) : Prop where
  /-- The operator is Hermitian. -/
  isHermitian : Z.IsHermitian
  /-- The operator approximates the soft truncation. -/
  norm_sub_le : ‖cfc (Real.softTruncation 60 4)
      (ManyBody.placeAlong (X := fun _ ↦ Fin q) (intervalSites hlr hrL)
        (regionalHamiltonian hlr hrL Φ) - ((epsHat - 10 : ℝ) : ℂ) • 1) -
    ManyBody.placeAlong (X := fun _ ↦ Fin q) (intervalSites hlr hrL) Z‖ ≤ 1 / 8

/-- For every estimate accurate to `10`, an operator reading off the regional energy has norm at
most `144` and determines the energy within `1 / 2`. ALVV, arXiv:1602.08828v2, Theorems
`t:aisefficient` and `t:aisgaplessefficient`, lines 1360–1457. -/
theorem IsRegionalEnergyOperator.norm_le_and_energy {L q l r : ℕ} [NeZero q] {hlr : l ≤ r}
    {hrL : r ≤ L} {Φ : ManyBody.BondInteraction L q} (h0 : ∀ i, 0 ≤ Φ.term i) {epsHat : ℝ}
    {Z : Matrix (Fin (r - l) → Fin q) (Fin (r - l) → Fin q) ℂ}
    (hZ : IsRegionalEnergyOperator hlr hrL Φ epsHat Z)
    (hest : |minEigenvalue (posSemidef_regionalHamiltonian hlr hrL h0).isHermitian - epsHat|
      ≤ 10) :
    ‖Z‖ ≤ 144 ∧ |minEigenvalue (posSemidef_regionalHamiltonian hlr hrL h0).isHermitian -
      (epsHat - 10 + minEigenvalue hZ.isHermitian)| < 1 / 2 := by
  have hHM := (posSemidef_regionalHamiltonian hlr hrL h0).isHermitian
  have hA := ManyBody.isHermitian_placeAlong (X := fun _ ↦ Fin q) (intervalSites hlr hrL) hHM
  have hZphys := ManyBody.isHermitian_placeAlong (X := fun _ ↦ Fin q) (intervalSites hlr hrL)
    hZ.isHermitian
  have hAmin := minEigenvalue_placeAlong (intervalSites hlr hrL) hHM hA
  rw [abs_le] at hest
  have hlog4 : Real.log 4 < 1.39 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith only [Real.log_two_lt_d9]
  obtain ⟨henergy, hnorm⟩ := hA.softTruncation_minEigenvalue hZphys (p := epsHat - 10) (t := 60)
    (by rw [hAmin]; linarith only [hest.1]) (by rw [hAmin]; linarith only [hest.2]) le_rfl
    hZ.norm_sub_le
  rw [minEigenvalue_placeAlong _ hZ.isHermitian hZphys, hAmin] at henergy
  rw [ManyBody.norm_placeAlong] at hnorm
  refine ⟨hnorm.trans (by linarith only [hlog4]), ?_⟩
  rw [abs_lt] at henergy ⊢
  constructor <;> linarith only [henergy.1, henergy.2]

/-- For every estimate accurate to `10`, the operator reading off the regional energy can be taken
to be a matrix product operator of bond dimension at most `q ^ (30 log(L + 2) + 160)`. ALVV,
arXiv:1602.08828v2, Theorems `t:aisefficient` and `t:aisgaplessefficient`, lines 1360–1457. -/
theorem exists_isRegionalEnergyOperator_mpo {L q l r : ℕ} [NeZero q] (hL : 0 < L)
    (hlr : l ≤ r) (hrL : r ≤ L) (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    ∃ B : ℕ, 1 ≤ B ∧ Real.log B ≤ (30 * Real.log ((L : ℝ) + 2) + 160) * Real.log q ∧
      ∀ epsHat : ℝ,
        |minEigenvalue (posSemidef_regionalHamiltonian hlr hrL h0).isHermitian - epsHat| ≤ 10 →
        ∃ Z : Matrix (Fin (r - l) → Fin q) (Fin (r - l) → Fin q) ℂ,
          IsRegionalEnergyOperator hlr hrL Φ epsHat Z ∧
          IsOpenMPS (r - l) (q * q) B (fun w ↦ Z
            (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
            (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) := by
  obtain ⟨N, rfl⟩ : ∃ N, L = N + 1 := ⟨L - 1, by omega⟩
  have hHM := (posSemidef_regionalHamiltonian hlr hrL h0).isHermitian
  let sites := intervalSites hlr hrL
  let A := Φ.partialHamiltonian (Finset.univ.filter
    (fun i : Fin N ↦ l ≤ i.val ∧ i.val + 1 < r))
  have hAeq : ManyBody.placeAlong (X := fun _ ↦ Fin q) sites (regionalHamiltonian hlr hrL Φ) = A :=
    placeAlong_regionalHamiltonian hlr hrL Φ
  have hA : A.IsHermitian := hAeq ▸ ManyBody.isHermitian_placeAlong (X := fun _ ↦ Fin q) sites hHM
  have hAmin : minEigenvalue hA = minEigenvalue hHM := by
    rw [← minEigenvalue_placeAlong sites hHM (hAeq ▸ hA)]
    congr 1
    exact hAeq.symm
  obtain ⟨Acore, C, hopen, hherm, happrox⟩ :=
    exists_uniform_native_soft_middle_mpo (m := 4) (Nat.pos_of_neZero q) hlr hrL (by norm_num)
      Φ h0 h1 (minEigenvalue hA) 60 (1 / 8) (hA.smul_one_le_iff_le_minEigenvalue.mpr le_rfl)
      (by norm_num) (by norm_num)
  beta_reduce at hopen hherm happrox
  let Z : ℝ → Matrix (Fin (r - l) → Fin q) (Fin (r - l) → Fin q) ℂ := fun epsHat ↦
    MPOTensor.traceChainOperator Acore (∑ a : Fin (4 + 1),
      (Real.exp ((epsHat - 10 - minEigenvalue hA) / 60) : ℂ) ^ a.val • C a)
  have hfinal (epsHat : ℝ) (hest : |minEigenvalue hHM - epsHat| ≤ 10) :
      IsRegionalEnergyOperator hlr hrL Φ epsHat (Z epsHat) := by
    rw [abs_le] at hest
    obtain ⟨-, -, -, herr⟩ := happrox (epsHat - 10) (by rw [hAmin]; linarith only [hest.1])
    have hplace (Z : Matrix (Fin (r - l) → Fin q) (Fin (r - l) → Fin q) ℂ) :
        ManyBody.place (X := fun _ ↦ Fin q) (interval (N + 1) l r)
          (ManyBody.placeAlong (X := fun _ ↦ Fin q)
            (intervalShiftOrderIso hlr hrL).toEquiv.toEmbedding Z) =
          ManyBody.placeAlong (X := fun _ ↦ Fin q) sites Z := by
      rw [← ManyBody.placeAlong_subtype, ManyBody.placeAlong_placeAlong]
      rfl
    rw [hplace] at herr
    exact ⟨(hherm _).1, by rw [hAeq]; exact herr⟩
  rcases Nat.lt_or_ge 1 q with hq | hq
  · refine ⟨_, ?_, log_regional_energy_bond_le (L := N + 1) hq, fun epsHat hest ↦
      ⟨Z epsHat, hfinal epsHat hest, hopen _⟩⟩
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · obtain rfl : q = 1 := le_antisymm hq (Nat.pos_of_neZero q)
    have : Subsingleton (Fin (1 * 1)) := inferInstanceAs (Subsingleton (Fin 1))
    exact ⟨1, le_rfl, by simp, fun epsHat hest ↦
      ⟨Z epsHat, hfinal epsHat hest, isOpenMPS_one_of_subsingleton _⟩⟩

/-- **The regional energy from an estimate accurate to `10`.** Let `H_M` be the restriction of a
nearest-neighbour Hamiltonian with `0 ≤ h_i ≤ 1` to an interval `M` of a chain of `L` sites, with
least energy `ε_M`. For every estimate `|ε_M - ε'| ≤ 10` there is a Hermitian matrix product
operator `Z` on the sites of `M`, within `1 / 8` of the soft truncation
`h_{4,60}(H_M - (ε' - 10))`, of norm at most `144` and bond dimension at most
`q ^ (30 log(L + 2) + 160)`, whose least eigenvalue satisfies
`|ε_M - (ε' - 10 + λ₁(Z))| < 1 / 2`. The approximation of `H_M` is part of the statement because a
multiple of the identity satisfies the norm, bond and energy bounds.

This is the correct form of the energy assertion of ALVV, arXiv:1602.08828v2, Theorems
`t:aisefficient` and `t:aisgaplessefficient`, lines 1360–1457: the bounded operator is centred
at `ε' - 10`, and its least energy is taken over all of `ℋ_M`; see
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`. -/
theorem exists_centered_regional_energy_mpo {L q l r : ℕ} [NeZero q] (hL : 0 < L)
    (hlr : l ≤ r) (hrL : r ≤ L) (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let hHM := (posSemidef_regionalHamiltonian hlr hrL h0).isHermitian
    ∃ B : ℕ, 1 ≤ B ∧ Real.log B ≤ (30 * Real.log ((L : ℝ) + 2) + 160) * Real.log q ∧
      ∀ epsHat : ℝ, |minEigenvalue hHM - epsHat| ≤ 10 →
        ∃ (Z : Matrix (Fin (r - l) → Fin q) (Fin (r - l) → Fin q) ℂ)
          (hZ : IsRegionalEnergyOperator hlr hrL Φ epsHat Z),
          IsOpenMPS (r - l) (q * q) B (fun w ↦ Z
            (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
            (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) ∧
          ‖Z‖ ≤ 144 ∧ |minEigenvalue hHM - (epsHat - 10 + minEigenvalue hZ.isHermitian)| <
            1 / 2 := by
  intro hHM
  obtain ⟨B, hB, hlogB, h⟩ := exists_isRegionalEnergyOperator_mpo hL hlr hrL Φ h0 h1
  refine ⟨B, hB, hlogB, fun epsHat hest ↦ ?_⟩
  obtain ⟨Z, hZ, hopen⟩ := h epsHat hest
  exact ⟨Z, hZ, hopen, hZ.norm_le_and_energy h0 hest⟩

end TNLean.MPS.AreaLaw.ALVV
