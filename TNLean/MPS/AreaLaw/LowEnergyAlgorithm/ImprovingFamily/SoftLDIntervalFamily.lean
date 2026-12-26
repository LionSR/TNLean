/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.RegionalImprovingMPOFamily
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeFamily
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeAsymptotics

/-!
# Low-density word families on every interval

The merge tree of ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1621–1643, begins with single
sites and applies a viability-improving family of operators at every interval of two or more
sites. This module states the property of the family used there, for an interval of any length,
and proves it in the two cases:

* on an interval of more than `4 ℓ` sites, for the soft-truncated Chebyshev family of
  `TNLean.MPS.AreaLaw.ALVV.IsSoftLDLongIntervalWordFamily`;
* on an interval of at most `4 ℓ` sites, for the matrix units, whose number is at most `Dc²`.

## Main definitions

* `TNLean.MPS.AreaLaw.ALVV.IsSoftLDIntervalWordFamily`: for every cutoff `0 ≤ η ≤ η_max`, words of
  every length improve viability between windows close to the spectral spaces below `ε₀ + η` and
  `ε₀ + η - 3 w`.
-/

@[expose] public section

open ManyBody (interval)
open Matrix TNLean.MPS.AreaLaw
open scoped MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

variable {L q p r n : ℕ}

/-- The operators `W i` on the interval `[p, r)` improve viability at every low-energy cutoff:
with `D = Dc²` the operator count of the soft-truncated construction, for every
`0 ≤ η ≤ η_max` there are subspaces `Tlo ≤ Thi`, with `H_{[ε₀, ε₀ + η]}` being `1 / 10000`-close
to `Thi` and `Tlo` being `1 / 10000`-close to `H_{[ε₀, ε₀ + η - 3 w]}`, and a `Δ ≥ 0` with
`D⁶ Δ < 10⁻⁵`, such that the products of any number `c` of the operators turn `δ`-viability for
`Thi`, `δ < 1`, into `Δᶜ / (1 - δ)²`-viability for `Tlo`. ALVV, arXiv:1602.08828v2, Theorem
`t:aisgapless`, lines 1027–1041, and Lemma `l:er`, lines 597–622. -/
def IsSoftLDIntervalWordFamily (hq : 2 ≤ q) (w etaMax : ℝ) (p r : ℕ)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (W : Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ) : Prop :=
  let ell := softLDTreeEll q w etaMax
  let D : ℕ := ((4 * ell ^ 2 + 1) * (q * ell ^ 2) ^ (36 * ell + 4 * (ell ^ 2 / ell))) ^ 2
  let Tm := Entropy.regionTensorCoordinates q (interval L p r)
  let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  let hRaw : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
    hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
  ∀ eta : ℝ, 0 ≤ eta → eta ≤ etaMax →
    ∃ (Thi Tlo : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (Delta : ℝ),
      0 ≤ Delta ∧ Tlo ≤ Thi ∧
      Submodule.IsCloseTo (1 / 10000) (G eta) Thi ∧
      Submodule.IsCloseTo (1 / 10000) Tlo (G (eta - 3 * w)) ∧
      (D : ℝ) ^ 6 * Delta < 1 / 100000 ∧
      ∀ (pow : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) (delta : ℝ),
        Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ interval L p r} → Fin q)) delta S
          (Thi.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
        Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ interval L p r} → Fin q))
          (Delta ^ pow / (1 - delta) ^ 2)
          (⨆ u : Fin pow → Fin n, S.map ((List.ofFn fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ)
            (n := interval L p r → Fin q) (W (u j))).prod : _ →ₗ[ℂ] _))
          (Tlo.map Tm.toLinearEquiv.toLinearMap)

/-- The soft-truncated Chebyshev family of a long interval improves viability at every cutoff.
ALVV, arXiv:1602.08828v2, Theorem `t:aisgaplessefficient`, lines 1424–1437. -/
theorem IsSoftLDLongIntervalWordFamily.isSoftLDIntervalWordFamily {hq : 2 ≤ q} {w etaMax : ℝ}
    {Φ : ManyBody.BondInteraction L q} {h0 : ∀ i, 0 ≤ Φ.term i}
    {W : Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ}
    (h : IsSoftLDLongIntervalWordFamily hq w etaMax p r Φ h0 W) :
    IsSoftLDIntervalWordFamily hq w etaMax p r Φ h0 W := by
  obtain ⟨_, _, _, _, e, _, _, _, _, _, _, _, hpc⟩ := h
  obtain ⟨_, _, _, _, _, heta⟩ := hpc e (fun _ _ ↦ by linarith only) (fun _ _ ↦ le_rfl)
  unfold IsSoftLDIntervalWordFamily
  intro ell D Tm _ hRaw G eta h1 h2
  obtain ⟨Thi, Tlo, Delta, hDelta, hle, hupper, hlower, htrade, himprove⟩ := heta eta h1 h2
  exact ⟨Thi, Tlo, Delta, hDelta, hle, hupper, hlower, htrade,
    fun pow S delta hS hdelta ↦ (himprove pow S delta hS hdelta).2⟩

/-- On an interval of at most `4 ℓ` sites, `Dc²` matrix units, padded by zero, improve viability
at every cutoff, and each is a matrix product operator of bond dimension one. ALVV,
arXiv:1602.08828v2, Theorem `t:aisgapless`, lines 1027–1041, for blocks shorter than the
truncation collars. -/
theorem exists_matrixUnit_softLDIntervalWordFamily (hq : 2 ≤ q) {w etaMax : ℝ} (hw : 0 < w)
    (hetaMax : 0 ≤ etaMax) (hpr : p ≤ r) (hrL : r ≤ L)
    (hlen : r - p ≤ 4 * softLDTreeEll q w etaMax)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) :
    let ell := softLDTreeEll q w etaMax
    let D : ℕ := ((4 * ell ^ 2 + 1) * (q * ell ^ 2) ^ (36 * ell + 4 * (ell ^ 2 / ell))) ^ 2
    ∃ W : Fin D → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ,
      (∀ i, IsOpenMPS (r - p) (q * q) 1 (intervalOperatorVector hpr hrL (W i))) ∧
      IsSoftLDIntervalWordFamily hq w etaMax p r Φ h0 W := by
  intro ell D
  obtain ⟨hell100, -⟩ := softLDTree_parameter_summary (L := L) hq hw hetaMax
  obtain ⟨W, hWB, hW⟩ := exists_matrixUnit_spanning_family hpr hrL
    (pow_two_mul_card_interval_le_softCount (q := q) (by omega) (by omega) hpr hrL hlen)
  refine ⟨W, hWB, ?_⟩
  unfold IsSoftLDIntervalWordFamily
  intro ell' D' Tm _ hRaw G eta _ _
  refine ⟨G eta, G eta, 0, le_rfl, le_rfl, Submodule.isCloseTo_of_le (by norm_num) le_rfl,
    Submodule.isCloseTo_of_le (by norm_num)
      (Submodule.spectralSpanLE_mono_cutoff _ _ (by linarith only [hw])), by norm_num,
    fun pow S delta hS hdelta ↦ isViable_iSup_map_words_of_spanning hW _ le_rfl pow S delta hS
      hdelta⟩

/-- Canonical cardinality bound `D = Dc²` of the fourth-order soft-truncated `Generate` MPO family
(`m = 4`, `t = 3 ℓ`, `k = ℓ²`). Supporting ALVV, arXiv:1602.08828v2, Theorem
`t:aisgaplessefficient`, lines 1424–1437. -/
noncomputable def softLDGenerateCount (q : ℕ) (w etaLD : ℝ) : ℕ :=
  let ell := softLDTreeEll q w etaLD
  let k := ell ^ 2
  ((4 * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))) ^ 2

/-- Canonical open-boundary MPO bond bound `(bond + 2)^k` of every member of the fourth-order
soft-truncated `Generate` MPO family (`m = 4`, `t = 3 ℓ`, `k = ℓ²`). Supporting ALVV,
arXiv:1602.08828v2, Theorem `t:aisgaplessefficient`, lines 1424–1437. -/
noncomputable def softLDGenerateMPOBond (L q : ℕ) (w etaLD : ℝ) : ℕ :=
  let g := min w 1
  let ell := softLDTreeEll q w etaLD
  let m : ℕ := 4
  let t := 3 * (ell : ℝ)
  let k := ell ^ 2
  let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
  let xiSoft := min 1 (g ^ 4 / (4000000 * (Msoft + 8)))
  let heatWeight := t * (2 : ℝ) ^ (m + 1)
  let clusterBase := 2 * (Real.exp (1 / 3 : ℝ) - 1)
  let order := max 1 ⌈(Real.log (max 1 (((L - 1 : ℕ) : ℝ) ^ 2)) -
    Real.log (Real.log (1 + xiSoft / heatWeight))) / (-Real.log clusterBase)⌉₊
  let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
  (bond + 2) ^ k

/-- **`Generate` on every interval.** For `q ≥ 2`, `w > 0` and `η_max ≥ 0`, every interval `[p, r)`
carries at most `softLDGenerateCount q w η_max` matrix product operators of bond dimension at most
`softLDGenerateMPOBond L q w η_max` that improve viability at every cutoff `0 ≤ η ≤ η_max`. Beyond
`4 ℓ` sites they are the fourth-order soft-truncated Chebyshev family, otherwise the matrix units.
ALVV, arXiv:1602.08828v2, Theorem `t:aisgaplessefficient`, lines 1424–1437, and Figure `fig:algo1`,
lines 1621–1643. -/
theorem exists_softLDGenerate_interval_family (hq : 2 ≤ q) {w etaMax : ℝ} (hw : 0 < w)
    (hetaMax : 0 ≤ etaMax) (hpr : p ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    ∃ (n : ℕ) (W : Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ),
      n ≤ softLDGenerateCount q w etaMax ∧
      (∀ i, IsOpenMPS (r - p) (q * q) (softLDGenerateMPOBond L q w etaMax)
        (intervalOperatorVector hpr hrL (W i))) ∧
      IsSoftLDIntervalWordFamily hq w etaMax p r Φ h0 W ∧
      (4 * softLDTreeEll q w etaMax < r - p →
        IsSoftLDLongIntervalWordFamily hq w etaMax p r Φ h0 W) := by
  rcases Nat.lt_or_ge (4 * softLDTreeEll q w etaMax) (r - p) with hlong | hshort
  · obtain ⟨-, -, -, -, -, -, -, n, W, hn, hWB, hW⟩ :=
      exists_long_interval_fourthOrder_soft_ld_word_family q hq w hw etaMax hetaMax
        L p r hpr hrL hlong Φ h0 h1
    exact ⟨n, W, hn, hWB, hW.isSoftLDIntervalWordFamily, fun _ ↦ hW⟩
  · obtain ⟨W, hWB, hW⟩ := exists_matrixUnit_softLDIntervalWordFamily hq hw hetaMax
      hpr hrL hshort Φ h0
    exact ⟨_, W, le_rfl, fun i ↦ (hWB i).mono (Nat.one_le_pow _ _ (Nat.succ_pos _)), hW,
      fun h ↦ absurd h hshort.not_gt⟩

end TNLean.MPS.AreaLaw.ALVV
