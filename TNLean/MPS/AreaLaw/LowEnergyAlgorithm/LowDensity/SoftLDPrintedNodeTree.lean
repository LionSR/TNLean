/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLDTreeParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.LDPrintedNodeTree

/-!
# Low-density `D s²`-bounded merge tree with fourth-order soft-truncated `Generate` MPO families

This module replaces the hard-clipped improving families in the `D s²`-bounded low-density
canonical merge tree (`LDPrintedNodeTree`, `UniformBandwidthLDTreeOutput`) by the literal
fourth-order soft-truncated `Generate` MPO family (`m = 4`, `t = 3 ℓ`, `k = ℓ²`) constructed in
`SoftLDTreeFamily`.

At every long node `[p, r)` (`4 ℓ < r - p`), the merge tree operates on a family of
`N J ≤ D = Dc²` matrices `W J i` acting on `[p, r)` such that:
- every operator `W J i` carries an explicit open-boundary MPO bond certificate
  `IsOpenMPS (r - p) (q * q) ((bond + 2)^k)` with
  `(bond + 2)^k ≤ exp(11 ℓ² (10 log(L + 2) + 101 S) log q)`;
- the family is constructed before every admissible regional energy estimate `pc : Fin 5 → ℝ`
  (`e_j - 10 ≤ pc_j ≤ e_j`) and simultaneously satisfies `1 / 10000`-accurate window bracketing,
  strict contraction `D⁶ Δ < 10⁻⁵`, and multi-round word-power viability improvement for every
  admissible `pc` and every `0 ≤ η ≤ η_LD`;
- running `c = ⌈log_D s⌉` rounds of `canonicalWordTrimOperation` with uniform bandwidth-free
  reference bond `Dref = rG² ⌊exp Etree⌋` yields unconditional node dimension bound
  `count = D^c s ≤ M₀ = D s²` and a Borel event `Good` of failure at most `(L - 1) β`.

High-probability raw Chebyshev root refinement and orthonormal open-MPS Ritz extraction are
derived from `HasSoftLDPrintedNodeTree` in `SoftLDPrintedNodeTreeOutput.lean`.

This supports ALVV, arXiv:1602.08828v2, Theorem `t:aisgaplessefficient` (lines 1424–1437) and
Theorem 6.3 (`t:alg2`, lines 1869–1878).

**Local fix (sampling and lower-estimate convention):** `β` and `s` parametrize sampling
(`β = 1 / L²` gives `> 1 - 1 / L` in `SoftLDPrintedNodeTreeOutput`); soft-truncation centers
satisfy the one-sided lower-estimate convention `e_j - 10 ≤ pc_j ≤ e_j`.

**Scope restriction (modified tree and running time):** the tree retains full leaves (`≤ 4 ℓ`),
one final collective trim per long node, `q ≥ 2`, and asserts no running-time or query-complexity
bound; the hard-clipped node families are replaced here by explicit open-boundary soft-truncated
MPO families with sharp `2^{Õ(log³ L / μ²)}` member bond certificates. See
`docs/paper-gaps/alvv16_low_energy_family_scope.tex`,
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`, and
`docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

open ManyBody (interval)
open MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ENNReal

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw Matrix

section TreeHelpers

private theorem clog_half_lt {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 (n / 2) + 1 ≤ Nat.clog 2 n ∧ Nat.clog 2 (n - n / 2) + 1 ≤ Nat.clog 2 n := by
  have hrec := Nat.clog_of_two_le (by norm_num : 1 < 2) hn
  exact ⟨by rw [hrec]; exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1,
    by rw [hrec, show n - n / 2 = (n + 2 - 1) / 2 by omega]⟩

private theorem sampling_failure_mono {Q s a b : ℕ} (hab : a ≤ b) :
    (if Q ≤ s then (0 : ℝ) else
      (1 + 2 / Real.sqrt ((1 - (1 / 4 : ℝ)) * (s : ℝ) / (8 * (Q : ℝ)))) ^ (2 * a) *
        (Q : ℝ) * Real.exp (-(s / 16 : ℝ))) ≤
    (if Q ≤ s then (0 : ℝ) else
      (1 + 2 / Real.sqrt ((1 - (1 / 4 : ℝ)) * (s : ℝ) / (8 * (Q : ℝ)))) ^ (2 * b) *
        (Q : ℝ) * Real.exp (-(s / 16 : ℝ))) := by
  split_ifs
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (le_add_of_nonneg_right (by positivity)) (by omega)) (Nat.cast_nonneg _)) (Real.exp_pos _).le

private theorem tree_xi_le_one {L Dref : ℕ} (hDref : 1 ≤ Dref) :
    1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1)) ≤ 1 := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hprod := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hDref : (1 : ℝ) ≤ Dref) (Real.one_le_sqrt.mpr hL1)
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hprod])

end TreeHelpers

section SoftLDPrintedNodeTreeDefinition

/-- Canonical `D s²`-bounded low-density merge tree powered by literal fourth-order soft-truncated
`Generate` MPO families (`m = 4`, `t = 3 ℓ`, `k = ℓ²`, `D = Dc²`). Every long node `[p, r)`
(`4 ℓ < r - p`) carries `N J ≤ D` matrices `W J i` with explicit open-boundary MPO bond certificate
`IsOpenMPS (r - p) (q * q) ((bond + 2)^k)` chosen before every admissible regional energy estimate
`pc : Fin 5 → ℝ` (`e_j - 10 ≤ pc_j ≤ e_j`), uniform tree reference bond `Dref = rG² ⌊exp Etree⌋`,
unconditional node dimension bound `count = D^c s ≤ M₀ = D s²`, Borel viability event `Good`
(`μ(Goodᶜ) ≤ (L - 1) β`, `μ(Good) ≥ 1 - (L - 1) β`), and post-tree clause `P`. ALVV,
arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` (lines 1424–1437) and `t:alg2` (lines
1869–1878). -/
def HasSoftLDPrintedNodeTree {L q : ℕ} (K etaLD w : ℝ)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (hq : 2 ≤ q)
    (P : (Dref : ℕ) → (beta : ℝ) → 0 < beta → beta < 1 → (M0 : ℕ) →
      (Good : Set (IntervalSamplingChoices L q)) →
      (S0 : IntervalSamplingChoices L q →
        Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) → Prop) : Prop :=
  let g := min w 1
  let S := softLDTreeLogScale q g etaLD
  let ell := softLDTreeEll q w etaLD
  let m : ℕ := 4
  let t := 3 * (ell : ℝ)
  let k := ell ^ 2
  let Dc := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
  let D := Dc ^ 2
  let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
  let xiSoft := min 1 (g ^ 4 / (4000000 * (Msoft + 8)))
  let heatWeight := t * (2 : ℝ) ^ (m + 1)
  let clusterBase := 2 * (Real.exp (1 / 3 : ℝ) - 1)
  let order := max 1 ⌈(Real.log (max 1 (((L - 1 : ℕ) : ℝ) ^ 2)) -
    Real.log (Real.log (1 + xiSoft / heatWeight))) / (-Real.log clusterBase)⌉₊
  let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
  let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  let hRaw : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
    hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
  let rG := Module.finrank ℂ (G etaLD)
  ∃ _hell : 100 ≤ ell,
    2 ≤ D ∧
    Real.log (D : ℝ) ≤ 1162 * (ell : ℝ) * S ∧
    (D : ℝ) ≤ Real.exp (1162 * (ell : ℝ) * S) ∧
    Msoft + xiSoft ≤ 31 * (ell : ℝ) ∧
    (((bond + 2) ^ k : ℕ) : ℝ) ≤
      Real.exp (11 * (ell : ℝ) ^ 2 * (10 * Real.log ((L : ℝ) + 2) + 101 * S) *
        Real.log (q : ℝ)) ∧
    let width := 4 * ell
    let hwidth : 1 ≤ width := by omega
    let target := fun p r : ℕ ↦ G (etaLD - 3 * w * Nat.clog 2 (r - p))
    ∃ (N : LongIntervalIndex L width → ℕ)
      (W : ∀ J : LongIntervalIndex L width,
        Fin (N J) → Matrix (interval L J.val.1 J.val.2 → Fin q)
          (interval L J.val.1 J.val.2 → Fin q) ℂ),
      (∀ J, N J ≤ D) ∧
      (∀ (J : LongIntervalIndex L width) (i : Fin (N J)),
        let eJ := intervalShiftOrderIso J.property.1 J.property.2.1
        IsOpenMPS (J.val.2 - J.val.1) (q * q) ((bond + 2) ^ k) (fun z ↦ W J i
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (z (eJ.symm v))).1)
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (z (eJ.symm v))).2))) ∧
      (∀ J : LongIntervalIndex L width,
        let split := (ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q)
          (interval L J.val.1 J.val.2)).trans (Equiv.prodComm _ _)
        let Tm := ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split).trans
          ((EuclideanSpace.basisFun ({v // v ∉ interval L J.val.1 J.val.2} → Fin q) ℂ).tensorProduct
            (EuclideanSpace.basisFun (interval L J.val.1 J.val.2 → Fin q) ℂ)).repr.symm).trans
          (TensorProduct.commIsometry ℂ
            (EuclideanSpace ℂ ({v // v ∉ interval L J.val.1 J.val.2} → Fin q))
            (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)))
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
                ‖Gsoft - Ghat‖ ≤ xiSoft ∧ ‖Ghat‖ ≤ Msoft + xiSoft ∧
                ‖Ghat‖ ≤ 31 * (ell : ℝ) ∧
                ∀ eta : ℝ, 0 ≤ eta → eta ≤ etaLD →
                  ∃ (Thi Tlo : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (Delta : ℝ),
                    0 ≤ Delta ∧ Tlo ≤ Thi ∧
                    Submodule.IsCloseTo (1 / 10000) (G eta) Thi ∧
                    Submodule.IsCloseTo (1 / 10000) Tlo (G (eta - 3 * w)) ∧
                    (D : ℝ) ^ 6 * Delta < 1 / 100000 ∧
                    ∀ (pow : ℕ) (Ssub : Submodule ℂ
                        (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))) (delta : ℝ),
                      Submodule.IsViable
                        (F := EuclideanSpace ℂ ({v // v ∉ interval L J.val.1 J.val.2} → Fin q))
                        delta Ssub (Thi.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
                      let grow := ⨆ u : Fin pow → Fin (N J), Ssub.map
                        ((List.ofFn (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ)
                          (n := interval L J.val.1 J.val.2 → Fin q)
                          (W J (u j)))).prod : _ →ₗ[ℂ] _)
                      Module.finrank ℂ grow ≤ (N J) ^ pow * Module.finrank ℂ Ssub ∧
                        Submodule.IsViable
                          (F := EuclideanSpace ℂ ({v // v ∉ interval L J.val.1 J.val.2} → Fin q))
                          (Delta ^ pow / (1 - delta) ^ 2) grow
                          (Tlo.map Tm.toLinearEquiv.toLinearMap)) ∧
      let F : ∀ J : LongIntervalIndex L width,
          Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
            EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) :=
        fun J i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := interval L J.val.1 J.val.2 → Fin q) (W J i)
      let Etree := uniformLDBasisLogBound K L q rG etaLD (3 * w) (1 / 10000)
      let Btree := ⌊Real.exp Etree⌋₊
      let Dref := rG ^ 2 * Btree
      1 ≤ Btree ∧ Real.log (Btree : ℝ) ≤ Etree ∧
      1 ≤ Dref ∧ Real.log (Dref : ℝ) ≤ 2 * Real.log (rG : ℝ) + Etree ∧
      let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
      ∀ beta : ℝ, (hbeta0 : 0 < beta) → (hbeta1 : beta < 1) →
      let A_s := 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)
      let s := Nat.ceil (4096 * (rG : ℝ) * A_s)
      let c := Nat.clog D s
      let count := D ^ c * s
      let M0 := D * s ^ 2
      let Good := canonicalWordTrimTreeGoodOfTargets hwidth N F c s xi target (3 / 200)
      (s : ℝ) ≤ 4097 * (rG : ℝ) * A_s ∧
      count ≤ M0 ∧
      (∀ (U : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
        Module.finrank ℂ (balancedIntervalSpace (canonicalWordTrimOperation N F c s xi U)
          width hwidth p r) ≤ count) ∧
      MeasurableSet Good ∧
      intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
      1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ≤
        intervalSamplingMeasure L q Good ∧
      P Dref beta hbeta0 hbeta1 M0 Good (fun U ↦
        balancedIntervalSpace (canonicalWordTrimOperation N F c s xi U) width hwidth 0 L)

/-- Monotonicity of the post-tree conclusion in `HasSoftLDPrintedNodeTree`, exposing the positive
root generator envelope `1 ≤ M₀`, root dimension bound `dim (S0 U) ≤ M₀`, Borel measurability and
failure bound of `Good`, and root `3 / 200`-closeness on `Good`. Auxiliary to ALVV,
arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
theorem HasSoftLDPrintedNodeTree.mono {L q : ℕ} {K etaLD w : ℝ} (hLD : 0 < etaLD)
    {Φ : ManyBody.BondInteraction L q} {h0 : ∀ i, 0 ≤ Φ.term i} {hq : 2 ≤ q}
    {P Q} (h : HasSoftLDPrintedNodeTree K etaLD w Φ h0 hq P)
    (hPQ : ∀ Dref beta h0b h1b M0 Good S0,
      1 ≤ M0 →
      (∀ U, Module.finrank ℂ (S0 U) ≤ M0) →
      MeasurableSet Good →
      intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta →
      (∀ U ∈ Good,
        let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
        let hRaw : Φ.hamiltonian.IsHermitian :=
          (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
        Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q (S0 U))
          (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
            (minEigenvalue hRaw + (etaLD - 3 * w * Nat.clog 2 L)))) →
      P Dref beta h0b h1b M0 Good S0 →
      Q Dref beta h0b h1b M0 Good S0) :
    HasSoftLDPrintedNodeTree K etaLD w Φ h0 hq Q := by
  obtain ⟨hell, hD2, hlogD, hDexp, hMxi, hbond, N, W, hN, hWbond, hpre,
    hBtree, hlogBtree, hDref, hlogDref, hbeta⟩ := h
  refine ⟨hell, hD2, hlogD, hDexp, hMxi, hbond, N, W, hN, hWbond, hpre,
    hBtree, hlogBtree, hDref, hlogDref, fun beta h0b h1b ↦ ?_⟩
  obtain ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, hP⟩ := hbeta beta h0b h1b
  refine ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc,
    hPQ _ beta h0b h1b _ _ _ ?_ ?_ hMeas hCompl ?_ hP⟩
  · let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
    let hRaw : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let rG := Module.finrank ℂ (Submodule.spectralSpanLE
      hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + etaLD))
    let ell := softLDTreeEll q w etaLD
    let k := ell ^ 2
    let D := ((4 * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))) ^ 2
    have hD1 : 1 ≤ D := Nat.le_of_lt (lt_of_lt_of_le (by decide : 1 < 2) hD2)
    have hrG1 : 1 ≤ rG :=
      Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hLD.le)
    have hs1 : 1 ≤ Nat.ceil (4096 * (rG : ℝ) *
        (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta))) := by
      have h1 : 0 ≤ Real.log (rG : ℝ) := Real.log_nonneg (by exact_mod_cast hrG1)
      have h2 : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
      have h3 : 0 ≤ Real.log (1 / beta) := Real.log_nonneg ((one_le_div h0b).2 h1b.le)
      have hrGR : (1 : ℝ) ≤ rG := by exact_mod_cast hrG1
      exact Nat.one_le_ceil_iff.mpr (by nlinarith only [h1, h2, h3, hrGR])
    exact Nat.mul_pos hD1 (pow_pos hs1 2)
  · exact fun U ↦ (hfin U 0 L (Nat.zero_le L) le_rfl).trans hcountLe
  · exact fun U hU ↦ (isViable_fullInterval_iff_isCloseTo _ _).mp
      (by simpa only [Nat.sub_zero] using hU.1)

end SoftLDPrintedNodeTreeDefinition

section SoftLDPrintedNodeTreeFailure

/-- **Success probability of the soft-`Generate` `D s²`-bounded low-density merge tree.** One
universal constant `K > 0` quantified before `etaLD > 0` supplies, for every `K' ≥ K`, `etaLD > 0`,
`q ≥ 2`, `w > 0` with `3 w ⌈log₂ L⌉ ≤ etaLD`, `HasSoftLDPrintedNodeTree`: explicit fourth-order
open-MPO node families (`m = 4`, `t = 3 ℓ`, `k = ℓ²`, `N J ≤ D = Dc²`, bond `(bond + 2)^k`) chosen
before admissible regional energy estimates `pc`, unconditional node bound `count = D^c s ≤ D s²`,
uniform reference bond `Dref = rG² ⌊exp Etree⌋`, and joint Borel failure probability at most
`(L - 1) β`. ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` (lines 1424–1437) and
`t:alg2` (lines 1869–1878). -/
theorem exists_soft_ld_printed_node_tree_failure_le :
    ∃ K : ℝ, 0 < K ∧
      ∀ (K' : ℝ), K ≤ K' →
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q : ℕ) (w : ℝ) (hq : 2 ≤ q), 0 < w →
      3 * w * (Nat.clog 2 L : ℝ) ≤ etaLD →
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i),
        (∀ i, Φ.term i ≤ 1) →
      HasSoftLDPrintedNodeTree K' etaLD w Φ h0 hq (fun _ _ _ _ _ _ _ ↦ True) := by
  classical
  obtain ⟨K, hK, htreeRef⟩ := exists_uniform_bandwidth_ld_tree_reference_bond_log_bound
  refine ⟨K, hK, ?_⟩
  intro K' hKK' etaLD hLD L q w hq hw hdepth Φ h0 h1
  unfold HasSoftLDPrintedNodeTree
  intro g S ell m t k Dc D Msoft xiSoft heatWeight clusterBase order bond config hRaw G rG
  have : Nonempty (Fin L → Fin q) := config
  obtain ⟨_, _, _, _, hell100, _, _, _, hM_hi, _, hxiSoft_one, _, _, _, hlogDc, _, _⟩ :=
    softLDTree_scalar_calibration hq hw hLD.le
  change Msoft ≤ 30 * (ell : ℝ) at hM_hi
  change xiSoft ≤ 1 at hxiSoft_one
  change Real.log (Dc : ℝ) ≤ 581 * (ell : ℝ) * S at hlogDc
  have hell1 : 1 ≤ ell := by omega
  have hk1 : 1 ≤ k := Nat.one_le_pow 2 ell hell1
  have hell100R : (100 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell100
  have hDc2 : 2 ≤ Dc := by
    have hqk : 2 ≤ q * k := by nlinarith only [hq, hk1]
    have hpow : 2 ≤ (q * k) ^ (36 * ell + 4 * (k / ell)) :=
      hqk.trans (Nat.le_self_pow (by omega) _)
    have h1 : 1 ≤ m * k + 1 := Nat.succ_pos _
    dsimp only [Dc]; nlinarith only [h1, hpow]
  have hD : 2 ≤ D := by dsimp only [D]; nlinarith only [hDc2]
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hlogD : Real.log (D : ℝ) ≤ 1162 * (ell : ℝ) * S := by
    dsimp only [D]; rw [Nat.cast_pow, Real.log_pow]; norm_num; linarith only [hlogDc]
  have hDexp : (D : ℝ) ≤ Real.exp (1162 * (ell : ℝ) * S) := by
    rw [← Real.exp_log hDpos]; exact Real.exp_le_exp.mpr hlogD
  have hMxi : Msoft + xiSoft ≤ 31 * (ell : ℝ) := by linarith only [hM_hi, hxiSoft_one, hell100R]
  have hbond_bound : (((bond + 2) ^ k : ℕ) : ℝ) ≤
      Real.exp (11 * (ell : ℝ) ^ 2 * (10 * Real.log ((L : ℝ) + 2) + 101 * S) *
        Real.log (q : ℝ)) := by
    refine (softLDTree_cluster_order_and_bond (N := L - 1) hq hw hLD.le).2.trans
      (Real.exp_le_exp.mpr ?_)
    have hlogN : Real.log (((L - 1 : ℕ) : ℝ) + 2) ≤ Real.log ((L : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by
        have : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
        linarith only [this])
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith only [hqR])
    gcongr
  refine ⟨hell100, hD, hlogD, hDexp, hMxi, hbond_bound, ?_⟩
  intro width hwidth target
  have hlong_fam (J : LongIntervalIndex L width) :=
    exists_long_interval_fourthOrder_soft_ld_word_family q hq w hw etaLD hLD.le
      L J.val.1 J.val.2 J.property.1 J.property.2.1 J.property.2.2 Φ h0 h1
  choose a b hab hb e x E hx hxe he hE0 hE4 N W hN hWbond hpc using
    fun J : LongIntervalIndex L width ↦ (hlong_fam J).2.2.2.2.2.2.2
  refine ⟨N, W, hN, hWbond, fun J ↦ ?_, ?_⟩
  · refine ⟨a J, b J, hab J, hb J, e J, x J, E J, hx J, hxe J, he J, hE0 J, hE4 J, ?_⟩
    intro pc hpl hpu
    obtain ⟨Ghat, hGhat, hErr, hNorm, hNorm31, heta⟩ := hpc J pc hpl hpu
    refine ⟨Ghat, hGhat, hErr, hNorm, hNorm31, fun eta heta0 hetaLe ↦ ?_⟩
    obtain ⟨Thi, Tlo, Delta, hDelta, hTle, hHi, hLo, htr, himp⟩ := heta eta heta0 hetaLe
    exact ⟨Thi, Tlo, Delta, hDelta, hTle, hHi, by simpa only [G, add_sub_assoc] using hLo, htr,
      himp⟩
  intro F Etree Btree Dref
  have hGmono {u v : ℝ} (huv : u ≤ v) : G u ≤ G v :=
    Submodule.spectralSpanLE_mono_cutoff hRaw.eigenvectorBasis hRaw.eigenvalues (by linarith)
  have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hLD.le)
  obtain ⟨hBtree, hlogBtree, hDref, hlogDref, hUref⟩ :=
    htreeRef K' hKK' etaLD hLD L q w (by omega) hw Φ h0 h1
  refine ⟨hBtree, hlogBtree, hDref, hlogDref, ?_⟩
  intro xi beta hbeta hbeta1 A_s s c count M0 Good
  obtain ⟨hs, hscount, htail, hfailure⟩ :=
    Real.viable_node_uniform_sampling_size hD hrG hbeta hbeta1.le
  have hs2 : 2 ≤ s := by
    have h1 : 0 ≤ Real.log (rG : ℝ) := Real.log_nonneg (by exact_mod_cast hrG)
    have h2 : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
    have h3 : 0 ≤ Real.log (1 / beta) := Real.log_nonneg ((one_le_div hbeta).2 hbeta1.le)
    have hrGR : (1 : ℝ) ≤ rG := by exact_mod_cast hrG
    have hA : 1 ≤ A_s := by dsimp only [A_s]; linarith only [h1, h2, h3]
    have hceil : 4096 * (rG : ℝ) * A_s ≤ (s : ℝ) := Nat.le_ceil _
    exact_mod_cast (show (2 : ℝ) ≤ s by nlinarith only [hrGR, hA, hceil])
  obtain ⟨hc1, hsc, hcountPrinted, hcountsq⟩ := merge_single_base_printed_node_bounds hD hs2
  have hleaf : q ^ width ≤ count := by
    have hq4 : q ^ width ≤ Dc :=
      (Nat.pow_le_pow_right (by omega) (show width ≤ 8 * ell by dsimp only [width]; omega)).trans
        (precenter_count_ge_collar_factor q m k ell (by omega) hk1)
    have hqD : q ^ width ≤ D := hq4.trans (by dsimp only [D]; nlinarith only [hDc2])
    exact (hqD.trans (Nat.le_self_pow (by omega) D)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hxi :=
    (Real.viable_node_trimming_radius_budget (L := L) (cuts := 0) (Nat.zero_le L) hDref).1
  have hxi1 : xi ≤ 1 := tree_xi_le_one hDref
  have hfinrank := finrank_balancedIntervalSpace_canonicalWordTrimOperation_le_of_bound hwidth
    (by omega) N F hN hxi.le hxi1 hleaf le_rfl
  have hGoodMeas : MeasurableSet Good :=
    measurableSet_canonicalWordTrimTreeGoodOfTargets hwidth N F c s xi target (3 / 200)
  have hGoodCompl : intervalSamplingMeasure L q Goodᶜ ≤
      ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta := by
    apply intervalSamplingMeasure_canonicalWordTrimTreeGoodOfTargets_compl_le_of_bound hwidth
      (by omega) N F hN hxi.le hxi1 hleaf le_rfl target (by norm_num)
    intro J
    obtain ⟨⟨p, r⟩, hpr, hrL, hlongJ⟩ := J
    dsimp only
    intro hpk hkr S1 S2 hS1 hS2 hd1 hd2
    obtain ⟨hleft, hright⟩ := clog_half_lt (n := r - p) (by omega)
    obtain ⟨Klev, hKlev⟩ : ∃ Klev, Nat.clog 2 (r - p) = Klev + 1 :=
      ⟨Nat.clog 2 (r - p) - 1, by omega⟩
    have hKL' : Klev + 1 ≤ Nat.clog 2 L := by
      have := Nat.clog_mono_right 2 (show r - p ≤ L by omega); omega
    let etaJ := etaLD - 3 * w * Klev
    have hbuffer : 3 * w ≤ etaJ := by
      have hmul : 3 * w * ((Klev : ℝ) + 1) ≤ 3 * w * (Nat.clog 2 L : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hKL') (by positivity)
      dsimp only [etaJ]; linarith only [hdepth, hmul]
    have hetaLD : etaJ ≤ etaLD := by
      have h0K : 0 ≤ 3 * w * (Klev : ℝ) := by positivity
      dsimp only [etaJ]; linarith only [h0K]
    have hchild (u v : ℕ) (huv : Nat.clog 2 (v - u) + 1 ≤ Nat.clog 2 (r - p)) :
        G etaJ ≤ target u v := hGmono (by
      have hmul : 3 * w * (Nat.clog 2 (v - u) : ℝ) ≤ 3 * w * (Klev : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : _ ≤ Klev)) (by positivity)
      dsimp only [etaJ]; linarith only [hmul])
    have hS1' := hS1.of_target_le (Submodule.map_mono (hchild p (p + (r - p) / 2)
      (by simpa only [Nat.add_sub_cancel_left] using hleft)))
    have hS2' := hS2.of_target_le (Submodule.map_mono (hchild (p + (r - p) / 2) r
      (by simpa only [show r - (p + (r - p) / 2) = (r - p) - (r - p) / 2 by omega]
        using hright)))
    let Jidx : LongIntervalIndex L width := ⟨(p, r), hpr, hrL, hlongJ⟩
    obtain ⟨_, _, _, _, _, heta⟩ := hpc Jidx (e Jidx) (fun _ _ ↦ by linarith) (fun _ _ ↦ le_rfl)
    obtain ⟨Thi, Tlo, Delta, hDelta, _, hupper, hlower, htrade, himprove⟩ :=
      heta etaJ (by linarith only [hbuffer, hw]) hetaLD
    let RC := Entropy.regionTensorCoordinates q (interval L p r)
    have hbad := rankUnitaryHaar_canonical_interval_word_image_failure_le_of_nested_base
      hpk hkr hD hs hc1 hsc (G etaJ) (G (etaJ - 3 * w)) Thi Tlo
      (spectralSpanLE_ne_bot_nonneg hRaw (by linarith only [hbuffer, hw]))
      le_rfl hupper (by simpa only [G, add_sub_assoc] using hlower) hDelta htrade.le (F Jidx)
      (fun pow Ssub delta hS hdelta ↦ by
        rw [Entropy.regionTensorCoordinates_eq_exteriorFirst] at hS ⊢
        exact (himprove pow Ssub delta hS hdelta).2) S1 S2 hS1' hS2' hd1 hd2
    have hdimThi : Module.finrank ℂ (Thi.map RC.toLinearEquiv.toLinearMap) ≤ rG := by
      rw [LinearEquiv.finrank_map_eq]
      exact (hupper.finrank_le (by norm_num)).trans (Submodule.finrank_mono (hGmono hetaLD))
    have hQ : Module.finrank ℂ (adjacentIntervalMerge L q p (p + (r - p) / 2) r hpk hkr S1 S2) ≤
        D ^ 12 * s ^ 6 :=
      ((finrank_adjacentIntervalMerge_le hpk hkr S1 S2).trans
        (Nat.mul_le_mul hd1 hd2)).trans hcountsq
    refine (measure_mono ?_).trans (hbad.trans (ENNReal.ofReal_le_ofReal
      (((sampling_failure_mono hdimThi).trans (hfailure _ hQ)).trans htail)))
    intro u hfail himage
    apply hfail
    obtain ⟨Uref, hGU, hUG, hUMPS⟩ := hUref (Klev + 1) (by omega) hKL'
    rw [show etaLD - 3 * w * ((Klev + 1 : ℕ) : ℝ) = etaJ - 3 * w by
      dsimp only [etaJ]; push_cast; ring] at hGU hUG
    have hsmall : Submodule.IsViable (1 / 400 : ℝ)
        (⨆ i, (canonicalIntervalRangeSample L q p r s
          (adjacentIntervalMerge L q p (p + (r - p) / 2) r hpk hkr S1 S2) u).map
            (wordFamily (F Jidx) c i).toLinearMap)
        ((G (etaJ - 3 * w)).map RC.toLinearEquiv.toLinearMap) := by
      rw [iSup_map_wordFamily]
      exact Submodule.IsCloseTo.of_le himage (by norm_num)
    have hT : G (etaJ - 3 * w) = target p r :=
      congrArg G (by dsimp only [etaJ]; rw [hKlev]; push_cast; ring)
    unfold canonicalSampledIntervalWordTrim intervalFamilyTrimStep
    dsimp only
    rw [← hT]
    exact Submodule.IsCloseTo.of_le (isViable_intervalTrimSubspace_of_reference hDref
      (by norm_num : (0 : ℝ) ≤ 1 / 10000) (by norm_num : (0 : ℝ) ≤ 1 / 400) hxi hGU hUG
      hUMPS _ hsmall) (by linarith only [(Real.viable_node_trimming_radius_budget (L := L)
        (D := Dref) (show r - p - 1 ≤ L by omega) hDref).2])
  exact ⟨hscount, hcountPrinted, hfinrank, hGoodMeas, hGoodCompl,
    one_sub_le_probMeasure_of_compl_le (intervalSamplingMeasure L q) hGoodMeas hGoodCompl, trivial⟩

end SoftLDPrintedNodeTreeFailure

end TNLean.MPS.AreaLaw.ALVV
