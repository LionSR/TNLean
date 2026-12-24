/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Scanner.Histories.BadHistoryAsymptotics
public import TNLean.PEPS.AreaLaw.Collar.Scales.StatusScaleSeparation

/-!
# Uniform old-history tails and the split-counting margin

Each old-history event has its exact full-history marginal. A bad old prefix
forces failure of goodness through the complete history, so its probability
is bounded by the already established all-time tail without a second union
over rounds. One threshold also supplies the stronger margin
`4(D + 2r₀) ≤ m` required for counting split labels.

The threshold precedes the physical domain, labelled scanner and round; it is
given explicitly by `splitCountingThreshold`. These are classical estimates
and impose no condition on a replica vector or an interpolation parameter.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, lines 32–58, 309–329 and 492–511, and
`scanner:final-parameters`, at `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

open Filter
open scoped BigOperators

namespace TNLean.PEPS.AreaLaw.Scan

universe u

namespace CollarScan

open Classical in
/-- A bad old prefix is contained in the failure of all-time goodness on one
full history, with its exact classical marginal and no additional round factor.
Source: `08-scanner.tex`, lines 309–329 and 492–511. -/
theorem sum_historyWeight_bad_old_le_bad_through
    {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
    (S : CollarScan V I) {s N : ℕ} (hM : 0 < S.M) (hs : s ≤ N) :
    (∑ h : History S.K S.m S.M s,
      if S.IsGoodOldHistory h then 0 else historyWeight h) ≤
      ∑ h : History S.K S.m S.M N,
        if ¬ S.IsGoodThrough h then historyWeight h else 0 := by
  calc
    _ = ∑ h : History S.K S.m S.M N,
        if S.IsGoodOldHistory (prefixHistory h s hs) then 0 else historyWeight h := by
      simpa only [mul_ite, mul_zero, mul_one] using
        (sum_historyWeight_mul_prefix hM hs
          (fun h : History S.K S.m S.M s ↦
            if S.IsGoodOldHistory h then (0 : ℝ) else 1)).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro h _
      by_cases hg : S.IsGoodThrough h
      · have hold : S.IsGoodOldHistory (prefixHistory h s hs) :=
          IsGoodThrough.old S hg ⟨s, Nat.lt_succ_of_le hs⟩
        simp only [hold, hg, not_true_eq_false, ite_true, ite_false, le_refl]
      · simp only [hg, not_false_eq_true, ite_true]
        split_ifs
        · exact historyWeight_nonneg h
        · exact le_rfl

end CollarScan

/-- The explicit threshold of the split-counting margin: the status scale-separation
threshold and `n^{μ-κ} ≥ 24` (`08-scanner.tex`, lines 32–58 and 492–511). -/
noncomputable def splitCountingThreshold (Cr kappa mu : ℝ) : ℕ :=
  max (statusScaleSeparationThreshold Cr kappa mu) (Real.natRpowThreshold (mu - kappa) 24)

/-- The literal rounded scales satisfy the stronger split-counting margin, as well as the
existing status inequalities, at every `n` from the explicit threshold
`splitCountingThreshold Cr kappa mu` on.
Source: `08-scanner.tex`, lines 32–58 and 492–511. -/
theorem split_counting_scale_separation_of_threshold_le {Cr ell kappa mu : ℝ}
    (hCr : 0 ≤ Cr) (hkappa : 0 < kappa) (hkm : kappa < mu) {n : ℕ}
    (hthr : splitCountingThreshold Cr kappa mu ≤ n) :
      let L := ⌊(n : ℝ) ^ (1 - ell)⌋₊
      let m := ⌊(n : ℝ) ^ mu⌋₊
      let D := ⌈(n : ℝ) ^ kappa⌉₊
      let K := L / (8 * m)
      2 ≤ n ∧ roundedLogRadius Cr n ≤ D ∧ 1 ≤ D ∧
        4 * (D + 2 * roundedLogRadius Cr n) ≤ m ∧ 8 * K * m ≤ L := by
  have hstatus := status_scale_separation_of_threshold_le (ell := ell) hCr hkappa hkm
    ((le_max_left _ _).trans hthr)
  have hratio := Real.le_natCast_rpow_of_natRpowThreshold_le (sub_pos.mpr hkm)
    ((le_max_right _ _).trans hthr)
  dsimp only at hstatus ⊢
  obtain ⟨hn, hr, hD, _, hL⟩ := hstatus
  have hmargin : 12 * ⌈(n : ℝ) ^ kappa⌉₊ ≤ ⌊(n : ℝ) ^ mu⌋₊ :=
    mul_ceil_rpow_le_floor_rpow (by omega) hkappa.le (by push_cast; linarith)
  exact ⟨hn, hr, hD, by omega, hL⟩

/-- At fixed positive exponent gap, the literal rounded scales satisfy the
stronger split-counting margin, as well as the existing status inequalities.
Source: `08-scanner.tex`, lines 32–58 and 492–511. -/
theorem eventually_split_counting_scale_separation {Cr ell kappa mu : ℝ}
    (hCr : 0 ≤ Cr) (hkappa : 0 < kappa) (hkm : kappa < mu) :
    ∀ᶠ n : ℕ in atTop,
      let L := ⌊(n : ℝ) ^ (1 - ell)⌋₊
      let m := ⌊(n : ℝ) ^ mu⌋₊
      let D := ⌈(n : ℝ) ^ kappa⌉₊
      let K := L / (8 * m)
      2 ≤ n ∧ roundedLogRadius Cr n ≤ D ∧ 1 ≤ D ∧
        4 * (D + 2 * roundedLogRadius Cr n) ≤ m ∧ 8 * K * m ≤ L :=
  eventually_atTop.2 ⟨_, fun _ => split_counting_scale_separation_of_threshold_le hCr hkappa hkm⟩

end TNLean.PEPS.AreaLaw.Scan
