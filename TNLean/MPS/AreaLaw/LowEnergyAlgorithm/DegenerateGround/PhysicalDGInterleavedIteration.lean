/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalDGInterleavedFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.IntervalFamilyTrimmingIteration
import QICLean.Analysis.Parameter.InterleavedStoppingParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.CanonicalSampledIntervalInterleaved
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.AdjacentIntervalMerge
import QICLean.Probability.Haar.NativeRankUnitarySampling
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IntervalSamplingChoices
import QICLean.Analysis.Parameter.ViableNodeParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.CanonicalIntervalSamplingTree
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.CanonicalIntervalJointProbability

/-!
# Actual finite interleaved interval filtering and trimming

The original chain chooses its clipped target and actual family before every
input space. Every round acts on the preceding actual space and collectively
trims that image with the same radius and common reference. The calibrated
scalar envelope bounds all rounds and reaches error `1/200` for the clipped
target and `3/200` for the original full ground space. The recorded weighted
ranks refer to the actual last collective trim.

This supports ALVV, arXiv:1602.08828v2, Figure `fig:merge-prime`,
lines 1668–1670, and the degenerate-ground-space induction, lines 1797–1805.
The initial successful sample and recursive tree remain separate.

**Scope restriction (long intervals and capped gap):** The intervals have
length greater than `4 * ell`, with quantitative dependence on `min gamma 1`.
See `docs/paper-gaps/alvv16_approximation_parameters.tex`.

**Local fix (assignment and integer rounds):** Every successor acts on the
current space, and the larger upper integer logarithm reserves one final
exit round. The same note records the source assignment and rounding issues.
No adaptive probability or printed running time is asserted.

The family is polynomial in the actual hard-clipped Hamiltonian. Retaining its
word bounds does not identify it with the soft family in the printed Generate
procedure. This distinction is recorded in
`docs/paper-gaps/alvv16_approximation_parameters.tex`.

## Uniform true failure for the physical canonical parent

One physical family and its word certificates are chosen before the
children and sampling seed. The native canonical Haar estimate is
composed with the existing deterministic iteration for arbitrary sampled
initial spaces. The true original-ground-space failure event is Borel
and has the prescribed uniform measure bound. Dimension and recorded
ranks hold for every seed, without viability assumptions on the history.

Source: ALVV, arXiv:1602.08828v2, Lemma `l:rs`, lines 530–558,
Figure `fig:merge-prime`, lines 1668–1670, and lines 1797–1805.

**Scope restriction (block leaves, fixed failure scale and capped gap):**
This parent theorem retains long intervals, the fixed failure scale
(L+1)^(-2), independent truncation and polynomial scales and min(gamma,1).
Its family is polynomial in the actual hard-clipped Hamiltonian. See
`docs/paper-gaps/alvv16_approximation_parameters.tex`.

**Local fix (assignment and integer rounds):** Each round acts on the
current space, with the larger integer count documented in
`docs/paper-gaps/alvv16_approximation_parameters.tex`. Adaptive tree
probability and runtime are separate assertions.

## One physical family for the actual sampled tree and every history

The physical canonical-parent construction chooses one common reference
and a target and operator family for each long interval before all radii,
children and global seeds. The same data give unconditional dimensions and
recorded ranks for every space of the existing balanced recursion and the
true local failure bound. Source: ALVV, arXiv:1602.08828v2,
Figure `fig:algo1`, lines 1777–1817.

**Scope restriction (block leaves, fixed failure scale and capped gap):**
The width is four window lengths, the failure scale is (L+1)^(-2), and
the quantitative dependence retains min(gamma,1). The family acts through
the actual hard-clipped Hamiltonian. See
`docs/paper-gaps/alvv16_approximation_parameters.tex`.

**Local fix (assignment and integer rounds):** Every parent uses the
literal current-space iteration and larger integer round count documented
in `docs/paper-gaps/alvv16_approximation_parameters.tex`. Joint tree
probability and runtime remain separate assertions.

## Joint success for the actual physical sampled tree

One collection of physical clipped targets and improving families is
chosen before the radius, all children and the global product Haar seed.
The existing balanced recursion, with literal interleaved collective
trimming at every parent, is viable simultaneously at its root and all
of its internal intervals except on a set of measure at most
(L-1)/(L+1)^2. Its size bounds hold for every seed, including failures.
Source: ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1777–1817.

**Scope restriction (block leaves, fixed failure scale and capped gap):**
The leaves have at most four window lengths; the estimate retains
min(gamma,1), the hard-clipped family and the fixed scale (L+1)^(-2).
Only descendants of the specified full-chain root are asserted viable.
Runtime and the soft-Hamiltonian energy procedure are separate results.
See `docs/paper-gaps/alvv16_approximation_parameters.tex`.

**Local fix (assignment and integer rounds):** The construction uses the
current-space assignment and larger integer round count documented in
`docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

section

open ManyBody (interval)

open scoped TensorProduct ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- Actual interleaved image-and-trim iterates converge at a fully derived
integer count. The physical target, family and common reference precede
every radius and viable input. No numerical filter, reference, or stopping
condition is supplied. Supporting ALVV, arXiv:1602.08828v2,
Figure `fig:merge-prime`, lines 1668–1670, and lines 1797–1805.
The ordered-word bounds retain these same chosen operators and target,
including the separate energy candidate of Figure `fig:algo1`, line 1631.
-/
theorem exists_physical_dg_interleaved_interval_iterates_with_word_powers :
    ∃ Ctail C Kref : ℝ, 21 ≤ Ctail ∧ 21 ≤ C ∧ 0 < Kref ∧ ∀ (L q : ℕ),
    ∀ (Φ : ManyBody.BondInteraction L q)
      (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
    0 < gamma →
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
    (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    let rG := Module.finrank ℂ G
    let g := min gamma 1
    let m := max q 50
    let w := 1 + Real.log (rG : ℝ) + 2 * Real.log ((L : ℝ) + 1)
    let v := 1 + Real.log (m : ℝ) + Real.log (1 / g) + Real.log (1 + w)
    let ell := Nat.ceil (C * (v ^ 6 / g + Real.sqrt w * v ^ 3 / Real.sqrt g))
    let D := (m * ell ^ 2) ^ (22 * ell)
    let s := Nat.ceil (4096 * (rG : ℝ) * (Real.log (D : ℝ) + w))
    let a := 3 / (32 * (D : ℝ) ^ 12 * (s : ℝ) ^ 5)
    let tau := a ^ 2 / 1048576
    let epsilon := 200 * tau
    let t := Ctail * (1 + Real.log (1 / g) + Real.log (1 / tau))
    let Delta := (1 / 200000 : ℝ) / (D : ℝ) ^ 12
    21 ≤ ell ∧ 2 ≤ D ∧ 1 ≤ s ∧ 0 < a ∧ a ≤ 1 / 100 ∧
      0 < epsilon ∧ epsilon ≤ 1 ∧ 21 ≤ t ∧
      (288 * Real.exp (11 / 8)) * Real.exp (-(t - g) / 8) ≤ epsilon * g / 1000000 ∧
      (D : ℝ) ^ 12 * Delta < 1 / 100000 ∧
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
    let bref := 16 + Real.log (1 / g) + Real.log (32 * (rG : ℝ) * ((L : ℝ) + 1) / tau)
    ∃ B : ℕ, 1 ≤ B ∧
      Real.log (B : ℝ) ≤
        Kref * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * bref ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log bref) ∧
    ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
      Module.finrank ℂ U = rG ∧
      (∀ z ∈ U, IsOpenMPS L q (rG ^ 2 * B) (fun x ↦ z x)) ∧
    let Dref := rG ^ 2 * B
    let xiMax := a / (256 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
    0 < xiMax ∧ ∀ (p endR : ℕ), p ≤ endR → endR ≤ L → 4 * ell < endR - p →
      ∃ (T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (N : ℕ)
        (F : Fin N → EuclideanSpace ℂ (interval L p endR → Fin q) →L[ℂ]
          EuclideanSpace ℂ (interval L p endR → Fin q)),
        N ≤ D ^ 2 ∧ Module.finrank ℂ T = rG ∧
        Submodule.IsCloseTo tau T G ∧ Submodule.IsCloseTo tau G T ∧
        Submodule.IsCloseTo (4 * tau) T U ∧ Submodule.IsCloseTo (4 * tau) U T ∧
        (∀ (power : ℕ)
          (S : Submodule ℂ (EuclideanSpace ℂ (interval L p endR → Fin q))) (delta : ℝ),
          Submodule.IsViable delta S
            (T.map (Entropy.regionTensorCoordinates q
              (interval L p endR)).toLinearEquiv.toLinearMap) → delta < 1 →
          let grow := ⨆ w : Fin power → Fin N,
            S.map ((List.ofFn (fun j ↦ F (w j))).prod : _ →ₗ[ℂ] _)
          Module.finrank ℂ grow ≤ (D ^ 2) ^ power * Module.finrank ℂ S ∧
            Submodule.IsViable (Delta ^ power / (1 - delta) ^ 2) grow
              (T.map (Entropy.regionTensorCoordinates q
                (interval L p endR)).toLinearEquiv.toLinearMap)) ∧
        ∀ xi : ℝ, 0 < xi → xi ≤ xiMax →
        ∀ S0 : Submodule ℂ (EuclideanSpace ℂ (interval L p endR → Fin q)),
        Module.finrank ℂ S0 ≤ s →
        Submodule.IsViable (1 - a) S0
          (T.map (Entropy.regionTensorCoordinates q
            (interval L p endR)).toLinearEquiv.toLinearMap) →
        let power := Nat.clog D (D ^ 2 * s)
        let err : ℕ → ℝ := fun j ↦
          ((fun z : ℝ ↦ Delta * z / (1 - z + Delta * z) + a / 16)^[j]) (1 - a)
        let output := intervalFamilyTrimIterate L q p endR F xi S0 power
        (∀ j, 0 ≤ err j ∧ err j < 1 ∧
          Submodule.IsViable (err j) (intervalFamilyTrimIterate L q p endR F xi S0 j)
            (T.map (Entropy.regionTensorCoordinates q
              (interval L p endR)).toLinearEquiv.toLinearMap)) ∧
        Module.finrank ℂ output ≤ D ^ 6 * s ^ 3 ∧
        IsIntervalSpanWithRankBound L q p endR (D ^ 6 * s ^ 3) xi output ∧
        Submodule.IsViable (1 / 200 : ℝ) output
          (T.map (Entropy.regionTensorCoordinates q
            (interval L p endR)).toLinearEquiv.toLinearMap) ∧
        Submodule.IsViable (3 / 200 : ℝ) output
          (G.map (Entropy.regionTensorCoordinates q
            (interval L p endR)).toLinearEquiv.toLinearMap) := by
  classical
  obtain ⟨Ctail, C, Kref, hCtail, hC, hKref, hfamily⟩ :=
    exists_physical_dg_interleaved_filter_family_with_word_powers
  refine ⟨Ctail, C, Kref, hCtail, hC, hKref, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap
    G rG g m w v ell D s a tau epsilon t Delta
  obtain ⟨hell, hD, hs, ha, haSmall, hepsilon, hepsilon1, ht, htail, htradeoff,
    B, hB, hlogB, U, hdimU, hUMPS, hxiMax, hinterval⟩ :=
    hfamily L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  change 2 ≤ D at hD
  change 1 ≤ s at hs
  refine ⟨hell, hD, hs, ha, haSmall, hepsilon, hepsilon1, ht, htail, htradeoff, ?_⟩
  intro u bref
  refine ⟨B, hB, hlogB, U, hdimU, hUMPS, ?_⟩
  intro Dref xiMax
  refine ⟨hxiMax, ?_⟩
  intro p endR hpr hrL hlong
  obtain ⟨T, N, F, hN, hdimT, hTG, hGT, hTU, hUT, hwords, hstep⟩ := hinterval p endR hpr hrL hlong
  clear hfamily hinterval
  refine ⟨T, N, F, hN, hdimT, hTG, hGT, hTU, hUT, hwords, ?_⟩
  intro xi hxi hxiMax S0 hSdim hS0 power err output
  have herr0 : err 0 = 1 - a := rfl
  have herrStep (j : ℕ) :
      err (j + 1) = Delta * err j / (1 - err j + Delta * err j) + a / 16 := by
    exact Function.iterate_succ_apply' _ j (1 - a)
  obtain ⟨herrRange, herrFinal⟩ := Real.interleaved_trim_power_sequence_stops
    D s hD hs err herr0 herrStep
  have hviable (j : ℕ) :
      Submodule.IsViable (err j) (intervalFamilyTrimIterate L q p endR F xi S0 j)
        (T.map (Entropy.regionTensorCoordinates q
          (interval L p endR)).toLinearEquiv.toLinearMap) := by
    induction j with
    | zero => exact hS0
    | succ j ih =>
      have hv := (hstep xi hxi hxiMax (err j) (herrRange j).1 (herrRange j).2 _ ih).2.2.1
      rw [← herrStep j] at hv
      exact hv
  have hcount : N ^ power * Module.finrank ℂ S0 ≤ D ^ 6 * s ^ 3 := by
    calc
      _ ≤ (D ^ 2) ^ power * s := Nat.mul_le_mul (Nat.pow_le_pow_left hN power) hSdim
      _ = (D ^ power) ^ 2 * s := congrArg (fun x : ℕ ↦ x * s) (pow_right_comm D 2 power)
      _ ≤ _ := (Nat.viable_node_power_bounds hD hs).2.2.2
  have hpower2 : 2 ≤ power := (Nat.viable_node_power_bounds hD hs).1
  have hpower : 1 ≤ power := by omega
  have hpk : power - 1 + 1 = power := Nat.sub_add_cancel hpower
  have hranks := isIntervalSpanWithRankBound_intervalFamilyTrimIterate_succ hxi F S0 (power - 1)
  rw [hpk] at hranks
  obtain ⟨n, hn, vectors, hspan, hrank⟩ := hranks
  have hrecorded : IsIntervalSpanWithRankBound L q p endR (D ^ 6 * s ^ 3) xi output := by
    refine ⟨n, hn.trans hcount, vectors, hspan, ?_⟩
    intro j hj i
    exact (hrank j hj i).trans (by exact_mod_cast hcount)
  have htarget : Submodule.IsViable (1 / 200 : ℝ) output
      (T.map (Entropy.regionTensorCoordinates q
        (interval L p endR)).toLinearEquiv.toLinearMap) := (hviable power).of_le herrFinal
  have hTGmap : Submodule.IsCloseTo tau
      (T.map (Entropy.regionTensorCoordinates q (interval L p endR)).toLinearEquiv.toLinearMap)
      (G.map (Entropy.regionTensorCoordinates q (interval L p endR)).toLinearEquiv.toLinearMap) :=
    (Submodule.isCloseTo_map_iff (Entropy.regionTensorCoordinates q
      (interval L p endR))).mpr hTG
  have hGtarget : Submodule.IsViable (2 * ((1 / 200 : ℝ) + tau)) output
      (G.map (Entropy.regionTensorCoordinates q (interval L p endR)).toLinearEquiv.toLinearMap) :=
    Submodule.IsCloseTo.trans htarget hTGmap (by norm_num)
  have htau : tau ≤ 1 / 10000 := by
    have haSq : a ^ 2 ≤ 1 / 10000 := by nlinarith only [ha, haSmall]
    dsimp only [tau]
    linarith only [haSq]
  refine ⟨fun j ↦ ⟨(herrRange j).1, (herrRange j).2, hviable j⟩,
    (finrank_intervalFamilyTrimIterate_le F xi S0 power).trans hcount,
    hrecorded, htarget, hGtarget.of_le ?_⟩
  linarith only [htau]

/-- The original conclusion follows by forgetting the additional ordered-word
bounds of the same physical family. Supporting ALVV, arXiv:1602.08828v2,
Figure `fig:merge-prime`, lines 1668–1670; the separate energy candidate uses
this same family as in Figure `fig:algo1`, line 1631. -/
theorem exists_physical_dg_interleaved_interval_iterates :
    ∃ Ctail C Kref : ℝ, 21 ≤ Ctail ∧ 21 ≤ C ∧ 0 < Kref ∧ ∀ (L q : ℕ),
    ∀ (Φ : ManyBody.BondInteraction L q)
      (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
    0 < gamma →
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
    (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    let rG := Module.finrank ℂ G
    let g := min gamma 1
    let m := max q 50
    let w := 1 + Real.log (rG : ℝ) + 2 * Real.log ((L : ℝ) + 1)
    let v := 1 + Real.log (m : ℝ) + Real.log (1 / g) + Real.log (1 + w)
    let ell := Nat.ceil (C * (v ^ 6 / g + Real.sqrt w * v ^ 3 / Real.sqrt g))
    let D := (m * ell ^ 2) ^ (22 * ell)
    let s := Nat.ceil (4096 * (rG : ℝ) * (Real.log (D : ℝ) + w))
    let a := 3 / (32 * (D : ℝ) ^ 12 * (s : ℝ) ^ 5)
    let tau := a ^ 2 / 1048576
    let epsilon := 200 * tau
    let t := Ctail * (1 + Real.log (1 / g) + Real.log (1 / tau))
    let Delta := (1 / 200000 : ℝ) / (D : ℝ) ^ 12
    21 ≤ ell ∧ 2 ≤ D ∧ 1 ≤ s ∧ 0 < a ∧ a ≤ 1 / 100 ∧
      0 < epsilon ∧ epsilon ≤ 1 ∧ 21 ≤ t ∧
      (288 * Real.exp (11 / 8)) * Real.exp (-(t - g) / 8) ≤ epsilon * g / 1000000 ∧
      (D : ℝ) ^ 12 * Delta < 1 / 100000 ∧
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
    let bref := 16 + Real.log (1 / g) + Real.log (32 * (rG : ℝ) * ((L : ℝ) + 1) / tau)
    ∃ B : ℕ, 1 ≤ B ∧
      Real.log (B : ℝ) ≤
        Kref * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * bref ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log bref) ∧
    ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
      Module.finrank ℂ U = rG ∧
      (∀ z ∈ U, IsOpenMPS L q (rG ^ 2 * B) (fun x ↦ z x)) ∧
    let Dref := rG ^ 2 * B
    let xiMax := a / (256 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
    0 < xiMax ∧ ∀ (p endR : ℕ), p ≤ endR → endR ≤ L → 4 * ell < endR - p →
      ∃ (T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (N : ℕ)
        (F : Fin N → EuclideanSpace ℂ (interval L p endR → Fin q) →L[ℂ]
          EuclideanSpace ℂ (interval L p endR → Fin q)),
        N ≤ D ^ 2 ∧ Module.finrank ℂ T = rG ∧
        Submodule.IsCloseTo tau T G ∧ Submodule.IsCloseTo tau G T ∧
        Submodule.IsCloseTo (4 * tau) T U ∧ Submodule.IsCloseTo (4 * tau) U T ∧
        ∀ xi : ℝ, 0 < xi → xi ≤ xiMax →
        ∀ S0 : Submodule ℂ (EuclideanSpace ℂ (interval L p endR → Fin q)),
        Module.finrank ℂ S0 ≤ s →
        Submodule.IsViable (1 - a) S0
          (T.map (Entropy.regionTensorCoordinates q
            (interval L p endR)).toLinearEquiv.toLinearMap) →
        let power := Nat.clog D (D ^ 2 * s)
        let err : ℕ → ℝ := fun j ↦
          ((fun z : ℝ ↦ Delta * z / (1 - z + Delta * z) + a / 16)^[j]) (1 - a)
        let output := intervalFamilyTrimIterate L q p endR F xi S0 power
        (∀ j, 0 ≤ err j ∧ err j < 1 ∧
          Submodule.IsViable (err j) (intervalFamilyTrimIterate L q p endR F xi S0 j)
            (T.map (Entropy.regionTensorCoordinates q
              (interval L p endR)).toLinearEquiv.toLinearMap)) ∧
        Module.finrank ℂ output ≤ D ^ 6 * s ^ 3 ∧
        IsIntervalSpanWithRankBound L q p endR (D ^ 6 * s ^ 3) xi output ∧
        Submodule.IsViable (1 / 200 : ℝ) output
          (T.map (Entropy.regionTensorCoordinates q
            (interval L p endR)).toLinearEquiv.toLinearMap) ∧
        Submodule.IsViable (3 / 200 : ℝ) output
          (G.map (Entropy.regionTensorCoordinates q
            (interval L p endR)).toLinearEquiv.toLinearMap) := by
  classical
  obtain ⟨Ctail, C, Kref, hCtail, hC, hKref, hfamily⟩ :=
    exists_physical_dg_interleaved_interval_iterates_with_word_powers
  refine ⟨Ctail, C, Kref, hCtail, hC, hKref, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap
    G rG g m w v ell D s a tau epsilon t Delta
  obtain ⟨hell, hD, hs, ha, haSmall, hepsilon, hepsilon1, ht, htail, htradeoff,
    B, hB, hlogB, U, hdimU, hUMPS, hxiMax, hinterval⟩ :=
    hfamily L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  refine ⟨hell, hD, hs, ha, haSmall, hepsilon, hepsilon1, ht, htail, htradeoff, ?_⟩
  intro u bref
  refine ⟨B, hB, hlogB, U, hdimU, hUMPS, ?_⟩
  intro Dref xiMax
  refine ⟨hxiMax, ?_⟩
  intro p endR hpr hrL hlong
  obtain ⟨T, N, F, hN, hdimT, hTG, hGT, hTU, hUT, _hwords, hconclusion⟩ :=
    hinterval p endR hpr hrL hlong
  exact ⟨T, N, F, hN, hdimT, hTG, hGT, hTU, hUT, hconclusion⟩

end TNLean.MPS.AreaLaw

end

section

open ManyBody (interval)

open MeasureTheory
open scoped TensorProduct ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- The physical chain chooses the actual target, reference and same
operator family before all children and seeds. Every canonical parent has
the deterministic output profile, and viable bounded children give a
uniform bound on its true original-target failure probability. -/
theorem exists_physical_dg_canonical_interval_parent_failure :
    ∃ Ctail C Kref : ℝ, 21 ≤ Ctail ∧ 21 ≤ C ∧ 0 < Kref ∧ ∀ (L q : ℕ),
    ∀ (Φ : ManyBody.BondInteraction L q)
      (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
    0 < gamma →
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
    (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    let rG := Module.finrank ℂ G
    let g := min gamma 1
    let m := max q 50
    let w := 1 + Real.log (rG : ℝ) + 2 * Real.log ((L : ℝ) + 1)
    let v := 1 + Real.log (m : ℝ) + Real.log (1 / g) + Real.log (1 + w)
    let ell := Nat.ceil (C * (v ^ 6 / g + Real.sqrt w * v ^ 3 / Real.sqrt g))
    let D := (m * ell ^ 2) ^ (22 * ell)
    let s := Nat.ceil (4096 * (rG : ℝ) * (Real.log (D : ℝ) + w))
    let a := 3 / (32 * (D : ℝ) ^ 12 * (s : ℝ) ^ 5)
    let tau := a ^ 2 / 1048576
    let epsilon := 200 * tau
    let t := Ctail * (1 + Real.log (1 / g) + Real.log (1 / tau))
    let Delta := (1 / 200000 : ℝ) / (D : ℝ) ^ 12
    21 ≤ ell ∧ 2 ≤ D ∧ 1 ≤ s ∧ 0 < a ∧ a ≤ 1 / 100 ∧
      0 < epsilon ∧ epsilon ≤ 1 ∧ 21 ≤ t ∧
      (288 * Real.exp (11 / 8)) * Real.exp (-(t - g) / 8) ≤ epsilon * g / 1000000 ∧
      (D : ℝ) ^ 12 * Delta < 1 / 100000 ∧
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
    let bref := 16 + Real.log (1 / g) + Real.log (32 * (rG : ℝ) * ((L : ℝ) + 1) / tau)
    ∃ B : ℕ, 1 ≤ B ∧
      Real.log (B : ℝ) ≤
        Kref * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * bref ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log bref) ∧
    ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
      Module.finrank ℂ U = rG ∧
      (∀ z ∈ U, IsOpenMPS L q (rG ^ 2 * B) (fun x ↦ z x)) ∧
    let Dref := rG ^ 2 * B
    let xiMax := a / (256 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
    0 < xiMax ∧ ∀ (p endR : ℕ), p ≤ endR → endR ≤ L → 4 * ell < endR - p →
      ∃ (T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (N : ℕ)
        (F : Fin N → EuclideanSpace ℂ (interval L p endR → Fin q) →L[ℂ]
          EuclideanSpace ℂ (interval L p endR → Fin q)),
        N ≤ D ^ 2 ∧ Module.finrank ℂ T = rG ∧
        Submodule.IsCloseTo tau T G ∧ Submodule.IsCloseTo tau G T ∧
        Submodule.IsCloseTo (4 * tau) T U ∧ Submodule.IsCloseTo (4 * tau) U T ∧
        (∀ (power : ℕ)
          (S : Submodule ℂ (EuclideanSpace ℂ (interval L p endR → Fin q))) (delta : ℝ),
          Submodule.IsViable delta S
            (T.map (Entropy.regionTensorCoordinates q
              (interval L p endR)).toLinearEquiv.toLinearMap) → delta < 1 →
          let grow := ⨆ w : Fin power → Fin N,
            S.map ((List.ofFn (fun j ↦ F (w j))).prod : _ →ₗ[ℂ] _)
          Module.finrank ℂ grow ≤ (D ^ 2) ^ power * Module.finrank ℂ S ∧
            Submodule.IsViable (Delta ^ power / (1 - delta) ^ 2) grow
              (T.map (Entropy.regionTensorCoordinates q
                (interval L p endR)).toLinearEquiv.toLinearMap)) ∧
        ∀ xi : ℝ, 0 < xi → xi ≤ xiMax →
        (∀ (W : Submodule ℂ (EuclideanSpace ℂ (interval L p endR → Fin q)))
          (seed : Matrix.rankUnitaryProduct (Fintype.card (interval L p endR → Fin q))),
          let output := canonicalSampledIntervalInterleavedTrim L q p endR D s F xi W seed
          Module.finrank ℂ output ≤ D ^ 6 * s ^ 3 ∧
            IsIntervalSpanWithRankBound L q p endR (D ^ 6 * s ^ 3) xi output) ∧
        ∀ (k : ℕ) (hpk : p ≤ k) (hkr : k ≤ endR),
        ∀ (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L p k → Fin q)))
          (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L k endR → Fin q))),
        Module.finrank ℂ S1 ≤ D ^ 6 * s ^ 3 →
        Module.finrank ℂ S2 ≤ D ^ 6 * s ^ 3 →
        Submodule.IsViable (3 / 200 : ℝ) S1
          (G.map (Entropy.regionTensorCoordinates q (interval L p k)).toLinearEquiv.toLinearMap) →
        Submodule.IsViable (3 / 200 : ℝ) S2
          (G.map (Entropy.regionTensorCoordinates q
            (interval L k endR)).toLinearEquiv.toLinearMap) →
        let W := adjacentIntervalMerge L q p k endR hpk hkr S1 S2
        let beta : ℝ := 1 / ((L : ℝ) + 1) ^ 2
        let Bad := {seed : Matrix.rankUnitaryProduct (Fintype.card (interval L p endR → Fin q)) |
          ¬ Submodule.IsViable (3 / 200 : ℝ)
            (canonicalSampledIntervalInterleavedTrim L q p endR D s F xi W seed)
            (G.map (Entropy.regionTensorCoordinates q
              (interval L p endR)).toLinearEquiv.toLinearMap)}
        MeasurableSet Bad ∧
          Matrix.rankUnitaryHaar (Fintype.card (interval L p endR → Fin q)) Bad ≤
            ENNReal.ofReal beta := by
  obtain ⟨Ctail, C, Kref, hCtail, hC, hKref, hfamily⟩ :=
    exists_physical_dg_interleaved_interval_iterates_with_word_powers
  refine ⟨Ctail, C, Kref, hCtail, hC, hKref, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap
    G rG g m w v ell D s a tau epsilon t Delta
  obtain ⟨hell, hD, hs, ha, haSmall, hepsilon, hepsilon1, ht, htail, htradeoff,
    B, hB, hlogB, Uref, hdimU, hUMPS, hxiMax, hinterval⟩ :=
    hfamily L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  change 2 ≤ D at hD
  change 1 ≤ s at hs
  refine ⟨hell, hD, hs, ha, haSmall, hepsilon, hepsilon1, ht, htail, htradeoff, ?_⟩
  intro u bref
  refine ⟨B, hB, hlogB, Uref, hdimU, hUMPS, ?_⟩
  intro Dref xiMax
  refine ⟨hxiMax, ?_⟩
  intro p endR hpr hrL hlong
  obtain ⟨T, N, F, hN, hdimT, hTG, hGT, hTU, hUT, hwords, hiterate⟩ :=
    hinterval p endR hpr hrL hlong
  clear hfamily hinterval
  refine ⟨T, N, F, hN, hdimT, hTG, hGT, hTU, hUT, hwords, ?_⟩
  intro xi hxi hxiMax
  refine ⟨fun W seed ↦ canonicalSampledIntervalInterleavedTrim_profile hD hs hN F hxi W seed, ?_⟩
  intro k hpk hkr S1 S2 hd1 hd2 hS1 hS2 W beta Bad
  let coords := Entropy.regionTensorCoordinates q (interval L p endR)
  let e := (Fintype.equivFin (interval L p endR → Fin q)).symm
  have hG : G ≠ ⊥ := hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl
  have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr hG
  have hmerged := isViable_adjacentIntervalMerge hpk hkr G S1 S2 hS1 hS2
  have hQ : Module.finrank ℂ W ≤ D ^ 12 * s ^ 6 := by
    calc
      _ ≤ Module.finrank ℂ S1 * Module.finrank ℂ S2 :=
        finrank_adjacentIntervalMerge_le hpk hkr S1 S2
      _ ≤ (D ^ 6 * s ^ 3) * (D ^ 6 * s ^ 3) := Nat.mul_le_mul hd1 hd2
      _ = _ := by ring
  have htau : tau ≤ 1 / 10000 := by
    have haSq : a ^ 2 ≤ 1 / 10000 := by nlinarith only [ha, haSmall]
    dsimp only [tau]
    linarith only [haSq]
  have hGTmap : Submodule.IsCloseTo tau
      (G.map coords.toLinearEquiv.toLinearMap) (T.map coords.toLinearEquiv.toLinearMap) :=
    (Submodule.isCloseTo_map_iff coords).mpr hGT
  have hWT : Submodule.IsViable (1 / 4 : ℝ) W (T.map coords.toLinearEquiv.toLinearMap) := by
    apply (Submodule.IsCloseTo.trans hmerged hGTmap (by norm_num)).of_le
    linarith only [htau]
  have hdimTc : Module.finrank ℂ (T.map coords.toLinearEquiv.toLinearMap) = rG := by
    rw [LinearEquiv.finrank_map_eq]
    exact hdimT
  have hL : 1 ≤ (L : ℝ) + 1 := by
    have h : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    linarith only [h]
  have hbeta : 0 < beta := by dsimp only [beta]; positivity
  have hbeta1 : beta ≤ 1 := by
    dsimp only [beta]
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ hL)
  have hlogbeta : Real.log (1 / beta) = 2 * Real.log ((L : ℝ) + 1) := by
    dsimp only [beta]
    rw [one_div_div, div_one, Real.log_pow]
    norm_num
  have hscale : 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta) =
      Real.log (D : ℝ) + w := by
    rw [hlogbeta]
    dsimp only [w]
    ring
  have hsampling := Submodule.rankUnitaryHaar_not_isViable_native_randomRangeSubspace_uniform_le
    (F := EuclideanSpace ℂ ({x // x ∉ interval L p endR} → Fin q)) e hD hrG hbeta hbeta1
  rw [hscale] at hsampling
  obtain ⟨_hs, _hsize, hprob⟩ := hsampling
  have hbadSample := hprob W hQ (T.map coords.toLinearEquiv.toLinearMap) hdimTc.le hWT
  have hgood := measurableSet_isViable_canonicalSampledIntervalInterleavedTrim
    D s F xi (fun _ : Unit ↦ W) measurable_const (3 / 200 : ℝ) G
  have hm : Measurable (fun seed : Matrix.rankUnitaryProduct
      (Fintype.card (interval L p endR → Fin q)) ↦ ((() : Unit), seed)) :=
    measurable_const.prodMk measurable_id
  have hBad : MeasurableSet Bad := by
    have h := hgood.preimage hm
    change MeasurableSet {seed | Submodule.IsViable (3 / 200 : ℝ)
      (canonicalSampledIntervalInterleavedTrim L q p endR D s F xi W seed)
        (G.map coords.toLinearEquiv.toLinearMap)} at h
    exact h.compl
  refine ⟨hBad, ?_⟩
  refine (measure_mono ?_).trans hbadSample
  intro seed hbad hsampleGood
  let P := ((Matrix.toEuclideanCLM (n := interval L p endR → Fin q) (𝕜 := ℂ)).symm
    W.starProjection).reindex e.symm e.symm
  let sample := (Matrix.randomRangeSubspace P s seed).map
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearMap
  have hsampleDim : Module.finrank ℂ sample ≤ s :=
    Matrix.finrank_map_randomRangeSubspace_le P s seed
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearMap
  have hsampleViable : Submodule.IsViable (1 - a) sample
      (T.map coords.toLinearEquiv.toLinearMap) := by
    have haForm : 3 / (32 * ((D : ℝ) ^ 12 * (s : ℝ) ^ 5)) = a := by
      change 3 / (32 * ((D : ℝ) ^ 12 * (s : ℝ) ^ 5)) =
        3 / (32 * (D : ℝ) ^ 12 * (s : ℝ) ^ 5)
      rw [mul_assoc]
    rw [haForm] at hsampleGood
    exact hsampleGood
  exact hbad (hiterate xi hxi hxiMax sample hsampleDim hsampleViable).2.2.2.2

end TNLean.MPS.AreaLaw

end

section

open ManyBody (interval)

open MeasureTheory
open scoped TensorProduct ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- The original chain chooses one collection of actual targets and
families before all global seeds. Its actual sampled tree has the common
size bounds on every history, while each long parent retains its true
uniform failure estimate under viable bounded children. -/
theorem exists_physical_dg_canonical_interval_sampling_data :
    ∃ Ctail C Kref : ℝ, 21 ≤ Ctail ∧ 21 ≤ C ∧ 0 < Kref ∧ ∀ (L q : ℕ),
    ∀ (Φ : ManyBody.BondInteraction L q)
      (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
    0 < gamma →
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
    (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    let rG := Module.finrank ℂ G
    let g := min gamma 1
    let m := max q 50
    let w := 1 + Real.log (rG : ℝ) + 2 * Real.log ((L : ℝ) + 1)
    let v := 1 + Real.log (m : ℝ) + Real.log (1 / g) + Real.log (1 + w)
    let ell := Nat.ceil (C * (v ^ 6 / g + Real.sqrt w * v ^ 3 / Real.sqrt g))
    let D := (m * ell ^ 2) ^ (22 * ell)
    let s := Nat.ceil (4096 * (rG : ℝ) * (Real.log (D : ℝ) + w))
    let a := 3 / (32 * (D : ℝ) ^ 12 * (s : ℝ) ^ 5)
    let tau := a ^ 2 / 1048576
    let epsilon := 200 * tau
    let t := Ctail * (1 + Real.log (1 / g) + Real.log (1 / tau))
    let Delta := (1 / 200000 : ℝ) / (D : ℝ) ^ 12
    21 ≤ ell ∧ 2 ≤ D ∧ 1 ≤ s ∧ 0 < a ∧ a ≤ 1 / 100 ∧
      0 < epsilon ∧ epsilon ≤ 1 ∧ 21 ≤ t ∧
      (288 * Real.exp (11 / 8)) * Real.exp (-(t - g) / 8) ≤ epsilon * g / 1000000 ∧
      (D : ℝ) ^ 12 * Delta < 1 / 100000 ∧
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
    let bref := 16 + Real.log (1 / g) + Real.log (32 * (rG : ℝ) * ((L : ℝ) + 1) / tau)
    ∃ B : ℕ, 1 ≤ B ∧
      Real.log (B : ℝ) ≤
        Kref * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * bref ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log bref) ∧
    ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
      Module.finrank ℂ U = rG ∧
      (∀ z ∈ U, IsOpenMPS L q (rG ^ 2 * B) (fun x ↦ z x)) ∧
    let Dref := rG ^ 2 * B
    let xiMax := a / (256 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
    0 < xiMax ∧
    let width := 4 * ell
    ∃ hwidth : 1 ≤ width,
    ∃ (T : LongIntervalIndex L width →
        Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
      (N : LongIntervalIndex L width → ℕ)
      (F : ∀ J : LongIntervalIndex L width,
        Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
          EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)),
      (∀ J, N J ≤ D ^ 2) ∧
      (∀ J, Module.finrank ℂ (T J) = rG ∧
        Submodule.IsCloseTo tau (T J) G ∧ Submodule.IsCloseTo tau G (T J) ∧
        Submodule.IsCloseTo (4 * tau) (T J) U ∧
        Submodule.IsCloseTo (4 * tau) U (T J) ∧
        (∀ (power : ℕ)
          (S : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))) (delta : ℝ),
          Submodule.IsViable delta S
            ((T J).map (Entropy.regionTensorCoordinates q
              (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap) → delta < 1 →
          let grow := ⨆ w : Fin power → Fin (N J),
            S.map ((List.ofFn (fun j ↦ F J (w j))).prod : _ →ₗ[ℂ] _)
          Module.finrank ℂ grow ≤ (D ^ 2) ^ power * Module.finrank ℂ S ∧
            Submodule.IsViable (Delta ^ power / (1 - delta) ^ 2) grow
              ((T J).map (Entropy.regionTensorCoordinates q
                (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap))) ∧
      ∀ xi : ℝ, 0 < xi → xi ≤ xiMax →
      (∀ (seed : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
        let S := balancedIntervalSpace (canonicalIntervalSamplingOperation D s N F xi seed)
          width hwidth p r
        Module.finrank ℂ S ≤ D ^ 6 * s ^ 3 ∧
          IsIntervalSpanWithRankBound L q p r (D ^ 6 * s ^ 3) xi S) ∧
      ∀ (J : LongIntervalIndex L width) (k : ℕ)
        (hpk : J.val.1 ≤ k) (hkr : k ≤ J.val.2)
        (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 k → Fin q)))
        (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L k J.val.2 → Fin q))),
      Module.finrank ℂ S1 ≤ D ^ 6 * s ^ 3 →
      Module.finrank ℂ S2 ≤ D ^ 6 * s ^ 3 →
      Submodule.IsViable (3 / 200 : ℝ) S1
        (G.map (Entropy.regionTensorCoordinates q
          (interval L J.val.1 k)).toLinearEquiv.toLinearMap) →
      Submodule.IsViable (3 / 200 : ℝ) S2
        (G.map (Entropy.regionTensorCoordinates q
          (interval L k J.val.2)).toLinearEquiv.toLinearMap) →
      let W := adjacentIntervalMerge L q J.val.1 k J.val.2 hpk hkr S1 S2
      let beta : ℝ := 1 / ((L : ℝ) + 1) ^ 2
      let Bad := {U : Matrix.rankUnitaryProduct
          (Fintype.card (interval L J.val.1 J.val.2 → Fin q)) |
        ¬ Submodule.IsViable (3 / 200 : ℝ)
          (canonicalSampledIntervalInterleavedTrim L q J.val.1 J.val.2 D s (F J) xi W U)
          (G.map (Entropy.regionTensorCoordinates q
            (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap)}
      MeasurableSet Bad ∧
        Matrix.rankUnitaryHaar (Fintype.card (interval L J.val.1 J.val.2 → Fin q)) Bad ≤
          ENNReal.ofReal beta := by
  obtain ⟨Ctail, C, Kref, hCtail, hC, hKref, hfamily⟩ :=
    exists_physical_dg_canonical_interval_parent_failure
  refine ⟨Ctail, C, Kref, hCtail, hC, hKref, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap
    G rG g m w v ell D s a tau epsilon t Delta
  obtain ⟨hell, hD, hs, ha, haSmall, hepsilon, hepsilon1, ht, htail, htradeoff,
    B, hB, hlogB, Uref, hdimU, hUMPS, hxiMax, hinterval⟩ :=
    hfamily L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  change 21 ≤ ell at hell
  change 2 ≤ D at hD
  change 1 ≤ s at hs
  refine ⟨hell, hD, hs, ha, haSmall, hepsilon, hepsilon1, ht, htail, htradeoff, ?_⟩
  intro u bref
  refine ⟨B, hB, hlogB, Uref, hdimU, hUMPS, ?_⟩
  intro Dref xiMax
  refine ⟨hxiMax, ?_⟩
  intro width
  have hwidth : 1 ≤ width := by dsimp only [width]; omega
  refine ⟨hwidth, ?_⟩
  have hfamilies := fun J : LongIntervalIndex L width ↦
    hinterval J.val.1 J.val.2 J.property.1 J.property.2.1 J.property.2.2
  choose T N F hN hdimT hTG hGT hTU hUT hwords hEvents using hfamilies
  clear hfamily hinterval
  refine ⟨T, N, F, hN, ?_, ?_⟩
  · intro J
    exact ⟨hdimT J, hTG J, hGT J, hTU J, hUT J, hwords J⟩
  · intro xi hxi hxiMax
    have hG : G ≠ ⊥ := hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl
    have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr hG
    have hq : 1 ≤ q := (by decide : 1 ≤ 2).trans
      (hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu))
    have hDref : 1 ≤ Dref := by
      simpa only [Dref, one_mul] using Nat.mul_le_mul (Nat.one_le_pow 2 rG hrG) hB
    have hDrefR : (1 : ℝ) ≤ Dref := by exact_mod_cast hDref
    have hroot : 1 ≤ Real.sqrt ((L : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (by linarith only [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
    have hden : 1 ≤ 256 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hDrefR) hroot
    have hxiMax1 : xiMax ≤ 1 := by
      dsimp only [xiMax]
      apply (div_le_one (lt_of_lt_of_le zero_lt_one hden)).mpr
      exact haSmall.trans ((by norm_num : (1 / 100 : ℝ) ≤ 1).trans hden)
    have hleaf : q ^ width ≤ D ^ 6 * s ^ 3 :=
      Nat.viable_tree_leaf_count_le (Nat.le_max_left q 50) (by omega) (by omega) hs
    refine ⟨?_, ?_⟩
    · intro seed p r hpr hrL
      exact canonicalIntervalSamplingTree_profile hwidth hq hD hs N F hN hxi
        (hxiMax.trans hxiMax1) hleaf seed p r hpr hrL
    · intro J k hpk hkr S1 S2 hd1 hd2 hS1 hS2
      exact (hEvents J xi hxi hxiMax).2 k hpk hkr S1 S2 hd1 hd2 hS1 hS2

end TNLean.MPS.AreaLaw

end

section

open ManyBody (interval)

open MeasureTheory
open scoped ENNReal TensorProduct ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- Actual physical targets and families precede all global seeds. For
every admissible common radius, their literal sampled tree has unconditional
size bounds and a Borel joint viability event for the original full ground
space. Its failure probability is at most (L-1)/(L+1)^2. The retained
reference and word certificates are those of the same single physical
construction. Source: ALVV, arXiv:1602.08828v2, Figure `fig:algo1`,
lines 1777–1817. -/
theorem exists_physical_dg_canonical_tree_joint_probability :
    ∃ Ctail C Kref : ℝ, 21 ≤ Ctail ∧ 21 ≤ C ∧ 0 < Kref ∧ ∀ (L q : ℕ),
    ∀ (Φ : ManyBody.BondInteraction L q)
      (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
    0 < gamma →
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
    (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    let rG := Module.finrank ℂ G
    let g := min gamma 1
    let m := max q 50
    let w := 1 + Real.log (rG : ℝ) + 2 * Real.log ((L : ℝ) + 1)
    let v := 1 + Real.log (m : ℝ) + Real.log (1 / g) + Real.log (1 + w)
    let ell := Nat.ceil (C * (v ^ 6 / g + Real.sqrt w * v ^ 3 / Real.sqrt g))
    let D := (m * ell ^ 2) ^ (22 * ell)
    let s := Nat.ceil (4096 * (rG : ℝ) * (Real.log (D : ℝ) + w))
    let a := 3 / (32 * (D : ℝ) ^ 12 * (s : ℝ) ^ 5)
    let tau := a ^ 2 / 1048576
    let epsilon := 200 * tau
    let t := Ctail * (1 + Real.log (1 / g) + Real.log (1 / tau))
    let Delta := (1 / 200000 : ℝ) / (D : ℝ) ^ 12
    21 ≤ ell ∧ 2 ≤ D ∧ 1 ≤ s ∧ 0 < a ∧ a ≤ 1 / 100 ∧
      0 < epsilon ∧ epsilon ≤ 1 ∧ 21 ≤ t ∧
      (288 * Real.exp (11 / 8)) * Real.exp (-(t - g) / 8) ≤ epsilon * g / 1000000 ∧
      (D : ℝ) ^ 12 * Delta < 1 / 100000 ∧
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
    let bref := 16 + Real.log (1 / g) + Real.log (32 * (rG : ℝ) * ((L : ℝ) + 1) / tau)
    ∃ B : ℕ, 1 ≤ B ∧
      Real.log (B : ℝ) ≤
        Kref * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * bref ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log bref) ∧
    ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
      Module.finrank ℂ U = rG ∧
      (∀ z ∈ U, IsOpenMPS L q (rG ^ 2 * B) (fun x ↦ z x)) ∧
    let Dref := rG ^ 2 * B
    let xiMax := a / (256 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
    0 < xiMax ∧
    let width := 4 * ell
    ∃ hwidth : 1 ≤ width,
    ∃ (T : LongIntervalIndex L width →
        Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
      (N : LongIntervalIndex L width → ℕ)
      (F : ∀ J : LongIntervalIndex L width,
        Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
          EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)),
      (∀ J, N J ≤ D ^ 2) ∧
      (∀ J, Module.finrank ℂ (T J) = rG ∧
        Submodule.IsCloseTo tau (T J) G ∧ Submodule.IsCloseTo tau G (T J) ∧
        Submodule.IsCloseTo (4 * tau) (T J) U ∧
        Submodule.IsCloseTo (4 * tau) U (T J) ∧
        (∀ (power : ℕ)
          (S : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))) (delta : ℝ),
          Submodule.IsViable delta S
            ((T J).map (Entropy.regionTensorCoordinates q
              (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap) → delta < 1 →
          let grow := ⨆ w : Fin power → Fin (N J),
            S.map ((List.ofFn (fun j ↦ F J (w j))).prod : _ →ₗ[ℂ] _)
          Module.finrank ℂ grow ≤ (D ^ 2) ^ power * Module.finrank ℂ S ∧
            Submodule.IsViable (Delta ^ power / (1 - delta) ^ 2) grow
              ((T J).map (Entropy.regionTensorCoordinates q
                (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap))) ∧
      ∀ xi : ℝ, 0 < xi → xi ≤ xiMax →
      (∀ (seed : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
        let S := balancedIntervalSpace (canonicalIntervalSamplingOperation D s N F xi seed)
          width hwidth p r
        Module.finrank ℂ S ≤ D ^ 6 * s ^ 3 ∧
          IsIntervalSpanWithRankBound L q p r (D ^ 6 * s ^ 3) xi S) ∧
      let Good := canonicalIntervalSamplingTreeGood D s hwidth N F xi G
        (3 / 200 : ℝ) 0 L
      let failureBound : ℝ≥0∞ := ((L - 1 : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (1 / ((L : ℝ) + 1) ^ 2)
      MeasurableSet Good ∧
        intervalSamplingMeasure L q Goodᶜ ≤ failureBound ∧
        1 - failureBound ≤ intervalSamplingMeasure L q Good := by
  obtain ⟨Ctail, C, Kref, hCtail, hC, hKref, hfamily⟩ :=
    exists_physical_dg_canonical_interval_sampling_data
  refine ⟨Ctail, C, Kref, hCtail, hC, hKref, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap
    G rG g m w v ell D s a tau epsilon t Delta
  obtain ⟨hell, hD, hs, ha, haSmall, hepsilon, hepsilon1, ht, htail, htradeoff,
    B, hB, hlogB, Uref, hdimU, hUMPS, hxiMax, hwidth, T, N, F, hN, htargets, hxi⟩ :=
    hfamily L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  clear hfamily
  refine ⟨hell, hD, hs, ha, haSmall, hepsilon, hepsilon1, ht, htail, htradeoff, ?_⟩
  intro u bref
  refine ⟨B, hB, hlogB, Uref, hdimU, hUMPS, ?_⟩
  intro Dref xiMax
  refine ⟨hxiMax, ?_⟩
  intro width
  refine ⟨hwidth, T, N, F, hN, htargets, ?_⟩
  intro xi hxi0 hxiMax'
  obtain ⟨hprofile, hparents⟩ := hxi xi hxi0 hxiMax'
  refine ⟨hprofile, ?_⟩
  intro Good failureBound
  have hGood : MeasurableSet Good :=
    measurableSet_canonicalIntervalSamplingTreeGood D s hwidth N F xi G
      (3 / 200 : ℝ) 0 L (Nat.zero_le L) le_rfl
  have hfailure : intervalSamplingMeasure L q Goodᶜ ≤ failureBound := by
    change intervalSamplingMeasure L q
      {seed | ¬(Submodule.IsViable (3 / 200 : ℝ)
        (balancedIntervalSpace (canonicalIntervalSamplingOperation D s N F xi seed)
          width hwidth 0 L)
        (G.map (Entropy.regionTensorCoordinates q (interval L 0 L)).toLinearEquiv.toLinearMap) ∧
        ∀ J ∈ balancedIntervalMergeList width hwidth 0 L,
          Submodule.IsViable (3 / 200 : ℝ)
            (balancedIntervalSpace (canonicalIntervalSamplingOperation D s N F xi seed)
              width hwidth J.1 J.2)
            (G.map (Entropy.regionTensorCoordinates q
              (interval L J.1 J.2)).toLinearEquiv.toLinearMap))} ≤ _
    apply intervalSamplingMeasure_canonical_tree_joint_failure_le
      D s hwidth N F xi G (3 / 200 : ℝ) (by norm_num)
      (ENNReal.ofReal (1 / ((L : ℝ) + 1) ^ 2)) 0 L (Nat.zero_le L) le_rfl
    intro p r hpr hrL hlong seed k hpk hkr J S1 S2 hS1 hS2
    exact (hparents J k hpk hkr S1 S2
      (hprofile seed p k hpk (hkr.trans hrL)).1
      (hprofile seed k r hkr hrL).1 hS1 hS2).2
  have hcomplement : intervalSamplingMeasure L q Good =
      1 - intervalSamplingMeasure L q Goodᶜ := by
    simpa only [compl_compl, measure_univ] using
      (measure_compl hGood.compl (measure_ne_top (intervalSamplingMeasure L q) Goodᶜ))
  refine ⟨hGood, hfailure, ?_⟩
  rw [hcomplement]
  exact tsub_le_tsub_left hfailure 1

end TNLean.MPS.AreaLaw

end
