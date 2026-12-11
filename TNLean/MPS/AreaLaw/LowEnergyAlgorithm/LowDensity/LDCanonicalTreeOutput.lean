/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.LDCanonicalTree
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.LowDensityOutputParameters

/-!
# Probabilistic root refinement and Ritz output of the low-density merge tree

ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`, lines 1869–1878), combines the sampled merge tree
(`t:alg1`, lines 1777–1817) and low-density families (`t:aisgapless`, lines 1027–1041) under
Assumption (LD) (lines 281–284) with root refinement and Ritz extraction.

This module closes the reference-bond and Borel-event tree-to-output gaps between
`LDCanonicalTree` and `LowDensityOutputParameters`:
- Explicit logarithmic bounds on the tree reference bond `Dref = rG² · ⌊exp Etree⌋` and
  deterministic refinement bounds `DrefR` and `Bout`.
- On the Borel event `Good` (`μ(Good) ≥ 1 - (L - 1) β`), every `U ∈ Good` yields a root
  refinement `R` and `dim G(x)` orthonormal open-MPS Ritz vectors
  (`x = η_LD - 3 w (⌈log₂ L⌉ + 1)`) of bond `≤ Bout` and energy `≤ E₀ + x + δ`.
- For `w = μ / (3 (⌈log₂ L⌉ + 1))` and `β = 1 / L²` (`L ≥ 2`), this yields `dim G(η_LD - μ)`
  orthonormal open-MPS Ritz vectors of energy `≤ E₀ + η_LD - μ + δ` with probability
  `> 1 - 1 / L`; the source buffer `w = μ / (3 log L)` also attains `E₀ + η_LD - μ + δ`.

**Local fix (state count and sampling):** `r = dim G(η_LD)` is false-source
(`exists_chain_no_orthonormal_full_window_energy_le`); exact-margin extraction gives
`dim G(η_LD - μ)` states (line 1880). `β` and `s` parametrize sampling; `β = 1 / L²` gives
`1 - 1/L`.

**Scope restriction (modified tree, fixed bandwidth, running time):** full leaves (`≤ 4 ℓ`),
one final trim per long node, fixed-bandwidth constants, `q ≥ 2`,
`3 w (⌈log₂ L⌉ + 1) ≤ η_LD`, and no running-time bound or identification with the printed
algorithm. See `docs/paper-gaps/alvv16_low_energy_family_scope.tex` and
`docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

open ManyBody (interval)
open MeasureTheory
open scoped BigOperators TensorProduct ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped InnerProductSpace ENNReal

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw Matrix

section HighProbabilityTreeBounds

/-- Passing from an upper bound on the complement of a measurable event under any probability
measure to a lower bound on the event itself. ALVV, arXiv:1602.08828v2, `t:alg2`,
lines 1869–1878. -/
theorem one_sub_le_probMeasure_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Set Ω} (hS : MeasurableSet S) {p : ℝ≥0∞}
    (hcompl : μ Sᶜ ≤ p) : 1 - p ≤ μ S := by
  rw [MeasureTheory.prob_compl_eq_one_sub hS] at hcompl
  exact tsub_le_iff_right.mpr (by simpa [add_comm] using tsub_le_iff_right.mp hcompl)

/-- At the source per-merge failure rate `β = 1 / L²` (`L ≥ 2`), `(L - 1) / L² < 1 / L`, so any
measurable event under a probability measure `μ` with complement measure at most `(L - 1) / L²`
has measure at least `1 - (L - 1) / L²` and strictly greater than `1 - 1 / L` (in `ℝ≥0∞` and
`Measure.real`). ALVV, arXiv:1602.08828v2, §6.2, Theorems `t:alg1` and `t:alg2`. -/
theorem one_sub_inv_lt_probMeasure_of_inv_sq_compl_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L : ℕ} (hL : 2 ≤ L) {S : Set Ω}
    (hS : MeasurableSet S)
    (hcompl : μ Sᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (L : ℝ) ^ 2)) :
    μ Sᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
      1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (L : ℝ) ^ 2) ≤ μ S ∧
      1 - ENNReal.ofReal (1 / (L : ℝ)) < μ S ∧
      1 - 1 / (L : ℝ) < μ.real S := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  set p : ℝ := ((L - 1 : ℕ) : ℝ) * (1 / (L : ℝ) ^ 2); set r : ℝ := 1 / (L : ℝ)
  have hp_lt : p < r := by
    have hLm1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      simpa only [Nat.cast_one] using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ L)
    dsimp only [p, r]; rw [hLm1, mul_one_div, div_lt_div_iff₀ (sq_pos_of_pos hLpos) hLpos]
    nlinarith only [hLpos]
  have hr1 : r ≤ 1 := (div_le_one hLpos).mpr (by linarith)
  have hprod :
      ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (L : ℝ) ^ 2) = ENNReal.ofReal p := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have h1sub {t : ℝ} (ht : 0 ≤ t) :
      (1 : ℝ≥0∞) - ENNReal.ofReal t = ENNReal.ofReal (1 - t) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 ht]
  have hsucc_ge := one_sub_le_probMeasure_of_compl_le μ hS hcompl
  have hstrict : 1 - ENNReal.ofReal r < μ S := by
    refine lt_of_lt_of_le ?_ hsucc_ge; rw [hprod, h1sub (by positivity), h1sub (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hp_lt, hr1])).mpr (by linarith)
  have hlt := ENNReal.toReal_strict_mono (measure_ne_top μ S) hstrict
  rw [h1sub (by positivity), ENNReal.toReal_ofReal (by linarith only [hr1])] at hlt
  exact ⟨lt_of_le_of_lt hcompl
      (hprod ▸ (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hp_lt),
    hsucc_ge, hstrict, hlt⟩

end HighProbabilityTreeBounds

section LowDensityReferenceBondBounds

/-- Explicit logarithmic exponent bounding the reference-space MPS factor `B = ⌊exp E⌋` from
`exists_fixed_bandwidth_low_energy_orthonormal_mps_basis` at deficit `v` and closeness `eps`.
ALVV, arXiv:1602.08828v2, `thm:al-ld` (lines 1096–1105) and `t:alg2` (lines 1869–1878). -/
noncomputable def ldBasisLogBound (K : ℝ) (L q rInner : ℕ) (etaLD v eps : ℝ) : ℝ :=
  let g := min (min v (etaLD / 2) / 6) 1
  let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
  let a := 16 + Real.log (1 / g) +
    Real.log (1024 * ((L : ℝ) + 1) * ((rInner : ℝ) + 1) / eps)
  K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) * (1 + Real.log a)

/-- Refinement closeness accuracy `delta'` from window top `x`, centered Hamiltonian norm `A0`,
and additive energy error `δ`, matching `Matrix.low_density_output_accuracy`. ALVV,
arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
noncomputable def ldOutputAccuracy (x A0 δ : ℝ) : ℝ :=
  let ρ := 3 * x / δ + 1
  min (1 / 2) (δ / (3 * ((1 + ρ) * A0 + x + δ + 1)))

/-- Generator-count envelope `M` for whole-chain root refinement at accuracy `delta'`.
ALVV, arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
noncomputable def ldRefinementGeneratorCount (Cr : ℝ) (q m count : ℕ) (w delta' : ℝ) : ℕ :=
  let mδ := m * 2 ^ Nat.clog 16 ⌈1 / delta'⌉₊
  let g := min w 1
  let ellδ : ℕ := ⌈Cr * (1 + Real.log (mδ : ℝ) + Real.log (1 / g)) ^ 2 / g⌉₊
  let Dδ := (mδ * ellδ ^ 2) ^ (22 * ellδ)
  max (q ^ (4 * ellδ)) (Dδ ^ (2 * Nat.clog 2 ⌈32 / delta'⌉₊) * count)

/-- Deterministic (sample-independent) open-MPS bond dimension bound `Bout` for the refined root
and its Ritz output vectors. ALVV, arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
noncomputable def ldRefinedOutputBond (Cr K : ℝ) (L q m count rInner rG : ℕ)
    (etaLD w v delta' : ℝ) : ℕ :=
  let DrefR := rInner * rG * ⌊Real.exp (ldBasisLogBound K L q rInner etaLD v (delta' / 48))⌋₊
  let M := ldRefinementGeneratorCount Cr q m count w delta'
  M * ⌈256 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (M : ℝ) / delta' ^ 2⌉₊

/-- For any Hermitian matrix `A` and `c ≥ 0`, the spectral span below `minEigenvalue A + c` is
nontrivial. -/
theorem spectralSpanLE_ne_bot_nonneg {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    Submodule.spectralSpanLE hA.eigenvectorBasis hA.eigenvalues (minEigenvalue hA + c) ≠ ⊥ := by
  obtain ⟨i, hi⟩ := minEigenvalue_achieved hA
  exact hA.spectralSpanLE_ne_bot_of_mem_spectrum
    (by simpa only [hi] using hA.eigenvalues_mem_spectrum_real i) (by linarith only [hc])

/-- For `E ≥ 0`, `⌊exp E⌋₊` is positive and its logarithm is at most `E`. -/
theorem one_le_floor_exp_and_log_le {E : ℝ} (hE : 0 ≤ E) :
    1 ≤ ⌊Real.exp E⌋₊ ∧ Real.log (⌊Real.exp E⌋₊ : ℝ) ≤ E := by
  have hf : 1 ≤ ⌊Real.exp E⌋₊ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_exp hE)
  exact ⟨hf, (Real.log_le_log (by exact_mod_cast Nat.zero_lt_one.trans_le hf)
    (Nat.floor_le (Real.exp_nonneg E))).trans_eq (Real.log_exp E)⟩

/-- If `B ≥ 1` satisfies `log B ≤ E`, then `B ≤ ⌊exp E⌋₊`. -/
theorem le_floor_exp_of_log_le {B : ℕ} {E : ℝ} (hB : 1 ≤ B)
    (hlog : Real.log (B : ℝ) ≤ E) : B ≤ ⌊Real.exp E⌋₊ :=
  Nat.le_floor ((Real.exp_log (by exact_mod_cast Nat.zero_lt_one.trans_le hB)).symm.trans_le
    (Real.exp_le_exp.mpr hlog))

private theorem ldBasisArgs_bounds {etaLD v eps : ℝ} {L q r : ℕ}
    (hLD : 0 < etaLD) (hv : 0 < v) (hq : 2 ≤ q) (heps0 : 0 < eps) (heps1 : eps ≤ 1) :
    let g := min (min v (etaLD / 2) / 6) 1
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
    let a := 16 + Real.log (1 / g) + Real.log (1024 * ((L : ℝ) + 1) * ((r : ℝ) + 1) / eps)
    0 < g ∧ 1 ≤ 1 / g ∧ 0 ≤ u ∧ 1 ≤ a := by
  intro g u a
  have hg : 0 < g := lt_min (div_pos (lt_min hv (by positivity)) (by norm_num)) (by norm_num)
  have hinv : 1 ≤ 1 / g :=
    (le_div_iff₀ hg).mpr (by simpa only [one_mul] using (min_le_right _ 1 : g ≤ 1))
  have harg : 1 ≤ 1024 * ((L : ℝ) + 1) * ((r : ℝ) + 1) / eps := by
    rw [one_le_div heps0]
    nlinarith only [heps1, Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) r]
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  exact ⟨hg, hinv, by dsimp only [u]; linarith [Real.log_nonneg hqR, Real.log_nonneg hinv],
    by dsimp only [a]; linarith [Real.log_nonneg hinv, Real.log_nonneg harg]⟩

private theorem ldBasisLogBound_nonneg {K etaLD v eps : ℝ} {L q rInner : ℕ}
    (hK : 0 < K) (hLD : 0 < etaLD) (hv : 0 < v) (hq : 2 ≤ q) (heps0 : 0 < eps)
    (heps1 : eps ≤ 1) : 0 ≤ ldBasisLogBound K L q rInner etaLD v eps := by
  set g : ℝ := min (min v (etaLD / 2) / 6) 1
  set u : ℝ := 1 + Real.log (q : ℝ) + Real.log (1 / g)
  set a : ℝ :=
    16 + Real.log (1 / g) + Real.log (1024 * ((L : ℝ) + 1) * ((rInner : ℝ) + 1) / eps)
  change 0 ≤ K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) * (1 + Real.log a)
  obtain ⟨hg, _, hu, ha⟩ := ldBasisArgs_bounds (L := L) (r := rInner) hLD hv hq heps0 heps1
  have _ := Real.log_nonneg ha; have _ := Real.rpow_nonneg (show 0 ≤ 1 / g by positivity) (1 / 4)
  have _ := Real.rpow_nonneg (show 0 ≤ a by linarith only [ha]) (3 / 4)
  positivity

private theorem ldBasisLogBound_mono {K1 K2 etaLD v1 v2 eps : ℝ} {L q r1 r2 : ℕ}
    (hK1 : 0 < K1) (hK12 : K1 ≤ K2) (hLD : 0 < etaLD) (hv1 : 0 < v1) (hv12 : v1 ≤ v2)
    (hq : 2 ≤ q) (hr12 : r1 ≤ r2) (heps0 : 0 < eps) (heps1 : eps ≤ 1) :
    ldBasisLogBound K1 L q r1 etaLD v2 eps ≤ ldBasisLogBound K2 L q r2 etaLD v1 eps := by
  set g1 : ℝ := min (min v1 (etaLD / 2) / 6) 1; set g2 : ℝ := min (min v2 (etaLD / 2) / 6) 1
  set u1 : ℝ := 1 + Real.log (q : ℝ) + Real.log (1 / g2)
  set u2 : ℝ := 1 + Real.log (q : ℝ) + Real.log (1 / g1)
  set a1 : ℝ :=
    16 + Real.log (1 / g2) + Real.log (1024 * ((L : ℝ) + 1) * ((r1 : ℝ) + 1) / eps)
  set a2 : ℝ :=
    16 + Real.log (1 / g1) + Real.log (1024 * ((L : ℝ) + 1) * ((r2 : ℝ) + 1) / eps)
  change K1 * (u1 ^ 3 / g2 + (1 / g2) ^ (1 / 4 : ℝ) * a1 ^ (3 / 4 : ℝ) * u1) *
      (1 + Real.log a1) ≤
    K2 * (u2 ^ 3 / g1 + (1 / g1) ^ (1 / 4 : ℝ) * a2 ^ (3 / 4 : ℝ) * u2) * (1 + Real.log a2)
  obtain ⟨hg1, _, hu2, ha2⟩ := ldBasisArgs_bounds (L := L) (r := r2) hLD hv1 hq heps0 heps1
  obtain ⟨hg2, _, hu1, ha1⟩ :=
    ldBasisArgs_bounds (L := L) (r := r1) hLD (lt_of_lt_of_le hv1 hv12) hq heps0 heps1
  have hg12 : g1 ≤ g2 :=
    min_le_min_right 1 (div_le_div_of_nonneg_right (min_le_min_right _ hv12) (by norm_num))
  have hinv12 : 1 / g2 ≤ 1 / g1 := one_div_le_one_div_of_le hg1 hg12
  have hu12 : u1 ≤ u2 := by dsimp only [u1, u2]; linarith [Real.log_le_log (by positivity) hinv12]
  have ha12 : a1 ≤ a2 := by
    have hrR : (r1 : ℝ) ≤ r2 := by exact_mod_cast hr12
    dsimp only [a1, a2]
    linarith [Real.log_le_log (by positivity) hinv12, Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (show 1024 * ((L : ℝ) + 1) * ((r1 : ℝ) + 1) ≤
        1024 * ((L : ℝ) + 1) * ((r2 : ℝ) + 1) by nlinarith [Nat.cast_nonneg (α := ℝ) L])
        heps0.le)]
  have hlog1 : 0 ≤ 1 + Real.log a1 := by linarith [Real.log_nonneg ha1]
  have ha1_pos : 0 < a1 := by linarith only [ha1]
  have hK2 : 0 ≤ K2 := hK1.le.trans hK12
  have _ : 0 ≤ (1 / g2) ^ (1 / 4 : ℝ) ∧ 0 ≤ a1 ^ (3 / 4 : ℝ) ∧
      0 ≤ (1 / g1) ^ (1 / 4 : ℝ) ∧ 0 ≤ a2 ^ (3 / 4 : ℝ) :=
    ⟨Real.rpow_nonneg (by positivity) _, Real.rpow_nonneg ha1_pos.le _,
      Real.rpow_nonneg (by positivity) _, Real.rpow_nonneg (by linarith only [ha2]) _⟩
  gcongr

/-- Upper bound on `log (a * b * c)` from `log c ≤ E` for positive integers `a, b, c`. -/
theorem log_mul_mul_le {a b c : ℕ} {E : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hE : Real.log (c : ℝ) ≤ E) :
    Real.log ((a * b * c : ℕ) : ℝ) ≤ Real.log (a : ℝ) + Real.log (b : ℝ) + E := by
  have h1 : (0 : ℝ) < a := by exact_mod_cast Nat.zero_lt_one.trans_le ha
  have h2 : (0 : ℝ) < b := by exact_mod_cast Nat.zero_lt_one.trans_le hb
  have h3 : (0 : ℝ) < c := by exact_mod_cast Nat.zero_lt_one.trans_le hc
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) h3.ne', Real.log_mul h1.ne' h2.ne']
  linarith only [hE]

/-- **Explicit logarithmic bound on the merge-tree reference bond.** For `etaLD > 0`,
`Dref = rG² · ⌊exp (ldBasisLogBound K' L q rG etaLD (3 w) 10⁻⁴)⌋` uniformly bounds
`1/10000`-accurate open-MPS reference subspaces for every level `1 ≤ Klev ≤ ⌈log₂ L⌉` and
satisfies `log Dref ≤ 2 log rG + Etree`. ALVV, arXiv:1602.08828v2, `thm:al-ld` and `t:alg2`. -/
theorem exists_ld_tree_reference_bond_log_bound (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (K' : ℝ), K ≤ K' →
      ∀ (L q : ℕ) (w : ℝ) (hq : 2 ≤ q), 0 < w →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let rG := Module.finrank ℂ (G etaLD)
      let Etree := ldBasisLogBound K' L q rG etaLD (3 * w) (1 / 10000)
      let Btree := ⌊Real.exp Etree⌋₊
      let Dref := rG ^ 2 * Btree
      1 ≤ Btree ∧ Real.log (Btree : ℝ) ≤ Etree ∧
        1 ≤ Dref ∧ Real.log (Dref : ℝ) ≤ 2 * Real.log (rG : ℝ) + Etree ∧
        ∀ Klev : ℕ, 1 ≤ Klev → Klev ≤ Nat.clog 2 L →
          ∃ Uref : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
            Submodule.IsCloseTo (1 / 10000) (G (etaLD - 3 * w * Klev)) Uref ∧
            Submodule.IsCloseTo (1 / 10000) Uref (G (etaLD - 3 * w * Klev)) ∧
            ∀ v ∈ Uref, IsOpenMPS L q Dref (fun x ↦ v x) := by
  classical
  obtain ⟨K, hK, hbasis⟩ := exists_fixed_bandwidth_low_energy_orthonormal_mps_basis etaLD hLD
  refine ⟨K, hK, ?_⟩
  intro K' hKK' L q w hq hw Φ h0 h1 config hRaw G rG Etree Btree Dref
  let : Nonempty (Fin L → Fin q) := config
  have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hLD.le)
  obtain ⟨hBtree, hlogBtree⟩ := one_le_floor_exp_and_log_le (show 0 ≤ Etree from
    ldBasisLogBound_nonneg (lt_of_lt_of_le hK hKK') hLD (by positivity) hq
      (by norm_num) (by norm_num))
  have hDref1 : 1 ≤ Dref := by
    simpa only [Dref, one_mul] using Nat.mul_le_mul (Nat.one_le_pow 2 rG hrG) hBtree
  have hlogDref : Real.log (Dref : ℝ) ≤ 2 * Real.log (rG : ℝ) + Etree := by
    have h := log_mul_mul_le hrG hrG hBtree hlogBtree
    rw [show rG * rG * Btree = Dref by dsimp only [Dref]; ring] at h; linarith only [h]
  refine ⟨hBtree, hlogBtree, hDref1, hlogDref, fun Klev hKlev _ ↦ ?_⟩
  have hKlevR : (1 : ℝ) ≤ Klev := by exact_mod_cast hKlev
  obtain ⟨BK, hBK, hlogBK, _, _, _, _, _, _, hVG, hGV, _, hMPS, _⟩ :=
    hbasis L q (3 * w * Klev) (by omega) (by positivity) Φ h0 h1
      (1 / 10000) (by norm_num) (by norm_num)
  have hrK : Module.finrank ℂ (G (etaLD - 3 * w * (Klev : ℝ))) ≤ rG :=
    Submodule.finrank_mono (Submodule.spectralSpanLE_mono_cutoff
      hRaw.eigenvectorBasis hRaw.eigenvalues (by nlinarith only [hw, hKlevR]))
  have hBK_le : BK ≤ Btree := le_floor_exp_of_log_le hBK
    (hlogBK.trans (ldBasisLogBound_mono hK hKK' hLD (by positivity)
      (by nlinarith only [hw, hKlevR]) hq (by with_reducible exact hrK) (by norm_num)
      (by norm_num)))
  have hbd : Module.finrank ℂ (G (etaLD - 3 * w * (Klev : ℝ))) * rG * BK ≤ Dref :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right rG hrK) hBK_le).trans_eq (by dsimp only [Dref]; ring)
  exact ⟨_, hGV, hVG, fun v hv' ↦ (hMPS v hv').mono (by with_reducible exact hbd)⟩

/-- Explicit polynomial and logarithmic upper bounds on the refined root MPS bond dimension
`Bout = M * ⌈256 * DrefR² * (L + 1) * M / delta'²⌉` in terms of `DrefR`, `L + 1`, `M`, and
`1 / delta'`. ALVV, arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
theorem refined_bond_polynomial_and_log_le {L M DrefR : ℕ} {delta' : ℝ}
    (hM : 1 ≤ M) (hDref : 1 ≤ DrefR) (hd0 : 0 < delta') (hd1 : delta' ≤ 1) :
    let Bout := M * ⌈256 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (M : ℝ) / delta' ^ 2⌉₊
    1 ≤ Bout ∧
      (Bout : ℝ) ≤ 257 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (M : ℝ) ^ 2 / delta' ^ 2 ∧
      Real.log (Bout : ℝ) ≤ Real.log 257 + 2 * Real.log (DrefR : ℝ) +
        Real.log ((L : ℝ) + 1) + 2 * Real.log (M : ℝ) + 2 * Real.log (1 / delta') := by
  intro Bout
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hDR : (1 : ℝ) ≤ DrefR := by exact_mod_cast hDref
  have hLR : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
  set Y : ℝ := (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (M : ℝ) / delta' ^ 2
  have hY : 1 ≤ Y := by
    dsimp only [Y]; rw [one_le_div (sq_pos_of_pos hd0)]
    have hD2 : (1 : ℝ) ≤ (DrefR : ℝ) ^ 2 := one_le_pow₀ hDR
    nlinarith only [hd0, hd1, one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hD2 hLR) hMR]
  have hXeq : 256 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (M : ℝ) / delta' ^ 2 = 256 * Y := by
    dsimp only [Y]; ring
  have hBout1 : 1 ≤ Bout := by
    simpa only [Bout, one_mul] using
      Nat.mul_le_mul hM (Nat.one_le_ceil_iff.mpr (by rw [hXeq]; linarith only [hY]))
  have hpoly : (Bout : ℝ) ≤
      257 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (M : ℝ) ^ 2 / delta' ^ 2 := by
    dsimp only [Bout]; rw [Nat.cast_mul, hXeq]
    exact (mul_le_mul_of_nonneg_left (show (⌈256 * Y⌉₊ : ℝ) ≤ 257 * Y by
      linarith only [Nat.ceil_lt_add_one (by linarith only [hY] : 0 ≤ 256 * Y), hY])
      (by linarith only [hMR])).trans_eq (by dsimp only [Y]; ring)
  refine ⟨hBout1, hpoly, ?_⟩
  have hDpos : (0 : ℝ) < DrefR := by linarith
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by linarith
  have hMpos : (0 : ℝ) < M := by linarith
  have hiPos : (0 : ℝ) < 1 / delta' := one_div_pos.mpr hd0
  refine (show Real.log (Bout : ℝ) ≤ Real.log (257 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) *
      (M : ℝ) ^ 2 * (1 / delta') ^ 2) by
    rw [show 257 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (M : ℝ) ^ 2 * (1 / delta') ^ 2 =
        257 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (M : ℝ) ^ 2 / delta' ^ 2 by field_simp]
    exact Real.log_le_log (by exact_mod_cast Nat.zero_lt_one.trans_le hBout1) hpoly).trans_eq ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; ring

end LowDensityReferenceBondBounds

section RootRefinementRitzBridge

/-- Deterministic (sample-independent) accuracy, reference-bond, and refined output MPS bond
bounds at window top `x`, margin `v`, and target additive error `δ`. ALVV, arXiv:1602.08828v2,
Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
def HasLDRefinedBondBounds {L q : ℕ} (Cr K : ℝ) (m count : ℕ) (etaLD w x v δ : ℝ)
    {Φ : ManyBody.BondInteraction L q} (h0 : ∀ i, 0 ≤ Φ.term i) (hq : 2 ≤ q) : Prop :=
  let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  let hRaw : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
    hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
  let rG := Module.finrank ℂ (G etaLD)
  let delta' := ldOutputAccuracy x ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
    (Φ.hamiltonian - (minEigenvalue hRaw : ℂ) • 1)‖ δ
  let rInner := Module.finrank ℂ (G x)
  let Eref := ldBasisLogBound K L q rInner etaLD v (delta' / 48)
  let Bref := ⌊Real.exp Eref⌋₊
  let DrefR := rInner * rG * Bref
  let M := ldRefinementGeneratorCount Cr q m count w delta'
  let Bout := ldRefinedOutputBond Cr K L q m count rInner rG etaLD w v delta'
  0 < delta' ∧ delta' < 1 ∧ 1 ≤ Bref ∧ Real.log (Bref : ℝ) ≤ Eref ∧ 1 ≤ DrefR ∧
    Real.log (DrefR : ℝ) ≤ Real.log (rInner : ℝ) + Real.log (rG : ℝ) + Eref ∧
    1 ≤ Bout ∧
    (Bout : ℝ) ≤ 257 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (M : ℝ) ^ 2 / delta' ^ 2 ∧
    Real.log (Bout : ℝ) ≤ Real.log 257 + 2 * Real.log (DrefR : ℝ) +
      Real.log ((L : ℝ) + 1) + 2 * Real.log (M : ℝ) + 2 * Real.log (1 / delta')

/-- Literal root refinement and orthonormal open-MPS Ritz extraction from a whole-chain root
subspace `S0`: yields a refined space `R` `delta'`-close to `G(x)` and `dim G(x)` pairwise
orthonormal Ritz vectors of open-MPS bond `≤ Bout` and energy `≤ E₀ + Eoff + δ`. ALVV,
arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
def HasLDRefinedRitzOutput {L q : ℕ} (Cr K : ℝ) (m count : ℕ) (etaLD w x v Eoff δ : ℝ)
    {Φ : ManyBody.BondInteraction L q} (h0 : ∀ i, 0 ≤ Φ.term i) (hq : 2 ≤ q)
    (S0 : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) : Prop :=
  let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  let hRaw : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
    hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
  let rG := Module.finrank ℂ (G etaLD)
  let delta' := ldOutputAccuracy x ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
    (Φ.hamiltonian - (minEigenvalue hRaw : ℂ) • 1)‖ δ
  let mδ := m * 2 ^ Nat.clog 16 ⌈1 / delta'⌉₊
  let ellδ : ℕ := ⌈Cr * (1 + Real.log (mδ : ℝ) + Real.log (1 / min w 1)) ^ 2 / min w 1⌉₊
  let Dδ := (mδ * ellδ ^ 2) ^ (22 * ellδ)
  let aδ := Nat.clog 2 ⌈32 / delta'⌉₊
  let rInner := Module.finrank ℂ (G x)
  let Bref := ⌊Real.exp (ldBasisLogBound K L q rInner etaLD v (delta' / 48))⌋₊
  let Bout := ldRefinedOutputBond Cr K L q m count rInner rG etaLD w v delta'
  let V := EuclideanSpace ℂ (interval L 0 L → Fin q)
  ∃ (R : Submodule ℂ V) (ψ : Fin rInner → EuclideanSpace ℂ (Fin L → Fin q)),
    ((L ≤ 4 * ellδ ∧ R = ⊤) ∨
      ∃ (B Nδ : ℕ) (Fδ : Fin Nδ → V →L[ℂ] V),
        1 ≤ B ∧ B ≤ Bref ∧ Nδ ≤ Dδ ^ 2 ∧
        let xiR := delta' / (16 * ((rInner * rG * B : ℕ) : ℝ) * Real.sqrt ((L : ℝ) + 1))
        R = intervalTrimSubspace L q 0 L xiR (fun k ↦
          (stdOrthonormalBasis ℂ ↥(⨆ y : Fin aδ → Fin Nδ,
            S0.map ((List.ofFn (fun j ↦ Fδ (y j))).prod : V →ₗ[ℂ] V) :
              Submodule ℂ V) k : V))) ∧
    Submodule.IsCloseTo delta' (nativeFullIntervalSpace L q R) (G x) ∧
    (∀ y ∈ nativeFullIntervalSpace L q R, IsOpenMPS L q Bout (fun z ↦ y z)) ∧
    Orthonormal ℂ ψ ∧
    (∀ i, ψ i ∈ (nativeFullIntervalSpace L q R).ritzSubspace
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hRaw) rInner) ∧
    (∀ i, IsOpenMPS L q Bout (fun z ↦ ψ i z)) ∧
    ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin Φ.hamiltonian (ψ i))).re ≤
      minEigenvalue hRaw + Eoff + δ

/-- Monotonicity of `HasLDRefinedRitzOutput` in the energy-offset cap `Eoff`. -/
private theorem hasLDRefinedRitzOutput_mono_energy {L q m count : ℕ}
    {Cr K etaLD w x v E1 E2 δ : ℝ} {Φ : ManyBody.BondInteraction L q}
    {h0 : ∀ i, 0 ≤ Φ.term i} {hq : 2 ≤ q}
    {S0 : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))}
    (h : HasLDRefinedRitzOutput Cr K m count etaLD w x v E1 δ h0 hq S0) (hE : E1 ≤ E2) :
    HasLDRefinedRitzOutput Cr K m count etaLD w x v E2 δ h0 hq S0 := by
  obtain ⟨R, ψ, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨R, ψ, h1, h2, h3, h4, h5, h6, fun i ↦ (h7 i).trans (by linarith only [hE])⟩

/-- **Deterministic root-refinement and Ritz-extraction bridge.** Given any whole-chain subspace
`S0` of dimension at most `count` that is `3/200`-close to `G(eta)` (`3 w ≤ eta ≤ etaLD`) and
`0 < δ < 1`, `exists_physical_ld_root_refinement` at `ldOutputAccuracy` followed by
`Matrix.exists_orthonormal_ritz_energy_le` establishes `HasLDRefinedBondBounds` and
`HasLDRefinedRitzOutput` with energy cap `E₀ + (eta - 3 w) + δ`. ALVV, arXiv:1602.08828v2,
Theorem `t:alg2`, lines 1869–1878. -/
theorem exists_ld_root_refinement_orthonormal_ritz_output (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ Cr K : ℝ, 100 ≤ Cr ∧ 19 + etaLD ≤ Cr ∧ 0 < K ∧
      ∀ (K' : ℝ), K ≤ K' →
      ∀ (L q m : ℕ) (w : ℝ) (hq : 2 ≤ q), q ≤ m → 0 < w →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      ∀ (eta : ℝ), 3 * w ≤ eta → eta ≤ etaLD →
      ∀ (count : ℕ) (δ : ℝ), 0 < δ → δ < 1 →
      let x := eta - 3 * w
      HasLDRefinedBondBounds Cr K' m count etaLD w x (etaLD - x) δ h0 hq ∧
      ∀ (S0 : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))),
        Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q S0) (G eta) →
        Module.finrank ℂ S0 ≤ count →
        HasLDRefinedRitzOutput Cr K' m count etaLD w x (etaLD - x) x δ h0 hq S0 := by
  classical
  obtain ⟨Cr, K, hCr, hCreta, hK, hrefine⟩ := exists_physical_ld_root_refinement etaLD hLD
  refine ⟨Cr, K, hCr, hCreta, hK, ?_⟩
  intro K' hKK' L q m w hq hqm hw Φ h0 h1 config hRaw G eta hbuffer hetaLD count δ hδ _hδ1 x
  let : Nonempty (Fin L → Fin q) := config
  have hx : 0 ≤ x := by dsimp only [x]; linarith only [hbuffer]
  set rG : ℕ := Module.finrank ℂ (G etaLD); set rInner : ℕ := Module.finrank ℂ (G x)
  set A0 : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
    (Φ.hamiltonian - (minEigenvalue hRaw : ℂ) • 1)‖
  set delta' : ℝ := ldOutputAccuracy x A0 δ
  obtain ⟨_, hd0, hd1, _⟩ :=
    Matrix.low_density_output_accuracy hx (norm_nonneg _ : 0 ≤ A0) hδ
  change 0 < delta' at hd0; change delta' < 1 at hd1
  have hrInner : 1 ≤ rInner :=
    Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hx)
  have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hLD.le)
  have hv_pos : 0 < etaLD - x := by dsimp only [x]; linarith only [hetaLD, hw]
  set Eref : ℝ := ldBasisLogBound K' L q rInner etaLD (etaLD - x) (delta' / 48)
  obtain ⟨hBref, hlogBref⟩ := one_le_floor_exp_and_log_le (show 0 ≤ Eref from
    ldBasisLogBound_nonneg (lt_of_lt_of_le hK hKK') hLD hv_pos hq
      (by positivity) (by linarith only [hd1]))
  set Bref : ℕ := ⌊Real.exp Eref⌋₊; set DrefR : ℕ := rInner * rG * Bref
  have hDrefR1 : 1 ≤ DrefR := by
    simpa only [DrefR, one_mul] using Nat.mul_le_mul (Nat.mul_le_mul hrInner hrG) hBref
  set M : ℕ := ldRefinementGeneratorCount Cr q m count w delta'
  obtain ⟨hBout1, hBout_poly, hBout_log⟩ :
      let Bout := ldRefinedOutputBond Cr K' L q m count rInner rG etaLD w (etaLD - x) delta'
      1 ≤ Bout ∧ (Bout : ℝ) ≤ 257 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (M : ℝ) ^ 2 / delta' ^ 2 ∧
        Real.log (Bout : ℝ) ≤ Real.log 257 + 2 * Real.log (DrefR : ℝ) +
          Real.log ((L : ℝ) + 1) + 2 * Real.log (M : ℝ) + 2 * Real.log (1 / delta') :=
    refined_bond_polynomial_and_log_le (L := L) (M := M)
      ((Nat.one_le_pow _ q (by omega)).trans (le_max_left _ _)) hDrefR1 hd0 hd1.le
  refine ⟨⟨hd0, hd1, by with_reducible exact hBref, by with_reducible exact hlogBref,
    by with_reducible exact hDrefR1,
    by with_reducible exact log_mul_mul_le hrInner hrG hBref hlogBref,
    by with_reducible exact hBout1, by with_reducible exact hBout_poly,
    by with_reducible exact hBout_log⟩, fun S0 hS0 hdim0 ↦ ?_⟩
  have hR := hrefine L q m w hq hqm hw Φ h0 h1 eta hbuffer hetaLD count S0
      (by with_reducible exact hS0) hdim0 delta' hd0 hd1.le
  obtain ⟨B, hB, hlogB, R, hdesc, hclose, _, hRMPS⟩ := hR
  replace hclose : Submodule.IsCloseTo delta' (nativeFullIntervalSpace L q R) (G x) := by
    with_reducible exact hclose
  have hB_le : B ≤ Bref := le_floor_exp_of_log_le hB (hlogB.trans (ldBasisLogBound_mono
    hK hKK' hLD hv_pos le_rfl hq (by with_reducible exact le_rfl) (by positivity)
    (by linarith only [hd1])))
  have hRnMPS : ∀ y ∈ nativeFullIntervalSpace L q R,
      IsOpenMPS L q (ldRefinedOutputBond Cr K' L q m count rInner rG etaLD w (etaLD - x) delta')
        (fun z ↦ y z) := by
    have hDle : ((rInner * rG * B : ℕ) : ℝ) ≤ ((rInner * rG * Bref : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left (rInner * rG) hB_le
    have hbond : ldRefinementGeneratorCount Cr q m count w delta' *
        ⌈256 * ((rInner * rG * B : ℕ) : ℝ) ^ 2 * ((L : ℝ) + 1) *
          (ldRefinementGeneratorCount Cr q m count w delta' : ℝ) / delta' ^ 2⌉₊ ≤
        ldRefinedOutputBond Cr K' L q m count rInner rG etaLD w (etaLD - x) delta' :=
      Nat.mul_le_mul_left M (Nat.ceil_mono (by gcongr))
    dsimp only [ldRefinementGeneratorCount] at hbond
    rintro _ ⟨y, hy, rfl⟩; exact (hRMPS y hy).mono (by with_reducible exact hbond)
  have hritz := Matrix.exists_orthonormal_ritz_energy_le hRaw hx hδ (nativeFullIntervalSpace L q R)
  have hclose' := hclose
  dsimp only [delta', ldOutputAccuracy] at hclose'
  obtain ⟨ψ, hψ, hψmem, hψE⟩ := hritz (by with_reducible exact hclose')
  have hψR (i) : ψ i ∈ nativeFullIntervalSpace L q R :=
    Submodule.ritzSubspace_le _ _ _ (hψmem i)
  unfold HasLDRefinedRitzOutput
  with_reducible refine ⟨R, ψ, hdesc.imp id (fun ⟨Nδ, Fδ, hNδ, hR⟩ ↦ ?_), hclose, hRnMPS, hψ,
      hψmem, fun i ↦ hRnMPS (ψ i) (hψR i), hψE⟩
  with_reducible exact ⟨B, Nδ, Fδ, hB, hB_le, hNδ, hR⟩

/-- Both halves of an interval of length `n ≥ 2` strictly decrease `Nat.clog 2`. -/
private theorem clog_half_lt {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 (n / 2) + 1 ≤ Nat.clog 2 n ∧ Nat.clog 2 (n - n / 2) + 1 ≤ Nat.clog 2 n := by
  have hrec := Nat.clog_of_two_le (by norm_num : 1 < 2) hn
  exact ⟨by rw [hrec]; exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1,
    by rw [hrec, show n - n / 2 = (n + 2 - 1) / 2 by omega]⟩

/-- Monotonicity of the sampling failure envelope in the target dimension exponent. -/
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

/-- Canonical low-density merge tree with explicit logarithmic reference-bond bound
`Dref = rG² · ⌊exp Etree⌋`, unconditional node dimension bound `count`, Borel viability event
`Good` of failure at most `(L - 1) β` and probability at least `1 - (L - 1) β`, and a post-tree
conclusion `P` at every per-merge failure rate `0 < β < 1`. ALVV, arXiv:1602.08828v2,
Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
def HasLDCanonicalTreeWithExplicitRef {L q : ℕ} (C K : ℝ) (m : ℕ) (etaLD w : ℝ)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (hq : 2 ≤ q)
    (P : (Dref : ℕ) → (beta : ℝ) → 0 < beta → beta < 1 → (count : ℕ) →
      (Good : Set (IntervalSamplingChoices L q)) →
      (S0 : IntervalSamplingChoices L q →
        Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) → Prop) : Prop :=
  let mi := 4 * m
  let g := min w 1
  let u := 1 + Real.log (mi : ℝ) + Real.log (1 / g)
  let ell : ℕ := ⌈C * u ^ 2 / g⌉₊
  let D := (mi * ell ^ 2) ^ (22 * ell)
  let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  let hRaw : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
    hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
  let rG := Module.finrank ℂ (G etaLD)
  ∃ _hell : 21 ≤ ell,
    Real.log (D : ℝ) ≤ 22 * (C + 1) * (6 + 2 * Real.log (C + 1)) / g * u ^ 3 ∧
    let width := 4 * ell
    let hwidth : 1 ≤ width := by omega
    let target := fun p r : ℕ ↦ G (etaLD - 3 * w * Nat.clog 2 (r - p))
    ∃ (N : LongIntervalIndex L width → ℕ)
      (F : ∀ J : LongIntervalIndex L width,
        Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
          EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)),
      (∀ J, N J ≤ D ^ 2) ∧
      let Etree := ldBasisLogBound K L q rG etaLD (3 * w) (1 / 10000)
      let Btree := ⌊Real.exp Etree⌋₊
      let Dref := rG ^ 2 * Btree
      1 ≤ Btree ∧ Real.log (Btree : ℝ) ≤ Etree ∧
      1 ≤ Dref ∧ Real.log (Dref : ℝ) ≤ 2 * Real.log (rG : ℝ) + Etree ∧
      let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
      ∀ beta : ℝ, (hbeta0 : 0 < beta) → (hbeta1 : beta < 1) →
      let A := 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)
      let s := Nat.ceil (4096 * (rG : ℝ) * A)
      let count := D ^ 6 * s ^ 3
      let power := Nat.clog D (D ^ 2 * s)
      let Good := canonicalWordTrimTreeGoodOfTargets hwidth N F power s xi target (3 / 200)
      (s : ℝ) ≤ 4097 * (rG : ℝ) * A ∧
      (∀ (U : IntervalSamplingChoices L q) (p r : ℕ), p ≤ r → r ≤ L →
        Module.finrank ℂ (balancedIntervalSpace (canonicalWordTrimOperation N F power s xi U)
          width hwidth p r) ≤ count) ∧
      MeasurableSet Good ∧
      intervalSamplingMeasure L q Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ∧
      1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta ≤
        intervalSamplingMeasure L q Good ∧
      P Dref beta hbeta0 hbeta1 count Good (fun U ↦
        balancedIntervalSpace (canonicalWordTrimOperation N F power s xi U) width hwidth 0 L)

/-- High-probability (`> 1 - 1 / L`) Borel success event and Ritz output at `β = 1 / L²`
preserving the full canonical merge tree (`HasLDCanonicalTreeWithExplicitRef`), its root
`balancedIntervalSpace ... 0 L`, its node-count formula `count = D⁶ s³`, refined bond bounds,
and per-sample `HasLDRefinedRitzOutput` at window top `x`, margin `v`, and energy offset `Eoff`.
ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
def HasLDCanonicalTreeHighProbOutput {L q : ℕ} (C Cr K : ℝ) (m : ℕ) (etaLD w x v Eoff : ℝ)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (hq : 2 ≤ q) : Prop :=
  HasLDCanonicalTreeWithExplicitRef C K m etaLD w Φ h0 hq
    (fun _ beta _ _ count Good S0 ↦
      beta = 1 / (L : ℝ) ^ 2 →
        intervalSamplingMeasure L q Goodᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
        1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (L : ℝ) ^ 2) ≤
          intervalSamplingMeasure L q Good ∧
        1 - ENNReal.ofReal (1 / (L : ℝ)) < intervalSamplingMeasure L q Good ∧
        1 - 1 / (L : ℝ) < (intervalSamplingMeasure L q).real Good ∧
        ∀ δ : ℝ, 0 < δ → δ < 1 →
          HasLDRefinedBondBounds Cr K m count etaLD w x v δ h0 hq ∧
          ∀ U ∈ Good, HasLDRefinedRitzOutput Cr K m count etaLD w x v Eoff δ h0 hq (S0 U))

/-- Specializes a canonical merge-tree output theorem to the high-probability (`β = 1 / L²`)
event while retaining all canonical-tree witnesses and `count = D⁶ s³`. -/
private theorem high_prob_of_tree_output {L q m : ℕ} {C Cr K etaLD w x v Eoff : ℝ}
    {Φ : ManyBody.BondInteraction L q} {h0 : ∀ i, 0 ≤ Φ.term i} {hq : 2 ≤ q}
    (hL : 2 ≤ L) {P} (htree : HasLDCanonicalTreeWithExplicitRef C K m etaLD w Φ h0 hq P)
    (hP : ∀ Dref beta hbeta0 hbeta1 count Good S0, P Dref beta hbeta0 hbeta1 count Good S0 →
      ∀ δ, 0 < δ → δ < 1 → HasLDRefinedBondBounds Cr K m count etaLD w x v δ h0 hq ∧
        ∀ U ∈ Good, HasLDRefinedRitzOutput Cr K m count etaLD w x v Eoff δ h0 hq (S0 U)) :
    HasLDCanonicalTreeHighProbOutput C Cr K m etaLD w x v Eoff Φ h0 hq := by
  obtain ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, hbeta⟩ := htree
  refine ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, fun beta h0b h1b ↦ ?_⟩
  obtain ⟨hs, hfin, hMeas, hCompl, hSucc, hOut⟩ := hbeta beta h0b h1b
  refine ⟨hs, hfin, hMeas, hCompl, hSucc, fun hbeq ↦ ?_⟩
  subst hbeq
  obtain ⟨hComplLt, hSuccGe, hSuccLt, hRealLt⟩ :=
    one_sub_inv_lt_probMeasure_of_inv_sq_compl_le (intervalSamplingMeasure L q) hL hMeas hCompl
  exact ⟨hComplLt, hSuccGe, hSuccLt, hRealLt, hP _ _ _ _ _ _ _ hOut⟩

/-- **Probabilistic low-density canonical merge tree with explicit reference bounds and
Borel-event Ritz output.** Under `3 w (⌈log₂ L⌉ + 1) ≤ etaLD`, the canonical tree satisfies
`HasLDCanonicalTreeWithExplicitRef` with `HasLDRefinedBondBounds` and, for every `U ∈ Good` and
`0 < δ < 1`, root closeness to `G(etaLD - 3 w ⌈log₂ L⌉)` and `HasLDRefinedRitzOutput` at
`x = etaLD - 3 w (⌈log₂ L⌉ + 1)` with energy cap `E₀ + x + δ`. ALVV, arXiv:1602.08828v2,
Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
theorem exists_physical_ld_canonical_tree_output (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ C Cr K : ℝ, 100 ≤ C ∧ 19 + etaLD ≤ C ∧ 100 ≤ Cr ∧ 0 < K ∧
      ∀ (L q m : ℕ) (w : ℝ) (hq : 2 ≤ q), q ≤ m → 0 < w →
      3 * w * ((Nat.clog 2 L : ℝ) + 1) ≤ etaLD →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let eta := etaLD - 3 * w * Nat.clog 2 L
      let x := eta - 3 * w
      HasLDCanonicalTreeWithExplicitRef C K m etaLD w Φ h0 hq
        (fun _ _ _ _ count Good S0 ↦
          ∀ δ : ℝ, 0 < δ → δ < 1 →
          HasLDRefinedBondBounds Cr K m count etaLD w x (etaLD - x) δ h0 hq ∧
          ∀ U ∈ Good,
            Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q (S0 U)) (G eta) ∧
            HasLDRefinedRitzOutput Cr K m count etaLD w x (etaLD - x) x δ h0 hq (S0 U)) := by
  classical
  obtain ⟨C, hC, hCeta, hlong⟩ :=
    exists_fixed_bandwidth_long_interval_dyadic_low_energy_word_family etaLD hLD
  obtain ⟨Ktree, hKtree, htreeRef⟩ := exists_ld_tree_reference_bond_log_bound etaLD hLD
  obtain ⟨Cr, Kref, hCr, _, hKref, hrefRitz⟩ :=
    exists_ld_root_refinement_orthonormal_ritz_output etaLD hLD
  let K : ℝ := max Ktree Kref
  refine ⟨C, Cr, K, hC, hCeta, hCr, lt_of_lt_of_le hKtree (le_max_left _ _), ?_⟩
  intro L q m w hq hqm hw hdepth2 Φ h0 h1 config hRaw G eta x
  let : Nonempty (Fin L → Fin q) := config
  unfold HasLDCanonicalTreeWithExplicitRef
  intro mi g u ell D _ _ _ rG
  have hfamily (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) := by
    have hfam := hlong L q m p r 2 w hq hqm hpr hrL hw Φ h0 h1
    rwa [show m * 2 ^ 2 = mi by dsimp only [mi]; ring,
      show (1 / 200 : ℝ) / 2 ^ (4 * 2) = 1 / 51200 by norm_num] at hfam
  obtain ⟨hell, hlogD, -⟩ := hfamily 0 0 le_rfl (Nat.zero_le L)
  refine ⟨hell, hlogD, ?_⟩
  intro width hwidth target
  have hell1 : 1 ≤ ell := (by decide : 1 ≤ 21).trans hell
  have hqmi : q ≤ mi := hqm.trans (by dsimp only [mi]; omega)
  have hmi2 : 2 ≤ mi := hq.trans hqmi
  have hD : 2 ≤ D := Nat.one_lt_pow (by omega : 22 * ell ≠ 0) (by
    have hbase : 2 ≤ mi * ell ^ 2 := hmi2.trans
      (by simpa only [mul_one] using Nat.mul_le_mul_left mi (Nat.one_le_pow 2 ell hell1))
    omega)
  choose N F hN hwords using fun J : LongIntervalIndex L width ↦
    ((hfamily J.val.1 J.val.2 J.property.1 J.property.2.1).2.2 J.property.2.2)
  refine ⟨N, F, hN, ?_⟩
  intro Etree Btree Dref
  have hGmono {a b : ℝ} (hab : a ≤ b) : G a ≤ G b :=
    Submodule.spectralSpanLE_mono_cutoff hRaw.eigenvectorBasis hRaw.eigenvalues (by linarith)
  have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hLD.le)
  obtain ⟨hBtree, hlogBtree, hDref, hlogDref, hUref⟩ :=
    htreeRef K (le_max_left _ _) L q w hq hw Φ h0 h1
  with_reducible refine ⟨hBtree, hlogBtree, hDref, hlogDref, ?_⟩
  replace hDref : 1 ≤ Dref := by with_reducible exact hDref
  intro xi beta hbeta hbeta1 A s count power Good
  obtain ⟨hs, hscount, htail, hfailure⟩ :=
    Real.viable_node_uniform_sampling_size hD hrG hbeta hbeta1.le
  have hxi :=
    (Real.viable_node_trimming_radius_budget (L := L) (cuts := 0) (Nat.zero_le L) hDref).1
  have hxi1 : xi ≤ 1 := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
    have hprod := one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hDref : (1 : ℝ) ≤ Dref)
      (Real.one_le_sqrt.mpr hL1)
    dsimp only [xi]; exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hprod])
  have hleaf : q ^ width ≤ count := Nat.viable_tree_leaf_count_le hqmi hmi2 hell1 hs
  have hcount : D ^ (2 * power) * s ≤ count := by
    rw [Nat.mul_comm 2 power, pow_mul]; exact (Nat.viable_node_power_bounds hD hs).2.2.2
  have hfinrank := finrank_balancedIntervalSpace_canonicalWordTrimOperation_le hwidth (by omega)
    N F hN hxi.le (by with_reducible exact hxi1) (by with_reducible exact hleaf)
    (by with_reducible exact hcount)
  have hGoodMeas : MeasurableSet Good :=
    measurableSet_canonicalWordTrimTreeGoodOfTargets hwidth N F power s xi target (3 / 200)
  have hGoodCompl : intervalSamplingMeasure L q Goodᶜ ≤
      ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta := by
    apply intervalSamplingMeasure_canonicalWordTrimTreeGoodOfTargets_compl_le hwidth (by omega) N F
      hN hxi.le (by with_reducible exact hxi1) (by with_reducible exact hleaf)
      (by with_reducible exact hcount) target (by norm_num)
    intro J; obtain ⟨⟨p, r⟩, hpr, hrL, hlongJ⟩ := J; dsimp only
    intro hpk hkr S1 S2 hS1 hS2 hd1 hd2
    obtain ⟨hleft, hright⟩ := clog_half_lt (n := r - p) (by omega)
    obtain ⟨Klev, hKlev⟩ : ∃ Klev, Nat.clog 2 (r - p) = Klev + 1 :=
      ⟨Nat.clog 2 (r - p) - 1, by omega⟩
    have hKL' : Klev + 1 ≤ Nat.clog 2 L := by
      have := Nat.clog_mono_right 2 (show r - p ≤ L by omega); omega
    let etaJ := etaLD - 3 * w * Klev
    have hbuffer : 3 * w ≤ etaJ := by
      have : ((Klev : ℝ) + 1) ≤ Nat.clog 2 L := by exact_mod_cast hKL'
      dsimp only [etaJ]; nlinarith only [hdepth2, this, hw]
    have hetaLD : etaJ ≤ etaLD := by
      dsimp only [etaJ]; nlinarith only [hw, Nat.cast_nonneg (α := ℝ) Klev]
    have hchild (a b : ℕ) (hab : Nat.clog 2 (b - a) + 1 ≤ Nat.clog 2 (r - p)) :
        G etaJ ≤ target a b := by
      have h := @hGmono etaJ (etaLD - 3 * w * Nat.clog 2 (b - a)) (by
        have hle : (Nat.clog 2 (b - a) : ℝ) ≤ Klev := by exact_mod_cast (by omega : _ ≤ Klev)
        dsimp only [etaJ]; nlinarith only [hle, hw])
      with_reducible exact h
    have hS1' := hS1.of_target_le (Submodule.map_mono (hchild p (p + (r - p) / 2)
      (by simpa only [Nat.add_sub_cancel_left] using hleft)))
    have hS2' := hS2.of_target_le (Submodule.map_mono (hchild (p + (r - p) / 2) r
      (by simpa only [show r - (p + (r - p) / 2) = (r - p) - (r - p) / 2 by omega]
        using hright)))
    obtain ⟨Tlo, Thi, Delta, _, hupper, hlower, hDelta, htrade, himprove⟩ :=
      hwords ⟨(p, r), hpr, hrL, hlongJ⟩ etaJ hbuffer hetaLD
    let RC := Entropy.regionTensorCoordinates q (interval L p r)
    have hbad := rankUnitaryHaar_canonical_interval_word_image_failure_le_of_nested hpk hkr hD hs
      (G etaJ) (G (etaJ - 3 * w)) Thi Tlo
      (spectralSpanLE_ne_bot_nonneg hRaw (by linarith only [hbuffer, hw]))
      (by norm_num) hupper (by simpa only [G, add_sub_assoc] using hlower) hDelta.le htrade
      (F ⟨(p, r), hpr, hrL, hlongJ⟩) (fun a S delta hS hdelta ↦ by
        rw [Entropy.regionTensorCoordinates_eq_exteriorFirst] at hS ⊢
        exact (himprove a S delta hS hdelta).2) S1 S2 hS1' hS2' hd1 hd2
    have hdimThi : Module.finrank ℂ (Thi.map RC.toLinearEquiv.toLinearMap) ≤ rG := by
      rw [LinearEquiv.finrank_map_eq]
      have hThi := hupper.finrank_le (by norm_num)
      have hGle := Submodule.finrank_mono (hGmono hetaLD)
      with_reducible exact hThi.trans hGle
    refine (measure_mono ?_).trans (hbad.trans (ENNReal.ofReal_le_ofReal
      (((sampling_failure_mono hdimThi).trans (hfailure _
        (((finrank_adjacentIntervalMerge_le hpk hkr S1 S2).trans
          (Nat.mul_le_mul hd1 hd2)).trans_eq (by ring)))).trans htail)))
    intro v hfail himage; apply hfail
    have hratio : (1024 / 9 : ℝ) * (1 / 100000) / (s : ℝ) ^ 2 ≤
        (1024 / 9 : ℝ) * (1 / 100000) := by
      have : (1 : ℝ) ≤ (s : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hs)
      exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    obtain ⟨Uref, hGU, hUG, hUMPS⟩ := hUref (Klev + 1) (by omega) hKL'
    replace hGU : Submodule.IsCloseTo (1 / 10000)
        (G (etaLD - 3 * w * ((Klev + 1 : ℕ) : ℝ))) Uref := by
      with_reducible exact hGU
    replace hUG : Submodule.IsCloseTo (1 / 10000) Uref
        (G (etaLD - 3 * w * ((Klev + 1 : ℕ) : ℝ))) := by
      with_reducible exact hUG
    replace hUMPS : ∀ v ∈ Uref, IsOpenMPS L q Dref (fun x ↦ v x) := by
      with_reducible exact hUMPS
    rw [show etaLD - 3 * w * ((Klev + 1 : ℕ) : ℝ) = etaJ - 3 * w by
      dsimp only [etaJ]; push_cast; ring] at hGU hUG
    have hsmall : Submodule.IsViable (1 / 400 : ℝ)
        (⨆ i, (canonicalIntervalRangeSample L q p r s
          (adjacentIntervalMerge L q p (p + (r - p) / 2) r hpk hkr S1 S2) v).map
            (wordFamily (F ⟨(p, r), hpr, hrL, hlongJ⟩) power i).toLinearMap)
        ((G (etaJ - 3 * w)).map RC.toLinearEquiv.toLinearMap) := by
      rw [iSup_map_wordFamily]; exact Submodule.IsCloseTo.of_le himage (by linarith only [hratio])
    have hT : G (etaJ - 3 * w) = target p r :=
      congrArg G (by dsimp only [etaJ]; rw [hKlev]; push_cast; ring)
    unfold canonicalSampledIntervalWordTrim intervalFamilyTrimStep; dsimp only; rw [← hT]
    exact Submodule.IsCloseTo.of_le (isViable_intervalTrimSubspace_of_reference hDref
      (by norm_num : (0 : ℝ) ≤ 1 / 10000) (by norm_num : (0 : ℝ) ≤ 1 / 400) hxi hGU hUG
      hUMPS _ hsmall) (by linarith only [(Real.viable_node_trimming_radius_budget (L := L)
        (D := Dref) (show r - p - 1 ≤ L by omega) hDref).2])
  refine ⟨by with_reducible exact hscount, by with_reducible exact hfinrank,
    by with_reducible exact hGoodMeas, by with_reducible exact hGoodCompl,
    one_sub_le_probMeasure_of_compl_le (intervalSamplingMeasure L q) hGoodMeas hGoodCompl,
    fun δ hδ hδ1 ↦ ?_⟩
  obtain ⟨hBounds, hritz⟩ := hrefRitz K (le_max_right _ _) L q m w hq hqm hw Φ h0 h1 eta
    (by dsimp only [eta]; nlinarith only [hdepth2, hw, Nat.cast_nonneg (α := ℝ) (Nat.clog 2 L)])
    (by dsimp only [eta]; nlinarith only [hw, Nat.cast_nonneg (α := ℝ) (Nat.clog 2 L)])
    count δ hδ hδ1
  refine ⟨hBounds, fun U hU ↦ ?_⟩
  have hS0close := (isViable_fullInterval_iff_isCloseTo _ (G eta)).mp
    (by simpa only [target, Nat.sub_zero] using hU.1)
  exact ⟨hS0close, hritz _ hS0close (hfinrank U 0 L (Nat.zero_le L) le_rfl)⟩

/-- **Exact-margin probabilistic output (`dim G(etaLD - μ)` states, arbitrary `0 < β < 1`).**
With `w = μ / (3 (⌈log₂ L⌉ + 1))`, every `U ∈ Good` (`μ(Good) ≥ 1 - (L - 1) β`) yields
`dim G(etaLD - μ)` orthonormal open-MPS Ritz vectors of bond `≤ Bout` and energy at most
`E₀ + (etaLD - μ) + δ`. ALVV, arXiv:1602.08828v2, `t:alg2`, lines 1869–1878. -/
theorem exists_physical_ld_canonical_tree_output_exact_margin (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ C Cr K : ℝ, 100 ≤ C ∧ 19 + etaLD ≤ C ∧ 100 ≤ Cr ∧ 0 < K ∧
      ∀ (L q m : ℕ) (μ : ℝ) (hq : 2 ≤ q), q ≤ m → 0 < μ → μ ≤ etaLD →
      let w : ℝ := μ / (3 * ((Nat.clog 2 L : ℝ) + 1))
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i),
        (∀ i, Φ.term i ≤ 1) →
      HasLDCanonicalTreeWithExplicitRef C K m etaLD w Φ h0 hq
        (fun _ _ _ _ count Good S0 ↦
          ∀ δ : ℝ, 0 < δ → δ < 1 →
          HasLDRefinedBondBounds Cr K m count etaLD w (etaLD - μ) μ δ h0 hq ∧
          ∀ U ∈ Good,
            HasLDRefinedRitzOutput Cr K m count etaLD w (etaLD - μ) μ (etaLD - μ) δ h0 hq
              (S0 U)) := by
  obtain ⟨C, Cr, K, hC, hCeta, hCr, hK, hout⟩ :=
    exists_physical_ld_canonical_tree_output etaLD hLD
  refine ⟨C, Cr, K, hC, hCeta, hCr, hK, ?_⟩
  intro L q m μ hq hqm hμ hμLD w Φ h0 h1
  have hK1 : (0 : ℝ) < (Nat.clog 2 L : ℝ) + 1 := by positivity
  have hw_eq : 3 * w * ((Nat.clog 2 L : ℝ) + 1) = μ := by dsimp only [w]; field_simp [hK1.ne']
  have hwin : etaLD - 3 * w * (Nat.clog 2 L : ℝ) - 3 * w = etaLD - μ := by linarith only [hw_eq]
  have hv_eq : etaLD - (etaLD - μ) = μ := by ring
  have hdepth1 : 3 * w * ((Nat.clog 2 L : ℝ) + 1) ≤ etaLD := by linarith only [hw_eq, hμLD]
  obtain ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, hbeta⟩ :=
    hout L q m w hq hqm (by dsimp only [w]; positivity) hdepth1 Φ h0 h1
  refine ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, fun beta h0b h1b ↦ ?_⟩
  obtain ⟨hs, hfin, hMeas, hCompl, hSucc, hOut⟩ := hbeta beta h0b h1b
  refine ⟨hs, hfin, hMeas, hCompl, hSucc, fun δ hδ hδ1 ↦ ?_⟩
  obtain ⟨hBounds, hGood⟩ := hOut δ hδ hδ1
  rw [hwin, hv_eq] at hBounds
  exact ⟨hBounds, fun U hU ↦ by have h := (hGood U hU).2; rwa [hwin, hv_eq] at h⟩

/-- **High-probability (`> 1 - 1 / L`) low-density canonical merge-tree output.** Instantiating
`β = 1 / L²` (`L ≥ 2`) yields `HasLDCanonicalTreeHighProbOutput` with `dim G(etaLD - μ)`
orthonormal open-MPS Ritz vectors of energy `≤ E₀ + (etaLD - μ) + δ` (measure `> 1 - 1 / L`).
ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
theorem exists_physical_ld_canonical_tree_output_high_prob (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ C Cr K : ℝ, 100 ≤ C ∧ 19 + etaLD ≤ C ∧ 100 ≤ Cr ∧ 0 < K ∧
      ∀ (L q m : ℕ) (μ : ℝ) (_hL : 2 ≤ L) (hq : 2 ≤ q), q ≤ m → 0 < μ → μ ≤ etaLD →
      let w : ℝ := μ / (3 * ((Nat.clog 2 L : ℝ) + 1))
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i),
        (∀ i, Φ.term i ≤ 1) →
      HasLDCanonicalTreeHighProbOutput C Cr K m etaLD w (etaLD - μ) μ (etaLD - μ) Φ h0 hq := by
  obtain ⟨C, Cr, K, hC, hCeta, hCr, hK, hexact⟩ :=
    exists_physical_ld_canonical_tree_output_exact_margin etaLD hLD
  refine ⟨C, Cr, K, hC, hCeta, hCr, hK, ?_⟩
  intro L q m μ hL hq hqm hμ hμLD w Φ h0 h1
  exact high_prob_of_tree_output hL (hexact L q m μ hq hqm hμ hμLD Φ h0 h1)
    (fun _ _ _ _ _ _ _ h ↦ h)

/-- **High-probability (`> 1 - 1 / L`) output with the source buffer `w = μ / (3 log L)`.**
Instantiating `w = μ / (3 log L)` and `β = 1 / L²` (`L ≥ 2`) yields
`HasLDCanonicalTreeHighProbOutput` with energy `≤ E₀ + (etaLD - μ) + δ` via
`source_buffer_le_window_shortening`. ALVV, arXiv:1602.08828v2, `t:alg2`, lines 1869–1878. -/
theorem exists_physical_ld_canonical_tree_output_source_buffer_high_prob
    (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ C Cr K : ℝ, 100 ≤ C ∧ 19 + etaLD ≤ C ∧ 100 ≤ Cr ∧ 0 < K ∧
      ∀ (L q m : ℕ) (μ : ℝ) (_hL : 2 ≤ L) (hq : 2 ≤ q), q ≤ m → 0 < μ →
      μ * ((Nat.clog 2 L : ℝ) + 1) ≤ etaLD * Real.log L →
      let w : ℝ := μ / (3 * Real.log L)
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i),
        (∀ i, Φ.term i ≤ 1) →
      let x := (etaLD - 3 * w * Nat.clog 2 L) - 3 * w
      HasLDCanonicalTreeHighProbOutput C Cr K m etaLD w x (etaLD - x) (etaLD - μ) Φ h0 hq := by
  obtain ⟨C, Cr, K, hC, hCeta, hCr, hK, hout⟩ :=
    exists_physical_ld_canonical_tree_output etaLD hLD
  refine ⟨C, Cr, K, hC, hCeta, hCr, hK, ?_⟩
  intro L q m μ hL hq hqm hμ hμLD w Φ h0 h1 x
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hdepth1 : 3 * w * ((Nat.clog 2 L : ℝ) + 1) ≤ etaLD := by
    rw [show 3 * w * ((Nat.clog 2 L : ℝ) + 1) =
        μ * ((Nat.clog 2 L : ℝ) + 1) / Real.log L by dsimp only [w]; field_simp [hlogL.ne'],
      div_le_iff₀ hlogL]
    exact hμLD
  exact high_prob_of_tree_output hL (hout L q m w hq hqm (by dsimp only [w]; positivity)
    hdepth1 Φ h0 h1) (fun _ _ _ _ _ _ _ hOut δ hδ hδ1 ↦
      let ⟨hBounds, hGood⟩ := hOut δ hδ hδ1
      ⟨hBounds, fun U hU ↦ hasLDRefinedRitzOutput_mono_energy (hGood U hU).2 (by
        have hbuf := source_buffer_le_window_shortening hL hμ.le
        dsimp only [x, w]; linarith only [hbuf])⟩)

end RootRefinementRitzBridge

end TNLean.MPS.AreaLaw.ALVV
