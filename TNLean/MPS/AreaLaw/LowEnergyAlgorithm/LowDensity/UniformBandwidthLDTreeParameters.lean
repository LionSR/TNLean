/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Models
public import TNLean.MPS.Tensor.VaryingBond.OpenMPS
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLowDensityApproximation
import QICLean.Spectral.LowEnergy.Coordinates
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank

/-!
# Bandwidth-uniform reference bonds and scalar helpers for low-density trees

Using the bandwidth-uniform approximate orthonormal MPS basis from
`UniformBandwidthLowDensityApproximation`, one universal constant `K > 0` chosen before
`etaLD > 0` controls the merge-tree reference bond `Dref = rG² · ⌊exp Etree⌋` with
additive-bandwidth logarithmic exponent `Etree = uniformLDBasisLogBound K' L q rG etaLD (3 w) 10⁻⁴`,
together with the scalar accuracy and bond-growth helpers used by raw Chebyshev refinement,
soft-`Generate` merge trees, and the low-density query-program stack.

Source: ALVV, arXiv:1602.08828v2, Theorems `thm:al-ld` (lines 1096–1105) and `t:alg2`
(lines 1869–1878).
-/

@[expose] public section

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw Matrix

section UniformRefinementDefinitions

/-- Refinement closeness accuracy `delta'` from window top `x`, centered Hamiltonian norm `A0`,
and additive energy error `δ`, matching `Matrix.low_density_output_accuracy`. ALVV,
arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
noncomputable def ldOutputAccuracy (x A0 δ : ℝ) : ℝ :=
  let ρ := 3 * x / δ + 1
  min (1 / 2) (δ / (3 * ((1 + ρ) * A0 + x + δ + 1)))

/-- Bandwidth-uniform logarithmic exponent bounding the reference-space MPS factor `B = ⌊exp E⌋`
from `exists_uniform_bandwidth_low_density_orthonormal_mps_basis` at deficit `v` and closeness
`eps`. ALVV, arXiv:1602.08828v2, `thm:al-ld` (lines 1096–1105) and `t:alg2` (lines 1869–1878). -/
noncomputable def uniformLDBasisLogBound (K : ℝ) (L q rInner : ℕ) (etaLD v eps : ℝ) : ℝ :=
  let g := min (min v (etaLD / 2) / 6) 1
  let u := 1 + Real.log (q : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
  let a := 16 + Real.log (1 / g) +
    Real.log (1024 * ((L : ℝ) + 1) * ((rInner : ℝ) + 1) / eps) + Real.log (1 + etaLD)
  K * (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
    (1 + Real.log a)

end UniformRefinementDefinitions

section ScalarHelpers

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

/-- Upper bound on `log (a * b * c)` from `log c ≤ E` for positive integers `a, b, c`. -/
theorem log_mul_mul_le {a b c : ℕ} {E : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hE : Real.log (c : ℝ) ≤ E) :
    Real.log ((a * b * c : ℕ) : ℝ) ≤ Real.log (a : ℝ) + Real.log (b : ℝ) + E := by
  have h1 : (0 : ℝ) < a := by exact_mod_cast Nat.zero_lt_one.trans_le ha
  have h2 : (0 : ℝ) < b := by exact_mod_cast Nat.zero_lt_one.trans_le hb
  have h3 : (0 : ℝ) < c := by exact_mod_cast Nat.zero_lt_one.trans_le hc
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) h3.ne', Real.log_mul h1.ne' h2.ne']
  linarith only [hE]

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
    linarith only [one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hD2 hLR) hMR, hd0, hd1, hMR, hLR, hD2,
      mul_nonneg hd0.le (sub_nonneg.2 hd1)]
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
  have hDpos : (0 : ℝ) < DrefR := by linarith only [hDR]
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by linarith only
  have hMpos : (0 : ℝ) < M := by linarith only [hMR]
  have hiPos : (0 : ℝ) < 1 / delta' := one_div_pos.mpr hd0
  refine (show Real.log (Bout : ℝ) ≤ Real.log (257 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) *
      (M : ℝ) ^ 2 * (1 / delta') ^ 2) by
    rw [show 257 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (M : ℝ) ^ 2 * (1 / delta') ^ 2 =
        257 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (M : ℝ) ^ 2 / delta' ^ 2 by field_simp]
    exact Real.log_le_log (by exact_mod_cast Nat.zero_lt_one.trans_le hBout1) hpoly).trans_eq ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; ring

private theorem uniformBasisArgs_bounds {etaLD v eps : ℝ} {L q r : ℕ}
    (hLD : 0 < etaLD) (hv : 0 < v) (hq : 0 < q) (heps0 : 0 < eps) (heps1 : eps ≤ 1) :
    let g := min (min v (etaLD / 2) / 6) 1
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
    let a := 16 + Real.log (1 / g) +
      Real.log (1024 * ((L : ℝ) + 1) * ((r : ℝ) + 1) / eps) + Real.log (1 + etaLD)
    0 < g ∧ 1 ≤ 1 / g ∧ 0 ≤ u ∧ 1 ≤ a := by
  intro g u a
  have hg : 0 < g := lt_min (div_pos (lt_min hv (by positivity)) (by norm_num)) (by norm_num)
  have hinv : 1 ≤ 1 / g :=
    (le_div_iff₀ hg).mpr (by simpa only [one_mul] using (min_le_right _ 1 : g ≤ 1))
  have harg : 1 ≤ 1024 * ((L : ℝ) + 1) * ((r : ℝ) + 1) / eps := by
    rw [one_le_div heps0]
    nlinarith only [heps1, Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) r]
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlogeta : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
  exact ⟨hg, hinv,
    by dsimp only [u]; linarith only [Real.log_nonneg hqR, Real.log_nonneg hinv, hlogeta, hinv,
        hqR],
    by dsimp only [a]; linarith only [Real.log_nonneg hinv, Real.log_nonneg harg, hlogeta, hinv,
        harg]⟩

/-- Nonnegativity of `uniformLDBasisLogBound` for `K > 0`, `etaLD > 0`, `v > 0`, `q ≥ 1`, and
`0 < eps ≤ 1`. -/
theorem uniformLDBasisLogBound_nonneg {K etaLD v eps : ℝ} {L q rInner : ℕ}
    (hK : 0 < K) (hLD : 0 < etaLD) (hv : 0 < v) (hq : 0 < q) (heps0 : 0 < eps)
    (heps1 : eps ≤ 1) : 0 ≤ uniformLDBasisLogBound K L q rInner etaLD v eps := by
  set g : ℝ := min (min v (etaLD / 2) / 6) 1
  set u : ℝ := 1 + Real.log (q : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
  set a : ℝ := 16 + Real.log (1 / g) +
    Real.log (1024 * ((L : ℝ) + 1) * ((rInner : ℝ) + 1) / eps) + Real.log (1 + etaLD)
  change 0 ≤ K * (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
    (1 + Real.log a)
  obtain ⟨hg, _, hu, ha⟩ := uniformBasisArgs_bounds (L := L) (r := rInner) hLD hv hq heps0 heps1
  have _ := Real.log_nonneg ha
  have _ := Real.rpow_nonneg (show 0 ≤ 1 / g by positivity) (1 / 4)
  have _ := Real.rpow_nonneg (show 0 ≤ a by linarith only [ha]) (3 / 4)
  positivity

/-- Monotonicity of `uniformLDBasisLogBound` (increasing in `K` and `rInner`, antitone in `v`). -/
theorem uniformLDBasisLogBound_mono {K1 K2 etaLD v1 v2 eps : ℝ} {L q r1 r2 : ℕ}
    (hK1 : 0 < K1) (hK12 : K1 ≤ K2) (hLD : 0 < etaLD) (hv1 : 0 < v1) (hv12 : v1 ≤ v2)
    (hq : 0 < q) (hr12 : r1 ≤ r2) (heps0 : 0 < eps) (heps1 : eps ≤ 1) :
    uniformLDBasisLogBound K1 L q r1 etaLD v2 eps ≤
      uniformLDBasisLogBound K2 L q r2 etaLD v1 eps := by
  set g1 : ℝ := min (min v1 (etaLD / 2) / 6) 1
  set g2 : ℝ := min (min v2 (etaLD / 2) / 6) 1
  set u1 : ℝ := 1 + Real.log (q : ℝ) + Real.log (1 / g2) + Real.log (1 + etaLD)
  set u2 : ℝ := 1 + Real.log (q : ℝ) + Real.log (1 / g1) + Real.log (1 + etaLD)
  set a1 : ℝ := 16 + Real.log (1 / g2) +
    Real.log (1024 * ((L : ℝ) + 1) * ((r1 : ℝ) + 1) / eps) + Real.log (1 + etaLD)
  set a2 : ℝ := 16 + Real.log (1 / g1) +
    Real.log (1024 * ((L : ℝ) + 1) * ((r2 : ℝ) + 1) / eps) + Real.log (1 + etaLD)
  change K1 * (u1 ^ 3 / g2 + etaLD * u1 + (1 / g2) ^ (1 / 4 : ℝ) * a1 ^ (3 / 4 : ℝ) * u1) *
      (1 + Real.log a1) ≤
    K2 * (u2 ^ 3 / g1 + etaLD * u2 + (1 / g1) ^ (1 / 4 : ℝ) * a2 ^ (3 / 4 : ℝ) * u2) *
      (1 + Real.log a2)
  obtain ⟨hg1, _, hu2, ha2⟩ := uniformBasisArgs_bounds (L := L) (r := r2) hLD hv1 hq heps0 heps1
  obtain ⟨hg2, _, hu1, ha1⟩ :=
    uniformBasisArgs_bounds (L := L) (r := r1) hLD (lt_of_lt_of_le hv1 hv12) hq heps0 heps1
  have hg12 : g1 ≤ g2 :=
    min_le_min_right 1 (div_le_div_of_nonneg_right (min_le_min_right _ hv12) (by norm_num))
  have hinv12 : 1 / g2 ≤ 1 / g1 := one_div_le_one_div_of_le hg1 hg12
  have hu12 : u1 ≤ u2 := by
    dsimp only [u1, u2]; linarith only [Real.log_le_log (by positivity) hinv12, hg2, hinv12]
  have ha12 : a1 ≤ a2 := by
    have hrR : (r1 : ℝ) ≤ r2 := by exact_mod_cast hr12
    dsimp only [a1, a2]
    linarith only [Real.log_le_log (by positivity) hinv12, Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (show 1024 * ((L : ℝ) + 1) * ((r1 : ℝ) + 1) ≤
        1024 * ((L : ℝ) + 1) * ((r2 : ℝ) + 1) by nlinarith only [Nat.cast_nonneg (α := ℝ) L, hrR])
        heps0.le), heps0, hu12, hrR]
  have hlog1 : 0 ≤ 1 + Real.log a1 := by linarith only [Real.log_nonneg ha1, ha1]
  have ha1_pos : 0 < a1 := by linarith only [ha1]
  have hK2 : 0 ≤ K2 := hK1.le.trans hK12
  have _ : 0 ≤ (1 / g2) ^ (1 / 4 : ℝ) ∧ 0 ≤ a1 ^ (3 / 4 : ℝ) ∧
      0 ≤ (1 / g1) ^ (1 / 4 : ℝ) ∧ 0 ≤ a2 ^ (3 / 4 : ℝ) :=
    ⟨Real.rpow_nonneg (by positivity) _, Real.rpow_nonneg ha1_pos.le _,
      Real.rpow_nonneg (by positivity) _, Real.rpow_nonneg (by linarith only [ha2]) _⟩
  gcongr

end ScalarHelpers

section UniformTreeRef

/-- **Bandwidth-uniform explicit logarithmic bound on the merge-tree reference bond.** One
universal constant `K > 0`, quantified before `etaLD > 0`, supplies for every `K' ≥ K`, every
`etaLD > 0`, and every positive local dimension `q ≥ 1` the uniform reference bond
`Dref = rG² · ⌊exp Etree⌋` (`Etree = uniformLDBasisLogBound K' L q rG etaLD (3 w) 10⁻⁴`) obeying
`log Dref ≤ 2 log rG + Etree` and bounding `1/10000`-accurate open-MPS reference subspaces at
every level `1 ≤ Klev ≤ ⌈log₂ L⌉`. ALVV, arXiv:1602.08828v2, `thm:al-ld` and `t:alg2`. -/
theorem exists_uniform_bandwidth_ld_tree_reference_bond_log_bound :
    ∃ K : ℝ, 0 < K ∧
      ∀ (K' : ℝ), K ≤ K' →
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q : ℕ) (w : ℝ) (hq : 0 < q), 0 < w →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let rG := Module.finrank ℂ (G etaLD)
      let Etree := uniformLDBasisLogBound K' L q rG etaLD (3 * w) (1 / 10000)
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
  obtain ⟨K, hK, hbasis⟩ := exists_uniform_bandwidth_low_density_orthonormal_mps_basis
  refine ⟨K, hK, ?_⟩
  intro K' hKK' etaLD hLD L q w hq hw Φ h0 h1 config hRaw G rG Etree Btree Dref
  let : Nonempty (Fin L → Fin q) := config
  have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hLD.le)
  obtain ⟨hBtree, hlogBtree⟩ := one_le_floor_exp_and_log_le (show 0 ≤ Etree from
    uniformLDBasisLogBound_nonneg (lt_of_lt_of_le hK hKK') hLD (by positivity) hq
      (by norm_num) (by norm_num))
  have hDref1 : 1 ≤ Dref := by
    simpa only [Dref, one_mul] using Nat.mul_le_mul (Nat.one_le_pow 2 rG hrG) hBtree
  have hlogDref : Real.log (Dref : ℝ) ≤ 2 * Real.log (rG : ℝ) + Etree := by
    have h := log_mul_mul_le hrG hrG hBtree hlogBtree
    rw [show rG * rG * Btree = Dref by dsimp only [Dref]; ring] at h; linarith only [h]
  refine ⟨hBtree, hlogBtree, hDref1, hlogDref, fun Klev hKlev _ ↦ ?_⟩
  have hKlevR : (1 : ℝ) ≤ Klev := by exact_mod_cast hKlev
  obtain ⟨BK, hBK, hlogBK, _, _, _, _, _, _, hVG, hGV, _, hMPS, _⟩ :=
    hbasis etaLD hLD L q (3 * w * Klev) hq (by positivity) Φ h0 h1
      (1 / 10000) (by norm_num) (by norm_num)
  have hrK : Module.finrank ℂ (G (etaLD - 3 * w * (Klev : ℝ))) ≤ rG :=
    Submodule.finrank_mono (Submodule.spectralSpanLE_mono_cutoff
      hRaw.eigenvectorBasis hRaw.eigenvalues (by nlinarith only [hw, hKlevR]))
  have hBK_le : BK ≤ Btree := le_floor_exp_of_log_le hBK
    (hlogBK.trans (uniformLDBasisLogBound_mono hK hKK' hLD (by positivity)
      (by nlinarith only [hw, hKlevR]) hq (by with_reducible exact hrK) (by norm_num)
      (by norm_num)))
  have hbd : Module.finrank ℂ (G (etaLD - 3 * w * (Klev : ℝ))) * rG * BK ≤ Dref :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right rG hrK) hBK_le).trans_eq (by dsimp only [Dref]; ring)
  exact ⟨_, hGV, hVG, fun v hv' ↦ (hMPS v hv').mono (by with_reducible exact hbd)⟩

end UniformTreeRef

end TNLean.MPS.AreaLaw.ALVV
