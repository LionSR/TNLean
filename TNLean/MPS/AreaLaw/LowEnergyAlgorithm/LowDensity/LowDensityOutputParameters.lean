/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.PhysicalLDTreeRefinement
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.PhysicalLDTreeNode
import QICLean.Spectral.LowEnergy.WindowExtraction

/-!
# Scalar choices for the output clause of the low-density algorithm

ALVV, arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878, outputs states of energy at most
`E₀ + η - μ + δ`. The refinement of the low-density tree bounds the energy of its Ritz vectors
by `E₀ + ((1 + 1/ρ) x + (1 + ρ) A δ') / (1 - δ')` for every `ρ > 0`, where `x` is the top of the
shortened window, `A = ‖H - E₀‖` and `δ'` the accuracy of the refinement. This file chooses `ρ`
and `δ'` from the printed `δ`, so that the bound is at most `x + δ`, and compares the shortened
window with the printed `η - μ` for the source's buffer `w = μ / (3 log n)`.

It also contains the following results.

* `TNLean.MPS.AreaLaw.ALVV.exists_orthonormal_ritz_energy_le`,
  `TNLean.MPS.AreaLaw.ALVV.exists_low_density_tree_algorithm_output`: the output clause of the
  low-density algorithm.
* `TNLean.MPS.AreaLaw.ALVV.exists_low_density_tree_algorithm_output_exact_margin`: exact-margin
  specialization `w = μ / (3 (⌈log₂ L⌉ + 1))` returning `dim G(η_LD - μ)` orthonormal states.
* `TNLean.MPS.AreaLaw.ALVV.exists_chain_no_orthonormal_full_window_energy_le`: two-qubit
  obstruction showing that the printed state count `r = dim G(η_LD)` cannot in general hold.
* `TNLean.MPS.AreaLaw.exists_low_density_tree_algorithm`: the merge-tree algorithm for a low-density
  spectrum.
-/

section LowDensityOutputParameters

namespace TNLean.MPS.AreaLaw.ALVV

/-- The source's buffer `w = μ / (3 log L)`, with the natural logarithm, shortens the window by
at least `μ` over `⌈log₂ L⌉ + 1` levels: `μ ≤ 3w (⌈log₂ L⌉ + 1)` for `L ≥ 2` and `μ ≥ 0`.
Auxiliary to ALVV, arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
theorem source_buffer_le_window_shortening {L : ℕ} (hL : 2 ≤ L) {μ : ℝ} (hμ : 0 ≤ μ) :
    μ ≤ 3 * (μ / (3 * Real.log L)) * ((Nat.clog 2 L : ℝ) + 1) := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog : 0 < Real.log L := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `log L ≤ clog₂ L · log 2 ≤ clog₂ L + 1`
  have hpow : (L : ℝ) ≤ 2 ^ Nat.clog 2 L := by exact_mod_cast Nat.le_pow_clog (by norm_num) L
  have hlogpow : Real.log L ≤ (Nat.clog 2 L : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hpow
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hc : 0 ≤ (Nat.clog 2 L : ℝ) := Nat.cast_nonneg _
  have hkey : Real.log L ≤ (Nat.clog 2 L : ℝ) + 1 := by nlinarith
  rw [show 3 * (μ / (3 * Real.log L)) = μ / Real.log L by field_simp]
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
  nlinarith

/-- The energy bound of the low-density output, `E₀ + (η - 3w) + δ` with
`η = η_LD - 3w ⌈log₂ L⌉`, is at most the printed `E₀ + η_LD - μ + δ` for the source's buffer
`w = μ / (3 log L)`, `L ≥ 2` and `μ ≥ 0`. ALVV, arXiv:1602.08828v2, Theorem `t:alg2`,
lines 1869–1870. -/
theorem shortened_window_le_source_window {L : ℕ} (hL : 2 ≤ L) {μ : ℝ} (hμ : 0 ≤ μ)
    (etaLD E₀ δ : ℝ) :
    let w := μ / (3 * Real.log L)
    E₀ + ((etaLD - 3 * w * Nat.clog 2 L) - 3 * w) + δ ≤ E₀ + (etaLD - μ) + δ := by
  intro w
  have h := source_buffer_le_window_shortening hL hμ
  linarith

end TNLean.MPS.AreaLaw.ALVV

end LowDensityOutputParameters

section LowDensityTreeAlgorithm

/-!
## The merge-tree algorithm for a low-density spectrum

This assembles the existence content of ALVV, arXiv:1602.08828v2,
Theorem `t:alg2`, lines 1869–1878, from its three stages, each applied to
the output of the previous one.

1. The sampled merge tree is run with the low-density word families on every
   long interval, with a window that shrinks by `3w` at each level. Every node
   is viable for the window of its level and has dimension at most `D^6 s^3`.
2. Its root is refined, for every `0 < δ < 1`, by one more application of the
   words on the whole chain and a collective trim. The output `R` is `δ`-close
   to the window `G(η - 3w)` with `η = etaLD - 3w · clog₂ L`, and consists of
   matrix product states.
3. Inside `R`, the projection of the window has the dimension of the window
   and is `δ`-close to it in both directions, and the Ritz space of the same
   dimension of the Hamiltonian compressed to `R` has energies at most
   `E₀ + ((1 + 1/ρ)(η - 3w) + (1 + ρ) ‖H - E₀‖ δ)/(1 - δ)` for every `ρ > 0`.
   Both consist of matrix product states, as subspaces of `R`.

Assumption (LD), lines 281–284, enters only through the fixed bandwidth
`etaLD`; the window dimension `dim G(etaLD)` sets the sample size.

**Scope restriction (existence of the algorithm's output):** The statement
asserts successful samples, not a success probability or a running time. The
tree has full leaves and one final trim per node, and the Ritz space is
controlled only in energy, because the window has no gap at its edge. The
energy-output and number-of-states clause of lines 1869–1878 is not verified
against the source, whose text is not in the repository; no hypothesis is drawn
from a paraphrase of it. See `docs/paper-gaps/alvv16_low_energy_family_scope.tex`.

**Local fix (buffer and levels):** The buffer `w` is free, subject to
`3w (clog₂ L + 1) ≤ etaLD`, matching the exact nonnegativity of the shortened
window `etaLD - 3w (clog₂ L + 1)`. With the exact-margin buffer
`w = μ / (3 (clog₂ L + 1))` this reduces to `0 < μ ≤ etaLD`; with the source's
buffer `w = μ / (3 log n)` it reads `μ (clog₂ L + 1) ≤ etaLD · log L`. See
`docs/paper-gaps/alvv16_low_energy_family_scope.tex`.
-/

open ManyBody (interval)

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.MPS.AreaLaw

open Matrix

/-- The shortened window of the low-density tree algorithm keeps the buffer:
`3w ≤ etaLD - 3w clog₂ L ≤ etaLD` once `3w (clog₂ L + 1) ≤ etaLD`. ALVV,
arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
private lemma ld_shortened_window_bounds {etaLD w : ℝ} {L : ℕ} (hw : 0 < w)
    (hdepth : 3 * w * ((Nat.clog 2 L : ℝ) + 1) ≤ etaLD) :
    3 * w ≤ etaLD - 3 * w * Nat.clog 2 L ∧ etaLD - 3 * w * Nat.clog 2 L ≤ etaLD := by
  have hK0 : (0 : ℝ) ≤ Nat.clog 2 L := Nat.cast_nonneg _
  constructor <;> nlinarith only [hdepth, hw, hK0]

/-- The merge-tree algorithm for a low-density spectrum, as an existence
statement. The original nearest-neighbour Hamiltonian determines one
low-density family on every long interval. For a buffer `w` with
`3w (clog₂ L + 1) ≤ etaLD` there is a reference bond and, for every failure
parameter, an actual sampled tree whose nodes are viable for the windows of
their levels. For every `0 < δ < 1`, the refinement `R` of its root is
`δ`-close to the window `G(η - 3w)`, its vectors are matrix product states,
and inside `R` the projected window and the Ritz space of the window's
dimension satisfy the displayed closeness and energy bounds. ALVV,
arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878, with Theorem `t:alg1`,
lines 1777–1817, and the families of Theorem `t:aisgapless`, lines 1027–1041.
The energy-output clause of the source is not verified. -/
theorem exists_low_density_tree_algorithm (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ C Cr K : ℝ, 100 ≤ C ∧ 19 + etaLD ≤ C ∧ 100 ≤ Cr ∧ 0 < K ∧
      ∀ (L q m : ℕ) (w : ℝ) (hq : 2 ≤ q), q ≤ m → 0 < w →
      let mi := 4 * m
      let g := min w 1
      let u := 1 + Real.log (mi : ℝ) + Real.log (1 / g)
      let ell : ℕ := ⌈C * u ^ 2 / g⌉₊
      let D := (mi * ell ^ 2) ^ (22 * ell)
      ∀ (Φ : ManyBody.BondInteraction L q),
      ∀ (h0 : ∀ i, 0 ≤ Φ.term i), (∀ i, Φ.term i ≤ 1) →
      let _ : Nonempty (Fin L → Fin q) :=
        ⟨fun _ ↦ ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hq⟩⟩
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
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
        (3 * w * (Nat.clog 2 L : ℝ) ≤ etaLD →
        ∃ Dref : ℕ, 1 ≤ Dref ∧
        let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
        ∀ beta : ℝ, 0 < beta → beta < 1 →
        let A := 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)
        let s := Nat.ceil (4096 * (rG : ℝ) * A)
        let count := D ^ 6 * s ^ 3
        (s : ℝ) ≤ 4097 * (rG : ℝ) * A ∧
        ∃ operation : IntervalMergeOperation L q,
          (∀ (J : LongIntervalIndex L width) (k : ℕ) (hpk : J.val.1 ≤ k) (hkr : k ≤ J.val.2),
            k = J.val.1 + (J.val.2 - J.val.1) / 2 →
            ∀ (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 k → Fin q)))
              (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L k J.val.2 → Fin q))),
            Submodule.IsViable (3 / 200 : ℝ) S1
              ((target J.val.1 k).map (Entropy.regionTensorCoordinates q
                (interval L J.val.1 k)).toLinearEquiv.toLinearMap) →
            Submodule.IsViable (3 / 200 : ℝ) S2
              ((target k J.val.2).map (Entropy.regionTensorCoordinates q
                (interval L k J.val.2)).toLinearEquiv.toLinearMap) →
            Module.finrank ℂ S1 ≤ count → Module.finrank ℂ S2 ≤ count →
            ∃ U : Matrix.unitaryGroup
              (Fin (Module.finrank ℂ (adjacentIntervalMerge L q
                J.val.1 k J.val.2 hpk hkr S1 S2))) ℂ,
              operation J.val.1 k J.val.2 hpk hkr S1 S2 =
                sampledIntervalTrim L q J.val.1 J.val.2 (F J) (Nat.clog D (D ^ 2 * s)) s xi
                  (adjacentIntervalMerge L q J.val.1 k J.val.2 hpk hkr S1 S2) U) ∧
          (∀ p r : ℕ, p ≤ r → r ≤ L →
            let S := balancedIntervalSpace operation width hwidth p r
            Submodule.IsViable (3 / 200 : ℝ) S
              ((target p r).map (Entropy.regionTensorCoordinates q
                (interval L p r)).toLinearEquiv.toLinearMap) ∧
            Module.finrank ℂ S ≤ count ∧ IsIntervalSpanWithRankBound L q p r count xi S) ∧
          let S0 := balancedIntervalSpace operation width hwidth 0 L
          Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q S0)
            (G (etaLD - 3 * w * Nat.clog 2 L)) ∧
          (∀ v ∈ S0, IsOpenMPS L q (1000000 * Dref ^ 2 * (L + 1) * count ^ 2)
            (fullIntervalRead L q v)) ∧
          (3 * w * ((Nat.clog 2 L : ℝ) + 1) ≤ etaLD →
          let eta := etaLD - 3 * w * Nat.clog 2 L
          ∀ delta : ℝ, 0 < delta → delta < 1 →
          let iδ := Nat.clog 16 ⌈1 / delta⌉₊
          let mδ := m * 2 ^ iδ
          let uδ := 1 + Real.log (mδ : ℝ) + Real.log (1 / g)
          let ellδ : ℕ := ⌈Cr * uδ ^ 2 / g⌉₊
          let Dδ := (mδ * ellδ ^ 2) ^ (22 * ellδ)
          let aδ := Nat.clog 2 ⌈32 / delta⌉₊
          let v := etaLD - (eta - 3 * w)
          let rInner := Module.finrank ℂ (G (eta - 3 * w))
          let gRef := min (min v (etaLD / 2) / 6) 1
          let uRef := 1 + Real.log (q : ℝ) + Real.log (1 / gRef)
          let aRef := 16 + Real.log (1 / gRef) +
            Real.log (1024 * ((L : ℝ) + 1) * ((rInner : ℝ) + 1) / (delta / 48))
          ∃ B : ℕ, 1 ≤ B ∧ Real.log (B : ℝ) ≤
            K * (uRef ^ 3 / gRef + (1 / gRef) ^ (1 / 4 : ℝ) * aRef ^ (3 / 4 : ℝ) * uRef) *
              (1 + Real.log aRef) ∧
          let DrefR := rInner * rG * B
          let xiR := delta / (16 * (DrefR : ℝ) * Real.sqrt ((L : ℝ) + 1))
          let M := max (q ^ (4 * ellδ)) (Dδ ^ (2 * aδ) * count)
          let bond := M * ⌈256 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * M / delta ^ 2⌉₊
          ∃ R : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q)),
            ((L ≤ 4 * ellδ ∧ R = ⊤) ∨
              ∃ (Nδ : ℕ) (Fδ : Fin Nδ → EuclideanSpace ℂ (interval L 0 L → Fin q) →L[ℂ]
                  EuclideanSpace ℂ (interval L 0 L → Fin q)),
                Nδ ≤ Dδ ^ 2 ∧
                R = intervalTrimSubspace L q 0 L xiR (fun k ↦
                  (stdOrthonormalBasis ℂ ↥(⨆ x : Fin aδ → Fin Nδ,
                    S0.map ((List.ofFn (fun j ↦ Fδ (x j))).prod :
                      EuclideanSpace ℂ (interval L 0 L → Fin q) →ₗ[ℂ]
                        EuclideanSpace ℂ (interval L 0 L → Fin q)) :
                      Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) k :
                    EuclideanSpace ℂ (interval L 0 L → Fin q)))) ∧
            let Rn := nativeFullIntervalSpace L q R
            let Gw := G (eta - 3 * w)
            let V := Gw.map Rn.starProjection.toLinearMap
            let Rz := Rn.ritzSubspace (Matrix.isSymmetric_toEuclideanLin_iff.mpr hRaw)
              (Module.finrank ℂ Gw)
            let A0 := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
              (H - (minEigenvalue hRaw : ℂ) • 1)‖
            Submodule.IsCloseTo delta Rn Gw ∧
            (∀ y ∈ Rn, IsOpenMPS L q bond (fun x ↦ y x)) ∧
            V ≤ Rn ∧ Module.finrank ℂ V = Module.finrank ℂ Gw ∧
            Submodule.IsCloseTo delta V Gw ∧ Submodule.IsCloseTo delta Gw V ∧
            Rz ≤ Rn ∧ Module.finrank ℂ Rz = Module.finrank ℂ Gw ∧
            ∀ ρ : ℝ, 0 < ρ → ∀ y ∈ Rz,
              (inner ℂ y (Matrix.toEuclideanLin H y)).re ≤
                (minEigenvalue hRaw + ((1 + 1 / ρ) * (eta - 3 * w) + (1 + ρ) * A0 * delta) /
                  (1 - delta)) * ‖y‖ ^ 2)) := by
  classical
  obtain ⟨Cr, K, hCr, _hCreta, hK, hrefine⟩ := exists_physical_ld_root_refinement etaLD hLD
  obtain ⟨C, hC, hCeta, htree⟩ := exists_physical_ld_sampled_interval_tree_of_clause etaLD hLD
    (fun L q m w hq Φ h0 count Dref S0 ↦
      let _ : Nonempty (Fin L → Fin q) :=
        ⟨fun _ ↦ ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hq⟩⟩
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let rG := Module.finrank ℂ (G etaLD)
      let g := min w 1
      Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q S0)
        (G (etaLD - 3 * w * Nat.clog 2 L)) ∧
      (∀ v ∈ S0, IsOpenMPS L q (1000000 * Dref ^ 2 * (L + 1) * count ^ 2)
        (fullIntervalRead L q v)) ∧
      (3 * w * ((Nat.clog 2 L : ℝ) + 1) ≤ etaLD →
      let eta := etaLD - 3 * w * Nat.clog 2 L
      ∀ delta : ℝ, 0 < delta → delta < 1 →
      let iδ := Nat.clog 16 ⌈1 / delta⌉₊
      let mδ := m * 2 ^ iδ
      let uδ := 1 + Real.log (mδ : ℝ) + Real.log (1 / g)
      let ellδ : ℕ := ⌈Cr * uδ ^ 2 / g⌉₊
      let Dδ := (mδ * ellδ ^ 2) ^ (22 * ellδ)
      let aδ := Nat.clog 2 ⌈32 / delta⌉₊
      let v := etaLD - (eta - 3 * w)
      let rInner := Module.finrank ℂ (G (eta - 3 * w))
      let gRef := min (min v (etaLD / 2) / 6) 1
      let uRef := 1 + Real.log (q : ℝ) + Real.log (1 / gRef)
      let aRef := 16 + Real.log (1 / gRef) +
        Real.log (1024 * ((L : ℝ) + 1) * ((rInner : ℝ) + 1) / (delta / 48))
      ∃ B : ℕ, 1 ≤ B ∧ Real.log (B : ℝ) ≤
        K * (uRef ^ 3 / gRef + (1 / gRef) ^ (1 / 4 : ℝ) * aRef ^ (3 / 4 : ℝ) * uRef) *
          (1 + Real.log aRef) ∧
      let DrefR := rInner * rG * B
      let xiR := delta / (16 * (DrefR : ℝ) * Real.sqrt ((L : ℝ) + 1))
      let M := max (q ^ (4 * ellδ)) (Dδ ^ (2 * aδ) * count)
      let bond := M * ⌈256 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * M / delta ^ 2⌉₊
      ∃ R : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q)),
        ((L ≤ 4 * ellδ ∧ R = ⊤) ∨
          ∃ (Nδ : ℕ) (Fδ : Fin Nδ → EuclideanSpace ℂ (interval L 0 L → Fin q) →L[ℂ]
              EuclideanSpace ℂ (interval L 0 L → Fin q)),
            Nδ ≤ Dδ ^ 2 ∧
            R = intervalTrimSubspace L q 0 L xiR (fun k ↦
              (stdOrthonormalBasis ℂ ↥(⨆ x : Fin aδ → Fin Nδ,
                S0.map ((List.ofFn (fun j ↦ Fδ (x j))).prod :
                  EuclideanSpace ℂ (interval L 0 L → Fin q) →ₗ[ℂ]
                    EuclideanSpace ℂ (interval L 0 L → Fin q)) :
                  Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) k :
                EuclideanSpace ℂ (interval L 0 L → Fin q)))) ∧
        let Rn := nativeFullIntervalSpace L q R
        let Gw := G (eta - 3 * w)
        let V := Gw.map Rn.starProjection.toLinearMap
        let Rz := Rn.ritzSubspace (Matrix.isSymmetric_toEuclideanLin_iff.mpr hRaw)
          (Module.finrank ℂ Gw)
        let A0 := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
          (H - (minEigenvalue hRaw : ℂ) • 1)‖
        Submodule.IsCloseTo delta Rn Gw ∧
        (∀ y ∈ Rn, IsOpenMPS L q bond (fun x ↦ y x)) ∧
        V ≤ Rn ∧ Module.finrank ℂ V = Module.finrank ℂ Gw ∧
        Submodule.IsCloseTo delta V Gw ∧ Submodule.IsCloseTo delta Gw V ∧
        Rz ≤ Rn ∧ Module.finrank ℂ Rz = Module.finrank ℂ Gw ∧
        ∀ ρ : ℝ, 0 < ρ → ∀ y ∈ Rz,
          (inner ℂ y (Matrix.toEuclideanLin H y)).re ≤
            (minEigenvalue hRaw + ((1 + 1 / ρ) * (eta - 3 * w) + (1 + ρ) * A0 * delta) /
              (1 - delta)) * ‖y‖ ^ 2))
    (by
      intro L q m w hq hqm hw Φ h0 h1 config H hRaw G count Dref S0 hroot hdim hrootMPS
      let : Nonempty (Fin L → Fin q) := config
      refine ⟨hroot, hrootMPS, fun hdepth ↦ ?_⟩
      intro eta delta hdelta hdelta1
      obtain ⟨heta3, hetaLD⟩ : 3 * w ≤ eta ∧ eta ≤ etaLD := ld_shortened_window_bounds hw hdepth
      obtain ⟨B, hB, hlogB, R, hdesc, hclose, _hspan, hRMPS⟩ :=
        hrefine L q m w hq hqm hw Φ h0 h1 eta heta3 hetaLD count S0 hroot hdim delta hdelta
          hdelta1.le
      refine ⟨B, hB, hlogB, R, hdesc, ?_⟩
      intro Rn Gw V Rz A0
      obtain ⟨hVR, hVdim, hVG, hGV, hRzR, hRzdim, henergy⟩ :=
        Matrix.window_extraction_of_isCloseTo hRaw (c := eta - 3 * w) (by linarith only [heta3])
          hdelta.le hdelta1 Rn hclose
      with_reducible refine ⟨hclose, ?_, hVR, hVdim, hVG, hGV, hRzR, hRzdim, henergy⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hRMPS x hx)
  exact ⟨C, Cr, K, hC, hCeta, hCr, hK, htree⟩

end TNLean.MPS.AreaLaw

end LowDensityTreeAlgorithm

section LowDensityAlgorithmOutput

/-!
## The output clause of the low-density algorithm

ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`, lines 1869–1870), runs the merge tree of
Theorem `t:alg1` with the low-density improving families of Theorem `t:aisgapless`,
lines 1027–1041, under Assumption (LD), lines 282–284. It reads: "Let `H` be a local
Hamiltonian satisfying Assumption (LD), `η > 0` the associated energy parameter,
`μ = Ω(1/log n)` and `δ ≥ poly⁻¹(n)`. With probability at least `1 - 1/n` the set `{|z_i⟩}`
returned by LOW`(H, δ, (η, μ))` is an orthonormal set of `r` states each having energy at most
`ε₀ + η - μ + δ` with respect to `H`. The algorithm runs in time `2^{poly log(n)}`." Assumption
(LD), lines 282–284, defines `r`: "The dimension of the space of all eigenvectors of `H` with
eigenvalue in the range `[ε₀, ε₀ + η]`, for some constant `η > 0`, is `r = poly(n)`."

This file states the existence content with an output clause of that form. For every `δ` with
`0 < δ < 1` the refinement of the root of the sampled tree, at an accuracy chosen from `δ`,
contains `r' = dim G(η_LD - 3w (⌈log₂ L⌉ + 1))` orthonormal matrix product states in its Ritz
space, each of energy at most `E₀ + η_LD - 3w (⌈log₂ L⌉ + 1) + δ`. For the source's buffer
`w = μ / (3 log L)` the shortened window satisfies `η_LD - 3w (⌈log₂ L⌉ + 1) ≤ η_LD - μ`
(`source_buffer_le_window_shortening`), so these energies are at most the printed
`E₀ + η - μ + δ` with `η = η_LD` (`shortened_window_le_source_window`, in the form of the energy
bound below).

**Local fix (number of output states — false-source printed count):** the printed count
`r = dim G(η_LD)` in Theorem `t:alg2` cannot hold in general for local Hamiltonians with
`0 ≤ h_i ≤ 1`, as proved by `exists_chain_no_orthonormal_full_window_energy_le` on a two-qubit
chain (`L = 2, q = 2`, `η_LD = 1`, `μ = 1/2`, `δ = 1/100`). Setting
`w = μ / (3 (⌈log₂ L⌉ + 1))` aligns the shortened window exactly with `η_LD - μ`, giving the
guaranteed extractable count `dim G(η_LD - μ)`
(`exists_low_density_tree_algorithm_output_exact_margin`),
matching the subspace `H_{[ε₀, ε₀ + η - μ]}` cited in the remark after the theorem (line 1880).
The states are an orthonormal basis of the Ritz space of the refinement, not eigenstates, as that
remark also says. **Scope restriction (sampling and tree structure):** as in
`LowDensityTreeAlgorithm`, the samples are asserted to exist rather than drawn with a success
probability, the tree has full leaves and one final trim per node, the buffer satisfies
`3w (⌈log₂ L⌉ + 1) ≤ η_LD`, and no running time is asserted. See
`docs/paper-gaps/alvv16_low_energy_family_scope.tex`.
-/

open ManyBody (interval)

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw Matrix

/-- **Theorem 6.3: the output of the low-density algorithm, as an existence statement.** With
the families, the reference bond and the sampled tree of `exists_low_density_tree_algorithm`,
and a buffer with `3w (⌈log₂ L⌉ + 1) ≤ η_LD`, for every `0 < δ < 1` there are a refinement
accuracy `0 < δ' < 1` and a refinement `R` of the root (the whole space, or the collective trim
of a word image of the root) that is `δ'`-close to the window `G(η - 3w)`,
`η = η_LD - 3w ⌈log₂ L⌉`, together with `dim G(η - 3w)` orthonormal vectors of the Ritz space of
`H` compressed to `R`. They are matrix product states and each has energy at most
`E₀ + (η - 3w) + δ`. ALVV, arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878, under the
scope restriction of this module. -/
theorem exists_low_density_tree_algorithm_output (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ C Cr K : ℝ, 100 ≤ C ∧ 19 + etaLD ≤ C ∧ 100 ≤ Cr ∧ 0 < K ∧
      ∀ (L q m : ℕ) (w : ℝ) (hq : 2 ≤ q), q ≤ m → 0 < w →
      let mi := 4 * m
      let g := min w 1
      let u := 1 + Real.log (mi : ℝ) + Real.log (1 / g)
      let ell : ℕ := ⌈C * u ^ 2 / g⌉₊
      let D := (mi * ell ^ 2) ^ (22 * ell)
      ∀ (Φ : ManyBody.BondInteraction L q),
      ∀ (h0 : ∀ i, 0 ≤ Φ.term i), (∀ i, Φ.term i ≤ 1) →
      let _ : Nonempty (Fin L → Fin q) :=
        ⟨fun _ ↦ ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hq⟩⟩
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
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
        (3 * w * (Nat.clog 2 L : ℝ) ≤ etaLD →
        ∃ Dref : ℕ, 1 ≤ Dref ∧
        let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
        ∀ beta : ℝ, 0 < beta → beta < 1 →
        let A := 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)
        let s := Nat.ceil (4096 * (rG : ℝ) * A)
        let count := D ^ 6 * s ^ 3
        (s : ℝ) ≤ 4097 * (rG : ℝ) * A ∧
        ∃ operation : IntervalMergeOperation L q,
          (∀ (J : LongIntervalIndex L width) (k : ℕ) (hpk : J.val.1 ≤ k) (hkr : k ≤ J.val.2),
            k = J.val.1 + (J.val.2 - J.val.1) / 2 →
            ∀ (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 k → Fin q)))
              (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L k J.val.2 → Fin q))),
            Submodule.IsViable (3 / 200 : ℝ) S1
              ((target J.val.1 k).map (Entropy.regionTensorCoordinates q
                (interval L J.val.1 k)).toLinearEquiv.toLinearMap) →
            Submodule.IsViable (3 / 200 : ℝ) S2
              ((target k J.val.2).map (Entropy.regionTensorCoordinates q
                (interval L k J.val.2)).toLinearEquiv.toLinearMap) →
            Module.finrank ℂ S1 ≤ count → Module.finrank ℂ S2 ≤ count →
            ∃ U : Matrix.unitaryGroup
              (Fin (Module.finrank ℂ (adjacentIntervalMerge L q
                J.val.1 k J.val.2 hpk hkr S1 S2))) ℂ,
              operation J.val.1 k J.val.2 hpk hkr S1 S2 =
                sampledIntervalTrim L q J.val.1 J.val.2 (F J) (Nat.clog D (D ^ 2 * s)) s xi
                  (adjacentIntervalMerge L q J.val.1 k J.val.2 hpk hkr S1 S2) U) ∧
          (∀ p r : ℕ, p ≤ r → r ≤ L →
            let S := balancedIntervalSpace operation width hwidth p r
            Submodule.IsViable (3 / 200 : ℝ) S
              ((target p r).map (Entropy.regionTensorCoordinates q
                (interval L p r)).toLinearEquiv.toLinearMap) ∧
            Module.finrank ℂ S ≤ count ∧ IsIntervalSpanWithRankBound L q p r count xi S) ∧
          let S0 := balancedIntervalSpace operation width hwidth 0 L
          Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q S0)
            (G (etaLD - 3 * w * Nat.clog 2 L)) ∧
          (∀ v ∈ S0, IsOpenMPS L q (1000000 * Dref ^ 2 * (L + 1) * count ^ 2)
            (fullIntervalRead L q v)) ∧
          (3 * w * ((Nat.clog 2 L : ℝ) + 1) ≤ etaLD →
          let eta := etaLD - 3 * w * Nat.clog 2 L
          ∀ δ : ℝ, 0 < δ → δ < 1 →
          ∃ (delta : ℝ) (R : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) (bond : ℕ)
            (ψ : Fin (Module.finrank ℂ (G (eta - 3 * w))) → EuclideanSpace ℂ (Fin L → Fin q)),
            0 < delta ∧ delta < 1 ∧
            (R = ⊤ ∨ ∃ (a Nδ : ℕ) (xiR : ℝ)
                (Fδ : Fin Nδ → EuclideanSpace ℂ (interval L 0 L → Fin q) →L[ℂ]
                  EuclideanSpace ℂ (interval L 0 L → Fin q)),
                R = intervalTrimSubspace L q 0 L xiR (fun k ↦
                  (stdOrthonormalBasis ℂ ↥(⨆ x : Fin a → Fin Nδ,
                    S0.map ((List.ofFn (fun j ↦ Fδ (x j))).prod :
                      EuclideanSpace ℂ (interval L 0 L → Fin q) →ₗ[ℂ]
                        EuclideanSpace ℂ (interval L 0 L → Fin q)) :
                      Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) k :
                    EuclideanSpace ℂ (interval L 0 L → Fin q)))) ∧
            Submodule.IsCloseTo delta (nativeFullIntervalSpace L q R) (G (eta - 3 * w)) ∧
            Orthonormal ℂ ψ ∧
            (∀ i, ψ i ∈ (nativeFullIntervalSpace L q R).ritzSubspace
              (Matrix.isSymmetric_toEuclideanLin_iff.mpr hRaw)
              (Module.finrank ℂ (G (eta - 3 * w)))) ∧
            (∀ i, IsOpenMPS L q bond (fun x ↦ ψ i x)) ∧
            ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin H (ψ i))).re ≤
              minEigenvalue hRaw + (eta - 3 * w) + δ)) := by
  classical
  obtain ⟨Cr, K, hCr, _hCreta, hK, hrefine⟩ := exists_physical_ld_root_refinement etaLD hLD
  obtain ⟨C, hC, hCeta, htree⟩ := exists_physical_ld_sampled_interval_tree_of_clause etaLD hLD
    (fun L q m w hq Φ h0 count Dref S0 ↦
      let _ : Nonempty (Fin L → Fin q) :=
        ⟨fun _ ↦ ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hq⟩⟩
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q S0)
        (G (etaLD - 3 * w * Nat.clog 2 L)) ∧
      (∀ v ∈ S0, IsOpenMPS L q (1000000 * Dref ^ 2 * (L + 1) * count ^ 2)
        (fullIntervalRead L q v)) ∧
      (3 * w * ((Nat.clog 2 L : ℝ) + 1) ≤ etaLD →
      let eta := etaLD - 3 * w * Nat.clog 2 L
      ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ (delta : ℝ) (R : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) (bond : ℕ)
        (ψ : Fin (Module.finrank ℂ (G (eta - 3 * w))) → EuclideanSpace ℂ (Fin L → Fin q)),
        0 < delta ∧ delta < 1 ∧
        (R = ⊤ ∨ ∃ (a Nδ : ℕ) (xiR : ℝ)
            (Fδ : Fin Nδ → EuclideanSpace ℂ (interval L 0 L → Fin q) →L[ℂ]
              EuclideanSpace ℂ (interval L 0 L → Fin q)),
            R = intervalTrimSubspace L q 0 L xiR (fun k ↦
              (stdOrthonormalBasis ℂ ↥(⨆ x : Fin a → Fin Nδ,
                S0.map ((List.ofFn (fun j ↦ Fδ (x j))).prod :
                  EuclideanSpace ℂ (interval L 0 L → Fin q) →ₗ[ℂ]
                    EuclideanSpace ℂ (interval L 0 L → Fin q)) :
                  Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) k :
                EuclideanSpace ℂ (interval L 0 L → Fin q)))) ∧
        Submodule.IsCloseTo delta (nativeFullIntervalSpace L q R) (G (eta - 3 * w)) ∧
        Orthonormal ℂ ψ ∧
        (∀ i, ψ i ∈ (nativeFullIntervalSpace L q R).ritzSubspace
          (Matrix.isSymmetric_toEuclideanLin_iff.mpr hRaw)
          (Module.finrank ℂ (G (eta - 3 * w)))) ∧
        (∀ i, IsOpenMPS L q bond (fun x ↦ ψ i x)) ∧
        ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin H (ψ i))).re ≤
          minEigenvalue hRaw + (eta - 3 * w) + δ))
    (by
      intro L q m w hq hqm hw Φ h0 h1 config H hRaw G count Dref S0 hroot hdim hrootMPS
      let : Nonempty (Fin L → Fin q) := config
      refine ⟨hroot, hrootMPS, fun hdepth ↦ ?_⟩
      intro eta δ hδ hδ1
      obtain ⟨heta3, hetaLD⟩ : 3 * w ≤ eta ∧ eta ≤ etaLD := ld_shortened_window_bounds hw hdepth
      have hx : 0 ≤ eta - 3 * w := by linarith only [heta3]
      obtain ⟨-, hd0, hd1, -⟩ := low_density_output_accuracy hx
        (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
          (H - (minEigenvalue hRaw : ℂ) • 1))) hδ
      obtain ⟨B, -, -, R, hdesc, hclose, -, hRMPS⟩ :=
        hrefine L q m w hq hqm hw Φ h0 h1 eta heta3 hetaLD count S0 hroot hdim _ hd0 hd1.le
      obtain ⟨bond, hRMPS⟩ : ∃ bond : ℕ, ∀ v ∈ R, IsOpenMPS L q bond (fullIntervalRead L q v) :=
        ⟨_, hRMPS⟩
      obtain ⟨ψ, hψ, hψmem, hψE⟩ :=
        exists_orthonormal_ritz_energy_le hRaw hx hδ (nativeFullIntervalSpace L q R) hclose
      have hψMPS : ∀ i, IsOpenMPS L q bond (fun x ↦ ψ i x) := fun i ↦ by
        obtain ⟨y, hy, hyψ⟩ := Submodule.ritzSubspace_le _ _ _ (hψmem i)
        rw [← hyψ]
        exact hRMPS y hy
      with_reducible refine ⟨_, R, bond, ψ, hd0, hd1, ?_, hclose, hψ, hψmem, hψMPS, hψE⟩
      rcases hdesc with ⟨-, hR⟩ | ⟨Nδ, Fδ, -, hR⟩
      · exact Or.inl hR
      · exact Or.inr ⟨_, Nδ, _, Fδ, hR⟩)
  exact ⟨C, Cr, K, hC, hCeta, hCr, hK, htree⟩

/-- **Exact-margin low-density tree-algorithm output (`dim G(η_LD - μ)` states).** Choosing the
buffer `w = μ / (3 (⌈log₂ L⌉ + 1))` in `exists_low_density_tree_algorithm_output` preserves the
entire balanced merge-tree construction (improving families, node dimension bound `count`, root
viability, and root MPS bond bound) while aligning the shortened window
`η_LD - 3 w (⌈log₂ L⌉ + 1)` exactly with `η_LD - μ`, yielding `dim G(η_LD - μ)` orthonormal
matrix product states in the Ritz space of the root refinement, each of energy at most
`E₀ + η_LD - μ + δ`. This matches the dimension of the subspace `H_{[ε₀, ε₀ + η - μ]}` used in the
remark after Theorem `t:alg2`, ALVV, arXiv:1602.08828v2, line 1880. -/
theorem exists_low_density_tree_algorithm_output_exact_margin (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ C Cr K : ℝ, 100 ≤ C ∧ 19 + etaLD ≤ C ∧ 100 ≤ Cr ∧ 0 < K ∧
      ∀ (L q m : ℕ) (μ : ℝ) (hq : 2 ≤ q), q ≤ m → 0 < μ → μ ≤ etaLD →
      let w : ℝ := μ / (3 * ((Nat.clog 2 L : ℝ) + 1))
      let mi := 4 * m
      let g := min w 1
      let u := 1 + Real.log (mi : ℝ) + Real.log (1 / g)
      let ell : ℕ := ⌈C * u ^ 2 / g⌉₊
      let D := (mi * ell ^ 2) ^ (22 * ell)
      ∀ (Φ : ManyBody.BondInteraction L q),
      ∀ (h0 : ∀ i, 0 ≤ Φ.term i), (∀ i, Φ.term i ≤ 1) →
      let _ : Nonempty (Fin L → Fin q) :=
        ⟨fun _ ↦ ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hq⟩⟩
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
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
        ∃ Dref : ℕ, 1 ≤ Dref ∧
        let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
        ∀ beta : ℝ, 0 < beta → beta < 1 →
        let A := 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)
        let s := Nat.ceil (4096 * (rG : ℝ) * A)
        let count := D ^ 6 * s ^ 3
        (s : ℝ) ≤ 4097 * (rG : ℝ) * A ∧
        ∃ operation : IntervalMergeOperation L q,
          (∀ (J : LongIntervalIndex L width) (k : ℕ) (hpk : J.val.1 ≤ k) (hkr : k ≤ J.val.2),
            k = J.val.1 + (J.val.2 - J.val.1) / 2 →
            ∀ (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 k → Fin q)))
              (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L k J.val.2 → Fin q))),
            Submodule.IsViable (3 / 200 : ℝ) S1
              ((target J.val.1 k).map (Entropy.regionTensorCoordinates q
                (interval L J.val.1 k)).toLinearEquiv.toLinearMap) →
            Submodule.IsViable (3 / 200 : ℝ) S2
              ((target k J.val.2).map (Entropy.regionTensorCoordinates q
                (interval L k J.val.2)).toLinearEquiv.toLinearMap) →
            Module.finrank ℂ S1 ≤ count → Module.finrank ℂ S2 ≤ count →
            ∃ U : Matrix.unitaryGroup
              (Fin (Module.finrank ℂ (adjacentIntervalMerge L q
                J.val.1 k J.val.2 hpk hkr S1 S2))) ℂ,
              operation J.val.1 k J.val.2 hpk hkr S1 S2 =
                sampledIntervalTrim L q J.val.1 J.val.2 (F J) (Nat.clog D (D ^ 2 * s)) s xi
                  (adjacentIntervalMerge L q J.val.1 k J.val.2 hpk hkr S1 S2) U) ∧
          (∀ p r : ℕ, p ≤ r → r ≤ L →
            let S := balancedIntervalSpace operation width hwidth p r
            Submodule.IsViable (3 / 200 : ℝ) S
              ((target p r).map (Entropy.regionTensorCoordinates q
                (interval L p r)).toLinearEquiv.toLinearMap) ∧
            Module.finrank ℂ S ≤ count ∧ IsIntervalSpanWithRankBound L q p r count xi S) ∧
          let S0 := balancedIntervalSpace operation width hwidth 0 L
          Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q S0)
            (G (etaLD - 3 * w * Nat.clog 2 L)) ∧
          (∀ v ∈ S0, IsOpenMPS L q (1000000 * Dref ^ 2 * (L + 1) * count ^ 2)
            (fullIntervalRead L q v)) ∧
          ∀ δ : ℝ, 0 < δ → δ < 1 →
          ∃ (delta : ℝ) (R : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) (bond : ℕ)
            (ψ : Fin (Module.finrank ℂ (G (etaLD - μ))) → EuclideanSpace ℂ (Fin L → Fin q)),
            0 < delta ∧ delta < 1 ∧
            (R = ⊤ ∨ ∃ (a Nδ : ℕ) (xiR : ℝ)
                (Fδ : Fin Nδ → EuclideanSpace ℂ (interval L 0 L → Fin q) →L[ℂ]
                  EuclideanSpace ℂ (interval L 0 L → Fin q)),
                R = intervalTrimSubspace L q 0 L xiR (fun k ↦
                  (stdOrthonormalBasis ℂ ↥(⨆ x : Fin a → Fin Nδ,
                    S0.map ((List.ofFn (fun j ↦ Fδ (x j))).prod :
                      EuclideanSpace ℂ (interval L 0 L → Fin q) →ₗ[ℂ]
                        EuclideanSpace ℂ (interval L 0 L → Fin q)) :
                      Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) k :
                    EuclideanSpace ℂ (interval L 0 L → Fin q)))) ∧
            Submodule.IsCloseTo delta (nativeFullIntervalSpace L q R) (G (etaLD - μ)) ∧
            Orthonormal ℂ ψ ∧
            (∀ i, ψ i ∈ (nativeFullIntervalSpace L q R).ritzSubspace
              (Matrix.isSymmetric_toEuclideanLin_iff.mpr hRaw)
              (Module.finrank ℂ (G (etaLD - μ)))) ∧
            (∀ i, IsOpenMPS L q bond (fun x ↦ ψ i x)) ∧
            ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin H (ψ i))).re ≤
              minEigenvalue hRaw + (etaLD - μ) + δ := by
  obtain ⟨C, Cr, K, hC, hCeta, hCr, hK, hout⟩ :=
    exists_low_density_tree_algorithm_output etaLD hLD
  refine ⟨C, Cr, K, hC, hCeta, hCr, hK, ?_⟩
  intro L q m μ hq hqm hμ hμLD w mi g u ell D Φ h0 h1 config H hRaw G rG
  have hK1 : (0 : ℝ) < (Nat.clog 2 L : ℝ) + 1 := by positivity
  have hw : 0 < w := by dsimp only [w]; positivity
  have hw_eq : 3 * w * ((Nat.clog 2 L : ℝ) + 1) = μ := by
    dsimp only [w]
    field_simp [hK1.ne']
  have hdepth1 : 3 * w * ((Nat.clog 2 L : ℝ) + 1) ≤ etaLD := by
    linarith only [hw_eq, hμLD]
  have hdepth0 : 3 * w * (Nat.clog 2 L : ℝ) ≤ etaLD := by
    nlinarith only [hdepth1, hw]
  obtain ⟨hell, hlogD, N, F, hN, htree⟩ := hout L q m w hq hqm hw Φ h0 h1
  obtain ⟨Dref, hDref, hbeta⟩ := htree hdepth0
  refine ⟨hell, hlogD, N, F, hN, Dref, hDref, fun beta hbeta0 hbeta1 ↦ ?_⟩
  obtain ⟨hs, op, hlit, hnodes, hroot, hrootMPS, hfin⟩ := hbeta beta hbeta0 hbeta1
  with_reducible refine ⟨hs, op, hlit, hnodes, hroot, hrootMPS, fun δ hδ hδ1 ↦ ?_⟩
  have hwin : etaLD - 3 * w * (Nat.clog 2 L : ℝ) - 3 * w = etaLD - μ := by
    linarith only [hw_eq]
  obtain ⟨delta, R, bond, ψ, hd0, hd1, hdesc, hclose, hψ, hψmem, hψMPS, hψE⟩ :=
    hfin hdepth1 δ hδ hδ1
  obtain ⟨ψ, hψ, hψmem, hψMPS, hψE⟩ : ∃ ψ : Fin (Module.finrank ℂ
      (G (etaLD - 3 * w * (Nat.clog 2 L : ℝ) - 3 * w))) → EuclideanSpace ℂ (Fin L → Fin q),
      Orthonormal ℂ ψ ∧
      (∀ i, ψ i ∈ (nativeFullIntervalSpace L q R).ritzSubspace
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hRaw)
        (Module.finrank ℂ (G (etaLD - 3 * w * (Nat.clog 2 L : ℝ) - 3 * w)))) ∧
      (∀ i, IsOpenMPS L q bond (fun x ↦ ψ i x)) ∧
      ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin H (ψ i))).re ≤
        minEigenvalue hRaw + (etaLD - 3 * w * (Nat.clog 2 L : ℝ) - 3 * w) + δ := by
    with_reducible exact ⟨ψ, hψ, hψmem, hψMPS, hψE⟩
  have hGeq : G (etaLD - 3 * w * (Nat.clog 2 L : ℝ) - 3 * w) = G (etaLD - μ) := congrArg G hwin
  have hdimEq : Module.finrank ℂ (G (etaLD - μ)) =
      Module.finrank ℂ (G (etaLD - 3 * w * (Nat.clog 2 L : ℝ) - 3 * w)) :=
    congrArg (fun S : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)) ↦ Module.finrank ℂ S)
      hGeq.symm
  let ψ' : Fin (Module.finrank ℂ (G (etaLD - μ))) → EuclideanSpace ℂ (Fin L → Fin q) :=
    fun i ↦ ψ (i.cast hdimEq)
  refine ⟨delta, R, bond, ψ', hd0, hd1, hdesc, ?_, ?_, ?_, fun i ↦ hψMPS _, fun i ↦ ?_⟩
  · simpa only [G, hwin] using hclose
  · rw [orthonormal_iff_ite]
    intro i j
    have h := orthonormal_iff_ite.mp hψ (i.cast hdimEq) (j.cast hdimEq)
    simpa [ψ', Fin.ext_iff] using h
  · intro i
    simpa only [ψ', hdimEq] using hψmem (i.cast hdimEq)
  · simpa only [ψ', hwin] using hψE (i.cast hdimEq)

/-- **Obstruction to the printed state count `r = dim G(η_LD)` in ALVV Theorem `t:alg2`.**
On a two-qubit nearest-neighbour chain (`L = 2, q = 2`) with `0 ≤ h₀ ≤ 1` and eigenvalues
`{0, 9/10, 9/10, 9/10}`, the window `[E₀, E₀ + 1]` is the entire 4-dimensional space (`r = 4`).
For `μ = 1/2` and `δ = 1/100`, the energy cap `E₀ + η_LD - μ + δ = 51/100` cannot hold for 4
orthonormal states: any orthonormal basis sums to `Tr(H) = 27/10 > 4 · (51/100) = 51/25`.
Thus the printed full-window count `r = dim G(η_LD)` of ALVV, arXiv:1602.08828v2,
Theorem `t:alg2`, lines 1869–1870, is false-source; the exact-margin specialization
`exists_low_density_tree_algorithm_output_exact_margin` provides the guaranteed
shortened-window count `dim G(η_LD - μ)`. See
`docs/paper-gaps/alvv16_low_energy_family_scope.tex`. -/
theorem exists_chain_no_orthonormal_full_window_energy_le :
    ∃ (Φ : ManyBody.BondInteraction 2 2) (h0 : ∀ i, 0 ≤ Φ.term i),
      (∀ i, Φ.term i ≤ 1) ∧
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      Module.finrank ℂ (G 1) = 4 ∧
      ¬ ∃ (ψ : Fin (Module.finrank ℂ (G 1)) → EuclideanSpace ℂ (Fin 2 → Fin 2)),
        Orthonormal ℂ ψ ∧
        ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin H (ψ i))).re ≤
          minEigenvalue hRaw + 1 - 1 / 2 + 1 / 100 := by
  classical
  let z0 : Fin 2 → Fin 2 := fun _ ↦ 0
  let d : (Fin 2 → Fin 2) → ℂ := fun x ↦ if x = z0 then 0 else (9 / 10 : ℂ)
  let M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := Matrix.diagonal d
  have hM0 : 0 ≤ M := by
    rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_diagonal_iff]
    intro x
    dsimp only [d]
    split_ifs
    · exact le_rfl
    · rw [Complex.le_def]
      norm_num
  have hM1 : M ≤ 1 := by
    rw [Matrix.le_iff]
    have hsub : (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) - M =
        Matrix.diagonal (fun x ↦ 1 - d x) := by
      ext x y
      by_cases hxy : x = y <;> simp [M, hxy]
    rw [hsub, Matrix.posSemidef_diagonal_iff]
    intro x
    dsimp only [d]
    split_ifs
    · rw [sub_zero, Complex.le_def]; norm_num
    · rw [Complex.le_def]; norm_num
  let Φ : ManyBody.BondInteraction 2 2 :=
    { term := fun _ ↦ M
      mem := fun i ↦ by
        have hi : ManyBody.interval 2 i.val (i.val + 2) = Finset.univ := by
          ext v
          simp only [ManyBody.mem_interval, Finset.mem_univ, iff_true]
          omega
        rw [hi, ManyBody.supportedOperators_univ]
        trivial }
  have h0 : ∀ i, 0 ≤ Φ.term i := fun _ ↦ hM0
  have h1 : ∀ i, Φ.term i ≤ 1 := fun _ ↦ hM1
  refine ⟨Φ, h0, h1, ?_⟩
  dsimp only
  set H := Φ.hamiltonian
  have hH_eq : H = M := by
    change ∑ i : Fin 1, Φ.term i = M
    simp [Φ]
  let hRaw : H.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  have hH0 : 0 ≤ H := by rw [hH_eq]; exact hM0
  have hH1 : H ≤ 1 := by rw [hH_eq]; exact hM1
  have hH0_psd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hH0
  have h1H_psd : (1 - H).PosSemidef := Matrix.le_iff.mp hH1
  -- Every eigenvalue of `H` lies in `[0, 1]`.
  have heig_nonneg : ∀ j, 0 ≤ hRaw.eigenvalues j :=
    fun j ↦ hH0_psd.eigenvalues_nonneg j
  have heig_le_one : ∀ j, hRaw.eigenvalues j ≤ 1 := by
    intro j
    let v := hRaw.eigenvectorBasis j
    let vf : (Fin 2 → Fin 2) → ℂ := fun x ↦ v.ofLp x
    have hv_norm : ‖v‖ = 1 := hRaw.eigenvectorBasis.orthonormal.1 j
    have hv_inner : star vf ⬝ᵥ vf = 1 := by
      have h1 : inner ℂ v v = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hv_norm]
        simp
      rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    have hv_eig : H *ᵥ vf = (hRaw.eigenvalues j : ℂ) • vf :=
      hRaw.mulVec_eigenvectorBasis j
    have hq := h1H_psd.dotProduct_mulVec_nonneg vf
    have hval : star vf ⬝ᵥ (1 - H) *ᵥ vf = 1 - (hRaw.eigenvalues j : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_sub, dotProduct_smul,
        hv_inner, smul_eq_mul, mul_one]
    rw [hval] at hq
    have hre : 0 ≤ (1 - (hRaw.eigenvalues j : ℂ)).re := (RCLike.nonneg_iff.mp hq).1
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith
  -- `minEigenvalue hRaw = 0`, attained at `e0 = Pi.single z0 1`.
  have hmin_ge : 0 ≤ minEigenvalue hRaw := by
    obtain ⟨j, hj⟩ := minEigenvalue_achieved hRaw
    rw [← hj]
    exact heig_nonneg j
  have hmin_le : minEigenvalue hRaw ≤ 0 := by
    have hsub := sub_minEigenvalue_smul_one_posSemidef hRaw
    let e0 : ManyBody.Config (fun _ : Fin 2 ↦ Fin 2) → ℂ := Pi.single z0 1
    have hHe0 : H *ᵥ e0 = 0 := by
      ext x
      rw [hH_eq]
      simp only [M, e0, d, Matrix.mulVec_diagonal, Pi.zero_apply]
      by_cases hxz : x = z0
      · subst hxz; simp
      · simp [hxz]
    have hq := hsub.dotProduct_mulVec_nonneg e0
    have hval : star e0 ⬝ᵥ (H - (minEigenvalue hRaw : ℂ) • 1) *ᵥ e0 =
        -(minEigenvalue hRaw : ℂ) := by
      rw [Matrix.sub_mulVec, hHe0, zero_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_neg, dotProduct_smul, smul_eq_mul]
      have hdot : star e0 ⬝ᵥ e0 = 1 := by
        simp [e0, dotProduct, Pi.single_apply]
      rw [hdot, mul_one]
    rw [hval] at hq
    have hre : 0 ≤ (-(minEigenvalue hRaw : ℂ)).re := (RCLike.nonneg_iff.mp hq).1
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    linarith
  have hmin_eq : minEigenvalue hRaw = 0 := le_antisymm hmin_le hmin_ge
  -- Therefore `G 1 = ⊤`, so `finrank (G 1) = 4`.
  have hG_top : Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
      (minEigenvalue hRaw + 1) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← hRaw.eigenvectorBasis.sum_repr' x]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨j, by rw [hmin_eq, zero_add]; exact heig_le_one j, rfl⟩
  have hdim : Module.finrank ℂ
      (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
        (minEigenvalue hRaw + 1)) = 4 := by
    rw [hG_top, finrank_top]
    simp
  with_reducible refine ⟨hdim, fun hex ↦ ?_⟩
  obtain ⟨ψ, hψ, hE⟩ : ∃ ψ : Fin (Module.finrank ℂ
      (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
        (minEigenvalue hRaw + 1))) → EuclideanSpace ℂ (Fin 2 → Fin 2),
      Orthonormal ℂ ψ ∧ ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin H (ψ i))).re ≤
        minEigenvalue hRaw + 1 - 1 / 2 + 1 / 100 := by
    with_reducible exact hex
  -- Build the unitary matrix `U` whose columns are `ψ ∘ e`, where `e : (Fin 2 → Fin 2) ≃ Fin 4`.
  let e : (Fin 2 → Fin 2) ≃ Fin (Module.finrank ℂ
      (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
        (minEigenvalue hRaw + 1))) :=
    Fintype.equivOfCardEq (by simp [hdim])
  let U : Matrix (ManyBody.Config (fun _ : Fin 2 ↦ Fin 2))
      (ManyBody.Config (fun _ : Fin 2 ↦ Fin 2)) ℂ := fun x y ↦ (ψ (e y)).ofLp x
  have hUHU : Uᴴ * U = 1 := by
    ext y₁ y₂
    change (∑ x : Fin 2 → Fin 2, star ((ψ (e y₁)).ofLp x) * (ψ (e y₂)).ofLp x) =
      if y₁ = y₂ then 1 else 0
    have hinner : ∑ x : Fin 2 → Fin 2, star ((ψ (e y₁)).ofLp x) * (ψ (e y₂)).ofLp x =
        inner ℂ (ψ (e y₁)) (ψ (e y₂)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp hψ]
    simp
  have hUUH : U * Uᴴ = 1 := mul_eq_one_comm.mp hUHU
  have htrace_eq : ∑ y : Fin 2 → Fin 2, inner ℂ (ψ (e y)) (Matrix.toEuclideanLin H (ψ (e y))) =
      H.trace := by
    have h1 : ∑ y : Fin 2 → Fin 2, inner ℂ (ψ (e y)) (Matrix.toEuclideanLin H (ψ (e y))) =
        (Uᴴ * H * U).trace := by
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      calc inner ℂ (ψ (e y)) (Matrix.toEuclideanLin H (ψ (e y)))
          = ∑ x : Fin 2 → Fin 2, star ((ψ (e y)).ofLp x) *
              ∑ z : Fin 2 → Fin 2, H x z * (ψ (e y)).ofLp z := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [mul_comm]
            rfl
        _ = ∑ z : Fin 2 → Fin 2, (∑ x : Fin 2 → Fin 2, star ((ψ (e y)).ofLp x) * H x z) *
              (ψ (e y)).ofLp z := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
            ring
        _ = (Uᴴ * H * U) y y := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Matrix.mul_apply]
            rfl
    rw [h1, Matrix.trace_mul_cycle, hUUH, Matrix.one_mul]
  have hH_trace : H.trace = (27 / 10 : ℂ) := by
    rw [hH_eq]
    simp only [M, Matrix.trace_diagonal, d]
    have hcard : (Finset.univ : Finset (Fin 2 → Fin 2)).card = 4 := by simp
    have hsum : ∑ x : Fin 2 → Fin 2, (if x = z0 then (0 : ℂ) else 9 / 10) =
        ((Finset.univ.erase z0).card : ℂ) * (9 / 10 : ℂ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      simp only [↓reduceIte, zero_add]
      have hconst : ∑ x ∈ Finset.univ.erase z0, (if x = z0 then (0 : ℂ) else 9 / 10) =
          ∑ _x ∈ Finset.univ.erase z0, (9 / 10 : ℂ) :=
        Finset.sum_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, Finset.card_erase_of_mem (Finset.mem_univ z0), hcard]
    norm_num
  have hsum_re : ∑ y : Fin 2 → Fin 2,
      (inner ℂ (ψ (e y)) (Matrix.toEuclideanLin H (ψ (e y)))).re = 27 / 10 := by
    have h := congrArg Complex.re htrace_eq
    rw [Complex.re_sum, hH_trace] at h
    norm_num at h
    exact h
  have hsum_le : ∑ y : Fin 2 → Fin 2,
      (inner ℂ (ψ (e y)) (Matrix.toEuclideanLin H (ψ (e y)))).re ≤ 4 * (51 / 100 : ℝ) := by
    calc ∑ y : Fin 2 → Fin 2,
            (inner ℂ (ψ (e y)) (Matrix.toEuclideanLin H (ψ (e y)))).re
        ≤ ∑ _y : Fin 2 → Fin 2, (51 / 100 : ℝ) := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            have hEy := hE (e y)
            linarith only [hEy, hmin_eq]
      _ = 4 * (51 / 100 : ℝ) := by simp
  linarith only [hsum_re, hsum_le]

end TNLean.MPS.AreaLaw.ALVV

end LowDensityAlgorithmOutput
