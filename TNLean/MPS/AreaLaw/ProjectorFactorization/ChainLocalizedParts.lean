/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.ChainScale
public import TNLean.MPS.AreaLaw.ProjectorFactorization.StationaryBoundary
public import QICLean.ManyBody.Hamiltonian.InteractionPicture
import QICLean.Analysis.Real.ExplicitThresholds
import QICLean.ManyBody.Hamiltonian.GaussianFilterLocality
import QICLean.ManyBody.Dynamics.ProjectedRelativeEvolution
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.TraceNorm.RectangularTraceNorm

/-!
# The localized filtered parts of a chain Hamiltonian

In the proof of Lemma 1 of Hastings, *An area law for one-dimensional quantum systems*
(arXiv:0705.2024v4, `References/0705.2024/law16.tex`, appendix, lines 816–828), each part
`H_L`, `H_B`, `H_R` of the three-way splitting is filtered with a Gaussian in time, and the
filtered part `H_tilde_L` is approximated by an operator `M_L` with `M_L - H_L` supported near
the cut.

This file supplies `M_L`, `M_B`, `M_R` for a chain Hamiltonian of range `R`. For a part `W`
and a set of sites `K`, put `M = W + E_K(W_tilde - W)`, with `E_K` the normalized partial trace
onto `K`. Then `M - W` acts on `K` and `M` is Hermitian. Take `K` to be the `ℓ`-neighbourhood
of the window supporting the commutator `[H, W]`. The chain Lieb–Robinson bound localizes
`τ_s(i[H, W])` onto `K` with error
`ε = 3 (ManyBody.boundaryCommutatorConst R J²) e^{v T - ℓ/ρ}` for `|s| ≤ T`. The buffer has two
intervals and twice the commutator bound. Localizing the Gaussian filter gives
`‖W_tilde - M‖ ≤ T ε + 2 ‖[H, W]‖ √(2h/π) e^{-T²/(2h)}`, `h = q' / ΔE²`. The time rate
depends only on the range and the budget.

**Local fix (error of the localized parts, lines 816–828):** the source prints
`‖M_L - H_L‖ ≤ O(ΔE⁻¹ J² e^{-l/3ξ})`, which cannot hold in general. The bound proved here is
on `‖H_tilde_L - M_L‖`, which is what the next step of the source uses, with `M_L - H_L`
supported near the cut. Documented in
https://sirui-lu.com/QICLean/paper-gaps/hastings07_filtered_part_localization.pdf.

The propagation bound counts intervals. A left or right commutator has one
interval of support, and a buffer commutator has at most two. Writing
`ρ = max(1,R)` and `v` for the time rate, the spatial error per interval
is proportional to `3 exp(v T - ℓ/ρ)`.

## Main results

* `norm_gaussianFilteredTerm_partialHamiltonian_cutLeftSupports_sub_localized_le`,
  `norm_gaussianFilteredTerm_partialHamiltonian_cutRightSupports_sub_localized_le`,
  `norm_gaussianFilteredTerm_partialHamiltonian_cutBufferSupports_sub_localized_le`: the bounds
  on `‖H_tilde_• - M_•‖`.
* `isSupportedOn_localized_sub_self`: `M - W` acts on `K`.
* `isHermitian_partialHamiltonian_cutLeftSupports_localized`,
  `isHermitian_partialHamiltonian_cutRightSupports_localized`,
  `isHermitian_partialHamiltonian_cutBufferSupports_localized`: the operators `M_•` are
  Hermitian.
* `ManyBody.ChainInteraction.partialHamiltonian_cutLeftSupports_eq_zero_of_le`: the left part
  vanishes when `j ≤ m`.

## References

* M. B. Hastings, *An area law for one-dimensional quantum systems*, J. Stat. Mech. (2007)
  P08024, arXiv:0705.2024v4, `law16.tex`, appendix, lines 816–828.

## The boundary operator of Hastings' approximate factorization

The last two steps of the proof of Lemma 1 in Hastings, *An area law for one-dimensional
quantum systems* (arXiv:0705.2024v4, `References/0705.2024/law16.tex`, lines 881–901), turn
the Gaussian time average `P_q(H)`, which is close to the ground-state projector `P₀` on the
range of the cut-offs `O_L O_R` (eq. `moved`), into an operator `O_B` supported near the cut:

* eq. `last` (lines 881–897): with `A = H₀` and `B = H − H₀`, so that `A + B = H`, the
  interaction-picture average `P_B` satisfies `‖P_B O_L O_R − P₀‖ ≤ ε₀ + √η θ` whenever
  `‖P_q(H) O_L O_R − P₀‖ ≤ ε₀` and `‖H₀ O_L O_R‖ ≤ θ`;
* lines 898–901: `P_B` is within an exponentially small error of an operator `O_B` with
  `‖O_B‖ ≤ 1`, supported on the `ℓ'`-neighbourhood of the support `Z` of `H − H₀`.

Combining the two gives the boundary operator of Lemma 1. In the application
`H₀ = M_L + M_R`, the cut-offs `O_L`, `O_R` are those of the localized parts, and `Z` is the
window carrying `H − H₀`.

**Scope restriction (contiguous chains):** The physical sites are `Fin L`, as in the
Lieb–Robinson estimates of `BoundaryLocalization.lean`; see
`docs/paper-gaps/tnlean_one_dimensional_connected_domain_scope.tex`.

### Main results

* `interactionAverage_add_smul_one`: the interaction-picture average is unchanged when its
  first generator is shifted by a real scalar.
* `TNLean.MPS.AreaLaw.exists_boundaryOperator_factorization` gives the boundary operator
  for the Hamiltonian shifted to ground energy zero. The same operator also controls
  the adjoint action on the stationary ground subspace.

### References

* M. B. Hastings, *An area law for one-dimensional quantum systems*, J. Stat. Mech. (2007)
  P08024, arXiv:0705.2024v4, `law16.tex`, lines 246–267 (Lemma 1) and 881–901.
-/

@[expose] public section

section

open ManyBody (rangeStep intervalCount card_interval_le interval mem_interval ChainInteraction)
open ManyBody (cutLeftSupports cutRightSupports cutBufferSupports boundaryCommutatorConst
  graphNeighborhood)
open ManyBody (gaussianFilteredTerm regionExpectation isHermitian_regionExpectation
  isHermitian_gaussianFilteredTerm)

open GaussianFilter Matrix QuantumCircuit
open scoped Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-! ### The localized operator -/

section Localized

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The difference `M - W = E_K(W_tilde - W)` acts on `K`.
Hastings, arXiv:0705.2024v4, `law16.tex`, appendix, lines 816–828 (`M_L - H_L` supported near
the cut). -/
theorem isSupportedOn_localized_sub_self (K : Finset ι)
    (W X : Matrix (ι → Fin d) (ι → Fin d) ℂ) :
    ManyBody.IsSupportedOn (X := fun _ ↦ Fin d) (W + regionExpectation K X - W) K := by
  rw [add_sub_cancel_left]
  exact (ManyBody.regionExpectation_mem_supportedOperators K X)

/-- The localized operator `M = W + E_K(W_tilde - W)` of a Hermitian `W` is Hermitian.
Hastings, arXiv:0705.2024v4, `law16.tex`, appendix, lines 816–828. -/
theorem isHermitian_localized (q' ΔE : ℝ) {H W : Matrix (ι → Fin d) (ι → Fin d) ℂ}
    (hH : H.IsHermitian) (hW : W.IsHermitian) (K : Finset ι) :
    (W + regionExpectation K (gaussianFilteredTerm q' ΔE H W - W)).IsHermitian := by
  exact hW.add (isHermitian_regionExpectation (D := K) ((isHermitian_gaussianFilteredTerm
      q' ΔE hH hW).sub hW))

end Localized

section ChainParts

variable {L q R : ℕ} {J : ℝ}

/-- **Localizing a filtered operator on the chain.** If `[H, W]` is supported on `S`, with
`|S| ≤ n` and `‖[H, W]‖ ≤ c`, then `M = W + E_K(W_tilde - W)`, with `K` the
`ℓ`-neighbourhood of `S`, satisfies
`‖W_tilde - M‖ ≤ T ε + 2 c √(2h/π) e^{-T²/(2h)}` with `ε = 3 n c e^{v T - ℓ/ρ}`.
Hastings, arXiv:0705.2024v4, `law16.tex`, appendix, lines 816–828; the bound is on
`‖H_tilde_L - M_L‖`, see https://sirui-lu.com/QICLean/paper-gaps/hastings07_filtered_part_localization.pdf. -/
theorem _root_.TNLean.MPS.AreaLaw.norm_gaussianFilteredTerm_sub_localized_le_of_commutator
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : h.HasRangeBudget J)
        (hq : 1 ≤ q) (q' ΔE : ℝ)
    (W : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (S : Finset (Fin L)) (n : ℕ) (c : ℝ)
    (hS : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h.hamiltonian * W - W * h.hamiltonian) S)
    (hSn : intervalCount S ≤ n) (hc : ‖h.hamiltonian * W - W * h.hamiltonian‖ ≤ c)
    {ℓ T : ℝ} (hT : 0 ≤ T) :
    ‖gaussianFilteredTerm q' ΔE h.hamiltonian W -
        (W + regionExpectation (graphNeighborhood (SimpleGraph.pathGraph L) S ⌊ℓ⌋₊)
          (gaussianFilteredTerm q' ΔE h.hamiltonian W - W))‖ ≤
      T * (3 * (n : ℝ) * c *
          Real.exp (chainTimeRate R J * T - ℓ / rangeStep R)) +
        2 * c * (Real.sqrt (2 * (q' / ΔE ^ 2).toNNReal / Real.pi) *
          Real.exp (-T ^ 2 / (2 * (q' / ΔE ^ 2).toNNReal))) := by
  have : NeZero q := ⟨by omega⟩
  set C := h.hamiltonian * W - W * h.hamiltonian with hC
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  have hv := chainTimeRate_nonneg R J
  have hA : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (Complex.I • C) S := by
    change _ ∈ ManyBody.supportedOperators _ _
    exact (SMulMemClass.smul_mem _ hS)
  have hloc : ∀ s ∈ Set.Icc (-T) T,
      ‖hermitianUnitaryPath h.hamiltonian s * (Complex.I • C) *
          hermitianUnitaryPath h.hamiltonian (-s) -
        regionExpectation (graphNeighborhood (SimpleGraph.pathGraph L) S ⌊ℓ⌋₊)
          (hermitianUnitaryPath h.hamiltonian s * (Complex.I • C) *
            hermitianUnitaryPath h.hamiltonian (-s))‖ ≤
        3 * (n : ℝ) * c *
          Real.exp (chainTimeRate R J * T - ℓ / rangeStep R) := by
    intro s hs
    have hlr := ManyBody.ChainInteraction.HasRangeBudget.norm_sub_regionExpectation_le
      hh hhJ hA hSn ℓ s
    have hsT : |s| ≤ T := abs_le.mpr hs
    have hnorm : ‖Complex.I • C‖ ≤ c := by
      rw [norm_smul, Complex.norm_I, one_mul]; exact hc
    refine hlr.trans ?_
    have hexp : Real.exp (chainTimeRate R J * |s| - ℓ / rangeStep R) ≤
        Real.exp (chainTimeRate R J * T - ℓ / rangeStep R) :=
      Real.exp_mul_sub_le_exp_mul_sub hv hsT
    gcongr
  refine (ManyBody.norm_gaussianFilteredTerm_sub_localized_le q' ΔE
      (ManyBody.Interaction.isHermitian_hamiltonian hh) W _ hT
    (by positivity) hloc).trans ?_
  gcongr

/-- **The localized left part.** With `K` the `ℓ`-neighbourhood of the window
`[j - m - 2R, j - m + R)` that supports `[H, H_L]`, the operator
`M_L = H_L + E_K(H_tilde_L - H_L)` satisfies
`‖H_tilde_L - M_L‖ ≤ T ε + 2 (ManyBody.boundaryCommutatorConst R J²) √(2h/π) e^{-T²/(2h)}`, with
`ε = 3 (ManyBody.boundaryCommutatorConst R J²) e^{v T - ℓ/ρ}` and `h = q' / ΔE²`.
Hastings, arXiv:0705.2024v4, `law16.tex`, appendix, lines 816–828. The source bounds
`‖M_L - H_L‖`; the bound here is on `‖H_tilde_L - M_L‖`, see
https://sirui-lu.com/QICLean/paper-gaps/hastings07_filtered_part_localization.pdf. -/
theorem norm_gaussianFilteredTerm_partialHamiltonian_cutLeftSupports_sub_localized_le
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : h.HasRangeBudget J)
        (hq : 1 ≤ q) (j m : ℕ) (q' ΔE : ℝ) {ℓ T : ℝ}
    (hT : 0 ≤ T) :
    ‖gaussianFilteredTerm q' ΔE h.hamiltonian (h.partialHamiltonian (cutLeftSupports L R j m)) -
        (h.partialHamiltonian (cutLeftSupports L R j m) + regionExpectation
          (graphNeighborhood (SimpleGraph.pathGraph L)
            (interval L (j - m - 2 * R) (j - m + R)) ⌊ℓ⌋₊)
          (gaussianFilteredTerm q' ΔE h.hamiltonian
              (h.partialHamiltonian (cutLeftSupports L R j m)) -
            h.partialHamiltonian (cutLeftSupports L R j m)))‖ ≤
      T * (3 * (boundaryCommutatorConst R * J ^ 2) *
          Real.exp (chainTimeRate R J * T - ℓ / rangeStep R)) +
        2 * (boundaryCommutatorConst R * J ^ 2) *
          (Real.sqrt (2 * (q' / ΔE ^ 2).toNNReal / Real.pi) *
            Real.exp (-T ^ 2 / (2 * (q' / ΔE ^ 2).toNNReal))) := by
  simpa only [Nat.cast_one, mul_one] using
    norm_gaussianFilteredTerm_sub_localized_le_of_commutator h hh hhJ hq q' ΔE _ _ 1 _
      (h.isSupportedOn_commutator_partialHamiltonian_cutLeftSupports j m)
      (ManyBody.intervalCount_interval_le _ _ _)
      (hhJ.commutator_left_le j m) hT

/-- **The localized right part.** With `K` the `ℓ`-neighbourhood of the window
`[j + m - R, j + m + 2R)` that supports `[H, H_R]`, the operator
`M_R = H_R + E_K(H_tilde_R - H_R)` satisfies
`‖H_tilde_R - M_R‖ ≤ T ε + 2 (ManyBody.boundaryCommutatorConst R J²) √(2h/π) e^{-T²/(2h)}`, with
`ε = 3 (ManyBody.boundaryCommutatorConst R J²) e^{v T - ℓ/ρ}` and `h = q' / ΔE²`.
Hastings, arXiv:0705.2024v4, `law16.tex`, appendix, lines 816–828; see
https://sirui-lu.com/QICLean/paper-gaps/hastings07_filtered_part_localization.pdf. -/
theorem norm_gaussianFilteredTerm_partialHamiltonian_cutRightSupports_sub_localized_le
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : h.HasRangeBudget J)
        (hq : 1 ≤ q) (j m : ℕ) (q' ΔE : ℝ) {ℓ T : ℝ}
    (hT : 0 ≤ T) :
    ‖gaussianFilteredTerm q' ΔE h.hamiltonian (h.partialHamiltonian (cutRightSupports L R j m)) -
        (h.partialHamiltonian (cutRightSupports L R j m) + regionExpectation
          (graphNeighborhood (SimpleGraph.pathGraph L)
            (interval L (j + m - R) (j + m + 2 * R)) ⌊ℓ⌋₊)
          (gaussianFilteredTerm q' ΔE h.hamiltonian
              (h.partialHamiltonian (cutRightSupports L R j m)) -
            h.partialHamiltonian (cutRightSupports L R j m)))‖ ≤
      T * (3 * (boundaryCommutatorConst R * J ^ 2) *
          Real.exp (chainTimeRate R J * T - ℓ / rangeStep R)) +
        2 * (boundaryCommutatorConst R * J ^ 2) *
          (Real.sqrt (2 * (q' / ΔE ^ 2).toNNReal / Real.pi) *
            Real.exp (-T ^ 2 / (2 * (q' / ΔE ^ 2).toNNReal))) := by
  simpa only [Nat.cast_one, mul_one] using
    norm_gaussianFilteredTerm_sub_localized_le_of_commutator h hh hhJ hq q' ΔE _ _ 1 _
      (h.isSupportedOn_commutator_partialHamiltonian_cutRightSupports j m)
      (ManyBody.intervalCount_interval_le _ _ _)
      (hhJ.commutator_right_le j m) hT

/-- **The localized buffer part.** With `K` the `ℓ`-neighbourhood of the union of the two
windows that supports `[H, H_B]`, the operator `M_B = H_B + E_K(H_tilde_B - H_B)` satisfies
`‖H_tilde_B - M_B‖ ≤ T ε + 4 (ManyBody.boundaryCommutatorConst R J²) √(2h/π) e^{-T²/(2h)}`, with
`ε = 6 (2 ManyBody.boundaryCommutatorConst R J²) e^{v T - ℓ/ρ}` and `h = q' / ΔE²`.
Hastings, arXiv:0705.2024v4, `law16.tex`, appendix, lines 816–828; see
https://sirui-lu.com/QICLean/paper-gaps/hastings07_filtered_part_localization.pdf. -/
theorem norm_gaussianFilteredTerm_partialHamiltonian_cutBufferSupports_sub_localized_le
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : h.HasRangeBudget J)
        (hq : 1 ≤ q) (j m : ℕ) (q' ΔE : ℝ) {ℓ T : ℝ}
    (hT : 0 ≤ T) :
    ‖gaussianFilteredTerm q' ΔE h.hamiltonian (h.partialHamiltonian (cutBufferSupports L R j m)) -
        (h.partialHamiltonian (cutBufferSupports L R j m) + regionExpectation
          (graphNeighborhood (SimpleGraph.pathGraph L) (interval L (j - m - 2 * R) (j - m + R) ∪
            interval L (j + m - R) (j + m + 2 * R)) ⌊ℓ⌋₊)
          (gaussianFilteredTerm q' ΔE h.hamiltonian
              (h.partialHamiltonian (cutBufferSupports L R j m)) -
            h.partialHamiltonian (cutBufferSupports L R j m)))‖ ≤
      T * (6 *
          (2 * (boundaryCommutatorConst R * J ^ 2)) *
          Real.exp (chainTimeRate R J * T - ℓ / rangeStep R)) +
        2 * (2 * (boundaryCommutatorConst R * J ^ 2)) *
          (Real.sqrt (2 * (q' / ΔE ^ 2).toNNReal / Real.pi) *
            Real.exp (-T ^ 2 / (2 * (q' / ΔE ^ 2).toNNReal))) := by
  have hcount : intervalCount (interval L (j - m - 2 * R) (j - m + R) ∪
      interval L (j + m - R) (j + m + 2 * R)) ≤ 2 :=
    (ManyBody.intervalCount_union_le _ _).trans
      (Nat.add_le_add (ManyBody.intervalCount_interval_le _ _ _)
        (ManyBody.intervalCount_interval_le _ _ _))
  simpa only [Nat.cast_ofNat, show (3 : ℝ) * 2 = 6 by norm_num] using
    norm_gaussianFilteredTerm_sub_localized_le_of_commutator h hh hhJ hq q' ΔE _ _ 2 _
      (h.isSupportedOn_commutator_partialHamiltonian_cutBufferSupports j m) hcount
      (hhJ.commutator_buffer_le j m) hT

/-- The localized left part `M_L` is Hermitian.
Hastings, arXiv:0705.2024v4, `law16.tex`, appendix, lines 816–828. -/
theorem isHermitian_partialHamiltonian_cutLeftSupports_localized
    (h : ChainInteraction L q R)
    (hh : ∀ X, (h.term X).IsHermitian)
    (j m : ℕ) (q' ΔE : ℝ) (K : Finset (Fin L)) :
    (h.partialHamiltonian (cutLeftSupports L R j m) + regionExpectation K
      (gaussianFilteredTerm q' ΔE h.hamiltonian (h.partialHamiltonian (cutLeftSupports L R j m)) -
        h.partialHamiltonian (cutLeftSupports L R j m))).IsHermitian :=
  isHermitian_localized q' ΔE (ManyBody.Interaction.isHermitian_hamiltonian hh)
      (ManyBody.LocalInteraction.isHermitian_partialHamiltonian fun X _ ↦ hh X) K

/-- The localized right part `M_R` is Hermitian.
Hastings, arXiv:0705.2024v4, `law16.tex`, appendix, lines 816–828. -/
theorem isHermitian_partialHamiltonian_cutRightSupports_localized
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian)
    (j m : ℕ) (q' ΔE : ℝ) (K : Finset (Fin L)) :
    (h.partialHamiltonian (cutRightSupports L R j m) + regionExpectation K
      (gaussianFilteredTerm q' ΔE h.hamiltonian (h.partialHamiltonian (cutRightSupports L R j m)) -
        h.partialHamiltonian (cutRightSupports L R j m))).IsHermitian :=
  isHermitian_localized q' ΔE (ManyBody.Interaction.isHermitian_hamiltonian hh)
      (ManyBody.LocalInteraction.isHermitian_partialHamiltonian fun X _ ↦ hh X) K

/-- The localized buffer part `M_B` is Hermitian.
Hastings, arXiv:0705.2024v4, `law16.tex`, appendix, lines 816–828. -/
theorem isHermitian_partialHamiltonian_cutBufferSupports_localized
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian)
    (j m : ℕ) (q' ΔE : ℝ) (K : Finset (Fin L)) :
    (h.partialHamiltonian (cutBufferSupports L R j m) + regionExpectation K
      (gaussianFilteredTerm q' ΔE h.hamiltonian (h.partialHamiltonian (cutBufferSupports L R j m)) -
        h.partialHamiltonian (cutBufferSupports L R j m))).IsHermitian :=
  isHermitian_localized q' ΔE (ManyBody.Interaction.isHermitian_hamiltonian hh)
      (ManyBody.LocalInteraction.isHermitian_partialHamiltonian fun X _ ↦ hh X) K

end ChainParts

end TNLean.MPS.AreaLaw

end

section

open ManyBody (rangeStep intervalCount ChainInteraction)

open Matrix MeasureTheory ProbabilityTheory QuantumCircuit
open scoped Matrix.Norms.L2Operator NNReal

namespace TNLean.MPS.AreaLaw.Hastings

open TNLean.MPS.AreaLaw

variable {L q R : ℕ} {J : ℝ}

/-- **Localization of the interaction-picture average.** At an arbitrary
time cutoff `T` the localization cost counts the intervals of `Z`.
Hastings, arXiv:0705.2024v4, appendix, lines 898–901. -/
theorem exists_supported_interactionAverage_approx (hq : 1 ≤ q)
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : h.HasRangeBudget J)
        {H₀ A B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hH₀ : H₀.IsHermitian) (hA : A.IsHermitian) (hB : B.IsHermitian) (Z : Finset (Fin L))
    (hZ : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h.hamiltonian - H₀) Z)
    (η : ℝ≥0) {ℓ T : ℝ} (hT : 0 ≤ T) :
    ∃ O : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      O ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) (ManyBody.graphNeighborhood
          (SimpleGraph.pathGraph L) Z ⌊ℓ⌋₊) ∧
          ‖O‖ ≤ 1 ∧
      ‖Matrix.interactionAverage η A B - O‖ ≤
        √(η : ℝ) * (‖A + B - h.hamiltonian‖ + ‖A - H₀‖ +
          3 * (intervalCount Z : ℝ) * ‖h.hamiltonian - H₀‖ *
            Real.exp (chainTimeRate R J * T - ℓ / rangeStep R)) +
          4 * Real.exp (-T ^ 2 / (2 * (η : ℝ))) := by
  classical
  have : NeZero q := ⟨by omega⟩
  set H := h.hamiltonian
  set N := ManyBody.graphNeighborhood (SimpleGraph.pathGraph L) Z ⌊ℓ⌋₊
  have hH : H.IsHermitian := (ManyBody.Interaction.isHermitian_hamiltonian hh)
  have hv := chainTimeRate_nonneg R J
  obtain ⟨U, hU0, hU, hunit, hsupport, _, hcompare⟩ :=
    ManyBody.exists_supported_projected_relative_evolution N hH hH₀
  -- the Lieb–Robinson localization error of the generator, uniform on `[-T, T]`
  set E₃ : ℝ := 3 * (intervalCount Z : ℝ) * ‖H - H₀‖ *
    Real.exp (chainTimeRate R J * T - ℓ / rangeStep R)
  have hE₃0 : 0 ≤ E₃ := by positivity
  have hgen (s : ℝ) (hs : |s| ≤ T) :
      ‖ManyBody.heisenbergEvolution H s (H - H₀) -
        ManyBody.regionExpectation N (ManyBody.heisenbergEvolution H s (H - H₀))‖ ≤ E₃ := by
    have hloc := ManyBody.ChainInteraction.HasRangeBudget.norm_sub_regionExpectation_le
      hh hhJ hZ le_rfl ℓ s
    refine hloc.trans (mul_le_mul_of_nonneg_left
      (Real.exp_mul_sub_le_exp_mul_sub hv hs)
      (by positivity))
  have hrel (t : ℝ) (ht : |t| ≤ T) :
      ‖hermitianUnitaryPath H t * hermitianUnitaryPath H₀ (-t) - U t‖ ≤ E₃ * |t| :=
    hcompare t E₃ (fun s hs ↦ by
      exact hgen s ((show |s| ≤ |t| by
        simpa only [sub_zero] using Set.abs_sub_left_of_mem_uIcc hs).trans ht))
  -- the pointwise estimate, with the Gaussian tail beyond `T`
  set ε : ℝ := ‖A + B - H‖ + ‖A - H₀‖ + E₃ with hε
  have hε0 : 0 ≤ ε := by positivity
  let g : ℝ → ℝ := fun t ↦ |t| * ε + (Set.Icc (-T) T)ᶜ.indicator (fun _ ↦ (2 : ℝ)) t
  have hpoint (t : ℝ) : ‖Matrix.interactionPropagator A B t - U t‖ ≤ g t := by
    have h1 := norm_interactionPropagator_sub_le hA hB hH hH₀ t
    have h2 : ‖hermitianUnitaryPath H t * hermitianUnitaryPath H₀ (-t) - U t‖ ≤
        |t| * E₃ + (Set.Icc (-T) T)ᶜ.indicator (fun _ ↦ (2 : ℝ)) t := by
      by_cases htT : t ∈ Set.Icc (-T) T
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr htT), add_zero, mul_comm]
        exact hrel t (abs_le.mpr htT)
      · rw [Set.indicator_of_mem (Set.mem_compl htT)]
        have hV := Matrix.l2_opNorm_unitary_le_one (Submonoid.mul_mem _
          (SpectralFilter.hermitianUnitaryPath_mem_unitary hH t)
          (SpectralFilter.hermitianUnitaryPath_mem_unitary hH₀ (-t)))
        have hUt := Matrix.l2_opNorm_unitary_le_one (hunit t)
        have := norm_sub_le (hermitianUnitaryPath H t * hermitianUnitaryPath H₀ (-t)) (U t)
        nlinarith only [abs_nonneg t, hE₃0, hV, hUt, this]
    calc ‖Matrix.interactionPropagator A B t - U t‖
        ≤ ‖Matrix.interactionPropagator A B t -
            hermitianUnitaryPath H t * hermitianUnitaryPath H₀ (-t)‖ +
          ‖hermitianUnitaryPath H t * hermitianUnitaryPath H₀ (-t) - U t‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ g t := by simp only [g, hε]; linarith only [abs_nonneg t, h1, h2]
  -- integrability
  have hUcont : Continuous U :=
    (show Differentiable ℝ U from fun t ↦ (hU t).differentiableAt).continuous
  have hUint : Integrable U (gaussianReal 0 η) :=
    (integrable_const (1 : ℝ)).mono' hUcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ Matrix.l2_opNorm_unitary_le_one (hunit t))
  have hPint : Integrable (Matrix.interactionPropagator A B) (gaussianReal 0 η) := by
    have := GaussianFilter.integrable_intertwinerIntegrand η (hA.add hB) hA 1
    unfold Matrix.interactionPropagator
    simpa using this
  have habs : Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 η) :=
    (memLp_one_iff_integrable.1 (memLp_id_gaussianReal (μ := 0) (v := η) 1)).abs
  have hind : Integrable ((Set.Icc (-T) T)ᶜ.indicator (fun _ ↦ (2 : ℝ)))
      (gaussianReal 0 η) :=
    (integrable_const (2 : ℝ)).indicator measurableSet_Icc.compl
  have hgint : Integrable g (gaussianReal 0 η) := (habs.mul_const ε).add hind
  -- the operator `O_B`
  refine ⟨∫ t, U t ∂gaussianReal 0 η, ?_, ?_, ?_⟩
  · have hfix (t : ℝ) : ManyBody.regionExpectation N (U t) = U t :=
      (ManyBody.regionExpectation_of_mem_supportedOperators (D := N)
          (hsupport t))
    have hMint : ManyBody.regionExpectation N (∫ t, U t ∂gaussianReal 0 η) =
        ∫ t, U t ∂gaussianReal 0 η :=
      ((ManyBody.regionExpectationLM N).toContinuousLinearMap.integral_comp_comm hUint).symm.trans
        (integral_congr_ae (Filter.Eventually.of_forall hfix))
    exact hMint ▸ (ManyBody.regionExpectation_mem_supportedOperators N _)
  · simpa using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 η)
      (Filter.Eventually.of_forall fun t ↦ Matrix.l2_opNorm_unitary_le_one (hunit t))
  · rw [Matrix.interactionAverage_eq_integral, ← integral_sub hPint hUint]
    refine (norm_integral_le_of_norm_le hgint (Filter.Eventually.of_forall hpoint)).trans ?_
    rw [integral_add (habs.mul_const ε) hind, integral_mul_const,
      integral_indicator_const _ measurableSet_Icc.compl, smul_eq_mul]
    have hm := GaussianFilter.integral_abs_gaussianReal_le η
    have ht := GaussianFilter.measure_compl_Icc_le η hT
    have hexp := Real.exp_pos (-T ^ 2 / (2 * (η : ℝ)))
    nlinarith only [hε0, hm, ht, hexp]

/-- **The boundary operator of Lemma 1 with a free time cutoff.**
Use the same interaction-picture average before and after the ground-energy
shift. The localization cost is linear in the number of intervals supporting
the generator difference. For a stationary projection and commuting cutoffs
the adjoint error on its range is at most twice the same bound, a project
strengthening of Hastings, arXiv:0705.2024v4, appendix, lines 881–901. -/
theorem _root_.TNLean.MPS.AreaLaw.exists_boundaryOperator_factorization (hq : 1 ≤ q)
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : h.HasRangeBudget J)
        {H₀ OL OR P : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hH₀ : H₀.IsHermitian) (E₀ : ℝ) (Z : Finset (Fin L))
    (hZ : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h.hamiltonian - (E₀ : ℂ) • 1 - H₀) Z)
    (hOL : IsStarProjection OL) (hOR : IsStarProjection OR) (η : ℝ≥0) {θ ε₀ ℓ' T : ℝ}
    (hT : 0 ≤ T) (hθ : ‖H₀ * (OL * OR)‖ ≤ θ)
    (hε₀ : ‖GaussianFilter.gaussianIntertwiner η (h.hamiltonian - (E₀ : ℂ) • 1) 0 1 * (OL * OR) -
      P‖ ≤ ε₀) :
    ∃ OB : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      OB ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) (ManyBody.graphNeighborhood
          (SimpleGraph.pathGraph L) Z ⌊ℓ'⌋₊) ∧
          ‖OB‖ ≤ 1 ∧
      let ε := ε₀ + √(η : ℝ) * θ +
        (√(η : ℝ) * (3 * (intervalCount Z : ℝ) *
            ‖h.hamiltonian - (E₀ : ℂ) • 1 - H₀‖ *
              Real.exp (chainTimeRate R J * T - ℓ' / rangeStep R)) +
          4 * Real.exp (-T ^ 2 / (2 * (η : ℝ))))
      ‖OB * OL * OR - P‖ ≤ ε ∧ (IsStarProjection P → Commute OL OR →
        (h.hamiltonian - (E₀ : ℂ) • 1) * P = 0 → ‖OBᴴ * P - P‖ ≤ 2 * ε) := by
  have hH := (ManyBody.Interaction.isHermitian_hamiltonian hh)
  have hE : ((E₀ : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)).IsHermitian := by
    simp [IsHermitian, conjTranspose_smul]
  set H' := h.hamiltonian - (E₀ : ℂ) • 1 with hH'
  have hB : (H' - H₀).IsHermitian := (hH.sub hE).sub hH₀
  have hAB : H₀ + (H' - H₀) = H' := add_sub_cancel H₀ H'
  -- eq. `last`: `‖P_B O_L O_R − P‖ ≤ ε₀ + √η θ`
  have hlast := Matrix.norm_interactionAverage_mul_mul_sub_le η hH₀ hB OL OR P (δ := θ) (ε := ε₀) hθ
    (by rw [hAB]; exact hε₀)
  -- the same average with `A` shifted by `E₀`, so that `A + B = H`
  set H₀₂ := H₀ + (E₀ : ℂ) • 1 with hH₀₂
  have hH₀₂h : H₀₂.IsHermitian := hH₀.add hE
  have hshift :
      Matrix.interactionAverage η H₀₂ (H' - H₀) = Matrix.interactionAverage η H₀ (H' - H₀) :=
    interactionAverage_add_smul_one η H₀ (H' - H₀) E₀
  have hsum : H₀₂ + (H' - H₀) = h.hamiltonian := by rw [hH₀₂, hH']; abel
  have hdiff : h.hamiltonian - H₀₂ = H' - H₀ := by rw [hH₀₂, hH']; abel
  -- the localization of `P_B` near the cut, lines 898–901
  obtain ⟨OB, hOBs, hOB1, hOB⟩ :=
    exists_supported_interactionAverage_approx hq h hh hhJ hH₀₂h hH₀₂h hB Z (hdiff ▸ hZ)
      η (ℓ := ℓ') hT
  refine ⟨OB, hOBs, hOB1, ?_⟩
  set PB := Matrix.interactionAverage η H₀ (H' - H₀)
  have hloc : ‖PB - OB‖ ≤ √(η : ℝ) * (3 * (intervalCount Z : ℝ) *
      ‖H' - H₀‖ * Real.exp (chainTimeRate R J * T - ℓ' / rangeStep R)) +
        4 * Real.exp (-T ^ 2 / (2 * (η : ℝ))) := by
    rw [← hshift]
    refine hOB.trans_eq ?_
    rw [hsum, hdiff, sub_self, sub_self, norm_zero, zero_add, zero_add]
  refine ⟨?_, fun hP hcomm hstat ↦ ?_⟩
  swap
  · exact Matrix.norm_local_interactionAverage_adjoint_le η hH₀ hB hP (hOL.mul hOR hcomm)
      (by rw [hAB]; exact hstat) (by rw [hAB]; exact hε₀) hθ hloc
  have hLR : ‖OL * OR‖ ≤ 1 :=
    (norm_mul_le _ _).trans (by nlinarith only [hOL.norm_le, hOR.norm_le, norm_nonneg OL, hOL, hOR])
  have hsplit : OB * OL * OR - P = (OB - PB) * (OL * OR) + (PB * OL * OR - P) := by
    noncomm_ring
  rw [hsplit]
  calc ‖(OB - PB) * (OL * OR) + (PB * OL * OR - P)‖
      ≤ ‖OB - PB‖ * ‖OL * OR‖ + ‖PB * OL * OR - P‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ ‖PB - OB‖ * 1 + (ε₀ + √(η : ℝ) * θ) := by
        rw [norm_sub_rev]
        gcongr
    _ ≤ _ := by linarith only [hloc]

end TNLean.MPS.AreaLaw.Hastings

end
