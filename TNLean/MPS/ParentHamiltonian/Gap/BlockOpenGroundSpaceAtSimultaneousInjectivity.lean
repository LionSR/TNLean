/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockOpenGroundSpace
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockWordSpanNormalization
import TNLean.MPS.CanonicalForm.BlockSeparation.BlockWordSpanPropagation
import TNLean.MPS.ParentHamiltonian.Gap.Comparison.OpenRangeComparison
import TNLean.MPS.ParentHamiltonian.Gap.PrimitiveBlockGap

/-!
# Open ground spaces and gaps at a supplied simultaneous injectivity length

Simultaneous injectivity at a positive length \(S\) propagates to every
larger length without normalization assumptions on the original blocks.
For every range \(S+1\leq R\leq N\), the open parent-Hamiltonian kernel
is precisely the full local matrix product space on \(N\) sites.

A simultaneous word span at a positive length \(S\) also gives a positive
open-chain gap at each prescribed interaction range \(R\geq S+1\),
uniformly over an unbounded sequence of chain lengths. This supplies one
open interval satisfying the strict finite-range Knabe inequality.

Independent primitive gauges are used only in the proof. They retain the
specified length and all local matrix product spaces.
Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 2.1(ii) and Section 6;
arXiv:2011.12127, Section IV.C, lines 2114--2129 and 2183--2187.
The finite-range Knabe coefficient is recorded in
`docs/paper-gaps/knabe88_finite_range_coefficient.tex`.
-/

open MPTensor

open scoped ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ} {dim : Fin r → ℕ}

section

variable [∀ j, NeZero (dim j)]

omit [DecidableEq α] [Fintype α] in
/-- Simultaneous injectivity at a positive length propagates to every larger
length, without normalization assumptions on the original blocks.
Source: arXiv:2011.12127, Section IV.C, lines 2114--2129. -/
theorem wordTupleSpanTop_of_ge [Finite α]
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) {S n : ℕ}
    (hS : 0 < S) (hSpan : WordTupleSpanTop A S) (hSn : S ≤ n) :
    WordTupleSpanTop A n := by
  have : Fintype α := Fintype.ofFinite α
  classical
  choose B ζ ρ hζ hGauge _hmpv hP _hρ _hGS _hPI _hCGS using
    fun j ↦ exists_hasComplementaryFixedPointGap_gauge_of_isNormal
      ⟨S, hS, isNBlkInjective_of_wordTupleSpanTop A hSpan j⟩
  have hSpanB : WordTupleSpanTop B n :=
    wordTupleSpanTop_of_ge_of_tracePreserving B
      (wordTupleSpanTop_of_family_gaugeEquiv
        (wordTupleSpanTop_of_family_smul A ζ hζ hSpan) hGauge)
      (fun j ↦ (hP j).norm) hSn
  simpa only [inv_smul_smul₀ (hζ _)] using
    wordTupleSpanTop_of_family_smul (fun j ↦ ζ j • A j) (fun j ↦ (ζ j)⁻¹)
      (fun j ↦ inv_ne_zero (hζ j))
      (wordTupleSpanTop_of_family_gaugeEquiv_symm hSpanB hGauge)

/-- At every range exceeding the supplied simultaneous injectivity length, the kernel of the
Hamiltonian of the parent interaction on the open chain is the full local matrix product space.
The original blocks need no normalization hypotheses.
Source: arXiv:2011.12127, Section IV.C, lines 2114--2129. -/
theorem ker_hamiltonian_parentChainInteraction_toTensorFromBlocks_eq_of_wordTupleSpanTop
    [Nonempty α] (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) {S R N : ℕ} (hS : 0 < S)
    (hSpan : WordTupleSpanTop A S) (hR : S + 1 ≤ R) (hRN : R ≤ N) :
    LinearMap.ker (Matrix.toEuclideanLin
      (parentChainInteraction (toTensorFromBlocks μ A) R N).hamiltonian) =
      ((groundSpace (toTensorFromBlocks μ A) N).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap) := by
  obtain ⟨B, ρ, hP, _hρ, hSpanB, hGS, _⟩ :=
    exists_hasComplementaryFixedPointGap_family_of_wordTupleSpanTop A hS hSpan
  have hLocal : ∀ L, groundSpace (toTensorFromBlocks μ A) L =
      groundSpace (toTensorFromBlocks μ B) L :=
    fun L ↦ groundSpace_toTensorFromBlocks_eq_of_block_groundSpace_eq
      μ μ A B hμ hμ (fun j ↦ hGS j L)
  rw [parentChainInteraction_eq_of_groundSpace_eq (hLocal R) N]
  simpa only [hLocal N] using
    ker_hamiltonian_parentChainInteraction_toTensorFromBlocks_eq_map_groundSpace
      μ B hμ (fun j ↦ (hP j).norm)
      (fun n hn ↦ wordTupleSpanTop_of_ge_of_tracePreserving B hSpanB
        (fun j ↦ (hP j).norm) hn) hR hRN

end

section

variable [Nonempty α] [∀ j, NeZero (dim j)]

/-- A supplied simultaneous injectivity length gives a positive open-chain
gap at every range \(R\geq S+1\), uniformly over lengths \(pM\) for some
\(p>0\) and all \(M\geq2\). Normalization is derived internally and no
inequivalence hypothesis is imposed on the original blocks.
Source: arXiv:cond-mat/9410110, Theorem 2.1(ii) and Section 6, with the
block-injective local spaces of arXiv:2011.12127, lines 2114--2129. -/
theorem exists_parentChainInteraction_toTensorFromBlocks_gap_subsequence_of_wordTupleSpanTop
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) {S R : ℕ} (hS : 0 < S)
    (hSpan : WordTupleSpanTop A S) (hR : S + 1 ≤ R) :
    ∃ p : ℕ, 0 < p ∧ R ≤ 2 * p ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ M : ℕ, 2 ≤ M → ∀ z : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
        (parentChainInteraction (toTensorFromBlocks (μ := μ) A) R (p * M)).hamiltonian)
          z → z = 0 ∨ (δ : ℂ) ≤ z := by
  obtain ⟨B, ρ, hP, hρ, hSpanB, hGS, _⟩ :=
    exists_hasComplementaryFixedPointGap_family_of_wordTupleSpanTop A hS hSpan
  let T := toTensorFromBlocks (μ := μ) B
  have hKernel : ∀ L N : ℕ, S + 1 ≤ L → L ≤ N →
      LinearMap.ker (Matrix.toEuclideanLin (parentChainInteraction T L N).hamiltonian) =
          ((groundSpace T N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) :=
    fun L N hSL hLN ↦
      ker_hamiltonian_parentChainInteraction_toTensorFromBlocks_eq_of_wordTupleSpanTop
        μ B hμ hS hSpanB hSL hLN
  obtain ⟨p, hRp, hp, γ, hγ, hLong⟩ :=
    exists_ge_hamiltonian_parentChainInteraction_toTensorFromBlocks_gap_of_fixedPointGap
      μ B hμ ρ hP hρ (fun i j hij h ↦ by
        simpa only [eqRec_eq_cast] using
          not_gaugePhaseEquiv_of_wordTupleSpanTop B hSpanB i j hij h) R
  obtain ⟨κ, C, hκ, _hC, hLocal, _hUpper⟩ :=
    exists_pos_toMatrix'_parentInteraction_hamiltonian_parentChainInteraction_comparison
      T (hKernel R (2 * p) hR (by omega))
  have hLocalGS : groundSpace (toTensorFromBlocks (μ := μ) A) R = groundSpace T R :=
    groundSpace_toTensorFromBlocks_eq_of_block_groundSpace_eq μ μ A B hμ hμ (fun j ↦ hGS j R)
  refine ⟨p, hp, by omega, κ * γ / (2 * p - R + 1 : ℕ),
    div_pos (mul_pos hκ hγ) (Nat.cast_pos.mpr (by omega)), fun M hM ↦ ?_⟩
  have hN : 2 * p ≤ p * M := by
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left p hM
  rw [parentChainInteraction_eq_of_groundSpace_eq hLocalGS (p * M)]
  exact toEuclideanLin_hamiltonian_chainTranslates_gap_of_long_gap_at_length T _
    (posSemidef_toMatrix'_parentInteraction T R) (by omega) hκ hLocal
    (hKernel R (p * M) hR (by omega)) (hKernel (2 * p) (p * M) (by omega) hN) (hLong M hM)

/-- Simultaneous injectivity supplies an open parent interval whose gap
satisfies the strict finite-range Knabe threshold at the prescribed range.
Source: arXiv:2011.12127, Section IV.C, lines 2183--2187; the coefficient
is recorded in `docs/paper-gaps/knabe88_finite_range_coefficient.tex`. -/
theorem exists_strict_parentChainInteraction_toTensorFromBlocks_window_of_wordTupleSpanTop
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) {S R : ℕ} (hS : 0 < S)
    (hSpan : WordTupleSpanTop A S) (hR : S + 1 ≤ R) :
    ∃ m : ℕ, R ≤ m ∧ ∃ γ : ℝ, 0 < γ ∧
      ((R : ℝ) - 1) ^ 2 < (m : ℝ) * γ ∧
      ∀ z : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
        (parentChainInteraction (toTensorFromBlocks (μ := μ) A) R
          (m + R - 1)).hamiltonian) z → z = 0 ∨ (γ : ℂ) ≤ z := by
  obtain ⟨p, hp, _hRp, δ, hδ, hGap⟩ :=
    exists_parentChainInteraction_toTensorFromBlocks_gap_subsequence_of_wordTupleSpanTop
      μ A hμ hS hSpan hR
  obtain ⟨n, hn⟩ := exists_lt_nsmul hδ (((R : ℝ) - 1) ^ 2)
  let M := n + 2 * R + 2
  let m := p * M + 1 - R
  have hMle : M ≤ p * M := Nat.le_mul_of_pos_left M hp
  have hm : R ≤ m := by dsimp only [m, M] at *; omega
  have hnm : n ≤ m := by dsimp only [m, M] at *; omega
  have hnum : ((R : ℝ) - 1) ^ 2 < (m : ℝ) * δ := by
    calc
      ((R : ℝ) - 1) ^ 2 < n • δ := hn
      _ = (n : ℝ) * δ := by simp [nsmul_eq_mul]
      _ ≤ (m : ℝ) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) hδ.le
  have hLength : m + R - 1 = p * M := by dsimp only [m, M] at *; omega
  refine ⟨m, hm, δ, hδ, hnum, ?_⟩
  rw [hLength]
  exact hGap M (by dsimp only [M]; omega)

end

end MPSTensor
