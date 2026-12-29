/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Spreading
public import Mathlib.LinearAlgebra.Matrix.Rank
import TNLean.MPS.Transfer.Primitivity.Growth.StableRank
import TNLean.MPS.Transfer.Primitivity.Growth.Blocking
import QICLean.Kraus.Wielandt.Inequality.Shitov
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Quantum Wielandt inequalities depending on the rank of one letter

For a normal tensor a non-nilpotent matrix of rank `R` in the one-letter
span gives `q ≤ i ≤ D + (D-1)R`. This is linear for bounded rank. In
particular a singular matrix with a nonzero eigenvalue gives `D(D-1)+1`,
improving `D²` in arXiv:0909.5347, `main.tex`, Theorem 1, lines 646–653.

Project results. The nonnegative formulation over arbitrary fields is
in `Growth.StableRank`.
-/

@[expose] public section

open Matrix Module LinearMap

namespace MPSTensor

variable {α : Type*} {D : ℕ} {A : MPTensor α (Fin D)}
  {X : Matrix (Fin D) (Fin D) ℂ}

private lemma block_injective_of_rank (hd : 2 ≤ D) (hA : Kraus.IsNormal A)
    (hx : X ∈ Kraus.wordSpan A 1) (hn : ¬IsNilpotent X)
    {k : ℕ} (hk : D + (D - 1) * X.rank ≤ k) :
    Kraus.IsNBlkInjective A k := by
  let S := Submodule.span ℂ (Set.range A)
  let e : Matrix (Fin D) (Fin D) ℂ ≃ₐ[ℂ] End ℂ (Fin D → ℂ) := Matrix.toLinAlgEquiv'
  obtain ⟨N, hN, he⟩ := hA
  have ht : (⊤ : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)).map e.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearEquiv.range]
  have hm (n : ℕ) : (S ^ n).map e.toLinearMap = (S.map e.toLinearMap) ^ n :=
    Submodule.map_pow S e.toAlgHom n
  unfold Kraus.IsNBlkInjective at he ⊢
  rw [Kraus.wordSpan_eq_span_range_pow] at he ⊢
  rw [Kraus.wordSpan_eq_span_range_pow, pow_one] at hx
  apply Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective
  change (S ^ k).map e.toLinearMap = _
  change S ^ N = ⊤ at he
  rw [hm, ht]
  exact WordGrowth.full_of_rank (X := e X) (by simpa using hd) hN (by rw [← hm, he, ht])
    (Submodule.mem_map_of_mem (f := e.toLinearMap) hx) (mt (IsNilpotent.map_iff e.injective).mp hn)
    (by rwa [show e X = X.mulVecLin from rfl, finrank_range_mulVecLin,
      finrank_pi, Fintype.card_fin])

/-- A rank-sensitive bound for both positive indices. A single
non-nilpotent combination of rank `R` gives `D+(D-1)R`. -/
theorem indices_le_of_rank [NeZero D] (hA : Kraus.IsNormal A)
    (hx : X ∈ Kraus.wordSpan A 1) (hn : ¬IsNilpotent X) :
    qIndex A ≤ iIndex A ∧ iIndex A ≤ D + (D - 1) * X.rank := by
  refine ⟨qIndex_le_iIndex A hA, ?_⟩
  by_cases hd : 2 ≤ D
  · exact Nat.sInf_le ⟨by omega, block_injective_of_rank hd hA hx hn le_rfl⟩
  have ht := (indices_le_blockInjectivityBound A hA).2
  simpa [show D = 1 by have := NeZero.pos D; omega, blockInjectivityBound] using ht

/-- A nonzero trace is enough for the rank-sensitive estimate. -/
theorem indices_le_of_trace_ne_zero [NeZero D] (hA : Kraus.IsNormal A)
    (hx : X ∈ Kraus.wordSpan A 1) (ht : X.trace ≠ 0) :
    qIndex A ≤ iIndex A ∧ iIndex A ≤ D + (D - 1) * X.rank :=
  indices_le_of_rank hA hx fun hn ↦ ht (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero

/-- In particular a rank-one return of nonzero trace costs at most
`2D-1` letters. -/
theorem indices_le_two_mul_sub_one [NeZero D] (hA : Kraus.IsNormal A)
    (hx : X ∈ Kraus.wordSpan A 1) (ht : X.trace ≠ 0) (hr : X.rank ≤ 1) :
    qIndex A ≤ iIndex A ∧ iIndex A ≤ 2 * D - 1 := by
  obtain ⟨hq, hi⟩ := indices_le_of_trace_ne_zero hA hx ht
  have := Nat.mul_le_mul_left (D - 1) hr
  exact ⟨hq, hi.trans (by omega)⟩

/-- A singular matrix with nonzero eigenvalue gives the companion threshold.
This sharpens the third bound of arXiv:0909.5347, Theorem 1. -/
theorem indices_le_of_singular [NeZero D] (hA : Kraus.IsNormal A)
    (hx : X ∈ Kraus.wordSpan A 1) (hu : ¬IsUnit X)
    {φ : Fin D → ℂ} {μ : ℂ} (hφ : φ ≠ 0) (hμ : μ ≠ 0) (heig : X *ᵥ φ = μ • φ) :
    qIndex A ≤ iIndex A ∧ iIndex A ≤ D * (D - 1) + 1 := by
  by_cases hd : 2 ≤ D
  · refine ⟨qIndex_le_iIndex A hA, Nat.sInf_le ⟨Nat.succ_pos _, ?_⟩⟩
    have hn : ¬IsNilpotent X := by
      intro h
      have hv : End.HasEigenvector (Matrix.toLinAlgEquiv' X) μ φ :=
        End.hasEigenvector_iff.mpr ⟨End.mem_eigenspace_iff.mpr heig, hφ⟩
      exact hμ (End.HasEigenvalue.isNilpotent_of_isNilpotent
        (h.map Matrix.toLinAlgEquiv') (End.hasEigenvalue_of_hasEigenvector hv)).eq_zero
    apply block_injective_of_rank hd hA hx hn
    have hr : X.rank < D := by
      have hn' : X.mulVecLin.range ≠ ⊤ := fun h ↦ hu
        (IsUnit.of_map Matrix.toLinAlgEquiv' X ((isUnit_iff_range_eq_top _).mpr h))
      simpa [finrank_range_mulVecLin] using Submodule.finrank_lt hn'
    have := Nat.mul_le_mul_left (D - 1) (show X.rank ≤ D - 1 by omega)
    nlinarith [show D - 1 + 1 = D by omega]
  simpa [show D = 1 by have := NeZero.pos D; omega, blockInjectivityBound] using
    indices_le_blockInjectivityBound A hA

end MPSTensor
