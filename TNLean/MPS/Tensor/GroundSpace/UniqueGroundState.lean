/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GroundSpace.ChainGroundSpace
import TNLean.MPS.Tensor.GroundSpace.RingBoundaryCommutation

/-!
# Unique ground state for normal and injective MPS parent Hamiltonians

Let the words of length \(L₀\) in a tensor \(A\) span the full matrix algebra. On a ring of \(N\)
sites, the vectors satisfying the parent constraints on all cyclic windows of length
\(L>L₀\), \(L\le N\), are the multiples of
\(\sigma \mapsto \operatorname{tr}(A^{\sigma_0} \cdots A^{\sigma_{N-1}})\).

## Proof outline

Every translate of a vector \(\psi\) satisfying the constraints satisfies them too, so by the
open-chain intersection property it has an open-boundary form with some matrix at every cyclic
cut. Moving the cut by one site gives \(X_iA^a=A^aX_{i+1}\), because words of length \(N-1\ge L₀\)
span. After one circuit \(X_0\) commutes with every word of length \(N\); these span, so \(X_0\)
is scalar.

The printed argument, arXiv:quant-ph/0608197, lines 1267--1291, moves a word of length \(L₀\)
through the cut and therefore assumes \(N\ge 2L₀\). Moving one letter at a time covers every ring
with \(N\ge L₀+1\); see `docs/paper-gaps/cpgsv21_normal_range_reduction.tex`.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:2011.12127, Section IV.C,
  lines 1976--2094.
* [FNW92] Sections 3–4.
* [PGVWC07] arXiv:quant-ph/0608197, Sections 5–6.
-/

@[expose] public section

open MPTensor

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- The periodic parent constraints leave only the line of the matrix product vector:
\(\mathcal G_{N,L}(A) \subseteq \mathbb C\,V^{(N)}(A)\) for \(L₀<L\le N\).
Source: arXiv:2011.12127, Section IV.C, lines 2078--2090. -/
theorem chainGroundSpace_le_mpvSubmodule_of_normal_range_reduction [Finite α]
    {A : MPTensor α (Fin D)} [NeZero D]
    {L₀ : ℕ} (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    {L N : ℕ} (hL : L₀ < L) (hLN : L ≤ N) :
    chainGroundSpace A L N ≤ mpvSubmodule A N := by
  intro ψ hψ
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  have hBoundary (i : Fin (K + 1)) :
      cyclicTranslateState i ψ ∈ groundSpace A (K + 1) :=
    chainGroundSpace_le_groundSpace_of_isNBlkInjective hInj hL₀ hL hLN
      (cyclicTranslateState_mem_chainGroundSpace A hLN i hψ)
  choose Y hY using hBoundary
  have hStep (i : Fin (K + 1)) (a : α) : Y i * A a = A a * Y (Fin.last K + i) := by
    refine groundSpaceMap_injective_of_isNBlkInjective
      (Kraus.isNBlkInjective_of_le hL₀ hInj (by omega : L₀ ≤ K))
      (groundSpaceMap_mul_eq_of_cyclicTranslate_groundSpaceMap_eq _ _ ?_ a)
    rw [hY i, hY (Fin.last K + i)]
    exact cyclicTranslateState_add _ _ _
  have hψY : groundSpaceMap A (K + 1) (Y 0) = ψ :=
    (hY 0).trans (funext fun σ ↦ congrArg ψ (funext fun k ↦ by simp [cyclicTranslateCfg]))
  rw [← hψY]
  exact groundSpaceMap_mem_mpvSubmodule_of_isNBlkInjective_of_long_word_commutes
    hInj hL₀ (by omega : L₀ ≤ K + 1)
    fun ω ↦ boundary_commutes_evalWord_of_cyclic_intertwining A Y _ hStep ω 0

/-- On a periodic chain, \(\mathcal G_{N,L}(A)=\mathbb C\,V^{(N)}(A)\) for \(L₀<L\le N\).
Source: arXiv:2011.12127, Section IV.C, lines 2078--2090. -/
theorem chainGroundSpace_eq_mpvSubmodule_normal [Finite α] {A : MPTensor α (Fin D)} [NeZero D]
    {L₀ : ℕ} (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    {L N : ℕ} (hL : L₀ < L) (hLN : L ≤ N) :
    chainGroundSpace A L N = mpvSubmodule A N :=
  le_antisymm (chainGroundSpace_le_mpvSubmodule_of_normal_range_reduction hInj hL₀ hL hLN)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (mpv_mem_chainGroundSpace A L N hLN))

/-- For an injective tensor every interaction range \(L\ge2\) suffices.
Source: arXiv:2011.12127, Section IV.C, lines 2044--2090, at injectivity length one. -/
theorem chainGroundSpace_eq_mpvSubmodule [Finite α] {A : MPTensor α (Fin D)} [NeZero D]
    (hA : Kraus.IsInjective A) {L N : ℕ} (hL : 1 < L) (hLN : L ≤ N) :
    chainGroundSpace A L N = mpvSubmodule A N :=
  chainGroundSpace_eq_mpvSubmodule_normal (Kraus.isNBlkInjective_one_of_isInjective hA)
    one_pos hL hLN

end MPSTensor
