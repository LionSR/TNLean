/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Spectral.Gap.EigenvalueGap
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockBoundaryTraceDuality
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum

/-!
# A common injectivity length for compact families of tensor blocks

For a continuous family of fixed-size tensor blocks, simultaneous word spanning
is open and persists at larger lengths whenever its initial length is positive.
Compactness therefore gives one positive spanning threshold without normalization
assumptions. Pairwise inequivalent normal blocks satisfy the pointwise spanning
hypothesis.

These results supply a finite-window ingredient in arXiv:1010.3732,
Appendix A, lines 2499–2503 and 2575–2578. They do not assert a spectral
gap uniform in chain length.
-/

open MPTensor

open scoped Matrix Topology ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ} {dim : Fin r → ℕ}

omit [DecidableEq α] [Fintype α] in
/-- Continuous fixed-size block families with positive-length simultaneous spanning at each
point of a compact set have one positive spanning threshold, valid at every larger length.
Source: arXiv:1010.3732, Appendix A, lines 2499–2503 and 2575–2578. -/
theorem exists_uniform_wordTupleSpanTop_of_compact [Finite α]
    {X : Type*} [TopologicalSpace X]
    (A : X → (j : Fin r) → MPTensor α (Fin (dim j)))
    (hA : ∀ j, Continuous fun x => A x j) {K : Set X} (hK : IsCompact K)
    (hSpan : ∀ x ∈ K, ∃ L : ℕ, 0 < L ∧ WordTupleSpanTop (A x) L) :
    ∃ L : ℕ, 0 < L ∧ ∀ x ∈ K, ∀ n : ℕ, L ≤ n → WordTupleSpanTop (A x) n := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨_, _, N, hN⟩ := hK.exists_uniform_pos_nat_bounds
    (fun (_ : ℝ) N x => ∀ n : ℕ, N + 1 ≤ n → WordTupleSpanTop (A x) n)
    (fun _ h => h)
    (fun hle h n hn => h n ((Nat.add_le_add_right hle 1).trans hn))
    (by
      intro x hx
      obtain ⟨L, hL, hSpanL⟩ := hSpan x hx
      have hnear : ∀ᶠ y in 𝓝 x, WordTupleSpanTop (A y) L :=
        (isOpen_setOf_wordTupleSpanTop_family A hA L).mem_nhds hSpanL
      refine ⟨1, zero_lt_one, L, hnear.mono ?_⟩
      intro y hy n hn
      exact wordTupleSpanTop_of_ge (A y) hL hy (by omega))
  exact ⟨N + 1, Nat.succ_pos N, hN⟩

omit [DecidableEq α] in
/-- A compact continuous family of pairwise inequivalent normal blocks admits one common
joint-boundary injectivity threshold.
Source: arXiv:1010.3732, Appendix A, lines 2499–2503 and 2575–2578. -/
theorem exists_uniform_blockGroundSpaceMapES_injective_of_compact_isNormal
    {X : Type*} [TopologicalSpace X] [∀ j, NeZero (dim j)]
    (A : X → (j : Fin r) → MPTensor α (Fin (dim j)))
    (hA : ∀ j, Continuous fun x => A x j) {S : Set X} (hS : IsCompact S)
    (hNormal : ∀ x ∈ S, ∀ j, Kraus.IsNormal (A x j))
    (hDistinct : ∀ x ∈ S, BlocksNotGaugePhaseEquiv (A x)) :
    ∃ L : ℕ, ∀ x ∈ S, ∀ n : ℕ, L ≤ n →
      Function.Injective (blockGroundSpaceMapES (A x) n) := by
  obtain ⟨L, _, hL⟩ := exists_uniform_wordTupleSpanTop_of_compact A hA hS fun x hx ↦
    exists_positive_wordTupleSpanTop_of_isNormal (hNormal x hx) (fun j ↦ NeZero.pos _)
      (hDistinct x hx)
  exact ⟨L, fun x hx n hn =>
    blockGroundSpaceMapES_injective_of_wordTupleSpanTop (A x) (hL x hx n hn)⟩

end MPSTensor
