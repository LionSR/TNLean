/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicCut
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.QuadraticSeparation
public import TNLean.MPS.Tensor.UniformBoundary.Cut
public import TNLean.MPS.CanonicalForm.Periodic.ActiveBlocks

/-!
# A finite-size gap for the homogeneous periodic bond

Let a ring of length \(N\) have minimum exact periodic bond \(D\). At a cut with
both sides of length at least \(D(D-1)+1\), the physical Schmidt rank is at least
\(D\). In particular either the middle cut already has rank at least \(D\) or
\(N < 2(D(D-1)+1)\). The comparison with an open chain allows fully site-dependent
letters and rectangular internal bonds. The periodic tensor can depend on \(N\).
-/

@[expose] public section

noncomputable section

open MPTensor
open ManyBody (interval cutRank)

namespace MPSTensor

variable {d D N k : ℕ}

variable {b : ℕ} {dim period : Fin b → ℕ} [∀ j, NeZero (period j)]
    {A : (j : Fin b) → MPSTensor d (dim j)}

/-- Period-sensitive exact Schmidt rank in terms of the active periodic sectors.
The summand of an injective block of size \(r\) reduces to \(r^2\). -/
theorem cutRank_eq_sum_of_periods {length : Fin b → ℕ}
    (hPer : ∀ j, IsPeriodic (period j) (A j))
    (C : ∀ j, PeriodicCyclicSpanData (A j) (period j) (length j))
    (hDistinct : BlocksNotGaugePhaseEquiv A)
    (hdvd : ∀ j, period j ∣ N) {c : Fin b → ℂ} (hc : ∀ j, c j ≠ 0)
    (hk : k ≤ N) (hl : periodicTupleSpanBound dim period ≤ k)
    (hr : periodicTupleSpanBound dim period ≤ N - k) :
    cutRank (interval N 0 k) (fun σ : Fin N → Fin d ↦ ∑ j, c j * mpv (A j) σ) =
      ∑ j, Module.finrank ℂ (cyclicBoundarySpace (C j).Q k) := by
  let f := fun w : List (Fin d) ↦ ∑ j, c j * (Kraus.evalWord (A j) w).trace
  change cutRank (interval N 0 k) (fun σ : Fin N → Fin d ↦ f (List.ofFn σ)) = _
  have hf : (fun (τ : Fin (N - k) → Fin d) (σ : Fin k → Fin d) ↦
      f (List.ofFn σ ++ List.ofFn τ)) = fun τ σ ↦ ∑ j, c j *
        (Kraus.evalWord (A j) (List.ofFn σ) * Kraus.evalWord (A j) (List.ofFn τ)).trace := by
    funext τ σ
    simp only [f, Kraus.evalWord_append]
  rw [cutRank_eq_finrank_span_append hk, hf]
  exact finrank_span_periodic_cut A c C (Nat.add_sub_of_le hk) hdvd hc
    (periodic_multiblock_simultaneous_span_of_budget hPer C hDistinct hl)
    (periodic_multiblock_simultaneous_span_of_budget hPer C hDistinct hr)

/-- Exact physical Schmidt rank in terms of the active periodic sectors.
The summand of an injective block of size \(r\) reduces to \(r^2\). -/
theorem cutRank_eq_sum_finrank_cyclicBoundarySpace
    (hPer : ∀ j, IsPeriodic (period j) (A j))
    (C : ∀ j, PeriodicCyclicSpanData (A j) (period j) (periodicWordSpanBound (dim j)))
    (hDistinct : BlocksNotGaugePhaseEquiv A) (hD : ∑ j, dim j ≤ D)
    (hdvd : ∀ j, period j ∣ N) {c : Fin b → ℂ} (hc : ∀ j, c j ≠ 0)
    (hk : k ≤ N) (hl : periodicWordSpanBound D ≤ k)
    (hr : periodicWordSpanBound D ≤ N - k) :
    cutRank (interval N 0 k) (fun σ : Fin N → Fin d ↦ ∑ j, c j * mpv (A j) σ) =
      ∑ j, Module.finrank ℂ (cyclicBoundarySpace (C j).Q k) := by
  have hb := periodicTupleSpanBound_le (period := period)
    (fun j ↦ Nat.pos_of_ne_zero (hPer j).bondDim_ne_zero) hD
  exact cutRank_eq_sum_of_periods hPer C hDistinct hdvd hc hk (hb.trans hl) (hb.trans hr)

/-- Both sides of a sufficiently long cut have Schmidt rank at least the minimum
periodic bond. This holds on the given ring, with no compatibility across lengths. -/
theorem IsBondMinimalAt.le_cutRank {T : MPSTensor d D} (hT : IsBondMinimalAt T N)
    (hN : 0 < N) (hl : periodicWordSpanBound D ≤ k)
    (hr : k + periodicWordSpanBound D ≤ N) :
    D ≤ cutRank (interval N 0 k) (mpv T (N := N)) := by
  obtain ⟨b, dim, m, B, c, hp, hdvd, hc, hne, hsum, hB⟩ := hT.exists_active_periodic_blocks hN
  let : ∀ i, NeZero (m i) := fun i ↦ ⟨(hp i).period_pos.ne'⟩
  let C := fun i ↦ Classical.choice
    (exists_cyclic_wordSpan_eq_of_isPeriodic (B i) (hp i) (le_refl (dim i))).2
  rw [← funext hB, cutRank_eq_sum_finrank_cyclicBoundarySpace hp C hne hsum.le hdvd hc
    (by omega) hl (by omega)]
  exact hsum.symm.trans_le (Finset.sum_le_sum fun i _ ↦
    (C i).bond_le_finrank_cyclicBoundarySpace k)

/-- **Periodic bond gap.** Either the middle Schmidt rank is at least the minimum
periodic bond or the length is below twice the uniform cyclic threshold. -/
theorem IsBondMinimalAt.le_cutRank_or_length_lt {T : MPSTensor d D}
    (hT : IsBondMinimalAt T N) (hN : 0 < N) :
    D ≤ cutRank (interval N 0 (N / 2)) (mpv T (N := N)) ∨ N < 2 * periodicWordSpanBound D := by
  by_cases h : N < 2 * periodicWordSpanBound D
  · exact Or.inr h
  exact Or.inl (hT.le_cutRank hN (by omega) (by omega))

/-- A periodic representation with a long ring admits an exact compression to
at most the middle Schmidt rank. The input tensor need not be minimal. -/
theorem exists_mpv_eq_le_middle_cutRank (T : MPSTensor d D)
    (hN : 0 < N) (hlong : 2 * periodicWordSpanBound D ≤ N) :
    ∃ (E : ℕ) (S : MPSTensor d E), E ≤ cutRank (interval N 0 (N / 2)) (mpv T (N := N)) ∧
      ∀ σ : Fin N → Fin d, mpv S σ = mpv T σ := by
  obtain ⟨E, S, hE, hS, he⟩ := exists_bondMinimalAt T N
  refine ⟨E, S, ?_, he⟩
  rw [← funext he]
  exact (hS.le_cutRank_or_length_lt hN).resolve_right
    (not_lt_of_ge ((Nat.mul_le_mul_left _ (blockInjectivityBound_mono hE)).trans hlong))

/-- The same alternative against an arbitrary open-chain tensor. Its sites and
internal bond sizes need not agree with one another. -/
theorem IsBondMinimalAt.le_open_bond_or_length_lt {T : MPSTensor d D}
    (hT : IsBondMinimalAt T N) (hN : 0 < N) {E : ℕ} (B : OBCChainTensor d E N)
    (he : ∀ σ, mpv T σ = B.coeff σ) :
    D ≤ B.bondDim ⟨N / 2, by omega⟩ ∨ N < 2 * periodicWordSpanBound D := by
  refine (hT.le_cutRank_or_length_lt hN).imp_left fun h ↦ ?_
  rw [funext he] at h
  exact h.trans (B.cutRank_coeff_le ⟨N / 2, by omega⟩)

end MPSTensor
