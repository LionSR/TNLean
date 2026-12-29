/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicCut
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.QuadraticSeparation
public import TNLean.MPS.Tensor.VaryingBond.CutRank
import TNLean.MPS.Tensor.VaryingBond.MinimalCutRepresentationCuts
public import TNLean.MPS.CanonicalForm.Periodic.ActiveBlocks

/-!
# A finite-size gap for the homogeneous periodic bond

Let a ring of length \(N\) have minimum exact periodic bond \(D\). At a cut with
both sides of length at least \(6D^2\), the physical Schmidt rank is at least
\(D\). In particular either the middle cut already has rank at least \(D\) or
\(N < 12D^2\). The comparison with an open chain allows fully site-dependent
letters and rectangular internal bonds. The periodic tensor can depend on \(N\).
-/

@[expose] public section

noncomputable section

open MPTensor MPSPreparation
open ManyBody (interval cutMatrix cutRank cutEquiv mem_interval)

namespace MPSTensor

variable {d D N k : ℕ}

/-- Compute the physical cut rank by concatenating words. This identifies the
prefix and suffix coordinates with the two sides of the actual physical cut. -/
theorem cutRank_eq_finrank_span_append (hk : k ≤ N) (f : List (Fin d) → ℂ) :
    cutRank (interval N 0 k) (fun σ : Fin N → Fin d ↦ f (List.ofFn σ)) =
      Module.finrank ℂ (Submodule.span ℂ (Set.range fun τ : Fin (N - k) → Fin d ↦
        fun σ : Fin k → Fin d ↦ f (List.ofFn σ ++ List.ofFn τ))) := by
  let e := cutPrefixConfigEquiv (d := d) hk
  let g := cutSuffixConfigEquiv (d := d) hk
  let M := cutMatrix (interval N 0 k) (fun σ : Fin N → Fin d ↦ f (List.ofFn σ))
  have he : (Matrix.reindex e.symm g.symm M).col =
      fun (τ : Fin (N - k) → Fin d) (σ : Fin k → Fin d) ↦ f (List.ofFn σ ++ List.ofFn τ) := by
    funext τ σ
    change f (List.ofFn ((cutEquiv _ (interval N 0 k)).symm (e σ, g τ))) = _
    congr 1
    rw [List.ofFn_congr (show N = k + (N - k) by omega), List.ofFn_add]
    refine congrArg₂ List.append (congrArg List.ofFn (funext fun p ↦ ?_))
      (congrArg List.ofFn (funext fun q ↦ ?_))
    · have hp : Fin.cast (show N = k + (N - k) by omega).symm
          (Fin.castLE (Nat.le_add_right k (N - k)) p) = Fin.castLE hk p := Fin.ext rfl
      rw [hp, ManyBody.cutEquiv_symm_apply_mem (v := Fin.castLE hk p) _ _
        (mem_interval.mpr ⟨Nat.zero_le _, p.isLt⟩)]
      exact congrFun (e.symm_apply_apply σ) p
    · have hq : Fin.cast (show N = k + (N - k) by omega).symm (Fin.natAdd k q) =
          ⟨k + q.val, by omega⟩ := Fin.ext rfl
      rw [hq, ManyBody.cutEquiv_symm_apply_not_mem (v := (⟨k + q.val, by omega⟩ : Fin N)) _ _
        (fun h ↦ by have := (mem_interval.mp h).2; simp at this)]
      exact congrFun (g.symm_apply_apply τ) q
  rw [← he, Matrix.finrank_span_range_col, Matrix.rank_reindex]
  rfl

variable {b : ℕ} {dim period : Fin b → ℕ} [∀ j, NeZero (period j)]
    {A : (j : Fin b) → MPSTensor d (dim j)}

/-- Exact physical Schmidt rank in terms of the active periodic sectors.
The summand of an injective block of size \(r\) reduces to \(r^2\). -/
theorem cutRank_eq_sum_finrank_cyclicBoundarySpace
    (hPer : ∀ j, IsPeriodic (period j) (A j))
    (C : ∀ j, PeriodicCyclicSpanData (A j) (period j) (periodicWordSpanBound (dim j)))
    (hDistinct : BlocksNotGaugePhaseEquiv A) (hD : ∑ j, dim j ≤ D)
    (hdvd : ∀ j, period j ∣ N) {c : Fin b → ℂ} (hc : ∀ j, c j ≠ 0)
    (hk : k ≤ N) (hl : 6 * D ^ 2 ≤ k) (hr : 6 * D ^ 2 ≤ N - k) :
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
    (periodic_multiblock_simultaneous_span_quadratic hPer C hDistinct hD hl)
    (periodic_multiblock_simultaneous_span_quadratic hPer C hDistinct hD hr)


/-- Both sides of a sufficiently long cut have Schmidt rank at least the minimum
periodic bond. This holds on the given ring, with no compatibility across lengths. -/
theorem IsBondMinimalAt.le_cutRank {T : MPSTensor d D} (hT : IsBondMinimalAt T N)
    (hN : 0 < N) (hl : 6 * D ^ 2 ≤ k) (hr : k + 6 * D ^ 2 ≤ N) :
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
periodic bond, or that bond is strictly larger than \(\sqrt{N/12}\). -/
theorem IsBondMinimalAt.le_cutRank_or_length_lt {T : MPSTensor d D}
    (hT : IsBondMinimalAt T N) (hN : 0 < N) :
    D ≤ cutRank (interval N 0 (N / 2)) (mpv T (N := N)) ∨ N < 12 * D ^ 2 := by
  by_cases h : N < 12 * D ^ 2
  · exact Or.inr h
  exact Or.inl (hT.le_cutRank hN (by omega) (by omega))

/-- A periodic representation with a long ring admits an exact compression to
at most the middle Schmidt rank. The input tensor need not be minimal. -/
theorem exists_mpv_eq_le_middle_cutRank (T : MPSTensor d D)
    (hN : 0 < N) (hlong : 12 * D ^ 2 ≤ N) :
    ∃ (E : ℕ) (S : MPSTensor d E), E ≤ cutRank (interval N 0 (N / 2)) (mpv T (N := N)) ∧
      ∀ σ : Fin N → Fin d, mpv S σ = mpv T σ := by
  obtain ⟨E, S, hE, hS, he⟩ := exists_bondMinimalAt T N
  refine ⟨E, S, ?_, he⟩
  rw [← funext he]
  exact (hS.le_cutRank_or_length_lt hN).resolve_right
    (not_lt_of_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE 2)).trans hlong))

/-- The same alternative against an arbitrary open-chain tensor. Its sites and
internal bond sizes need not agree with one another. -/
theorem IsBondMinimalAt.le_open_bond_or_length_lt {T : MPSTensor d D}
    (hT : IsBondMinimalAt T N) (hN : 0 < N) {E : ℕ} (B : OBCChainTensor d E N)
    (he : ∀ σ, mpv T σ = B.coeff σ) :
    D ≤ B.bondDim ⟨N / 2, by omega⟩ ∨ N < 12 * D ^ 2 := by
  refine (hT.le_cutRank_or_length_lt hN).imp_left fun h ↦ ?_
  rw [funext he] at h
  exact h.trans (B.cutRank_coeff_le ⟨N / 2, by omega⟩)

end MPSTensor
