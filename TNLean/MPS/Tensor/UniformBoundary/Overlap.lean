/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.MPS.Tensor.UniformBoundary.Continuation
public import TNLean.MPS.Tensor.UniformBoundary.Cut

/-!
# One physical cut controls the shorter intervals

For a cyclic state, two translated intervals of length \(L\) can meet on
any interval of length \(k\le\min(L,N-L)\). The rank inequality
\(r_A\le r_{AB}r_{AC}\) of Cadney, Huber, Linden and Winter
(arXiv:1308.0539, Theorem 1) yields \(r_k\le r_L^2\).
Here a direct word-space proof also applies to general cyclic series.
-/

@[expose] public section

noncomputable section

open Module Submodule
namespace MPSTensor.UniformBoundary

variable {d K N : ℕ}

open ManyBody (cutRank interval)

variable {f : Series d} {k L : ℕ}

/-- Split each chosen word of length \(N-L\) just before its final \(k\) letters.
Each fixed initial segment contributes a translate of a space of dimension
at most the row dimension at length \(L\). -/
theorem finrank_rows_le_product (hc : ∀ x y, f (x ++ y) = f (y ++ x))
    (hl : k ≤ L) (hr : k ≤ N - L) (hL : L ≤ N) :
    finrank ℂ (rows f (N - k)) ≤ finrank ℂ (rows f (N - L)) * finrank ℂ (rows f L) := by
  let x (b : chosen f (N - L)) := b.val.take (N - L - k)
  let V (b : chosen f (N - L)) := (rows f L).map (addEnd (x b))
  have hle : rows f (N - k) ≤ ⨆ b, V b := by
    refine span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    change w.length = N - k at hw
    let v := w.drop (N - L)
    have hrow : row f (w.take (N - L)) ∈ span ℂ (row f '' chosen f (N - L)) := by
      rw [span_chosen]
      exact row_mem_rows _ (by rw [List.length_take, hw]; omega)
    have hs : span ℂ (row f '' chosen f (N - L)) ≤
        (⨆ b, V b : Submodule ℂ (Series d)).comap (readWord v) := by
      refine span_le.mpr ?_
      rintro _ ⟨b, hb, rfl⟩
      rw [SetLike.mem_coe, mem_comap, readWord_row]
      apply le_iSup V ⟨b, hb⟩
      let t := b.drop (N - L - k) ++ v
      refine ⟨row f t, row_mem_rows _ ?_, ?_⟩
      · simp only [t, v, List.length_append, List.length_drop, hb.1, hw]
        omega
      · rw [addEnd_row hc]
        unfold x t
        rw [← List.append_assoc, List.take_append_drop]
    have hg := hs hrow
    rw [mem_comap, readWord_row, show w.take (N - L) ++ v = w from List.take_append_drop _ _] at hg
    exact hg
  refine (finrank_mono hle).trans ?_
  have hd (b) : finrank ℂ (V b) ≤ finrank ℂ (rows f L) :=
    Submodule.finrank_map_le _ _
  exact (finrank_sum_le V hd).trans (Nat.mul_le_mul_right _ (card_chosen_le _ _))

/-- Rank at a central cut bounds every other prefix rank on the ring. -/
theorem finrank_rows_le_sq_middle {ψ : (Fin N → Fin d) → ℂ}
    (hti : ∀ s σ, ψ (OBCChainTensor.cyclicTranslateConfig s σ) = ψ σ) (k : ℕ) :
    finrank ℂ (rows (ofState ψ) k) ≤ cutRank (interval N 0 (N / 2)) ψ ^ 2 := by
  have h (i : ℕ) (hi : i ≤ N / 2) :
      finrank ℂ (rows (ofState ψ) (N - i)) ≤ cutRank (interval N 0 (N / 2)) ψ ^ 2 := by
    have he := finrank_rows_le_product (N := N) (ofState_cyclic hti) hi
      (by omega) (by omega)
    rwa [finrank_rows_compl hti (by omega : N / 2 ≤ N),
      finrank_rows_eq_cutRank ψ (by omega : N / 2 ≤ N), ← sq] at he
  by_cases hk : k ≤ N
  · by_cases hs : k ≤ N / 2
    · rw [← finrank_rows_compl hti hk]
      exact h k hs
    · specialize h (N - k) (by omega)
      rwa [Nat.sub_sub_self hk] at h
  · rw [rows_eq_bot_of_lt _ (by omega), finrank_bot]
    exact Nat.zero_le _

end MPSTensor.UniformBoundary
