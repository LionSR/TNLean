/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.MPS.Tensor.UniformBoundary.Prefix
public import TNLean.MPS.Tensor.VaryingBond.CutRank
import TNLean.MPS.Tensor.VaryingBond.MinimalCutRepresentationCuts

/-!
# Physical Schmidt ranks and residuals

The matrix obtained by cutting an ordered word is the physical cut matrix
up to a reindexing. Extend a state to all words by zero at other lengths.
Then a row is determined by evaluation on words of the complementary length.
-/

@[expose] public section

noncomputable section

open MPSPreparation
open ManyBody (interval cutMatrix cutRank cutEquiv mem_interval)

namespace MPSTensor

variable {d N k : ℕ}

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

namespace UniformBoundary

open Module Submodule

/-- A state on one ring, extended by zero to words of all other lengths. -/
def ofState (ψ : (Fin N → Fin d) → ℂ) : Series d := fun w ↦
  if h : w.length = N then ψ (fun i ↦ w.get (Fin.cast h.symm i)) else 0

theorem ofState_apply (ψ : (Fin N → Fin d) → ℂ) (σ : Fin N → Fin d) :
    ofState ψ (List.ofFn σ) = ψ σ := by
  simp [ofState]

theorem ofState_cyclic {ψ : (Fin N → Fin d) → ℂ}
    (hti : ∀ s σ, ψ (OBCChainTensor.cyclicTranslateConfig s σ) = ψ σ)
    (x y : List (Fin d)) : ofState ψ (x ++ y) = ofState ψ (y ++ x) := by
  by_cases h : x.length + y.length = N
  · by_cases hy : y = []
    · simp [hy]
    have hx : x.length < N := by have : 0 < y.length := List.length_pos_iff.mpr hy; omega
    let s : Fin N := ⟨x.length, hx⟩
    have hw : (x ++ y).length = N := by simpa
    let σ : Fin N → Fin d := fun i ↦ (x ++ y).get (Fin.cast hw.symm i)
    have hs : List.ofFn σ = x ++ y := by
      apply List.ext_getElem
      · rw [List.length_ofFn, hw]
      · intros; rw [List.getElem_ofFn]; rfl
    have ht : List.ofFn (OBCChainTensor.cyclicTranslateConfig s σ) =
        (List.ofFn σ).rotate x.length := by
      apply List.ext_getElem
      · simp
      · intro i hi hi'
        rw [List.getElem_ofFn, List.getElem_rotate, List.getElem_ofFn]
        exact congrArg σ (Fin.ext (by simp [s, Fin.add_def]))
    rw [hs, List.rotate_append_length_eq] at ht
    rw [← hs, ← ht, ofState_apply, ofState_apply, hti]
  · simp [ofState, h, show y.length + x.length ≠ N by omega]

private theorem vanish {ψ : (Fin N → Fin d) → ℂ} {g : Series d}
    (hg : g ∈ rows (ofState ψ) k) {w : List (Fin d)} (hw : k + w.length ≠ N) : g w = 0 := by
  induction hg using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u, hu, rfl⟩ := hz
    simp [row, ofState, show u.length = k from hu, hw]
  | zero => rfl
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul _ _ _ ha => simp [ha]

theorem rows_eq_bot_of_lt (ψ : (Fin N → Fin d) → ℂ) (hk : N < k) :
    rows (ofState ψ) k = ⊥ := by
  refine eq_bot_iff.mpr fun g hg ↦ ?_
  change g = 0
  exact funext fun _ ↦ vanish hg (by omega)

/-- Restricting residuals to the complementary length leaves their dimension unchanged. -/
theorem finrank_rows (ψ : (Fin N → Fin d) → ℂ) (k : ℕ) :
    finrank ℂ (rows (ofState ψ) k) = finrank ℂ (span ℂ
      (Set.range fun σ : Fin k → Fin d ↦ fun τ : Fin (N - k) → Fin d ↦
        ofState ψ (List.ofFn σ ++ List.ofFn τ))) := by
  let V := rows (ofState ψ) k
  let F := LinearMap.funLeft ℂ ℂ (fun τ : Fin (N - k) → Fin d ↦ List.ofFn τ)
  have hinj : Function.Injective (F ∘ₗ V.subtype) := by
    intro x y h
    refine Subtype.ext (funext fun w ↦ ?_)
    by_cases hw : k + w.length = N
    · have he : ∃ τ : Fin (N - k) → Fin d, List.ofFn τ = w := by
        rw [show N - k = w.length by omega]
        exact ⟨w.get, List.ofFn_get _⟩
      obtain ⟨τ, rfl⟩ := he
      exact congrFun h τ
    · exact (vanish x.property hw).trans (vanish y.property hw).symm
  change finrank ℂ V = _
  rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_comp, range_subtype]
  unfold V rows
  rw [map_span]
  apply congrArg (fun S : Set ((Fin (N - k) → Fin d) → ℂ) ↦ finrank ℂ (span ℂ S))
  ext g
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    change w.length = k at hw
    have he : ∃ σ : Fin k → Fin d, List.ofFn σ = w := by
      rw [← hw]; exact ⟨w.get, List.ofFn_get _⟩
    obtain ⟨σ, rfl⟩ := he
    exact ⟨σ, rfl⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨_, ⟨List.ofFn σ, List.length_ofFn, rfl⟩, rfl⟩

/-- The row dimension at an ordered cut is its physical Schmidt rank. -/
theorem finrank_rows_eq_cutRank (ψ : (Fin N → Fin d) → ℂ) (hk : k ≤ N) :
    finrank ℂ (rows (ofState ψ) k) = cutRank (interval N 0 k) ψ := by
  have he := cutRank_eq_finrank_span_append hk (ofState ψ)
  simp only [ofState_apply] at he
  rw [he, finrank_rows ψ k]
  let M : Matrix (Fin k → Fin d) (Fin (N - k) → Fin d) ℂ :=
    fun σ τ ↦ ofState ψ (List.ofFn σ ++ List.ofFn τ)
  exact (Matrix.finrank_span_range_col M.transpose).trans
    ((Matrix.rank_transpose M).trans (Matrix.finrank_span_range_col M).symm)


/-- On a ring the two complementary prefix lengths have the same row dimension. -/
theorem finrank_rows_compl {ψ : (Fin N → Fin d) → ℂ}
    (hti : ∀ s σ, ψ (OBCChainTensor.cyclicTranslateConfig s σ) = ψ σ) (hk : k ≤ N) :
    finrank ℂ (rows (ofState ψ) (N - k)) = finrank ℂ (rows (ofState ψ) k) := by
  rw [finrank_rows_eq_cutRank ψ hk, finrank_rows, Nat.sub_sub_self hk]
  have he := cutRank_eq_finrank_span_append hk (ofState ψ)
  simp only [ofState_apply] at he
  rw [he]
  have heq : (fun τ : Fin (N - k) → Fin d ↦ fun σ : Fin k → Fin d ↦
      ofState ψ (List.ofFn τ ++ List.ofFn σ)) =
      fun τ σ ↦ ofState ψ (List.ofFn σ ++ List.ofFn τ) := funext fun _ ↦
        funext fun _ ↦ ofState_cyclic hti _ _
  rw [heq]

end UniformBoundary
end MPSTensor
