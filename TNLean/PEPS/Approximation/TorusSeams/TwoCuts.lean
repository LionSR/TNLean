/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Shorten

/-!
# Shortening with exact descriptions away from two cuts

For a fixed second gap keep both purifications. One is exact on
the raw arrangement away from the join. The other is exact across
the join away from the chosen gap. The shared physical embedding
is fixed before the tests.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {m n H b c : ℕ} [NeZero m] [NeZero n] [NeZero H]

variable {q R : ℕ} {J Δ D μ : ℝ}
  {Ω : EuclideanSpace ℂ (TorusVertex n H → Fin q)}

open Function

/-- Accuracy is used solely to bound the vector distance. Both
statements about marginals are exact. -/
theorem two_cuts [NeZero q] (hm : m ≤ n) (hc : 2 * b ≤ c) (hc' : c + 3 * b ≤ m)
    (hΩ : ‖Ω‖ = 1)
    (ht : Commute (vecMulVec Ω.ofLp (star Ω.ofLp)) (sitePermOp (Equiv.addLeft (shift m n))))
    (hi : BandBound Ω b μ) :
    ∃ p r : EuclideanSpace ℂ (TorusVertex n H ⊕ TorusVertex n H → Fin q),
      ‖p‖ = 1 ∧ ‖r‖ = 1 ∧ ‖p - r‖ ≤ seamError μ ∧
      ∀ {T : Type} [Fintype T] [DecidableEq T] (f : T ↪ TorusVertex m H),
        let g := (f.trans (align hm c)).trans Embedding.inl
        ((∀ i, 2 * b ≤ (f i).1.val ∧ (f i).1.val < m - 2 * b) →
          Matches (f.trans (align hm m)) g Ω p 0) ∧
        ((∀ i, (f i).1.val < c ∨ c + b ≤ (f i).1.val) →
          Matches (f.trans (align hm c)) g Ω r 0) := by
  let B := gapSites n H b
  let E := arms m n H b c
  let D := (B ∪ E)ᶜ
  have hd : Disjoint B D := disjoint_compl_right.mono_left Finset.subset_union_left
  have hs : Disjoint (shoulders n H b) D := disjoint_compl_right.mono_left
    ((shoulders_arms hm hc hc').trans Finset.subset_union_right)
  have ht' := retained_error (b := b) (c := c) hm (by omega) hΩ ht hi
  rw [← outside_gaps (gap_arms hm hc')] at ht'
  obtain ⟨p, r, hp, hr, he, hall⟩ := glue_pair ((norm_move _ Ω).trans hΩ) hΩ hd
    gap_disjoint hs ht' (hi.gap (by omega))
  refine ⟨p, r, hp, hr, he, ?_⟩
  intro T _ _ f g
  obtain ⟨hl, hh⟩ := hall (f.trans (align hm c))
  refine ⟨fun h ↦ ?_, fun h ↦ hh fun i hd' ↦ Finset.mem_compl.mp hd' (align_mem hm (h i))⟩
  have ht'' := matches_move (arrange hm c) (f.trans (align hm m)) Ω
  have he' : (f.trans (align hm m)).trans (arrange hm c).toEmbedding = f.trans (align hm c) :=
    Embedding.ext fun i ↦ arrange_apply hm c (f i)
  rw [he'] at ht''
  have hf (i : T) : f.trans (align hm c) i ∉ B ∪ shoulders n H b := by
    rw [show B = gapSites n H b from rfl, gap_union, mem_gapSites, Embedding.trans_apply, align_val]
    have := h i
    split <;> omega
  exact matches_mono (ht''.trans (hl hf)) (by norm_num)

end TNLean.PEPS.TorusSeams
