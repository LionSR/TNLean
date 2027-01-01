/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusExtension.Interval

/-!
# All cyclic strips of the longer torus

For each tested strip the joined labels lie in a single copy.
Translate the test on the source square and restrict to that copy.
No copy is singled out in the preparation.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusExtension

open Approximation TorusInformation TorusSeams Function

variable {k n H b c q w d : ℕ} [NeZero k] [NeZero n] [NeZero H]

variable {W : Type} [Fintype W] [DecidableEq W] {ε μ : ℝ}
  {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)} {ψ : EuclideanSpace ℂ (W → Fin q)}

theorem Joined.strips {g : ZMod k × TorusVertex n n ↪ W}
    (hs : Joined (Equiv.addRight 1) b g Ω ψ ε) (hΩ : ‖Ω‖ = 1)
    (ht : ∀ t, Commute (vecMulVec Ω.ofLp (star Ω.ofLp)) (sitePermOp (Equiv.addLeft t))) :
    Strips n (k * n) b ((splitBlocks k n n).toEmbedding.trans g) Ω ψ ε := by
  intro w hw x X t T _ _ f F h
  let e := splitBlocks k n n
  let d := f.trans e.toEmbedding
  obtain ⟨c, hc, hc', j, h₁⟩ := single_copy (H := n) x ((le_min_iff.mp hw).2)
  have hd (i : T) : (d i).2.1.val < c ∨ c + b ≤ (d i).2.1.val := by
    obtain ⟨a, ha, hi, -⟩ := h i
    exact (h₁ (f i) a ha hi).1
  let v : TorusVertex n n := ((block k n x).2 - X, -t)
  let F' := F.trans (Equiv.addLeft v).toEmbedding
  have he : d.trans (joinAt (Equiv.addRight 1) n n c).toEmbedding = F'.trans (slot j) := by
    apply Embedding.ext
    intro i
    obtain ⟨a, ha, hi, hX, ht⟩ := h i
    refine (h₁ (f i) a ha hi).2.trans ?_
    change (j, (block k n x).2 + ↑a, (f i).2) = (j, v + F i)
    refine Prod.ext rfl ?_
    apply Prod.ext
    · change _ = (block k n x).2 - X + (F i).1
      rw [hX, ← add_assoc, sub_add_cancel]
    · change _ = -t + (F i).2
      rw [ht, neg_add_cancel_left]
  have hm := hs hc hc' d hd
  rw [he] at hm
  have h₂ : Matches F (F'.trans (slot j)) Ω (copies (ZMod k) Ω) (0 + 0) :=
    (matches_invariant (ht v) F).trans ((slot_matches j hΩ).restrict F')
  exact matches_mono (h₂.trans hm) (by simp)

/-- Full trace norm on all cyclic strips up to the original
width less eight buffer lengths, for any multiplier. -/
theorem extend [NeZero q] (k : ℕ) [NeZero k] (hb : 8 * b ≤ n)
    (hΩ : ‖Ω‖ = 1) (hi : BandBound Ω b μ)
    (ht : ∀ t, Commute (vecMulVec Ω.ofLp (star Ω.ofLp)) (sitePermOp (Equiv.addLeft t))) :
    ∃ p : EuclideanSpace ℂ (TorusVertex (k * n) n ⊕ TorusVertex (k * n) n → Fin q),
      ‖p‖ = 1 ∧ Strips n (k * n) b Embedding.inl Ω p (2 * seamError (k * μ)) ∧
      ∀ t, Commute (readout Embedding.inl p) (sitePermOp (Equiv.addLeft t)) := by
  obtain ⟨p, hp, hs⟩ := join_copies (Equiv.addRight (1 : ZMod k)) hb hΩ hi
  rw [ZMod.card] at hs
  exact Strips.twirl (hs.strips hΩ ht) hp

end TNLean.PEPS.TorusExtension
