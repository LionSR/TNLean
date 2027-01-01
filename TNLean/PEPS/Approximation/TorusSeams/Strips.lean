/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Arc

/-!
# Labelled strips at arbitrary locations

The two embeddings may differ by any translation along either
axis. A test can use all rows and can omit an arbitrary subset of
the strip. The quantity bounded is the full trace norm.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {m n H b c : ℕ} [NeZero m] [NeZero n] [NeZero H]

open Function

variable {q R : ℕ} {J Δ D ε : ℝ} {W : Type} [Fintype W] [DecidableEq W]
  {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)} {ψ : EuclideanSpace ℂ (W → Fin q)}
  {hm : m ≤ n} {g : TorusVertex m n ↪ W}

/-- All tests in a cyclic strip of width at most the shorter length minus eight buffers,
with the same offsets on the source and the physical rectangle.
The row coordinate can shift
by a common translation. -/
def Strips (n m : ℕ) [NeZero n] [NeZero m] (b : ℕ) (g : TorusVertex m n ↪ W)
    (Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q))
    (ψ : EuclideanSpace ℂ (W → Fin q)) (ε : ℝ) : Prop :=
  ∀ {w : ℕ}, w + 8 * b ≤ min m n →
    ∀ (x : ZMod m) (X t : ZMod n) {T : Type} [Fintype T] [DecidableEq T]
      (f : T ↪ TorusVertex m n) (F : T ↪ TorusVertex n n),
      (∀ i, ∃ d : ℕ, d < w ∧ (f i).1 = x + ↑d ∧ (F i).1 = X + ↑d ∧
        (F i).2 = t + (f i).2) → Matches F (f.trans g) Ω ψ ε

theorem StripCharts.strips (hs : StripCharts hm b g Ω ψ ε)
    (ht : ∀ t, Commute (vecMulVec Ω.ofLp (star Ω.ofLp)) (sitePermOp (Equiv.addLeft t))) :
    Strips n m b g Ω ψ ε := by
  intro w hw x X t T _ _ f F h
  rw [min_eq_left hm] at hw
  obtain ⟨c, hc, hc', hcut⟩ := choose_cut x.val_lt hw
  have hf (i : T) : (f i).1.val < c ∨ c + b ≤ (f i).1.val := by
    obtain ⟨d, hd, hi, -⟩ := h i
    exact (arc_align hm hw hc' hcut hi hd).1
  let z := (align hm c (x, (0 : ZMod n))).1
  let v : TorusVertex n n := (X - z, t)
  let a := f.trans (align hm c)
  have he : a.trans (Equiv.addLeft v).toEmbedding = F := by
    apply Embedding.ext
    intro i
    obtain ⟨d, hd, hi, h₁, h₂⟩ := h i
    apply Prod.ext
    · change X - z + (align hm c (f i)).1 = _
      rw [(arc_align hm hw hc' hcut hi hd).2, h₁]
      dsimp only [z]
      abel
    · exact h₂.symm
  have hh := matches_symm (matches_invariant (ht v) a)
  rw [he] at hh
  exact matches_mono (hh.trans (hs hc hc' f hf)) (zero_add ε).le

theorem Strips.shifted (hs : Strips n m b g Ω ψ ε) (v : TorusVertex m n) :
    Strips n m b ((Equiv.addLeft v).toEmbedding.trans g) Ω ψ ε := by
  intro w hw x X t T _ _ f F h
  refine hs hw (v.1 + x) X (t - v.2) (f.trans (Equiv.addLeft v).toEmbedding) F ?_
  intro i
  obtain ⟨d, hd, hi, h₁, h₂⟩ := h i
  refine ⟨d, hd, ?_, h₁, ?_⟩
  · change v.1 + (f i).1 = _
    rw [hi, add_assoc]
  · change _ = t - v.2 + (v.2 + (f i).2)
    rw [h₂]
    abel

theorem Strips.replace {u : EuclideanSpace ℂ (TorusVertex m n → Fin q)} {η : ℝ}
    (hs : Strips n m b g Ω ψ ε) (hu : Matches g (Embedding.refl _) ψ u η) :
    Strips n m b (Embedding.refl _) Ω u (ε + η) := by
  intro w hw x X t T _ _ f F h
  exact replace_tests hu (hs hw x X t f F h)

end TNLean.PEPS.TorusSeams
