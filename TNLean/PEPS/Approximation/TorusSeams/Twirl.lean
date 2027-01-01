/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Strips

/-!
# Averaging over both axes

A strip estimate is stable under arbitrary physical translations.
Use this fact to give the physical density *all* translation
symmetries before selecting its leading eigenline.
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

theorem Strips.charts (hs : Strips n m b g Ω ψ ε) (hm : m ≤ n) :
    StripCharts hm (8 * b) g Ω ψ ε := by
  intro c hc hc' T _ _ f hf
  refine hs (w := m - 8 * b) (by omega) (↑(c + 8 * b)) (↑(n - m + c + 8 * b)) 0
    f (f.trans (align hm c)) ?_
  intro i
  have hv := (f i).1.val_lt
  have hy : (f.trans (align hm c) i).2 = 0 + (f i).2 := (zero_add _).symm
  have hx : (f.trans (align hm c) i).1 =
      ↑(if (f i).1.val < c then (f i).1.val else n - m + (f i).1.val) := rfl
  rcases hf i with h | h
  · let d := m - c - 8 * b + (f i).1.val
    refine ⟨d, by dsimp [d]; omega, ?_, ?_, hy⟩
    · rw [← Nat.cast_add, show c + 8 * b + d = m + (f i).1.val by dsimp [d]; omega]
      simp
    · rw [hx, ite_eq_left h, ← Nat.cast_add, show n - m + c + 8 * b + d =
        n + (f i).1.val by dsimp [d]; omega]
      simp
  · let d := (f i).1.val - (c + 8 * b)
    refine ⟨d, by dsimp [d]; omega, ?_, ?_, hy⟩
    · rw [← Nat.cast_add, show c + 8 * b + d = (f i).1.val by dsimp [d]; omega,
        ZMod.natCast_zmod_val]
    · rw [hx, ite_eq_right (by omega), ← Nat.cast_add, show n - m + c + 8 * b + d =
        n - m + (f i).1.val by dsimp [d]; omega]

/-- One purification of the translation average, with unchanged
strip precision. All symmetries refer to its physical density. -/
theorem Strips.twirl (hs : Strips n m b g Ω ψ ε) (hψ : ‖ψ‖ = 1) :
    ∃ p : EuclideanSpace ℂ (TorusVertex m n ⊕ TorusVertex m n → Fin q), ‖p‖ = 1 ∧
      Strips n m b Embedding.inl Ω p ε ∧
      ∀ t, Commute (readout Embedding.inl p) (sitePermOp (Equiv.addLeft t)) := by
  let a (t : TorusVertex m n) := (Equiv.addLeft t).toEmbedding.trans g
  obtain ⟨p, hp, he⟩ := purify_readout (average_pos a ψ) (average_trace a hψ)
  refine ⟨p, hp, ?_, ?_⟩
  · intro w hw x X t T _ _ f F h
    exact average_matches he fun i ↦ hs.shifted i hw x X t f F h
  · intro t
    rw [he]
    exact average_commute a ψ _ (Equiv.addRight t) fun i ↦
      Embedding.ext fun j ↦ congrArg g (add_assoc i t j).symm

end TNLean.PEPS.TorusSeams
