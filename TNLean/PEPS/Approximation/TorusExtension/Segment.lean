/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusExtension.Family

/-!
# A band straddling the start of one block

This is the reverse coordinate change. To read a band around a
chosen block start, take its low columns in that block and its high
columns in the preceding block.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusExtension

open Approximation TorusInformation TorusSeams Function

variable {k n H b c q w d : ℕ} [NeZero k] [NeZero n] [NeZero H]

variable {W : Type} [Fintype W] [DecidableEq W] {ε μ : ℝ}
  {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)} {ψ : EuclideanSpace ℂ (W → Fin q)}

variable {g : TorusVertex (k * n) n ↪ W} {l : ℕ}

/-- Label the physical sample in block coordinates. -/
def grid (g : TorusVertex (k * n) n ↪ W) : ZMod k × TorusVertex n n ↪ W :=
  (splitBlocks k n n).symm.toEmbedding.trans g

omit [NeZero k] [NeZero n] [Fintype W] [DecidableEq W] in
/-- Read the high columns in the previous block. -/
def around (j : ZMod k) (c : ℕ) : TorusVertex n n ↪ ZMod k × TorusVertex n n where
  toFun v := (if v.1.val < c then j else j - 1, v)
  inj' := fun _ _ h ↦ (Prod.mk.inj h).2

theorem segment_val (j : ZMod k) (v : TorusVertex n n) :
    ((splitBlocks k n n).symm (around j c v)).1 =
      ↑(n * j.val) + (if v.1.val < c then (↑v.1.val : ZMod (k * n))
        else ↑v.1.val - ↑n) := by
  change (↑(n * (if v.1.val < c then j else j - 1).val + v.1.val) : ZMod (k * n)) = _
  rw [Nat.cast_add]
  split
  · rfl
  · have h := block_start (n := n) (j - 1)
    rw [sub_add_cancel] at h
    rw [h]
    abel

private theorem within (j : ZMod k) {h : l + c ≤ n} (v : ↥(band n n l c h).sites) :
    ∃ d < l + c, ((splitBlocks k n n).symm (around j c v.val)).1 =
      ↑(n * j.val) - ↑l + ↑d ∧ v.val.1 = -↑l + ↑d := by
  rw [segment_val]
  have hv := mem_band.mp v.property
  have hv' := v.val.1.val_lt
  split
  · refine ⟨l + v.val.1.val, by omega, ?_, ?_⟩
    · rw [Nat.cast_add, ← add_assoc, sub_add_cancel]
    · rw [Nat.cast_add, neg_add_cancel_left, ZMod.natCast_zmod_val]
  · refine ⟨l + v.val.1.val - n, by omega, ?_, ?_⟩
    · rw [Nat.cast_sub (by omega), Nat.cast_add]
      abel
    · rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, sub_zero,
        neg_add_cancel_left, ZMod.natCast_zmod_val]

theorem segment_matches (hs : Strips n (k * n) b g Ω ψ ε) (j : ZMod k)
    (hw : l + c + 8 * b ≤ n) (h : l + c ≤ n) :
    let f := Embedding.subtype (· ∈ (band n n l c h).sites)
    Matches f (f.trans ((around j c).trans (grid g))) Ω ψ ε := by
  intro f
  have hn : n ≤ k * n := Nat.le_mul_of_pos_left n (NeZero.pos k)
  refine hs (w := l + c) (le_min (hw.trans hn) hw) (↑(n * j.val) - ↑l) (-↑l) 0
    ((f.trans (around j c)).trans (splitBlocks k n n).symm.toEmbedding) f ?_
  intro i
  obtain ⟨d, hd, hx, hy⟩ := within j i
  exact ⟨d, hd, hx, hy, (zero_add _).symm⟩

end TNLean.PEPS.TorusExtension
