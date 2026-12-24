/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Circuit.Party.Sheet.StackChange
public import TNLean.PEPS.Approximation.Frames.FrameRegisters

/-!
# Bounded changes of one encoded frame

Every operation of the protocol of Proposition 7.1 of the polynomial-PEPS manuscript replaces an
encoded frame by another with one gate of a few parties. `HasFrameChange` states this once, with
the bounds on the gate and on the reference vectors, and `rewriteGateBound` is the bound on the
expansion of the gate of a small-patch rewrite (Lemma 6.3).

## References

* Polynomial-PEPS manuscript (September 24, 2026), `05-frames.tex`, lines 188–218, and
  `06-geometry.tex`, lines 39–41 and 572–583.
-/

@[expose] public section

open TNLean.PEPS.EncodedFrame QuantumCircuit.Party

namespace TNLean.PEPS.Approximation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q] {pos : ι → ℝ × ℝ}
  {Party : Type} [Fintype Party] [DecidableEq Party]

/-- **A bounded change of one frame with bounded pair sources.** An original circuit from the
registers of `F` to those of `F'` that is a bounded change from the reference vector of `F` to that
of `F'`, with at most `rs` pair sources in each monomial: it has at most one nonprivate gate, with
participants in `S`, at most `K` monomials, coefficients of total modulus at most `K`, at most `r`
pair effects in each monomial, and reference-vector error at most `ε`.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 39–41 and 572–583. -/
def HasFrameChange (Ω : EuclideanSpace ℂ (ι → Fin q)) (F F' : Frame pos q Party) (S : Set Party)
    (r K rs : ℕ) (ε : ℝ) : Prop :=
  ∃ w : OriginalCircuit F.system F'.system,
    w.IsBoundedChange S r K ε (F.regRef Ω) (F'.regRef Ω) ∧ w.IsSourceBounded rs

variable {Ω : EuclideanSpace ℂ (ι → Fin q)} {F F' : Frame pos q Party} {S S' : Set Party}
  {r K rs : ℕ} {ε ε' : ℝ}

/-- A change of one frame remains bounded when its error bound is enlarged. -/
lemma HasFrameChange.mono_error (h : HasFrameChange Ω F F' S r K rs ε) (hε : ε ≤ ε') :
    HasFrameChange Ω F F' S r K rs ε' :=
  let ⟨w, hw, hs⟩ := h
  ⟨w, hw.mono subset_rfl le_rfl le_rfl hε, hs⟩

/-- A change of one frame remains bounded when its set of parties is enlarged. -/
lemma HasFrameChange.mono_parties (h : HasFrameChange Ω F F' S r K rs ε) (hS : S ⊆ S') :
    HasFrameChange Ω F F' S' r K rs ε :=
  let ⟨w, hw, hs⟩ := h
  ⟨w, hw.mono hS le_rfl le_rfl le_rfl, hs⟩

/-- The bound on the number of monomials and on the coefficient sum of the gate of a small-patch
rewrite with `b` patches, tag counts at most `C L ^ c` and test exponent `60`.

Polynomial-PEPS manuscript, `06-geometry.tex`, lines 572–583; Lemma 6.3 `lem:small-rewrite`,
`05-frames.tex`, lines 188–218. -/
abbrev rewriteGateBound (C c b L : ℕ) : ℕ :=
  (C + 1) ^ (3 * b) * (16 * b ^ 2 * (C + 1) ^ (6 * b) + 1) ^ (2 * b) *
    L ^ (3 * b * c + 4 * b * (3 * b * c + 30))

end TNLean.PEPS.Approximation

end
