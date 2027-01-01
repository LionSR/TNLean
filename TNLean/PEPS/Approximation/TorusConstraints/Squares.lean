/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusConstraints.Comparison
public import TNLean.PEPS.Approximation.TorusInformation.Transfer

/-!
# A uniform comparison from two sets of local charts

Choose the constants before the two volumes and the test. The
charts supply agreement on small patches and on one buffered
test region. They need no information or spectral estimates.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusConstraints

open Approximation.Periodic Approximation.Projection TorusInformation

variable {k q d m n : ℕ} [NeZero m] [NeZero n]

open Function

/-- Cut error at a depth of `l` interaction ranges. -/
noncomputable def tail (C c J : ℝ) (l : ℕ) := C * J * Real.exp (-(c * Real.sqrt l))

/-- Cost of transferring decoupling to a matched buffer. -/
noncomputable def information (L a : ℝ) (q n : ℕ) (s μ : ℝ) :=
  L * Real.exp (-(a * s)) + 12 * Real.sqrt (μ / 2) * (1 + (n : ℝ) ^ 2 * Real.log q)

variable {D J Δ : ℝ}

/-- **Finite square comparison.** All constants are uniform at
fixed physical dimension, range, norm, gap and buffer aspect ratio.
The trial vectors in the two directions may live on different
registers and have entirely different spectators. -/
theorem two_squares (k : ℕ) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hD : 0 ≤ D) :
    ∃ C c L a : ℝ, 0 < C ∧ 0 < c ∧ 0 < L ∧ 0 < a ∧
      ∀ {n N l d t : ℕ} [NeZero n] [NeZero N] {κ s μ r r' : ℝ}
        {V W B : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
        [Fintype B] [DecidableEq B] {i : Site N ↪ W} {j : Site n ↪ V}
        {f : B ↪ Site N} {g : B ↪ Site n} {S T : Finset (Site N)} {S' T' : Finset (Site n)}
        {U : Finset W} {x y : Ket W q} {x' y' : Ket V q} {h : Density (Point k) q}
        {Ω : Ket (Site n) q} {u : Ket (Site N) q}
        {hs : k ≤ n} {hL : k ≤ N} {hn : side k d ≤ n} {hN : side k d ≤ N},
        let ε := tail C c J l
        0 < k → (l + 2) * k ≤ d → h.IsHermitian → ‖h‖ ≤ J →
        Ground hs h Δ Ω → Ground hL h Δ u → 0 ≤ μ → 0 < t →
        0 < κ → (N : ℝ) ^ 2 = κ * (n : ℝ) ^ 2 → (n : ℝ) ≤ D * s →
        Charts hn hN i S T t Ω x y μ → Charts hN hn j S' T' t u x' y' μ →
        0 < r' → r' + 2 * disturbance n t Δ J ε μ ≤ ‖⟪x', y'⟫_ℂ‖ →
        0 < r → r + 2 * disturbance N t Δ J ε μ +
          leakage k d n N t κ Δ J ε r' ≤ ‖⟪x, y⟫_ℂ‖ →
        FitsInside i S (d + k) U → Buffered Ω y (Finset.univ.map (f.trans i)) U s μ →
        Matches g (f.trans i) Ω y μ →
        traceNorm (marginal f u - marginal g Ω) ≤
          error k d n N t κ Δ J ε μ r r' (information L a q n s μ) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨C, c, hC, hc, hcut⟩ := uniform k J hΔ
  obtain ⟨a, L, ha, h₁, hinfo⟩ := transferred_information k hD hq
    (show 0 ≤ (k : ℝ) ^ 2 * J by positivity) hΔ
  refine ⟨C, c, L, a, hC, hc, h₁, ha, ?_⟩
  intro n N l d t _ _ κ s μ r r' V W B _ _ _ _ _ _ i j f g S T S' T' U x y x' y' h
    Ω u hs hL hn hN ε hk hd hh hnorm hg hg' hμ ht hκ hsize hscale hf hb hr' hz' hr hz
    hu hbuf hm
  have hε : 0 ≤ ε := by unfold ε tail; positivity
  have hi := hinfo (strip_input hk hh hnorm hg).1 hf.ket hscale hbuf
  exact compare (hcut hk hn hh hnorm l hd) (hcut hk hN hh hnorm l hd)
    hh hnorm hΔ hg hg' hε hμ ht hκ hsize hf hb hr' hz' hr hz hu hbuf.disjoint hi hm

end TNLean.PEPS.TorusConstraints
