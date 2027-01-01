/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusExtension.Buffers

/-!
# Eliminating the extra copy

Use a separate information comparison for each half block. Its
buffer can enter the opposite halves, including those of neighbors.
The entropy bound scales linearly in the number of blocks.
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

/-- Low half of a block. When the width is odd the high half
contains the extra column. -/
def lower (n : ℕ) [NeZero n] : Finset (TorusVertex n n) :=
  Finset.univ.filter fun v ↦ v.1.val < n / 2

theorem lower_buffer (hs : Strips n (k * n) b g Ω ψ ε) (hb : 20 * b ≤ n)
    (i : ZMod k) (t : Finset (ZMod k)) (ht : i ∉ t) :
    let r := grid g
    Buffered Ω ψ (interiors r (lower n) i)
      ((Finset.univ.map r)ᶜ ∪ t.biUnion (interiors r (lower n))) b ε := by
  refine block_buffer (l := b) (c := n / 2 + b) hs i i t ht (by omega) ?_ ?_ ?_
  · intro v hv
    have := (Finset.mem_filter.mp hv).2
    change (if v.1.val < n / 2 + b then i else i - 1, v) = _
    rw [ite_eq_left (by omega)]
  · intro v hv
    have := (Finset.mem_filter.mp hv).2
    omega
  · intro v hv
    have := (Finset.mem_filter.mp hv).2
    omega

theorem upper_buffer (hs : Strips n (k * n) b g Ω ψ ε) (hb : 20 * b ≤ n)
    (i : ZMod k) (t : Finset (ZMod k)) (ht : i ∉ t) :
    let r := grid g
    Buffered Ω ψ (interiors r (lower n)ᶜ i)
      ((Finset.univ.map r)ᶜ ∪ t.biUnion (interiors r (lower n)ᶜ)) b ε := by
  refine block_buffer (l := n - n / 2 + b) (c := b) hs i (i + 1) t ht (by omega) ?_ ?_ ?_
  · intro v hv
    simp [lower] at hv
    simp [around, show ¬v.1.val < b by omega]
  · intro v hv
    simp [lower] at hv
    omega
  · intro v hv
    simp [lower] at hv
    have := v.1.val_lt
    omega

omit [Fintype W] [DecidableEq W] in
theorem grid_range (g : TorusVertex (k * n) n ↪ W) :
    Finset.univ.map (grid g) = Finset.univ.map g := by
  rw [grid, ← Finset.map_map, Finset.univ_map_equiv_to_embedding]

theorem long_entropy {D J Δ : ℝ} (R : ℕ) (hD : 0 ≤ D) (hq : 1 ≤ q) (hJ : 0 ≤ J)
    (hΔ : 0 < Δ) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ {k n b : ℕ} [NeZero k] [NeZero n]
      {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)}
      {W : Type} [Fintype W] [DecidableEq W] {g : TorusVertex (k * n) n ↪ W}
      {ψ : EuclideanSpace ℂ (W → Fin q)} {ε : ℝ},
      IsTorusGround R J Δ Ω → ‖ψ‖ = 1 → (n : ℝ) ≤ D * b →
      20 * b ≤ n → Strips n (k * n) b g Ω ψ ε →
      regionEntropy ψ (Finset.univ.map g)ᶜ ≤
        k * (C * Real.exp (-(a * b)) + 12 * √(ε / 2) * (1 + (n : ℝ) ^ 2 * Real.log q)) := by
  obtain ⟨a, C, ha, hC, hi⟩ := family_entropy R hD hq hJ hΔ
  refine ⟨a, C, ha, hC, ?_⟩
  intro k n b _ _ Ω W _ _ g ψ ε hΩ hψ hn hb hs
  have he := hi (grid g) (lower n) hΩ hψ hn (lower_buffer hs hb) (upper_buffer hs hb)
  rwa [grid_range, ZMod.card] at he

end TNLean.PEPS.TorusExtension
