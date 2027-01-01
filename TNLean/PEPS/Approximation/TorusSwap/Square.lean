/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSwap.RowSwap
public import TNLean.PEPS.Approximation.TorusConstraints.Squares
public import TNLean.PEPS.Approximation.TorusPreparation.Square

/-!
# The horizontal alternative from one fixed translated interaction

Choose all constants before the sizes. The rectangle is chosen
before the cells, the row band, the truncation, the sweep length
and the visibility threshold. Only the original square needs a gap.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSwap

open Approximation.Periodic (Ket Density)
open TorusPreparation TorusExtension TorusCover TorusSeams TorusHorizontal
open Function ManyBody.GlobalMarkov TorusInformation TorusSweep

variable {m n h q b d k t : ℕ} [NeZero m] [NeZero n]

variable {I : Type} [Fintype I] {σ : Cells m h I} {Y : Rows n h}
  {u : Ket (TorusVertex m n) q} {D : ℝ}

open Approximation.Periodic (Site Point)
open Approximation.Projection TorusConstraints SpectralFilter

variable {K : Density (Point k) q} {J Δ ε μ : ℝ} {Ω : Ket (Site n) q}
  {hk : 0 < k} {hs : k ≤ n} {hn : side k d ≤ n} {hm : side k d ≤ m}

/-- **Uniform two-copy alternative.** The same pure, homogeneous
rectangular state works for every horizontal cut. -/
theorem square_alternative (k : ℕ) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hD : 0 ≤ D) :
    ∃ C c a B : ℝ, 0 < C ∧ 0 < c ∧ 0 < a ∧ 0 < B ∧ ∃ b₀ : ℕ,
      ∀ {m n b : ℕ} [NeZero m] [NeZero n] {K : Density (Point k) q}
        {Ω : Ket (Site n) q} {hs : k ≤ n},
      0 < k → K.IsHermitian → ‖K‖ ≤ J → Ground hs K Δ Ω →
      b₀ ≤ b → (n : ℝ) ≤ D * b →
      (64 * b ≤ m ∧ m ≤ n ∨
        20 * b ≤ n ∧ ∃ s : ℕ, 0 < s ∧ m = s * n ∧ (s : ℝ) ≤ Real.exp (a * b)) →
      ∃ u : Ket (TorusVertex m n) q, ‖u‖ = 1 ∧
        (∀ z, Commute (vecMulVec u.ofLp (star u.ofLp)) (sitePermOp (Equiv.addLeft z))) ∧
        Strips n m b (Embedding.refl _) Ω u (Real.exp (-(a * b))) ∧
        ∀ {h : ℕ}, b ≤ h → 16 * h + 8 * b ≤ min m n →
          ∃ σ : Cells m h (Fin (m / (8 * h))), ∀ Y : Rows n h,
            let A := B * ↑(m / (8 * h))
            Joins σ Y A u ∧
            ∀ {d l t : ℕ} {ρ : ℝ} {hm : side k d ≤ m} {hn : side k d ≤ n},
              let η := allowance m n Δ J (tail C c J l) (Real.exp (-(a * b)))
              (l + 2) * k ≤ d → side k d + 8 * b ≤ min m n → 0 < t → 0 < ρ →
              StrongSwap Y u (margin h k d t) (swapError t η ρ (Real.exp (-2 * A))) ∨
                Visible σ Y A u (torusTest hm hn K Δ J (density hs K Ω))
                  (residualEnergy (degree k d) t η ρ) (visibility t η ρ) := by
  obtain ⟨C, c, hC, hc, hu⟩ := TorusConstraints.uniform k J hΔ
  obtain ⟨a, B, ha, hB, b₀, hj⟩ := square_joins k hD hq
    (show 0 ≤ (k : ℝ) ^ 2 * J by positivity) hΔ
  refine ⟨C, c, a, B, hC, hc, ha, hB, b₀ + 1, ?_⟩
  intro m n b _ _ K Ω hs hk hh hK hg hb hnb hw
  obtain ⟨hg', he⟩ := strip_input hk hh hK hg
  obtain ⟨u, hn, ht, hstr, hjoin⟩ := hj (by omega) hnb hw hg' he
  refine ⟨u, hn, ht, hstr, ?_⟩
  intro h hh' hsize
  obtain ⟨σ, hσ⟩ := hjoin hh' hsize
  refine ⟨σ, fun Y ↦ ⟨hσ Y, ?_⟩⟩
  intro d l t ρ hm hn η hl hsz ht hρ
  exact horizontal_swap (hu hk hn hh hK l hl) hh hK hΔ hg (by positivity)
    (Real.exp_pos _).le hstr hsz (hσ Y) ht (by have := Y.upper; omega) hρ

end TNLean.PEPS.TorusSwap
