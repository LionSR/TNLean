/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSwap.Alternative
public import TNLean.PEPS.Approximation.TorusSwap.Join
public import TNLean.PEPS.Approximation.TorusSwap.Rectangle

/-!
# Horizontal alternative for the rectangle from a gapped square

Both conclusions keep the chosen rectangle fixed. The first
concerns its physical spins alone. The second remembers the actual
circuit and the slot on which the residual is orthogonal.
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

/-- Full trace-norm invariance of the doubled retained region. -/
def StrongSwap (Y : Rows n h) (u : Ket (TorusVertex m n) q) (r : ℕ) (β : ℝ) : Prop :=
  let p := copies (Fin 2) u
  let F := rotate q 2 (rows m Y)
  let J := across (Fin 2) (away m Y r)
  traceNorm (regionState (X := Qudits (Fin 2 × TorusVertex m n) q) p J -
    regionState (X := Qudits (Fin 2 × TorusVertex m n) q) (toEuclideanLin F p) J) ≤ β

/-- The obstruction comes with a preparation and a physical label,
so one can run an independent spectral test on the labelled copy. -/
def Visible (σ : Cells m h I) (Y : Rows n h) (D : ℝ) (u : Ket (TorusVertex m n) q)
    (H : TorusVertex m n → Density (TorusVertex m n) q) (β γ : ℝ) : Prop :=
  let l := TorusPreparation.both σ Y
  ∃ G z, Prepared u (inside σ Y) (outside σ Y) l D G z ∧
    ∃ j : Fin 2, ∃ w, Residual (slotTests (labels σ Y) H j)
      (slotProjection (labels σ Y) u j)
      (toEuclideanLin (dressed 2 l G) (copies (Fin 2) z)) w β γ

theorem horizontal_swap (ha : Accurate hk hn K Δ ε) (hh : K.IsHermitian) (hJ : ‖K‖ ≤ J)
    (hΔ : 0 < Δ) (hg : Ground hs K Δ Ω) (hε : 0 ≤ ε) (hμ : 0 ≤ μ)
    (hz : Strips n m b (Embedding.refl _) Ω u μ) (hsz : side k d + 8 * b ≤ min m n)
    (hj : Joins σ Y D u) (ht : 0 < t) (hl : Y.len < n) {ρ : ℝ} (hρ : 0 < ρ) :
    let η := allowance m n Δ J ε μ
    StrongSwap Y u (margin h k d t) (swapError t η ρ (Real.exp (-2 * D))) ∨
      Visible σ Y D u (torusTest hm hn K Δ J (density hs K Ω))
        (residualEnergy (degree k d) t η ρ) (visibility t η ρ) := by
  intro η
  obtain ⟨G, z, hp, hx⟩ := exchange_of_join hj
  obtain ⟨L, R, he⟩ := horizontal_tests (hm := hm) ha hh hJ hΔ hg hε hμ hz hsz ht hl
  exact (he.swap_or_residual hx hρ).imp_right fun h ↦ ⟨G, z, hp, h⟩

end TNLean.PEPS.TorusSwap
