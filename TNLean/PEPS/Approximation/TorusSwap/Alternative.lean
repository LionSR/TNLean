/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSwap.Pair
public import TNLean.PEPS.Approximation.Cover.MarginalComparison

/-!
# A strong swap or a visible residual

A positive overlap and low physical test energies suffice for
a dichotomy on the original two copies. The first conclusion
uses the full trace norm. The second concerns just one slot.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSwap

open Approximation.Periodic (Ket Density)
open TorusPreparation TorusExtension TorusCover TorusSeams
open Function ManyBody.GlobalMarkov

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {q : ℕ} {u : Ket V q} {z : Ket W q} {f : V ↪ W} {A B C S T : Finset V}

variable {X : Density (Fin 2 × W) q} {Y U : Finset V}

open TorusSweep
open scoped MatrixOrder ComplexOrder

variable {ι : Type} {H : ι → Density V q} {L R : Finset ι}
  {η ρ α : ℝ} {d t : ℕ} {D : Finset V}

variable [Fintype ι]

theorem SpinTests.agrees (h : SpinTests H L R Y D U d t η u)
    (hx : Exchange f Y D u z X α) (hρ : 0 < ρ)
    (hn : ¬ Witness (slotTests f H 0) (slotTests f H 1) (slotProjection f u 0)
      (slotProjection f u 1) (toEuclideanLin X (copies (Fin 2) z)) d t η ρ) :
    AgreesOn (X := Qudits (Fin 2 × V) q) (across (Fin 2) U) (copies (Fin 2) u)
      (toEuclideanLin (rotate q 2 Y) (copies (Fin 2) u)) (swapError t η ρ α) := by
  let x := copies (Fin 2) z
  let W' := toEuclideanCLM (𝕜 := ℂ) X
  have hs : IsSelfAdjoint W' := (show IsSelfAdjoint X from hx.self).map (toEuclideanCLM (𝕜 := ℂ))
  have hi : W' * W' = 1 := by
    have he : Xᴴ * X = 1 := hx.unitary.1
    rw [hx.self] at he
    rw [← map_mul, he, map_one]
  have hz : α ≤ ‖⟪x, W' x⟫_ℂ‖ := by
    rw [← RCLike.norm_conj (K := ℂ), inner_conj_symm]
    exact hx.overlap.trans (Complex.re_le_norm _)
  have hf := hx.flat.mono (Finset.map_subset_map.mpr h.retained)
  apply hf.agrees hx.self hx.norm hx.fixed
  intro M hM hm
  have ht : Mᴴ ∈ supportedOperators (Qudits (Fin 2 × W) q)
      (across (Fin 2) (U.map f)) := star_mem hM
  have hO := h.insertion hx hM hm
  have ho : ‖rotate q 2 (Y.map f) * Mᴴ * (rotate q 2 (Y.map f))ᴴ‖ ≤ 1 := by
    rw [rotate, norm_sitePermOp_mul_mul_conjTranspose]
    exact (norm_star M).le.trans hm
  have hO' := h.insertion hx (rotate_support (Y.map f) ht) ho
  rw [← hf Mᴴ ht, hx.self, map_mul, map_mul, ← star_eq_conjTranspose, map_star] at hO'
  have hp : TestPair (slotTests f H 0) (slotTests f H 1) (slotProjection f u 0)
      (slotProjection f u 1) L R d t η x (W' x) := h.pair hx
  have ha := hp.reflect (W := W') hs hi hx.positive hz hρ hO hO' hn
  exact ha

/-- **Two-copy alternative.** The residual is orthogonal to the
original physical ket on one slot, for every spectator state.
Its overlap is measured against the actual dressed swap. -/
theorem SpinTests.swap_or_residual (h : SpinTests H L R Y D U d t η u)
    (hx : Exchange f Y D u z X α) (hρ : 0 < ρ) :
    let p := copies (Fin 2) u
    let v := toEuclideanLin X (copies (Fin 2) z)
    let J := across (Fin 2) U
    traceNorm (regionState (X := Qudits (Fin 2 × V) q) p J -
      regionState (X := Qudits (Fin 2 × V) q) (toEuclideanLin (rotate q 2 Y) p) J) ≤
        swapError t η ρ α ∨
      ∃ j : Fin 2, ∃ w, Residual (slotTests f H j) (slotProjection f u j) v w
        (residualEnergy d t η ρ) (visibility t η ρ) := by
  intro p v J
  by_cases hn : Witness (slotTests f H 0) (slotTests f H 1) (slotProjection f u 0)
      (slotProjection f u 1) v d t η ρ
  · exact Or.inr (hn.elim (fun h₀ ↦ ⟨0, h₀⟩) (fun h₁ ↦ ⟨1, h₁⟩))
  exact Or.inl (h.agrees hx hρ hn).trace_norm

end TNLean.PEPS.TorusSwap
