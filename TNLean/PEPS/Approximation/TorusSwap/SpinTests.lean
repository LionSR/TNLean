/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSwap.Placement
public import TNLean.PEPS.Approximation.TorusSwap.Routing
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# One set of tests on the original spins

The left tests stay away from the observed region. The right
tests avoid both seams and each stays on one side of the swap.
No condition is placed on the energy of the dressed vector at the seams.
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

/-- Data on one physical system before any replicas or registers are added.
The flat region `D` can be larger than the retained region `U`. -/
structure SpinTests (H : ι → Density V q) (L R : Finset ι) (Y D U : Finset V)
    (d t : ℕ) (η : ℝ) (u : Ket V q) : Prop where
  nonneg : ∀ i, 0 ≤ H i
  le_one : ∀ i, H i ≤ 1
  degree : Degree (actions H) d
  rounds : 0 < t
  separation : ∃ (s : ι → ℕ) (g b : ℕ), RangeBound (actions H) s g ∧
    Bands s b (2 * t * (d + 1) * g) L R
  allowance : 0 ≤ η
  energy : budget (actions H) Finset.univ u ≤ η
  retained : U ⊆ D
  left : ∀ i ∈ L, H i ∈ supportedOperators (Qudits V q) Uᶜ
  right : ∀ i ∈ R, ∃ B ⊆ D, H i ∈ supportedOperators (Qudits V q) B ∧
    (B ⊆ Y ∨ Disjoint B Y)

/-- A dressed swap on an extension. The ket `z` need only have
the given physical state as its marginal. -/
structure Exchange (f : V ↪ W) (Y D : Finset V) (u : Ket V q) (z : Ket W q)
    (X : Density (Fin 2 × W) q) (α : ℝ) : Prop where
  normalized : ‖u‖ = 1
  norm : ‖z‖ = 1
  fixed : toEuclideanLin (test f u) z = z
  unitary : X ∈ unitaryGroup (Fin 2 × W → Fin q) ℂ
  self : Xᴴ = X
  flat : FlatOn X (Y.map f) (D.map f)
  positive : 0 < α
  overlap : α ≤ (⟪toEuclideanLin X (copies (Fin 2) z), copies (Fin 2) z⟫_ℂ).re

theorem SpinTests.right_energy (h : SpinTests H L R Y D U d t η u)
    (hx : Exchange f Y D u z X α) (j : Fin 2) :
    let v := toEuclideanLin X (copies (Fin 2) z)
    budget (actions (read (f.trans (slot j)) H)) R v ≤ η := by
  intro v
  refine le_trans (b := budget (actions H) R u) ?_
    ((budget_mono (effects_of_matrices h.nonneg h.le_one) (Finset.subset_univ R) _).trans h.energy)
  rw [budget_eq_sum, budget_eq_sum]
  refine le_of_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
  obtain ⟨B, hb, hm, hy⟩ := h.right i hi
  exact congrArg Complex.re (hx.flat.routed hx.self hx.norm hx.fixed hm hy hb j)

theorem SpinTests.sector (h : SpinTests H L R Y D U d t η u)
    (hx : Exchange f Y D u z X α) (j : Fin 2) :
    let g := f.trans (slot j)
    SectorTests (actions (read g H)) (toEuclideanCLM (𝕜 := ℂ) (test g u)) L R d t η
      (toEuclideanLin X (copies (Fin 2) z)) := by
  intro g
  refine ⟨read_effects h.nonneg h.le_one g, read_degree h.degree g, h.rounds, ?_,
    (TorusConstraints.physical_projection g hx.normalized).map _,
    read_quiet g hx.normalized h.allowance h.energy, h.allowance, ?_, h.right_energy hx j⟩
  · obtain ⟨s, r, b, hr, hb⟩ := h.separation
    exact ⟨s, r, b, fun i j he ↦ read_commutes (hr i j he) g, hb⟩
  · have hi : Xᴴ * X = 1 := hx.unitary.1
    rw [norm_toEuclideanLin_of_conjTranspose_mul_self hi, copies_norm _ hx.norm]

end TNLean.PEPS.TorusSwap
