/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusConstraints.Transfer

/-!
# Scheduling the probes

Only anchors within twice the support radius can interfere.
This gives a quadratic degree and a linear range in any distance
coordinate, also when the system has spectator registers.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusConstraints

open Approximation.Periodic Approximation.Projection TorusInformation

variable {k q d m n : ℕ} [NeZero m] [NeZero n]

variable {h : Density (Point k) q} {J Δ ε e : ℝ}

variable {hs : k ≤ n} {Ω : Ket (Site n) q}

open SpectralFilter
open scoped MatrixOrder ComplexOrder

open Function TorusSeams TorusCover TorusSweep

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {g : TorusVertex m n ↪ W} {z : Ket W q} {b t : ℕ}
  {hk : 0 < k} {hn : side k d ≤ n} {hm : side k d ≤ m} {μ η : ℝ}

/-- Twice the support radius of a local test. -/
def width (k d : ℕ) := 2 * (d + k)

/-- The number of anchors in a box of radius `width k d`. -/
def degree (k d : ℕ) := (2 * width k d + 1) ^ 2

theorem read_nonneg (x : TorusVertex m n) : 0 ≤ readTest g hm hn h Δ J e x :=
  nonneg_iff_posSemidef.mpr
    (posSemidef_placeAlong _ (nonneg_iff_posSemidef.mp (torusTest_nonneg _ _ _)))

theorem read_le_one (hΔ : 0 < Δ) (hh : h.IsHermitian) (hJ : ‖h‖ ≤ J)
    (he : |e| ≤ J) (x : TorusVertex m n) : readTest g hm hn h Δ J e x ≤ 1 := by
  simpa only [readTest, placeAlong_one] using
    placeAlong_le_placeAlong (X := Qudits _ q) g (torusTest_le_one hm hn hΔ hh hJ he x)

theorem read_support (x : TorusVertex m n) :
    readTest g hm hn h Δ J e x ∈
      supportedOperators (Qudits _ q) ((torusBox id x (d + k)).map g) :=
  placeAlong_mem_supportedOperators_map g (torusTest_support hm hn x)

theorem read_commute {x y : TorusVertex m n} (hxy : width k d < boxGap x y) :
    Commute (actions (readTest g hm hn h Δ J e) x) (actions (readTest g hm hn h Δ J e) y) := by
  have hd : Disjoint (torusBox id x (d + k)) (torusBox id y (d + k)) := by
    rw [Finset.disjoint_left]
    intro u hu hv
    have hx : x ∈ torusBox id u (d + k) := by
      rw [← boxGap_le_iff, boxGap_comm, boxGap_le_iff]
      exact hu
    apply hxy.not_ge
    rw [boxGap_le_iff, width, two_mul]
    exact torusBox_subset_torusBox hv hx
  have hc := commute_of_mem_supportedOperators_of_disjoint
    (read_support (g := g) (hm := hm) (hn := hn) (h := h) (Δ := Δ) (J := J) (e := e) x)
    (read_support (g := g) (hm := hm) (hn := hn) (h := h) (Δ := Δ) (J := J) (e := e) y)
    ((Finset.disjoint_map g).mpr hd)
  exact hc.map (toEuclideanCLM (𝕜 := ℂ))

theorem read_degree : Degree (actions (readTest g hm hn h Δ J e)) (degree k d) := by
  intro x
  refine ⟨torusBox id x (width k d), card_torusBox_le Function.injective_id _ _, ?_⟩
  intro y _ hy
  apply read_commute
  rw [boxGap_comm, ← not_le, boxGap_le_iff]
  exact hy

/-- Coordinates such as distance from a seam cannot increase faster
than the sup metric on the physical sites. -/
def Slow (f : TorusVertex m n → ℕ) : Prop :=
  ∀ x y, f x ≤ f y + boxGap x y

theorem read_range {f : TorusVertex m n → ℕ} (hf : Slow f) :
    RangeBound (actions (readTest g hm hn h Δ J e)) f (width k d) := by
  intro x y hxy
  exact read_commute (by have := hf x y; omega)

end TNLean.PEPS.TorusConstraints
