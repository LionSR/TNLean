/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Local.RectanglePaths
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TNLean.PEPS.Approximation.Local.AssembledWindows
public import QICLean.Analysis.Norm.SchattenNorm
import TNLean.PEPS.Graph.Region.SquareLatticeConnectivity
import TNLean.PEPS.Approximation.Local.WindowParameters

/-!
# Local PEPS approximation on the original open square

Represent each marked product on its disjoint rectangle snakes, then take the coherent
sum on the connected physical lattice. On a small square use one exact snake for the
target. The same tensor works for every subset of every tested window.

This is a local-marginal approximation for arbitrary pure targets. The global
polynomial-PEPS theorem of OpenAI (2026) instead estimates the whole ground vector.
-/

@[expose] public section

open ManyBody Matrix

namespace TNLean.PEPS.Approximation.ShiftedTiling

variable {L m w q : ℕ}

/-- The coefficient of a marked state factors over its physical rectangles, including
the fixed sites. This identity applies to arbitrary data/register vectors on the tiles. -/
theorem exists_marked_tile_factors [NeZero m] (hL : 3 * m ≤ L) (hw : w < m) (hq : 2 ≤ q)
    (t : ZMod m) (u : (k : AxisIndex L t × AxisIndex L t) → EuclideanSpace ℂ
      ((dataSites hw t k.1 k.2 → Fin q) × (register hw t k.1 k.2 → Fin q))) :
    let C := rectangles hL t
    ∃ F : (k : AxisIndex L t × AxisIndex L t) → ({v // C.owner v = k} → Fin q) → ℂ,
      ∀ σ, (∏ k, F k (fun v ↦ σ v.val)) = markedState hq t (tileProduct hL hw t u) σ := by
  classical
  let C := rectangles hL t
  let I := AxisIndex L t × AxisIndex L t
  have owned {k : I} {v} (hv : v ∈ tile t k.1 k.2) : C.owner v = k :=
    Prod.ext_iff.mpr ((mem_tile_iff hL ..).mp hv)
  let F (k : I) (a : {v // C.owner v = k} → Fin q) : ℂ :=
    if ∀ v (hm : v ∉ unmarked L t) (hk : C.owner v = k), a ⟨v,hk⟩ = markerBasis hq t ⟨v,hm⟩ then
      u k (fun v ↦ a ⟨v.val, owned (Finset.mem_inter.mp (Finset.mem_sdiff.mp v.property).1).1⟩,
        fun v ↦ a ⟨v.val, owned (register_subset_tile hw t k.1 k.2 v.property)⟩)
    else 0
  refine ⟨F, ?_⟩
  intro σ
  let recd := (cutEquiv _ (unmarked L t) σ).2
  by_cases h : recd = markerBasis hq t
  · change _ = if recd = markerBasis hq t then
      ∏ k, u k (fun v ↦ σ v.val, fun v ↦ σ v.val) else 0
    rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro k _
    exact ite_eq_left fun v hv _ ↦ congrFun h ⟨v,hv⟩
  · change _ = if recd = markerBasis hq t then _ else 0
    rw [ite_eq_right h]
    obtain ⟨v,hv⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ (C.owner v.val))
    exact ite_eq_right (fun ha ↦ hv (ha v.val v.property rfl))

/-- The physically marked product of arbitrary tile vectors is exactly a native PEPS on
the open square, with every bond at most `q^⌊9m²/2⌋`. -/
theorem exists_marked_tile_tensor [NeZero m] (hL : 3 * m ≤ L) (hw : w < m) (hq : 2 ≤ q)
    (t : ZMod m) (u : (k : AxisIndex L t × AxisIndex L t) → EuclideanSpace ℂ
      ((dataSites hw t k.1 k.2 → Fin q) × (register hw t k.1 k.2 → Fin q))) :
    ∃ A : Tensor (squareLatticeGraph L L) q,
      (∀ e, 0 < A.bondDim e ∧ A.bondDim e ≤ q ^ (9 * m ^ 2 / 2)) ∧
      pepsVector A = markedState hq t (tileProduct hL hw t u) := by
  classical
  let C := rectangles hL t
  let I := AxisIndex L t × AxisIndex L t
  have bound (k : I) : C.width k * C.height k ≤ 9 * m ^ 2 := by
    exact (Nat.mul_le_mul (side_bounds t k.1).2 (side_bounds t k.2).2).trans_eq (by ring)
  obtain ⟨F, hF⟩ := exists_marked_tile_factors hL hw hq t u
  obtain ⟨A, hA, he⟩ := C.exists_tensor (N := 9 * m ^ 2) (by omega : 1 ≤ q) bound F
  refine ⟨A, hA, ?_⟩
  apply PiLp.ext
  intro σ
  exact (he σ).trans (hF σ)

/-- Coherently superpose arbitrary physically marked tile products, with one summand
in each edge's virtual space per shift. -/
theorem exists_markedSum_tensor [NeZero m] (hL : 3 * m ≤ L) (hw : w < m) (hq : 2 ≤ q)
    (u : (t : ZMod m) → (i : AxisIndex L t × AxisIndex L t) → EuclideanSpace ℂ
      ((dataSites hw t i.1 i.2 → Fin q) × (register hw t i.1 i.2 → Fin q))) :
    ∃ A : Tensor (squareLatticeGraph L L) q,
      (∀ e, 0 < A.bondDim e ∧ A.bondDim e ≤ m * q ^ (9 * m ^ 2 / 2)) ∧
      pepsVector A = ∑ t, (Real.sqrt m : ℂ)⁻¹ • markedState hq t (tileProduct hL hw t (u t)) := by
  classical
  choose A hb hA using fun t : ZMod m ↦ exists_marked_tile_tensor hL hw hq t (u t)
  let c (_ : ZMod m) : ℂ := (Real.sqrt m : ℂ)⁻¹
  have hpos : 0 < L := by omega
  let root : SquareLatticeVertex L L := (⟨0,hpos⟩, ⟨0,hpos⟩)
  refine ⟨Tensor.coherentSum A c root, fun e ↦ ⟨?_, ?_⟩, ?_⟩
  · exact Finset.sum_pos (fun t _ ↦ (hb t e).1) Finset.univ_nonempty
  · calc
      _ ≤ ∑ _t : ZMod m, q ^ (9 * m ^ 2 / 2) := Finset.sum_le_sum fun t _ ↦ (hb t e).2
      _ = _ := by simp [ZMod.card]
  · apply PiLp.ext
    intro σ
    change stateCoeff _ σ = (∑ t, c t • markedState hq t (tileProduct hL hw t (u t))).ofLp σ
    rw [Tensor.stateCoeff_coherentSum (squareLatticeGraph_connected hpos hpos).preconnected,
      WithLp.ofLp_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro t _
    rw [← hA t, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rfl

/-- On a large square, realize the specific assembled vector with additive shift bonds. -/
theorem exists_windowState_tensor [NeZero m] (hL : 3 * m ≤ L) (hw : 1 ≤ w)
    (hm : 8 * w ≤ m) (hq : 2 ≤ q)
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) (hΩ : ‖Ω‖ = 1) :
    ∃ A : Tensor (squareLatticeGraph L L) q,
      (∀ e, 0 < A.bondDim e ∧ A.bondDim e ≤ m * q ^ (9 * m ^ 2 / 2)) ∧
      pepsVector A = windowState hL hw hm hq Ω hΩ := by
  exact exists_markedSum_tensor hL (by omega : w < m) hq
    (fun t i ↦ purifiedTile hw hm hq t i Ω hΩ)

/-- On a nonempty open square any vector has an exact snake PEPS, with bond bounded by
`q^⌊L²/2⌋`, including the one-site case. -/
theorem exists_exact_square_snake (hL : 0 < L) (hq : 1 ≤ q)
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) :
    ∃ A : Tensor (squareLatticeGraph L L) q,
      (∀ e, 0 < A.bondDim e ∧ A.bondDim e ≤ q ^ (L ^ 2 / 2)) ∧ pepsVector A = Ω := by
  let C := RectanglePartition.whole L hL
  let F (_k : Unit) (a : {v // C.owner v = ()} → Fin q) := Ω fun v ↦ a ⟨v,rfl⟩
  obtain ⟨A, hb, he⟩ := C.exists_tensor (N := L ^ 2) hq
    (fun _ ↦ by simp [C, RectanglePartition.whole, pow_two]) (fun k ↦ by cases k; exact F ())
  refine ⟨A, hb, ?_⟩
  apply PiLp.ext
  intro σ
  change stateCoeff A σ = Ω σ
  rw [he, Fintype.prod_unique]

/-- Simultaneous local-marginal approximation on a nonempty open square.
For each normalized pure target there is one normalized PEPS of the original local dimension
on the original open square. Its full trace-norm error is at most `ε` simultaneously on every
subset of every width-`w` square, and its maximum bond obeys the explicit logarithmic bound. -/
theorem exists_open_square_window_peps (hL : 1 ≤ L) (hq : 2 ≤ q) (hw : 1 ≤ w)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) (hΩ : ‖Ω‖ = 1) :
    ∃ (D : ℕ) (A : Tensor (squareLatticeGraph L L) q), 1 ≤ D ∧
      Real.logb q D ≤ 320 * (w : ℝ) ^ 2 / ε ^ 2 ∧ (∀ e, 0 < A.bondDim e ∧ A.bondDim e ≤ D) ∧
      ‖pepsVector A‖ = 1 ∧ ∀ x y R, R ⊆ window L w x y →
        traceNorm (regionState (pepsVector A) R - regionState Ω R) ≤ ε := by
  let m := windowScale w ε
  obtain ⟨hm, herr, _⟩ := windowScale_bounds hw hε hε₁
  change 8 * w ≤ m at hm
  have hmpos : 0 < m := by omega
  have : NeZero m := ⟨hmpos.ne'⟩
  let D := m * q ^ (9 * m ^ 2 / 2)
  have hD : 1 ≤ D := Nat.mul_pos hmpos (pow_pos (by omega) _)
  have hlog : Real.logb q D ≤ 320 * (w : ℝ) ^ 2 / ε ^ 2 := by
    simpa only [D, Nat.cast_mul, Nat.cast_pow] using logb_window_bond_budget hw hq hε hε₁
  by_cases hlarge : 3 * m ≤ L
  · obtain ⟨A, hb, he⟩ := exists_windowState_tensor hlarge hw hm hq Ω hΩ
    obtain ⟨hu, htests⟩ := windowState_marginals hlarge hw hm hq Ω hΩ
    exact ⟨D, A, hD, hlog, hb, he ▸ hu, fun x y R hR ↦ he ▸ (htests x y R hR).trans herr⟩
  · obtain ⟨A, hb, he⟩ := exists_exact_square_snake (by omega : 0 < L) (by omega : 1 ≤ q) Ω
    refine ⟨D, A, hD, hlog, fun e ↦ ⟨(hb e).1, (hb e).2.trans ?_⟩, he ▸ hΩ, ?_⟩
    · have hsize : L ^ 2 ≤ 9 * m ^ 2 := by
        have := Nat.mul_self_le_mul_self (by omega : L ≤ 3 * m)
        linarith
      exact (Nat.pow_le_pow_right (by omega) (Nat.div_le_div_right hsize)).trans
        (Nat.le_mul_of_pos_left _ hmpos)
    · intro x y R _
      rw [he, sub_self, traceNorm_zero]
      exact hε.le

/-- A tested region lies in some integer translate of a width-`w` square. The convention
includes the empty region and translates clipped by the physical boundary. -/
def IsWindowTest (w : ℕ) (R : Finset (SquareLatticeVertex L L)) : Prop :=
  ∃ x y : ℤ, ∀ v ∈ R, x ≤ v.1.val ∧ (v.1.val : ℤ) < x + w ∧
    y ≤ v.2.val ∧ (v.2.val : ℤ) < y + w

/-- The supremum version of the local window theorem. Fix the PEPS and its bond bound before
taking the supremum over all tested subsets, including disconnected subsets of a window. -/
theorem exists_open_square_window_peps_sup (hL : 1 ≤ L) (hq : 2 ≤ q) (hw : 1 ≤ w)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) (hΩ : ‖Ω‖ = 1) :
    ∃ (D : ℕ) (A : Tensor (squareLatticeGraph L L) q), 1 ≤ D ∧
      Real.logb q D ≤ 320 * (w : ℝ) ^ 2 / ε ^ 2 ∧ (∀ e, 0 < A.bondDim e ∧ A.bondDim e ≤ D) ∧
      ‖pepsVector A‖ = 1 ∧ sSup {d : ℝ | ∃ R, IsWindowTest w R ∧
        d = traceNorm (regionState (pepsVector A) R - regionState Ω R)} ≤ ε := by
  obtain ⟨D, A, hD, hlog, hb, hunit, hall⟩ := exists_open_square_window_peps hL hq hw hε hε₁ Ω hΩ
  refine ⟨D, A, hD, hlog, hb, hunit, csSup_le ?_ ?_⟩
  · exact ⟨_, ∅, ⟨0, 0, by simp⟩, rfl⟩
  · rintro _ ⟨R, ⟨x, y, h⟩, rfl⟩
    apply hall x.toNat y.toNat R
    intro v hv
    have := h v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

end TNLean.PEPS.Approximation.ShiftedTiling
