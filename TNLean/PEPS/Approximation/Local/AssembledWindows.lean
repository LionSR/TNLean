/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Local.TileProduct
public import TNLean.PEPS.Approximation.Local.TilePurification
public import QICLean.Analysis.Norm.SchattenNorm
import TNLean.PEPS.Approximation.Local.NestedMarginals

/-!
# Simultaneous window marginals of the assembled pure state

Fix the target and choose one purification for each tile, before choosing a test.
Multiply within a shift, add its physical record, and superpose uniformly over shifts.
The data partial trace of each good branch is exact on the test. The number of bad
shifts then gives the full trace-norm bound for the single assembled state.
-/

@[expose] public section

open ManyBody Matrix

namespace TNLean.PEPS.Approximation.ShiftedTiling

variable {L m w q : ℕ} [NeZero m]

/-- Fix a physically purified tile of the target, independently of the eventual test. -/
noncomputable def purifiedTile (hw : 1 ≤ w) (hm : 8 * w ≤ m) (hq : 2 ≤ q) (t : ZMod m)
    (k : AxisIndex L t × AxisIndex L t)
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) (hΩ : ‖Ω‖ = 1) :
    EuclideanSpace ℂ ((dataSites (by omega : w < m) t k.1 k.2 → Fin q) ×
      (register (by omega : w < m) t k.1 k.2 → Fin q)) :=
  (exists_purified_tile hw hm hq t k.1 k.2 Ω hΩ).choose

/-- The purified tiles are normalized. -/
@[simp] theorem norm_purifiedTile (hw : 1 ≤ w) (hm : 8 * w ≤ m) (hq : 2 ≤ q) (t : ZMod m)
    (k : AxisIndex L t × AxisIndex L t)
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) (hΩ : ‖Ω‖ = 1) :
    ‖purifiedTile hw hm hq t k Ω hΩ‖ = 1 :=
  (exists_purified_tile hw hm hq t k.1 k.2 Ω hΩ).choose_spec.1

/-- On the data of a single tile, the actual normalized branch has the target marginal on
every subset of a tested window. -/
theorem regionState_purified_branch (hL : 3 * m ≤ L) (hw : 1 ≤ w) (hm : 8 * w ≤ m)
    (hq : 2 ≤ q) (t : ZMod m) (i j : AxisIndex L t)
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) (hΩ : ‖Ω‖ = 1)
    (x y : ℕ) (R : Finset (SquareLatticeVertex L L)) (hR : R ⊆ window L w x y)
    (hB : R ⊆ dataSites (by omega : w < m) t i j) :
    regionState (markedState hq t (tileProduct hL (by omega : w < m) t
      (fun k ↦ purifiedTile hw hm hq t k Ω hΩ))) R = regionState Ω R := by
  let B := dataSites (by omega : w < m) t i j
  let S := R.subtype (· ∈ B)
  have hS : S ⊆ windowOn B w x y := by
    intro v hv
    have hc := (Finset.mem_filter.mp (hR (Finset.mem_subtype.mp hv))).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact_mod_cast hc⟩
  apply regionState_eq_of_data_marginal hB
  rw [regionState_tileProduct_data hL _ hq t _ (fun _ ↦ norm_purifiedTile ..) (i,j)]
  exact (exists_purified_tile hw hm hq t i j Ω hΩ).choose_spec.2 x y S hS

/-- Uniform coherent sum of the purified tile products on the original open square. -/
noncomputable def windowState (hL : 3 * m ≤ L) (hw : 1 ≤ w) (hm : 8 * w ≤ m) (hq : 2 ≤ q)
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) (hΩ : ‖Ω‖ = 1) :=
  ∑ t : ZMod m, (Real.sqrt m : ℂ)⁻¹ • markedState hq t (tileProduct hL (by omega : w < m) t
    (fun k ↦ purifiedTile hw hm hq t k Ω hΩ))

/-- The single coherent state built on the square has unit norm and simultaneously
approximates every tested marginal in full trace norm. -/
theorem windowState_marginals (hL : 3 * m ≤ L) (hw : 1 ≤ w) (hm : 8 * w ≤ m) (hq : 2 ≤ q)
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) (hΩ : ‖Ω‖ = 1) :
    ‖windowState hL hw hm hq Ω hΩ‖ = 1 ∧ ∀ x y R, R ⊆ window L w x y →
      traceNorm (regionState (windowState hL hw hm hq Ω hΩ) R - regionState Ω R)
        ≤ 6 * w / m := by
  apply markedSum_window_error hq hL (by omega : w < m)
  · intro t
    rw [norm_tileProduct]
    simp
  · exact hΩ
  · exact fun t i j x y R hR hB ↦ regionState_purified_branch hL hw hm hq t i j Ω hΩ x y R hR hB

end TNLean.PEPS.Approximation.ShiftedTiling
