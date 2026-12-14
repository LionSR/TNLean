/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Norm.BlockDiagonalNorm
import QICLean.Analysis.Norm.L2OpNormReindex
import TNLean.MPS.MPU.Circuit.ControlledTargetAngles

/-!
# Error in products and direct sums of controlled target operators

The norm of a block-diagonal difference is the maximum of the block
norms. Within each block, a telescoping sum compares two ordered
products of unitary factors. These are the norm comparisons in
Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace MPUCircuit

variable {T C : Type} [Fintype T] [Fintype C] [DecidableEq T] [DecidableEq C]

/-- The operator norm of the difference of two controlled target operators
is the maximum of the block errors over the control words. -/
theorem norm_targetByControlWord_sub (V W : (C → Bool) → Matrix (T → Bool) (T → Bool) ℂ) :
    ‖targetByControlWord V - targetByControlWord W‖ = ‖fun c ↦ V c - W c‖ := by
  let e := (Equiv.sumArrowEquivProdArrow T C Bool).symm
  let d := (Equiv.prodComm (T → Bool) (C → Bool)).trans
    (Equiv.sigmaEquivProd (C → Bool) (T → Bool)).symm
  let R := reindexAddEquiv ℂ e e
  change ‖R (blockDiagonal V) - R (blockDiagonal W)‖ = ‖V - W‖
  rw [← map_sub, ← blockDiagonal_sub, show R (blockDiagonal (V - W)) =
    reindex e e (blockDiagonal (V - W)) from rfl]
  rw [l2_opNorm_reindex_equiv, ← blockDiagonal'_submatrix_eq_blockDiagonal]
  change ‖reindex d.symm d.symm (blockDiagonal' (V - W))‖ = _
  rw [l2_opNorm_reindex_equiv, l2_opNorm_blockDiagonal']

/-- Replacing the factors of an ordered unitary product changes the product
by at most the sum of the factor errors. -/
theorem norm_unitary_list_prod_sub_le {n ι : Type*} [Fintype n] [DecidableEq n]
    (l : List ι) (V W : ι → Matrix n n ℂ)
    (hV : ∀ i ∈ l, V i ∈ unitaryGroup n ℂ) (hW : ∀ i ∈ l, W i ∈ unitaryGroup n ℂ) :
    ‖(l.map V).prod - (l.map W).prod‖ ≤ (l.map fun i ↦ ‖V i - W i‖).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    let P := (l.map V).prod
    let Q := (l.map W).prod
    have hQ : Q ∈ unitaryGroup n ℂ :=
      (unitaryGroup n ℂ).list_prod_mem (fun M hM ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hM
        exact hW j (List.mem_cons_of_mem _ hj))
    have he : V i * P - W i * Q = V i * (P - Q) + (V i - W i) * Q := by
      rw [mul_sub, sub_mul]
      abel
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    change ‖V i * P - W i * Q‖ ≤ _
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ (hV i List.mem_cons_self),
      CStarRing.norm_mul_mem_unitary _ hQ, add_comm]
    exact add_le_add le_rfl (ih (fun j hj ↦ hV j (List.mem_cons_of_mem _ hj))
      (fun j hj ↦ hW j (List.mem_cons_of_mem _ hj)))

end MPUCircuit
