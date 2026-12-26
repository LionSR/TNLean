/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.OpenWeights
import TNLean.MPS.MPDO.CommutingForm.ExteriorClosure

/-!
# The reference products are fixed virtual closures of the input tensor

Remove the two exterior weights, then contract the two exterior sites
to restore the missing bond. The resulting functional is the same at
every length, so it is a single virtual insertion. This permits joint
recovery from one site, even though the proof with two endpoints held
fixed directly gives joint recovery only from three.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Step 3.
-/

@[expose] public section

open Matrix

namespace MPOTensor

variable {d D : ℕ} {M : MPOTensor d D}

local notation "Pair" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

/-- Whenever one fixed operation removes the two exterior weights from
the open marginal, the entire ring of commuting bonds is obtained by
a single insertion into the original tensor at all lengths at least two. -/
theorem IsRFPViaTS.exists_reference_insertion (h : IsRFPViaTS M)
    (B : CommutingBond d) (Y : Pair)
    (he : ∀ n : ℕ, onEndpoints n (LinearMap.mulRight ℂ Y) (M.openMarginal (n + 2)) =
      B.openProduct n) :
    ∃ X, ∀ n : ℕ, physCloseN M (n + 2) X = B.product (by omega : 2 ≤ n + 2) := by
  obtain ⟨U, hu⟩ := B.exists_exterior_contraction
  let E := (mpo M 1).trace⁻¹ • physTraceTransfer M
  refine ⟨∑ p, ∑ q, U p q • ∑ t, Y t (q.2, p.2) •
    (M (p.1, t.2) * E * M (q.1, t.1)), ?_⟩
  intro n
  ext u v
  rw [hu]
  have hw (m : ℕ) : M.openMarginal m = physCloseN M m E := by
    rw [h.openMarginal_eq, map_smul]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← he,
    onEndpoints_apply, LinearMap.mulRight_apply, Matrix.mul_apply, Matrix.of_apply, hw,
    physCloseN_cons_snoc_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

end MPOTensor
