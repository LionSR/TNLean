/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.SlabTiling
public import TNLean.MPS.AreaLaw.FilteredWires.WireLaw

/-!
# Surface law from physical supports and a partition of the heights

Only the spin dimension and full input gap, the maximum gate size, the
number of gates meeting a site, and the crossing budget are uniform
parameters. In particular no transfer, expansion or neighbourhood data
are required from the circuit.
-/

@[expose] public section

noncomputable section

open Finset Matrix Real ManyBody
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace TNLean.MPS.AreaLaw.FilteredWires

open Gate

/-- A prism over at most `R²` columns, a physical ordered gate list and
a uniform bound on the total size of the crossing supports. The partition
into horizontal slabs may depend on the chosen sweep length. -/
theorem exists_slab_law {q s : ℕ} (hq : 2 ≤ q) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hs : 1 ≤ s) (d k : ℕ) :
    ∃ (t : ℕ) (ε K : ℝ), 0 < ε ∧
    ∀ {W C : Type*} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C] {L R : ℕ}
      (a : SlabArray W C L q t s d g) (D : Finset (W × Fin L)),
      (∀ j (i : Fin L), (j, i) ∈ D ↔ j ∈ a.footprint ∧ a.o.b ≤ i.val ∧ i.val < a.o.d) →
      a.footprint.card ≤ R ^ 2 →
      (a.l.map (charge D)).sum ≤ k * R ^ 2 →
      (∀ h ∈ a.l, ‖h.matrix - 1‖ ≤ ε) →
      let A := normalized (filtered (circuit D a.l) (regroup (wires q D) a.Ω))
      renyiEntropy (A * Aᴴ) (posSemidef_self_mul_conjTranspose A).isHermitian (1 / 2) ≤
        K * R ^ 2 := by
  let F (t : ℕ) := s * 3 * (2 * (t + 1) * (2 * d) * (q ^ s * q ^ s))
  obtain ⟨t, ε, K, hε, hb⟩ := exists_wire_law hq hg hg1 (s * 3) k F
  refine ⟨t, ε, K, hε, ?_⟩
  intro W C _ _ _ _ L R a D hD hm hc hw
  refine hb (V := a.Index) (W := W) (w := a.wire) (a := Event.coeff a.gates (budget (s * 3)))
    (N := a.o.adjacent a.gates) (B := a.centres.biUnion (a.o.adjacent a.gates))
    (L := L) (R := R) (Z := a.centres) D a.l a.presentation (a.tiling D) ?_ a.local_cells
    (a.o.private_le a.sparse.doubled hs) (a.o.gate_le a.sparse.doubled hs (by omega))
    hw ?_ (a.card_centres.trans (Nat.mul_le_mul_left _ hm)) Subset.rfl hc
  · intro j i
    change (j, i) ∈ D ↔ decide (j ∈ a.footprint) = true ∧ a.o.b ≤ i.val ∧ i.val < a.o.d
    rw [decide_eq_true_eq, hD]
  · have he : (univ.filter fun j ↦ (a.wire j).marked) = a.footprint := by
      ext j
      simp [SlabArray.wire]
    rwa [he]

end TNLean.MPS.AreaLaw.FilteredWires

end
