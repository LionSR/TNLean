/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Circuit.Model.UnitaryRegion
public import TNLean.MPS.Symmetry.QuasiLocalFlow.SymmetricCircuit
import QICLean.Analysis.Isometry.UnitPhaseScalar

/-!
# Unitary circuits on a geometry as circuits of symmetric gates

A unitary circuit of depth `T` on a geometry of the ring whose cells have positive cost and diameter
at most `r`, all of whose gates and one-site unitaries commute with an on-site symmetry, is a
circuit of symmetric gates of range `T r` in the sense of `MPSTensor.IsSymmetricCircuit`. One-site
unitaries cost no depth and do not enlarge supports.

## Main results

* `MPSTensor.IsSymmetricCircuit.mul`: circuits in series; their ranges add.
* `MPSTensor.isSymmetricCircuit_op`: a unitary circuit with symmetric gates.

## References

* Chen, Gu and Wen, arXiv:1008.3745, for symmetric local unitary circuits.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open Matrix ManyBody QuantumCircuit

namespace MPSTensor

variable {d N : ℕ} {G : Type*} {u : G → Matrix (Fin d) (Fin d) ℂ} {r s : ℕ}

/-- Circuits of symmetric gates in series; their ranges add. -/
theorem IsSymmetricCircuit.mul {s' : ℕ} {M M' : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    (h : IsSymmetricCircuit u s M) (h' : IsSymmetricCircuit u s' M') :
    IsSymmetricCircuit u (s + s') (M * M') := by
  induction h with
  | one => simpa using h'
  | @layer r s M L hL _ ih =>
    rw [Matrix.mul_assoc, add_right_comm]
    exact .layer hL ih

theorem IsSymmetricGateList.isSymmetricCircuit
    {L : List (Finset (Fin N) × Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)}
    (h : IsSymmetricGateList u r L) : IsSymmetricCircuit u r (L.map Prod.snd).prod := by
  simpa using IsSymmetricCircuit.layer h .one

/-- A global phase is a circuit of range `0`. -/
theorem isSymmetricCircuit_smul_one {μ : ℂ} (hμ : ‖μ‖ = 1) :
    IsSymmetricCircuit u 0 (μ • (1 : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)) := by
  have h : IsSymmetricGateList (N := N) (d := d) u 0 [(∅, μ • 1)] := by
    refine ⟨List.pairwise_singleton _ _, by simp, ?_, ?_, ?_⟩
    · simpa using SMulMemClass.smul_mem μ (one_mem (supportedOperators (fun _ : Fin N ↦ Fin d) ∅))
    · simp only [List.mem_singleton, forall_eq, Matrix.mem_unitaryGroup_iff, star_smul, star_one,
        smul_mul_smul_comm, mul_one, Complex.mul_star_self_of_norm_eq_one hμ, one_smul]
    · simp only [List.mem_singleton, forall_eq]
      exact fun g ↦ (Commute.one_left _).smul_left μ
  simpa using h.isSymmetricCircuit

/-- One-site unitaries that commute with the symmetry are a circuit of range `0`. -/
theorem isSymmetricCircuit_piKronecker {m : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hm : ∀ v, m v ∈ unitaryGroup (Fin d) ℂ)
    (hu : ∀ v g, Commute (placeAt (X := fun _ : Fin N ↦ Fin d) v (m v))
      (piKronecker fun _ : Fin N ↦ u g)) :
    IsSymmetricCircuit u 0 (piKronecker m) := by
  have hprod : ∀ l : List (Fin N), l.Nodup →
      (l.map fun v ↦ placeAt (X := fun _ : Fin N ↦ Fin d) v (m v)).prod =
        piKronecker fun v ↦ if v ∈ l then m v else 1 := by
    intro l hl
    induction l with
    | nil => simp [piKronecker_one]
    | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
      rw [List.map_cons, List.prod_cons, ih hl, placeAt_eq_piKronecker, piKronecker_mul]
      congr 1
      funext v
      rcases eq_or_ne v a with rfl | hv
      · simp [ha]
      · simp [hv]
  have h : IsSymmetricGateList (N := N) (d := d) u 0 ((List.finRange N).map fun v ↦
      (({v} : Finset (Fin N)), placeAt (X := fun _ : Fin N ↦ Fin d) v (m v))) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (List.nodup_finRange N).imp fun h ↦ by simpa using h
    · simp only [List.mem_map]
      rintro _ ⟨v, -, rfl⟩ x hx y hy
      rw [Finset.mem_singleton] at hx hy
      subst hx hy
      simp
    · simp only [List.mem_map]
      rintro _ ⟨v, -, rfl⟩
      exact placeAt_mem_supportedOperators (X := fun _ : Fin N ↦ Fin d) v _
    · simp only [List.mem_map]
      rintro _ ⟨v, -, rfl⟩
      exact placeAt_mem_unitaryGroup (X := fun _ : Fin N ↦ Fin d) (hm v)
    · simp only [List.mem_map]
      rintro _ ⟨v, -, rfl⟩ g
      exact hu v g
  have h' := h.isSymmetricCircuit
  rw [List.map_map] at h'
  have e := hprod _ (List.nodup_finRange N)
  simp only [List.mem_finRange, ite_true] at e
  rw [← e]
  exact h'

variable {Γ : Geometry (Fin N)}

/-- A unitary layer whose gates and one-site unitaries commute with the symmetry is a circuit of
range its depth times the bound on the diameters of the cells. -/
theorem isSymmetricCircuit_kraus {L : Layer Γ KrausGate (fun _ : Fin N ↦ Fin d) fun _ ↦ Fin d}
    (hL : L.Forall KrausGate.ev KrausFamily.IsUnitary) (hcost : ∀ b, 0 < Γ.cost b)
    (hdiam : ∀ b, ∀ x ∈ Γ.cell b, ∀ y ∈ Γ.cell b, (SimpleGraph.cycleGraph N).edist x y ≤ r)
    (hsym : ∀ (β : L.Block) (j : L.BlockIndex β) (g : G),
      Commute (place (L.region β) (L.blockKraus KrausGate.ev β j))
        (piKronecker fun _ : Fin N ↦ u g)) (i : L.Index) :
    IsSymmetricCircuit u (L.depth * r) (L.kraus KrausGate.ev i) := by
  classical
  rw [Layer.kraus_eq_prod_place_mul_piKronecker KrausGate.ev L Finset.univ.toList
    (Finset.nodup_toList _) (fun c ↦ by simp) i]
  refine IsSymmetricCircuit.mul (s' := 0) ?_ (isSymmetricCircuit_piKronecker ?_ ?_)
  · have h : IsSymmetricGateList (N := N) (d := d) u (L.depth * r)
        ((Finset.univ : Finset L.cells).toList.map fun c : L.cells ↦
          (Γ.cell c, place (X := fun _ : Fin N ↦ Fin d) (Γ.cell c)
            (KrausGate.ev (L.gate c) (i.1 c)))) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.pairwise_map]
        exact (Finset.nodup_toList _).imp fun {c c'} h ↦
          L.pairwiseDisjoint c.property c'.property fun h' ↦ h (Subtype.ext h')
      · simp only [List.mem_map]
        rintro _ ⟨c, -, rfl⟩ x hx y hy
        have hdepth : L.depth = 1 := by
          exact ite_eq_left ⟨c.val, Finset.mem_filter.mpr ⟨c.property, hcost c⟩⟩
        rw [hdepth, one_mul]
        exact hdiam c x hx y hy
      · simp only [List.mem_map]
        rintro _ ⟨c, -, rfl⟩
        exact place_mem_supportedOperators _
      · simp only [List.mem_map]
        rintro _ ⟨c, -, rfl⟩
        exact place_mem_unitaryGroup ((hL.1 c).2 (i.1 c))
      · simp only [List.mem_map]
        rintro _ ⟨c, -, rfl⟩ g
        exact hsym (.inl c) (i.1 c) g
    have h' := h.isSymmetricCircuit
    rw [List.map_map] at h'
    exact h'
  · intro v
    by_cases hv : v ∉ L.cells.biUnion Γ.cell
    · rw [Layer.onsiteOp, dite_eq_left hv]
      exact (hL.2 ⟨v, hv⟩).2 _
    · rw [Layer.onsiteOp, dite_eq_right hv]
      exact one_mem _
  · intro v g
    by_cases hv : v ∉ L.cells.biUnion Γ.cell
    · rw [Layer.onsiteOp, dite_eq_left hv, ← place_siteEquiv_eq_placeAt]
      exact hsym (.inr ⟨v, hv⟩) (i.2 ⟨v, hv⟩) g
    · rw [Layer.onsiteOp, dite_eq_right hv, placeAt_one]
      exact Commute.one_left _

/-- **Unitary circuits with symmetric gates.** Let the cells of a geometry on the ring have positive
cost and diameter at most `r`. A unitary circuit on this geometry whose gates and one-site unitaries
commute with the product of `u g` over the ring, for every `g`, is a circuit of symmetric gates of
range its depth times `r`. -/
theorem isSymmetricCircuit_op (c : UnitaryCircuit Γ fun _ : Fin N ↦ Fin d)
    (hcost : ∀ b, 0 < Γ.cost b)
    (hdiam : ∀ b, ∀ x ∈ Γ.cell b, ∀ y ∈ Γ.cell b, (SimpleGraph.cycleGraph N).edist x y ≤ r)
    (hsym : ∀ L ∈ c.layers, ∀ (β : L.Block) (j : L.BlockIndex β) (g : G),
      Commute (place (L.region β) (L.blockKraus KrausGate.ev β j))
        (piKronecker fun _ : Fin N ↦ u g)) :
    IsSymmetricCircuit u (c.depth * r) c.op := by
  induction hn : c.layers generalizing c with
  | nil =>
    rw [UnitaryCircuit.op_eq_smul_one hn]
    exact (isSymmetricCircuit_smul_one c.norm_phase).mono (Nat.zero_le _)
  | cons L Ls ih =>
    have hL : L ∈ c.layers := by rw [hn]; exact List.mem_cons_self
    obtain ⟨i⟩ := (Layer.nonempty_unique_index_of_forall_isUnitary (c.isUnitary L hL)).map
      fun u ↦ u.default
    have htail : c.tail.layers = Ls := by simp [UnitaryCircuit.tail, hn]
    have hdepth : c.depth = c.tail.depth + L.depth := by
      rw [UnitaryCircuit.depth_eq_sum, UnitaryCircuit.depth_eq_sum, htail, hn, List.map_cons,
        List.sum_cons, add_comm]
    rw [UnitaryCircuit.op_eq_tail_op_mul hn i, hdepth, add_mul]
    exact (ih c.tail (fun L' hL' ↦ hsym L' (List.mem_of_mem_tail hL')) htail).mul
      (isSymmetricCircuit_kraus (c.isUnitary L hL) hcost hdiam (hsym L hL) i)

end MPSTensor
