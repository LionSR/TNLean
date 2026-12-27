/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.PhysicalSweep
import QICLean.ManyBody.Sites.Twirl

/-!
# Where the two parts of a sweep act

Represent the physical prefix and suffix algebras on the full wire. The
square root of a bond check stays on that bond. In a clean interval of
length at least `t + 1`, the two pieces of the `t`-fold sweep can therefore
be passed through the exterior operators.
-/

@[expose] public section

noncomputable section

open ManyBody Matrix ContinuousLinearMap
open scoped MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.FilteredWires

/-- The state space of one wire. -/
abbrev WireSpace (L q : ℕ) := EuclideanSpace ℂ (Fin L → Fin q)

/-- Operators on the physical wire. -/
abbrev WireOp (L q : ℕ) := WireSpace L q →L[ℂ] WireSpace L q

variable {L q : ℕ} {S T : Finset (Fin L)} {A B : WireOp L q} {b c : ℕ}

/-- The algebra of operators with the indicated physical support. -/
def sites (q : ℕ) (S : Finset (Fin L)) : StarSubalgebra ℂ (WireOp L q) :=
  (supportedOperators (fun _ ↦ Fin q) S).comap
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)).symm.toStarAlgHom

theorem sites_mono (h : S ⊆ T) : sites q S ≤ sites q T :=
  fun _ ha ↦ supportedOperators_mono (X := fun _ ↦ Fin q) h ha

theorem sites_commute (hA : A ∈ sites q S) (hB : B ∈ sites q T) (h : Disjoint S T) :
    Commute A B := by
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
  have hc : Commute (e.symm A) (e.symm B) :=
    commute_of_mem_supportedOperators_of_disjoint (X := fun _ ↦ Fin q) hA hB h
  simpa only [StarAlgEquiv.apply_symm_apply] using hc.map e

/-- Sites strictly before position `b`. -/
def pre (L q b : ℕ) := sites q (interval L 0 b)

/-- Sites starting at position `b`. -/
def post (L q b : ℕ) := sites q (interval L b L)

theorem pre_mono (h : b ≤ c) : pre L q b ≤ pre L q c :=
  sites_mono fun _ hi ↦ mem_interval.mpr
    ⟨(mem_interval.mp hi).1, (mem_interval.mp hi).2.trans_le h⟩

theorem post_anti (h : b ≤ c) : post L q c ≤ post L q b :=
  sites_mono fun _ hi ↦ mem_interval.mpr
    ⟨h.trans (mem_interval.mp hi).1, (mem_interval.mp hi).2⟩

theorem pre_post (hA : A ∈ pre L q b) (hB : B ∈ post L q b) : Commute A B :=
  sites_commute hA hB (Finset.disjoint_left.mpr fun _ hi hj ↦
    (mem_interval.mp hi).2.not_ge (mem_interval.mp hj).1)

variable {Φ : BondInteraction L q} {Ω : WireSpace L q} {g : ℝ} {t : ℕ}

private theorem piece_sites (h : Chain g Ω (L - 1) (bondOps Φ)) {P : ℕ → Prop}
    (ha : Piece (bondOps Φ) (L - 1) P A)
    (hs : ∀ i < L - 1, P i → interval L i (i + 2) ⊆ S) : A ∈ sites q S := by
  induction ha with
  | one => exact one_mem _
  | mul _ _ ih ih' => exact mul_mem ih ih'
  | @bond i hi hp =>
    let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
    have hpos : 0 ≤ 1 - bondOps Φ i := sub_nonneg.mpr (h.le _ hi)
    have he : e.symm (CFC.sqrt (1 - bondOps Φ i)) = CFC.sqrt (1 - Φ.term ⟨i, hi⟩) := by
      symm
      refine CFC.sqrt_unique ?_ ?_
      · rw [← map_mul, CFC.sqrt_mul_sqrt_self _ hpos, map_sub, map_one, bondOps,
          dite_eq_left hi]
        rw [show Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q) = e from rfl,
          StarAlgEquiv.symm_apply_apply]
      · simpa only [map_zero] using OrderHomClass.mono e.symm
          (CFC.sqrt_nonneg (1 - bondOps Φ i))
    change e.symm _ ∈ supportedOperators (fun _ ↦ Fin q) S
    rw [he]
    exact sqrt_mem_supportedOperators (sub_mem (one_mem _)
      (supportedOperators_mono (hs _ hi hp) (Φ.mem ⟨i, hi⟩)))

/-- The two pieces are allowed to overlap inside the clean cell. The left
factor is supported *after* the beginning of the cell and the right factor
*before* its end. -/
structure Split (Ω : WireSpace L q) (b c : ℕ) (D : WireOp L q) : Prop where
  parts : ∃ X Y, D = X * Y ∧ X ∈ post L q b ∧ Y ∈ pre L q c ∧
    adjoint X Ω = Ω ∧ Y Ω = Ω ∧ ‖X‖ ≤ 1 ∧ ‖Y‖ ≤ 1

/-- A single ordered split gives both the clean insertion and the exterior
error estimates, also on the adjoint ray. -/
theorem Chain.split (h : Chain g Ω (L - 1) (bondOps Φ)) (hc : b + t + 1 ≤ c) :
    Split Ω b c (sqrtComplementProd (bondOps Φ) (L - 1) ^ t) := by
  obtain ⟨X, Y, he, hx, hy⟩ := sweep_split h.local_commute b t
  refine ⟨X, Y, he, piece_sites h hx ?_, piece_sites h hy ?_,
    hx.adj.fix h.nonneg h.le (fun i hi _ ↦ h.kill i hi),
    hy.fix h.nonneg h.le (fun i hi _ ↦ h.kill i hi),
    hx.norm_le h.nonneg h.le, hy.norm_le h.nonneg h.le⟩
  · intro i _ hi x hx
    exact mem_interval.mpr ⟨hi.trans (mem_interval.mp hx).1, x.isLt⟩
  · intro i _ hi x hx
    exact mem_interval.mpr ⟨Nat.zero_le _, (mem_interval.mp hx).2.trans_le (by omega)⟩

end TNLean.MPS.AreaLaw.FilteredWires

end
