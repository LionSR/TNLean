/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Colors
public import TNLean.PEPS.Approximation.Empirical.Tomography

/-!
# Partition of a spatial sum into projector layers

The unused sites contribute the zero projector. Every placement
appears once in the sum, including placements next to the boundary.
-/

@[expose] public section

open ManyBody Matrix

namespace TNLean.PEPS.Approximation.Empirical

variable {V W A C : Type} {R q : ℕ} {G : SimpleGraph V} {w : A → W ↪ V}

namespace Coloring

variable [Fintype W] [DecidableEq W] (F : Coloring G w C R) (c : C)
  (P : Matrix (W → Fin q) (W → Fin q) ℂ)

/-- Place the test on each active path and put zero on the fillers. -/
noncomputable def blocks : Blocks (F.paths c) q
  | .inl a => placeAlong (X := Qudits (Fin R) q) (F.read a.val) P
  | .inr _ => 0

theorem orthogonal (hp : IsStarProjection P) (i : F.Active c ⊕ F.Idle c) :
    IsStarProjection (F.blocks c P i) := by
  cases i with
  | inl a =>
    change IsStarProjection (placeAlong (X := Qudits (Fin R) q) (F.read a.val) P)
    refine ⟨?_, (isHermitian_placeAlong _ hp.isSelfAdjoint.isHermitian).isSelfAdjoint⟩
    unfold IsIdempotentElem
    rw [← placeAlong_mul, hp.isIdempotentElem.eq]
  | inr _ => exact ⟨zero_mul _, star_zero _⟩

variable [Fintype V] [LinearOrder V] [Fintype A] [DecidableEq C]

/-- The physical layer in one color. -/
noncomputable def layer (hp : IsStarProjection P) : Layer G q R where
  K := F.Active c ⊕ F.Idle c
  finite := inferInstance
  paths := F.paths c
  size := F.size_le c
  proj := F.blocks c P
  orthogonal := F.orthogonal c P hp

theorem layer_sum (hp : IsStarProjection P) :
    (F.layer c P hp).data.hamiltonian =
      ∑ a : F.Active c, placeAlong (X := Qudits V q) (w a.val) P := by
  change (∑ k : F.Active c ⊕ F.Idle c, term (F.paths c) (F.blocks c P) k) = _
  rw [Fintype.sum_sum_type]
  have hid (v : F.Idle c) : term (F.paths c) (F.blocks c P) (Sum.inr v) = 0 :=
    placeAlong_zero (X := Qudits V q) (block (F.paths c) (Sum.inr v))
  simp only [hid, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change placeAlong (X := Qudits V q) (F.route a.val)
    (placeAlong (X := Qudits (Fin R) q) (F.read a.val) P) = _
  rw [placeAlong_placeAlong, F.placed]

variable [Fintype C]

theorem sum_layers (hp : IsStarProjection P) :
    ∑ c, (F.layer c P hp).data.hamiltonian =
      ∑ a, placeAlong (X := Qudits V q) (w a) P := by
  simp only [layer_sum]
  rw [← Fintype.sum_sigma', ← Equiv.sum_comp (Equiv.sigmaFiberEquiv F.color)]
  rfl

end Coloring

end TNLean.PEPS.Approximation.Empirical
