/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.ChargeTwist
public import TNLean.Algebra.ChargeJunction
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# From finite interval commutators to projective characters

Use a rank plateau of the open MPO rectangle, a marked interval shift
and the marked right endpoints of pairwise fusion. Test the projective
character equation by commuting the interval shift past each endpoint.
At a calibrated junction these finite matrix tests select precisely one
bulk class per passing row. See the finite shift notes for TNLean #11725.
-/

@[expose] public section

open Module ChargeSpectrum

namespace MPOTensor.Rectangle

variable {d D r t : ℕ} {M : MPOTensor d D}

/-- The endpoint product with the shift is nonzero for at least one of the
tested lengths. Without this test a vanishing insertion hides every phase. -/
def DetectsPhase (M : MPOTensor d D) (r : ℕ) (P Y : Dual ℂ (imageAlgebra M)) : Prop :=
  ∃ i, i < r ∧ readout (mark M) i Y * readout (mark M) i P ≠ 0

/-- A single scalar commutation equation on a positive interval of length `i+1`. -/
def ReadsPhase (M : MPOTensor d D) (P Y : Dual ℂ (imageAlgebra M)) (z : ℂ) (i : ℕ) : Prop :=
  readout (mark M) i P * readout (mark M) i Y =
    z • (readout (mark M) i Y * readout (mark M) i P)

/-- Scalar commutation at the cut is equivalent to its short matrix tests. -/
theorem readsPhase_iff_short (h : rank M r t = rank M (r + 1) (t + 1))
    (P Y : Dual ℂ (imageAlgebra M)) (z : ℂ) :
    (∀ i, ReadsPhase M P Y z i) ↔ ∀ i, i < r → ReadsPhase M P Y z i := by
  obtain ⟨δ, hδ, _⟩ := existsUnique_stackCoproduct M
  refine ⟨fun H i _ ↦ H i, fun H i ↦ ?_⟩
  have lin (j : ℕ) : readout (mark M) j (z • stack δ Y P) =
      z • (readout (mark M) j Y * readout (mark M) j P) := by
    rw [← hδ.readout_stack]
    rfl
  have hstack := (hδ.stack_eq_iff_of_rank_eq_succ h P Y (z • stack δ Y P)).mpr
    (fun j hj ↦ by rw [lin]; exact H j hj)
  unfold ReadsPhase
  rw [← hδ.readout_stack, hstack, lin]

variable {L : Type*} [AddCommGroup L] {n : ℕ} [NeZero n]

/-- At a calibrated flux, a proposed projective character passes the matrix
tests exactly when it labels a unique charge class modulo the squared level.
`P` reads the patch at flux `a`. The endpoint `Y b d'` comes from fusing
the two labels `b,d'`. Both are chosen in the simultaneous open image. -/
theorem readsJunction_iff_unique_bulk [Module.Free ℤ L]
    (σ : FluxSection n L) (c : LinearMap.BilinMap ℤ L ℤ)
    [c.toQuadraticMap.polarBilin.IsPerfPair]
    (a : Residues n L) (P : Dual ℂ (imageAlgebra M))
    (Y : Residues n L → Residues n L → Dual ℂ (imageAlgebra M))
    (visible : ∀ b e, DetectsPhase M r P (Y b e))
    (cal : ∀ b e i, i < r →
      ReadsPhase M P (Y b e) (ZMod.stdAddChar (σ.associator c a b e)) i)
    (χ : Residues n L → ZMod (n * n)) :
    (∀ b e i, i < r → ReadsPhase M P (Y b e)
        (ZMod.stdAddChar (χ b + χ e - χ (b + e))) i) ↔
      ∃! z : Residues (n * n) L, ∃ x, residue (n * n) x = z ∧
        residue n x = a ∧ σ.character c x = χ := by
  constructor
  · intro he
    apply σ.existsUnique_bulk c (NeZero.ne n) a χ
    intro b e
    obtain ⟨i, hi, hne⟩ := visible b e
    have hphase := (he b e i hi).symm.trans (cal b e i hi)
    have hz := ZMod.injective_stdAddChar (smul_left_injective ℂ hne hphase)
    exact (sub_eq_iff_eq_add.mp hz).trans (add_comm _ _)
  · rintro ⟨_, ⟨x, _, rfl, rfl⟩, _⟩ b e i hi
    rw [σ.isProjective_character c x b e, add_sub_cancel_left]
    exact cal b e i hi

end MPOTensor.Rectangle
