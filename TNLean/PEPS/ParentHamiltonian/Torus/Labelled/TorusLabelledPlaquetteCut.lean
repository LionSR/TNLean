/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.TorusSector.TorusBondClosureSeamMovement
public import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledPlaquetteParent

/-!
# Plaquette bond cuts of the labelled torus

The cut of a plaquette consists of all labelled bonds outside its four internal bonds. Every bond
is uncut at some plaquette, and a bond labelling that is a vertex coboundary on the uncut bonds of
a plaquette is flat there. These facts hold for all positive periods.

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807, Theorem 5.5,
`Papers/1001.3807/paper_v3.tex`, lines 1470–1514.
-/

@[expose] public section

noncomputable section
open TNLean.Network.DependentBondNetwork

namespace TNLean.PEPS

section PlaquetteCutGeometry

variable {width height : ℕ} [NeZero width] [NeZero height]
local notation "TV" => TorusVertex width height
local notation "TB" => TorusLabelledBond width height
local notation "tTail" => torusLabelledBondTail (width := width) (height := height)
local notation "tHead" => torusLabelledBondHead (width := width) (height := height)

/-- All labelled torus bonds outside the four internal bonds of plaquette `q`.
Source: SCP10, Theorems 5.5 and 5.7. -/
def torusLabelledPlaquetteCutBonds (q : TV) : Finset TB :=
  Finset.univ \ torusLabelledPlaquetteBonds q

@[simp]
theorem mem_torusLabelledPlaquetteCutBonds_iff (q : TV) (e : TB) :
    e ∈ torusLabelledPlaquetteCutBonds q ↔ e ∉ torusLabelledPlaquetteBonds q := by
  simp [torusLabelledPlaquetteCutBonds]

/-- Every labelled torus bond is uncut in the plaquette anchored at its base vertex. -/
theorem exists_not_mem_torusLabelledPlaquetteCutBonds (e : TB) :
    ∃ q : TV, e ∉ torusLabelledPlaquetteCutBonds q :=
  ⟨e.1, by rcases e with ⟨v, _ | _⟩ <;>
    simp [torusLabelledPlaquetteCutBonds, torusLabelledPlaquetteBonds]⟩

/-- If a bond-label assignment is a vertex coboundary on the four uncut bonds of plaquette `q`,
then it satisfies the native plaquette flatness relation at `q`, for all positive `width, height`.
Source: SCP10, Theorem 5.5, lines 1470–1514. -/
theorem torusLabelledPlaquette_flat_of_relative {G : Type*} [Group G]
    (p : TB → G) (r : TV → G) (q : TV)
    (hp : ∀ e, e ∉ torusLabelledPlaquetteCutBonds q →
      p e = r (tHead e) * (r (tTail e))⁻¹) :
    (torusLabelledBondPair p).2 (q.1 + 1, q.2) * (torusLabelledBondPair p).1 (q.1, q.2 + 1) =
      (torusLabelledBondPair p).1 q * (torusLabelledBondPair p).2 q := by
  change p ((q.1 + 1, q.2), true) * p ((q.1, q.2 + 1), false) = p (q, false) * p (q, true)
  rw [hp ((q.1 + 1, q.2), true) (by simp [torusLabelledPlaquetteBonds]),
    hp ((q.1, q.2 + 1), false) (by simp [torusLabelledPlaquetteBonds]),
    hp (q, false) (by simp [torusLabelledPlaquetteBonds]),
    hp (q, true) (by simp [torusLabelledPlaquetteBonds])]
  simp only [torusLabelledBondHead, torusLabelledBondTail, Bool.false_eq_true, ↓reduceIte,
    mul_assoc, inv_mul_cancel_left]

end PlaquetteCutGeometry

end TNLean.PEPS
