/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionState
public import QICLean.ManyBody.Entropy.Typical.CompressedTypicalSiteCoordinates
public import QICLean.ManyBody.Replica.CompressedSite.CompressedTypicalLabelMass

/-!
# The typical state across a cut

The area-law proof cuts a pure state `Ω` along a region `X`, compresses its Schmidt spectrum to a
set `E` of eigenvalues, and works with replicas of the compressed state. This file names that
state, its entropy on the complement of `X`, and the lower bound on the mass which its replicas
give to the chosen permutation labels.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*, `07-comparators.tex`,
lines 332–381, revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

noncomputable section

open Matrix TensorPower PermutationRepresentation Filter
open scoped Kronecker ComplexOrder

namespace TNLean.PEPS.AreaLaw.Scan

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The state `Ω`, cut along `X` and compressed to the Schmidt eigenvalues in `E`, with the
compressed side of the cut written in the coordinates `Fin E.card`. -/
abbrev typicalCutState (Ω : EuclideanSpace ℂ (V → Fin q)) (X : Finset V)
    (E : Finset (ManyBody.RegionConfig (fun _ : V ↦ Fin q) X)) :
    ManyBody.ComplConfig (fun _ : V ↦ Fin q) X × Fin E.card → ℂ :=
  fun x ↦ compressedTypicalPureState
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ManyBody.cutEquiv (fun _ : V ↦ Fin q) X) Ω) E
    ((Finset.equivFin E).symm x.2, x.1)

/-- The entropy across the cut of the state `typicalCutState Ω X E`. -/
abbrev typicalCutEntropy (Ω : EuclideanSpace ℂ (V → Fin q)) (X : Finset V)
    (E : Finset (ManyBody.RegionConfig (fun _ : V ↦ Fin q) X)) : ℝ :=
  vonNeumannEntropy
    (partialTraceLeft (vecMulVec (typicalCutState Ω X E) (star (typicalCutState Ω X E))))
    (posSemidef_vecMulVec_self_star (typicalCutState Ω X E)).partialTraceLeft.isHermitian

/-- For all large `k`, the `k` replicas of `typicalCutState Ω X E` give the label `ell k` at least
half the average mass `(k + 1) ^ (-(E.card ^ 2))`. -/
abbrev HasTypicalLabelMass (Ω : EuclideanSpace ℂ (V → Fin q)) (X : Finset V)
    (E : Finset (ManyBody.RegionConfig (fun _ : V ↦ Fin q) X))
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))) : Prop :=
  ∀ᶠ k : ℕ in atTop,
    (2 * (((k + 1) ^ (E.card ^ 2) : ℕ) : ℝ))⁻¹ ≤
      ‖WithLp.toLp 2
        (((1 : Matrix (Fin k → ManyBody.ComplConfig (fun _ : V ↦ Fin q) X)
          (Fin k → ManyBody.ComplConfig (fun _ : V ↦ Fin q) X) ℂ) ⊗ₖ
          labelProj (copyPerm (Fin E.card) k) (ell k)) *ᵥ
          (fun x : (Fin k → ManyBody.ComplConfig (fun _ : V ↦ Fin q) X) × (Fin k → Fin E.card) ↦
            ∏ i, typicalCutState Ω X E (x.1 i, x.2 i)))‖ ^ 2

end TNLean.PEPS.AreaLaw.Scan

end
