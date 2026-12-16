# Audit Note: Wave `T-7a1b` — Weighted/Unweighted Joint Weak-Hopf Unification

**Date:** 2026-12-16  
**Scope:** `TNLean/MPS/Symmetry/MPOSymmetry/{MixedPath/Joint,PhaseClassification}/`

## Summary

Eliminated the parallel unweighted vs. positively block-weighted joint weak-Hopf formalization stack
across `MixedPath/Joint/` (~−2,100 net LOC, deleting 3 duplicate files and splitting out the
concrete `Rep(S₃)` parent instantiations into `JointRepS3WeakHopfParent.lean`):

1. **Unified dual-endpoint gauge (`JointMixedParentCommutation.lean`):**
   - Hoisted `jointPhysWeight`, `jointPhysWeight_pos`, `jointWeightScale`, and its algebraic lemmas
     from the deleted `JointMixedWeakHopfWeighted.lean` into `JointMixedParentCommutation.lean`.
   - Parameterized `DualBlockEndpointGaugeData` by block weights `w : Fin s → ℝ` (absorbing the
     retired `WeightedDualBlockEndpointGaugeData`), added `DualBlockEndpointGaugeData.ofUnweighted`,
     and generalized `DualBlockEndpointGaugeData.jointPolar` to arbitrary positive weights `w`.
   - Unified physical-adjoint similarity (`physicalAdjointTensor_weighted_jointMixedMPO_of_gauge`)
     and boundary-operator adjoint transport
     (`conjTranspose_mpoWithBoundary_weighted_jointMixedMPO_of_gauge`), recovering the unweighted
     statements at `w ≡ 1`.
2. **Unified fusion-data and weak-Hopf representation (`JointMixedWeakHopfRealization.lean` &
   `JointWeightedWeakHopfParent.lean`):**
   - Parameterized `JointMixedFusionData` with `w : Fin s → ℝ`, `hw : ∀ x, 0 < w x`, and
     `dualGauge : ∀ a, DualBlockEndpointGaugeData w ...`, absorbing the retired
     `WeightedJointMixedFusionData` and adding `JointMixedFusionData.ofUnweighted`.
   - Hoisted `weightedJointMixedMPO`, its fusion/normality/separation/spanning theorems, and
     `boundaryStar_unweightedLetter` / `boundaryAntipode_unweightedLetter` into
     `JointMixedWeakHopfRealization.lean`, with `D.jointMPO` defined as
     `weightedJointMixedMPO D.toJointMixedFusionBase D.w` (specializing to `D.unweightedMPO` at
     `w ≡ 1`).
   - Unified `completedParent`, endpoint recovery, commutation, periodic ground space, and uniform
     `[0, 1]` spectral gap on `JointMixedFusionData` in `JointWeightedWeakHopfParent.lean`.
   - Deleted `JointMixedWeakHopfWeighted.lean` without retaining deprecated aliases, per
     `docs/project_conventions.md`.
3. **Unified enlarged-space and polar-lifted nonunital weak-Hopf realizations
   (`JointNonunitalEnlargedWeakHopf.lean`, `JointPolarEnlargedWeakHopf.lean`,
   `JointRepS3WeakHopfParent.lean`):**
   - Generalized all enlarged-space, zero-padded spectator, and polar-to-original ambient lifts in
     `JointNonunitalEnlargedWeakHopf.lean` and `JointPolarEnlargedWeakHopf.lean` onto arbitrary
     positive `D.w`, preserving all endpoint-recovery, gap, and nonunital-obstruction theorems.
   - Deleted `JointWeightedNonunitalEnlargedWeakHopf.lean` and
     `JointWeightedPolarEnlargedWeakHopf.lean` without deprecated aliases.
   - Extracted the 7 concrete `Rep(S₃)` completed, enlarged, and zero-padded parent theorems into
     `JointRepS3WeakHopfParent.lean`.
4. **Unified BNS axioms & unweighted-regime specializations (`JointMixedWeakHopfAxioms.lean`,
   `JointMixedWeakHopfOneSite.lean`, `JointMixedWeakHopfWeightedAxioms.lean`,
   `JointMixedWeakHopfInvertible.lean`, `JointMixedWeakHopfObstruction.lean`):**
   - Generalized `dualGauge_unitaryBondGauge` and `weakHopfAxioms_of_oneSiteIsometry` directly to
     weighted `JointMixedFusionData`, collapsing `weakHopfAxioms_of_weightedFrobeniusReciprocity`
     to a direct call to `weakHopfAxioms_of_oneSiteIsometry`.
   - Restricted the strictly unweighted bond-dimension-1 and trace-obstruction theorems explicitly
     with `hw1 : D.w = fun _ ↦ 1`, and updated all `Joint/` and `PhaseClassification/` callers.

## Retired Declarations

| Retired Declaration | Previous Module | Unified Replacement |
|---------------------|-----------------|---------------------|
| `WeightedDualBlockEndpointGaugeData` | `Joint/JointMixedWeakHopfWeighted` | `DualBlockEndpointGaugeData w` (`Joint/JointMixedParentCommutation`) |
| `WeightedJointMixedFusionData` | `Joint/JointMixedWeakHopfWeighted` | `JointMixedFusionData` (`Joint/JointMixedWeakHopfRealization`) |
| `WeightedJointMixedFusionData.weightedMPO` | `Joint/JointMixedWeakHopfWeighted` | `JointMixedFusionData.jointMPO` (`Joint/JointMixedWeakHopfRealization`) |
| `WeightedJointMixedFusionData.enlargedWeighted*`, `paddedWeighted*` | `Joint/JointWeightedNonunitalEnlargedWeakHopf` | `JointMixedFusionData.enlarged*`, `padded*` (`Joint/JointNonunitalEnlargedWeakHopf`) |
| `WeightedJointMixedFusionData.ofJointPolar`, `polarEnlargedNonunitalWeakHopfRep*` | `Joint/JointWeightedPolarEnlargedWeakHopf` | `JointMixedFusionData.ofJointPolar`, `polarEnlargedNonunitalWeakHopfRep*` (`Joint/JointPolarEnlargedWeakHopf`) |
