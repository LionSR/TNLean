/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.OperatorGroup.Associator
import QICLean.Algebra.Cohomology.ScalarThreeCocycle

/-!
# The anomaly class in degree-three group cohomology

For a group of matrix product operators with normal doubled-index tensors, every
choice of fusion tensors gives a scalar three-cocycle `ω`
(arXiv:2502.20257, `eq:3-cocycle`), and two choices give cohomologous cocycles
(`eq:omegagauge`). Through the identification of scalar three-cocycles with
Mathlib's degree-three group cohomology of the trivial representation on `ℂˣ`,
the class of `ω` in `H³(G, ℂˣ)` is therefore an invariant of the operator family.

## Main definitions

* `MPOTensor.GroupFamily.IsNormalRepresentation.anomalyClass`: the class of the
  anomaly three-cocycle in `H³(G, ℂˣ)`.

## Main results

* `MPOTensor.GroupFamily.FusionData.H3π_omega_eq`: two choices of fusion
  tensors give the same class in `H³(G, ℂˣ)`.
* `MPOTensor.GroupFamily.FusionData.H3π_omega`: every choice of fusion
  tensors represents the anomaly class.
* `MPOTensor.GroupFamily.FusionData.isMulCoboundary₃_omega_iff`: the anomaly
  class vanishes exactly when `ω` is a multiplicative three-coboundary.
-/

@[expose] public section

namespace MPOTensor

namespace GroupFamily

open scoped ScalarCohomology

variable {α : Type*} [Fintype α] {G : Type} [Group G] {F : GroupFamily G α}

namespace FusionData

/-- The degree-three class of the anomaly three-cocycle does not depend on the
fusion tensors (arXiv:2502.20257, `eq:omegagauge`). -/
theorem H3π_omega_eq (hF : F.IsNormalRepresentation) (fd fd' : FusionData F) :
    groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ (isMulCocycle₃_omega (fd := fd') hF)) =
      groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ (isMulCocycle₃_omega (fd := fd) hF)) :=
  (ScalarCohomology.H3π_eq_iff_isMulCoboundary₃_div _ _).2
    (isMulCoboundary₃_omega_div hF fd fd')

end FusionData

namespace IsNormalRepresentation

/-- The anomaly class in `H³(G, ℂˣ)` of a group of matrix product operators with
normal doubled-index tensors: the class of the three-cocycle `ω` of
arXiv:2502.20257, `eq:3-cocycle`, for any choice of fusion tensors. -/
noncomputable def anomalyClass (hF : F.IsNormalRepresentation) :
    groupCohomology.H3 (Rep.ofMulDistribMulAction G ℂˣ) :=
  groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
    (groupCohomology.cocyclesOfIsMulCocycle₃
      (FusionData.isMulCocycle₃_omega (fd := hF.nonempty_fusionData.some) hF))

end IsNormalRepresentation

namespace FusionData

/-- Every choice of fusion tensors represents the anomaly class. -/
theorem H3π_omega (hF : F.IsNormalRepresentation) (fd : FusionData F) :
    groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ (isMulCocycle₃_omega (fd := fd) hF)) =
      hF.anomalyClass :=
  H3π_omega_eq hF hF.nonempty_fusionData.some fd

/-- The anomaly class vanishes exactly when the anomaly three-cocycle of some,
equivalently every, choice of fusion tensors is a three-coboundary. -/
theorem isMulCoboundary₃_omega_iff (hF : F.IsNormalRepresentation) (fd : FusionData F) :
    groupCohomology.IsMulCoboundary₃ fd.omega ↔ hF.anomalyClass = 0 := by
  rw [← H3π_omega hF fd]
  exact (ScalarCohomology.H3π_eq_zero_iff_isMulCoboundary₃
    (isMulCocycle₃_omega (fd := fd) hF)).symm

end FusionData

end GroupFamily

end MPOTensor
