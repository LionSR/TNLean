/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusInformation.Footprint

/-!
# Coordinates of a torus state in a centered order

The state and both marginal regions follow the same permutation.
The second relabelling only identifies the open square with its
integer coordinates in the plane.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusInformation

variable {n : ℕ} [NeZero n]

open Approximation

variable {q R : ℕ} {J Δ : ℝ}
  {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)}

namespace Box

/-- The physical state written in the order centered on the test box. -/
noncomputable def vector (V : Box n n)
    (Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)) :
    EuclideanSpace ℂ (SquareLatticeVertex n n → Fin q) :=
  relabelVector (X := Qudits _ q) (X' := Qudits _ q) V.order (fun _ ↦ Equiv.refl _) Ω

/-- The mutual information of arbitrary regions is preserved exactly. -/
theorem information (V : Box n n) (Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q))
    (A B : Finset (TorusVertex n n)) :
    regionMutualInformation (V.vector Ω) (A.map V.order.toEmbedding) (B.map V.order.toEmbedding) =
      regionMutualInformation Ω A B :=
  regionMutualInformation_relabel (X := Qudits _ q) (X' := Qudits _ q)
    A B _ _ V.order (fun _ ↦ (Finset.mem_map' V.order.toEmbedding).symm)
      (fun _ ↦ (Finset.mem_map' V.order.toEmbedding).symm) (fun _ ↦ Equiv.refl _) Ω

theorem vector_norm (V : Box n n) (Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)) :
    ‖V.vector Ω‖ = ‖Ω‖ := norm_relabelVector _ _ _

/-- The configuration equivalence induced by both site relabellings together. -/
noncomputable def config (V : Box n n) (q : ℕ) :
    (TorusVertex n n → Fin q) ≃ (↥(rectangularDomain n n) → Fin q) :=
  siteConfigurationEquiv (X := Qudits _ q) (X' := Qudits _ q) V.plane
    (fun _ ↦ Equiv.refl _)

theorem vector_plane (V : Box n n) (Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)) :
    rectangleAreaLawState (V.vector Ω) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (V.config q) Ω := by
  ext σ
  change Ω.ofLp ((siteConfigurationEquiv (X := Qudits _ q) (X' := Qudits _ q)
    V.order (fun _ ↦ Equiv.refl _)).symm ((rectangleConfigurationEquiv n n q).symm σ)) =
    Ω.ofLp ((V.config q).symm σ)
  apply congrArg Ω.ofLp
  funext v
  rw [config, siteConfigurationEquiv_symm_apply, siteConfigurationEquiv_symm_apply]
  rfl

end Box

end TNLean.PEPS.TorusInformation
