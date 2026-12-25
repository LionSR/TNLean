/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.AKLT.AKLT
public import TNLean.MPS.Examples.Cluster.Cluster
public import TNLean.MPS.Symmetry.QuasiLocalFlow.ProductStatePreparation
public import TNLean.MPS.Symmetry.SPTClassification.GappedPhaseClassification
import TNLean.MPS.Examples.Cluster.ClusterSymmetricCircuit

/-!
# The symmetric gapped phase of the AKLT state

The AKLT state is symmetric under the `π`-rotations of the spins about two orthogonal axes, an
on-site representation of `ℤ₂ × ℤ₂`. Its class in `H²(ℤ₂ × ℤ₂, ℂˣ)` is not zero. Hence circuits of
gates that commute with these rotations, of bounded depth and range, do not prepare it from a
product state of the spins, not even approximately on long rings. The AKLT tensor is normal but not
injective, and these statements are on the original sites of the chain, without blocking.

By the classification of symmetric gapped phases, the AKLT state is not in the phase of a product
state of spins invariant under the rotations, such as the state in which all spins have `S_z = 0`.
It is in the phase of the cluster state, whose pairs of qubits carry another representation of
`ℤ₂ × ℤ₂`: the two classes in `H²(ℤ₂ × ℤ₂, ℂˣ)` agree.

## Main results

* `MPSTensor.aklt_not_prepared_of_isSymmetricCircuit`
* `MPSTensor.aklt_not_prepared_of_unitaryCircuit`
* `MPSTensor.aklt_not_isSameSymmetricGappedPhase_productTensor`
* `MPSTensor.aklt_isSameSymmetricGappedPhase_clusterBlocked`

## References

* Chen, Gu and Wen, arXiv:1008.3745, Section "Symmetry Protected Topological Order in 1D".
* Pollmann, Berg, Turner and Oshikawa, arXiv:0909.4059.
* Schuch, Pérez-García and Cirac, arXiv:1010.3732, Section II.F.
-/

@[expose] public section

open scoped Matrix ScalarCohomology
open MPTensor Matrix ManyBody QuantumCircuit

namespace MPSTensor

/-- The `π`-rotations of the spins act on the AKLT tensor by conjugation with the virtual projective
representation. -/
theorem aklt_twistedTensor (g : Multiplicative (ZMod 2 × ZMod 2)) (i : Fin 3) :
    twistedTensor akltTensor akltZ2Z2Action g i =
      (1 : Multiplicative (ZMod 2 × ZMod 2) →* ℂ) g •
        ((akltProjRep.X g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * akltTensor i *
          (((akltProjRep.X g⁻¹)⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hg : g⁻¹ = g := by revert g; decide
  rw [hg, MonoidHom.one_apply, one_smul, ← akltTensor_twist_intertwine, Matrix.mul_assoc,
    Units.mul_inv, Matrix.mul_one]

/-- **The AKLT state cannot be prepared by symmetric circuits.** For every unit vector `v` of a
spin and every range `s` there are `ε > 0` and `N₀` such that on every ring of `N ≥ N₀` spins every
circuit of range `s` whose gates commute with the `ℤ₂ × ℤ₂` symmetry leaves the product state
`v ⊗ ⋯ ⊗ v` at distance more than `ε` from the AKLT state, for every choice of the phase. -/
theorem aklt_not_prepared_of_isSymmetricCircuit {v : EuclideanSpace ℂ (Fin 3)}
    (hv : ‖v‖ = 1) (s : ℕ) :
    ∃ ε > 0, ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ (M : Matrix (Fin N → Fin 3) (Fin N → Fin 3) ℂ) (θ : ℂ),
      IsSymmetricCircuit akltZ2Z2Action s M → ‖θ‖ = 1 →
        ε < ‖toEuclideanLin M (productState v N) - θ • normalizedMPVState akltTensor N‖ :=
  exists_lt_norm_sub_of_isSymmetricCircuit aklt_isNormal two_pos
    (fun g ↦ mem_unitaryGroup_iff.mpr (aklt_isUnitary_Z2Z2 g)) aklt_twistedTensor
    aklt_isNontrivialSPT hv s

/-- **The AKLT state cannot be prepared by symmetric circuits of bounded depth.** The statement of
`MPSTensor.aklt_not_prepared_of_isSymmetricCircuit` for unitary circuits of depth at most `T` on
geometries of the ring of spins whose cells have positive cost and diameter at most `r`. -/
theorem aklt_not_prepared_of_unitaryCircuit {v : EuclideanSpace ℂ (Fin 3)}
    (hv : ‖v‖ = 1) (T r : ℕ) :
    ∃ ε > 0, ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ (Γ : Geometry (Fin N))
      (c : UnitaryCircuit Γ fun _ : Fin N ↦ Fin 3) (θ : ℂ), (∀ b, 0 < Γ.cost b) →
        (∀ b, ∀ x ∈ Γ.cell b, ∀ y ∈ Γ.cell b, (SimpleGraph.cycleGraph N).edist x y ≤ r) →
        (∀ L ∈ c.layers, ∀ (β : L.Block) (j : L.BlockIndex β)
          (g : Multiplicative (ZMod 2 × ZMod 2)),
          Commute (place (L.region β) (L.blockKraus KrausGate.ev β j))
            (piKronecker fun _ : Fin N ↦ akltZ2Z2Action g)) →
        c.depth ≤ T → ‖θ‖ = 1 →
          ε < ‖toEuclideanLin c.op (productState v N) -
            θ • normalizedMPVState akltTensor N‖ :=
  exists_lt_norm_sub_of_unitaryCircuit aklt_isNormal two_pos
    (fun g ↦ mem_unitaryGroup_iff.mpr (aklt_isUnitary_Z2Z2 g)) aklt_twistedTensor
    aklt_isNontrivialSPT hv T r

/-! ### The symmetric gapped phase -/

/-- The `π`-rotations of a spin one as a unitary representation of `ℤ₂ × ℤ₂`. -/
noncomputable def akltZ2Z2Unitary :
    Multiplicative (ZMod 2 × ZMod 2) →* unitaryGroup (Fin 3) ℂ :=
  akltZ2Z2Action.codRestrict _ fun g ↦ mem_unitaryGroup_iff.mpr (aklt_isUnitary_Z2Z2 g)

/-- The flips of the two qubits of a pair as a unitary representation of `ℤ₂ × ℤ₂`. -/
noncomputable def clusterZ2Z2Unitary :
    Multiplicative (ZMod 2 × ZMod 2) →* unitaryGroup (Fin 4) ℂ :=
  clusterZ2Z2Action.codRestrict _ fun g ↦ mem_unitaryGroup_iff.mpr (clusterZ2Z2Action_unitary g)

/-- **The AKLT state is not in the phase of a product state.** Let `ℤ₂ × ℤ₂` act on a site by a
unitary representation `U` that multiplies the nonzero vector `v` by a character. No path of
symmetric interactions with a uniform gap joins the parent interactions of the AKLT state and of the
product state of `v`, for any blocking and in any common physical space. -/
theorem aklt_not_isSameSymmetricGappedPhase_productTensor {d : ℕ}
    {U : Multiplicative (ZMod 2 × ZMod 2) →* unitaryGroup (Fin d) ℂ}
    (κ : Multiplicative (ZMod 2 × ZMod 2) →* ℂ) (hκ : ∀ g, ‖κ g‖ = 1)
    {v : EuclideanSpace ℂ (Fin d)} (hv : v ≠ 0)
    (hvκ : ∀ g, (U g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v.ofLp = κ g • v.ofLp) :
    ¬ IsSameSymmetricGappedPhase akltTensor (productTensor v) akltZ2Z2Unitary U :=
  not_isSameSymmetricGappedPhase_productTensor aklt_isNormal akltProjRep 1 κ (by simp) hκ
    aklt_twistedTensor aklt_isNontrivialSPT hv hvκ

/-- The factor systems of the AKLT state and of the cluster state have the same class: their
quotient is `(-1) ^ (g₁ h₁)`, the coboundary of `i ^ g₁`. -/
theorem H2π_akltOmega_eq_clusterOmega :
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂ clusterOmega_isCocycle) =
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂ akltOmega_isCocycle) := by
  refine (ScalarCohomology.H2π_eq_iff_isMulCoboundary₂_div _ _).mpr
    ⟨fun g ↦ if (Multiplicative.toAdd g).1 = 0 then 1 else Units.mk0 Complex.I Complex.I_ne_zero,
      fun g h ↦ ?_⟩
  have hI : Units.mk0 Complex.I Complex.I_ne_zero * Units.mk0 Complex.I Complex.I_ne_zero = -1 :=
    Units.ext (by simp)
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  have hs (g : Multiplicative (ZMod 2 × ZMod 2)) (x : ℂˣ) : g • x = x := rfl
  rcases Multiplicative.zmod2sq_cases g with rfl | rfl | rfl | rfl <;>
    rcases Multiplicative.zmod2sq_cases h with rfl | rfl | rfl | rfl <;>
      simp [clusterOmega, akltOmega, hI, h2, hs]

/-- **The AKLT state and the cluster state are in the same symmetric gapped phase** for the symmetry
`ℤ₂ × ℤ₂`, acting on a spin one by the `π`-rotations about two orthogonal axes and on a pair of
qubits of the cluster state by the two flips. -/
theorem aklt_isSameSymmetricGappedPhase_clusterBlocked :
    IsSameSymmetricGappedPhase akltTensor clusterBlocked akltZ2Z2Unitary clusterZ2Z2Unitary :=
  (isSameSymmetricGappedPhase_iff_cohomologous aklt_isNormal clusterBlocked_isInjective.isNormal
    akltProjRep clusterProjRep 1 1 (by simp) (by simp) aklt_twistedTensor
    clusterBlocked_twistedTensor).mpr H2π_akltOmega_eq_clusterOmega

end MPSTensor
