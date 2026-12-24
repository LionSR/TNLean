/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import TNLean.PEPS.FundamentalTheorem.Normal.NormalFundamentalTheorem
public import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.InsertionAlgebra
public import TNLean.PEPS.Tensor.Region.RegionBlock

/-!
# Inverting an injective blocked region

The blocked weights of a region `R` define a linear map from coefficients of boundary
configurations to functions of the physical configuration on `R`
(`regionBlockedTensorMap`). When `R` is blocked-tensor injective, this map has a left
inverse, and applying it recovers the boundary coefficients. The same is used for the
complement of `R`, whose boundary configurations are identified with those of `R` by
reading each crossing edge from the other side.

## References

- [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled
  pair states generating the same state*, arXiv:1804.04964, Section 3, Lemma
  `inj_isomorph`, lines 254--582 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean
namespace PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-! ### The blocked-region tensor map and its left inverse

The blocked-region weight family of a region `R` assembles into a linear map from
boundary-configuration coefficients to region physical functions
(`regionBlockedTensorMap`). Blocked-tensor injectivity of `R`
(`RegionBlockedTensorInjective`) is exactly injectivity of this map, so it has a
chosen left inverse (`regionBlockedLeftInverse`). -/

/-- Kernel form of `regionBlockedTensorMap_injective_of_injective`. -/
theorem regionBlockedTensorMap_ker_eq_bot_of_injective (A : Tensor G d) (R : Finset V)
    (hR : RegionBlockedTensorInjective (G := G) A R) :
    LinearMap.ker (regionBlockedTensorMap (G := G) A R) = ⊥ :=
  LinearMap.ker_eq_bot.mpr <| regionBlockedTensorMap_injective_of_injective (G := G) A R hR

/-- A chosen left inverse of the blocked-region tensor map under blocked-tensor
injectivity.

Source: arXiv:1804.04964, Section 3, Lemma `inj_isomorph`, lines 377--457 of
`Papers/1804.04964/paper_normal.tex`. -/
noncomputable def regionBlockedLeftInverse (A : Tensor G d) (R : Finset V)
    (hR : RegionBlockedTensorInjective (G := G) A R) :
    (RegionPhysicalConfig (V := V) (d := d) R → ℂ) →ₗ[ℂ]
      (RegionBoundaryConfig (G := G) A R → ℂ) :=
  ((regionBlockedTensorMap (G := G) A R).exists_leftInverse_of_injective
    (regionBlockedTensorMap_ker_eq_bot_of_injective (G := G) A R hR)).choose

@[simp] theorem regionBlockedLeftInverse_comp_regionBlockedTensorMap (A : Tensor G d)
    (R : Finset V) (hR : RegionBlockedTensorInjective (G := G) A R) :
    (regionBlockedLeftInverse (G := G) A R hR).comp
        (regionBlockedTensorMap (G := G) A R) =
      LinearMap.id :=
  ((regionBlockedTensorMap (G := G) A R).exists_leftInverse_of_injective
    (regionBlockedTensorMap_ker_eq_bot_of_injective (G := G) A R hR)).choose_spec

@[simp] theorem regionBlockedLeftInverse_apply_regionBlockedTensorMap (A : Tensor G d)
    (R : Finset V) (hR : RegionBlockedTensorInjective (G := G) A R)
    (c : RegionBoundaryConfig (G := G) A R → ℂ) :
    regionBlockedLeftInverse (G := G) A R hR
        (regionBlockedTensorMap (G := G) A R c) = c := by
  change ((regionBlockedLeftInverse (G := G) A R hR).comp
    (regionBlockedTensorMap (G := G) A R)) c = c
  rw [regionBlockedLeftInverse_comp_regionBlockedTensorMap]
  rfl

/-- The blocked-region tensor map sends the standard basis configuration `μ` to the
blocked-region weight of `μ`. -/
@[simp] theorem regionBlockedTensorMap_single (A : Tensor G d) (R : Finset V)
    (μ : RegionBoundaryConfig (G := G) A R) :
    regionBlockedTensorMap (G := G) A R (Pi.single μ (1 : ℂ)) =
      regionBlockedWeight (G := G) A R μ := by
  classical
  rw [regionBlockedTensorMap, Fintype.linearCombination_apply_single, one_smul]
  rfl

/-- Reading the blocked-region weight of `μ` through the chosen left inverse
recovers the standard basis configuration `μ`. -/
@[simp] theorem regionBlockedLeftInverse_regionBlockedWeight (A : Tensor G d)
    (R : Finset V) (hR : RegionBlockedTensorInjective (G := G) A R)
    (μ : RegionBoundaryConfig (G := G) A R) :
    regionBlockedLeftInverse (G := G) A R hR
        (regionBlockedWeight (G := G) A R μ) = Pi.single μ (1 : ℂ) := by
  rw [← regionBlockedTensorMap_single A R μ,
    regionBlockedLeftInverse_apply_regionBlockedTensorMap]

/-! ### The complement boundary-configuration reindexing as an equivalence

The complement boundary-configuration map `regionComplementBoundaryConfig`
precomposes a boundary configuration with the boundary-edge identification of `R`
and its complement, so it is a bijection of boundary configurations. -/

/-- The complement boundary-configuration reindexing as an equivalence: a boundary
configuration on `R` corresponds to one on `univ \ R` by reading each crossing edge
under the boundary-edge identification. -/
def regionComplementBoundaryConfigEquiv (A : Tensor G d) (R : Finset V) :
    RegionBoundaryConfig (G := G) A R ≃ RegionBoundaryConfig (G := G) A (Finset.univ \ R) :=
  Equiv.piCongrLeft' (fun f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f} =>
      Fin (A.bondDim f.val)) (regionBoundaryEdgeComplEquiv (G := G) R)

@[simp] theorem regionComplementBoundaryConfigEquiv_apply (A : Tensor G d) (R : Finset V)
    (bdry : RegionBoundaryConfig (G := G) A R) :
    regionComplementBoundaryConfigEquiv (G := G) A R bdry =
      regionComplementBoundaryConfig (G := G) A R bdry := rfl

end PEPS
end TNLean
