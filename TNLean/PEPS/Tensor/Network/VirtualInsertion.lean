/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Tensor.Network.Defs
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Local virtual operations for injective PEPS tensors

For a PEPS tensor `A` and a vertex `v`, the family
`η ↦ A.component v η` defines a linear map from coefficient functions on local
virtual configurations into the physical space `Fin d → ℂ`. Under
`IsVertexInjective A`, this map is injective, hence admits a left inverse.

This file constructs that left inverse.

## Main results

- `LocalVirtualConfig`: local virtual configurations at a vertex.
- `localTensorMap`: the linear map from virtual coefficient data to the local
  physical vector.
- `localLeftInverse`: a chosen left inverse under vertex injectivity.

## References

- [Molnár, Schuch, Verstraete, Cirac, *Fundamental Theorem for injective PEPS*,
  arXiv:1804.04964, Section 3](https://arxiv.org/abs/1804.04964)
-/

@[expose] public section

namespace TNLean
namespace PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- Local virtual configurations at a vertex. -/
abbrev LocalVirtualConfig (A : Tensor G d) (v : V) : Type _ :=
  (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)

instance instFintypeLocalVirtualConfig (A : Tensor G d) (v : V) :
    Fintype (LocalVirtualConfig A v) :=
  inferInstance

/-- Transport a local virtual configuration across a bond-dimension equality. -/
noncomputable def castLocalVirtualConfig (A B : Tensor G d)
    (hDim : A.bondDim = B.bondDim) (v : V) :
    LocalVirtualConfig A v ≃ LocalVirtualConfig B v :=
  Equiv.piCongrRight (fun ie : IncidentEdge G v => finCongr (congr_fun hDim ie.val))

omit [Fintype V] in
@[simp] theorem castLocalVirtualConfig_apply (A B : Tensor G d)
    (hDim : A.bondDim = B.bondDim) (v : V)
    (η : LocalVirtualConfig A v) (ie : IncidentEdge G v) :
    castLocalVirtualConfig A B hDim v η ie =
      Fin.cast (congr_fun hDim ie.val) (η ie) := by
  simp [castLocalVirtualConfig, finCongr_apply]

/-- The local tensor map sending a coefficient function on virtual
configurations to the corresponding physical vector. -/
abbrev localTensorMap (A : Tensor G d) (v : V) :
    (LocalVirtualConfig A v → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
  Fintype.linearCombination ℂ (A.component v)

@[simp] theorem localTensorMap_apply_single (A : Tensor G d) (v : V)
    (η : LocalVirtualConfig A v) :
    localTensorMap A v (Pi.single η (1 : ℂ)) = A.component v η := by
  simp [localTensorMap, Fintype.linearCombination_apply_single]

/-- Linear independence of the vertex tensor family makes the local tensor map
at that vertex injective. This is the per-vertex form: it depends only on the
single vertex `v`, not on the global `IsVertexInjective` hypothesis. -/
theorem localTensorMap_injective_of_linearIndependent {A : Tensor G d} {v : V}
    (hv : LinearIndependent ℂ (A.component v)) :
    Function.Injective (localTensorMap A v) :=
  hv.fintypeLinearCombination_injective

/-- Kernel form of `localTensorMap_injective_of_linearIndependent`. -/
theorem localTensorMap_ker_eq_bot_of_linearIndependent {A : Tensor G d} {v : V}
    (hv : LinearIndependent ℂ (A.component v)) :
    LinearMap.ker (localTensorMap A v) = ⊥ :=
  LinearMap.ker_eq_bot.mpr <| localTensorMap_injective_of_linearIndependent hv

/-- Vertex injectivity makes the local tensor map injective. -/
theorem IsVertexInjective.localTensorMap_injective {A : Tensor G d}
    (hA : IsVertexInjective A) (v : V) :
    Function.Injective (localTensorMap A v) :=
  localTensorMap_injective_of_linearIndependent (hA v)

/-- The one-sided inverse of an injective tensor at a single vertex: a
coefficient family on the local virtual configurations at `v` that contracts to
the zero physical vector vanishes.

This is the explicit-summation form of injectivity of the local tensor map at
`v`: if $\sum_\eta R(\eta)\,A_v(\eta,\tau)=0$ for every physical index $\tau$,
then $R=0$. It is the per-vertex one-sided-inverse fact of the source (the
diagram at `Papers/1804.04964/paper_normal.tex` line 203, equivalent to the
existence of the one-sided inverse at lines 205--250). In the edge-middle
descent, after all other indices have been fixed, this is the single-vertex
step which annihilates the coefficient of each local virtual configuration at
that vertex. The comparison with the source argument is recorded in
`docs/paper-gaps/peps_injective_ft_section3_route.tex`. -/
theorem IsVertexInjective.localCoeff_eq_zero_of_contract_zero {A : Tensor G d}
    (hA : IsVertexInjective A) (v : V) (R : LocalVirtualConfig A v → ℂ)
    (hR : ∀ τ : Fin d, ∑ η : LocalVirtualConfig A v, R η • A.component v η τ = 0) :
    R = 0 := by
  have hzero : localTensorMap A v R = 0 := by
    funext τ
    simpa [localTensorMap, Fintype.linearCombination_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using hR τ
  have hinj := hA.localTensorMap_injective v
  have h0 : localTensorMap A v R = localTensorMap A v 0 := by rw [hzero, map_zero]
  exact hinj h0

/-- A chosen left inverse of the local tensor map under per-vertex linear
independence of the tensor family at `v`. -/
noncomputable def localLeftInverseAt (A : Tensor G d) {v : V}
    (hv : LinearIndependent ℂ (A.component v)) :
    (Fin d → ℂ) →ₗ[ℂ] (LocalVirtualConfig A v → ℂ) :=
  ((localTensorMap A v).exists_leftInverse_of_injective
    (localTensorMap_ker_eq_bot_of_linearIndependent hv)).choose

@[simp] theorem localLeftInverseAt_comp_localTensorMap (A : Tensor G d) {v : V}
    (hv : LinearIndependent ℂ (A.component v)) :
    (localLeftInverseAt A hv).comp (localTensorMap A v) = LinearMap.id :=
  ((localTensorMap A v).exists_leftInverse_of_injective
    (localTensorMap_ker_eq_bot_of_linearIndependent hv)).choose_spec

@[simp] theorem localLeftInverseAt_apply_localTensorMap (A : Tensor G d) {v : V}
    (hv : LinearIndependent ℂ (A.component v)) (c : LocalVirtualConfig A v → ℂ) :
    localLeftInverseAt A hv (localTensorMap A v c) = c := by
  change ((localLeftInverseAt A hv).comp (localTensorMap A v)) c = c
  rw [localLeftInverseAt_comp_localTensorMap]
  rfl

/-- A chosen left inverse of the local tensor map under vertex injectivity. -/
noncomputable def localLeftInverse (A : Tensor G d) (hA : IsVertexInjective A)
    (v : V) : (Fin d → ℂ) →ₗ[ℂ] (LocalVirtualConfig A v → ℂ) :=
  localLeftInverseAt A (hA v)

@[simp] theorem localLeftInverse_apply_localTensorMap (A : Tensor G d)
    (hA : IsVertexInjective A) (v : V) (c : LocalVirtualConfig A v → ℂ) :
    localLeftInverse A hA v (localTensorMap A v c) = c :=
  localLeftInverseAt_apply_localTensorMap A (hA v) c

end PEPS
end TNLean
