/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.PrimitiveFixedPoint
public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
public import TNLean.MPS.Tensor.GroundSpace.GroundSpace
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace

/-!
# Primitive representatives of normal blocks

Each normal block can be independently rescaled and gauged into trace-preserving primitive
form with a positive definite invariant matrix. The local ground spaces are unchanged, so
this normalization can be applied to a weighted direct sum of blocks without changing its
parent interactions. Since the blocks are only changed by gauges and nonzero scalars, a
common injectivity length, a simultaneous word span and the inequivalence of the blocks are
retained as well.

The normalization is the one used by Nachtergaele, arXiv:cond-mat/9410110, equations
(3.1)--(3.2b), lines 1394--1435, and by Pérez-García, Verstraete, Wolf, and Cirac,
arXiv:quant-ph/0608197, Theorem 4, proof lines 765--770.
-/

@[expose] public section

open MPTensor

open scoped ComplexOrder

namespace MPSTensor

variable {α : Type*}

/-- A family of normal tensors is related, block by block, by gauges and nonzero scalars to a
family of normalized primitive tensors with positive definite fixed points and the same
local ground spaces. The normalization is that of Nachtergaele, arXiv:cond-mat/9410110,
equations (3.1)--(3.2b), lines 1394--1435. -/
theorem exists_hasComplementaryFixedPointGap_family_of_isNormal [Fintype α]
    {ι : Type*} {D : ι → ℕ} [∀ i, NeZero (D i)]
    (A : ∀ i, MPTensor α (Fin (D i))) (hNormal : ∀ i, Kraus.IsNormal (A i)) :
    ∃ (B : ∀ i, MPTensor α (Fin (D i)))
      (ρ : ∀ i, Matrix (Fin (D i)) (Fin (D i)) ℂ),
      (∀ i, Kraus.HasComplementaryFixedPointGap (B i) (ρ i)) ∧ (∀ i, (ρ i).PosDef) ∧
      (∀ i, GaugePhaseEquiv (A i) (B i)) ∧
      ∀ i L, groundSpace (A i) L = groundSpace (B i) L := by
  choose B ζ ρ hζ hGauge _ hP hρ hGS _ _ using
    fun i ↦ exists_hasComplementaryFixedPointGap_gauge_of_isNormal (hNormal i)
  exact ⟨B, ρ, hP, hρ, fun i ↦ (hGauge i).gaugePhaseEquiv_of_smul (hζ i), hGS⟩

/-- Equal block ground spaces give equal assembled ground spaces, independently of the nonzero
block coefficients. This follows from the local direct-sum identity in PGVWC07, Theorem 12,
proof lines 1430--1434. -/
theorem groundSpace_toTensorFromBlocks_eq_of_block_groundSpace_eq [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
    (μ ν : Fin r → ℂ) (A B : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) (hν : ∀ j, ν j ≠ 0) {L : ℕ}
    (hGS : ∀ j, groundSpace (A j) L = groundSpace (B j) L) :
    groundSpace (toTensorFromBlocks (μ := μ) A) L =
      groundSpace (toTensorFromBlocks (μ := ν) B) L := by
  have : Fintype α := Fintype.ofFinite α
  simp only [groundSpace_toTensorFromBlocks_eq_iSup μ A hμ,
    groundSpace_toTensorFromBlocks_eq_iSup ν B hν, hGS]

end MPSTensor
