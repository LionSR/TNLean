/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Entropy.MarkovMiddleWeights
public import QICLean.Algebra.Kronecker.CommutingDecomposition
import QICLean.Analysis.Order.PosSemidefCommute

/-!
# A commuting bond from a stationary Markov triple

When the two overlapping pair marginals agree, remove the endpoint
weights of the Markov decomposition from that pair. The resulting
positive operator commutes with its one-site translate. This argument
works on the original physical space, including singular marginals.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Steps 2 and 3.
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace Matrix

variable {d : ℕ}

local notation "Site" => Matrix (Fin d) (Fin d) ℂ
local notation "Pair" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

/-- Slicewise commutation implies commutation of overlapping lifts.
This is the converse of `middleSlices_commute_of_overlappingLifts_commute`. -/
theorem overlappingLifts_commute_of_middleSlices_commute {a b c : Type*}
    [Fintype a] [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq c]
    (X : Matrix (a × b) (a × b) ℂ) (Y : Matrix (b × c) (b × c) ℂ)
    (h : ∀ i j k l, Commute (bipartiteBlock X i j) (bipartiteSlice Y k l)) :
    leftOverlappingLift X * rightOverlappingLift Y =
      rightOverlappingLift Y * leftOverlappingLift X := by
  ext ⟨⟨i, u⟩, k⟩ ⟨⟨j, v⟩, l⟩
  have he := congrFun (congrFun (h i j k l).eq u) v
  simpa [leftOverlappingLift, rightOverlappingLift, bipartiteBlock_apply, bipartiteSlice_apply,
    Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type] using he

/-- Commutation with the second single-site factor can be tested on
blocks of the first factor. -/
theorem commute_one_kronecker_of_blocks {A : Pair} {L : Site}
    (h : ∀ i j, Commute (bipartiteBlock A i j) L) :
    Commute A ((1 : Site) ⊗ₖ L) := by
  rw [commute_iff_eq]
  ext ⟨i, u⟩ ⟨j, v⟩
  simpa [bipartiteBlock_apply, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
    kroneckerMap_apply] using congrFun (congrFun (h i j).eq u) v

/-- Commutation with the first single-site factor can be tested on
slices at the second factor. -/
theorem commute_kronecker_one_of_slices {A : Pair} {K : Site}
    (h : ∀ k l, Commute K (bipartiteSlice A k l)) :
    Commute A (K ⊗ₖ (1 : Site)) := by
  rw [commute_iff_eq]
  ext ⟨u, k⟩ ⟨v, l⟩
  simpa [bipartiteSlice, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
    kroneckerMap_apply] using congrFun (congrFun (h k l).symm.eq u) v

private theorem weighted_block (A : Pair) (K L : Site) (i j : Fin d) :
    bipartiteBlock (A * (K ⊗ₖ L)) i j =
      ∑ x, K x j • (bipartiteBlock A i x * L) := by
  ext u v
  simp only [bipartiteBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

private theorem weighted_slice (A : Pair) (K L : Site) (k l : Fin d) :
    bipartiteSlice (A * (K ⊗ₖ L)) k l =
      ∑ y, L y l • (bipartiteSlice A k y * K) := by
  ext u v
  simp only [bipartiteSlice_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- Positive commuting pair weights and the exact middle-site recurrence
from one stationary Markov triple. -/
theorem exists_commuting_markov_bond
    {ρ : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ}
    {A : Pair} (hρ : ρ.PosSemidef) (H : HayashiMarkovDecomposition ρ)
    (ha : traceC_ABC ρ = A) (hb : traceA_ABC ρ = A) :
    ∃ K L : Site, K.PosDef ∧ L.PosDef ∧
      Commute A (K ⊗ₖ (1 : Site)) ∧ Commute A ((1 : Site) ⊗ₖ L) ∧
      (A * (K ⊗ₖ L)).PosSemidef ∧
      Commute (leftOverlappingLift (A * (K ⊗ₖ L))) (rightOverlappingLift (A * (K ⊗ₖ L))) ∧
      ∀ i j k l, (Matrix.of fun u v ↦ ρ (i, u, k) (j, v, l)) =
        bipartiteBlock A i j * (L * K) * bipartiteSlice A k l := by
  obtain ⟨K, L, hk, hl, _, hp, hq, ht⟩ := H.exists_positive_middle_weights hρ
  rw [ha] at hp
  rw [hb] at hq
  rw [ha, hb] at ht
  have hA : A.PosSemidef := hb ▸ hρ.partialTraceLeft
  have h₁ := commute_kronecker_one_of_slices hq
  have h₂ := commute_one_kronecker_of_blocks hp
  have hkl : Commute A (K ⊗ₖ L) := by
    simpa only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] using h₁.mul_right h₂
  refine ⟨K, L, hk, hl, h₁, h₂, hA.mul_of_commute (hk.posSemidef.kronecker hl.posSemidef)
    hkl.eq, ?_, ht⟩
  have hc (i j k l) : Commute (bipartiteBlock A i j * L) (bipartiteSlice A k l * K) := by
    have h := congrArg Matrix.conjTranspose (ht j i l k)
    have hT : (Matrix.of fun u v ↦ ρ (j, u, l) (i, v, k))ᴴ =
        Matrix.of fun u v ↦ ρ (i, u, k) (j, v, l) := by
      ext
      exact hρ.isHermitian.apply _ _
    have hP : (bipartiteBlock A j i)ᴴ = bipartiteBlock A i j := by
      ext
      exact hA.isHermitian.apply _ _
    rw [hT, ht, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
      ← bipartiteSlice_conjTranspose, hA.isHermitian.eq, hP,
      hk.isHermitian.eq, hl.isHermitian.eq, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, (hp i j).eq] at h
    rw [commute_iff_eq]
    calc
      _ = bipartiteBlock A i j * (L * K) * bipartiteSlice A k l := by
        rw [← (hq k l).eq, ← Matrix.mul_assoc, Matrix.mul_assoc _ L]
      _ = _ := by
        rw [← Matrix.mul_assoc, (hp i j).eq, h]
        simp only [Matrix.mul_assoc]
  apply overlappingLifts_commute_of_middleSlices_commute
  intro i j k l
  rw [weighted_block, weighted_slice, commute_iff_eq, Matrix.sum_mul, Matrix.mul_sum]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    rw [(hc i x k y).eq, smul_comm]

end Matrix
