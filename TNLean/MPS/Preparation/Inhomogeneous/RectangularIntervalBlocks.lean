/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.VaryingBond.RectangularIntervals
public import TNLean.MPS.Preparation.Inhomogeneous.RectangularBlocks
public import QICLean.Channel.Choi.Rectangular
public import QICLean.Channel.Choi.RectangularChoi
import QICLean.Channel.FixedPoint.Stationary.WindowMinorization
import QICLean.Channel.KrausMap.ChoiResidual
import QICLean.Channel.KrausMap.KrausCPTP

/-!
# Actual block channels as rectangular intervals

The rectangular matrices in each partition block are the original site matrices at its
successive cuts. Their transfer map is the corresponding ordered rectangular interval.
Only equality-based relabeling of the final bond is needed at the ring closure.

## References

* arXiv:2307.01696v2, paragraph "Inhomogeneous short-range correlated MPS".

## Rectangular interval rates from local window minorization

Fixed-width Choi minorization on the actual varying bond spaces produces compatible
reference densities and a dimension-uniform interval estimate. The references are derived
from the full-cycle channel and may be singular.

**Scope restriction (local minorization):** the interval estimate takes fixed-width
Choi minorization as quantitative input. Qualitative finite correlation alone does
not supply a uniform positive minorization strength; see
`docs/paper-gaps/mswc24_inhomogeneous_scope.tex`.

### References

* arXiv:2307.01696v2, paragraph "Inhomogeneous short-range correlated MPS".
* Wolf, *Quantum Channels & Operations*, Theorem 8.17 and Eq. (8.86).
-/

@[expose] public section

section

open Matrix MPSPreparation MPSTensor Fin.NatCast
open scoped BigOperators

namespace VaryingBondChain

variable {d D N M : ℕ} [NeZero N]

/-- Each actual site in a block is the original site at the same natural-number cut. -/
theorem rectangularBlockSites_eq_siteTensorAt (A : VaryingBondChain d D N)
    {ℓ : Fin M → ℕ} (hN : ∑ j, ℓ j = N) (k : Fin M) (i : Fin (ℓ k)) :
    rectangularBlockSites A hN k i = siteTensorAt A (blockOffset ℓ k.val + i.val) := by
  have hsite : blockSite hN k i = ((blockOffset ℓ k.val + i.val : ℕ) : Fin N) := by
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (blockOffset_add_lt hN k i)).symm
  funext s
  ext x y
  apply Matrix.entry_eq_of_heq (fun j => A.tensor j s) hsite
  · exact (Fin.heq_ext_iff (congrArg A.bondDim hsite)).2 rfl
  · exact (Fin.heq_ext_iff (congrArg (fun j => A.bondDim (finRotate N j)) hsite)).2 rfl

/-- The actual recursive block transfer is the corresponding natural-cut interval. -/
theorem rectangularTransfer_block_eq_channelInterval (A : VaryingBondChain d D N)
    {ℓ : Fin M → ℕ} (hN : ∑ j, ℓ j = N) (k : Fin M) :
    Kraus.Chain.transfer (fun _ => Fin d) (fun i => Fin (blockBondDim A ℓ k i))
        (rectangularBlockSites A hN k) =
      Matrix.channelInterval (siteTransferAt A) (blockOffset ℓ k.val)
        (blockOffset ℓ k.val + ℓ k) (Nat.le_add_right _ _) := by
  rw [Kraus.Chain.transfer_eq_channelInterval (fun _ => Fin d) (blockBondDim A ℓ k)
    (rectangularBlockSites A hN k) (fun i => siteTransferAt A (blockOffset ℓ k.val + i))
      (fun i => by rw [rectangularBlockSites_eq_siteTensorAt]; rfl)]
  exact Matrix.channelInterval_shift (siteTransferAt A) (blockOffset ℓ k.val)
    (Nat.zero_le (ℓ k))

/-- Relabeling the final actual bond of the blocked tensor by its natural-number cut
identifies its Kraus map with the actual ordered interval. -/
theorem mapLM_block_cast_eq_channelInterval (A : VaryingBondChain d D N)
    {ℓ : Fin M → ℕ} (hN : ∑ j, ℓ j = N) (k : Fin M) :
    Kraus.mapLM (fun s =>
      (rectangularBlockTensor A hN k s).submatrix id
        (Fin.cast (blockBondDim_length A hN k))) =
      Matrix.channelInterval (siteTransferAt A) (blockOffset ℓ k.val)
        (blockOffset ℓ k.val + ℓ k) (Nat.le_add_right _ _) := by
  refine Eq.trans ?_ (rectangularTransfer_block_eq_channelInterval A hN k)
  have ht (s : Fin (ℓ k) → Fin d) :
      (rectangularBlockTensor A hN k s).submatrix id
          (Fin.cast (blockBondDim_length A hN k)) =
        Kraus.Chain.eval (fun _ => Fin d) (fun i => Fin (blockBondDim A ℓ k i))
          (rectangularBlockSites A hN k) s := by
    ext x y
    rfl
  simp_rw [ht]
  exact Kraus.Chain.mapLM_eval (fun _ => Fin d)
    (fun i => Fin (blockBondDim A ℓ k i)) (rectangularBlockSites A hN k)

end VaryingBondChain

end

section

open Matrix MPSTensor MPSPreparation Fin.NatCast
open scoped BigOperators ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace VaryingBondChain

variable {d D N : ℕ} [NeZero N]

/-- Local rectangular Choi minorization derives actual bond references and a uniform
block estimate. The Choi denominator is the actual input dimension of each window.
No interval mixing rate or compatible reference family is supplied as an assumption. -/
theorem exists_rectangular_block_mixing_of_window_domination (A : VaryingBondChain d D N)
    (hD : ∀ i, 0 < A.bondDim i)
    (hA : ∀ i, IsChannel (Kraus.mapLM (A.tensor i)))
    (s : ℕ) (hs : 0 < s) (η : ℝ) (hη : η ≤ 1)
    (hwindow : ∀ a (_ha : a + s ≤ N),
      ∃ τ : Matrix (Fin (bondDimAt A a)) (Fin (bondDimAt A a)) ℂ,
        τ.PosSemidef ∧ τ.trace = 1 ∧
        ChoiRectangular.choiMatrix
          (Matrix.channelInterval (siteTransferAt A) a (a + s) (Nat.le_add_right a s)) ≥
            ((η : ℂ) / bondDimAt A (a + s)) •
              (τ ⊗ₖ (1 : Matrix (Fin (bondDimAt A (a + s)))
                (Fin (bondDimAt A (a + s))) ℂ))) :
    ∃ σ : ∀ i : Fin N, Matrix (Fin (A.bondDim i)) (Fin (A.bondDim i)) ℂ,
      (∀ i, (σ i).PosSemidef ∧ (σ i).trace = 1) ∧
      ∀ {M : ℕ} (ℓ : Fin M → ℕ) (hN : ∑ j, ℓ j = N) (j : Fin M) (_hj : 0 < ℓ j),
        ‖Matrix.linearMapMatrix (Kraus.mapLM (rectangularBlockTensor A hN j) -
          Matrix.tracePrepareMap (α := Fin (rightBond A ℓ j))
            (β := Fin (blockBondDim A ℓ j 0))
            (σ (blockOffset ℓ j.val : Fin N)))‖ ≤
          2 * D * (1 - η) ^ (ℓ j / s) := by
  classical
  obtain ⟨ρ, hρ, _hcyc, htransport⟩ := exists_compatible_actual_densities A hD hA
  let σ (i : Fin N) := Matrix.equivReindexMap (finCongr (bondDimAt_val A i))
    (ρ i.val i.isLt.le)
  have hσ (i : Fin N) : (σ i).PosSemidef ∧ (σ i).trace = 1 := by
    have hC := Matrix.equivReindexMap_isChannel (finCongr (bondDimAt_val A i))
    exact ⟨hC.map_posSemidef (hρ i.val i.isLt.le).1,
      (hC.tp _).trans (hρ i.val i.isLt.le).2⟩
  have hσcut (a : ℕ) (ha : a < N) : σ (a : Fin N) = ρ a ha.le := by
    ext x y
    have hi : (a : Fin N) = ⟨a, ha⟩ := Fin.ext (Nat.mod_eq_of_lt ha)
    exact Matrix.entry_eq_of_heq (fun i => σ i) hi
      (x' := Fin.cast (congrArg A.bondDim hi) x)
      (y' := Fin.cast (congrArg A.bondDim hi) y)
      ((Fin.heq_ext_iff (congrArg A.bondDim hi)).2 rfl)
      ((Fin.heq_ext_iff (congrArg A.bondDim hi)).2 rfl)
  refine ⟨σ, hσ, fun {M} ℓ hN j hj => ?_⟩
  have hbound : blockOffset ℓ j.val + ℓ j ≤ N := by
    have h := blockOffset_mono ℓ j.isLt
    rw [blockOffset_of_le ℓ le_rfl, hN, blockOffset_succ ℓ j] at h
    exact h
  have hstart : blockOffset ℓ j.val < N := by omega
  have hm := Matrix.norm_linearMapMatrix_channelInterval_sub_transport_le_of_window_domination
    (siteTransferAt A) N s hs η hη (fun i _ => hD (i : Fin N))
    (fun i _ => siteTransferAt_isChannel A hA i) hwindow
    (blockOffset ℓ j.val) (blockOffset ℓ j.val + ℓ j) (Nat.le_add_right _ _) hbound
    (ρ _ hbound) (hρ _ hbound).1 (hρ _ hbound).2
  rw [htransport, ← hσcut _ hstart, Nat.add_sub_cancel_left] at hm
  have hcast := Matrix.norm_linearMapMatrix_sub_tracePrepareMap_finCast
    rfl (blockBondDim_length A hN j) (rectangularBlockTensor A hN j)
    (σ (blockOffset ℓ j.val : Fin N))
  have hnorm :
      ‖Matrix.linearMapMatrix (Matrix.channelInterval (siteTransferAt A)
          (blockOffset ℓ j.val) (blockOffset ℓ j.val + ℓ j) (Nat.le_add_right _ _) -
        Matrix.tracePrepareMap (α := Fin (bondDimAt A (blockOffset ℓ j.val + ℓ j)))
          (β := Fin (bondDimAt A (blockOffset ℓ j.val)))
          (σ (blockOffset ℓ j.val : Fin N)))‖ =
      ‖Matrix.linearMapMatrix (Kraus.mapLM (rectangularBlockTensor A hN j) -
        Matrix.tracePrepareMap (α := Fin (rightBond A ℓ j))
            (β := Fin (blockBondDim A ℓ j 0))
          (σ (blockOffset ℓ j.val : Fin N)))‖ := by
    simp only [Fin.cast_refl] at hcast
    rw [mapLM_block_cast_eq_channelInterval] at hcast
    exact hcast
  rw [← hnorm]
  refine hm.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (bondDimAt_le A _)) (by norm_num))
    (pow_nonneg (sub_nonneg.mpr hη) _)

end VaryingBondChain

end
