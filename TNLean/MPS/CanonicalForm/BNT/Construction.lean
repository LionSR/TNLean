/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapNT
import TNLean.MPS.CanonicalForm.BNT.Separation
import TNLean.MPS.CanonicalForm.BNT.Basic

/-!
# Basis of normal tensors from separated block hypotheses

Auxiliary overlap-decay and linear-independence tools for already separated
finite block families. The paper-faithful two-layer sector structure of
arXiv:1606.00608, Section II (retaining repeated copies with raw coefficients
`μ_{j,q}` and multiplicities `M_j`) is represented by
`IsLeftCanonicalBNTPresentation` in the fundamental-theorem files.

## Main results

1. **`exists_ge_not_forall_mpv_eq_mul_of_blocksNotGaugePhaseEquiv_of_irreducible_TP`**:
   distinct same-dimension blocks in a separated irreducible left-canonical
   family are not proportional at arbitrarily large chain lengths.
2. **`exists_eventually_linearIndependent_of_overlap_tendsto_orthonormal`**:
   asymptotically orthonormal overlaps give eventual linear independence of the
   matrix product vectors.
3. **`cross_overlap_tendsto_zero_of_separated_normal_bnt_data`**: cross-overlap
   decay for separated irreducible left-canonical blocks. That normal tensors
   form a basis of normal tensors of their weighted direct sum exactly when they
   are gauge-phase separated is
   `isBasisOfNormalTensors_toTensorFromBlocks_iff` in
   `TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge`.

## Normalization convention

The **left-canonical** normalization condition in this file is
`∑ᵢ Aᵢ† Aᵢ = I` (equivalently, the transfer map is trace-preserving).
-/

open MPTensor

open scoped Matrix BigOperators
open Filter

namespace MPSTensor

variable {d : ℕ}

/-- Distinct same-dimension blocks in a separated irreducible trace-preserving
family are not proportional at arbitrarily large chain lengths. -/
theorem exists_ge_not_forall_mpv_eq_mul_of_blocksNotGaugePhaseEquiv_of_irreducible_TP
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPSTensor d (dim k))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : Fin d, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (α := Fin d) (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv (α := Fin d) A)
    {j k : Fin r} (hjk : j ≠ k) (hdim : dim j = dim k) (Nmin : ℕ) :
    ∃ N : ℕ, Nmin ≤ N ∧
      ¬ ∃ c : ℂ, ∀ σ : Fin N → Fin d,
        mpv (cast (congr_arg (MPSTensor d) hdim) (A j)) σ = c * mpv (A k) σ := by
  have hA_self_cast :
      Tendsto
        (fun N =>
          mpvOverlap (α := Fin d) (cast (congr_arg (MPSTensor d) hdim) (A j))
            (cast (congr_arg (MPSTensor d) hdim) (A j)) N)
        atTop (nhds (1 : ℂ)) := by
    refine (hOverlap j).congr ?_
    intro N
    unfold mpvOverlap
    apply Finset.sum_congr rfl
    intro σ _
    rw [mpv_cast_dim hdim (A j) N σ]
  exact exists_ge_not_forall_mpv_eq_mul_of_not_gaugePhaseEquiv_of_irreducible_TP
    (cast (congr_arg (MPSTensor d) hdim) (A j)) (A k)
    ((isIrreducibleFamily_cast_dim hdim (A j)).mpr (hIrr j))
    (hIrr k)
    ((leftCanonical_cast_dim hdim (A j)).mpr (hLeft j))
    (hLeft k)
    hA_self_cast (hOverlap k)
    (hBlocks j k hjk hdim) Nmin

/-- **Existential BNT linear independence from asymptotic orthonormal overlaps.**

If the self-overlaps of a finite block family tend to `1` and the cross-overlaps
of distinct blocks tend to `0`, then the MPV states are linearly independent for
every sufficiently large system size.  This is the threshold form of
`eventually_linearIndependent_of_finite_overlap_tendsto_orthonormal`. -/
lemma exists_eventually_linearIndependent_of_overlap_tendsto_orthonormal
    {α : Type*} [Fintype α] {r : ℕ} {dim : Fin r → ℕ}
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hSelf : ∀ j,
      Tendsto (fun N => mpvOverlap (α := α) (A j) (A j) N) atTop (nhds (1 : ℂ)))
    (hOff : ∀ i j, i ≠ j →
      Tendsto (fun N => mpvOverlap (α := α) (A i) (A j) N) atTop (nhds (0 : ℂ))) :
    ∃ N0 : ℕ, ∀ N > N0,
      LinearIndependent ℂ (fun j : Fin r => mpvState (α := α) (A j) N) := by
  have hOrtho := eventually_linearIndependent_of_finite_overlap_tendsto_orthonormal A hSelf hOff
  rw [Filter.Eventually] at hOrtho
  obtain ⟨N0, hN0⟩ := Filter.mem_atTop_sets.mp hOrtho
  exact ⟨N0, fun N hN => hN0 N (le_of_lt hN)⟩

/-! ### Cross-overlap decay from separated normal BNT hypotheses -/

section SeparatedNormalBNT

variable {α : Type*} [Fintype α] {r : ℕ} {dim : Fin r → ℕ}
variable {A : (k : Fin r) → MPTensor α (Fin (dim k))}

/-- Separated-hypotheses version of normal BNT cross-overlap decay.

Only irreducibility, left-canonical normalization, and the BNT non-equivalence
assumption are used. -/
theorem cross_overlap_tendsto_zero_of_separated_normal_bnt_data
    [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hBlocks : BlocksNotGaugePhaseEquiv (α := α) A)
    (j k : Fin r) (hjk : j ≠ k) :
    Tendsto (fun N => mpvOverlap (α := α) (A j) (A k) N) atTop (nhds 0) := by
  by_cases hdim : dim j = dim k
  · exact mpvOverlap_tendsto_zero_of_not_gaugePhaseEquiv_cast_left_of_irreducible_TP
      (hdim := hdim) (A := A j) (B := A k)
      (hA_irr := hIrr j)
      (hB_irr := hIrr k)
      (hA_norm := hLeft j)
      (hB_norm := hLeft k)
      (hNot := hBlocks j k hjk hdim)
  · exact mpvOverlap_tendsto_zero_of_dim_ne_of_irreducible_TP (A j) (A k)
      (hIrr j)
      (hIrr k)
      (hLeft j)
      (hLeft k)
      hdim

end SeparatedNormalBNT

end MPSTensor
