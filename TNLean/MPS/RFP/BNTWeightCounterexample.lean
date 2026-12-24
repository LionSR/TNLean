/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNTPresentation.Examples
public import TNLean.MPS.CanonicalForm.Correlation.ZeroCorrelationLength
public import TNLean.MPS.CanonicalForm.BNTPresentation.LeftCanonical
import QICLean.Kraus.Transfer
import TNLean.MPS.RFP.BoundaryClosure
import TNLean.MPS.Transfer.Spectrum.MPVOverlapTrace

/-!
# Raw BNT weights obstruct the unrestricted pure ZCL equivalence

The proof of arXiv:1606.00608, Theorem `TheoremZCLPure`, passes at lines
1248--1251 from non-idempotence of the full transfer operator to
non-idempotence of one normal basis tensor.  This implication fails for the
two-layer BNT display: raw copy weights can make the assembled transfer
non-idempotent even when the unique normal basis tensor has idempotent transfer.

The concrete example below uses one physical letter, the scalar normal basis
tensor `scalarUnitTensor`, and the two raw copy weights `1` and `1/2` from
`SectorBNT.Examples.halvedDecomp`.  Its physical Hilbert space is
one-dimensional, so all physical correlations are independent of separation;
there are no distinct BNT sectors, so local orthogonality is automatic.  The
assembled transfer is nevertheless not idempotent.

See `docs/paper-gaps/cpsv16_pure_zcl_raw_weight_counterexample.tex`.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators
open Filter Topology

namespace MPSTensor

/-- The canonical assembly of the one-letter tensor with raw BNT copy weights
`1` and `1/2`.

This is the two-layer tensor associated with `halvedDecomp scalarUnitTensor`
from CPSV16 equation `eq:II_ABasicTensors` (lines 271--301). -/
noncomputable def halvedWeightTensor : MPSTensor 1
    (SectorBNT.Examples.halvedDecomp (scalarUnitTensor (α := Fin 1))).totalDim :=
  (SectorBNT.Examples.halvedDecomp (scalarUnitTensor (α := Fin 1))).toTensor

/-- The counterexample tensor is literally the canonical assembly of its
raw-weight BNT decomposition, not merely an equivalent MPV family.

This records the canonical-form premise of CPSV16, Theorem 3.8. -/
theorem halvedWeightTensor_eq_halvedDecomp_toTensor :
    halvedWeightTensor =
      (SectorBNT.Examples.halvedDecomp (scalarUnitTensor (α := Fin 1))).toTensor := rfl

private lemma scalarUnitTensor_mpv {N : ℕ} (σ : Fin N → Fin 1) :
    mpv scalarUnitTensor σ = 1 := by
  simp [mpv, scalarUnitTensor_evalWord, Matrix.trace]

/-- The matrix-product-vector coefficient of the raw-weight canonical assembly.

This is the length-`N` coefficient of the example testing the unrestricted
implication in CPSV16, Theorem `TheoremZCLPure` (lines 1248--1251). -/
theorem halvedWeightTensor_mpv {N : ℕ} (σ : Fin N → Fin 1) :
    mpv halvedWeightTensor σ = 1 + (1 / 2 : ℂ) ^ N := by
  rw [halvedWeightTensor]
  rw [(SectorBNT.Examples.halvedDecomp (scalarUnitTensor (α := Fin 1))).mpv_toTensor_eq_sum_sectors]
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  rw [scalarUnitTensor_mpv]
  simp only [mul_one]
  change (if (0 : Fin 2) = 0 then 1 else 1 / 2) ^ N +
      (if (1 : Fin 2) = 0 then 1 else 1 / 2) ^ N =
    1 + (1 / 2 : ℂ) ^ N
  norm_num

/-- A tensor with one physical letter has correlations independent of distance. -/
private theorem isPhysicalCID_one {D : ℕ} (A : MPSTensor 1 D) :
    IsPhysicalCID A :=
  isPhysicalCID_of_commute A A (fun i j ↦ by rw [Subsingleton.elim i j]) (fun _ ↦ 1)
    fun _ _ σ ↦ by simp [groundSpaceMap_apply, mpv_eq, coeff_eq]

/-- The raw-weight decomposition of `halvedWeightTensor` is a presentation of its
assembled tensor in left-canonical gauge (arXiv:1606.00608, lines 281--301). -/
theorem halvedWeightTensor_isLeftCanonicalBNTPresentation :
    IsLeftCanonicalBNTPresentation
      (SectorBNT.Examples.halvedDecomp (scalarUnitTensor (α := Fin 1))) := by
  refine ⟨⟨Nat.one_pos, fun _ _ _ => rfl, fun _ => scalarUnitTensor_isNormalTensor, ?_⟩, ?_⟩
  · refine ⟨0, ?_⟩
    intro N hN
    apply LinearIndependent.of_subsingleton (i := (0 : Fin 1))
    intro hzero
    have h := congrArg
      (fun v : MPVSpace (Fin 1) N => v (fun _ : Fin N => (0 : Fin 1))) hzero
    have : (1 : ℂ) = 0 := by
      simp [mpv, scalarUnitTensor_evalWord, Matrix.trace] at h
    exact one_ne_zero this
  · intro j
    simp [IsLeftCanonical, Kraus.IsTP, scalarUnitTensor]

/-- `halvedWeightTensor` realizes the MPV family of the raw-weight
decomposition `halvedDecomp scalarUnitTensor` at every length. -/
theorem halvedWeightTensor_sameMPV_halvedDecomp :
    SameMPV halvedWeightTensor
      (SectorBNT.Examples.halvedDecomp (scalarUnitTensor (α := Fin 1))).toTensor :=
  fun _ _ => rfl

private theorem halvedWeightTensor_isBasisOfNormalTensors :
    IsBasisOfNormalTensors halvedWeightTensor
      (fun _ : Fin 1 => ⟨1, scalarUnitTensor⟩) := by
  refine {
    blocks_normal := fun _ => scalarUnitTensor_isNormalTensor
    spans_mpv := by
      intro N _hN
      refine ⟨fun _ => 1 + (1 / 2 : ℂ) ^ N, ?_⟩
      intro σ
      rw [halvedWeightTensor_mpv σ]
      simp [mpv, scalarUnitTensor_evalWord, Matrix.trace]
    eventually_li := by
      exact halvedWeightTensor_isLeftCanonicalBNTPresentation.eventually_li }

/-- The concrete raw-weight tensor satisfies the pure-state ZCL
premises of arXiv:1606.00608, Definitions 3.3, 3.5, and 3.6. -/
theorem halvedWeightTensor_isPhysicalBNTZCL :
    IsPhysicalBNTZCL halvedWeightTensor (fun _ : Fin 1 => scalarUnitTensor) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using halvedWeightTensor_isBasisOfNormalTensors
  · exact isPhysicalCID_one halvedWeightTensor
  · intro j k hjk
    exact absurd (Subsingleton.elim j k) hjk

/-- The concrete raw-weight tensor is not a renormalization fixed point: the trace of the powers of
an idempotent transfer map is constant, whereas the squared norm $(1+2^{-N})^2$ of the vector on
$N$ sites is not. This is the failure missed at arXiv:1606.00608, lines 1248--1251. -/
theorem halvedWeightTensor_not_isTransferIdempotent :
    ¬ IsTransferIdempotent halvedWeightTensor := by
  intro hRFP
  have : NeZero (SectorBNT.Examples.halvedDecomp (scalarUnitTensor (α := Fin 1))).totalDim :=
    ⟨by simp [SectorDecomposition.totalDim_eq_sum]⟩
  have h (N : ℕ) : LinearMap.trace ℂ _ (Kraus.mapLM halvedWeightTensor ^ N) =
      (1 + (1 / 2 : ℂ) ^ N) ^ 2 := by
    rw [← Kraus.mixedMapLM_self, trace_mixedMapLM_rect_pow_eq_mpvOverlap, mpvOverlap]
    simp only [halvedWeightTensor_mpv]
    simp [sq]
  have h12 := (h 1).symm.trans (.trans (by rw [pow_one, pow_two, hRFP]) (h 2))
  norm_num at h12

/-- The tensor `halvedWeightTensor` is a counterexample to the unrestricted
pure-state zero-correlation-length equivalence asserted in arXiv:1606.00608,
Theorem `TheoremZCLPure`.  It is exactly the tensor assembled from its BNT
canonical form and satisfies the physical zero-correlation-length
conditions, but it is not a renormalization fixed point.  The source proof's
inference at lines 1248--1251 misses the eigenvalues introduced by raw copy
weights. -/
theorem halvedWeightTensor_counterexample_to_unrestricted_zcl_iff_rfp :
    IsLeftCanonicalBNTPresentation
      (SectorBNT.Examples.halvedDecomp (scalarUnitTensor (α := Fin 1))) ∧
      halvedWeightTensor =
        (SectorBNT.Examples.halvedDecomp (scalarUnitTensor (α := Fin 1))).toTensor ∧
      SameMPV halvedWeightTensor
        (SectorBNT.Examples.halvedDecomp (scalarUnitTensor (α := Fin 1))).toTensor ∧
      IsPhysicalBNTZCL halvedWeightTensor (fun _ : Fin 1 => scalarUnitTensor) ∧
      ¬ IsTransferIdempotent halvedWeightTensor :=
  ⟨halvedWeightTensor_isLeftCanonicalBNTPresentation,
    halvedWeightTensor_eq_halvedDecomp_toTensor,
    halvedWeightTensor_sameMPV_halvedDecomp,
    halvedWeightTensor_isPhysicalBNTZCL,
    halvedWeightTensor_not_isTransferIdempotent⟩

end MPSTensor
