/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.MatrixAlgebra.MatrixFamilyAction
public import TNLean.MPS.CanonicalForm.Definitions
public import TNLean.MPS.FundamentalTheorem.Compression.MultiBlock
import QICLean.Kraus.IrreducibleAction
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.FundamentalTheorem.Compression.AdmissibleBlock
import TNLean.MPS.FundamentalTheorem.Arbitrary.Basic
import TNLean.MPS.FundamentalTheorem.WordModule.Flag
import TNLean.MPS.FundamentalTheorem.Compression.MultiBlockTrace
import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor
import TNLean.MPS.Tensor.Gauge.GaugeUniqueness
import TNLean.MPS.Tensor.Words.TracePairing

/-!
# Flags and reductions for admissible families

Let `(C_s)_{s ∈ S}` be a finite family of admissible tensors (irreducible, with a nonzero
letter). A finite-dimensional module over the free algebra on the letters whose word traces are
`∑_s tr C_s^w` on every nonempty word carries a labelled invariant flag for the family; in
particular a tensor `B` with these word traces has a multi-block reduction onto the family, with
`D_B - ∑_s D_s` zero blocks. The statement for normal blocks of positive bond
dimension is `exists_flagData` and `exists_multiBlockCompression_of_isNormal`; the reduction is
obtained from the flag by `FlagData.toMultiBlockCompression`.

## Main results

* `MPSTensor.exists_flagData_of_isIrreducibleAction`: the labelled invariant flag.
* `MPSTensor.exists_multiBlockCompression_z_eq_of_isIrreducibleAction`: the reduction.
-/

@[expose] public section

universe u

namespace MPSTensor

open WordAlgebra

variable {d : ℕ} {ι : Type*}

/-- **Existence of a flag for admissible blocks**. A
finite-dimensional module whose word traces are the sums of the word traces of a finite family of
admissible tensors on every nonempty word has a labelled invariant flag for that family. -/
theorem exists_flagData_of_isIrreducibleAction {S : Finset ι} {D : ι → ℕ}
    (C : ∀ s, MPSTensor d (D s)) (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction (C s))
    (hlet : ∀ s ∈ S, ∃ i, C s i ≠ 0)
    (M : Type u) [AddCommGroup M] [Module ℂ M] [Module (WordAlgebra (Fin d)) M]
    [IsScalarTower ℂ (WordAlgebra (Fin d)) M] [FiniteDimensional ℂ M]
    (htr : ∀ w : List (Fin d), w ≠ [] →
      traceWord M w = ∑ s ∈ S, Matrix.trace (Kraus.evalWord (C s) w)) :
    Nonempty (FlagData M S C) :=
  exists_flagData_of_isSimpleModule C
    (fun s hs => (isIrreducibleAction_and_pos_iff_isSimpleModule (C s)).mp
      ⟨hirr s hs, dim_pos_of_exists_ne_zero (hlet s hs)⟩)
    (fun s hs => exists_ofWord_smul_ne_zero_of_exists_ne_zero (hlet s hs)) M htr

/-- **Existence of a reduction for admissible blocks**. A
tensor `B` whose word traces are the sums of the word traces of a finite family of admissible
tensors on every nonempty word has a multi-block reduction onto that family, with
`D_B - ∑_s D_s` zero blocks. -/
theorem exists_multiBlockCompression_z_eq_of_isIrreducibleAction [DecidableEq ι] {DB : ℕ}
    (S : Finset ι) {D : ι → ℕ} (C : ∀ s, MPSTensor d (D s))
    (hirr : ∀ s ∈ S, Matrix.IsIrreducibleAction (C s)) (hlet : ∀ s ∈ S, ∃ i, C s i ≠ 0)
    (B : MPSTensor d DB)
    (htr : ∀ w : List (Fin d), w ≠ [] →
      Matrix.trace (Kraus.evalWord B w) = ∑ s ∈ S, Matrix.trace (Kraus.evalWord (C s) w)) :
    ∃ P : MultiBlockCompression B S C, P.z = DB - ∑ s ∈ S, D s := by
  obtain ⟨F⟩ := exists_flagData_of_isIrreducibleAction C hirr hlet B.WordModule
    fun w hw => by rw [traceWord_wordModule]; exact htr w hw
  refine ⟨F.toMultiBlockCompression, ?_⟩
  have := F.toMultiBlockCompression.dim_eq
  omega

end MPSTensor

/-! ## The asymmetric fundamental theorem as a corollary -/

section AsymmetricCorollary

open MPTensor

namespace MPSTensor

variable {d DB : ℕ}

/-- The word traces of a tensor in canonical form are the sums of the word traces of its
weighted blocks (`mpv_eq_sum_weight_pow`). -/
private theorem trace_evalWord_eq_sum_smul_blocks {D : ℕ} {B' : MPSTensor d D}
    (data : CanonicalFormData B') {w : List (Fin d)} (hw : w ≠ []) :
    Matrix.trace (Kraus.evalWord B' w) =
      ∑ k, Matrix.trace (Kraus.evalWord (data.weights k • data.blocks k) w) := by
  have h := data.mpv_eq_sum_weight_pow (List.length_pos_iff.2 hw) w.get
  simp only [mpv_eq, coeff_eq, List.ofFn_get] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show data.weights k • data.blocks k = fun i => data.weights k • data.blocks k i from rfl,
    Kraus.evalWord_smul, Matrix.trace_smul, smul_eq_mul]

/-- **One tensor in canonical form**. If `B'` is in the canonical form of
arXiv:1606.00608 with normal blocks `A_k` and nonzero weights `μ_k`, a tensor `B` has the same
states as `B'` if and only if `B` has a multi-block reduction onto `(μ_k A_k)_k`; it then has `D_B -
∑_k D_k` zero blocks. -/
theorem _root_.MPTensor.CanonicalFormData.sameMPV₂Pos_iff_exists_multiBlockCompression_z_eq
    {D : ℕ}
    {B' : MPSTensor d D} (data : CanonicalFormData B') (B : MPSTensor d DB) :
    SameMPV₂Pos B B' ↔
      ∃ P : MultiBlockCompression (D := data.dim) B Finset.univ
          (fun k => data.weights k • data.blocks k),
        P.z = DB - ∑ k, data.dim k := by
  have hirr : ∀ k ∈ (Finset.univ : Finset (Fin data.r)),
      Matrix.IsIrreducibleAction (data.weights k • data.blocks k) := fun k _ =>
    isIrreducibleAction_smul ((Kraus.isIrreducibleAction_iff_isIrreducibleFamily _).2
      (data.blocks_normal k).no_invariant_proj) (data.weights_ne_zero k)
  have hlet : ∀ k ∈ (Finset.univ : Finset (Fin data.r)),
      ∃ i, (data.weights k • data.blocks k) i ≠ 0 := fun k _ => by
    have : NeZero (data.dim k) := ⟨(data.dim_pos k).ne'⟩
    exact exists_smul_apply_ne_zero
      (exists_apply_ne_zero_of_isNormal (data.blocks_normal k).isNormal)
      (data.weights_ne_zero k)
  refine ⟨fun h => ?_, fun ⟨P, _⟩ => ?_⟩
  · exact exists_multiBlockCompression_z_eq_of_isIrreducibleAction Finset.univ _ hirr hlet B
      fun w hw => (h.trace_evalWord w hw).trans (trace_evalWord_eq_sum_smul_blocks data hw)
  · exact sameMPV₂Pos_iff_forall_trace_evalWord_eq.2 fun w hw =>
      (P.trace_evalWord_eq_sum w hw).trans (trace_evalWord_eq_sum_smul_blocks data hw).symm

/-- **Existence for normal blocks**. For a finite family of normal tensors
`C_s` of positive bond dimensions, the word traces of `B` are `∑_s tr C_s^w` on every nonempty
word if and only if `B` has a multi-block reduction onto the family. -/
theorem forall_trace_evalWord_eq_sum_iff_nonempty_multiBlockCompression_of_isNormal {ι : Type*}
    [DecidableEq ι] (S : Finset ι) {D : ι → ℕ} (C : ∀ s, MPSTensor d (D s))
    (hC : ∀ s ∈ S, Kraus.IsNormal (C s)) (hD : ∀ s ∈ S, 0 < D s) (B : MPSTensor d DB) :
    (∀ w : List (Fin d), w ≠ [] →
        Matrix.trace (Kraus.evalWord B w) = ∑ s ∈ S, Matrix.trace (Kraus.evalWord (C s) w)) ↔
      Nonempty (MultiBlockCompression B S C) := by
  refine ⟨fun htr => ?_, fun ⟨P⟩ => P.trace_evalWord_eq_sum⟩
  obtain ⟨P, -⟩ := exists_multiBlockCompression_z_eq_of_isIrreducibleAction S C
    (fun s hs => isIrreducibleAction_of_isNormal (C s) (hC s hs) (hD s hs))
    (fun s hs => by
      have : NeZero (D s) := ⟨(hD s hs).ne'⟩
      exact exists_apply_ne_zero_of_isNormal (hC s hs)) B htr
  exact ⟨P⟩

end MPSTensor

end AsymmetricCorollary
