/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Compression.LabelledFlag
public import TNLean.MPS.Operator.Fusion.ZipperUniqueness
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TNLean.MPS.FundamentalTheorem.Compression.AdmissibleBlock
public import TNLean.MPS.FundamentalTheorem.WordModule.Flag
import QICLean.Kraus.IrreducibleAction
import TNLean.MPS.FundamentalTheorem.Compression.MultiBlockTrace
import TNLean.MPS.FundamentalTheorem.Arbitrary.Basic
import TNLean.MPS.CanonicalForm.NormalBlocks.IrreducibleDecomposition
import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor
import TNLean.MPS.FundamentalTheorem.WordModule.GaugeWordModule
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Topology.GDelta.MetrizableSpace
import QICLean.Algebra.Combinatorics.FinSum
import TNLean.MPS.Tensor.Words.TracePairing

/-!
# The fundamental theorem for arbitrary tensors

Every tensor has a reduction onto a finite family of admissible tensors: in a suitable basis of
the bond space its letters are block upper triangular, with the members of the family and
one-dimensional zero blocks on the diagonal. Two tensors, of any bond dimensions and in no canonical
form, generate the same periodic states at every positive length exactly when they have
reductions onto one family, and the states determine this family up to order and gauge.

The alphabet is any finite type, so the theorem applies to matrix product states and, with pairs
of letters, to matrix product operators; the consequences for products of operators are in
`TNLean.MPS.FundamentalTheorem.OperatorProduct.MultiBlockFusion`.

## Main results

* `MPSTensor.nonempty_multiBlockCompression_iff`: a tensor has a reduction onto an admissible
  family exactly when its word traces are the sums of those of the family.
* `MPSTensor.exists_isAdmissible_multiBlockCompression`: every tensor has a reduction.
* `MPSTensor.sameMPV₂Pos_iff_exists_multiBlockCompression`: the fundamental theorem.
* `MPSTensor.MultiBlockCompression.z_sub_z_eq_and_exists_equiv_isGaugeRelated_of_sameMPV₂Pos`:
  uniqueness of the family.
-/

@[expose] public section

open MPTensor

namespace MPSTensor

variable {α : Type*} {DB DB' : ℕ}

/-- **Existence of a reduction.** A tensor has a reduction onto a finite family of admissible
tensors if and only if its word traces on nonempty words are the sums of those of the family. The
reduction then has `D_B - ∑_s D_s` zero blocks, by `MultiBlockCompression.dim_eq`. -/
theorem nonempty_multiBlockCompression_iff {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {D : ι → ℕ} {C : ∀ s, MPTensor α (Fin (D s))}
    (hC : ∀ s ∈ S, IsAdmissible (C s)) {B : MPTensor α (Fin DB)} :
    Nonempty (MultiBlockCompression B S C) ↔ ∀ w : List α, w ≠ [] →
      (Kraus.evalWord B w).trace = ∑ s ∈ S, (Kraus.evalWord (C s) w).trace := by
  refine ⟨fun ⟨P⟩ => P.trace_evalWord_eq_sum, fun htr => ?_⟩
  obtain ⟨F⟩ := exists_flagData_of_isSimpleModule (M := B.WordModule) C
    (fun s hs => (hC s hs).isSimpleModule)
    (fun s hs => exists_ofWord_smul_ne_zero_of_exists_ne_zero (hC s hs).2)
    fun w hw => by rw [traceWord_wordModule]; exact htr w hw
  exact ⟨F.toMultiBlockCompression⟩

/-- **Every tensor has a reduction** onto a finite family of admissible tensors. -/
theorem exists_isAdmissible_multiBlockCompression [Finite α] (B : MPTensor α (Fin DB)) :
    ∃ (r : ℕ) (D : Fin r → ℕ) (C : ∀ k, MPTensor α (Fin (D k))),
      (∀ k, IsAdmissible (C k)) ∧ Nonempty (MultiBlockCompression B Finset.univ C) := by
  have := Fintype.ofFinite α
  obtain ⟨r, D, C, hirr, hne, -, hsame, -⟩ := exists_irreducible_blockDecomp_nonzeroBlocks B
  have hC : ∀ k, IsAdmissible (C k) := fun k =>
    ⟨(Kraus.isIrreducibleAction_iff_isIrreducibleFamily _).2 (hirr k), hne k⟩
  refine ⟨r, D, C, hC, (nonempty_multiBlockCompression_iff fun k _ => hC k).2 fun w hw => ?_⟩
  rw [hsame.trace_evalWord w hw]
  simpa [mpv, coeff, List.ofFn_get] using
    mpv_toTensorFromBlocks_eq_sum (α := α) (fun _ : Fin r => (1 : ℂ)) C w.get

/-- **The fundamental theorem for arbitrary tensors.** Two tensors generate the same states at
every positive length if and only if they have reductions onto one finite family of admissible
tensors. -/
theorem sameMPV₂Pos_iff_exists_multiBlockCompression [Finite α] {B : MPTensor α (Fin DB)}
    {B' : MPTensor α (Fin DB')} :
    SameMPV₂Pos B B' ↔
      ∃ (r : ℕ) (D : Fin r → ℕ) (C : ∀ k, MPTensor α (Fin (D k))),
        (∀ k, IsAdmissible (C k)) ∧ Nonempty (MultiBlockCompression B Finset.univ C) ∧
          Nonempty (MultiBlockCompression B' Finset.univ C) := by
  constructor
  · intro h
    obtain ⟨r, D, C, hC, ⟨P⟩⟩ := exists_isAdmissible_multiBlockCompression B
    exact ⟨r, D, C, hC, ⟨P⟩, (nonempty_multiBlockCompression_iff fun k _ => hC k).2
      fun w hw => (h.trace_evalWord w hw).symm.trans (P.trace_evalWord_eq_sum w hw)⟩
  · rintro ⟨r, D, C, -, ⟨P⟩, ⟨Q⟩⟩
    exact sameMPV₂Pos_iff_forall_trace_evalWord_eq.2 fun w hw =>
      (P.trace_evalWord_eq_sum w hw).trans (Q.trace_evalWord_eq_sum w hw).symm

namespace MultiBlockCompression

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {D : ι → ℕ} {D' : κ → ℕ}
  {S : Finset ι} {S' : Finset κ} {C : ∀ s, MPTensor α (Fin (D s))}
  {C' : ∀ t, MPTensor α (Fin (D' t))} {B : MPTensor α (Fin DB)} {B' : MPTensor α (Fin DB')}

/-- **The family is determined by the states.** If `B` has a reduction onto an admissible family
`(C_s)_{s ∈ S}` with `z` zero blocks, `B'` has one onto an admissible family `(C'_t)_{t ∈ S'}` with
`z'` zero blocks, and `B` and `B'` generate the same states, then `z - z' = D_B - D_{B'}` and a
bijection `S ≃ S'` pairs gauge related blocks. -/
theorem z_sub_z_eq_and_exists_equiv_isGaugeRelated_of_sameMPV₂Pos
    (P : MultiBlockCompression B S C) (Q : MultiBlockCompression B' S' C')
    (hC : ∀ s ∈ S, IsAdmissible (C s)) (hC' : ∀ t ∈ S', IsAdmissible (C' t))
    (h : SameMPV₂Pos B B') :
    (P.z : ℤ) - Q.z = (DB : ℤ) - DB' ∧
      ∃ τ : {s // s ∈ S} ≃ {t // t ∈ S'}, ∀ s, IsGaugeRelated (C s.val) (C' (τ s).val) := by
  obtain ⟨τ, hτ⟩ := exists_equiv_isGaugeRelated_of_sum_trace_eq
    (A := fun s : {s // s ∈ S} => C s.val) (A' := fun t : {t // t ∈ S'} => C' t.val)
    (fun s => hC _ s.property) (fun t => hC' _ t.property) fun w hw => by
      rw [Finset.sum_coe_sort S fun s => (Kraus.evalWord (C s) w).trace,
        Finset.sum_coe_sort S' fun t => (Kraus.evalWord (C' t) w).trace,
        ← P.trace_evalWord_eq_sum w hw, ← Q.trace_evalWord_eq_sum w hw, h.trace_evalWord w hw]
  refine ⟨?_, τ, hτ⟩
  have hD : ∑ s ∈ S, D s = ∑ t ∈ S', D' t := by
    rw [← Finset.sum_coe_sort S D, ← Finset.sum_coe_sort S' D']
    exact Fintype.sum_equiv τ _ _ fun s => (hτ s).dim_eq
  have := P.dim_eq
  have := Q.dim_eq
  omega

end MultiBlockCompression

end MPSTensor
