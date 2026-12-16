/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.MatrixAlgebra.MatrixFamilyAction
import QICLean.Kraus.IrreducibleAction
import TNLean.MPS.CanonicalForm.Definitions
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.FundamentalTheorem.Compression.AdmissibleBlock
import TNLean.MPS.FundamentalTheorem.Arbitrary.Basic
import TNLean.MPS.FundamentalTheorem.WordModule.Flag
import TNLean.MPS.FundamentalTheorem.Compression.MultiBlock
import TNLean.MPS.FundamentalTheorem.Compression.MultiBlockTrace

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
    Nonempty (FlagData M S C) := by
  suffices key : ∀ n : ℕ, ∀ (M : Type u) [AddCommGroup M] [Module ℂ M]
      [Module (WordAlgebra (Fin d)) M]
      [IsScalarTower ℂ (WordAlgebra (Fin d)) M] [FiniteDimensional ℂ M] (S : Finset ι),
      Module.finrank ℂ M = n → (∀ s ∈ S, Matrix.IsIrreducibleAction (C s)) →
      (∀ s ∈ S, ∃ i, C s i ≠ 0) →
      (∀ w : List (Fin d), w ≠ [] →
        traceWord M w = ∑ s ∈ S, Matrix.trace (Kraus.evalWord (C s) w)) →
      Nonempty (FlagData M S C) from key _ M S rfl hirr hlet htr
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ _ _ _ _ S hn hirr hlet htr
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · -- trivial module: no slots, since the sum of the characters vanishes
    have : Subsingleton M := Module.finrank_zero_iff.1 hn
    have hS : S = ∅ := by
      refine eq_empty_of_isIrreducibleAction_of_forall_sum_trace_evalWord_eq_zero hirr hlet
        fun w hw => ?_
      rw [← htr w hw, traceWord_def, Subsingleton.elim (Algebra.lsmul ℂ ℂ M (ofWord w)) 0, map_zero]
    subst hS
    exact ⟨FlagData.ofSubsingleton⟩
  -- nontrivial module: choose a maximal invariant subspace
  have : Nontrivial M := Module.nontrivial_of_finrank_pos (hn ▸ hpos)
  have : IsNoetherian (WordAlgebra (Fin d)) M := isNoetherian_of_tower ℂ inferInstance
  obtain ⟨K, hK, -⟩ :=
    (eq_top_or_exists_le_coatom (⊥ : Submodule (WordAlgebra (Fin d)) M)).resolve_left bot_ne_top
  have : IsSimpleModule (WordAlgebra (Fin d)) (M ⧸ K) := (isSimpleModule_iff_isCoatom).2 hK
  have : FiniteDimensional ℂ K :=
    Module.Finite.of_injective (K.subtype.restrictScalars ℂ) K.subtype_injective
  have hlt : Module.finrank ℂ K < n := by
    rw [← hn,
      ← ((Submodule.restrictScalarsEquiv ℂ (WordAlgebra (Fin d)) M K).restrictScalars ℂ).finrank_eq]
    exact Submodule.finrank_lt fun h => hK.1 ((Submodule.restrictScalars_eq_top_iff ℂ _ _).1 h)
  have hadd := traceWord_eq_add_quotient K
  by_cases hQ : ∃ (i : Fin d) (q : M ⧸ K), (ofWord [i] : WordAlgebra (Fin d)) • q ≠ 0
  · -- the quotient is one of the blocks, which are simple modules by admissibility
    obtain ⟨s₀, hs₀, ⟨e⟩⟩ := exists_linearEquiv_wordModule_of_isSimpleModule_quotient M K hQ S C
      (fun s hs => (isIrreducibleAction_and_pos_iff_isSimpleModule (C s)).1
        ⟨hirr s hs, dim_pos_of_exists_ne_zero (hlet s hs)⟩) htr
    have htrK : ∀ w : List (Fin d), w ≠ [] →
        traceWord K w = ∑ s ∈ S.erase s₀, Matrix.trace (Kraus.evalWord (C s) w) := by
      intro w hw
      rw [Finset.sum_erase_eq_sub hs₀, ← htr w hw, hadd w, traceWord_congr e,
        traceWord_wordModule, add_sub_cancel_right]
    obtain ⟨F⟩ := ih _ hlt K (S.erase s₀) rfl (fun s hs => hirr s (Finset.mem_of_mem_erase hs))
      (fun s hs => hlet s (Finset.mem_of_mem_erase hs)) htrK
    rw [← Finset.insert_erase hs₀]
    exact ⟨F.extendMatched K s₀ (Finset.notMem_erase s₀ S) e⟩
  · -- the quotient is a zero module
    simp only [not_exists, not_not] at hQ
    have hfin : Module.finrank ℂ (M ⧸ K) = 1 :=
      finrank_eq_one_of_isSimpleModule_of_forall_smul_eq_zero hQ
    have hQw : ∀ w : List (Fin d), w ≠ [] → traceWord (M ⧸ K) w = 0 := fun _ hw =>
      traceWord_eq_zero_of_forall_ofWord_smul_eq_zero (n := 1) (fun w hw x => by
        obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hw
        exact hQ i x) hw
    have htrK : ∀ w : List (Fin d), w ≠ [] →
        traceWord K w = ∑ s ∈ S, Matrix.trace (Kraus.evalWord (C s) w) := by
      intro w hw
      rw [← htr w hw, hadd w, hQw w hw, add_zero]
    obtain ⟨F⟩ := ih _ hlt K S rfl hirr hlet htrK
    exact ⟨F.extendZero K hfin hQ⟩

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
    exact exists_smul_apply_ne_zero (exists_ne_zero_of_isNormal (data.blocks_normal k).isNormal)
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
      exact exists_ne_zero_of_isNormal (hC s hs)) B htr
  exact ⟨P⟩

end MPSTensor

end AsymmetricCorollary
