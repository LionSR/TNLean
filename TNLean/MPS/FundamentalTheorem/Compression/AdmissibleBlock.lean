/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.MatrixAlgebra.MatrixFamilyAction
public import QICLean.Kraus.Word
public import TNLean.MPS.Tensor
public import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor
import TNLean.MPS.FundamentalTheorem.WordModule.Flag
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.FreeModule.PID
import TNLean.MPS.FundamentalTheorem.WordModule.GaugeWordModule
import TNLean.MPS.FundamentalTheorem.WordModule.SimpleSeparation

/-!
# Admissible blocks

A tensor `C` of bond dimension `c` is *admissible* when it is irreducible
(`Matrix.IsIrreducibleAction C`: no subspace other than `0` and `ℂ^c` is invariant under every
letter) and some letter is nonzero (`∃ i, C i ≠ 0`); this is `MPTensor.IsAdmissible`.

This file collects the facts about admissible blocks used by the fundamental theorem for arbitrary
tensors. That a matrix commuting with every letter is a
scalar is Schur's lemma `exists_eq_smul_one_of_intertwines`; the normal case of the
irreducibility and nonzero-letter facts is `isIrreducibleAction_of_isNormal` together with
`MPSTensor.exists_apply_ne_zero_of_isNormal`.

## Main results

* `MPSTensor.eq_zero_of_forall_apply_mul_eq_zero`,
  `MPSTensor.eq_zero_of_forall_mul_apply_eq_zero`.
* `MPSTensor.exists_ne_nil_and_trace_evalWord_ne_zero`,
  `MPSTensor.exists_length_eq_and_evalWord_ne_zero`.
* `MPTensor.IsAdmissible.smul`, `MPTensor.IsAdmissible.transpose`.
* `MPSTensor.exists_equiv_isGaugeRelated_of_sum_trace_eq`: counting gauge classes.
* `MPSTensor.isIrreducibleAction_transpose_of_isIrreducibleAction`.
-/

@[expose] public section

open MPTensor

open scoped Matrix

namespace MPSTensor

open WordAlgebra

variable {α : Type*}

variable {c : ℕ} {C : MPTensor α (Fin c)}

/-- **Facts about admissible blocks**. For an admissible tensor `C`, a
`c × m` matrix `E` with `C^i E = 0` for every letter is zero. -/
theorem eq_zero_of_forall_apply_mul_eq_zero (hadm : IsAdmissible C) {m : ℕ}
    {E : Matrix (Fin c) (Fin m) ℂ} (h : ∀ i, C i * E = 0) :
    E = 0 := by
  let N : Submodule ℂ (Fin c → ℂ) := ⨅ i, LinearMap.ker (Matrix.toLin' (C i))
  have hmem : ∀ v, v ∈ N ↔ ∀ i, C i *ᵥ v = 0 := fun v => by
    simp [N, Submodule.mem_iInf]
  have hinv : Matrix.IsInvariantSubmodule C N := fun i v hv => by
    rw [(hmem v).mp hv i]
    exact N.zero_mem
  have hN : N = ⊥ := (hadm.1 N hinv).resolve_right fun htop => by
    obtain ⟨i, hi⟩ := hadm.2
    refine hi (Matrix.toLin'.map_eq_zero_iff.mp (LinearMap.ext fun v => ?_))
    simpa using (hmem v).mp (htop ▸ Submodule.mem_top) i
  ext r k
  have hcol : (fun x => E x k) ∈ N := (hmem _).2 fun i => by
    funext x
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun (h i) x) k
  rw [hN, Submodule.mem_bot] at hcol
  simpa using congrFun hcol r

/-- The transpose of an irreducible tensor is irreducible: the vectors orthogonal, for the bilinear
pairing `u ⬝ᵥ v`, to a subspace invariant under the transposed letters form a subspace invariant
under the letters, and a proper subspace has a nonzero orthogonal vector. -/
lemma isIrreducibleAction_transpose_of_isIrreducibleAction
    (hirr : Matrix.IsIrreducibleAction C) : Matrix.IsIrreducibleAction (fun i => (C i)ᵀ) := by
  classical
  intro W hW
  let W' : Submodule ℂ (Fin c → ℂ) :=
    { carrier := {v | ∀ u ∈ W, u ⬝ᵥ v = 0}
      add_mem' := fun ha hb u hu => by rw [dotProduct_add, ha u hu, hb u hu, add_zero]
      zero_mem' := fun u _ => dotProduct_zero u
      smul_mem' := fun a v hv u hu => by rw [dotProduct_smul, hv u hu, smul_zero] }
  have hmem : ∀ v, v ∈ W' ↔ ∀ u ∈ W, u ⬝ᵥ v = 0 := fun v => Iff.rfl
  have hinv : Matrix.IsInvariantSubmodule C W' := fun i v hv => (hmem _).2 fun u hu => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact (hmem v).1 hv _ (hW i u hu)
  rcases hirr W' hinv with h | h
  · refine Or.inr (eq_top_iff.2 fun x _ => ?_)
    by_contra hx
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (p := W)
      (lt_top_iff_ne_top.2 fun hW' => hx (by rw [hW']; exact Submodule.mem_top)) inferInstance
    let a : Fin c → ℂ := fun j => f (Pi.single j 1)
    have hf' : ∀ y, f y = y ⬝ᵥ a := fun y => by
      conv_lhs => rw [pi_eq_sum_univ' y]
      simp [map_sum, dotProduct, a]
    have ha : a ∈ W' := (hmem a).2 fun u hu => by
      rw [← hf']
      exact (Submodule.mem_bot ℂ).1 (hmap ▸ Submodule.mem_map_of_mem hu)
    rw [h, Submodule.mem_bot] at ha
    exact hf (LinearMap.ext fun y => by rw [hf' y, ha, dotProduct_zero, LinearMap.zero_apply])
  · refine Or.inl ((Submodule.eq_bot_iff W).2 fun u hu => funext fun j => ?_)
    have := (hmem (Pi.single j 1)).1 (h ▸ Submodule.mem_top) u hu
    simpa using this

/-- **Facts about admissible blocks**. For an admissible tensor `C`, an
`m × c` matrix `E` with `E C^i = 0` for every letter is zero. -/
theorem eq_zero_of_forall_mul_apply_eq_zero (hadm : IsAdmissible C) {m : ℕ}
    {E : Matrix (Fin m) (Fin c) ℂ} (h : ∀ i, E * C i = 0) :
    E = 0 := by
  obtain ⟨i₀, hi₀⟩ := hadm.2
  have hT := eq_zero_of_forall_apply_mul_eq_zero (C := fun i => (C i)ᵀ)
    ⟨isIrreducibleAction_transpose_of_isIrreducibleAction hadm.1,
      i₀, fun h0 => hi₀ (Matrix.transpose_eq_zero.1 h0)⟩ (E := Eᵀ) fun i => by
      rw [← Matrix.transpose_mul, h i, Matrix.transpose_zero]
  exact Matrix.transpose_eq_zero.1 hT

/-- **Admissible blocks, the character**. The character of
an admissible tensor does not vanish: some nonempty word has nonzero trace. -/
theorem exists_ne_nil_and_trace_evalWord_ne_zero (hadm : IsAdmissible C) :
    ∃ w : List α, w ≠ [] ∧ Matrix.trace (Kraus.evalWord C w) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := eq_zero_of_forall_sum_mul_trace_evalWord_eq_zero (J := Unit) (D := fun _ => c)
    (fun _ => C) (fun _ => hadm) (fun j k hjk => absurd (Subsingleton.elim j k) hjk) (fun _ => 1)
    fun w hw => by simp [hcon w hw]
  exact one_ne_zero (congrFun h1 ())

/-- **Admissible blocks, the words**. No length kills every
word of an admissible tensor: for every `n` some word of length `n` is nonzero. -/
theorem exists_length_eq_and_evalWord_ne_zero (hadm : IsAdmissible C) (n : ℕ) :
    ∃ w : List α, w.length = n ∧ Kraus.evalWord C w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hge : ∀ v : List α, n ≤ v.length → Kraus.evalWord C v = 0 := by
    intro v hv
    rw [← List.take_append_drop n v, Kraus.evalWord_append, hcon _ (List.length_take_of_le hv),
      Matrix.zero_mul]
  have hpow : ∀ (w : List α) (k : ℕ), ∃ v : List α,
      v.length = k * w.length ∧ Kraus.evalWord C v = Kraus.evalWord C w ^ k := by
    intro w k
    induction k with
    | zero => exact ⟨[], by simp, by simp⟩
    | succ k ih =>
      obtain ⟨v, hv, hv'⟩ := ih
      exact ⟨w ++ v, by rw [List.length_append, hv]; ring,
        by rw [Kraus.evalWord_append, hv', pow_succ']⟩
  obtain ⟨w, hw, htr⟩ := exists_ne_nil_and_trace_evalWord_ne_zero hadm
  obtain ⟨v, hv, hv'⟩ := hpow w n
  have hlen : n ≤ v.length := by
    rw [hv]
    exact Nat.le_mul_of_pos_right n (List.length_pos_iff.2 hw)
  have hnil : IsNilpotent (Kraus.evalWord C w) := ⟨n, by rw [← hv']; exact hge v hlen⟩
  exact htr (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero

/-- A nonzero multiple `μ C` of an irreducible tensor is irreducible. -/
theorem isIrreducibleAction_smul (hirr : Matrix.IsIrreducibleAction C) {μ : ℂ} (hμ : μ ≠ 0) :
    Matrix.IsIrreducibleAction (μ • C) := by
  intro W hW
  refine hirr W fun i v hv => ?_
  have := W.smul_mem μ⁻¹ (hW i v hv)
  rwa [Pi.smul_apply, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hμ, one_smul] at this

/-- A nonzero multiple `μ C` of an admissible tensor is admissible. -/
theorem _root_.MPTensor.IsAdmissible.smul (hadm : IsAdmissible C) {μ : ℂ} (hμ : μ ≠ 0) :
    IsAdmissible (μ • C) :=
  ⟨isIrreducibleAction_smul hadm.1 hμ, hadm.2.imp fun _ hi => smul_ne_zero hμ hi⟩

/-- The transpose of an admissible tensor is admissible. -/
theorem _root_.MPTensor.IsAdmissible.transpose (hadm : IsAdmissible C) :
    IsAdmissible fun i => (C i)ᵀ :=
  ⟨isIrreducibleAction_transpose_of_isIrreducibleAction hadm.1,
    hadm.2.imp fun _ hi h => hi (Matrix.transpose_eq_zero.1 h)⟩

/-- **Counting gauge classes.** Two finite families of admissible tensors, repetitions allowed,
whose word traces have equal sums on every nonempty word are related by a bijection pairing gauge
related members: `WordAlgebra.exists_equiv_nonempty_linearEquiv_of_sum_traceWord_eq` for the word
modules. -/
theorem exists_equiv_isGaugeRelated_of_sum_trace_eq {I J : Type*} [Fintype I] [Fintype J]
    {DI : I → ℕ} {DJ : J → ℕ} {A : ∀ a, MPTensor α (Fin (DI a))}
    {A' : ∀ b, MPTensor α (Fin (DJ b))} (hA : ∀ a, IsAdmissible (A a))
    (hA' : ∀ b, IsAdmissible (A' b))
    (h : ∀ w : List α, w ≠ [] →
      ∑ a, (Kraus.evalWord (A a) w).trace = ∑ b, (Kraus.evalWord (A' b) w).trace) :
    ∃ τ : I ≃ J, ∀ a, IsGaugeRelated (A a) (A' (τ a)) := by
  have := fun a => (hA a).isSimpleModule
  have := fun b => (hA' b).isSimpleModule
  obtain ⟨τ, hτ⟩ := exists_equiv_nonempty_linearEquiv_of_sum_traceWord_eq
    (M := fun a => (A a).WordModule) (N := fun b => (A' b).WordModule)
    (fun a => exists_ofWord_smul_ne_zero_of_exists_ne_zero (hA a).2)
    (fun b => exists_ofWord_smul_ne_zero_of_exists_ne_zero (hA' b).2)
    fun w hw => by simpa only [traceWord_wordModule] using h w hw
  exact ⟨τ, fun a => (hτ a).elim isGaugeRelated_of_linearEquiv⟩

end MPSTensor
