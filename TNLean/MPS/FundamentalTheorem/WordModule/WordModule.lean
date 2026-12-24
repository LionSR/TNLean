/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Basic
public import QICLean.Spectral.Eigenvalue.WordAlgebra
public import TNLean.MPS.Tensor.Defs
public import TNLean.MPS.Tensor.Words.TracePairing
public import QICLean.Algebra.Module.FinSpanOfFinrank

/-!
# The word-algebra module of a tensor

A tensor `B : MPTensor α (Fin D)` defines a representation `ρ_B` of the word algebra on `ℂ^D` by
`ρ_B(x_i) = B^i` (`Notes/OpenProblemsTN/problems/p5_asymmetric_fundamental_theorem.tex`, §7.4).
This file represents that module structure as `MPTensor.WordModule B`, identifies the action of a
word with the word evaluation `Kraus.evalWord`, identifies the word traces with the periodic
coefficients, and proves that normal tensors define simple modules (Lemma 7.4 of the note,
`lem:p5-normal-simple`).

## Main definitions

* `MPTensor.wordRep B`: the free-monoid representation `w ↦ B^w` on `Fin D → ℂ`.
* `MPTensor.WordModule B`: the word-algebra module `ℂ^D` of the tensor.

## Main results

* `MPSTensor.asModuleEquiv_ofWord_smul`: `ofWord w • v = B^w v`.
* `MPSTensor.traceWord_wordModule`: the word traces of the module are the traces `tr (B^w)`.
* `MPSTensor.isSimpleModule_wordModule_of_isNormal`: a normal tensor of positive bond dimension
  defines a simple module.
-/

@[expose] public section

open MPTensor

namespace MPSTensor

open WordAlgebra Matrix

variable {α : Type*} {D : ℕ}

/-- The representation of the free monoid on words attached to a tensor, sending the word `w`
to the linear map of `B^w = B^{i_1} ⋯ B^{i_N}`. -/
noncomputable def _root_.MPTensor.wordRep (B : MPTensor α (Fin D)) :
    Representation ℂ (FreeMonoid α) (Fin D → ℂ) :=
  FreeMonoid.lift fun i => Matrix.toLin' (B i)

lemma wordRep_of (B : MPTensor α (Fin D)) (i : α) :
    B.wordRep (FreeMonoid.of i) = Matrix.toLin' (B i) :=
  FreeMonoid.lift_eval_of _ _

lemma wordRep_ofList (B : MPTensor α (Fin D)) (w : List α) :
    B.wordRep (FreeMonoid.ofList w) = Matrix.toLin' (Kraus.evalWord B w) := by
  induction w with
  | nil => simp [FreeMonoid.ofList_nil, Kraus.evalWord, Module.End.one_eq_id]
  | cons i w ih =>
    rw [FreeMonoid.ofList_cons, map_mul, ih, wordRep_of, Kraus.evalWord]
    exact (Matrix.mulVecLin_mul _ _).symm

/-- The word-algebra module `ℂ^D` of a tensor. -/
abbrev _root_.MPTensor.WordModule (B : MPTensor α (Fin D)) := B.wordRep.asModule

/-- Identification of the module with the coordinate space. -/
noncomputable abbrev _root_.MPTensor.WordModule.toVec (B : MPTensor α (Fin D)) :
    B.WordModule ≃ₗ[ℂ] (Fin D → ℂ) :=
  B.wordRep.asModuleEquiv

lemma asModuleEquiv_ofWord_smul (B : MPTensor α (Fin D)) (w : List α) (v : B.WordModule) :
    B.wordRep.asModuleEquiv (ofWord w • v) = Kraus.evalWord B w *ᵥ B.wordRep.asModuleEquiv v := by
  rw [Representation.asModuleEquiv_map_smul, ofWord, Representation.asAlgebraHom_of, wordRep_ofList]
  rfl

/-- The action of the word algebra on `ℂ^D` is conjugate to matrix-vector multiplication. -/
lemma lsmul_wordModule_ofWord (B : MPTensor α (Fin D)) (w : List α) :
    Algebra.lsmul ℂ ℂ B.WordModule (ofWord w : WordAlgebra α) =
      B.wordRep.asModuleEquiv.symm.conj (Matrix.toLin' (Kraus.evalWord B w)) := by
  ext v
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, Algebra.lsmul_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_symm,
    LinearEquiv.eq_symm_apply, asModuleEquiv_ofWord_smul]
  rfl

/-- The word traces of the module are the periodic coefficients `tr (B^w)`. -/
lemma traceWord_wordModule (B : MPTensor α (Fin D)) (w : List α) :
    traceWord B.WordModule w = Matrix.trace (Kraus.evalWord B w) := by
  rw [traceWord_def, lsmul_wordModule_ofWord, LinearMap.trace_conj',
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin D)), LinearMap.toMatrix_eq_toMatrix']
  exact congrArg Matrix.trace (Matrix.toMatrix'_mulVecLin _)

lemma traceChar_wordModule_ofWord (B : MPTensor α (Fin D)) (w : List α) :
    traceChar B.WordModule (ofWord w) = Matrix.trace (Kraus.evalWord B w) :=
  traceWord_wordModule B w

/-- Every vector is reached from a nonzero vector by some matrix. -/
lemma exists_matrix_mulVec_eq {v : Fin D → ℂ} (hv : v ≠ 0) (u : Fin D → ℂ) :
    ∃ X : Matrix (Fin D) (Fin D) ℂ, X *ᵥ v = u := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    exact hv (funext fun j => not_not.1 (not_exists.1 h j))
  refine ⟨Matrix.of fun a b => if b = j then u a / v j else 0, ?_⟩
  ext a
  simp [Matrix.mulVec, dotProduct, Finset.sum_ite_eq', div_mul_cancel₀ _ hj]

/-- A normal tensor of positive bond dimension defines a simple module: a nonzero invariant
subspace is invariant under every linear combination of length-`L` words, hence under every
matrix, hence is everything (Lemma 7.4 of the P5 note, `lem:p5-normal-simple`). -/
theorem isSimpleModule_wordModule_of_isNormal (B : MPTensor α (Fin D)) (hB : Kraus.IsNormal B)
    (hD : 0 < D) : IsSimpleModule (WordAlgebra α) B.WordModule := by
  obtain ⟨L, -, hL⟩ := hB
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have : Nontrivial (Fin D → ℂ) := inferInstance
  have : Nontrivial B.WordModule := B.wordRep.asModuleEquiv.toEquiv.nontrivial
  rw [isSimpleModule_iff]
  refine ⟨fun K => ?_⟩
  by_cases hK : K = ⊥
  · exact Or.inl hK
  right
  obtain ⟨v, hvK, hv0⟩ := (Submodule.ne_bot_iff K).1 hK
  rw [eq_top_iff]
  intro u _
  obtain ⟨X, hX⟩ := exists_matrix_mulVec_eq (v := B.wordRep.asModuleEquiv v) (by simpa using hv0)
    (B.wordRep.asModuleEquiv u)
  have hmem : ∀ Y ∈ Kraus.wordSpan B L,
      B.wordRep.asModuleEquiv.symm (Y *ᵥ B.wordRep.asModuleEquiv v) ∈ K := by
    intro Y hY
    induction hY using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨σ, rfl⟩ := hY
      have := K.smul_mem (ofWord (List.ofFn σ)) hvK
      change B.wordRep.asModuleEquiv.symm
        (Kraus.evalWord B (List.ofFn σ) *ᵥ B.wordRep.asModuleEquiv v) ∈ K
      rwa [← asModuleEquiv_ofWord_smul, LinearEquiv.symm_apply_apply]
    | zero => simp
    | add Y Z _ _ hY hZ =>
      rw [Matrix.add_mulVec, map_add]
      exact K.add_mem hY hZ
    | smul c Y _ hY =>
      rw [Matrix.smul_mulVec, map_smul, ← algebraMap_smul (WordAlgebra α) c]
      exact K.smul_mem (algebraMap ℂ (WordAlgebra α) c) hY
  have := hmem X (hL ▸ Submodule.mem_top)
  rwa [hX, LinearEquiv.symm_apply_apply] at this

end MPSTensor

section

/-!
## Finitely many lengths decide equality of states

Two tensors of bond dimensions `D₁`, `D₂` have the same states at every positive length as soon
as the traces of their words agree for all lengths from `1` to `D₁ ^ 2 + D₂ ^ 2`.

The proof considers the block diagonal tensor `B ⊕ B'`: the spans of its words of lengths `1`
to `n` increase inside a space of dimension `D₁ ^ 2 + D₂ ^ 2`, and a single plateau is permanent.

## Main results

* `Monotone.le_of_plateau`: a monotone chain of bounded rank whose plateaus are permanent is
  constant from the rank bound on.
* `prod_map_mem_span_of_finrank_le`: in a finite dimensional algebra, every word of
  length at least `k ≤ 1` lies in the span of the words of lengths `k` to `N`, once
  `finrank ≤ N + (1 - k)`.
* `MPSTensor.sameMPV₂Pos_of_forall_trace_evalWord_eq`
-/

namespace MPSTensor

variable {α : Type*}

/-- Words of the block diagonal tensor `B ⊕ B'`, realized in the product algebra, are the pairs
of words. -/
theorem prod_map_prodMk_eq_evalWord {D₁ D₂ : ℕ} (B : MPTensor α (Fin D₁)) (B' : MPTensor α (Fin D₂))
    (w : List α) :
    (w.map fun i => (B i, B' i)).prod = (Kraus.evalWord B w, Kraus.evalWord B' w) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [ih]

/-- **Finite trace test.** If `tr B^w = tr B'^w` for every word with
`1 ≤ |w| ≤ D₁ ^ 2 + D₂ ^ 2`, then `B` and `B'` have the same states at every positive length. -/
theorem sameMPV₂Pos_of_forall_trace_evalWord_eq {d D₁ D₂ : ℕ}
    {B : MPSTensor d D₁} {B' : MPSTensor d D₂}
    (h : ∀ w : List (Fin d), 1 ≤ w.length → w.length ≤ D₁ ^ 2 + D₂ ^ 2 →
      Matrix.trace (Kraus.evalWord B w) = Matrix.trace (Kraus.evalWord B' w)) :
    MPTensor.SameMPV₂Pos B B' := by
  let A := Matrix (Fin D₁) (Fin D₁) ℂ × Matrix (Fin D₂) (Fin D₂) ℂ
  let φ : A →ₗ[ℂ] ℂ :=
    (Matrix.traceLinearMap (Fin D₁) ℂ ℂ).comp (LinearMap.fst ℂ _ _) -
      (Matrix.traceLinearMap (Fin D₂) ℂ ℂ).comp (LinearMap.snd ℂ _ _)
  have hφ : ∀ Y : A, φ Y = Matrix.trace Y.1 - Matrix.trace Y.2 := fun _ => rfl
  have hfin : Module.finrank ℂ A ≤ (D₁ ^ 2 + D₂ ^ 2) + (1 - 1) := by
    simp [A, Module.finrank_prod, Module.finrank_matrix, sq]
  have hspan : Submodule.span ℂ {x | ∃ u : List (Fin d), 1 ≤ u.length ∧
      u.length ≤ D₁ ^ 2 + D₂ ^ 2 ∧ (u.map fun i => (B i, B' i)).prod = x} ≤
      LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨u, hu1, hu2, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, hφ, prod_map_prodMk_eq_evalWord]
    rw [h u hu1 hu2, sub_self]
  intro n hn σ
  have hw : 1 ≤ (List.ofFn σ).length := by simp only [List.length_ofFn]; omega
  have hmem := hspan (prod_map_mem_span_of_finrank_le (A := A) (fun i => (B i, B' i))
    le_rfl hfin (List.ofFn σ) hw)
  rw [LinearMap.mem_ker, hφ, prod_map_prodMk_eq_evalWord] at hmem
  simpa [mpv, coeff, sub_eq_zero] using hmem

end MPSTensor

end
