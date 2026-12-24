/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Order.JordanHolder
public import QICLean.Algebra.MatrixAlgebra.MatrixFamilyAction
public import QICLean.Algebra.Module.Subquotient
public import QICLean.Spectral.Eigenvalue.WordAlgebra
public import TNLean.MPS.Tensor.Reduction.ReductionResidual
public import TNLean.MPS.Tensor.Words.TracePairing
public import TNLean.MPS.FundamentalTheorem.Compression.AdmissibleBlock
public import TNLean.MPS.FundamentalTheorem.Arbitrary.ArbitraryTensor
public import TNLean.MPS.FundamentalTheorem.Arbitrary.Basic
public import TNLean.MPS.FundamentalTheorem.Arbitrary.InvariantFlags
public import TNLean.MPS.FundamentalTheorem.Compression.MultiBlockTrace
public import TNLean.MPS.FundamentalTheorem.Compression.MultiBlock
public import TNLean.MPS.FundamentalTheorem.WordModule.ReachableSubspace
public import TNLean.MPS.FundamentalTheorem.Compression.UniquenessAllReductions
public import TNLean.MPS.FundamentalTheorem.Compression.LabelledFlag

/-!
# Reduction pairs onto arbitrary targets and onto one block

A reduction pair from `B` (bond dimension `D`) to `C` (bond dimension `c`) is a pair of matrices,
the projection `P` (`c × D`) and the embedding `E` (`D × c`), with `P E = 1` and
`P B^w E = C^w` for every word (`IsReduction B C P E`); its remainder is the tensor
`R^i = B^i - E C^i P` (`reductionResidual B C P E`).

This file states the description of all reduction pairs onto an arbitrary target through
subquotients of the word module, the placement of a reduction pair in an
invariant flag and in a multi-block reduction. The theorem on one nonzero
irreducible block is in `TNLean.MPS.FundamentalTheorem.Arbitrary.ReductionPairOneBlock`.

The intertwiners between two word modules differ by the invertible matrices commuting with every
letter of `C`; when `C` is irreducible these are the nonzero scalars by Schur's lemma
`exists_eq_smul_one_of_intertwines`.

## Main definitions

* `MPSTensor.IsSubquotSection`: `E` is a linear section of `q ρ`, for an isomorphism `q` from a
  subquotient `U / K` to the word module of `C` and the quotient map `ρ : U → U / K`.
* `MPSTensor.IsSubquotExtension`: `P` extends `q ρ` from `U` to the whole bond space.

## Main results

* `MPSTensor.exists_isReduction_iff_exists_le_and_nonempty_linearEquiv`,
  `MPSTensor.isReduction_iff_exists_isSubquotSection_and_isSubquotExtension`,
  `MPSTensor.IsSubquotSection.isSubquotSection_iff_forall_sub_mulVec_mem`,
  `MPSTensor.IsSubquotExtension.isSubquotExtension_iff_forall_sub_mulVec_eq_zero`,
  `MPSTensor.exists_isUnit_and_forall_commute_and_forall_asModuleEquiv_eq_mulVec`,
  `MPSTensor.exists_linearEquiv_forall_asModuleEquiv_eq_mulVec`.
* `MPTensor.IsReduction.exists_compositionSeries_map_eq_reachableKer_and_map_eq_reachable`,
  `MPTensor.IsReduction.exists_multiBlockCompression_left_eq_and_right_eq`,
  `MPTensor.IsReduction.exists_multiBlockCompression_leftRow_inr_eq_and_rightCol_inr_eq`.
-/

@[expose] public section

open MPTensor

open scoped Matrix

namespace MPSTensor

open WordAlgebra

variable {α : Type*} {D c : ℕ} {B : MPTensor α (Fin D)} {C : MPTensor α (Fin c)}

/-! ### Auxiliary facts -/

/-- Membership in a word-algebra submodule through its image in coordinates. -/
theorem mem_iff_of_map_eq {K : Submodule (WordAlgebra α) B.WordModule}
    {V : Submodule ℂ (Fin D → ℂ)}
    (hK : (K.restrictScalars ℂ).map (B.wordRep.asModuleEquiv).toLinearMap = V)
    {x : B.WordModule} : x ∈ K ↔ B.wordRep.asModuleEquiv x ∈ V := by
  rw [← hK]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    rwa [(B.wordRep.asModuleEquiv).injective hyx] at hy

/-- The matrix of a word-algebra endomorphism of the word module of `C`. -/
private noncomputable def endMatrix (φ : C.WordModule ≃ₗ[WordAlgebra α] C.WordModule) :
    Matrix (Fin c) (Fin c) ℂ :=
  LinearMap.toMatrix'
    ((C.wordRep.asModuleEquiv.symm.trans ((φ.restrictScalars ℂ).trans C.wordRep.asModuleEquiv) :
      (Fin c → ℂ) ≃ₗ[ℂ] (Fin c → ℂ)) : (Fin c → ℂ) →ₗ[ℂ] (Fin c → ℂ))

private theorem endMatrix_mulVec (φ : C.WordModule ≃ₗ[WordAlgebra α] C.WordModule)
    (v : Fin c → ℂ) :
    endMatrix φ *ᵥ v = C.wordRep.asModuleEquiv (φ (C.wordRep.asModuleEquiv.symm v)) := by
  rw [endMatrix, LinearMap.toMatrix'_mulVec]
  rfl

private theorem endMatrix_mulVec_asModuleEquiv (φ : C.WordModule ≃ₗ[WordAlgebra α]
    C.WordModule)
    (y : C.WordModule) :
    endMatrix φ *ᵥ C.wordRep.asModuleEquiv y = C.wordRep.asModuleEquiv (φ y) := by
  rw [endMatrix_mulVec, LinearEquiv.symm_apply_apply]

private theorem isUnit_endMatrix (φ : C.WordModule ≃ₗ[WordAlgebra α] C.WordModule) :
    IsUnit (endMatrix φ) := by
  refine ⟨⟨endMatrix φ, endMatrix φ.symm, ?_, ?_⟩, rfl⟩ <;>
  · refine Matrix.mulVec_injective <| funext fun v => ?_
    simp [← Matrix.mulVec_mulVec, endMatrix_mulVec]

private theorem commute_endMatrix (φ : C.WordModule ≃ₗ[WordAlgebra α] C.WordModule)
    (i : α) :
    Commute (endMatrix φ) (C i) := by
  refine Matrix.mulVec_injective <| funext fun v => ?_
  obtain ⟨y, rfl⟩ := C.wordRep.asModuleEquiv.surjective v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← asModuleEquiv_letter_smul,
    endMatrix_mulVec_asModuleEquiv, endMatrix_mulVec_asModuleEquiv, map_smul,
    asModuleEquiv_letter_smul]

/-! ### All reduction pairs onto an arbitrary target -/

/-- A section and an extension of `q ρ` through a subquotient form a reduction pair (the converse
half of the classification of reduction pairs). -/
private theorem isReduction_of_section_of_extension
    {K U : Submodule (WordAlgebra α) B.WordModule}
    (q : Submodule.subquot K U ≃ₗ[WordAlgebra α] C.WordModule) {P : Matrix (Fin c) (Fin D) ℂ}
    {E : Matrix (Fin D) (Fin c) ℂ}
    (hE : ∀ v : Fin c → ℂ, ∃ u : U, B.wordRep.asModuleEquiv (u : B.WordModule) = E *ᵥ v ∧
      C.wordRep.asModuleEquiv (q (Submodule.Quotient.mk u)) = v)
    (hP : ∀ u : U, P *ᵥ B.wordRep.asModuleEquiv (u : B.WordModule) =
      C.wordRep.asModuleEquiv (q (Submodule.Quotient.mk u))) :
    IsReduction B C P E := by
  refine ⟨Matrix.mulVec_injective <| funext fun v => ?_,
    fun w => Matrix.mulVec_injective <| funext fun v => ?_⟩
  · obtain ⟨u, hu, hqu⟩ := hE v
    rw [← Matrix.mulVec_mulVec, ← hu, hP u, hqu, Matrix.one_mulVec]
  · obtain ⟨u, hu, hqu⟩ := hE v
    have h1 := hP ((ofWord w : WordAlgebra α) • u)
    rw [Submodule.coe_smul, asModuleEquiv_ofWord_smul, hu, Submodule.Quotient.mk_smul, map_smul,
      asModuleEquiv_ofWord_smul, hqu] at h1
    simpa only [← Matrix.mulVec_mulVec] using h1

/-- Every isomorphism `q` from a subquotient to the word module of `C` has a linear section and a
linear extension. -/
private theorem exists_section_and_extension {K U : Submodule (WordAlgebra α) B.WordModule}
    (q : Submodule.subquot K U ≃ₗ[WordAlgebra α] C.WordModule) :
    ∃ (P : Matrix (Fin c) (Fin D) ℂ) (E : Matrix (Fin D) (Fin c) ℂ),
      (∀ v : Fin c → ℂ, ∃ u : U, B.wordRep.asModuleEquiv (u : B.WordModule) = E *ᵥ v ∧
        C.wordRep.asModuleEquiv (q (Submodule.Quotient.mk u)) = v) ∧
      ∀ u : U, P *ᵥ B.wordRep.asModuleEquiv (u : B.WordModule) =
        C.wordRep.asModuleEquiv (q (Submodule.Quotient.mk u)) := by
  let p : Submodule ℂ B.WordModule := U.restrictScalars ℂ
  let π : p →ₗ[ℂ] (Fin c → ℂ) :=
    { toFun := fun u => C.wordRep.asModuleEquiv (q (Submodule.Quotient.mk ⟨u.val, u.property⟩))
      map_add' := fun u u' => by
        rw [← map_add, ← map_add, ← Submodule.Quotient.mk_add]
        rfl
      map_smul' := fun a u => by
        have hsm : (⟨(a • u).val, (a • u).property⟩ : U) =
            (algebraMap ℂ (WordAlgebra α) a) • (⟨u.val, u.property⟩ : U) := by
          apply Subtype.ext
          change a • (u : B.WordModule) = (algebraMap ℂ (WordAlgebra α) a)
              • (u : B.WordModule)
          rw [algebraMap_smul]
        rw [hsm, Submodule.Quotient.mk_smul, map_smul, algebraMap_smul, map_smul,
          RingHom.id_apply] }
  have hπ : Function.Surjective π := by
    intro v
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (q.symm (C.wordRep.asModuleEquiv.symm v))
    refine ⟨⟨u.val, u.property⟩, ?_⟩
    change C.wordRep.asModuleEquiv (q (Submodule.Quotient.mk u)) = v
    rw [hu, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  obtain ⟨σ, hσ⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  obtain ⟨g, hg⟩ := LinearMap.exists_extend π
  refine ⟨LinearMap.toMatrix' (g ∘ₗ (B.wordRep.asModuleEquiv.symm : (Fin D → ℂ) →ₗ[ℂ] _)),
    LinearMap.toMatrix' ((B.wordRep.asModuleEquiv : B.WordModule →ₗ[ℂ] (Fin D → ℂ)) ∘ₗ
      p.subtype ∘ₗ σ), fun v => ⟨⟨(σ v).val, (σ v).property⟩, ?_, LinearMap.congr_fun hσ
        v⟩, fun u => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]
    rfl
  · rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun hg ⟨u.val, u.property⟩

/-- **Existence of reduction pairs**. A
reduction pair from `B` to `C` exists if and only if the word module of `C` is isomorphic to a
subquotient `U / K` of the word module of `B`, for invariant subspaces `K ≤ U`. -/
theorem exists_isReduction_iff_exists_le_and_nonempty_linearEquiv :
    (∃ (P : Matrix (Fin c) (Fin D) ℂ) (E : Matrix (Fin D) (Fin c) ℂ), IsReduction B C P E) ↔
      ∃ K U : Submodule (WordAlgebra α) B.WordModule, K ≤ U ∧
        Nonempty (Submodule.subquot K U ≃ₗ[WordAlgebra α] C.WordModule) := by
  constructor
  · rintro ⟨P, E, h⟩
    obtain ⟨U', K', hKU, -, -, hq⟩ := h.exists_quotient_linearEquiv_wordModule
    exact ⟨K', U', hKU, hq⟩
  · rintro ⟨K, U, -, ⟨q⟩⟩
    obtain ⟨P, E, hE, hP⟩ := exists_section_and_extension q
    exact ⟨P, E, isReduction_of_section_of_extension q hE hP⟩

section Subquotient

variable {K U : Submodule (WordAlgebra α) B.WordModule}

/-- **Linear sections through a subquotient**. For
invariant subspaces `K`, `U` of the word module of `B`, an isomorphism `q` from `U / K` to the word
module of `C` and the quotient map `ρ : U → U / K`, the matrix `E` (`D × c`) is a linear section of
`q ρ`: for every `v ∈ ℂ^c` the vector `E v` lies in `U` and `q (ρ (E v)) = v`. -/
def IsSubquotSection (q : Submodule.subquot K U ≃ₗ[WordAlgebra α] C.WordModule)
    (E : Matrix (Fin D) (Fin c) ℂ) : Prop :=
  ∀ v : Fin c → ℂ, ∃ u : U, B.wordRep.asModuleEquiv (u : B.WordModule) = E *ᵥ v ∧
    C.wordRep.asModuleEquiv (q (Submodule.Quotient.mk u)) = v

/-- **Linear extensions through a subquotient**. For
invariant subspaces `K`, `U` of the word module of `B`, an isomorphism `q` from `U / K` to the word
module of `C` and the quotient map `ρ : U → U / K`, the matrix `P` (`c × D`) extends `q ρ` from `U`
to `ℂ^D`: `P u = q (ρ u)` for every `u ∈ U`. -/
def IsSubquotExtension (q : Submodule.subquot K U ≃ₗ[WordAlgebra α] C.WordModule)
    (P : Matrix (Fin c) (Fin D) ℂ) : Prop :=
  ∀ u : U, P *ᵥ B.wordRep.asModuleEquiv (u : B.WordModule) =
    C.wordRep.asModuleEquiv (q (Submodule.Quotient.mk u))

end Subquotient

/-- **All reduction pairs**. `(P, E)` is a reduction pair
from `B` to `C` if and only if there are invariant subspaces `K ≤ U` and an isomorphism `q` from
`U / K` to the word module of `C` such that, with `ρ : U → U / K` the quotient map, `E` is a linear
section of `q ρ` and `P` extends `q ρ` from `U` to `ℂ^D`. -/
theorem isReduction_iff_exists_isSubquotSection_and_isSubquotExtension
    {P : Matrix (Fin c) (Fin D) ℂ} {E : Matrix (Fin D) (Fin c) ℂ} :
    IsReduction B C P E ↔
      ∃ (K U : Submodule (WordAlgebra α) B.WordModule) (_ : K ≤ U)
        (q : Submodule.subquot K U ≃ₗ[WordAlgebra α] C.WordModule),
        IsSubquotSection q E ∧ IsSubquotExtension q P := by
  constructor
  · intro h
    obtain ⟨U', K', f, hKU, hU, -, hsurj, hker, hf⟩ := h.exists_surjective_wordModule_ker_eq
    let q : Submodule.subquot K' U' ≃ₗ[WordAlgebra α] C.WordModule :=
      (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)
    have hq : ∀ u : U', q (Submodule.Quotient.mk u) = f u := fun u => by
      simp only [q, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
        LinearMap.quotKerEquivOfSurjective_apply_mk]
    refine ⟨K', U', hKU, q, fun v => ?_, fun u => by rw [hq, hf]⟩
    have hmem : (B.wordRep.asModuleEquiv).symm (E *ᵥ v) ∈ U' := by
      rw [mem_iff_of_map_eq hU, LinearEquiv.apply_symm_apply]
      exact mulVec_mem_reachable_self E v
    refine ⟨⟨_, hmem⟩, LinearEquiv.apply_symm_apply _ _, ?_⟩
    rw [hq, hf, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, h.mul_eq_one,
      Matrix.one_mulVec]
  · rintro ⟨K, U, -, q, hE, hP⟩
    exact isReduction_of_section_of_extension q hE hP

section Parametrization

variable {K U : Submodule (WordAlgebra α) B.WordModule}

/-- **The sections differ by maps into `K`**. For fixed
`K ≤ U` and `q`, if `E` is a linear section of `q ρ`, then `E'` is one exactly when `E' - E` maps
`ℂ^c` into `K`. -/
theorem IsSubquotSection.isSubquotSection_iff_forall_sub_mulVec_mem
    {q : Submodule.subquot K U ≃ₗ[WordAlgebra α] C.WordModule} {E : Matrix (Fin D) (Fin c) ℂ}
    (hE : IsSubquotSection q E) (hKU : K ≤ U) {E' : Matrix (Fin D) (Fin c) ℂ} :
    IsSubquotSection q E' ↔
      ∀ v : Fin c → ℂ, (B.wordRep.asModuleEquiv).symm ((E' - E) *ᵥ v) ∈ K := by
  constructor
  · intro hE' v
    obtain ⟨u, hu, hqu⟩ := hE v
    obtain ⟨u', hu', hqu'⟩ := hE' v
    have hmk : (Submodule.Quotient.mk u' : Submodule.subquot K U) = Submodule.Quotient.mk u :=
      q.injective (C.wordRep.asModuleEquiv.injective (hqu'.trans hqu.symm))
    have hmem := (Submodule.Quotient.eq _).1 hmk
    rw [Submodule.mem_comap] at hmem
    rw [Matrix.sub_mulVec, ← hu, ← hu', ← map_sub, LinearEquiv.symm_apply_apply]
    simpa using hmem
  · intro hK v
    obtain ⟨u, hu, hqu⟩ := hE v
    have hx := hK v
    refine ⟨u + ⟨_, hKU hx⟩, ?_, ?_⟩
    · rw [Submodule.coe_add, map_add, hu, LinearEquiv.apply_symm_apply, Matrix.sub_mulVec,
        add_sub_cancel]
    · have hz : (Submodule.Quotient.mk (⟨_, hKU hx⟩ : U) : Submodule.subquot K U) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 hx
      rw [Submodule.Quotient.mk_add, hz, add_zero, hqu]

/-- **The extensions differ by maps vanishing on `U`**. For
fixed `K ≤ U` and `q`, if `P` extends `q ρ`, then `P'` does exactly when `P' - P` vanishes on
`U`. -/
theorem IsSubquotExtension.isSubquotExtension_iff_forall_sub_mulVec_eq_zero
    {q : Submodule.subquot K U ≃ₗ[WordAlgebra α] C.WordModule} {P : Matrix (Fin c) (Fin D) ℂ}
    (hP : IsSubquotExtension q P) {P' : Matrix (Fin c) (Fin D) ℂ} :
    IsSubquotExtension q P' ↔
      ∀ u : U, (P' - P) *ᵥ B.wordRep.asModuleEquiv (u : B.WordModule) = 0 := by
  constructor
  · intro hP' u
    rw [Matrix.sub_mulVec, hP' u, hP u, sub_self]
  · intro h0 u
    rw [← hP u, ← sub_eq_zero, ← Matrix.sub_mulVec]
    exact h0 u

/-- **The intertwiners differ by the commutant**. Two
isomorphisms `q`, `q'` from `U / K` to the word module of `C` differ by an invertible matrix
commuting with every letter of `C`. -/
theorem exists_isUnit_and_forall_commute_and_forall_asModuleEquiv_eq_mulVec
    (q q' : Submodule.subquot K U ≃ₗ[WordAlgebra α] C.WordModule) :
    ∃ X : Matrix (Fin c) (Fin c) ℂ, IsUnit X ∧ (∀ i, Commute X (C i)) ∧
      ∀ y, C.wordRep.asModuleEquiv (q' y) = X *ᵥ C.wordRep.asModuleEquiv (q y) := by
  refine ⟨endMatrix (q.symm.trans q'), isUnit_endMatrix _, commute_endMatrix _, fun y => ?_⟩
  rw [endMatrix_mulVec_asModuleEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- **Every element of the commutant changes the intertwiner**. An invertible matrix `X` commuting
with every letter of `C` turns an isomorphism `q` from `U / K` to the word module of `C` into
another one, `X q`. -/
theorem exists_linearEquiv_forall_asModuleEquiv_eq_mulVec
    (q : Submodule.subquot K U ≃ₗ[WordAlgebra α] C.WordModule) {X : Matrix (Fin c) (Fin c) ℂ}
    (hX : IsUnit X) (hXC : ∀ i, Commute X (C i)) :
    ∃ q' : Submodule.subquot K U ≃ₗ[WordAlgebra α] C.WordModule,
      ∀ y, C.wordRep.asModuleEquiv (q' y) = X *ᵥ C.wordRep.asModuleEquiv (q y) := by
  let e : C.WordModule ≃ₗ[ℂ] C.WordModule := C.wordRep.asModuleEquiv.trans
    ((Matrix.toLinearEquiv' X hX.invertible).trans C.wordRep.asModuleEquiv.symm)
  have he : ∀ y, C.wordRep.asModuleEquiv (e y) = X *ᵥ C.wordRep.asModuleEquiv y := fun y => by
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  let φ : C.WordModule ≃ₗ[WordAlgebra α] C.WordModule :=
    linearEquivOfLetter e fun i y => C.wordRep.asModuleEquiv.injective (by
      rw [he, asModuleEquiv_letter_smul, asModuleEquiv_letter_smul, he, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, (hXC i).eq])
  exact ⟨q.trans φ, fun y => he (q y)⟩

end Parametrization

section PairAux

variable {P : Matrix (Fin c) (Fin D) ℂ} {E : Matrix (Fin D) (Fin c) ℂ}

/-- The remainder maps `U` into `K`. -/
theorem reductionResidual_mulVec_mem_reachableKer (h : IsReduction B C P E) (i : α)
    {x : Fin D → ℂ} (hx : x ∈ reachable B E) :
    reductionResidual B C P E i *ᵥ x ∈ reachableKer B P E := by
  have hR : reductionResidual B C P E i *ᵥ x = B i *ᵥ x - E *ᵥ (C i *ᵥ (P *ᵥ x)) := by
    simp only [reductionResidual, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [mem_reachableKer_iff, hR]
  refine ⟨Submodule.sub_mem _ (mulVec_mem_reachable B E i hx) (mulVec_mem_reachable_self E _), ?_⟩
  rw [Matrix.mulVec_sub, h.mulVec_mulVec_of_mem_reachable i hx,
    Matrix.mulVec_mulVec (M := P) (N := E), h.mul_eq_one, Matrix.one_mulVec, sub_self]

/-- On `K` the remainder words are the words of `B`. -/
theorem evalWord_reductionResidual_mulVec_of_mem_reachableKer (h : IsReduction B C P E)
    (w : List α) {x : Fin D → ℂ} (hx : x ∈ reachableKer B P E) :
    Kraus.evalWord (reductionResidual B C P E) w *ᵥ x = Kraus.evalWord B w *ᵥ x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hw : Kraus.evalWord B w *ᵥ x ∈ reachableKer B P E :=
      evalWord_mulVec_mem (fun j _ hy => h.mulVec_mem_reachableKer j hy) w hx
    rw [Kraus.evalWord_cons, Kraus.evalWord_cons, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ih]
    simp only [reductionResidual, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      (mem_reachableKer_iff.1 hw).2, Matrix.mulVec_zero, sub_zero]

/-- Modulo `U` the remainder words are the words of `B`. -/
theorem evalWord_reductionResidual_mulVec_sub_mem_reachable (h : IsReduction B C P E)
    (w : List α) (y : Fin D → ℂ) :
    Kraus.evalWord (reductionResidual B C P E) w *ᵥ y - Kraus.evalWord B w *ᵥ y ∈
      reachable B E := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hsplit : Kraus.evalWord (reductionResidual B C P E) (i :: w) *ᵥ y -
        Kraus.evalWord B (i :: w) *ᵥ y =
        reductionResidual B C P E i *ᵥ (Kraus.evalWord (reductionResidual B C P E) w *ᵥ y -
          Kraus.evalWord B w *ᵥ y) - E *ᵥ (C i *ᵥ (P *ᵥ (Kraus.evalWord B w *ᵥ y))) := by
      simp only [Kraus.evalWord_cons, ← Matrix.mulVec_mulVec, reductionResidual,
        Matrix.sub_mulVec, Matrix.mulVec_sub]
      abel
    rw [hsplit]
    exact Submodule.sub_mem _
      ((reductionResidual_mulVec_mem_reachableKer h i ih).1) (mulVec_mem_reachable_self E _)

end PairAux

section FlagAux

variable {P : Matrix (Fin c) (Fin D) ℂ} {E : Matrix (Fin D) (Fin c) ℂ}

/-- The subspaces `K ⋖ U` (`reachableKer`, `reachable`) for a pair onto an irreducible `C` of
positive bond dimension: the step `U / K` is the simple word module of `C`. -/
private theorem exists_covBy_and_map_eq (h : IsReduction B C P E)
    (hirr : Matrix.IsIrreducibleAction C) (hc : 0 < c) :
    ∃ K' U' : Submodule (WordAlgebra α) B.WordModule, K' ⋖ U' ∧
      (U'.restrictScalars ℂ).map (B.wordRep.asModuleEquiv).toLinearMap = reachable B E ∧
      (K'.restrictScalars ℂ).map (B.wordRep.asModuleEquiv).toLinearMap = reachableKer B P E ∧
      Nonempty (Submodule.subquot K' U' ≃ₗ[WordAlgebra α] C.WordModule) := by
  obtain ⟨U', K', hKU, hU, hK, ⟨q⟩⟩ := h.exists_quotient_linearEquiv_wordModule
  have : IsSimpleModule (WordAlgebra α) C.WordModule :=
    (isIrreducibleAction_and_pos_iff_isSimpleModule C).1 ⟨hirr, hc⟩
  have hs : IsSimpleModule (WordAlgebra α) (Submodule.subquot K' U') := IsSimpleModule.congr q
  exact ⟨K', U', (covBy_iff_quot_is_simple hKU).2 hs, hU, hK, ⟨q⟩⟩

/-- A step `K ⋖ U` of invariant subspaces is a pair of consecutive members of a composition
series of the word module from `0` to the whole bond space. -/
private theorem exists_compositionSeries_eq_of_covBy
    {K' U' : Submodule (WordAlgebra α) B.WordModule} (hcov : K' ⋖ U') :
    ∃ s : CompositionSeries (Submodule (WordAlgebra α) B.WordModule),
      s.head = ⊥ ∧ s.last = ⊤ ∧ ∃ k : Fin s.length, s k.castSucc = K' ∧ s k.succ = U' := by
  have : IsNoetherian (WordAlgebra α) B.WordModule := isNoetherian_of_tower ℂ inferInstance
  have : IsArtinian (WordAlgebra α) B.WordModule := isArtinian_of_tower ℂ inferInstance
  let s₀ : LTSeries (Submodule (WordAlgebra α) B.WordModule) :=
    { length := 1
      toFun := ![K', U']
      step := fun i => by fin_cases i; exact hcov.lt }
  obtain ⟨t, i, hti, ht0, htl⟩ := LTSeries.exists_relSeries_covBy_and_head_eq_bot_and_last_eq_bot s₀
  have h0 : t (i 0) = K' := congrFun hti 0
  have h1 : t (i 1) = U' := congrFun hti 1
  let tl : LTSeries (Submodule (WordAlgebra α) B.WordModule) :=
    ⟨t.length, t.toFun, fun j => (t.step j).lt⟩
  have hmono : StrictMono t.toFun := tl.strictMono
  have hlt : i 0 < i 1 := by
    by_contra hle
    have h2 := hmono.monotone (not_lt.1 hle)
    change t (i 1) ≤ t (i 0) at h2
    rw [h0, h1] at h2
    exact (lt_irrefl _ (lt_of_lt_of_le hcov.lt h2)).elim
  have hsucc : ((i 1 : Fin _) : ℕ) = ((i 0 : Fin _) : ℕ) + 1 := by
    by_contra hne
    have hlt' : ((i 0 : Fin _) : ℕ) + 1 < ((i 1 : Fin _) : ℕ) := by
      have := Fin.lt_def.1 hlt
      omega
    let m : Fin (t.length + 1) := ⟨((i 0 : Fin _) : ℕ) + 1, by have := (i 1).isLt; omega⟩
    have hm1 : t (i 0) < t m := hmono (Fin.lt_def.2 (by simp [m]))
    have hm2 : t m < t (i 1) := hmono (Fin.lt_def.2 (by simp only [m]; omega))
    rw [h0] at hm1
    rw [h1] at hm2
    exact hcov.2 hm1 hm2
  refine ⟨t, ht0, htl, ⟨((i 0 : Fin _) : ℕ), by have := (i 1).isLt; omega⟩, ?_, ?_⟩
  · exact (congrArg t.toFun (Fin.ext rfl)).trans h0
  · exact (congrArg t.toFun (Fin.ext (by rw [Fin.val_succ]; exact hsucc.symm))).trans h1

private theorem mul_blockProj_apply_of_fst_ne {m o : Type*} [DecidableEq o]
    {n : o → ℕ} {k : o} (X : Matrix m (Fin (n k)) ℂ) (x : m) {y : Σ k, Fin (n k)} (hy : y.1 ≠ k) :
    (X * Matrix.blockProj n k) x y = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun j _ => by
    rw [show Matrix.blockProj n k j y = 0 from Matrix.blockEmbed_apply_of_fst_ne hy j, mul_zero]

/-- **Changing the coordinates of a reduction to a given pair** (the adapted basis).
Let `Q₀` be a multi-block reduction of `B`, `b₀` a slot of `Q₀`, and `(P, E)` a reduction pair from
`B` to the diagonal block of `b₀` whose subspaces `K`, `U` (`reachableKer`, `reachable`) are the
members of the flag of `Q₀` just below and at the position of `b₀`. If every matrix commuting with
the diagonal block of `b₀` is a scalar, there is a block upper triangular `h` with nonzero scalar
diagonal blocks such that the reduction `(σ, h g)` has the maps `P` and `E` at `b₀`. Its basis
consists of the old basis vectors before `b₀`, the columns of `E`, and the old basis vectors after
`b₀` moved into `ker P`. -/
private theorem exists_conjTriangular_leftRow_eq_and_rightCol_eq {ι : Type*} [DecidableEq ι]
    {Dι : ι → ℕ} {S : Finset ι} {C' : ∀ s, MPTensor α (Fin (Dι s))}
    (Q₀ : MultiBlockCompression B S C') (b₀ : BlockIndex S Q₀.z)
    {P : Matrix (Fin (slotSize Dι b₀)) (Fin D) ℂ} {E : Matrix (Fin D) (Fin (slotSize Dι b₀)) ℂ}
    (h : IsReduction B (slotTensor C' b₀) P E)
    (hU : ((Q₀.flag (Q₀.ord b₀).succ).restrictScalars ℂ).map
      (B.wordRep.asModuleEquiv).toLinearMap = reachable B E)
    (hK : ((Q₀.flag (Q₀.ord b₀).castSucc).restrictScalars ℂ).map
      (B.wordRep.asModuleEquiv).toLinearMap = reachableKer B P E)
    (hschur : ∀ X : Matrix (Fin (slotSize Dι b₀)) (Fin (slotSize Dι b₀)) ℂ,
      (∀ i, X * slotTensor C' b₀ i = slotTensor C' b₀ i * X) → ∃ μ : ℂ, X = μ • 1)
    (hpos : 0 < slotSize Dι b₀) :
    ∃ (H : Matrix (BlockSpace Dι S Q₀.z) (BlockSpace Dι S Q₀.z) ℂ)
      (ht : H.BlockTriangular fun x => Q₀.ord x.1) (μ : BlockIndex S Q₀.z → ℂ)
      (hμ : ∀ b, μ b ≠ 0) (hdiag : ∀ b, H.blockDiag' b = μ b • 1),
      (Q₀.conjTriangular ht hμ hdiag).leftRow b₀ = P ∧
        (Q₀.conjTriangular ht hμ hdiag).rightCol b₀ = E := by
  classical
  let G := gaugeMatrix Q₀.gauge
  let Gi := gaugeMatrixInv Q₀.gauge
  let e : Matrix (BlockSpace Dι S Q₀.z) _ ℂ := Matrix.blockEmbed (slotSize Dι) b₀
  let p : Matrix _ (BlockSpace Dι S Q₀.z) ℂ := Matrix.blockProj (slotSize Dι) b₀
  have hGiG : Gi * G = 1 := gaugeMatrixInv_mul_gaugeMatrix _
  have hGGi : G * Gi = 1 := gaugeMatrix_mul_gaugeMatrixInv _
  have hpe : p * e = 1 := Matrix.blockProj_mul_blockEmbed_self b₀
  -- in block coordinates `E` vanishes after `b₀`, and `P` vanishes before `b₀`
  have hEmem : ∀ w, (B.wordRep.asModuleEquiv).symm (E *ᵥ w) ∈ Q₀.flag (Q₀.ord b₀).succ :=
    fun w => (mem_iff_of_map_eq hU).2
      (by rw [LinearEquiv.apply_symm_apply]; exact mulVec_mem_reachable_self E w)
  have ha : ∀ x j, Q₀.ord b₀ < Q₀.ord x.1 → (G * E) x j = 0 := fun x j hx => by
    have h1 := Q₀.mem_flag_iff.1 (hEmem (Pi.single j 1)) x (Fin.succ_le_castSucc_iff.2 hx)
    rw [Q₀.coord_apply, LinearEquiv.apply_symm_apply, ← gaugeMatrix_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_single_one] at h1
    exact h1
  have hr : ∀ j y, Q₀.ord y.1 < Q₀.ord b₀ → (P * Gi) j y = 0 := fun j y hy => by
    have h1 : (B.wordRep.asModuleEquiv).symm (Gi *ᵥ Pi.single y 1) ∈
        Q₀.flag (Q₀.ord b₀).castSucc := Q₀.mem_flag_iff.2 fun x hx => by
      rw [Q₀.coord_apply, LinearEquiv.apply_symm_apply, ← gaugeMatrix_mulVec, Matrix.mulVec_mulVec,
        hGGi, Matrix.one_mulVec]
      refine Pi.single_eq_of_ne (fun hxy => ?_) _
      exact absurd (hxy ▸ hy) (not_lt.2 (Fin.castSucc_le_castSucc_iff.1 hx))
    have h2 := (mem_reachableKer_iff.1 ((mem_iff_of_map_eq hK).1 h1)).2
    rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at h2
    exact congrFun h2 j
  -- `r'` is the part of `P` after `b₀`
  let r' : Matrix (Fin (slotSize Dι b₀)) (BlockSpace Dι S Q₀.z) ℂ :=
    Matrix.of fun j y => if Q₀.ord b₀ < Q₀.ord y.1 then (P * Gi) j y else 0
  have hr'e : r' * e = 0 := by
    ext j k
    simp [r', e, Matrix.mul_blockEmbed_apply]
  have hr'a : r' * (G * E) = 0 := by
    ext j k
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : Q₀.ord b₀ < Q₀.ord x.1
    · rw [ha x k hx, mul_zero]
    · simp [r', hx]
  have hrsplit : P * Gi = (P * Gi) * e * p + r' := by
    ext j ⟨b, k⟩
    rw [Matrix.add_apply]
    by_cases hb : b = b₀
    · subst hb
      simp [r', e, p, Matrix.mul_apply, Matrix.blockProj, Matrix.blockEmbed]
    · rw [mul_blockProj_apply_of_fst_ne _ j (y := ⟨b, k⟩) hb, zero_add]
      rcases lt_trichotomy (Q₀.ord b₀) (Q₀.ord b) with hlt | heq | hlt
      · simp [r', hlt]
      · exact absurd (Q₀.ord.injective heq).symm hb
      · rw [hr j ⟨b, k⟩ hlt]
        simp [r', not_lt.2 hlt.le]
  -- the diagonal block `p G E` is a nonzero scalar
  have hra : (P * Gi) * (G * E) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Gi, hGiG, Matrix.one_mul, h.mul_eq_one]
  have hra' : (P * Gi) * e * (p * (G * E)) = 1 := by
    rw [← Matrix.mul_assoc, ← hra]
    conv_rhs => rw [hrsplit, Matrix.add_mul, hr'a, add_zero]
  obtain ⟨l, hl⟩ := hschur (p * (G * E)) fun i => by
    refine Matrix.mulVec_injective <| funext fun v => ?_
    have hEv : E *ᵥ v ∈ reachable B E := mulVec_mem_reachable_self E v
    have h0 := Q₀.leftRow_mulVec_eq_zero_of_mem (b := b₀)
      (x := (B.wordRep.asModuleEquiv).symm (reductionResidual B (slotTensor C' b₀) P E i *ᵥ E *ᵥ v))
      ((mem_iff_of_map_eq hK).2 (by
        rw [LinearEquiv.apply_symm_apply]
        exact reductionResidual_mulVec_mem_reachableKer h i hEv))
    have h1 : Q₀.leftRow b₀ *ᵥ (B i *ᵥ (B.wordRep.asModuleEquiv ((B.wordRep.asModuleEquiv).symm
        (E *ᵥ v)))) = slotTensor C' b₀ i *ᵥ _ := Q₀.leftRow_mulVec_mulVec_of_mem i (hEmem v)
    have hRv : reductionResidual B (slotTensor C' b₀) P E i *ᵥ (E *ᵥ v) =
        B i *ᵥ (E *ᵥ v) - E *ᵥ (slotTensor C' b₀ i *ᵥ v) := by
      simp only [reductionResidual, Matrix.sub_mul, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, h.mul_eq_one, Matrix.mul_one]
    rw [LinearEquiv.apply_symm_apply] at h0 h1
    rw [hRv, Matrix.mulVec_sub, h1, sub_eq_zero] at h0
    simp only [← Matrix.mulVec_mulVec]
    simp only [MultiBlockCompression.leftRow, ← Matrix.mulVec_mulVec] at h0
    exact h0.symm
  have : NeZero (slotSize Dι b₀) := ⟨hpos.ne'⟩
  have hl0 : l ≠ 0 := by
    rintro rfl
    rw [hl, zero_smul, Matrix.mul_zero] at hra'
    exact zero_ne_one hra'
  -- the change of basis: `T e = G E` and `(P G⁻¹) T = p`
  let T := 1 + (G * E - e) * p - G * E * r'
  have hTe : T * e = G * E := by
    simp only [T, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc, hpe, hr'e]
    simp
  have hrT : (P * Gi) * T = p := by
    have h1 : (P * Gi) * T = P * Gi + ((P * Gi) * (G * E) - (P * Gi) * e) * p -
        (P * Gi) * (G * E) * r' := by
      simp only [T, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul,
        Matrix.mul_assoc]
    rw [h1, hra, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul]
    nth_rw 1 [hrsplit]
    abel
  have hT : ∀ x y, y.1 ≠ b₀ → (Q₀.ord b₀ < Q₀.ord y.1 → (G * E) x = 0) →
      T x y = (1 : Matrix _ _ ℂ) x y := fun x y hy hx => by
    have h2 : (G * E * r') x y = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hyb : Q₀.ord b₀ < Q₀.ord y.1
      · rw [hx hyb, Pi.zero_apply, zero_mul]
      · simp [r', hyb]
    simp only [T, Matrix.sub_apply, Matrix.add_apply, h2, sub_zero]
    rw [mul_blockProj_apply_of_fst_ne _ x hy, add_zero]
  have hTb : ∀ x j, T x ⟨b₀, j⟩ = (G * E) x j := fun x j => by
    rw [← hTe, Matrix.mul_blockEmbed_apply]
  have ht : T.BlockTriangular fun x => Q₀.ord x.1 := by
    rintro x ⟨b, j⟩ hxy
    by_cases hb : b = b₀
    · subst hb
      rw [hTb, ha x j hxy]
    · rw [hT x ⟨b, j⟩ hb fun hyb => funext fun k => ha x k (hyb.trans hxy)]
      exact Matrix.one_apply_ne fun hxy' => hxy.ne (by rw [hxy'])
  let μ : BlockIndex S Q₀.z → ℂ := fun b => if b = b₀ then l else 1
  have hμ : ∀ b, μ b ≠ 0 := fun b => by
    simp only [μ]
    split_ifs
    exacts [hl0, one_ne_zero]
  have hdiag : ∀ b, T.blockDiag' b = μ b • 1 := by
    intro b
    by_cases hb : b = b₀
    · subst hb
      rw [← Matrix.blockProj_mul_mul_blockEmbed, Matrix.mul_assoc]
      change p * (T * e) = _
      rw [hTe, hl]
      simp [μ]
    · ext j' j
      rw [Matrix.blockDiag'_apply, hT ⟨b, j'⟩ ⟨b, j⟩ hb fun hyb => funext fun k => ha _ k hyb]
      simp [μ, hb, Matrix.one_apply]
  have hdetT := Q₀.isUnit_det_of_blockDiag'_eq_smul ht hμ hdiag
  have htH := Q₀.blockTriangular_inv_of_blockDiag'_eq_smul ht hμ hdiag
  have hμH : ∀ b, (μ b)⁻¹ ≠ 0 := fun b => inv_ne_zero (hμ b)
  have hdiagH := Q₀.blockDiag'_inv_of_blockDiag'_eq_smul ht hμ hdiag
  refine ⟨T⁻¹, htH, fun b => (μ b)⁻¹, hμH, hdiagH, ?_, ?_⟩
  · change p * gaugeMatrix (Q₀.conjTriangularGauge htH hμH hdiagH) = P
    rw [MultiBlockCompression.gaugeMatrix_conjTriangularGauge, ← hrT, Matrix.mul_assoc,
      ← Matrix.mul_assoc T, Matrix.mul_nonsing_inv (A := T) hdetT, Matrix.one_mul,
      Matrix.mul_assoc]
    exact (congrArg (P * ·) hGiG).trans (Matrix.mul_one P)
  · change gaugeMatrixInv (Q₀.conjTriangularGauge htH hμH hdiagH) * e = E
    rw [MultiBlockCompression.gaugeMatrixInv_conjTriangularGauge,
      Matrix.nonsing_inv_nonsing_inv (A := T) hdetT, Matrix.mul_assoc, hTe, ← Matrix.mul_assoc]
    exact (congrArg (· * E) hGiG).trans (Matrix.one_mul E)

end FlagAux

/-! ### Every reduction pair sits in a flag -/

end MPSTensor

namespace MPTensor.IsReduction

open MPSTensor WordAlgebra

variable {α : Type*} {D c : ℕ} {B : MPTensor α (Fin D)} {C : MPTensor α (Fin c)}

variable {P : Matrix (Fin c) (Fin D) ℂ} {E : Matrix (Fin D) (Fin c) ℂ}

/-- **Every reduction pair sits in a flag**. For
a reduction pair `(P, E)` onto an irreducible `C` with `c ≥ 1`, the subspaces `K` and `U`
(`reachableKer B P E` and `reachable B E`) are consecutive members of an invariant flag of `B`. -/
theorem exists_compositionSeries_map_eq_reachableKer_and_map_eq_reachable
    (h : IsReduction B C P E) (hirr : Matrix.IsIrreducibleAction C) (hc : 0 < c) :
    ∃ s : CompositionSeries (Submodule (WordAlgebra α) B.WordModule),
      s.head = ⊥ ∧ s.last = ⊤ ∧ ∃ k : Fin s.length,
        ((s k.castSucc).restrictScalars ℂ).map (B.wordRep.asModuleEquiv).toLinearMap =
            reachableKer B P E ∧
          ((s k.succ).restrictScalars ℂ).map (B.wordRep.asModuleEquiv).toLinearMap =
            reachable B E := by
  obtain ⟨K', U', hcov, hU, hK, -⟩ := exists_covBy_and_map_eq h hirr hc
  obtain ⟨s, h0, h1, k, hk0, hk1⟩ := exists_compositionSeries_eq_of_covBy hcov
  exact ⟨s, h0, h1, k, by rw [hk0, hK], by rw [hk1, hU]⟩

/-- A tensor with a nonzero letter has positive bond dimension. -/
private theorem pos_of_exists_ne_zero (h : ∃ i, C i ≠ 0) : 0 < c := by
  obtain ⟨i, hi⟩ := h
  refine Nat.pos_of_ne_zero fun hc => hi ?_
  subst hc
  exact Subsingleton.elim _ _

/-- The reachable subspace does not change under a change of basis of the target. -/
private theorem reachable_mul_eq {c' : ℕ} {E : Matrix (Fin D) (Fin c) ℂ}
    {X : Matrix (Fin c') (Fin c) ℂ} {Y : Matrix (Fin c) (Fin c') ℂ} (hYX : Y * X = 1) :
    reachable B (E * Y) = reachable B E := by
  refine le_antisymm (Submodule.span_le.2 (Set.iUnion_subset fun w => ?_))
    (Submodule.span_le.2 (Set.iUnion_subset fun w => ?_))
  · rintro _ ⟨v, rfl⟩
    have := evalWord_mulVec_mem_reachable B E w (Y *ᵥ v)
    rwa [Matrix.mulVec_mulVec _ E Y] at this
  · rintro _ ⟨v, rfl⟩
    have := evalWord_mulVec_mem_reachable B (E * Y) w (X *ᵥ v)
    rwa [Matrix.mulVec_mulVec _ (E * Y), Matrix.mul_assoc, hYX, Matrix.mul_one] at this

/-- **A reduction pair is the pair of a block of a reduction.** Let `(P, E)` be a reduction pair of
`B` onto an admissible `C`. There are an invariant flag `s` of `B` in which `K = reachableKer B P E`
and `U = reachable B E` are consecutive, with `U / K` a nonzero step `k`, and a reduction `Q` of `B`
onto the tensors of the nonzero steps of `s`, with flag `s`, whose maps at `k` are `P` and `E` up to
the change of basis `X` between `C` and the tensor of the step. -/
theorem exists_multiBlockCompression_left_eq_and_right_eq (h : IsReduction B C P E)
    (hC : IsAdmissible C) :
    ∃ (s : CompositionSeries (Submodule (WordAlgebra α) B.WordModule)) (k : Fin s.length)
      (hk : k ∈ nonzeroSteps s) (Q : MultiBlockCompression B (nonzeroSteps s) (stepTensor s))
      (hr : s.length = (nonzeroSteps s).card + Q.z)
      (X : Matrix (Fin (Module.finrank ℂ (flagStep s k))) (Fin c) ℂ)
      (Y : Matrix (Fin c) (Fin (Module.finrank ℂ (flagStep s k))) ℂ),
      X * Y = 1 ∧ Y * X = 1 ∧
        ((s k.castSucc).restrictScalars ℂ).map (B.wordRep.asModuleEquiv).toLinearMap =
          reachableKer B P E ∧
        ((s k.succ).restrictScalars ℂ).map (B.wordRep.asModuleEquiv).toLinearMap =
          reachable B E ∧
        (∀ j : Fin (s.length + 1), Q.flag (Fin.cast (congrArg (· + 1) hr) j) = s j) ∧
        Q.left ⟨k, hk⟩ = X * P ∧ Q.right ⟨k, hk⟩ = E * Y := by
  classical
  have hc := pos_of_exists_ne_zero hC.2
  obtain ⟨K', U', hcov, hU, hK, ⟨q⟩⟩ := exists_covBy_and_map_eq h hC.1 hc
  obtain ⟨s, hs0, hs1, k, rfl, rfl⟩ := exists_compositionSeries_eq_of_covBy hcov
  obtain ⟨f⟩ := nonempty_linearEquiv_wordModule_moduleTensor (α := α) (flagStep s k)
  obtain ⟨X, Y, hXY, hYX, hint⟩ := isGaugeRelated_of_linearEquiv (f.symm.trans q)
  have hk : k ∈ nonzeroSteps s := mem_nonzeroSteps.2 <| by
    obtain ⟨i, x, hx⟩ := exists_ofWord_smul_ne_zero_of_exists_ne_zero hC.2
    exact ⟨i, q.symm x, fun h0 => hx (q.symm.injective (by rw [map_smul, h0, map_zero]))⟩
  obtain ⟨Q₀, hr, hflag, hord⟩ := exists_multiBlockCompression_flag_eq hs0 hs1
  have hint' (w : List α) : X * Kraus.evalWord C w * Y = Kraus.evalWord (stepTensor s k) w := by
    rw [← Kraus.evalWord_intertwine _ _ X hint, Matrix.mul_assoc, hXY, Matrix.mul_one]
  have hred : IsReduction B (stepTensor s k) (X * P) (E * Y) :=
    ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, h.mul_eq_one, Matrix.one_mul, hXY],
      fun w => by rw [← hint', ← h.evalWord]; simp only [Matrix.mul_assoc]⟩
  have hkerX : reachableKer B (X * P) (E * Y) = reachableKer B P E := by
    ext v
    rw [mem_reachableKer_iff, mem_reachableKer_iff, reachable_mul_eq hYX, ← Matrix.mulVec_mulVec]
    refine and_congr_right fun _ => ⟨fun h0 => ?_, fun h0 => by rw [h0, Matrix.mulVec_zero]⟩
    rw [← Matrix.one_mulVec (P *ᵥ v), ← hYX, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  obtain ⟨H, ht, μ, hμ, hdiag, hl, hr'⟩ := exists_conjTriangular_leftRow_eq_and_rightCol_eq Q₀
    (Sum.inl ⟨k, hk⟩) (P := X * P) (E := E * Y) hred
    (by rw [reachable_mul_eq hYX, ← hU, ← hflag k.succ, hord k hk]; rfl)
    (by rw [hkerX, ← hK, ← hflag k.castSucc, hord k hk]; rfl)
    (fun Z hZ => exists_eq_smul_one_of_intertwines (isAdmissible_stepTensor hk).1 hZ)
    (pos_of_exists_ne_zero (isAdmissible_stepTensor hk).2)
  exact ⟨s, k, hk, Q₀.conjTriangular ht hμ hdiag, hr, X, Y, hXY, hYX, hK, hU,
    fun j => (MultiBlockCompression.conjTriangular_flag ..).trans (hflag j), hl, hr'⟩

/-- **A reduction pair onto a zero letter is the pair of a zero block.** Let `(P, E)` be a reduction
pair of `B` onto the zero tensor of bond dimension one. There are an invariant flag `s` of `B` in
which `reachableKer B P E` and `reachable B E` are consecutive, at a zero step `k`, and a reduction
of `B` onto the tensors of the nonzero steps of `s`, with flag `s`, whose maps at the zero block in
position `k` are `P` and `E`. -/
theorem exists_multiBlockCompression_leftRow_inr_eq_and_rightCol_inr_eq
    {P : Matrix (Fin 1) (Fin D) ℂ} {E : Matrix (Fin D) (Fin 1) ℂ}
    (h : IsReduction B (0 : MPTensor α (Fin 1)) P E) :
    ∃ (s : CompositionSeries (Submodule (WordAlgebra α) B.WordModule)) (k : Fin s.length)
      (Q : MultiBlockCompression B (nonzeroSteps s) (stepTensor s)) (t : Fin Q.z)
      (hr : s.length = (nonzeroSteps s).card + Q.z),
      ((s k.castSucc).restrictScalars ℂ).map (B.wordRep.asModuleEquiv).toLinearMap =
          reachableKer B P E ∧
        ((s k.succ).restrictScalars ℂ).map (B.wordRep.asModuleEquiv).toLinearMap =
          reachable B E ∧
        (∀ j : Fin (s.length + 1), Q.flag (Fin.cast (congrArg (· + 1) hr) j) = s j) ∧
        Q.ord (Sum.inr t) = Fin.cast hr k ∧
        Q.leftRow (Sum.inr t) = P ∧ Q.rightCol (Sum.inr t) = E := by
  classical
  have hirr : Matrix.IsIrreducibleAction (0 : MPTensor α (Fin 1)) := fun W _ => by
    have : IsSimpleModule ℂ (Fin 1 → ℂ) :=
      isSimpleModule_iff_finrank_eq_one.2 (by simp)
    exact eq_bot_or_eq_top W
  obtain ⟨K', U', hcov, hU, hK, ⟨q⟩⟩ := exists_covBy_and_map_eq h hirr Nat.one_pos
  obtain ⟨s, hs0, hs1, k, rfl, rfl⟩ := exists_compositionSeries_eq_of_covBy hcov
  have hk : k ∉ nonzeroSteps s := fun hk => by
    obtain ⟨i, x, hx⟩ := mem_nonzeroSteps.1 hk
    refine hx (q.injective ?_)
    apply (MPTensor.wordRep (0 : MPTensor α (Fin 1))).asModuleEquiv.injective
    rw [map_smul, asModuleEquiv_letter_smul, map_zero, map_zero]
    exact Matrix.zero_mulVec _
  obtain ⟨Q₀, hr, hflag, hord⟩ := exists_multiBlockCompression_flag_eq hs0 hs1
  obtain ⟨t, ht⟩ : ∃ t, Q₀.ord (Sum.inr t) = Fin.cast hr k := by
    obtain ⟨⟨j, hj⟩ | t, hb⟩ := Q₀.ord.surjective (Fin.cast hr k)
    · exact absurd (Fin.cast_injective hr ((hord j hj).symm.trans hb) ▸ hj) hk
    · exact ⟨t, hb⟩
  obtain ⟨H, htr, μ, hμ, hdiag, hl, hr'⟩ := exists_conjTriangular_leftRow_eq_and_rightCol_eq Q₀
    (Sum.inr t) (P := P) (E := E) h (by rw [← hU, ← hflag k.succ, ht]; rfl)
    (by rw [← hK, ← hflag k.castSucc, ht]; rfl)
    (fun X _ => ⟨X (0 : Fin 1) (0 : Fin 1), Matrix.ext fun i j => by
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      obtain rfl := Subsingleton.elim (α := Fin 1) j 0
      exact (mul_one _).symm⟩) Nat.one_pos
  exact ⟨s, k, Q₀.conjTriangular htr hμ hdiag, t, hr, hK, hU,
    fun j => (MultiBlockCompression.conjTriangular_flag ..).trans (hflag j), ht, hl, hr'⟩

end MPTensor.IsReduction
