/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.RectangleCoproduct
public import Mathlib.RingTheory.Bialgebra.Basic

/-!
# The bialgebra of rectangles with empty sides

For the exchange equations of Wang, arXiv:2409.17215, (1) and (2),
the two endpoint conditions supply an empty word and an empty stack.
They give the unit and the counit of the simultaneous image. Splitting
at an intermediate physical index is well defined by the same open
stack multiplication as for the positive table. This realizes the
letter coproduct directly on the measured rows.
-/

@[expose] public section

noncomputable section

open Module Submodule
open scoped TensorProduct

namespace MPOTensor.Rectangle.Unital

variable {d D : ℕ} (M : MPOTensor d D)

/-- Simultaneous matrices on all stacks, including a scalar at height zero. -/
abbrev Levels (D : ℕ) := (j : ℕ) → Matrix (Fin (D ^ j)) (Fin (D ^ j)) ℂ

/-- One physical input and output word, evaluated on all layers. -/
def row (i : ℕ) (σ τ : Fin i → Fin d) : Levels D :=
  fun j ↦ evalWord (stackedTensor M j) (List.ofFn σ) (List.ofFn τ)

theorem row_zero (σ τ : Fin 0 → Fin d) : row M 0 σ τ = 1 := by
  funext j
  simp [row]

theorem row_mul {i j : ℕ} (σ τ : Fin i → Fin d) (υ ω : Fin j → Fin d) :
    row M i σ τ * row M j υ ω =
      row M (i + j) (Fin.append σ υ) (Fin.append τ ω) := by
  funext l
  simp only [Pi.mul_apply, row, List.ofFn_fin_append]
  rw [evalWord_append _ _ _ _ _ (by simp)]

/-- The simultaneous word algebra with the empty sides retained. -/
def model : Subalgebra ℂ (Levels D) :=
  (span ℂ (Set.range fun s : (i : ℕ) × (Fin i → Fin d) × (Fin i → Fin d) ↦
    row M s.1 s.2.1 s.2.2)).toSubalgebra
    (subset_span ⟨⟨0, Fin.elim0, Fin.elim0⟩, row_zero M _ _⟩)
    (fun _ _ hx hy ↦ mul_mem_span _ (by
      rintro _ ⟨⟨i, σ, τ⟩, rfl⟩ _ ⟨⟨j, υ, ω⟩, rfl⟩
      exact ⟨⟨i + j, Fin.append σ υ, Fin.append τ ω⟩, (row_mul M σ τ υ ω).symm⟩) hx hy)

/-- A word as an element of the simultaneous algebra. -/
def word (i : ℕ) (σ τ : Fin i → Fin d) : model M :=
  ⟨row M i σ τ, subset_span ⟨⟨i, σ, τ⟩, rfl⟩⟩

theorem word_span : span ℂ (Set.range fun s : (i : ℕ) × (Fin i → Fin d) × (Fin i → Fin d) ↦
    word M s.1 s.2.1 s.2.2) = ⊤ := by
  apply Submodule.map_injective_of_injective (model M).toSubmodule.injective_subtype
  rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
  rfl

theorem word_mul {i j : ℕ} (σ τ : Fin i → Fin d) (υ ω : Fin j → Fin d) :
    word M i σ τ * word M j υ ω =
      word M (i + j) (Fin.append σ υ) (Fin.append τ ω) :=
  Subtype.ext (row_mul M σ τ υ ω)

/-- A single physical letter with all stack entries retained. -/
def letter (i j : Fin d) := word M 1 (fun _ ↦ i) (fun _ ↦ j)

theorem letter_apply (i j : Fin d) (l : ℕ) :
    (letter M i j).val l = stackedTensor M l (i, j) := by
  change row M 1 (fun _ ↦ i) (fun _ ↦ j) l = _
  simp [row, List.ofFn_succ]

/-- One entry in the simultaneous representation, with the height marked. -/
def coord (s : (l : ℕ) × Fin (D ^ l) × Fin (D ^ l)) : Dual ℂ (model M) where
  toFun x := x.val s.1 s.2.1 s.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem split_exists :
    ∃ δ : model M →ₗ[ℂ] model M ⊗[ℂ] model M, ∀ i (σ τ : Fin i → Fin d),
      δ (word M i σ τ) = ∑ ρ : Fin i → Fin d, word M i σ ρ ⊗ₜ[ℂ] word M i ρ τ := by
  have h (x : model M) (hx : ∀ s, coord M s x = 0) : x = 0 := by
    apply Subtype.ext
    ext j a b
    exact hx ⟨j, a, b⟩
  let t (s : (i : ℕ) × (Fin i → Fin d) × (Fin i → Fin d)) :=
    ∑ ρ : Fin s.1 → Fin d, word M s.1 s.2.1 ρ ⊗ₜ[ℂ] word M s.1 ρ s.2.2
  have hp := exists_tensorMap_iff_boundary_pairs
    (fun s ↦ word M s.1 s.2.1 s.2.2) t h h
  simp only [Sigma.forall, Prod.forall, t, map_sum, TensorProduct.dualDistrib_apply] at hp
  apply hp.mpr
  intro j a b l c e
  obtain ⟨u, v, h⟩ := stack_entry_product M a b c e
  exact ⟨coord M ⟨j + l, u, v⟩, h⟩

private def split : model M →ₗ[ℂ] model M ⊗[ℂ] model M :=
  (split_exists M).choose

private theorem split_word (i : ℕ) (σ τ : Fin i → Fin d) :
    split M (word M i σ τ) = ∑ ρ : Fin i → Fin d, word M i σ ρ ⊗ₜ[ℂ] word M i ρ τ :=
  (split_exists M).choose_spec i σ τ

private theorem split_mul : ∀ x y, split M (x * y) = split M x * split M y := by
  apply (LinearMap.map_mul_iff (split M)).mpr
  apply LinearMap.ext_on_range (word_span M)
  rintro ⟨i, σ, τ⟩
  apply LinearMap.ext_on_range (word_span M)
  rintro ⟨j, υ, ω⟩
  change split M (word M i σ τ * word M j υ ω) = split M (word M i σ τ) * split M (word M j υ ω)
  rw [word_mul, split_word, split_word, split_word]
  exact contract_append _ _ _ _ _ _
    (fun μ ν ↦ word_mul M σ μ υ ν) (fun μ ν ↦ word_mul M μ τ ν ω)

private theorem split_one : split M 1 = 1 := by
  have h (σ τ : Fin 0 → Fin d) : word M 0 σ τ = 1 := Subtype.ext (row_zero M σ τ)
  have he := split_word M 0 Fin.elim0 Fin.elim0
  simpa only [Fintype.sum_unique, h, Algebra.TensorProduct.one_def] using! he

/-- There is a multiplicative splitting on all simultaneous word matrices. -/
theorem exists_split :
    ∃ δ : model M →ₐ[ℂ] model M ⊗[ℂ] model M, ∀ i (σ τ : Fin i → Fin d),
      δ (word M i σ τ) = ∑ ρ : Fin i → Fin d, word M i σ ρ ⊗ₜ[ℂ] word M i ρ τ :=
  ⟨.ofLinearMap (split M) (split_one M) (split_mul M), split_word M⟩

/-- Vertical splitting as an algebra homomorphism. -/
def delta : model M →ₐ[ℂ] model M ⊗[ℂ] model M := (exists_split M).choose

theorem delta_word (i : ℕ) (σ τ : Fin i → Fin d) :
    delta M (word M i σ τ) = ∑ ρ : Fin i → Fin d, word M i σ ρ ⊗ₜ[ℂ] word M i ρ τ :=
  (exists_split M).choose_spec i σ τ

/-- The scalar reading at height zero. -/
def eps : model M →ₐ[ℂ] ℂ :=
  .ofLinearMap ⟨⟨fun x ↦ x.val 0 0 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    (Matrix.one_apply_eq 0) (fun x y ↦ by
      have h (A B : Matrix (Fin 1) (Fin 1) ℂ) : (A * B) 0 0 = A 0 0 * B 0 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_one]
      exact h (x.val 0) (y.val 0))

theorem eps_word (i : ℕ) (σ τ : Fin i → Fin d) :
    eps M (word M i σ τ) = if σ = τ then 1 else 0 := empty_stack M σ τ

theorem hom_ext {A : Type} [Ring A] [Algebra ℂ A] {f g : model M →ₐ[ℂ] A}
    (h : ∀ i (σ τ : Fin i → Fin d), f (word M i σ τ) = g (word M i σ τ)) : f = g := by
  apply AlgHom.toLinearMap_injective
  apply LinearMap.ext_on_range (word_span M)
  rintro ⟨i, σ, τ⟩
  exact h i σ τ

/-- The bialgebra realized by the open rectangles including both empty sides. -/
instance modelBialgebra : Bialgebra ℂ (model M) :=
  Bialgebra.ofAlgHom (delta M) (eps M)
    (hom_ext M fun i σ τ ↦ by
      simp only [AlgHom.comp_apply, delta_word, map_sum, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
        AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_tmul]
      rw [Finset.sum_comm])
    (hom_ext M fun i σ τ ↦ by
      simp [delta_word, eps_word, TensorProduct.ite_tmul])
    (hom_ext M fun i σ τ ↦ by
      simp [delta_word, eps_word, TensorProduct.tmul_ite])

theorem comul_word (i : ℕ) (σ τ : Fin i → Fin d) :
    Coalgebra.comul (R := ℂ) (word M i σ τ) =
      ∑ ρ : Fin i → Fin d, word M i σ ρ ⊗ₜ[ℂ] word M i ρ τ :=
  delta_word M i σ τ

theorem counit_word (i : ℕ) (σ τ : Fin i → Fin d) :
    Coalgebra.counit (R := ℂ) (word M i σ τ) = if σ = τ then 1 else 0 :=
  empty_stack M σ τ

/-- A one-layer boundary representation with the trivial first factor removed. -/
def readout : model M →ₐ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
  let e : Fin (D ^ 1) ≃ Fin D :=
    (@finProdFinEquiv 1 D).symm.trans (Equiv.uniqueProd (Fin D) (Fin 1))
  (Matrix.reindexAlgEquiv ℂ ℂ e).toAlgHom.comp
    ((Pi.evalAlgHom ℂ (fun j ↦ Matrix (Fin (D ^ j)) (Fin (D ^ j)) ℂ) 1).comp
      (model M).val)

theorem readout_letter (i j : Fin d) : readout M (letter M i j) = M (i, j) := by
  ext a b
  change (letter M i j).val 1 (finProdFinEquiv ((0 : Fin 1), a))
    (finProdFinEquiv ((0 : Fin 1), b)) = _
  rw [letter_apply]
  change mulTensor (idTensor d) M (i, j) (finProdFinEquiv ((0 : Fin 1), a))
    (finProdFinEquiv ((0 : Fin 1), b)) = _
  have h (k : Fin d) : idTensor d (i, k) 0 0 = if i = k then 1 else 0 := by
    by_cases h : i = k <;> simp [idTensor, h]
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, h]

theorem comul_letter (i j : Fin d) :
    Coalgebra.comul (R := ℂ) (letter M i j) =
      ∑ k, letter M i k ⊗ₜ[ℂ] letter M k j := by
  unfold letter
  rw [comul_word, ← (Equiv.funUnique (Fin 1) (Fin d)).symm.sum_comp]
  rfl

theorem counit_letter (i j : Fin d) :
    Coalgebra.counit (R := ℂ) (letter M i j) = if i = j then 1 else 0 := by
  unfold letter
  simp [counit_word, funext_iff]

end MPOTensor.Rectangle.Unital
