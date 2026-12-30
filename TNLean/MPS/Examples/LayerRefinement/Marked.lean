/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.Entries
public import TNLean.MPS.Examples.LayerRefinement.ProbeBasis
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Kraus.Wielandt.KrausRectangularComposition
import Mathlib.Tactic.FinCases

/-!
# Applying the transfer map to a subset of layers

Inactive layers carry identity operators. Removing their zero letters
gives a tensor indexed just by the qubits of the active set.
-/
@[expose] public section

open Matrix Finset

namespace MPSTensor.ReflectionShift

open Refinement

variable {ι : Type*} [Fintype ι]

local notation "Cfg" => (ι → Fin 4)
local notation "Bond" => Fin (4 ^ Fintype.card ι)
local notation "Mat" => Matrix Bond Bond ℂ
local notation "End" => Module.End ℂ Mat
local notation "code" => layerEquiv ι 4

open LayerCut

local notation "Letter" => Fin (2 ^ Fintype.card ι)

local notation "Site" => Matrix (Fin 4) (Fin 4) ℂ

variable [DecidableEq ι] {t : ι → ℝ}

/-- The two letters are the original ones at an active site and identity
and zero at an inactive site. -/
noncomputable def marked (t : ι → ℝ) (A : Finset ι) (i : ι) : MPSTensor 2 4 :=
  if i ∈ A then tensor (t i) else ![1, 0]

omit [Fintype ι] in
theorem marked_apply (t : ι → ℝ) (A : Finset ι) (i : ι) (X : Site) :
    Kraus.mapLM (marked t A i) X =
      (Kraus.mapLM (tensor (t i)) ^ (if i ∈ A then 1 else 0 : ℕ)) X := by
  by_cases hi : i ∈ A
  · simp [marked, hi]
  · simp [marked, hi, Fin.sum_univ_two]

theorem entry_marked (ht : ∀ i, t i ∈ Set.Ioo 0 1) (A : Finset ι) (x x' y y' : Cfg) :
    entry (Kraus.mapLM (layerProduct (marked t A))) x x' y y' = partialEntry t A x x' y y' := by
  rw [entry, ← layerMatrix_single, transferMap_layerProduct, layerMatrix_apply, partialEntry]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [marked_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  by_cases hi : i ∈ A
  · simp only [hi, ite_true, pow_one, transfer_apply (ht i), single_apply, localEntry]
  · simp [hi, single_apply]

/-- Set all inactive physical letters to zero. -/
noncomputable def embed (A : Finset ι) (a : Fin (2 ^ Fintype.card A)) : Letter :=
  layerEquiv ι 2 fun i ↦ if hi : i ∈ A then (layerEquiv A 2).symm a ⟨i, hi⟩ else 0

theorem embed_injective (A : Finset ι) : Function.Injective (embed A) := by
  intro a b h
  have he := (layerEquiv ι 2).injective h
  apply (layerEquiv A 2).symm.injective
  funext i
  simpa [i.property] using congrFun he i.val

theorem zero_off_embed (t : ι → ℝ) (A : Finset ι) (a : Letter) (ha : a ∉ Set.range (embed A)) :
    layerProduct (marked t A) a = 0 := by
  have hn : ∃ i, i ∉ A ∧ (layerEquiv ι 2).symm a i ≠ 0 := by
    by_contra! h
    apply ha
    refine ⟨layerEquiv A 2 (fun i ↦ (layerEquiv ι 2).symm a i), ?_⟩
    apply (layerEquiv ι 2).symm.injective
    funext i
    by_cases hi : i ∈ A
    · simp [embed, hi]
    · simp [embed, hi, h i hi]
  obtain ⟨i, hi, he⟩ := hn
  have hv : marked t A i ((layerEquiv ι 2).symm a i) = 0 := by
    generalize (layerEquiv ι 2).symm a i = l at *
    fin_cases l <;> simp_all [marked]
  ext x y
  simp only [layerProduct, layerMatrix_apply, Matrix.zero_apply]
  rw [prod_eq_zero (mem_univ i) (by rw [hv]; rfl)]

/-- Only the active sites have physical qubits in this representation. -/
noncomputable def activeTensor (t : ι → ℝ) (A : Finset ι) (a : A → Fin 2) : Mat :=
  layerProduct (marked t A) (embed A (layerEquiv A 2 a))

/-- The partial transfer on the layers in \(A\). -/
noncomputable def onLayers (t : ι → ℝ) (A : Finset ι) : End :=
  Kraus.mapLM (layerProduct (marked t A))

theorem mapLM_activeTensor (t : ι → ℝ) (A : Finset ι) :
    Kraus.mapLM (activeTensor t A) = onLayers t A := by
  rw [← Kraus.mapLM_equiv (layerEquiv A 2)]
  ext X : 1
  rw [onLayers, Kraus.transferMap_apply, Kraus.transferMap_apply]
  refine Fintype.sum_of_injective (embed A) (embed_injective A) _ _ ?_ ?_
  · intro a ha
    rw [zero_off_embed t A a ha, Matrix.zero_mul, Matrix.zero_mul]
  · intro a
    simp only [activeTensor, Equiv.apply_symm_apply]

theorem bitTensor_split (t : ι → ℝ) (A : Finset ι) (c : ι → Fin 2) :
    bitTensor t c =
      activeTensor t A (registers A c).1 * activeTensor t Aᶜ (registers A c).2 := by
  rw [bitTensor_eq]
  simp only [activeTensor, embed, layerProduct, layerMatrix_mul, Equiv.symm_apply_apply]
  apply congrArg layerMatrix
  funext i
  by_cases hi : i ∈ A <;> simp [marked, hi, registers]

theorem onLayers_compl (t : ι → ℝ) (A : Finset ι) :
    onLayers t A * onLayers t Aᶜ = Kraus.mapLM (stack t) := by
  rw [← mapLM_activeTensor, ← mapLM_activeTensor, Module.End.mul_eq_comp, Kraus.mapLM_comp,
    ← Kraus.mapLM_equiv (registers A).symm, ← Kraus.mapLM_equiv (layerEquiv ι 2).symm]
  exact congrArg Kraus.mapLM (funext fun c ↦ (bitTensor_split t A c).symm)

theorem isChannel_onLayers (ht : ∀ i, t i ∈ Set.Ioo 0 1) (A : Finset ι) :
    IsChannel (onLayers t A) := by
  apply Kraus.isChannel_mapLM
  apply isTP_layerProduct
  intro i
  by_cases hi : i ∈ A
  · simpa [marked, hi] using isTP_tensor (ht i)
  · simp [marked, hi, Kraus.IsTP, Fin.sum_univ_two]

theorem onLayers_one (ht : ∀ i, t i ∈ Set.Ioo 0 1) (A : Finset ι) :
    onLayers t A 1 = 1 := by
  rw [onLayers, ← layerMatrix_one (ι := ι) (D := 4), transferMap_layerProduct]
  apply congrArg layerMatrix
  funext i
  rw [marked_apply]
  by_cases hi : i ∈ A <;> simp [hi, transfer_one (ht i)]

theorem onLayers_Z (ht : ∀ i, t i ∈ Set.Ioo 0 1) (A : Finset ι) (i : ι) :
    onLayers t A (Z i) = (if i ∈ A then clockRate (t i) else 1 : ℂ) • Z i := by
  rw [onLayers, Z_eq_layerMatrix, transferMap_layerProduct]
  ext x y
  simp only [layerMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j ↦
    (if j = i then diagonal clock else (1 : Site)) ((code).symm x j) ((code).symm y j))
    (mem_univ i), ← mul_assoc]
  congr 1
  · rw [marked_apply, ite_eq_left rfl]
    by_cases hi : i ∈ A <;> simp [hi, transfer_clock (ht i)]
  · refine prod_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right (mem_erase.mp hj).1, marked_apply]
    by_cases ha : j ∈ A <;> simp [ha, transfer_one (ht j)]

end MPSTensor.ReflectionShift
