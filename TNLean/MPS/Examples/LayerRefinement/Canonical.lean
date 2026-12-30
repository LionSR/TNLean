/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.CharacterGauge
public import TNLean.MPS.FundamentalTheorem.Refinement.LayerCycles
public import TNLean.MPS.FundamentalTheorem.Refinement.LayerSchedule
import TNLean.MPS.Examples.LayerRefinement.Classification
import TNLean.MPS.Examples.LayerRefinement.Rank
import QICLean.Channel.KrausMap.KrausUnitaryFreedom
import QICLean.Channel.KrausMap.KrausMap

/-!
# A minimal tensor for each root

Remove the zero letters on the inactive layers. The remaining tensor is
exactly the universal cyclic refinement, up to a diagonal change of virtual
basis. Any other realization is obtained by isometrically mixing these letters.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of matrix product
  states: theory and applications*, arXiv:1708.00029, Section 4.1.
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

open LayerCycles

variable [DecidableEq ι] {t : ι → ℝ} {p : ℕ} [NeZero p]

local notation "Letter" => Fin (2 ^ Fintype.card ι)

variable (s : Schedule t p)

local notation "Fine" => Fin (2 ^ Fintype.card s.marks)
local notation "Phase" => AddChar ({i // i ∉ s.marks} → Fin 4) ℂ

/-- One qubit for each marked layer. -/
noncomputable def minimalTensor : MPSTensor (2 ^ Fintype.card s.marks) (4 ^ Fintype.card ι) :=
  root s.slots.symm (fun a ↦ tensor (t a.val))

/-- The physical labels of a block recover the coarse configuration. -/
theorem block_minimalTensor :
    Kraus.block (minimalTensor s) p = Kraus.reindexPhysical (labels s.slots.symm 2) (stack t) := by
  have ht (i : ι) : t (s.slots.symm i).1.val = t i := by
    simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using
      (s.slots_label (s.slots.symm i).1 (s.slots.symm i).2).symm
  rw [minimalTensor, block_root]
  simp only [ht, stack]

private theorem minimalTensor_eq (a : Fine) :
    minimalTensor s a = cycleTensor t s.perm s.marks 1 (embed s.marks a) := by
  ext i j
  obtain ⟨x, rfl⟩ := (code).surjective i
  obtain ⟨y, rfl⟩ := (code).surjective j
  simp only [minimalTensor, root_apply, cycleTensor, Matrix.of_apply, _root_.one_apply, one_mul,
    layerProduct, layerMatrix_apply, Equiv.symm_apply_apply, embed]
  refine prod_congr rfl fun i _ ↦ ?_
  obtain ⟨⟨b, r⟩, rfl⟩ := s.slots.surjective i
  have hprev : (reorder s.perm).symm y (s.slots (b, r)) = y (s.slots (b, r - 1)) := by
    change y (s.perm.symm (s.slots (b, r))) = _
    apply congrArg y
    apply s.perm.injective
    rw [Equiv.apply_symm_apply, s.slots_next, sub_add_cancel]
  simp only [Equiv.symm_apply_apply, hprev]
  by_cases hr : r = 0
  · subst r
    simp [s.slots_zero, b.property, marked]
  · have hnm : s.slots (b, r) ∉ s.marks := by
      intro hm
      have he := s.slots_zero ⟨_, hm⟩
      exact hr (congrArg Prod.snd (s.slots.injective he.symm))
    simp [hr, hnm, marked]
    rfl

theorem mapLM_minimalTensor :
    Kraus.mapLM (minimalTensor s) = Kraus.mapLM (cycleTensor t s.perm s.marks 1) := by
  ext X : 1
  rw [Kraus.transferMap_apply, Kraus.transferMap_apply]
  refine Fintype.sum_of_injective (embed s.marks) (embed_injective s.marks) _ _ ?_ ?_
  · intro a ha
    have h : cycleTensor t s.perm s.marks 1 a = 0 := by
      ext x y
      simp [cycleTensor, zero_off_embed t s.marks a ha]
    rw [h, Matrix.zero_mul, Matrix.zero_mul]
  · intro a
    rw [minimalTensor_eq]

/-- Move a diagonal gauge to the two virtual legs. -/
noncomputable def gaugedTensor (ψ : Phase) :
    MPSTensor (2 ^ Fintype.card s.marks) (4 ^ Fintype.card ι) :=
  fun j ↦ gaugeMatrix s.marks ψ * minimalTensor s j * (gaugeMatrix s.marks ψ)ᴴ

private theorem gaugedTensor_apply (ψ : Phase) (X : Mat) :
    Kraus.mapLM (gaugedTensor s ψ) X = gaugeMatrix s.marks ψ *
      Kraus.mapLM (cycleTensor t s.perm s.marks 1)
        ((gaugeMatrix s.marks ψ)ᴴ * X * gaugeMatrix s.marks ψ) * (gaugeMatrix s.marks ψ)ᴴ := by
  rw [← mapLM_minimalTensor]
  simp only [Kraus.transferMap_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [gaugedTensor, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

omit [NeZero p] [DecidableEq ι] in
/-- An exact transfer root needs at least one qubit for every \(p\) layers. -/
theorem fine_dimension_le {f : ℕ} (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 0 < p)
    {R : MPSTensor f (4 ^ Fintype.card ι)} (h : Kraus.mapLM R ^ p = Kraus.mapLM (stack t)) :
    2 ^ (Fintype.card ι / p) ≤ f := by
  rw [← choiRank_root ht hp (Kraus.isCPMap_mapLM R) h]
  exact Channel.choiRank_le_of_hasKrausCard ⟨R, fun X ↦ Kraus.transferMap_apply _ X⟩

/-- On the target bond all transfer roots are minimal cyclic tensors up
to a diagonal virtual gauge and an isometry into the fine alphabet. -/
theorem exists_gaugedTensor {f : ℕ} (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    {R : MPSTensor f (4 ^ Fintype.card ι)} (h : Kraus.mapLM R ^ p = Kraus.mapLM (stack t)) :
    ∃ (s : Schedule t p) (ψ : AddChar ({i // i ∉ s.marks} → Fin 4) ℂ)
      (V : Matrix (Fin f) (Fin (2 ^ Fintype.card s.marks)) ℂ), Vᴴ * V = 1 ∧
        R = fun a ↦ ∑ j, V a j • gaugedTensor s ψ j := by
  have hp := NeZero.pos p
  obtain ⟨σ, A, χ, hs, hc, hw, hχ, he⟩ :=
    (cp_root_iff_cycleTensor ht hp _).mp ⟨Kraus.isCPMap_mapLM R, h⟩
  let s : Schedule t p := ⟨σ, A, hs, hc, hw⟩
  obtain ⟨ψ, hψ⟩ := cycleTensor_gauge ht hp hc hw hχ
  have hmap : Kraus.mapLM R = Kraus.mapLM (gaugedTensor s ψ) := by
    rw [he]
    exact LinearMap.ext fun X ↦ (hψ X).trans (gaugedTensor_apply s ψ X).symm
  have hcard : Fintype.card (Fin (2 ^ Fintype.card s.marks)) ≤ Fintype.card (Fin f) := by
    have heq : Fintype.card s.marks = Fintype.card ι / p := by
      rw [Fintype.card_coe, ← s.card_marks, Nat.mul_div_cancel _ hp]
    rw [Fintype.card_fin, Fintype.card_fin, heq]
    exact fine_dimension_le ht hp h
  obtain ⟨V, hV, hv⟩ := (kraus_isometry_freedom_iff R (gaugedTensor s ψ) hcard).mp
    (fun X ↦ LinearMap.congr_fun hmap X)
  exact ⟨s, ψ, V, hV, funext hv⟩

end MPSTensor.ReflectionShift
