/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.Classification
import TNLean.MPS.FundamentalTheorem.Refinement.GridCancellation

/-!
# Commuting complements of the layers

Every weight-preserving permutation, active set and character gives
a unital channel that can be completed to the stack in either order.
The complement is unique among unital completely positive maps, even
for singular stacks.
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

local notation "Site" => Matrix (Fin 4) (Fin 4) ℂ

variable [DecidableEq ι] {t : ι → ℝ} {σ : Equiv.Perm ι}

private theorem pair_product (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    (hs : ∀ i, t (σ i) = t i) {A B : Finset ι} (hab : ∀ i, i ∈ B ↔ σ i ∉ A)
    {χ ψ : AddChar Cfg ℂ} (hp : ∀ x, χ x * ψ (reorder σ x) = 1) :
    Kraus.mapLM (cycleTensor t σ A χ) * Kraus.mapLM (cycleTensor t σ.symm B ψ) =
      Kraus.mapLM (stack t) := by
  let F := Kraus.mapLM (cycleTensor t σ A χ)
  let G := Kraus.mapLM (cycleTensor t σ.symm B ψ)
  have he (X : ι → Site) (x y : Cfg) :
      F (G (layerMatrix X)) (code x) (code y) =
        Kraus.mapLM (stack t) (layerMatrix X) (code x) (code y) := by
    let Y i := Kraus.mapLM (marked t B i) (X (σ i))
    have hG (z w : Cfg) : G (layerMatrix X) (code z) (code w) =
        ψ (z - w) * ∏ i, Y i (z i) (w i) := by
      rw [show G = Kraus.mapLM (cycleTensor t σ.symm B ψ) from rfl,
        cycleTensor_apply ht σ.symm B ψ (fun _ ↦ 1) X _ (fun z w ↦ by
          rw [layerMatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, one_mul]),
        mul_one]
      rfl
    rw [show F = Kraus.mapLM (cycleTensor t σ A χ) from rfl, cycleTensor_apply ht σ A χ ψ Y _ hG,
      hp, one_mul, stack, transferMap_layerProduct, layerMatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine prod_congr rfl fun i _ ↦ ?_
    have ht' : t (σ.symm i) = t i := by simpa using (hs (σ.symm i)).symm
    unfold Y
    rw [marked_apply, marked_apply, ht', Equiv.apply_symm_apply]
    by_cases hi : i ∈ A <;> simp [hab, hi]
  exact ext_of_entry fun x y z w ↦ by
    rw [entry, entry, ← layerMatrix_single]
    exact he _ x y

/-- **All commuting factors.** The converse to the normal form.
For any active subset and any character, a parameter-preserving
permutation gives a channel factor. Its unique commuting complement
uses the inverse permutation and the remaining layers. -/
theorem cycleTensor_complement (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    (hs : ∀ i, t (σ i) = t i) (A : Finset ι) (χ : AddChar Cfg ℂ) :
    ∃! G : End, IsChannel G ∧ G 1 = 1 ∧
      Kraus.mapLM (cycleTensor t σ A χ) * G = Kraus.mapLM (stack t) ∧
      G * Kraus.mapLM (cycleTensor t σ A χ) = Kraus.mapLM (stack t) := by
  let B := univ.filter fun i ↦ σ i ∉ A
  let T : Cfg →+ Cfg := ⟨⟨reorder σ.symm, rfl⟩, fun _ _ ↦ rfl⟩
  let ψ := (χ⁻¹).compAddMonoidHom T
  have hab (i : ι) : i ∈ B ↔ σ i ∉ A := by simp [B]
  have hba (i : ι) : i ∈ A ↔ σ.symm i ∉ B := by simp [hab]
  have hp (x : Cfg) : χ x * ψ (reorder σ x) = 1 := by
    have he : T (reorder σ x) = x := by
      funext i
      change x (σ (σ.symm i)) = _
      rw [Equiv.apply_symm_apply]
    unfold ψ
    rw [AddChar.compAddMonoidHom_apply, he, AddChar.inv_apply,
      ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hq (x : Cfg) : ψ x * χ (reorder σ.symm x) = 1 := by
    have he : reorder σ (reorder σ.symm x) = x := by ext i; simp [reorder_apply]
    simpa only [he, mul_comm] using hp (reorder σ.symm x)
  have ht' (i : ι) : t (σ.symm i) = t i := by simpa using (hs (σ.symm i)).symm
  have hfg := pair_product ht hs hab hp
  have hgf := pair_product ht ht' hba hq
  have hc := isChannel_cycleTensor ht σ.symm B ψ
  have h₁ := cycleTensor_one ht σ.symm B ψ
  refine ⟨_, ⟨hc, h₁, hfg, hgf⟩, fun H ⟨hH, _, hfh, _⟩ ↦ ?_⟩
  exact LayerCut.HasProductGrid.cancel_left (ι := ι) (hfh.symm ▸ hasProductGrid_stack ht)
    (isChannel_cycleTensor ht σ A χ).cp hH.cp hc.cp (hfh.trans hfg.symm)

/-- A channel factor commutes with its CP complement exactly when it
is one of the listed maps. The complement is unique even if the
competing factorizations are not assumed to commute. -/
theorem commute_iff_cycleTensor (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    {F G : End} (hF : IsChannel F) (hG : IsCPMap G) (he : F * G = Kraus.mapLM (stack t)) :
    Commute F G ↔ ∃ (σ : Equiv.Perm ι) (A : Finset ι) (χ : AddChar Cfg ℂ),
      (∀ i, t (σ i) = t i) ∧ F = Kraus.mapLM (cycleTensor t σ A χ) := by
  constructor
  · intro h
    obtain ⟨σ, A, χ, hs, hf, _⟩ := commuting_factor_form ht hF.cp hG
      (unital_factors ht hF hG he).2 he (h.eq.symm.trans he)
    exact ⟨σ, A, χ, hs, hf⟩
  · rintro ⟨σ, A, χ, hs, rfl⟩
    obtain ⟨H, ⟨hH, _, hfh, hhf⟩, _⟩ := cycleTensor_complement ht hs A χ
    have h := LayerCut.HasProductGrid.cancel_left (ι := ι) (he.symm ▸ hasProductGrid_stack ht)
      hF.cp hG hH.cp (he.trans hfh.symm)
    subst G
    exact hfh.trans hhf.symm

end MPSTensor.ReflectionShift
