/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.Spectrum
public import TNLean.MPS.Transfer.Irreducible.Periodic
import QICLean.Channel.Irreducible.PositiveMapSpectralCharacterization
import QICLean.Channel.KrausMap.KrausMap
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Primitive stacks and their clock eigenspaces

On the boundary \(|z|+|\Im z|=1\), the spectrum of a product of squared
transfer maps retains just the identity and single-layer modes. In particular,
the eigenspace of \(1-u+iu\) for the unsquared map detects the layers of weight \(u\).

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of matrix product
  states: theory and applications*, arXiv:1708.00029, Section 4.1.
-/

@[expose] public section

open Matrix Finset Module.End
open scoped ComplexOrder

namespace MPSTensor.ReflectionShift

open Refinement

variable {ι : Type*} [Fintype ι]

local notation "Site" => Matrix (Fin 4) (Fin 4) ℂ
local notation "Bond" => Fin (4 ^ Fintype.card ι)
local notation "Mat" => Matrix Bond Bond ℂ

/-- A stack of independent reflection and shift tensors with weights indexed by the layers. -/
noncomputable def stack (t : ι → ℝ) : MPSTensor (2 ^ Fintype.card ι) (4 ^ Fintype.card ι) :=
  layerProduct fun i ↦ tensor (t i)

/-- The coordinate read by the clock on layer \(i\). -/
noncomputable def coord (i : ι) (x : Bond) : Fin 4 := (layerEquiv ι 4).symm x i

/-- The clock on a single layer, acting as the identity on the other layers. -/
noncomputable def Z (i : ι) : Mat := diagonal (clock ∘ coord i)

theorem Z_eq_layerMatrix [DecidableEq ι] (i : ι) :
    Z i = layerMatrix fun j ↦ if j = i then diagonal clock else 1 := by
  let u (j : ι) (k : Fin 4) : ℂ := if j = i then clock k else 1
  have h (j : ι) : (if j = i then diagonal clock else 1) = diagonal (u j) := by
    by_cases hj : j = i <;> simp [u, hj]
  simp_rw [h]
  simp [Z, layerMatrix, piKronecker_diagonal, reindex_apply, submatrix_diagonal_equiv,
    u, coord, Function.comp_def]

variable {t : ι → ℝ}

/-- The transfer map of the stack is a channel. -/
theorem isChannel_stack (ht : ∀ i, t i ∈ Set.Ioo 0 1) : IsChannel (Kraus.mapLM (stack t)) :=
  Kraus.isChannel_mapLM _ (isTP_layerProduct fun i ↦ isTP_tensor (ht i))

/-- The stacked channel fixes the identity. -/
theorem stack_one (ht : ∀ i, t i ∈ Set.Ioo 0 1) : Kraus.mapLM (stack t) 1 = 1 := by
  simpa only [stack, layerMatrix_one, transfer_one (ht _)] using
    transferMap_layerProduct (fun i ↦ tensor (t i)) (fun _ ↦ 1)

/-- The eigenvalue of a clock depends only on its own layer. -/
theorem stack_Z (ht : ∀ i, t i ∈ Set.Ioo 0 1) (i : ι) :
    Kraus.mapLM (stack t) (Z i) = clockRate (t i) • Z i := by
  classical
  let c (j : ι) := if j = i then clockRate (t i) else 1
  have he (j : ι) : Kraus.mapLM (tensor (t j)) (if j = i then diagonal clock else 1) =
      c j • (if j = i then diagonal clock else (1 : Site)) := by
    by_cases hj : j = i
    · subst j
      simpa [c] using transfer_clock (ht i)
    · simp [c, hj, transfer_one (ht j)]
  rw [Z_eq_layerMatrix, stack, transferMap_layerProduct]
  simp_rw [he]
  rw [layerMatrix_smul]
  simp [c]

/-- To identify an eigenspace it suffices to control product modes with the
specified eigenvalue, since eigenspaces for different scalars are independent. -/
private theorem eigen_mem (ht : ∀ i, t i ∈ Set.Ioo 0 1) (z : ℂ) (W : Submodule ℂ Mat)
    (hW : ∀ (X : ι → Site) (μ : ι → ℂ), (∏ i, μ i) = z →
      (∀ i, ‖μ i‖ + |(μ i).im| ≤ 1) →
      (∀ i, ‖μ i‖ = 1 → μ i = 1 ∧ X i = 1) →
      (∀ i, 0 < (μ i).im → μ i = clockRate (t i) ^ 2 ∧ X i = diagonal clock) →
      layerMatrix X ∈ W)
    {Y : Mat} (hY : (Kraus.mapLM (stack t) ^ 2) Y = z • Y) : Y ∈ W := by
  classical
  let E := Kraus.mapLM (stack t) ^ 2
  let V := ⨆ w ∈ {w | w ≠ z}, eigenspace E w
  have htop : (W ⊓ eigenspace E z) ⊔ V = ⊤ := by
    refine eq_top_of_layerMatrix_mem (fun i ↦ {X | IsSelectedMode (t i) X})
      (fun i ↦ span_isSelectedMode (ht i)) _ ?_
    intro X hX
    change ∀ i, IsSelectedMode (t i) (X i) at hX
    choose μ hμ hb h₁ h₂ using hX
    have hm : layerMatrix X ∈ eigenspace E (∏ i, μ i) := by
      rw [mem_eigenspace_iff]
      simp only [pow_two, mul_apply_eq_comp] at hμ
      simp only [E, pow_two, mul_apply_eq_comp, stack, transferMap_layerProduct,
        hμ, layerMatrix_smul]
    by_cases he : ∏ i, μ i = z
    · rw [he] at hm
      exact Submodule.mem_sup_left ⟨hW X μ he hb h₁ h₂, hm⟩
    · refine Submodule.mem_sup_right ?_
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem he hm)
  have hd : Disjoint (eigenspace E z) V :=
    (eigenspaces_iSupIndep E).disjoint_biSup (show z ∉ {w | w ≠ z} by simp)
  have hy : Y ∈ (W ⊓ eigenspace E z) ⊔ V := htop.symm ▸ Submodule.mem_top
  obtain ⟨U, ⟨hu, hu'⟩, T, ht', rfl⟩ := Submodule.mem_sup.mp hy
  have hT : T ∈ eigenspace E z := ((eigenspace E z).add_mem_iff_right hu').mp
    (mem_eigenspace_iff.mpr hY)
  rw [Submodule.disjoint_def.mp hd T hT ht', add_zero]
  exact hu

private theorem squared_eigenvector {μ : ℂ} {Y : Mat}
    (hY : Kraus.mapLM (stack t) Y = μ • Y) :
    (Kraus.mapLM (stack t) ^ 2) Y = μ ^ 2 • Y := by
  rw [pow_two, mul_apply_eq_comp, hY, map_smul, hY, smul_smul, pow_two]

private theorem peripheral_scalar (ht : ∀ i, t i ∈ Set.Ioo 0 1) {μ : ℂ} (hu : ‖μ‖ = 1)
    {Y : Mat} (hY : Kraus.mapLM (stack t) Y = μ • Y) : ∃ c : ℂ, Y = c • (1 : Mat) := by
  suffices Y ∈ Submodule.span ℂ {(1 : Mat)} by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨c, hc.symm⟩
  refine eigen_mem ht _ _ ?_ (squared_eigenvector hY)
  intro X z hz hb h₁ _
  obtain ⟨h, hs⟩ := sum_nonunit_of_prod univ z fun i _ ↦ hb i
  rw [hz, norm_pow, hu, one_pow] at h hs
  specialize hs (h.antisymm (le_add_of_nonneg_right (abs_nonneg _)))
  rw [ite_eq_left rfl] at hs
  have he (i : ι) : X i = 1 := by
    refine (h₁ i ?_).2
    have hi := (single_le_sum (f := fun j ↦ (if ‖z j‖ = 1 then 0 else 1 : ℕ))
      (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans_eq hs
    by_contra hn
    simp [hn] at hi
  rw [show X = fun _ ↦ 1 from funext he, layerMatrix_one]
  exact Submodule.mem_span_singleton_self _

/-- Only layers of weight \(u\) contribute to the clock eigenspace at \(1-u+iu\). -/
theorem mem_clock_span (ht : ∀ i, t i ∈ Set.Ioo 0 1) {u : ℝ} (hu : u ∈ Set.Ioo 0 1)
    {Y : Mat} (hY : Kraus.mapLM (stack t) Y = clockRate u • Y) :
    Y ∈ Submodule.span ℂ (Z '' {i | t i = u}) := by
  classical
  refine eigen_mem ht _ _ ?_ (squared_eigenvector hY)
  intro X z hz hb h₁ h₂
  have hs := (sum_nonunit_of_prod univ z fun i _ ↦ hb i).2
  rw [hz, ← coordNorm_sq, coordNorm_clockRate hu, one_pow,
    ite_eq_right (norm_clockRate_sq_ne hu)] at hs
  have hc : (univ.filter fun j ↦ ‖z j‖ ≠ 1).card = 1 := by
    rw [← Nat.cast_id (card _), ← sum_boole]
    simpa only [ite_not] using hs rfl
  obtain ⟨i, hi⟩ := card_eq_one.mp hc
  have hrest (j : ι) (hj : j ≠ i) : z j = 1 ∧ X j = 1 := by
    refine h₁ j (by_contra fun hn ↦ ?_)
    have hmem : j ∈ univ.filter fun k ↦ ‖z k‖ ≠ 1 := mem_filter.mpr ⟨mem_univ j, hn⟩
    rw [hi] at hmem
    exact hj (mem_singleton.mp hmem)
  rw [prod_eq_single i (fun j _ hj ↦ (hrest j hj).1)
    (fun h ↦ (h (mem_univ _)).elim)] at hz
  obtain ⟨he, hx⟩ := h₂ i (hz.symm ▸ clockRate_sq_im_pos hu)
  have hti : t i = u := clockRate_sq_injective (he.symm.trans hz)
  refine Submodule.subset_span ⟨i, hti, ?_⟩
  rw [Z_eq_layerMatrix]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp [hx]
  · simp [hj, (hrest j hj).2]

/-- The identity spans the fixed space and is faithful. -/
theorem isIrreducibleMap_stack (ht : ∀ i, t i ∈ Set.Ioo 0 1) :
    IsIrreducibleMap (Kraus.mapLM (stack t)) := by
  have hc := isChannel_stack ht
  refine isIrreducibleMap_of_positive_tracePreserving_posDef_fixedPoint_unique
    _ hc.pos hc.tp 1 PosDef.one (stack_one ht) (fun X _ hX ↦ ?_)
  exact peripheral_scalar ht (μ := 1) norm_one (by simpa using hX)

/-- Every such stack is irreducible of period one, including mixed parameters
and the singular case \(t_i=1/2\). -/
theorem isPeriodic_stack (ht : ∀ i, t i ∈ Set.Ioo 0 1) : IsPeriodic 1 (stack t) where
  irreducible := Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM _ (isIrreducibleMap_stack ht)
  leftCanonical := isTP_layerProduct fun i ↦ isTP_tensor (ht i)
  period_pos := Nat.one_pos
  peripheral_eq := by
    ext μ
    change (HasEigenvalue (Kraus.mapLM (stack t)) μ ∧ ‖μ‖ = 1) ↔ μ ^ 1 = 1
    rw [pow_one]
    constructor
    · rintro ⟨hμ, hn⟩
      obtain ⟨X, he⟩ := hμ.exists_hasEigenvector
      obtain ⟨c, hc⟩ := peripheral_scalar ht hn he.apply_eq_smul
      have hf : Kraus.mapLM (stack t) X = X := by rw [hc, map_smul, stack_one ht]
      apply smul_left_injective ℂ he.2
      change μ • X = (1 : ℂ) • X
      rw [← he.apply_eq_smul, hf, one_smul]
    · rintro rfl
      exact ⟨hasEigenvalue_of_hasEigenvector (x := (1 : Mat))
        ⟨mem_eigenspace_iff.mpr (by rw [stack_one ht, one_smul]), one_ne_zero⟩, norm_one⟩

end MPSTensor.ReflectionShift
