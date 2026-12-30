/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.CycleTensor
public import TNLean.MPS.Examples.LayerRefinement.Criterion
public import TNLean.MPS.Examples.LayerRefinement.StackFactors
import QICLean.Channel.KrausMap.CompletelyPositiveClosure

/-!
# Commuting factors of the reflection and shift stacks

The intermediate change of basis in a commuting factorization is a
symmetry. The symmetry theorem identifies its action on all coherences.
For a root, the positions of the active layers are determined by
the weights on the clock modes.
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

variable [DecidableEq ι] {t : ι → ℝ}

/-- A completely positive factor with a commuting unital CP complement
acts by a permutation, an active subset and a character. -/
theorem commuting_factor_form (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    {F G : End} (hF : IsCPMap F) (hG : IsCPMap G) (hG₁ : G 1 = 1)
    (hfg : F * G = Kraus.mapLM (stack t)) (hgf : G * F = Kraus.mapLM (stack t)) :
    ∃ (σ : Equiv.Perm ι) (A : Finset ι) (χ : AddChar Cfg ℂ),
      (∀ i, t (σ i) = t i) ∧ F = Kraus.mapLM (cycleTensor t σ A χ) ∧
      ∀ X x y, χ (x - y) * G X (code (reorder σ x)) (code (reorder σ y)) =
        onLayers t Aᶜ X (code x) (code y) := by
  obtain ⟨A, U, hu, hf, hg, hs⟩ := commuting_factors ht hF hG hG₁ hfg hgf
  obtain ⟨σ, χ, hσ, h⟩ := unitary_symmetry ht hu hs
  refine ⟨σ, A, χ, hσ, ?_, fun X x y ↦ by rw [← h, hg]⟩
  apply ext_of_entry
  intro x x' i j
  obtain ⟨y, rfl⟩ := (reorder σ).surjective i
  obtain ⟨y', rfl⟩ := (reorder σ).surjective j
  rw [entry_cycleTensor ht, entry, hf,
    conjugate_single (T := reorder σ) (c := fun x y ↦ χ (x - y)) h,
    map_smul, Matrix.smul_apply, smul_eq_mul, onLayers, ← entry, entry_marked ht]
  by_cases he : partialEntry t A x x' y y' = 0
  · simp [he]
  · rw [partialEntry_sub he]

/-- The coefficient of a clock on an active or an idle layer. -/
noncomputable def weight (t : ι → ℝ) (A : Finset ι) (j : ι) : ℂ :=
  if j ∈ A then clockRate (t j) else 1

theorem cycleTensor_clock (ht : ∀ i, t i ∈ Set.Ioo 0 1) (σ : Equiv.Perm ι)
    (A : Finset ι) (χ : AddChar Cfg ℂ) (i : ι) (x : Cfg) :
    Kraus.mapLM (cycleTensor t σ A χ) (Z i) (code x) (code x) =
      weight t A (σ i) * clock (x (σ i)) := by
  let X (j : ι) := if j = i then diagonal clock else (1 : Matrix (Fin 4) (Fin 4) ℂ)
  have hz (y y' : Cfg) : Z i (code y) (code y') = 1 * ∏ j, X j (y j) (y' j) := by
    rw [Z_eq_layerMatrix, layerMatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, one_mul]
  have hv (j : ι) :
      Kraus.mapLM (marked t A j) (X (σ.symm j)) (x j) (x j) =
        if σ i = j then weight t A (σ i) * clock (x (σ i)) else 1 := by
    rw [marked_apply]
    by_cases he : σ i = j
    · subst j
      by_cases hj : σ i ∈ A <;> simp [X, hj, weight, transfer_clock (ht (σ i))]
    · have hne : σ.symm j ≠ i := by
        intro h
        exact he (by rw [← h, Equiv.apply_symm_apply])
      by_cases hj : j ∈ A <;> simp [X, hj, he, hne, transfer_one (ht j)]
  rw [cycleTensor_apply ht σ A χ (fun _ ↦ 1) X _ hz]
  simp [hv]

omit [Fintype ι] in
theorem weight_unique (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    {σ τ : Equiv.Perm ι} {A : Finset ι} {a : ι → ℂ}
    (heq : ∀ i (x : Cfg), weight t A (σ i) * clock (x (σ i)) = a i * clock (x (τ i))) :
    σ = τ ∧ ∀ i, weight t A (σ i) = a i := by
  have hw (i : ι) : weight t A (σ i) = a i := by
    simpa [clock] using heq i 0
  have hστ : σ = τ := by
    ext i
    by_contra hne
    have hn : weight t A (σ i) ≠ 0 := by
      by_cases hi : σ i ∈ A
      · rw [weight, ite_eq_left hi]
        exact fun h ↦ by simpa [coordNorm, h] using coordNorm_clockRate (ht (σ i))
      · simp [weight, hi]
    have h := heq i (Pi.single (σ i) 2)
    rw [← hw] at h
    have hc := mul_left_cancel₀ hn h
    norm_num [Pi.single_apply, Ne.symm hne, clock] at hc
  exact ⟨hστ, hw⟩

/-- A root must advance each layer exactly once over a full window. -/
theorem root_form (ht : ∀ i, t i ∈ Set.Ioo 0 1) {p : ℕ} (hp : 0 < p)
    {F : End} (hF : IsCPMap F) (hpow : F ^ p = Kraus.mapLM (stack t)) :
    ∃ (σ : Equiv.Perm ι) (A : Finset ι) (χ : AddChar Cfg ℂ),
      (∀ i, t (σ i) = t i) ∧ σ ^ p = 1 ∧
      (∀ i, ∑ r ∈ range p, (if (σ ^ r) i ∈ A then 1 else 0 : ℕ) = 1) ∧
      F = Kraus.mapLM (cycleTensor t σ A χ) := by
  have h₁ : (F ^ (p - 1)) 1 = 1 := by
    rw [pow_apply_eq_iterate]
    exact Function.iterate_fixed (positive_root_unital ht hp hF.isPositiveMap hpow) _
  obtain ⟨σ, A, χ, hs, he, _⟩ := commuting_factor_form ht hF (hF.pow _) h₁
    (by rw [← pow_succ', Nat.sub_add_cancel hp, hpow])
    (by rw [← pow_succ, Nat.sub_add_cancel hp, hpow])
  obtain ⟨τ, a, _, ha, _, hc, hw, _⟩ := positive_root_clocks ht hp hF.isPositiveMap hpow
  have heq (i : ι) (x : Cfg) : weight t A (σ i) * clock (x (σ i)) = a i * clock (x (τ i)) := by
    rw [← cycleTensor_clock ht σ A χ, ← he, ha]
    simp [Z, coord]
  obtain ⟨rfl, hweight⟩ := weight_unique ht heq
  refine ⟨σ, A, χ, hs, hc, fun j ↦ ?_, he⟩
  obtain ⟨i, rfl⟩ := σ.surjective j
  have hcomm (r : ℕ) : (σ ^ r) (σ i) = σ ((σ ^ r) i) :=
    DFunLike.congr_fun ((Commute.refl σ).pow_left r).eq i
  have hmem (i : ι) : σ i ∈ A ↔ ‖a i ^ 2‖ ≠ 1 := by
    rw [← hweight i]
    by_cases hi : σ i ∈ A
    · rw [weight, ite_eq_left hi, iff_true_intro hi, true_iff]
      exact norm_clockRate_sq_ne (ht (σ i))
    · simp [hi, weight]
  simp only [hcomm, hmem, ite_not, hw]

end MPSTensor.ReflectionShift
