/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.Iteration
public import TNLean.MPS.Examples.LayerRefinement.Rigidity
import QICLean.Channel.KrausMap.KrausMap

/-!
# Classification of all completely positive roots

The data of a root are a weight-preserving permutation, a set of marked
positions and a character. Each cycle has length \(p\) and one mark. The
product of the character along a full orbit is one. These data describe the
linear map uniquely, independently of its Kraus representation.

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

variable [DecidableEq ι] {t : ι → ℝ}

/-- Complete classification of completely positive roots of the transfer map.
Each map on the right is a channel. The permutation and marked set describe
which layers advance, while the character accounts for the coherences. -/
theorem cp_root_iff_cycleTensor (ht : ∀ i, t i ∈ Set.Ioo 0 1) {p : ℕ} (hp : 0 < p)
    (F : End) :
    IsCPMap F ∧ F ^ p = Kraus.mapLM (stack t) ↔
      ∃ (σ : Equiv.Perm ι) (A : Finset ι) (χ : AddChar Cfg ℂ),
        (∀ i, t (σ i) = t i) ∧ σ ^ p = 1 ∧
        (∀ i, ∑ r ∈ range p, (if (σ ^ r) i ∈ A then 1 else 0 : ℕ) = 1) ∧
        (∀ x : Cfg, ∏ r ∈ range p, χ ((reorder σ ^ r) x) = 1) ∧
        F = Kraus.mapLM (cycleTensor t σ A χ) := by
  constructor
  · rintro ⟨hF, hpow⟩
    obtain ⟨σ, A, χ, hs, hc, hw, h⟩ := root_form ht hp hF hpow
    rw [h] at hpow
    exact ⟨σ, A, χ, hs, hc, hw, (cycleTensor_pow_eq_iff ht hs hc hw χ).mp hpow, h⟩
  · rintro ⟨σ, A, χ, hs, hc, hw, hχ, rfl⟩
    exact ⟨(isChannel_cycleTensor ht σ A χ).cp,
      (cycleTensor_pow_eq_iff ht hs hc hw χ).mpr hχ⟩

/-- The permutation, the marked positions and the character are all
recoverable from the channel, even before imposing the power condition. -/
theorem cycleTensor_unique (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    {σ τ : Equiv.Perm ι} {A B : Finset ι} {χ ψ : AddChar Cfg ℂ}
    (he : Kraus.mapLM (cycleTensor t σ A χ) = Kraus.mapLM (cycleTensor t τ B ψ)) :
    σ = τ ∧ A = B ∧ χ = ψ := by
  have heq (i : ι) (x : Cfg) : weight t A (σ i) * clock (x (σ i)) =
      weight t B (τ i) * clock (x (τ i)) := by
    rw [← cycleTensor_clock ht σ A χ, he, cycleTensor_clock ht]
  obtain ⟨hστ, hw⟩ := weight_unique ht heq
  subst τ
  have hab : A = B := by
    ext j
    obtain ⟨i, rfl⟩ := σ.surjective j
    have hn : clockRate (t (σ i)) ≠ 1 := fun h ↦ by
      simpa [clockRate, (ht (σ i)).1.ne'] using congrArg Complex.im h
    have hmem (C : Finset ι) : σ i ∈ C ↔ weight t C (σ i) ≠ 1 := by
      by_cases hi : σ i ∈ C <;> simp [weight, hi, hn]
    rw [hmem A, hw, hmem B]
  subst B
  refine ⟨rfl, rfl, AddChar.ext _ _ (fun x ↦ ?_)⟩
  have h := entry_cycleTensor ht σ A χ x 0 x 0
  rw [he, entry_cycleTensor ht, sub_zero] at h
  exact mul_right_cancel₀ (partialEntry_stay_ne ht A x 0) h.symm

end MPSTensor.ReflectionShift
