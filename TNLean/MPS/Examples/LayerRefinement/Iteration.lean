/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.CycleTensor

/-!
# Iterates of the cyclic tensors

Each layer undergoes one local transfer per visit to the marked subset. The
phases multiply along the orbit of the difference of the two configurations.
After one complete cycle the product of phases must equal one, and this is
sufficient for the tensor to yield a channel root.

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

local notation "Site" => Matrix (Fin 4) (Fin 4) ℂ

variable [DecidableEq ι] {t : ι → ℝ} {σ : Equiv.Perm ι} {A : Finset ι} {p : ℕ}

/-- Iterating the fine tensor transports each input layer along its orbit.
Every visit to a marked position applies one local transfer. -/
theorem cycleTensor_pow_apply_layerMatrix (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    (hs : ∀ i, t (σ i) = t i) (A : Finset ι) (χ : AddChar Cfg ℂ) (n : ℕ)
    (X : ι → Site) (x x' : Cfg) :
    (Kraus.mapLM (cycleTensor t σ A χ) ^ n) (layerMatrix X) (code x) (code x') =
      (∏ r ∈ range n, χ ((reorder σ ^ r) (x - x'))) *
        ∏ i, (Kraus.mapLM (tensor (t i)) ^
          ∑ r ∈ range n, (if (σ ^ r) (σ i) ∈ A then 1 else 0 : ℕ))
            (X i) (x ((σ ^ n) i)) (x' ((σ ^ n) i)) := by
  induction n generalizing x x' with
  | zero => simp [layerMatrix_apply]
  | succ n ih =>
    let c (i : ι) := ∑ r ∈ range n, (if (σ ^ r) (σ i) ∈ A then 1 else 0 : ℕ)
    let Y (i : ι) := (Kraus.mapLM (tensor (t i)) ^ c i) (X i)
    let ψ (w : Cfg) := ∏ r ∈ range n, χ ((reorder σ ^ r) w)
    let M := (Kraus.mapLM (cycleTensor t σ A χ) ^ n) (layerMatrix X)
    have hM (y y' : Cfg) : M (code y) (code y') =
        ψ (y - y') * ∏ j, Y ((σ ^ n).symm j) (y j) (y' j) := by
      unfold M
      rw [ih]
      refine congrArg (ψ (y - y') * ·) (Fintype.prod_equiv (σ ^ n) _ _ ?_)
      intro i
      rw [Equiv.symm_apply_apply]
    have hψ : χ (x - x') * ψ (reorder σ (x - x')) =
        ∏ r ∈ range (n + 1), χ ((reorder σ ^ r) (x - x')) := by
      rw [prod_range_succ', mul_comm]
      simp only [ψ, pow_zero, Equiv.Perm.one_apply, pow_succ, Equiv.Perm.mul_apply]
    have htσ (i : ι) (m : ℕ) : t ((σ ^ m) i) = t i := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hs, ih]
    rw [pow_succ', mul_apply_eq_comp, cycleTensor_apply ht σ A χ ψ
      (fun j ↦ Y ((σ ^ n).symm j)) M hM, hψ]
    congr 1
    symm
    refine Fintype.prod_equiv (σ ^ (n + 1)) _ _ (fun i ↦ ?_)
    have hi : σ.symm ((σ ^ (n + 1)) i) = (σ ^ n) i := by
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
    rw [hi, Equiv.symm_apply_apply, marked_apply, htσ, sum_range_succ, pow_add, mul_apply_eq_comp]
    unfold Y c
    rw [show (σ ^ n) (σ i) = (σ ^ (n + 1)) i by rw [pow_succ, Equiv.Perm.mul_apply]]
    rw [← mul_apply_eq_comp, ← pow_add, add_comm, pow_add, mul_apply_eq_comp]

/-- The only residual factor after one visit to every layer is the accumulated
phase of the configuration difference. -/
theorem entry_cycleTensor_pow (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    (hs : ∀ i, t (σ i) = t i) (hc : σ ^ p = 1)
    (hw : ∀ i, ∑ r ∈ range p, (if (σ ^ r) i ∈ A then 1 else 0 : ℕ) = 1)
    (χ : AddChar Cfg ℂ) (x x' y y' : Cfg) :
    entry (Kraus.mapLM (cycleTensor t σ A χ) ^ p) x x' y y' =
      (∏ r ∈ range p, χ ((reorder σ ^ r) (x - x'))) *
        entry (Kraus.mapLM (stack t)) x x' y y' := by
  rw [entry, entry, ← layerMatrix_single, cycleTensor_pow_apply_layerMatrix ht hs,
    stack, transferMap_layerProduct, layerMatrix_apply]
  simp only [hw, pow_one, hc, Equiv.Perm.one_apply, Equiv.symm_apply_apply]

/-- The cyclic tensor is a root precisely when its phase cancels along
every orbit. This tests all coherences, including at singular parameters. -/
theorem cycleTensor_pow_eq_iff (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    (hs : ∀ i, t (σ i) = t i) (hc : σ ^ p = 1)
    (hw : ∀ i, ∑ r ∈ range p, (if (σ ^ r) i ∈ A then 1 else 0 : ℕ) = 1)
    (χ : AddChar Cfg ℂ) :
    Kraus.mapLM (cycleTensor t σ A χ) ^ p = Kraus.mapLM (stack t) ↔
      ∀ x : Cfg, ∏ r ∈ range p, χ ((reorder σ ^ r) x) = 1 := by
  constructor
  · intro he x
    have hn : entry (Kraus.mapLM (stack t)) x 0 x 0 ≠ 0 := by
      rw [entry_stack ht]
      exact prod_ne_zero_iff.mpr fun i _ ↦ localEntry_stay_ne_zero (ht i) _ _
    have h := entry_cycleTensor_pow ht hs hc hw χ x 0 x 0
    rw [he, sub_zero] at h
    exact mul_right_cancel₀ hn (h.symm.trans (one_mul _).symm)
  · intro hχ
    exact ext_of_entry fun x x' y y' ↦ by
      rw [entry_cycleTensor_pow ht hs hc hw, hχ, one_mul]

end MPSTensor.ReflectionShift
