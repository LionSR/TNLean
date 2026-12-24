/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNT.Separation
public import TNLean.MPS.Tensor.GroundSpace.GroundSpace
public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumIntervalSpaces

/-!
# Inequivalent representatives with the same open-boundary spaces

Two tensors which agree up to a gauge transformation and a nonzero scalar have the same
open-boundary spaces, because both factors are absorbed into the boundary matrix. Of a finite
family of blocks one may therefore keep one member of each gauge-phase class: the ground spaces
of the direct sum do not change at any length. The blocks need not be normalized, primitive or
periodic.

Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3 and Lemma disjoint, where equivalent
sectors are discarded; arXiv:1606.00608, Proposition prop:char-BNT.
-/

@[expose] public section

open MPTensor

namespace MPSTensor

variable {α : Type*} [Finite α] {r : ℕ} {dim : Fin r → ℕ}

/-- Gauge-phase equivalence of tensors whose bond dimensions need not be given as equal. -/
private def gaugePhaseSetoid (α : Type*) : Setoid (Σ n, MPTensor α (Fin n)) where
  r B C := ∃ e : B.1 = C.1, GaugePhaseEquiv (e ▸ B.2) C.2
  iseqv :=
    { refl := by rintro ⟨_, B⟩; exact ⟨rfl, (GaugeEquiv.refl B).toGaugePhaseEquiv⟩
      symm := by rintro ⟨_, B⟩ ⟨_, C⟩ ⟨e, h⟩; cases e; exact ⟨rfl, h.symm⟩
      trans := by
        rintro ⟨_, B⟩ ⟨_, C⟩ ⟨_, E⟩ ⟨e, h⟩ ⟨e', h'⟩; cases e; cases e'; exact ⟨rfl, h.trans h'⟩ }

omit [Finite α] in
private theorem groundSpace_eq_of_gaugePhaseEquiv_cast {m n : ℕ} {B : MPTensor α (Fin m)}
    {C : MPTensor α (Fin n)} (e : m = n) (h : GaugePhaseEquiv (e ▸ B) C) (N : ℕ) :
    groundSpace B N = groundSpace C N := by
  subst e
  exact h.groundSpace_eq N

/-- A finite family of tensors contains a subfamily of pairwise gauge-phase inequivalent members
such that every member of the family is gauge-phase equivalent to a selected one. The direct sum
of the family with nonzero weights and the direct sum of the subfamily have the same
open-boundary space at every length. The family may be empty. -/
theorem exists_gaugePhase_representatives
    (μ : Fin r → ℂ) (A : ∀ j, MPTensor α (Fin (dim j))) (hμ : ∀ j, μ j ≠ 0) :
    ∃ (g : ℕ) (sel : Fin g → Fin r), Function.Injective sel ∧
      BlocksNotGaugePhaseEquiv (fun k ↦ A (sel k)) ∧
      (∀ j, ∃ k, ∃ e : dim (sel k) = dim j, GaugePhaseEquiv (e ▸ A (sel k)) (A j)) ∧
      ∀ N, ((groundSpace (toTensorFromBlocks μ A) N).map
          (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) =
        ((groundSpace (toTensorFromBlocks (fun _ ↦ 1) (fun k ↦ A (sel k))) N).map
          (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  classical
  let q : Setoid (Fin r) := (gaugePhaseSetoid α).comap fun j ↦ ⟨dim j, A j⟩
  let c := Fintype.equivFin (Quotient q)
  let sel : Fin (Fintype.card (Quotient q)) → Fin r := fun k ↦ (c.symm k).out
  have hsel (k) : c (Quotient.mk q (sel k)) = k := by simp [sel]
  have hcover (j) : ∃ k, ∃ e : dim (sel k) = dim j, GaugePhaseEquiv (e ▸ A (sel k)) (A j) :=
    ⟨c (Quotient.mk q j), Quotient.exact (s := q) (c.injective (hsel _))⟩
  refine ⟨_, sel, fun k l h ↦ by rw [← hsel k, h, hsel l], fun k l hkl e h ↦ hkl ?_, hcover,
    fun N ↦ ?_⟩
  · have h' : Quotient.mk q (sel k) = Quotient.mk q (sel l) :=
      Quotient.sound ⟨e, by simpa only [eqRec_eq_cast] using h⟩
    rw [← hsel k, h', hsel l]
  rw [map_groundSpace_toTensorFromBlocks_eq_iSup μ A hμ,
    map_groundSpace_toTensorFromBlocks_eq_iSup _ _ fun _ ↦ one_ne_zero]
  refine le_antisymm (iSup_le fun j ↦ ?_) (iSup_le fun k ↦
    le_iSup (fun j ↦ (groundSpace (A j) N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)
      (sel k))
  obtain ⟨k, e, h⟩ := hcover j
  rw [← groundSpace_eq_of_gaugePhaseEquiv_cast e h N]
  exact le_iSup (fun k ↦ (groundSpace (A (sel k)) N).map
    (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) k

end MPSTensor
