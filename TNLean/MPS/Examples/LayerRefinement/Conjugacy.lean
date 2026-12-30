/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.Canonical
public import QICLean.Algebra.MatrixAlgebra.MatrixStarEquivSpatial
import TNLean.MPS.Examples.LayerRefinement.Classification

/-!
# Transitivity on roots of a fixed order

Root channels of a given order form a single orbit of the unitary
symmetries of the coarse transfer map. Remove their diagonal phases,
match marked layers with equal parameters and carry the matching
around each cycle.

## References

* Bhat, Hillier, Mallick, Kumar, *Roots of completely positive maps*,
  arXiv:1812.08123, Problem 3.11.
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

private theorem minimal_conjugacy (s s' : Schedule t p) :
    ∃ e : Mat ≃⋆ₐ[ℂ] Mat, ∀ X, e (Kraus.mapLM (minimalTensor s) X) =
      Kraus.mapLM (minimalTensor s') (e X) := by
  obtain ⟨g, hg⟩ := s.exists_matching s'
  let σ := s.slots.symm.trans ((Equiv.prodCongr g (Equiv.refl _)).trans s'.slots)
  have hσ (a : s.marks) (r : Fin p) : σ (s.slots (a, r)) = s'.slots (g a, r) := by
    simp [σ]
  let b := (code).symm.trans ((Equiv.arrowCongr σ (Equiv.refl _)).trans (code))
  let e := Matrix.reindexStarAlgEquiv ℂ ℂ b
  let f := (layerEquiv s.marks 2).symm.trans
    ((Equiv.arrowCongr g (Equiv.refl _)).trans (layerEquiv s'.marks 2))
  have h (l) : e (minimalTensor s l) = minimalTensor s' (f l) := by
    ext i j
    obtain ⟨x, rfl⟩ := (code).surjective i
    obtain ⟨y, rfl⟩ := (code).surjective j
    have hb (x : Cfg) : b.symm (code x) = code (x ∘ σ) := by
      change code ((code).symm (code x) ∘ σ) = _
      rw [Equiv.symm_apply_apply]
    simp only [e, coe_reindexStarAlgEquiv, reindex_apply, submatrix_apply, hb,
      minimalTensor, root_apply]
    refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
    obtain ⟨⟨a, r⟩, rfl⟩ := s.slots.surjective i
    simp [hσ, f, hg]
  refine ⟨e, fun X ↦ ?_⟩
  rw [Kraus.transferMap_apply, Kraus.transferMap_apply, map_sum]
  refine Fintype.sum_equiv f _ _ fun l ↦ ?_
  simp only [map_mul, ← Matrix.star_eq_conjTranspose, map_star, h]

private theorem root_conjugacy (ht : ∀ i, t i ∈ Set.Ioo 0 1) {F : End}
    (hF : IsCPMap F) (h : F ^ p = Kraus.mapLM (stack t)) :
    ∃ (s : Schedule t p) (e : Mat ≃⋆ₐ[ℂ] Mat), ∀ X,
      e (Kraus.mapLM (minimalTensor s) X) = F (e X) := by
  obtain ⟨σ, A, χ, hs, hc, hw, hχ, rfl⟩ :=
    (cp_root_iff_cycleTensor ht (NeZero.pos p) _).mp ⟨hF, h⟩
  obtain ⟨ψ, hψ⟩ := cycleTensor_gauge ht (NeZero.pos p) hc hw hχ
  let U := gaugeMatrix A ψ
  have hu : Uᴴ * U = 1 := gaugeMatrix_unitary _ _
  have hU : U.IsUnitaryBetween := ⟨hu, mul_eq_one_comm.mp hu⟩
  let s : Schedule t p := ⟨σ, A, hs, hc, hw⟩
  refine ⟨s, Matrix.IsUnitaryBetween.conjStarAlgEquiv U hU, fun X ↦ ?_⟩
  rw [mapLM_minimalTensor, hψ]
  have he : Uᴴ * (U * X * Uᴴ) * U = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.mul_assoc, hu,
      Matrix.mul_one]
  simp only [Matrix.IsUnitaryBetween.conjStarAlgEquiv_apply, show gaugeMatrix A ψ = U from rfl,
    he]
  rfl

omit [NeZero p] [DecidableEq ι] in
/-- Any two CP roots of the same order are conjugate by a star automorphism
of the bond algebra. Taking their \(p\)-th powers shows that it is a symmetry
of the given transfer map. -/
theorem cp_roots_conjugate (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 0 < p) {F G : End}
    (hF : IsCPMap F) (h : F ^ p = Kraus.mapLM (stack t))
    (hG : IsCPMap G) (h' : G ^ p = Kraus.mapLM (stack t)) :
    ∃ e : Mat ≃⋆ₐ[ℂ] Mat, ∀ X, e (F X) = G (e X) := by
  classical
  let : NeZero p := ⟨hp.ne'⟩
  obtain ⟨s, e, he⟩ := root_conjugacy ht hF h
  obtain ⟨s', e', he'⟩ := root_conjugacy ht hG h'
  obtain ⟨f, hf⟩ := minimal_conjugacy s s'
  refine ⟨e.symm.trans (f.trans e'), fun X ↦ ?_⟩
  obtain ⟨Y, rfl⟩ := e.surjective X
  change e' (f (e.symm (F (e Y)))) = G (e' (f (e.symm (e Y))))
  simp only [← he, StarAlgEquiv.symm_apply_apply, hf, he']

end MPSTensor.ReflectionShift
