/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Bell
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Tracing out the future gap

In the presence of the Bell register, restricting a local matrix
to the shoulder gives exactly the same exterior expectations,
after multiplying by the dimension of the gap.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {q : ℕ} {A B S T C : Finset V} {x : EuclideanSpace ℂ (W → Fin q)} {f g : V ↪ W}

variable {D : Finset W} {O : Matrix (W → Fin q) (W → Fin q) ℂ}

theorem BellOn.restrict (hp : BellOn f g B x) (hs : Disjoint S B)
    (hfg : Disjoint ((S ∪ B).map f) (B.map g))
    (ho : O ∈ supportedOperators (Qudits W q) D)
    (hf : Disjoint (B.map f) D) (hg : Disjoint (B.map g) D)
    (M : Matrix (RegionConfig (Qudits V q) (S ∪ B)) (RegionConfig (Qudits V q) (S ∪ B)) ℂ) :
    Fintype.card (RegionConfig (Qudits V q) B) *
        ⟪x, toEuclideanLin (placeAlong (X := Qudits W q) f (place (S ∪ B) M) * O) x⟫_ℂ =
      ⟪x, toEuclideanLin (placeAlong (X := Qudits W q) f (place S (restrictLeft hs M)) *
        O) x⟫_ℂ := by
  induction M using union_induction hs with
  | hz =>
    have he : restrictLeft (X := Qudits V q) hs 0 = 0 := by
      ext
      simp [restrictLeft, partialTraceRight]
    simp [he]
  | ha M N ih₁ ih₂ =>
    have he : restrictLeft hs (M + N) = restrictLeft hs M + restrictLeft hs N := by
      unfold restrictLeft
      exact partialTraceRight_add _ _
    rw [he, place_add, placeAlong_add, add_mul, map_add, LinearMap.add_apply, inner_add_right,
      place_add, placeAlong_add, add_mul, map_add, LinearMap.add_apply, inner_add_right,
      mul_add, ih₁, ih₂]
  | hp A Y =>
    rw [Finset.map_union, Finset.disjoint_union_left] at hfg
    have ha := placeAlong_mem_supportedOperators_map (X := Qudits W q) f
      (place_mem_supportedOperators A)
    have hy := placeAlong_mem_supportedOperators_map (X := Qudits W q) f
      (place_mem_supportedOperators Y)
    have hd := (Finset.disjoint_map f).mpr hs
    have ht := hp.trace hfg.2
      (mul_mem (supportedOperators_mono Finset.subset_union_left ha)
        (supportedOperators_mono Finset.subset_union_right ho))
      (Finset.disjoint_union_right.mpr ⟨hd.symm, hf⟩)
      (Finset.disjoint_union_right.mpr ⟨hfg.1.symm, hg⟩) Y
    rw [place_union_kronecker, placeAlong_mul,
      (commute_of_mem_supportedOperators_of_disjoint ha hy hd).eq,
      Matrix.mul_assoc, ht, restrictLeft, reindex_apply, submatrix_submatrix]
    simp only [Equiv.symm_symm, Equiv.self_comp_symm, submatrix_id_id, partialTraceRight_kronecker,
      place_smul, placeAlong_smul, smul_mul_assoc, map_smul, LinearMap.smul_apply,
      inner_smul_right]

end TNLean.PEPS.TorusPreparation
