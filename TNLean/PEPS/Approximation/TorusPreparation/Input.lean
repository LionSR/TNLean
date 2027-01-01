/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Independent
public import TNLean.PEPS.Approximation.TorusSeams.Readout
import QICLean.ManyBody.Sites.CutMatrix
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# The physical input including all missing sites

The Bell registers put the maximally mixed state on the gaps,
independently of the retained density. The dimension factor here
is exactly the one supplied by simultaneous dilation.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {q : ℕ} {A B S T C : Finset V} {x : EuclideanSpace ℂ (W → Fin q)} {f g : V ↪ W}

theorem full_trace (hd : Disjoint S B) (hu : S ∪ B = Finset.univ)
    (M : Matrix (RegionConfig (Qudits V q) S) (RegionConfig (Qudits V q) S) ℂ)
    (N : Matrix (RegionConfig (Qudits V q) B) (RegionConfig (Qudits V q) B) ℂ) :
    trace (place S M * place B N) = trace M * trace N := by
  have hc : Fintype.card (ComplConfig (Qudits V q) (S ∪ B)) = 1 := by
    simp [hu]
  rw [← place_union_kronecker hd, trace_place, hc, Nat.cast_one, one_mul,
    reindex_apply, trace_submatrix_equiv, trace_kronecker]

theorem BellOn.readout_eq (hp : BellOn f g B x)
    (hfg : Disjoint (Finset.univ.map f) (Finset.univ.map g))
    (hd : Disjoint S B) (hu : S ∪ B = Finset.univ)
    {ρ : Matrix (RegionConfig (Qudits V q) S) (RegionConfig (Qudits V q) S) ℂ}
    (he : ∀ M, ⟪x, toEuclideanLin (placeAlong (X := Qudits W q) f (place S M)) x⟫_ℂ =
      Matrix.trace (ρ * M)) :
    (Fintype.card (RegionConfig (Qudits V q) B) : ℂ) • readout f x = place S ρ := by
  apply ext_iff_trace_mul_right.mpr
  intro M
  have hM : M ∈ supportedOperators (Qudits V q) (S ∪ B) := by
    rw [hu, supportedOperators_univ]
    trivial
  obtain ⟨M, rfl⟩ := exists_eq_place_of_mem_supportedOperators hM
  rw [smul_mul_assoc, trace_smul, smul_eq_mul]
  clear hM
  induction M using union_induction hd with
  | hz => simp
  | ha M N hM hN =>
    rw [place_add, mul_add, trace_add, mul_add, hM, hN, Matrix.mul_add, trace_add]
  | hp L N =>
    have hl := placeAlong_mem_supportedOperators_map (X := Qudits W q) f
      (place_mem_supportedOperators L)
    have ht := hp.trace (ranges hfg _ _) hl ((Finset.disjoint_map _).mpr hd.symm)
      (ranges hfg _ _).symm N
    have hc := commute_of_mem_supportedOperators_of_disjoint
      (place_mem_supportedOperators L) (place_mem_supportedOperators N) hd
    rw [place_union_kronecker, readout_test, hc.eq, placeAlong_mul, ht, he, ← hc.eq,
      ← Matrix.mul_assoc, ← place_mul, full_trace hd hu, mul_comm]

/-- Tensoring the two retained densities and adjoining a maximally
mixed state on the missing sites gives the full readout. -/
theorem product_readout (hp : BellOn f g B x)
    (hfg : Disjoint (Finset.univ.map f) (Finset.univ.map g))
    (hd : Disjoint A C) (hb : B = (A ∪ C)ᶜ)
    {ρ : Matrix (RegionConfig (Qudits V q) A) (RegionConfig (Qudits V q) A) ℂ}
    {τ : Matrix (RegionConfig (Qudits V q) C) (RegionConfig (Qudits V q) C) ℂ}
    (he : ∀ M N,
      ⟪x, toEuclideanLin (placeAlong (X := Qudits W q) f (place A M * place C N)) x⟫_ℂ =
        trace (ρ * M) * trace (τ * N)) :
    (Fintype.card (RegionConfig (Qudits V q) B) : ℂ) • readout f x = place A ρ * place C τ := by
  subst B
  rw [← place_union_kronecker hd]
  apply hp.readout_eq hfg disjoint_compl_right (Finset.union_compl _)
  intro M
  induction M using union_induction hd with
  | hz => simp
  | ha M N ih₁ ih₂ =>
    rw [place_add, placeAlong_add, map_add, LinearMap.add_apply, inner_add_right,
      ih₁, ih₂, Matrix.mul_add, trace_add]
  | hp L N =>
    rw [place_union_kronecker, he, ← reindex_mul, ← mul_kronecker_mul,
      reindex_apply, trace_submatrix_equiv, trace_kronecker]

theorem readout_action (f : V ↪ W) (x : EuclideanSpace ℂ (W → Fin q))
    (M : Matrix (V → Fin q) (V → Fin q) ℂ) (c : ℂ) :
    readout f (c • toEuclideanLin (placeAlong (X := Qudits W q) f M) x) =
      M * (((starRingEnd ℂ) c * c) • readout f x) * Mᴴ := by
  apply ext_iff_trace_mul_right.mpr
  intro N
  rw [readout_test, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
    ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, ← placeAlong_conjTranspose,
    ← placeAlong_mul, ← placeAlong_mul, ← readout_test,
    Matrix.mul_smul, smul_mul_assoc, smul_mul_assoc, trace_smul, smul_eq_mul]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm M, Matrix.mul_assoc, Matrix.mul_assoc]

end TNLean.PEPS.TorusPreparation
