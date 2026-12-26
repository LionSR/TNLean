/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Entropy.MarkovSlices
public import QICLean.Algebra.PartialTrace
public import QICLean.Algebra.Kronecker.TensorMap
import QICLean.Analysis.Support.MarginalSupport
import QICLean.Analysis.Projection.PosSemidefSupport
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Removing endpoint weights of a quantum Markov triple

Two positive definite middle-site factors separate the conditional
operator into a left and a right part. A zero eigenvalue of either
marginal weight can be filled with one before inversion. The lost
projection acts as the identity on the triple by positivity.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Steps 2 and 3.
-/

@[expose] public section

open Matrix
open scoped Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace HayashiMarkovDecomposition

variable {a b c : ℕ} {ρ : Matrix (Fin a × Fin b × Fin c) (Fin a × Fin b × Fin c) ℂ}

private noncomputable def fillInv (t : ℝ) : ℝ := if t = 0 then 1 else t⁻¹

private theorem fillInv_pos {X : Matrix (Fin b) (Fin b) ℂ} (hx : X.PosSemidef) :
    (cfc fillInv X).PosDef := by
  have hp : (cfc fillInv X).PosSemidef := by
    refine nonneg_iff_posSemidef.mp (cfc_nonneg fun x h ↦ ?_)
    unfold fillInv
    split
    · exact zero_le_one
    · exact inv_nonneg.mpr (spectrum_nonneg_of_nonneg hx.nonneg h)
  refine hp.posDef_iff_isUnit.mpr ((isUnit_cfc_iff _ _ (X.finite_real_spectrum.continuousOn _)
    (isHermitian_iff_isSelfAdjoint.mp hx.isHermitian)).mpr ?_)
  intro x _
  by_cases h : x = 0 <;> simp [fillInv, h]

private theorem fillInv_mul {X : Matrix (Fin b) (Fin b) ℂ} (hx : X.PosSemidef) :
    cfc fillInv X * X = hx.supportProj := by
  conv_lhs => rhs; rw [← cfc_id' ℝ X (isHermitian_iff_isSelfAdjoint.mp hx.isHermitian)]
  rw [← cfc_mul _ _ X (X.finite_real_spectrum.continuousOn _) (by fun_prop),
    PosSemidef.supportProj, IsHermitian.supportProj_eq_cfc]
  refine cfc_congr fun x _ ↦ ?_
  by_cases h : x = 0 <;> simp [fillInv, h]

private theorem slice_support (hρ : ρ.PosSemidef)
    {X : Matrix (Fin b) (Fin b) ℂ} (hx : X.PosSemidef)
    (hs : hx.supportProj * traceAC_ABC ρ = traceAC_ABC ρ)
    (i j : Fin a) (k l : Fin c) :
    hx.supportProj * (Matrix.of fun u v ↦ ρ (i, u, k) (j, v, l)) =
      (Matrix.of fun u v ↦ ρ (i, u, k) (j, v, l)) := by
  let f : Fin b × Fin a × Fin c → Fin a × Fin b × Fin c := fun p ↦ (p.2.1, p.1, p.2.2)
  let σ := ρ.submatrix f f
  let Q := 1 - hx.supportProj
  let I : Matrix (Fin a × Fin c) (Fin a × Fin c) ℂ := 1
  have hq : Q.IsHermitian := hx.isHermitian.one_sub_supportProj_isHermitian
  have hi : Q * Q = Q := hx.isHermitian.one_sub_supportProj_idem
  have ht : partialTraceRight σ = traceAC_ABC ρ := by
    ext
    simp [partialTraceRight_apply, σ, f, traceAC_ABC, Fintype.sum_prod_type]
  have hz : (Q ⊗ₖ I) * σ = 0 := by
    apply (hρ.submatrix f).proj_mul_eq_zero_of_trace_eq_zero
    · rw [IsHermitian, conjTranspose_kronecker, hq.eq, show Iᴴ = I by simp [I]]
    · rw [← mul_kronecker_mul, hi, show I * I = I by simp [I]]
    · unfold I
      rw [← trace_partialTraceRight, partialTraceRight_kronecker_one_mul, ht,
        show Q * traceAC_ABC ρ = 0 by rw [show Q = 1 - hx.supportProj from rfl, Matrix.sub_mul,
          Matrix.one_mul, hs, sub_self], trace_zero]
  ext u v
  have h := congrArg (fun Z ↦ Z (u, i, k) (v, j, l)) hz
  have h' : (Q * (Matrix.of fun u v ↦ ρ (i, u, k) (j, v, l))) u v = 0 := by
    simpa [Q, σ, f, I, Matrix.mul_apply, Matrix.one_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Prod.mk.injEq, ite_and] using h
  unfold Q at h'
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply] at h'
  exact (sub_eq_zero.mp h').symm

/-- A Markov triple is obtained by multiplying its overlapping pair
marginals with two commuting positive definite factors on the overlap.
Each factor commutes with the slices of one of the two marginals. -/
theorem exists_positive_middle_weights (H : HayashiMarkovDecomposition ρ)
    (hρ : ρ.PosSemidef) :
    ∃ K L : Matrix (Fin b) (Fin b) ℂ, K.PosDef ∧ L.PosDef ∧ Commute K L ∧
      (∀ i j, Commute (bipartiteBlock (traceC_ABC ρ) i j) L) ∧
      (∀ k l, Commute K (bipartiteSlice (traceA_ABC ρ) k l)) ∧
      ∀ i j k l, (Matrix.of fun u v ↦ ρ (i, u, k) (j, v, l)) =
        bipartiteBlock (traceC_ABC ρ) i j * (L * K) * bipartiteSlice (traceA_ABC ρ) k l := by
  obtain ⟨P, Q, hp, hq, ht⟩ := H.exists_commuting_middle_slices
  let X := ∑ i, P i i
  let Y := ∑ k, Q k k
  have hx : X.PosSemidef := posSemidef_sum _ fun i _ ↦ hp i
  have hy : Y.PosSemidef := posSemidef_sum _ fun k _ ↦ hq k
  have hpy (i j) : Commute (P i j) Y :=
    Commute.sum_right _ _ _ fun k _ ↦ (ht i j k k).1
  have hxq (k l) : Commute X (Q k l) :=
    Commute.sum_left _ _ _ fun i _ ↦ (ht i i k l).1
  have hc : Commute X Y := Commute.sum_left _ _ _ fun i _ ↦ hpy i i
  have hA (i j) : bipartiteBlock (traceC_ABC ρ) i j = P i j * Y := by
    unfold Y
    rw [Matrix.mul_sum]
    simp_rw [← fun k ↦ (ht i j k k).2]
    ext
    simp [traceC_ABC, Matrix.sum_apply]
  have hD (k l) : bipartiteSlice (traceA_ABC ρ) k l = X * Q k l := by
    unfold X
    rw [Matrix.sum_mul]
    simp_rw [← fun i ↦ (ht i i k l).2]
    ext
    simp [traceA_ABC, Matrix.sum_apply]
  have hm : traceAC_ABC ρ = X * Y := by
    unfold X
    rw [Matrix.sum_mul]
    simp_rw [← fun i ↦ hA i i]
    ext
    simp [traceAC_ABC, traceC_ABC, Matrix.sum_apply]
  have hsx : hx.supportProj * traceAC_ABC ρ = traceAC_ABC ρ := by
    rw [hm, ← Matrix.mul_assoc, hx.supportProj_mul_self]
  have hsy : hy.supportProj * traceAC_ABC ρ = traceAC_ABC ρ := by
    rw [hm, hc.eq, ← Matrix.mul_assoc, hy.supportProj_mul_self]
  refine ⟨cfc fillInv X, cfc fillInv Y, fillInv_pos hx, fillInv_pos hy,
    ((hc.cfc_real _).symm.cfc_real _).symm, ?_, ?_, ?_⟩
  · intro i j
    rw [hA]
    exact (((hpy i j).mul_left (Commute.refl Y)).symm.cfc_real _).symm
  · intro k l
    rw [hD]
    exact ((Commute.refl X).mul_right (hxq k l)).cfc_real _
  · intro i j k l
    let T := Matrix.of fun u v ↦ ρ (i, u, k) (j, v, l)
    have hleft : hy.supportProj * T = T := slice_support hρ hy hsy i j k l
    have hright : T * hx.supportProj = T := by
      have hh := congrArg Matrix.conjTranspose (slice_support hρ hx hsx j i l k)
      have hstar : (Matrix.of fun u v ↦ ρ (j, u, l) (i, v, k))ᴴ = T := by
        ext u v
        exact hρ.isHermitian.apply _ _
      rw [conjTranspose_mul, hstar,
        show hx.supportProjᴴ = hx.supportProj from hx.isHermitian.supportProj_isHermitian.eq] at hh
      exact hh
    have he : Commute (P i j) (cfc fillInv Y) := ((hpy i j).symm.cfc_real _).symm
    have he' : Commute (cfc fillInv X) (Q k l) := (hxq k l).cfc_real _
    have hf : Commute Y (cfc fillInv Y) := ((Commute.refl Y).cfc_real _).symm
    rw [hA, hD, (hpy i j).eq, (hxq k l).eq, Matrix.mul_assoc Y,
      ← Matrix.mul_assoc (P i j), he.eq]
    calc
      T = hy.supportProj * T * hx.supportProj := by rw [hleft, hright]
      _ = _ := by
        rw [← fillInv_mul hx, ← fillInv_mul hy, ← hf.eq, show T = _ from (ht i j k l).2]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (cfc fillInv X) (Q k l), he'.eq, Matrix.mul_assoc]

end HayashiMarkovDecomposition
