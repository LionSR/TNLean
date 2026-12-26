/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNTPresentation.LeftCanonical
public import TNLean.MPS.CanonicalForm.SimpleMPO.FourSiteSectorProjectors
public import TNLean.MPS.Tensor.DirectSum.BlockGauge
import TNLean.MPS.CanonicalForm.SimpleMPO.BNTProjectorSelection
import TNLean.MPS.CanonicalForm.SimpleMPO.SimpleTensor

/-!
# Separating projectors for a simple tensor satisfying saturation of the area law

The BNT projectors obtained from the four-site quantum-Markov decomposition resolve only the
positive-weight Markov support, and every physical slice is absorbed on both sides by the projector
of its label.  Adding the complementary projection to one of them gives orthogonal projectors which
resolve the full physical identity and retain the local separation relation.

**Local fix (inactive sectors):** The source removes zero-weight Markov
summands before defining the separating projectors. The formal decomposition
retains them and assigns them to one BNT label, as documented in
`docs/paper-gaps/cpgsv17_mpdo_sal_zcl_eta_local_structure.tex`.

## Main declarations

* `exists_resolution_of_pairwise_orthogonal`: completion of pairwise orthogonal projections.
* `exists_bntSeparatingProjectors_of_horizontalCF_isSourceZCL_isSAL`:
  the source-faithful standing-context theorem, with copy independence derived
  from ZCL.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Appendix C.2, equations `Pis` and `PjKiPj`, lines 1680--1737
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPOTensor

variable {d : ℕ}

/-- Pairwise orthogonal projections `P s` extend to a resolution `Q` of the identity, by adding the
projection `1 - ∑ t, P t` to one of them. If a matrix `A` is absorbed on both sides by `P i`, then
`Q s * A * Q t = 0` unless `s = i = t`. -/
theorem exists_resolution_of_pairwise_orthogonal {g : ℕ} (P : Fin g → Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ s, IsOrthogonalProjection (P s)) (hPorth : ∀ {s t}, s ≠ t → P s * P t = 0)
    (s₀ : Fin g) :
    ∃ Q : Fin g → Matrix (Fin d) (Fin d) ℂ,
      (∀ s, IsOrthogonalProjection (Q s)) ∧ (∀ s t, s ≠ t → Q s * Q t = 0) ∧ ∑ s, Q s = 1 ∧
      ∀ (i : Fin g) (A : Matrix (Fin d) (Fin d) ℂ), P i * A = A → A * P i = A →
        ∀ s t, s ≠ t ∨ i ≠ s → Q s * A * Q t = 0 := by
  classical
  set R : Matrix (Fin d) (Fin d) ℂ := 1 - ∑ t, P t with hR
  have hsumP : ∀ i, (∑ t, P t) * P i = P i := fun i ↦ by
    rw [Finset.sum_mul, Finset.sum_eq_single i (fun t _ h ↦ hPorth h) (by simp), (hP i).2]
  have hPsum : ∀ i, P i * ∑ t, P t = P i := fun i ↦ by
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun t _ h ↦ hPorth h.symm) (by simp), (hP i).2]
  have hRP : ∀ i, R * P i = 0 := fun i ↦ by rw [hR, sub_mul, one_mul, hsumP, sub_self]
  have hPR : ∀ i, P i * R = 0 := fun i ↦ by rw [hR, mul_sub, mul_one, hPsum, sub_self]
  have hRR : R * R = R := by
    conv_lhs => rw [hR, sub_mul, one_mul, Finset.sum_mul]
    rw [← hR, Finset.sum_eq_zero fun i _ ↦ hPR i, sub_zero]
  have hRherm : R.IsHermitian :=
    Matrix.isHermitian_one.sub (isSelfAdjoint_sum _ fun i _ ↦ (hP i).1)
  let Q : Fin g → Matrix (Fin d) (Fin d) ℂ := fun s ↦ P s + if s = s₀ then R else 0
  have hQP : ∀ s i, Q s * P i = if s = i then P i else 0 := fun s i ↦ by
    have : (if s = s₀ then R else 0) * P i = 0 := by split_ifs <;> simp [hRP]
    rw [add_mul, this, add_zero]
    split_ifs with h
    · rw [h, (hP i).2]
    · exact hPorth h
  have hPQ : ∀ s i, P i * Q s = if i = s then P i else 0 := fun s i ↦ by
    have : P i * (if s = s₀ then R else 0) = 0 := by split_ifs <;> simp [hPR]
    rw [mul_add, this, add_zero]
    split_ifs with h
    · rw [← h, (hP i).2]
    · exact hPorth h
  have hQR : ∀ s, Q s * R = if s = s₀ then R else 0 := fun s ↦ by
    rw [add_mul, hPR, zero_add]
    split_ifs <;> simp [hRR]
  refine ⟨Q, fun s ↦ ⟨(hP s).1.add ?_, ?_⟩, fun s t hst ↦ ?_, ?_, fun i A hl hr s t hst ↦ ?_⟩
  · split_ifs
    · exact hRherm
    · exact Matrix.isHermitian_zero
  · change Q s * (P s + if s = s₀ then R else 0) = Q s
    by_cases h : s = s₀
    · rw [mul_add, hQP, ite_eq_left rfl, ite_eq_left h, hQR, ite_eq_left h]
      simp [Q, h]
    · rw [mul_add, hQP, ite_eq_left rfl, ite_eq_right h, mul_zero]
      simp [Q, h]
  · change Q s * (P t + if t = s₀ then R else 0) = 0
    rw [mul_add, hQP, ite_eq_right hst, zero_add]
    by_cases h : t = s₀
    · rw [ite_eq_left h, hQR, ite_eq_right fun hs ↦ hst (hs.trans h.symm)]
    · rw [ite_eq_right h, mul_zero]
  · simp [Q, Finset.sum_add_distrib, hR]
  · rw [← hl, ← Matrix.mul_assoc, hQP]
    by_cases hs : s = i
    · have ht : i ≠ t := fun h ↦ hst.elim (· (hs.trans h)) (· hs.symm)
      rw [ite_eq_left hs, hl, ← hr, Matrix.mul_assoc, hPQ, ite_eq_right ht, mul_zero]
    · rw [ite_eq_right hs, zero_mul, zero_mul]

/-- **Separating projectors in the source standing context.**

Let $M$ be a simple tensor in block-injective canonical form which satisfies
ZCL and SAL. Its horizontal canonical form is presented through the direct
sum of the weighted BNT copies and their block-diagonal gauge. Simplicity says
that no representative has nilpotent physical-trace transfer, while biCF gives
the simultaneous one-site span after the common blocking. Then the BNT
representatives admit orthogonal projectors $P_s$ such that
\[
  \sum_s P_s=\mathbf 1,
  \qquad
  P_sK_i^{\beta\alpha}P_t=0
  \quad\text{whenever }s\ne t\text{ or }i\ne s.
\]

The theorem does not assume that the copy weights agree. It derives their
equality from the source ZCL equation and the horizontal canonical-form gauge
identity.

Source: arXiv:1606.00608, Appendix C.2, Case II and Lemma `lemmus`, lines
1626--1691; the projector argument continues through line 1737. -/
theorem exists_bntSeparatingProjectors_of_horizontalCF_isSourceZCL_isSAL
    {D : ℕ} (M : MPOTensor d D)
    (S : MPSTensor.SectorDecomposition (Fin d × Fin d))
    (hCF : MPSTensor.IsLeftCanonicalBNTPresentation S)
    (hTotal : S.totalDim = D)
    (X : (s : Fin S.totalCopies) → GL (Fin (S.flatDim s)) ℂ)
    (hEq : ∀ i : Fin d × Fin d,
      M i =
        cast (by rw [hTotal] :
            Matrix (Fin S.totalDim) (Fin S.totalDim) ℂ =
              Matrix (Fin D) (Fin D) ℂ)
          ((MPSTensor.globalGaugeOfBlocks X :
                Matrix (Fin S.totalDim) (Fin S.totalDim) ℂ) *
            S.toTensor i *
            (((MPSTensor.globalGaugeOfBlocks X)⁻¹ :
                GL (Fin S.totalDim) ℂ) :
              Matrix (Fin S.totalDim) (Fin S.totalDim) ℂ)))
    (hnonNil : ∀ j,
      ¬ IsNilpotent (physTraceTransfer (S.basis j)))
    (hSpan : MPSTensor.WordTupleSpanTop S.basis 1)
    (hZCL : IsSourceZCL M)
    (hSAL : IsSAL M) :
    ∃ P : Fin S.basisCount → Matrix (Fin d) (Fin d) ℂ,
      (∀ s, IsOrthogonalProjection (P s)) ∧
      (∀ s t, s ≠ t → P s * P t = 0) ∧
      (∑ s, P s) = 1 ∧
      ∀ (i s t : Fin S.basisCount), s ≠ t ∨ i ≠ s →
        ∀ (β α : Fin (S.basisDim i)),
          P s * physicalSlice (S.basis i) β α * P t = 0 := by
  subst D
  have hGauge : MPTensor.GaugeEquiv S.toTensor M := by
    refine ⟨MPSTensor.globalGaugeOfBlocks X, ?_⟩
    intro i
    simpa using hEq i
  have hM : MPTensor.SameMPV₂Pos M S.toTensor :=
    fun N _hN σ ↦ (hGauge.sameMPV N σ).symm
  have hWeight : ∀ (j : Fin S.basisCount) (q q' : Fin (S.copies j)),
      S.weight j q = S.weight j q' :=
    weight_copy_independent_of_isSourceZCL S rfl X hEq hZCL hnonNil
  obtain ⟨W, -⟩ := exists_bntSectorProjectors_four_of_sameMPV₂Pos_isSAL
    M S hM hWeight hnonNil hSpan hSAL
  obtain ⟨P, hProj, hOrth, hSum, hSep⟩ := exists_resolution_of_pairwise_orthogonal
    (fun s ↦ bntSectorProjection W.hC W.hρ W.hη W.hR s)
    (fun s ↦ bntSectorProjection_isOrthogonal W.hC W.hρ W.hη W.hR s)
    (fun hst ↦ bntSectorProjection_mul_eq_zero W.hC W.hρ W.hη W.hR hst)
    ⟨0, hCF.basisCount_pos⟩
  exact ⟨P, hProj, hOrth, hSum, fun i s t hst β α ↦ hSep i _
    (bntSectorProjection_mul_physicalSlice_self W.hC W.hρ W.hη W.hR i β α)
    (physicalSlice_mul_bntSectorProjection_self W.hC W.hρ W.hη W.hR i β α) s t hst⟩

end MPOTensor
