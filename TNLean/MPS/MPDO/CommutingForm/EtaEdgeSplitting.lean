/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.CommutingForm.FourCycleFactorization
public import TNLean.MPS.MPDO.CommutingForm.FixedBondProductEtaTensor
import TNLean.MPS.Operator.Periodic.OperatorCyclicSum

/-!
# The splitting property of cyclic edge weights

The products of the translates of a positive commuting bond are, in the coordinates of
arXiv:1606.00608, Appendix C.2, equation `sigmaNK2`, lines 1581--1605, direct sums over cyclic
sector configurations of products of positive edge matrices `η q h`. This file shows that the
corresponding edge weights have the splitting property `MPOTensor.FourCycle.EdgeSplitting`, and
that phases in the coefficients of the edge matrices cancel around the ring when the resulting
chain operator is positive semidefinite (`MPOTensor.FourCycle.mpo_eq_norm_smul`).
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

namespace MPOTensor.FourCycle

variable {d K : ℕ}

section Site
variable {dl dr : Fin K → ℕ} (e : Matrix.EtaSiteIndex K dl dr ≃ Fin d)

/-- The sector label of a one-site basis vector. -/
def siteLabel (i : Fin d) : Fin K := (e.symm i).1

/-- The site index with the right half of `x` and the left half of `y`, if both lie in the same
sector; otherwise `x`. -/
def glueIndex (x y : Matrix.EtaSiteIndex K dl dr) : Matrix.EtaSiteIndex K dl dr :=
  if h : y.1 = x.1 then ⟨x.1, (x.2.1, Fin.cast (congrArg dl h) y.2.2)⟩ else x

/-- The basis vector with the right half of `i` and the left half of `j`, if both lie in the same
sector; otherwise `i`. -/
def mixSite (i j : Fin d) : Fin d := e (glueIndex (e.symm i) (e.symm j))

theorem exists_glueIndex_left (x y : Matrix.EtaSiteIndex K dl dr) :
    ∃ l, glueIndex x y = ⟨x.1, (x.2.1, l)⟩ := by
  unfold glueIndex
  split_ifs with h
  · exact ⟨_, rfl⟩
  · exact ⟨x.2.2, rfl⟩

theorem exists_glueIndex_right {x y : Matrix.EtaSiteIndex K dl dr} (h : x.1 = y.1) :
    ∃ r, glueIndex x y = ⟨y.1, (r, y.2.2)⟩ := by
  obtain ⟨k, r, l⟩ := x
  obtain ⟨k', r', l'⟩ := y
  obtain rfl : k = k' := h
  exact ⟨r, by simp [glueIndex]⟩

@[simp] theorem siteLabel_mixSite (i j : Fin d) : siteLabel e (mixSite e i j) = siteLabel e i := by
  obtain ⟨l, hl⟩ := exists_glueIndex_left (e.symm i) (e.symm j)
  simp [siteLabel, mixSite, hl]

end Site

section Weight
variable (dl dr : Fin K → ℕ) (e : Matrix.EtaSiteIndex K dl dr ≃ Fin d)
  (η : (q h : Fin K) → Matrix (Matrix.EtaEdgeIndex dl dr q h) (Matrix.EtaEdgeIndex dl dr q h) ℂ)

/-- The edge weight vanishes unless ket and bra have the same sectors. -/
theorem etaCyclicEdgeWeight_eq_zero {i j i' j' : Fin d}
    (h : ¬ (siteLabel e i = siteLabel e j ∧ siteLabel e i' = siteLabel e j')) :
    etaCyclicEdgeWeight dl dr e η i j i' j' = 0 := by
  rw [etaCyclicEdgeWeight]
  exact Matrix.blockDiagonal'_apply_ne _ _ _ fun h' ↦
    h ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩

/-- Coefficients of the edge matrices factor out of the edge weight. -/
theorem etaCyclicEdgeWeight_smul (t : Fin K → Fin K → ℂ) (i j i' j' : Fin d) :
    etaCyclicEdgeWeight dl dr e (fun q h ↦ t q h • η q h) i j i' j' =
      t (siteLabel e i) (siteLabel e i') * etaCyclicEdgeWeight dl dr e η i j i' j' := by
  simp only [etaCyclicEdgeWeight, Matrix.blockDiagonal'_apply, siteLabel]
  split_ifs <;> simp

theorem etaCyclicEdgeWeight_eq_zero_of_eq_zero {i i' : Fin d} (j j' : Fin d)
    (h : η (siteLabel e i) (siteLabel e i') = 0) :
    etaCyclicEdgeWeight dl dr e η i j i' j' = 0 := by
  simp only [siteLabel] at h
  simp only [etaCyclicEdgeWeight, Matrix.blockDiagonal'_apply]
  split_ifs
  · exact congrFun (congrFun h _) _
  · rfl

/-- The cyclic edge weight as a function of the site indices. -/
noncomputable def indexWeight (x y x' y' : Matrix.EtaSiteIndex K dl dr) : ℂ :=
  Matrix.blockDiagonal' (fun qh : Fin K × Fin K ↦ η qh.1 qh.2)
    ⟨(x.1, x'.1), (x.2.1, x'.2.2)⟩ ⟨(y.1, y'.1), (y.2.1, y'.2.2)⟩

theorem etaCyclicEdgeWeight_eq_index (i j i' j' : Fin d) :
    etaCyclicEdgeWeight dl dr e η i j i' j' =
      indexWeight dl dr η (e.symm i) (e.symm j) (e.symm i') (e.symm j') := rfl

/-- The cyclic edge weights of a family `η` form an edge splitting. A letter is a pair of a ket and
a bra basis vector; it is labelled if both lie in the same sector.

Source: arXiv:1606.00608, Appendix C.2, equation `sigmaNK2`, lines 1581--1605. -/
noncomputable def etaSplitting : EdgeSplitting (Fin d × Fin d) (Fin K) where
  W a b := etaCyclicEdgeWeight dl dr e η a.1 a.2 b.1 b.2
  lab a := if siteLabel e a.1 = siteLabel e a.2 then some (siteLabel e a.1) else none
  mix a a' := (mixSite e a.1 a'.1, mixSite e a.2 a'.2)
  left_none a b h := etaCyclicEdgeWeight_eq_zero dl dr e η fun h' ↦ by simp [h'.1] at h
  right_none a b h := etaCyclicEdgeWeight_eq_zero dl dr e η fun h' ↦ by simp [h'.2] at h
  lab_mix a a' _ := by simp
  mix_left a a' b _ := by
    obtain ⟨l, hl⟩ := exists_glueIndex_left (e.symm a.1) (e.symm a'.1)
    obtain ⟨l', hl'⟩ := exists_glueIndex_left (e.symm a.2) (e.symm a'.2)
    simp only [etaCyclicEdgeWeight_eq_index, mixSite, Equiv.symm_apply_apply, hl, hl']
    rfl
  mix_right a a' b h := by
    by_cases h1 : siteLabel e a.1 = siteLabel e a.2
    · by_cases h2 : siteLabel e a'.1 = siteLabel e a'.2
      · rw [ite_eq_left h1, ite_eq_left h2, Option.some_inj] at h
        obtain ⟨l, hl⟩ := exists_glueIndex_right h
        obtain ⟨l', hl'⟩ := exists_glueIndex_right (h1.symm.trans (h.trans h2))
        simp only [etaCyclicEdgeWeight_eq_index, mixSite, Equiv.symm_apply_apply, hl, hl']
        rfl
      · simp [h1, h2] at h
    · by_cases h2 : siteLabel e a'.1 = siteLabel e a'.2
      · simp [h1, h2] at h
      · rw [etaCyclicEdgeWeight_eq_zero dl dr e η (by simp [h1]),
          etaCyclicEdgeWeight_eq_zero dl dr e η (by simp [h2])]

end Weight

/-- The chain operator of a tensor with rank-one letters is the product over the ring of the
contractions of neighbouring vectors. -/
theorem mpo_apply_of_vecMulVec {D N : ℕ} [NeZero N] (M : MPOTensor d D)
    (L R : Fin d × Fin d → Fin D → ℂ) (h : ∀ a, M a = Matrix.vecMulVec (L a) (R a))
    (σ τ : Fin N → Fin d) :
    mpo M N σ τ = ∏ n, R (σ n, τ n) ⬝ᵥ L (σ (n + 1), τ (n + 1)) := by
  rw [mpo_apply_eq_sum_cyclic]
  simp only [h, Matrix.vecMulVec_apply, dotProduct]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ,
    ← ((Equiv.addRight (1 : Fin N)).arrowCongr (Equiv.refl _)).sum_comp]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun n _ ↦ by simp [Equiv.arrowCongr]
  · rw [← Equiv.prod_comp (Equiv.addRight (1 : Fin N))]
    exact Finset.prod_congr rfl fun n _ ↦ by simp [Equiv.arrowCongr]

section Positivity
variable (dl dr : Fin K → ℕ) (e : Matrix.EtaSiteIndex K dl dr ≃ Fin d)
  (η : (q h : Fin K) → Matrix (Matrix.EtaEdgeIndex dl dr q h) (Matrix.EtaEdgeIndex dl dr q h) ℂ)

private theorem exists_diag_pos {m : Type*} [Finite m] {P : Matrix m m ℂ} (hP : P.PosSemidef)
    (h : P ≠ 0) : ∃ x, 0 < P x x := by
  have := Fintype.ofFinite m
  by_contra! hc
  refine h (hP.trace_eq_zero_iff.mp (Finset.sum_eq_zero fun x _ ↦ ?_))
  exact ((hP.diag_nonneg (i := x)).eq_or_lt.resolve_right (hc x)).symm

/-- **Phases cancel around the ring.** Suppose that the entries of a positive semidefinite chain
operator are products of cyclic edge weights of positive matrices `η q h`, with coefficients
`t q h`. Then the coefficients may be replaced by their absolute values.

Used for arXiv:1606.00608, Appendix C.2, Proposition `prop4to2`, lines 1801--1808. -/
theorem mpo_eq_norm_smul (hη : ∀ q h, (η q h).PosSemidef) (t : Fin K → Fin K → ℂ)
    {D N : ℕ} [NeZero N] (M : MPOTensor d D)
    (hM : ∀ σ τ : Fin N → Fin d, mpo M N σ τ =
      ∏ n, t (siteLabel e (σ n)) (siteLabel e (σ (n + 1))) *
        etaCyclicEdgeWeight dl dr e η (σ n) (τ n) (σ (n + 1)) (τ (n + 1)))
    (hpos : (mpo M N).PosSemidef) :
    mpo M N = mpo (cyclicEdgeWeightTensor
      (etaCyclicEdgeWeight dl dr e fun q h ↦ ((‖t q h‖ : ℝ) : ℂ) • η q h)) N := by
  classical
  ext σ τ
  rw [hM, mpo_cyclicEdgeWeightTensor]
  simp only [etaCyclicEdgeWeight_smul]
  let k : Fin N → Fin K := fun n ↦ siteLabel e (σ n)
  by_cases hz : ∃ n, η (k n) (k (n + 1)) = 0
  · obtain ⟨n, hn⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ n)
        (by rw [etaCyclicEdgeWeight_eq_zero_of_eq_zero dl dr e η _ _ hn, mul_zero]),
      Finset.prod_eq_zero (Finset.mem_univ n)
        (by rw [etaCyclicEdgeWeight_eq_zero_of_eq_zero dl dr e η _ _ hn, mul_zero])]
  · push Not at hz
    choose x hx using fun n ↦ exists_diag_pos (hη _ _) (hz n)
    let ρ := (Matrix.etaCyclicEdgeEquiv dl dr e).symm ⟨k, x⟩
    have hρ (n : Fin N) : siteLabel e (ρ n) = k n := by
      simp [ρ, siteLabel]
    have hw : ∏ n, etaCyclicEdgeWeight dl dr e η (ρ n) (ρ n) (ρ (n + 1)) (ρ (n + 1)) =
        ∏ n, η (k n) (k (n + 1)) (x n) (x n) := by
      have h := congrFun (congrFun
        (reindex_mpo_cyclicEdgeWeightTensor_etaCyclicEdgeWeight (N := N) dl dr e η) ⟨k, x⟩) ⟨k, x⟩
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, mpo_cyclicEdgeWeightTensor] at h
      let P (k : Fin N → Fin K) : Matrix
          ((n : Fin N) → Matrix.EtaEdgeIndex dl dr (k n) (k (n + 1)))
          ((n : Fin N) → Matrix.EtaEdgeIndex dl dr (k n) (k (n + 1))) ℂ :=
        fun x y ↦ ∏ n, η (k n) (k (n + 1)) (x n) (y n)
      exact h.trans (Matrix.blockDiagonal'_apply_eq P k x x)
    have hdiag := hpos.diag_nonneg (i := ρ)
    rw [hM, Finset.prod_mul_distrib, hw] at hdiag
    simp only [hρ] at hdiag
    have ht : 0 ≤ ∏ n, t (k n) (k (n + 1)) := by
      have hp : 0 < ∏ n, η (k n) (k (n + 1)) (x n) (x n) :=
        Finset.prod_pos fun n _ ↦ hx n
      have h := mul_nonneg hdiag (inv_nonneg.mpr hp.le)
      rwa [mul_assoc, mul_inv_cancel₀ hp.ne', mul_one] at h
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    change ∏ n, t (k n) (k (n + 1)) = ∏ n, ((‖t (k n) (k (n + 1))‖ : ℝ) : ℂ)
    rw [← Complex.ofReal_prod, ← norm_prod]
    exact (Complex.norm_of_nonneg' ht).symm

end Positivity

end MPOTensor.FourCycle
