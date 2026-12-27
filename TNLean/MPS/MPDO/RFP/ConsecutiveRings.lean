/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.EndpointRecovery
public import TNLean.MPS.CanonicalForm.VerticalForm.FirstSiteSlice
import TNLean.MPS.Operator.Periodic.FirstSite

/-!
# Two consecutive full rings determine an exact fixed point

The uncontracted complement of one site can be replaced by any other
positive number of sites using Definition 4.1. Hence Lemma C.16 from
arXiv:1606.00608 needs only one fixed positive complement length.
This also means that two consecutive periodic states of lengths at least
two suffice to transfer the refinement and contraction equations.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open MPTensor

namespace MPOTensor

variable {d D E : ℕ} {M : MPOTensor d D} {N : MPOTensor d E}

private theorem firstSiteSlice_rotate {n : ℕ} (σ τ : Fin n → Fin d) (i j : Fin d) :
    firstSiteSlice M σ τ i j = physCloseN M n (M (i,j)) σ τ := by
  rw [firstSiteSlice, mpo_cons_cons, physCloseN_apply, Matrix.trace_mul_comm]

/-- For a canonical fixed point, a linear identity on all one-site slices at one fixed ring
length of at least two holds on every vertical letter. -/
theorem IsRFPViaTS.map_verticalTensor_congr_of_fixed_length (hr : IsRFPViaTS M)
    (hC : M.IsCanonicalForm) {m : ℕ} (hm : 0 < m)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    {F G : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] W}
    (h : ∀ σ τ : Fin m → Fin d, F (firstSiteSlice M σ τ) = G (firstSiteSlice M σ τ)) :
    ∀ v, F (verticalTensor M v) = G (verticalTensor M v) := by
  apply hC.map_verticalTensor_congr
  intro n hn x y
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨C, _, _, _, hC', _⟩ := hr.exists_block_channels k
  obtain ⟨_, R, _, _, _, hR⟩ := hr.exists_block_channels l
  let T := R ∘ₗ C
  have ht X : T (physCloseN M (k + 1) X) = physCloseN M (l + 1) X :=
    (congrArg R (hC' X)).trans (hR X)
  have hs : firstSiteSlice M x y = ∑ σ, ∑ τ,
      T (Matrix.single σ τ 1) x y • firstSiteSlice M σ τ := by
    ext i j
    rw [firstSiteSlice_rotate, ← ht]
    conv_lhs => rw [Matrix.matrix_eq_sum_single (physCloseN M (k + 1) (M (i,j)))]
    simp only [map_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, firstSiteSlice_rotate]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← mul_one (physCloseN M _ _ σ τ), ← smul_eq_mul, ← Matrix.smul_single, map_smul,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  simp only [hs, map_sum, map_smul, h]

/-- Refining the first site produces the corresponding slice of the longer ring. -/
theorem refine_firstSiteSlice {T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hT : ∀ X, T (physClose1 M X) = physClose2 M X)
    {n : ℕ} (σ τ : Fin n → Fin d) (i j : Fin d × Fin d) :
    T (firstSiteSlice M σ τ) i j =
      mpo M (n + 2) (Fin.cons i.1 (Fin.cons i.2 σ)) (Fin.cons j.1 (Fin.cons j.2 τ)) := by
  have hs : firstSiteSlice M σ τ = physClose1 M (evalWord M (List.ofFn σ) (List.ofFn τ)) := by
    ext
    rw [firstSiteSlice, mpo_cons_cons, physClose1_apply]
  rw [hs, hT, physClose2_apply, mpo_cons_cons, List.ofFn_succ, List.ofFn_succ]
  simp [evalWord_cons, Matrix.mul_assoc]

/-- Two consecutive full rings determine the proportionality at every positive size.
The first ring has at least two sites. Neither ring is an interval marginal. -/
theorem IsRFPViaTS.mpo_eq_of_consecutive (hr : IsRFPViaTS M) (hR : IsRFPViaTS N)
    (hC : N.IsCanonicalForm) {m : ℕ} (hm : 0 < m) {z : ℂ}
    (h₁ : mpo N (m + 1) = z • mpo M (m + 1))
    (h₂ : mpo N (m + 2) = z • mpo M (m + 2)) :
    ∀ n, 0 < n → mpo N n = z • mpo M n := by
  obtain ⟨S, T, _, _, hS, hT⟩ := hr
  have hRN := hR
  obtain ⟨_, R, _, _, _, hr'⟩ := hR
  have hs (σ τ : Fin m → Fin d) : firstSiteSlice N σ τ = z • firstSiteSlice M σ τ := by
    ext
    simp only [firstSiteSlice, h₁, Matrix.smul_apply]
  have ht (σ τ : Fin m → Fin d) : R (firstSiteSlice N σ τ) = z • T (firstSiteSlice M σ τ) := by
    ext i j
    rw [refine_firstSiteSlice hr', Matrix.smul_apply, refine_firstSiteSlice hT, h₂,
      Matrix.smul_apply]
  have hon (σ τ : Fin m → Fin d) : S (T (firstSiteSlice M σ τ)) = firstSiteSlice M σ τ := by
    have hf : firstSiteSlice M σ τ = physClose1 M (evalWord M (List.ofFn σ) (List.ofFn τ)) := by
      ext
      rw [firstSiteSlice, mpo_cons_cons, physClose1_apply]
    rw [hf, hT, hS]
  have hvl := hRN.map_verticalTensor_congr_of_fixed_length hC hm (F := T) (G := R)
    fun σ τ ↦ by rw [ht, hs, map_smul]
  have hvr := hRN.map_verticalTensor_congr_of_fixed_length hC hm
    (F := S ∘ₗ R) (G := LinearMap.id) fun σ τ ↦ by
      rw [LinearMap.comp_apply, ht, map_smul, hon, hs, LinearMap.id_apply]
  have hslice (a b) : physicalSlice N a b = verticalTensor N (a, b) := rfl
  have hu (X) : T (physClose1 N X) = physClose2 N X := by
    rw [← hr']
    simp only [physClose1_eq_sum_physicalSlice, hslice, map_sum, map_smul, hvl]
  have hd (X) : S (physClose2 N X) = physClose1 N X := by
    rw [← hr', ← LinearMap.comp_apply]
    simp only [physClose1_eq_sum_physicalSlice, hslice, map_sum, map_smul, hvr, LinearMap.id_apply]
  have step (k : ℕ) :
      mpo N (k + 1) = z • mpo M (k + 1) ↔ mpo N (k + 2) = z • mpo M (k + 2) := by
    constructor
    · intro he
      rw [← refineFirstSite_mpo N T hu, he, map_smul, refineFirstSite_mpo M T hT]
    · intro he
      rw [← coarsenFirstTwoSites_mpo N S hd, he, map_smul, coarsenFirstTwoSites_mpo M S hS]
  have hall (k : ℕ) : mpo N (k + 1) = z • mpo M (k + 1) ↔ mpo N 1 = z • mpo M 1 := by
    induction k with
    | zero => rfl
    | succ k ih => exact (step k).symm.trans ih
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (hall k).mpr ((hall m).mp h₁)

/-- Two consecutive nonempty periodic states, starting at any size at least two,
identify the entire normalized family. -/
theorem IsRFPViaTS.normalizedMPO_eq_of_consecutive (hr : IsRFPViaTS M) (hR : IsRFPViaTS N)
    (hC : N.IsCanonicalForm) {m : ℕ} (hm : 0 < m)
    (ht' : (mpo N 1).trace ≠ 0)
    (h₁ : normalizedMPO N (m + 1) = normalizedMPO M (m + 1))
    (h₂ : normalizedMPO N (m + 2) = normalizedMPO M (m + 2)) :
    ∀ n, 0 < n → normalizedMPO N n = normalizedMPO M n := by
  have aux (n : ℕ) (hn : 0 < n) :
      normalizedMPO N n = normalizedMPO M n ↔
        mpo N n = ((mpo N 1).trace / (mpo M 1).trace) • mpo M n := by
    rw [normalizedMPO, normalizedMPO, hr.trace_mpo_eq hn, hR.trace_mpo_eq hn,
      div_eq_mul_inv, mul_smul, inv_smul_eq_iff₀ ht']
  intro n hn
  exact (aux n hn).mpr (hr.mpo_eq_of_consecutive hR hC hm ((aux _ (by omega)).mp h₁)
    ((aux _ (by omega)).mp h₂) n hn)

end MPOTensor
