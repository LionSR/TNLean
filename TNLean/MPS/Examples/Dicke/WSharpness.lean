/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Dicke.Minimum
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicProducts

/-!
# Sharpness of the periodic-bond gap

The W family has Schmidt rank at most two on *all* bipartitions and ordinary
tensor rank exactly \(N\). Together with the leading constant for the periodic
bond, this witnesses sharpness of the square-root exponent for exact MPS under
permutations. The lower bound on ordinary tensor rank uses elimination of a
product term, allowing arbitrary vacuum amplitude throughout the induction.
-/

@[expose] public section

noncomputable section

open ManyBody

namespace MPSTensor

variable {N K : ℕ}

/-- The excitation lies on exactly one side of any cut. -/
theorem cutRank_wIndicator_le_two (S : Finset (Fin N)) :
    cutRank S (wIndicator N) ≤ 2 := by
  let left := fun σ : RegionConfig (fun _ : Fin N ↦ Fin 2) S ↦
    ∑ i : {i : Fin N // i ∈ S}, if σ i = 1 then 1 else 0
  let right := fun τ : ComplConfig (fun _ : Fin N ↦ Fin 2) S ↦
    ∑ i : {i : Fin N // i ∉ S}, if τ i = 1 then 1 else 0
  let U := Matrix.vecMulVec (fun σ ↦ if left σ = 1 then (1 : ℂ) else 0)
    (fun τ ↦ if right τ = 0 then (1 : ℂ) else 0)
  let V := Matrix.vecMulVec (fun σ ↦ if left σ = 0 then (1 : ℂ) else 0)
    (fun τ ↦ if right τ = 1 then (1 : ℂ) else 0)
  have hM : cutMatrix S (wIndicator N) = U + V := by
    ext σ τ
    rw [cutMatrix_apply, wIndicator_apply, List.count_ofFn, Finset.card_filter,
      ← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ S)]
    have hL (t : {t // t ∈ S}) : (cutEquiv _ S).symm (σ, τ) t = σ t :=
      cutEquiv_symm_apply_mem σ τ t.property
    have hR (t : {t // t ∉ S}) : (cutEquiv _ S).symm (σ, τ) t = τ t :=
      cutEquiv_symm_apply_not_mem σ τ t.property
    simp only [hL, hR, Matrix.add_apply, U, V, Matrix.vecMulVec_apply]
    rw [Subsingleton.elim (Subtype.fintype fun t ↦ t ∈ S) (Finset.Subtype.fintype S)]
    change (if left σ + right τ = 1 then (1 : ℂ) else 0) = _
    split_ifs <;> first | omega | norm_num
  rw [cutRank, hM]
  exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add (Matrix.rank_vecMulVec_le _ _)
    (Matrix.rank_vecMulVec_le _ _))

private def plusVacuum (a : ℂ) (σ : Cfg 2 N) : ℂ :=
  if (List.ofFn σ).count 1 = 0 then a else wIndicator N σ

private lemma rank_plusVacuum (a : ℂ) (h : HasTensorRankLE (plusVacuum (N := N) a) K) :
    N ≤ K := by
  classical
  induction N generalizing a K with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨I, inst, c, v, hcard, he⟩ := h
    let p := fun i (σ : Cfg 2 n) ↦ ∏ t : Fin n, v i t.succ (σ t)
    have hσ (b : Fin 2) (σ : Cfg 2 n) : plusVacuum a (Fin.cons b σ) =
        ∑ i, c i * (v i 0 b * p i σ) := by
      rw [he]
      simp only [p, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hsum : ∑ i, c i * (v i 0 1 * p i (fun _ ↦ 0)) ≠ 0 := by
      rw [← hσ]
      simp only [plusVacuum, wIndicator_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        List.count_cons_self, List.ofFn_const, List.count_replicate]
      simp
    obtain ⟨i, hi, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hvi : v i 0 1 ≠ 0 := fun hv ↦ hi' (by rw [hv, zero_mul, mul_zero])
    let t := v i 0 0 / v i 0 1
    let d := fun j ↦ c j * (v j 0 0 - t * v j 0 1)
    have hdi : d i = 0 := by simp [d, t, div_mul_cancel₀ _ hvi]
    let J := Finset.univ.erase i
    have hJ : Fintype.card J + 1 ≤ K := by
      rw [Fintype.card_coe, Finset.card_erase_add_one hi, Finset.card_univ]
      exact hcard
    refine le_trans (Nat.succ_le_succ (ih (a - t) (K := Fintype.card J) ?_)) hJ
    refine ⟨J, inferInstance, fun j ↦ d j, fun j s ↦ v j s.succ, le_rfl, fun σ ↦ ?_⟩
    have hrec : plusVacuum (a - t) σ =
        plusVacuum a (Fin.cons 0 σ) - t * plusVacuum a (Fin.cons 1 σ) := by
      simp only [plusVacuum, wIndicator_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        List.count_cons_self, List.count_cons]
      by_cases hz : (List.ofFn σ).count 1 = 0 <;> simp [-List.count_ofFn, hz]
    rw [hrec, hσ, hσ, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ j, d j * p j σ := Finset.sum_congr rfl fun j _ ↦ by dsimp [d]; ring
      _ = ∑ j ∈ J, d j * p j σ := by
        rw [← Finset.add_sum_erase _ _ hi, hdi, zero_mul, zero_add]
      _ = _ := (Finset.sum_coe_sort J (fun j ↦ d j * p j σ)).symm

/-- The ordinary tensor rank of the W state is exactly the ring length. -/
theorem hasTensorRankLE_wIndicator_iff : HasTensorRankLE (wIndicator N) K ↔ N ≤ K := by
  constructor
  · intro h
    refine rank_plusVacuum 0 ?_
    have he : plusVacuum (N := N) 0 = wIndicator N := by
      funext σ
      simp only [plusVacuum, wIndicator_apply]
      split_ifs <;> first | rfl | omega
    rwa [he]
  · intro h
    refine ⟨Fin N, inferInstance, fun _ ↦ 1,
      fun i t b ↦ if b = excitedAt N i t then 1 else 0, by simpa, fun σ ↦ ?_⟩
    let S := Finset.univ.filter fun t ↦ σ t = 1
    have he (i : Fin N) : (∀ t, σ t = excitedAt N i t) ↔ S = {i} := by
      constructor
      · intro hv
        ext t
        simp [S, hv, excitedAt]
      · intro hs t
        have ht : σ t = 1 ↔ t = i := by
          simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            using (show t ∈ S ↔ t ∈ ({i} : Finset (Fin N)) by rw [hs])
        by_cases hi : t = i
        · rw [excitedAt, ite_eq_left hi]
          exact ht.mpr hi
        · have : σ t = 0 := by have := mt ht.mp hi; omega
          simp [excitedAt, hi, this]
    simp only [wIndicator_apply, List.count_ofFn, one_mul, Finset.prod_ite_zero,
      Finset.mem_univ, forall_const, Finset.prod_const_one, he]
    change (if S.card = 1 then (1 : ℂ) else 0) = ∑ i, if S = {i} then 1 else 0
    by_cases hs : S.card = 1
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hs
      simp [hi]
    · have hn (i) : S ≠ {i} := fun hi ↦ hs (Finset.card_eq_one.mpr ⟨i, hi⟩)
      simp [hs, hn]

end MPSTensor
