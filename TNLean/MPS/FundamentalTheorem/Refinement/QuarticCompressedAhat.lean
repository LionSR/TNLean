/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularLowRank

/-!
# Invertible-square criteria for `D = 4` `(2, 1)`-compressed subspaces

Develops the period-2 invertible-square theorems for normalized `(2, 1)`-compressed subspaces of
`M_4(ℂ)` feeding the unconditional `D = 4` and multi-4-block Theorem 4.1 proofs for
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. `Matrix.rank_three_iff_of_compressed_two_one_std`: exact rank-3 characterization for a
   normalized `(2, 1)`-compressed matrix in terms of its bottom row `v` and cross product
   `ahat × bhat`.
2. `Matrix.exists_isUnit_mem_sq_of_compressed_dim_ahat_ge_two_std`: Part I.2a invertible-square
   theorem when `dim ahat(S) ≥ 2` via the Master Rank-3 Invertible-Square Lemma.
3. `Matrix.exists_isUnit_mem_sq_of_compressed_cf_fg_two_std`: invertible-square theorem for the
   `a ≡ 0`, `dim range(c, f) = 2`, `dim range(f, g) = 2` branch of Part I.2b.

**Scope restriction (Class I invertible-square branches):** Supplies the `q = 2` invertibility
steps for `(2, 1)`-compressed subspaces in `M_4(ℂ)`; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open Module (finrank)
open Submodule (finrank_mono mul_mem_mul)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators Pointwise

namespace Matrix

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Vec4 := Fin 4 → ℂ
private abbrev Vec3 := Fin 3 → ℂ
private abbrev Vec2 := Fin 2 → ℂ

private def ahat (M : Mat4) : Vec3 := ![M 0 2, M 1 2, M 3 2]
private def bhat (M : Mat4) : Vec3 := ![M 0 3, M 1 3, M 3 3]
private def cross3 (u v : Vec3) : Vec3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
private def nVec (M : Mat4) : Vec3 := cross3 (ahat M) (bhat M)
private def x0Vec (M : Mat4) : Vec4 := ![-M 2 1, M 2 0, 0, 0]
private def y0Vec (M : Mat4) : Vec4 := ![nVec M 0, nVec M 1, 0, nVec M 2]

private lemma mulVec_x0Vec {M : Mat4}
    (h21 : M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0) :
    M *ᵥ x0Vec M = 0 := funext fun i => by
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, x0Vec, h21.1, h21.2.1]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, x0Vec, h21.2.2.1, h21.2.2.2.1]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, x0Vec]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, x0Vec, h21.2.2.2.2.1, h21.2.2.2.2.2]

private lemma transpose_mulVec_y0Vec {M : Mat4}
    (h21 : M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0) :
    Mᵀ *ᵥ y0Vec M = 0 := funext fun i => by
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, y0Vec, h21.1, h21.2.2.1, h21.2.2.2.2.1]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, y0Vec, h21.2.1, h21.2.2.2.1, h21.2.2.2.2.2]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, y0Vec, nVec, cross3, ahat, bhat]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, y0Vec, nVec, cross3, ahat, bhat]; ring

private theorem rank_three_of_v_ne_zero_of_n_ne_zero {M : Mat4}
    (h21 : M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0)
    (hv : M 2 0 ≠ 0 ∨ M 2 1 ≠ 0) (hn : nVec M 0 ≠ 0 ∨ nVec M 1 ≠ 0 ∨ nVec M 2 ≠ 0) :
    finrank ℂ (range M.mulVecLin) = 3 := by
  have hx0ne : x0Vec M ≠ 0 := fun h0 => hv.elim
    (fun h => h (by simpa [x0Vec] using congrFun h0 1))
    (fun h => h (neg_eq_zero.mp (by simpa [x0Vec] using congrFun h0 0)))
  have hLe3 : finrank ℂ (range M.mulVecLin) ≤ 3 := by
    have hr := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fin_fun] at hr
    have hk : 1 ≤ finrank ℂ (ker M.mulVecLin) := Nat.pos_of_ne_zero fun h0 =>
      hx0ne ((Submodule.mem_bot (R := ℂ)).mp
        (Submodule.finrank_eq_zero.mp h0 ▸ mem_ker.mpr (mulVec_x0Vec h21)))
    omega
  have hGe3 : 3 ≤ finrank ℂ (range M.mulVecLin) := by
    have hSub (r c : Fin 3 → Fin 4) (hdet : (M.submatrix r c).det ≠ 0) :
        3 ≤ finrank ℂ (range M.mulVecLin) := by
      let π : Vec4 →ₗ[ℂ] Vec3 :=
        ⟨⟨fun x i => x (r i), fun _ _ => rfl⟩, fun _ _ => rfl⟩
      have hTop : (range M.mulVecLin).map π = ⊤ := eq_top_iff.mpr fun w _ => by
        obtain ⟨⟨N, Ninv, hNNi, _⟩, hNeq⟩ :=
          (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
        have hN : N = M.submatrix r c := hNeq; subst hN
        let u := Ninv *ᵥ w
        let x : Vec4 := ∑ j : Fin 3, u j • Pi.single (c j) 1
        refine ⟨M *ᵥ x, ⟨x, rfl⟩, funext fun i => ?_⟩
        have h1 : π (M *ᵥ x) i = (M.submatrix r c *ᵥ u) i := by
          simp only [π, LinearMap.coe_mk, AddHom.coe_mk, x, Matrix.mulVec_sum, Matrix.mulVec_smul,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one,
            Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [h1, Matrix.mulVec_mulVec, hNNi, Matrix.one_mulVec]
      calc 3 = finrank ℂ ((range M.mulVecLin).map π) := by
            rw [hTop, finrank_top, Module.finrank_fin_fun]
        _ ≤ finrank ℂ (range M.mulVecLin) := Submodule.finrank_map_le _ _
    obtain ⟨c0, hc0⟩ : ∃ c0 : Fin 2, M 2 c0.castSucc.castSucc ≠ 0 := by
      rcases hv with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    let c : Fin 3 → Fin 4 := ![c0.castSucc.castSucc, 2, 3]
    have hdetForm (r1 r2 : Fin 4)
        (hr1 : M r1 c0.castSucc.castSucc = 0) (hr2 : M r2 c0.castSucc.castSucc = 0) :
        (M.submatrix ![r1, r2, 2] c).det =
          M 2 c0.castSucc.castSucc * (M r1 2 * M r2 3 - M r1 3 * M r2 2) := by
      rw [Matrix.det_fin_three]; simp [c, hr1, hr2]; ring
    have hZero (i : Fin 4) (hi : i = 0 ∨ i = 1 ∨ i = 3) : M i c0.castSucc.castSucc = 0 := by
      fin_cases c0 <;> rcases hi with rfl | rfl | rfl
      · exact h21.1
      · exact h21.2.2.1
      · exact h21.2.2.2.2.1
      · exact h21.2.1
      · exact h21.2.2.2.1
      · exact h21.2.2.2.2.2
    rcases hn with h0 | h1 | h2
    · refine hSub ![1, 3, 2] c ?_
      rw [hdetForm 1 3 (hZero 1 (Or.inr (Or.inl rfl))) (hZero 3 (Or.inr (Or.inr rfl)))]
      refine mul_ne_zero hc0 fun h => h0 ?_
      simp [nVec, cross3, ahat, bhat]; linear_combination h
    · refine hSub ![0, 3, 2] c ?_
      rw [hdetForm 0 3 (hZero 0 (Or.inl rfl)) (hZero 3 (Or.inr (Or.inr rfl)))]
      refine mul_ne_zero hc0 fun h => h1 ?_
      simp [nVec, cross3, ahat, bhat]; linear_combination -h
    · refine hSub ![0, 1, 2] c ?_
      rw [hdetForm 0 1 (hZero 0 (Or.inl rfl)) (hZero 1 (Or.inr (Or.inl rfl)))]
      refine mul_ne_zero hc0 fun h => h2 ?_
      simp [nVec, cross3, ahat, bhat]; linear_combination h
  omega

private theorem v_and_n_ne_zero_of_rank_three {M : Mat4}
    (h21 : M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0)
    (hRk : finrank ℂ (range M.mulVecLin) = 3) :
    (M 2 0 ≠ 0 ∨ M 2 1 ≠ 0) ∧ (nVec M 0 ≠ 0 ∨ nVec M 1 ≠ 0 ∨ nVec M 2 ≠ 0) := by
  constructor
  · by_contra h; push Not at h
    have hLe : finrank ℂ (range M.mulVecLin) ≤ 2 := by
      have hr := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      rw [Module.finrank_fin_fun] at hr
      let e0 : Fin 4 → ℂ := Pi.single 0 1; let e1 : Fin 4 → ℂ := Pi.single 1 1
      let U : Submodule ℂ (Fin 4 → ℂ) := Submodule.span ℂ (Set.range ![e0, e1])
      have hUle : U ≤ ker M.mulVecLin := Submodule.span_le.mpr <| by
        rintro _ ⟨k, rfl⟩
        refine mem_ker.mpr (funext fun i => ?_)
        fin_cases k
        · fin_cases i <;> simp [e0, h.1, h21.1, h21.2.2.1, h21.2.2.2.2.1]
        · fin_cases i <;> simp [e1, h.2, h21.2.1, h21.2.2.2.1, h21.2.2.2.2.2]
      have hUdim : finrank ℂ U = 2 := by
        have hli : LinearIndependent ℂ ![e0, e1] := by
          rw [Fintype.linearIndependent_iff]; intro c hc i
          have h0 := congrFun hc 0; have h1 := congrFun hc 1
          simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            e0, e1, Pi.zero_apply] at h0 h1
          fin_cases i
          · simpa using h0
          · simpa using h1
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have := finrank_mono hUle; omega
    omega
  · by_contra h; push Not at h
    have hDep : ∃ c d : ℂ, (c ≠ 0 ∨ d ≠ 0) ∧ c • ahat M + d • bhat M = 0 := by
      by_cases ha : ahat M = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha]⟩
      · obtain ⟨k, hk⟩ : ∃ k : Fin 3, ahat M k ≠ 0 := by
          by_contra h0; push Not at h0; exact ha (funext h0)
        refine ⟨bhat M k, -ahat M k, Or.inr (neg_ne_zero.mpr hk), funext fun i => ?_⟩
        have hn0 : ahat M 1 * bhat M 2 - ahat M 2 * bhat M 1 = 0 := h.1
        have hn1 : ahat M 2 * bhat M 0 - ahat M 0 * bhat M 2 = 0 := h.2.1
        have hn2 : ahat M 0 * bhat M 1 - ahat M 1 * bhat M 0 = 0 := h.2.2
        fin_cases k <;> fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, neg_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.zero_apply] <;>
          first | linear_combination | linear_combination hn0 | linear_combination -hn0 |
            linear_combination hn1 | linear_combination -hn1 |
            linear_combination hn2 | linear_combination -hn2
    obtain ⟨c, d, hcd, hLin⟩ := hDep
    have hLe2 : finrank ℂ (range M.mulVecLin) ≤ 2 := by
      have h0 : M 0 2 * c + M 0 3 * d = 0 := by
        have := congrFun hLin 0; simp [ahat, bhat] at this; linear_combination this
      have h1 : M 1 2 * c + M 1 3 * d = 0 := by
        have := congrFun hLin 1; simp [ahat, bhat] at this; linear_combination this
      have h3 : M 3 2 * c + M 3 3 * d = 0 := by
        have := congrFun hLin 2; simp [ahat, bhat] at this; linear_combination this
      let va : Vec4 := ![M 0 2, M 1 2, 0, M 3 2]
      let vb : Vec4 := ![M 0 3, M 1 3, 0, M 3 3]
      let e2 : Vec4 := Pi.single 2 1
      have hsub : range M.mulVecLin ≤ Submodule.span ℂ {va, vb, e2} := by
        rintro _ ⟨x, rfl⟩
        have hEq : M *ᵥ x = x 2 • va + x 3 • vb + (M *ᵥ x) 2 • e2 := funext fun i => by
          fin_cases i
          · simp [va, vb, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h21.1, h21.2.1]; ring
          · simp [va, vb, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h21.2.2.1,
              h21.2.2.2.1]; ring
          · simp [va, vb, e2]
          · simp [va, vb, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h21.2.2.2.2.1,
              h21.2.2.2.2.2]; ring
        change M *ᵥ x ∈ Submodule.span ℂ {va, vb, e2}
        rw [hEq]
        exact Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      by_cases hc : c ≠ 0
      · have hSpanLe : Submodule.span ℂ {va, vb, e2} ≤ Submodule.span ℂ (Set.range ![vb, e2]) := by
          refine Submodule.span_le.mpr ?_
          rintro v (rfl | rfl | rfl)
          · have hv : va = (-d / c) • vb := funext fun i => by
              fin_cases i
              · change M 0 2 = (-d / c) * M 0 3; field_simp [hc]; linear_combination h0
              · change M 1 2 = (-d / c) * M 1 3; field_simp [hc]; linear_combination h1
              · simp [va, vb]
              · change M 3 2 = (-d / c) * M 3 3; field_simp [hc]; linear_combination h3
            rw [hv]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
          · exact Submodule.subset_span ⟨0, rfl⟩
          · exact Submodule.subset_span ⟨1, rfl⟩
        exact (finrank_mono (hsub.trans hSpanLe)).trans
          ((finrank_span_le_card _).trans (by
            simpa using Fintype.card_range_le (f := ![vb, e2])))
      · push Not at hc
        have hd : d ≠ 0 := hcd.resolve_left (not_not.mpr hc)
        have hSpanLe : Submodule.span ℂ {va, vb, e2} ≤ Submodule.span ℂ (Set.range ![va, e2]) := by
          refine Submodule.span_le.mpr ?_
          rintro v (rfl | rfl | rfl)
          · exact Submodule.subset_span ⟨0, rfl⟩
          · have hv : vb = 0 := funext fun i => by
              fin_cases i
              · change M 0 3 = 0
                exact (mul_eq_zero.mp (by simpa [hc] using h0)).resolve_right hd
              · change M 1 3 = 0
                exact (mul_eq_zero.mp (by simpa [hc] using h1)).resolve_right hd
              · rfl
              · change M 3 3 = 0
                exact (mul_eq_zero.mp (by simpa [hc] using h3)).resolve_right hd
            rw [hv]; exact Submodule.zero_mem _
          · exact Submodule.subset_span ⟨1, rfl⟩
        exact (finrank_mono (hsub.trans hSpanLe)).trans
          ((finrank_span_le_card _).trans (by
            simpa using Fintype.card_range_le (f := ![va, e2])))
    omega

/-- Exact rank-3 characterization for a normalized `(2, 1)`-compressed matrix in `M_4(ℂ)`:
`M` has rank `3` iff its `(2, 0)/(2, 1)` entries are not both zero and the columns
`![M 0 2, M 1 2, M 3 2]` and `![M 0 3, M 1 3, M 3 3]` have nonzero cross product. -/
theorem rank_three_iff_of_compressed_two_one_std {M : Matrix (Fin 4) (Fin 4) ℂ}
    (h21 : M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0) :
    finrank ℂ (range M.mulVecLin) = 3 ↔
      (M 2 0 ≠ 0 ∨ M 2 1 ≠ 0) ∧
        (M 1 2 * M 3 3 - M 3 2 * M 1 3 ≠ 0 ∨
          M 3 2 * M 0 3 - M 0 2 * M 3 3 ≠ 0 ∨
          M 0 2 * M 1 3 - M 1 2 * M 0 3 ≠ 0) :=
  ⟨v_and_n_ne_zero_of_rank_three h21, fun ⟨hv, hn⟩ =>
    rank_three_of_v_ne_zero_of_n_ne_zero h21 hv hn⟩

private theorem rank_three_mul_of_pairing_ne_zero {A X : Mat4}
    (hA21 : A 0 0 = 0 ∧ A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 1 1 = 0 ∧ A 3 0 = 0 ∧ A 3 1 = 0)
    (hX21 : X 0 0 = 0 ∧ X 0 1 = 0 ∧ X 1 0 = 0 ∧ X 1 1 = 0 ∧ X 3 0 = 0 ∧ X 3 1 = 0)
    (hAv : A 2 0 ≠ 0 ∨ A 2 1 ≠ 0) (hAn : nVec A 0 ≠ 0 ∨ nVec A 1 ≠ 0 ∨ nVec A 2 ≠ 0)
    (hXv : X 2 0 ≠ 0 ∨ X 2 1 ≠ 0) (hXn : nVec X 0 ≠ 0 ∨ nVec X 1 ≠ 0 ∨ nVec X 2 ≠ 0)
    (hPair : y0Vec X ⬝ᵥ x0Vec A ≠ 0) :
    finrank ℂ (range (A * X).mulVecLin) = 3 := by
  have hArk := rank_three_of_v_ne_zero_of_n_ne_zero hA21 hAv hAn
  have hXrk := rank_three_of_v_ne_zero_of_n_ne_zero hX21 hXv hXn
  have hxAne : x0Vec A ≠ 0 := fun h0 => hPair (by rw [h0, dotProduct_zero])
  have hKerA : ker A.mulVecLin = Submodule.span ℂ {x0Vec A} :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_ker.mpr (mulVec_x0Vec hA21))))
      (by
        have hr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
        rw [hArk, Module.finrank_fin_fun] at hr
        rw [finrank_span_singleton hxAne]; omega)).symm
  have hNotMem : x0Vec A ∉ range X.mulVecLin := by
    rintro ⟨v, hv⟩
    change X *ᵥ v = x0Vec A at hv
    apply hPair
    rw [← hv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      transpose_mulVec_y0Vec hX21, zero_dotProduct]
  have hDisj : ker A.mulVecLin ⊓ range X.mulVecLin = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun v ⟨h1, h2⟩ => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hKerA ▸ h1)
      by_cases hc : c = 0
      · simp [hc]
      · exfalso; exact hNotMem (by simpa [hc] using (range X.mulVecLin).smul_mem c⁻¹ h2)
  have hEqRange : range (A * X).mulVecLin = (range X.mulVecLin).map A.mulVecLin := by
    ext v; simp [LinearMap.mem_range, Matrix.mulVec_mulVec]
  rw [hEqRange]
  have hr := LinearMap.finrank_range_add_finrank_ker (A.mulVecLin.comp (range X.mulVecLin).subtype)
  have hR : range (A.mulVecLin.comp (range X.mulVecLin).subtype) =
      (range X.mulVecLin).map A.mulVecLin := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hK : finrank ℂ (ker (A.mulVecLin.comp (range X.mulVecLin).subtype)) = 0 := by
    refine Submodule.finrank_eq_zero.mpr ((Submodule.eq_bot_iff _).mpr fun v hv => Subtype.ext ?_)
    have hmem : v.1 ∈ ker A.mulVecLin ⊓ range X.mulVecLin := ⟨mem_ker.mp hv, v.2⟩
    exact (Submodule.mem_bot (R := ℂ)).mp (hDisj ▸ hmem)
  rw [hR, hK, add_zero, hXrk] at hr; exact hr

private noncomputable def linPoly (a b : ℂ) : Polynomial ℂ :=
  Polynomial.C a + Polynomial.X * Polynomial.C b

private lemma linPoly_eval (a b t : ℂ) : (linPoly a b).eval t = a + t * b := by
  simp [linPoly]; ring

private noncomputable def nVecPoly (A B : Mat4) (k : Fin 3) : Polynomial ℂ :=
  match k with
  | 0 => linPoly (A 1 2) (B 1 2) * linPoly (A 3 3) (B 3 3) -
      linPoly (A 3 2) (B 3 2) * linPoly (A 1 3) (B 1 3)
  | 1 => linPoly (A 3 2) (B 3 2) * linPoly (A 0 3) (B 0 3) -
      linPoly (A 0 2) (B 0 2) * linPoly (A 3 3) (B 3 3)
  | 2 => linPoly (A 0 2) (B 0 2) * linPoly (A 1 3) (B 1 3) -
      linPoly (A 1 2) (B 1 2) * linPoly (A 0 3) (B 0 3)

private lemma nVecPoly_eval (A B : Mat4) (k : Fin 3) (t : ℂ) :
    (nVecPoly A B k).eval t = nVec (A + t • B) k := by
  fin_cases k <;> simp [nVecPoly, linPoly, nVec, cross3, ahat, bhat] <;> ring

private lemma nVecPoly_ne_zero_of_left {A B : Mat4} {k : Fin 3} (h : nVec A k ≠ 0) :
    nVecPoly A B k ≠ 0 := fun h0 => h <| by
  have he := congrArg (Polynomial.eval 0) h0
  simpa [nVecPoly_eval] using he

private lemma nVecPoly_ne_zero_of_right {A B : Mat4} {k : Fin 3} (h : nVec B k ≠ 0) :
    nVecPoly A B k ≠ 0 := fun h0 => h <| by
  have he := congrArg (fun p : Polynomial ℂ => p.coeff 2) h0
  fin_cases k <;>
    (simp [nVecPoly, linPoly, nVec, cross3, ahat, bhat, Polynomial.coeff_sub, Polynomial.coeff_mul,
       Finset.Nat.sum_antidiagonal_succ, Polynomial.coeff_C, Polynomial.coeff_X] at he ⊢;
     linear_combination he)

/-- **Part I.2a (`S * S` invertibility when `dim â(S) ≥ 2`)**: for every normalized
`(2, 1)`-compressed subspace `S ≤ M_4(ℂ)` with `v(S) = ℂ²`, `f(S) = ℂ`, trivial common left
kernel, a rank-3 matrix, and `dim â(S) ≥ 2` (witnessed by `M ∈ S` with `f(M) = 0` and `a(M) ≠ 0`),
`S * S` contains an invertible matrix. -/
theorem exists_isUnit_mem_sq_of_compressed_dim_ahat_ge_two_std
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (h21 : ∀ M ∈ S, M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0)
    (hv : ∀ w : Fin 2 → ℂ, ∃ M ∈ S, M 2 0 = w 0 ∧ M 2 1 = w 1)
    (hf : ∃ M ∈ S, M 3 2 = 1)
    (hNoL : ∀ y : Fin 4 → ℂ, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0)
    (hRk3 : ∃ M ∈ S, finrank ℂ (range M.mulVecLin) = 3)
    (hAhat : ∃ M ∈ S, M 3 2 = 0 ∧ (M 0 2 ≠ 0 ∨ M 1 2 ≠ 0)) :
    ∃ G ∈ (S * S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)), IsUnit G := by
  obtain ⟨Mf, hMfS, hMf1⟩ := hf
  obtain ⟨Ma, hMaS, hMaf, hMaa⟩ := hAhat
  obtain ⟨Ms, hMsS, hMsRk⟩ := hRk3
  obtain ⟨hMsv, hMsn⟩ := v_and_n_ne_zero_of_rank_three (h21 Ms hMsS) hMsRk
  -- Step 1: Find `X ∈ S` with `v(X) ≠ 0` and `(n₀(X), n₁(X)) ≠ (0, 0)`.
  obtain ⟨X, hXS, hXv, hXn01⟩ :
      ∃ X ∈ S, (X 2 0 ≠ 0 ∨ X 2 1 ≠ 0) ∧ (nVec X 0 ≠ 0 ∨ nVec X 1 ≠ 0) := by
    by_cases h01 : nVec Ms 0 ≠ 0 ∨ nVec Ms 1 ≠ 0
    · exact ⟨Ms, hMsS, hMsv, h01⟩
    · push Not at h01
      have hMsn2 : nVec Ms 2 ≠ 0 :=
        (hMsn.resolve_left (not_not.mpr h01.1)).resolve_left (not_not.mpr h01.2)
      obtain ⟨j0, hj0⟩ : ∃ j : Fin 2, Ms 2 j.castSucc.castSucc ≠ 0 := by
        rcases hMsv with h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
      let pv := linPoly (Ms 2 j0.castSucc.castSucc) (Mf 2 j0.castSucc.castSucc)
      let pf := linPoly (Ms 3 2) (Mf 3 2)
      let pn2 := nVecPoly Ms Mf 2
      have hpv : pv ≠ 0 := fun h0 => hj0 (by
        simpa [pv, linPoly_eval] using congrArg (Polynomial.eval 0) h0)
      have hpf : pf ≠ 0 := fun h0 => by
        have h1 := congrArg (fun p : Polynomial ℂ => p.coeff 1) h0
        simp [pf, linPoly, hMf1] at h1
      have hpn2 : pn2 ≠ 0 := nVecPoly_ne_zero_of_left hMsn2
      obtain ⟨t, ht⟩ := exists_forall_eval_ne_zero Finset.univ ![pv, pf, pn2]
        (fun i _ => by fin_cases i <;> [exact hpv; exact hpf; exact hpn2])
      let Xt : Mat4 := Ms + t • Mf
      have hXtS : Xt ∈ S := S.add_mem hMsS (S.smul_mem t hMfS)
      have hXtv : Xt 2 0 ≠ 0 ∨ Xt 2 1 ≠ 0 := by
        have hne : pv.eval t ≠ 0 := ht 0 (Finset.mem_univ 0)
        fin_cases j0
        · exact Or.inl (by simpa [Xt, pv, linPoly_eval] using hne)
        · exact Or.inr (by simpa [Xt, pv, linPoly_eval] using hne)
      have hXtf : Xt 3 2 ≠ 0 := by simpa [Xt, pf, linPoly_eval] using ht 1 (Finset.mem_univ 1)
      have hXtn2 : nVec Xt 2 ≠ 0 := by
        simpa [Xt, pn2, nVecPoly_eval] using ht 2 (Finset.mem_univ 2)
      refine ⟨Xt, hXtS, hXtv, ?_⟩
      by_contra hn; push Not at hn
      apply mul_ne_zero hXtf hXtn2
      have h0 : Xt 1 2 * Xt 3 3 - Xt 3 2 * Xt 1 3 = 0 := hn.1
      have h1 : Xt 3 2 * Xt 0 3 - Xt 0 2 * Xt 3 3 = 0 := hn.2
      simp only [nVec, cross3, ahat, bhat, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination -Xt 0 2 * h0 - Xt 1 2 * h1
  have hXn : nVec X 0 ≠ 0 ∨ nVec X 1 ≠ 0 ∨ nVec X 2 ≠ 0 :=
    hXn01.elim Or.inl (fun h => Or.inr (Or.inl h))
  -- Step 2: Construct `A0 ∈ S` with `v(A0) ≠ 0`, `n(A0) ≠ 0`, `y0Vec X ⬝ᵥ x0Vec A0 ≠ 0`, and
  -- `Y ∈ S` with `Y *ᵥ x0Vec X = e₂`.
  obtain ⟨Aaux, hAauxS, hAauxP⟩ : ∃ A ∈ S, y0Vec X ⬝ᵥ x0Vec A ≠ 0 := by
    rcases hXn01 with h0 | h1
    · obtain ⟨A, hAS, hA0, hA1⟩ := hv ![0, 1]
      exact ⟨A, hAS, by simp [y0Vec, x0Vec, dotProduct, Fin.sum_univ_four, hA0, hA1, h0]⟩
    · obtain ⟨A, hAS, hA0, hA1⟩ := hv ![1, 0]
      exact ⟨A, hAS, by simp [y0Vec, x0Vec, dotProduct, Fin.sum_univ_four, hA0, hA1, h1]⟩
  obtain ⟨jX, hjX⟩ : ∃ j : Fin 2, X 2 j.castSucc.castSucc ≠ 0 := by
    rcases hXv with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  obtain ⟨kX, hkX⟩ : ∃ k : Fin 3, nVec X k ≠ 0 := by
    rcases hXn with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  let pV0 := linPoly (X 2 jX.castSucc.castSucc) (Aaux 2 jX.castSucc.castSucc)
  let pN0 := nVecPoly X Aaux kX
  let pP0 := linPoly (y0Vec X ⬝ᵥ x0Vec X) (y0Vec X ⬝ᵥ x0Vec Aaux)
  have hpV0 : pV0 ≠ 0 := fun h0 => hjX (by
    simpa [pV0, linPoly_eval] using congrArg (Polynomial.eval 0) h0)
  have hpN0 : pN0 ≠ 0 := nVecPoly_ne_zero_of_left hkX
  have hpP0 : pP0 ≠ 0 := fun h0 => hAauxP (by
    simpa [pP0, linPoly] using congrArg (fun p : Polynomial ℂ => p.coeff 1) h0)
  obtain ⟨t0, ht0⟩ := exists_forall_eval_ne_zero Finset.univ ![pV0, pN0, pP0]
    (fun i _ => by fin_cases i <;> [exact hpV0; exact hpN0; exact hpP0])
  let A0 : Mat4 := X + t0 • Aaux
  have hA0S : A0 ∈ S := S.add_mem hXS (S.smul_mem t0 hAauxS)
  have hA0v : A0 2 jX.castSucc.castSucc ≠ 0 := by
    simpa [A0, pV0, linPoly_eval] using ht0 0 (Finset.mem_univ 0)
  have hA0n : nVec A0 kX ≠ 0 := by
    simpa [A0, pN0, nVecPoly_eval] using ht0 1 (Finset.mem_univ 1)
  have hA0P : y0Vec X ⬝ᵥ x0Vec A0 ≠ 0 := by
    have hEq : y0Vec X ⬝ᵥ x0Vec A0 = y0Vec X ⬝ᵥ x0Vec X + t0 * (y0Vec X ⬝ᵥ x0Vec Aaux) := by
      simp [A0, y0Vec, x0Vec, dotProduct, Fin.sum_univ_four]; ring
    rw [hEq]; simpa [pP0, linPoly_eval] using ht0 2 (Finset.mem_univ 2)
  obtain ⟨Y, hYS, hYx⟩ : ∃ Y ∈ S, Y *ᵥ x0Vec X = Pi.single 2 (1 : ℂ) := by
    obtain ⟨Y, hYS, hYdot⟩ : ∃ Y ∈ S, Y 2 0 * (-X 2 1) + Y 2 1 * X 2 0 = 1 := by
      rcases hXv with h0 | h1
      · obtain ⟨Y, hYS, hY0, hY1⟩ := hv ![0, (X 2 0)⁻¹]
        exact ⟨Y, hYS, by simp [hY0, hY1, inv_mul_cancel₀ h0]⟩
      · obtain ⟨Y, hYS, hY0, hY1⟩ := hv ![-(X 2 1)⁻¹, 0]
        exact ⟨Y, hYS, by simp [hY0, hY1, inv_mul_cancel₀ h1]⟩
    refine ⟨Y, hYS, funext fun i => ?_⟩
    have hY := h21 Y hYS
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, x0Vec, hY.1, hY.2.1]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, x0Vec, hY.2.2.1, hY.2.2.2.1]
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, x0Vec] using hYdot
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, x0Vec, hY.2.2.2.2.1, hY.2.2.2.2.2]
  -- Step 3: Suppose `S * S` has no unit; then `nVec A ⬝ᵥ ahat B = 0` for all `A, B ∈ S`.
  by_contra hNoUnit; push Not at hNoUnit
  have hOrthOpen (A B : Mat4) (hAS : A ∈ S) (hBS : B ∈ S)
      (hAv : A 2 0 ≠ 0 ∨ A 2 1 ≠ 0) (hAn : nVec A 0 ≠ 0 ∨ nVec A 1 ≠ 0 ∨ nVec A 2 ≠ 0)
      (hAP : y0Vec X ⬝ᵥ x0Vec A ≠ 0) : nVec A ⬝ᵥ ahat B = 0 := by
    by_contra hne
    have hAXrk := rank_three_mul_of_pairing_ne_zero (h21 A hAS) (h21 X hXS) hAv hAn hXv hXn hAP
    have hPair : y0Vec A ⬝ᵥ ((B * Y) *ᵥ x0Vec X) ≠ 0 := by
      rw [← Matrix.mulVec_mulVec, hYx, Matrix.mulVec_single_one]
      have hEq : y0Vec A ⬝ᵥ B.col 2 = nVec A ⬝ᵥ ahat B := by
        simp [y0Vec, ahat, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
      rwa [hEq]
    obtain ⟨G, hGsq, hGu⟩ := exists_isUnit_mem_sq_of_rank_three_mul S hAS hXS hBS hYS hAXrk
      (by rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, transpose_mulVec_y0Vec (h21 A hAS),
        Matrix.mulVec_zero])
      (by rw [← Matrix.mulVec_mulVec, mulVec_x0Vec (h21 X hXS), Matrix.mulVec_zero])
      hPair
    exact hNoUnit G hGsq hGu
  have hOrthAll (A B : Mat4) (hAS : A ∈ S) (hBS : B ∈ S) : nVec A ⬝ᵥ ahat B = 0 := by
    let pV := linPoly (A 2 jX.castSucc.castSucc) (A0 2 jX.castSucc.castSucc)
    let pN := nVecPoly A A0 kX
    let pP := linPoly (y0Vec X ⬝ᵥ x0Vec A) (y0Vec X ⬝ᵥ x0Vec A0)
    let q : Polynomial ℂ := nVecPoly A A0 0 * Polynomial.C (B 0 2) +
      nVecPoly A A0 1 * Polynomial.C (B 1 2) + nVecPoly A A0 2 * Polynomial.C (B 3 2)
    have hpV : pV ≠ 0 := fun h0 => hA0v (by
      simpa [pV, linPoly] using congrArg (fun p : Polynomial ℂ => p.coeff 1) h0)
    have hpN : pN ≠ 0 := nVecPoly_ne_zero_of_right hA0n
    have hpP : pP ≠ 0 := fun h0 => hA0P (by
      simpa [pP, linPoly] using congrArg (fun p : Polynomial ℂ => p.coeff 1) h0)
    have hq0 : q = 0 := eq_zero_of_forall_eval_ne_zero Finset.univ ![pV, pN, pP]
      (fun i _ => by fin_cases i <;> [exact hpV; exact hpN; exact hpP]) q
      fun t ht => by
        have hv' : (A + t • A0) 2 0 ≠ 0 ∨ (A + t • A0) 2 1 ≠ 0 := by
          have h := ht 0 (Finset.mem_univ 0)
          fin_cases jX
          · exact Or.inl (by simpa [pV, linPoly_eval] using h)
          · exact Or.inr (by simpa [pV, linPoly_eval] using h)
        have hn' :
            nVec (A + t • A0) 0 ≠ 0 ∨ nVec (A + t • A0) 1 ≠ 0 ∨ nVec (A + t • A0) 2 ≠ 0 := by
          have h : nVec (A + t • A0) kX ≠ 0 := by
            simpa [pN, nVecPoly_eval] using ht 1 (Finset.mem_univ 1)
          fin_cases kX
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        have hP' : y0Vec X ⬝ᵥ x0Vec (A + t • A0) ≠ 0 := by
          have hEq : y0Vec X ⬝ᵥ x0Vec (A + t • A0) =
              y0Vec X ⬝ᵥ x0Vec A + t * (y0Vec X ⬝ᵥ x0Vec A0) := by
            simp [y0Vec, x0Vec, dotProduct, Fin.sum_univ_four]; ring
          rw [hEq]; simpa [pP, linPoly_eval] using ht 2 (Finset.mem_univ 2)
        have hOrt :=
          hOrthOpen (A + t • A0) B (S.add_mem hAS (S.smul_mem t hA0S)) hBS hv' hn' hP'
        simpa [q, nVecPoly_eval, dotProduct, Fin.sum_univ_three, ahat] using hOrt
    have h0 := congrArg (Polynomial.eval 0) hq0
    simpa [q, nVecPoly_eval, dotProduct, Fin.sum_univ_three, ahat] using h0
  -- Step 4: `w0 = ahat Mf × ahat Ma ≠ 0` is orthogonal to `ahat(S)` and `bhat(S)`.
  let w0 : Vec3 := cross3 (ahat Mf) (ahat Ma)
  obtain ⟨kw, hkw⟩ : ∃ k : Fin 3, w0 k ≠ 0 := by
    rcases hMaa with h0 | h1
    · exact ⟨1, by simp [w0, cross3, ahat, hMf1, hMaf, h0]⟩
    · exact ⟨0, by simp [w0, cross3, ahat, hMf1, hMaf, h1]⟩
  have hPar (A : Mat4) (hAS : A ∈ S) : nVec A = (nVec A kw / w0 kw) • w0 := by
    have h1 := hOrthAll A Mf hAS hMfS
    have h2 := hOrthAll A Ma hAS hMaS
    have hCross (a b : Fin 3) : nVec A a * w0 b = nVec A b * w0 a := by
      simp only [dotProduct, Fin.sum_univ_three] at h1 h2
      fin_cases a <;> fin_cases b <;>
        simp only [w0, cross3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] <;>
        first | linear_combination | linear_combination ahat Mf 0 * h2 - ahat Ma 0 * h1 |
          linear_combination ahat Ma 0 * h1 - ahat Mf 0 * h2 |
          linear_combination ahat Mf 1 * h2 - ahat Ma 1 * h1 |
          linear_combination ahat Ma 1 * h1 - ahat Mf 1 * h2 |
          linear_combination ahat Mf 2 * h2 - ahat Ma 2 * h1 |
          linear_combination ahat Ma 2 * h1 - ahat Mf 2 * h2
    exact funext fun i => mul_left_cancel₀ hkw (by
      change w0 kw * nVec A i = w0 kw * (nVec A kw / w0 kw * w0 i)
      rw [← mul_assoc, mul_div_cancel₀ _ hkw, mul_comm (w0 kw), hCross i kw, mul_comm])
  have hnXkw : nVec X kw ≠ 0 := fun h0 => by
    have hX0 : nVec X = 0 := by rw [hPar X hXS, h0, zero_div, zero_smul]
    exact hXn.elim (· (congrFun hX0 0)) (fun h => h.elim (· (congrFun hX0 1)) (· (congrFun hX0 2)))
  have hwA (B : Mat4) (hBS : B ∈ S) : w0 ⬝ᵥ ahat B = 0 := by
    have h := hOrthAll X B hXS hBS
    rw [hPar X hXS, smul_dotProduct] at h
    exact (smul_eq_zero.mp h).resolve_left (div_ne_zero hnXkw hkw)
  have hwB (B : Mat4) (hBS : B ∈ S) : w0 ⬝ᵥ bhat B = 0 := by
    let pN := nVecPoly B X kw
    let q : Polynomial ℂ := Polynomial.C (w0 0) * linPoly (B 0 3) (X 0 3) +
      Polynomial.C (w0 1) * linPoly (B 1 3) (X 1 3) +
      Polynomial.C (w0 2) * linPoly (B 3 3) (X 3 3)
    have hpN : pN ≠ 0 := nVecPoly_ne_zero_of_right hnXkw
    have hq0 : q = 0 := eq_zero_of_forall_eval_ne_zero Finset.univ ![pN]
      (fun i _ => by fin_cases i; exact hpN) q fun t ht => by
        have hne : nVec (B + t • X) kw ≠ 0 := by
          simpa [pN, nVecPoly_eval] using ht 0 (Finset.mem_univ 0)
        have hnb : nVec (B + t • X) ⬝ᵥ bhat (B + t • X) = 0 := by
          simp [nVec, cross3, ahat, bhat, dotProduct, Fin.sum_univ_three]; ring
        rw [hPar (B + t • X) (S.add_mem hBS (S.smul_mem t hXS)), smul_dotProduct] at hnb
        have hw : w0 ⬝ᵥ bhat (B + t • X) = 0 :=
          (smul_eq_zero.mp hnb).resolve_left (div_ne_zero hne hkw)
        simpa [q, linPoly_eval, dotProduct, Fin.sum_univ_three, bhat] using hw
    have h0 := congrArg (Polynomial.eval 0) hq0
    simpa [q, linPoly_eval, dotProduct, Fin.sum_univ_three, bhat] using h0
  let y : Vec4 := ![w0 0, w0 1, 0, w0 2]
  have hy0 : y = 0 := hNoL y fun B hBS => funext fun i => by
    have hB := h21 B hBS
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, y, hB.1, hB.2.2.1, hB.2.2.2.2.1]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, y, hB.2.1, hB.2.2.2.1, hB.2.2.2.2.2]
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, y, ahat, mul_comm]
        using hwA B hBS
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, y, bhat, mul_comm]
        using hwB B hBS
  exact hkw <| by
    fin_cases kw
    · simpa [y] using congrFun hy0 0
    · simpa [y] using congrFun hy0 1
    · simpa [y] using congrFun hy0 3

private theorem det_offdiag_two_two (Z : Mat4)
    (htl : Z 0 0 = 0 ∧ Z 0 1 = 0 ∧ Z 1 0 = 0 ∧ Z 1 1 = 0) :
    Z.det = (Z 0 2 * Z 1 3 - Z 0 3 * Z 1 2) * (Z 2 0 * Z 3 1 - Z 2 1 * Z 3 0) := by
  rw [det_fin_four_row3]
  simp only [htl.1, htl.2.1, htl.2.2.1, htl.2.2.2]; ring

/-- **Part I.2b (`S * S` invertibility when `a ≡ 0`, `dim range(c, f) = 2`,
`dim range(f, g) = 2`)**: every normalized `(2, 1)`-compressed subspace `S ≤ M_4(ℂ)` with
`a ≡ 0`, `b(S) = v(S) = ℂ²`, `f(S) = ℂ`, and nonzero `c` and `g` on `ker f` contains an
invertible matrix in `S * S`. -/
theorem exists_isUnit_mem_sq_of_compressed_cf_fg_two_std
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hForm : ∀ M ∈ S, M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧
      M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0)
    (hb : ∀ w : Fin 2 → ℂ, ∃ M ∈ S, M 0 3 = w 0 ∧ M 1 3 = w 1)
    (hv : ∀ w : Fin 2 → ℂ, ∃ M ∈ S, M 2 0 = w 0 ∧ M 2 1 = w 1)
    (hf : ∃ M ∈ S, M 3 2 = 1)
    (hc : ∃ M ∈ S, M 3 2 = 0 ∧ M 2 2 ≠ 0)
    (hg : ∃ M ∈ S, M 3 2 = 0 ∧ M 3 3 ≠ 0) :
    ∃ G ∈ (S * S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)), IsUnit G := by
  obtain ⟨Mf1, hMf1S, hMf1f⟩ := hf
  obtain ⟨Mc', hMc'S, hMc'f, hMc'c⟩ := hc
  obtain ⟨Mg', hMg'S, hMg'f, hMg'g⟩ := hg
  let Mg : Mat4 := (Mg' 3 3)⁻¹ • Mg'
  have hMgS : Mg ∈ S := S.smul_mem _ hMg'S
  have hMgf : Mg 3 2 = 0 := by simp [Mg, hMg'f]
  have hMgg : Mg 3 3 = 1 := by simp [Mg, inv_mul_cancel₀ hMg'g]
  let Mf0 : Mat4 := Mf1 - Mf1 3 3 • Mg
  have hMf0S : Mf0 ∈ S := S.sub_mem hMf1S (S.smul_mem _ hMgS)
  have hMf0f : Mf0 3 2 = 1 := by simp [Mf0, hMf1f, hMgf]
  have hMf0g : Mf0 3 3 = 0 := by simp [Mf0, hMgg]
  let Mc : Mat4 := (Mc' 2 2)⁻¹ • Mc'
  have hMcS : Mc ∈ S := S.smul_mem _ hMc'S
  have hMcf : Mc 3 2 = 0 := by simp [Mc, hMc'f]
  have hMcc : Mc 2 2 = 1 := by simp [Mc, inv_mul_cancel₀ hMc'c]
  let Mfc : Mat4 := Mf1 - Mf1 2 2 • Mc
  have hMfcS : Mfc ∈ S := S.sub_mem hMf1S (S.smul_mem _ hMcS)
  have hMfcf : Mfc 3 2 = 1 := by simp [Mfc, hMf1f, hMcf]
  have hMfcc : Mfc 2 2 = 0 := by simp [Mfc, hMcc]
  obtain ⟨B0, hB0S, hB00, hB01⟩ := hb ![1, 0]
  obtain ⟨B1, hB1S, hB10, hB11⟩ := hb ![0, 1]
  obtain ⟨V0, hV0S, hV00, hV01⟩ := hv ![1, 0]
  obtain ⟨V1, hV1S, hV10, hV11⟩ := hv ![0, 1]
  have hProd (M N : Mat4) (hM : M ∈ S) (hN : N ∈ S) :
      (M * N) 0 0 = 0 ∧ (M * N) 0 1 = 0 ∧ (M * N) 1 0 = 0 ∧ (M * N) 1 1 = 0 ∧
      (M * N) 0 2 = M 0 3 * N 3 2 ∧ (M * N) 0 3 = M 0 3 * N 3 3 ∧
      (M * N) 1 2 = M 1 3 * N 3 2 ∧ (M * N) 1 3 = M 1 3 * N 3 3 ∧
      (M * N) 2 0 = M 2 2 * N 2 0 ∧ (M * N) 2 1 = M 2 2 * N 2 1 ∧
      (M * N) 3 0 = M 3 2 * N 2 0 ∧ (M * N) 3 1 = M 3 2 * N 2 1 := by
    obtain ⟨m00, m01, m02, m10, m11, m12, m30, m31⟩ := hForm M hM
    obtain ⟨n00, n01, _, n10, n11, _, n30, n31⟩ := hForm N hN
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_four];
       simp [m00, m01, m02, m10, m11, m12, m30, m31, n00, n01, n10, n11, n30, n31])
  let Y1 : Mat4 := B0 * Mf0 + B1 * Mg
  let Y2 : Mat4 := Mc * V0 + Mfc * V1
  have hY1S : Y1 ∈ S * S := (S * S).add_mem (mul_mem_mul hB0S hMf0S) (mul_mem_mul hB1S hMgS)
  have hY2S : Y2 ∈ S * S := (S * S).add_mem (mul_mem_mul hMcS hV0S) (mul_mem_mul hMfcS hV1S)
  have p1 := hProd B0 Mf0 hB0S hMf0S; have p2 := hProd B1 Mg hB1S hMgS
  have p3 := hProd Mc V0 hMcS hV0S; have p4 := hProd Mfc V1 hMfcS hV1S
  have hY1tl : Y1 0 0 = 0 ∧ Y1 0 1 = 0 ∧ Y1 1 0 = 0 ∧ Y1 1 1 = 0 := by
    simp [Y1, p1.1, p1.2.1, p1.2.2.1, p1.2.2.2.1, p2.1, p2.2.1, p2.2.2.1, p2.2.2.2.1]
  have hY2tl : Y2 0 0 = 0 ∧ Y2 0 1 = 0 ∧ Y2 1 0 = 0 ∧ Y2 1 1 = 0 := by
    simp [Y2, p3.1, p3.2.1, p3.2.2.1, p3.2.2.2.1, p4.1, p4.2.1, p4.2.2.1, p4.2.2.2.1]
  have hY1B : Y1 0 2 * Y1 1 3 - Y1 0 3 * Y1 1 2 = 1 := by
    simp [Y1, p1.2.2.2.2.1, p1.2.2.2.2.2.1, p1.2.2.2.2.2.2.1, p1.2.2.2.2.2.2.2.1,
      p2.2.2.2.2.1, p2.2.2.2.2.2.1, p2.2.2.2.2.2.2.1, p2.2.2.2.2.2.2.2.1,
      hB00, hB01, hB10, hB11, hMf0f, hMf0g, hMgf, hMgg]
  have hY2C : Y2 2 0 * Y2 3 1 - Y2 2 1 * Y2 3 0 = 1 := by
    simp [Y2, p3.2.2.2.2.2.2.2.2.1, p3.2.2.2.2.2.2.2.2.2.1, p3.2.2.2.2.2.2.2.2.2.2.1,
      p3.2.2.2.2.2.2.2.2.2.2.2, p4.2.2.2.2.2.2.2.2.1, p4.2.2.2.2.2.2.2.2.2.1,
      p4.2.2.2.2.2.2.2.2.2.2.1, p4.2.2.2.2.2.2.2.2.2.2.2,
      hMcc, hMcf, hMfcc, hMfcf, hV00, hV01, hV10, hV11]
  let pB : Polynomial ℂ := linPoly (Y1 0 2) (Y2 0 2) * linPoly (Y1 1 3) (Y2 1 3) -
    linPoly (Y1 0 3) (Y2 0 3) * linPoly (Y1 1 2) (Y2 1 2)
  let pC : Polynomial ℂ := linPoly (Y1 2 0) (Y2 2 0) * linPoly (Y1 3 1) (Y2 3 1) -
    linPoly (Y1 2 1) (Y2 2 1) * linPoly (Y1 3 0) (Y2 3 0)
  have hpB : pB ≠ 0 := fun h0 => by
    have h := congrArg (Polynomial.eval 0) h0; simp [pB, linPoly, hY1B] at h
  have hpC : pC ≠ 0 := fun h0 => by
    have h := congrArg (fun f : Polynomial ℂ => f.coeff 2) h0
    have h2 : pC.coeff 2 = Y2 2 0 * Y2 3 1 - Y2 2 1 * Y2 3 0 := by
      simp [pC, linPoly, Polynomial.coeff_sub, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_succ, Polynomial.coeff_C, Polynomial.coeff_X]
    rw [h2, hY2C, Polynomial.coeff_zero] at h; exact one_ne_zero h
  obtain ⟨t, ht⟩ := exists_forall_eval_ne_zero Finset.univ ![pB, pC]
    (fun i _ => by fin_cases i <;> [exact hpB; exact hpC])
  refine ⟨Y1 + t • Y2, (S * S).add_mem hY1S ((S * S).smul_mem t hY2S),
    (Matrix.isUnit_iff_isUnit_det _).mpr <| isUnit_iff_ne_zero.mpr fun hdet => ?_⟩
  rw [det_offdiag_two_two _ (by
    simp [hY1tl.1, hY1tl.2.1, hY1tl.2.2.1, hY1tl.2.2.2,
      hY2tl.1, hY2tl.2.1, hY2tl.2.2.1, hY2tl.2.2.2])] at hdet
  have hEq : pB.eval t * pC.eval t = 0 := by
    rw [← hdet]; simp [pB, pC, linPoly]; ring
  exact (mul_eq_zero.mp hEq).elim
    (fun h => ht 0 (Finset.mem_univ 0) (by simpa using h))
    (fun h => ht 1 (Finset.mem_univ 1) (by simpa using h))

end Matrix
