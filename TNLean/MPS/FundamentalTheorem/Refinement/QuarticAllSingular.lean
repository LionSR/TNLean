/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularSurjective

/-!
# Complete classification of kernel-free all-singular subspaces of `M_4(ℂ)`

Assembles the elementary algebraic classification of all-singular complex matrix subspaces
`S ⊆ M_4(ℂ)` feeding the unconditional `D = 4` root-rank bound of
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. `Matrix.allSingular_rank_three_dim_v_eq_three_fin_four`: transpose branch (`dim range(v) = 3`).
2. `Matrix.allSingular_rank_le_two_of_no_rank_three_fin_four`: rank-`≤ 2` reduction when an
   all-singular subspace of `M_4(ℂ)` contains no rank-3 matrix.
3. `Matrix.allSingular_classification_fin_four`: every all-singular subspace `S ⊆ M_4(ℂ)` has a
   nonzero common right or left kernel, is `(3, 1)`-compressed, is `(2, 1)`-compressed (or its
   transpose is), satisfies `IsRowBorderedSkewThree` (or its transpose does), or satisfies
   `IsKoszulSubspace` (or its transpose does).

**Scope restriction (algebraic `M_4(ℂ)` classification):** Supplies the complete all-singular
classification on `M_4(ℂ)` feeding the `HasWordExpansion` analysis for `D = 4` and multi-4-block
roots; see `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open Module (finrank)
open scoped Matrix BigOperators Pointwise

namespace Matrix

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Vec4 := Fin 4 → ℂ
private abbrev Vec3 := Fin 3 → ℂ

/-- Transpose of `allSingular_rank_three_dim_u_eq_three_fin_four`: for a kernel-free all-singular
subspace `S ⊆ M_4(ℂ)` containing `diag(1, 1, 1, 0)` whose border row surjects onto `ℂ³`, `Sᵀ`
satisfies either `IsRowBorderedSkewThree` or `IsKoszulSubspace`. -/
theorem allSingular_rank_three_dim_v_eq_three_fin_four
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hE : Matrix.diagonal ![1, 1, 1, 0] ∈ S) (hDet : ∀ M ∈ S, M.det = 0)
    (hNoR : ∀ x : Fin 4 → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    (hV3 : finrank ℂ (S.map (⟨⟨fun B j => B 3 j.castSucc, fun _ _ => rfl⟩,
      fun _ _ => rfl⟩ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] (Fin 3 → ℂ))) = 3) :
    IsRowBorderedSkewThree
        (S.map (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap) ∨
      IsKoszulSubspace
        (S.map (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap) := by
  let ST := S.map (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap
  have hET : Matrix.diagonal ![1, 1, 1, 0] ∈ ST :=
    ⟨Matrix.diagonal ![1, 1, 1, 0], hE, Matrix.diagonal_transpose _⟩
  have hDetT : ∀ M ∈ ST, M.det = 0 := by rintro _ ⟨M, hM, rfl⟩; simpa using hDet M hM
  have hNoLT : ∀ y : Vec4, (∀ M ∈ ST, Mᵀ *ᵥ y = 0) → y = 0 := fun y hy =>
    hNoR y fun M hM => by simpa using hy Mᵀ ⟨M, hM, rfl⟩
  have hMapEq :
      ST.map (⟨⟨fun B i => B i.castSucc 3, fun _ _ => rfl⟩,
        fun _ _ => rfl⟩ : Mat4 →ₗ[ℂ] Vec3) =
      S.map (⟨⟨fun B j => B 3 j.castSucc, fun _ _ => rfl⟩,
        fun _ _ => rfl⟩ : Mat4 →ₗ[ℂ] Vec3) := by
    ext w; simp only [ST, Submodule.mem_map, LinearMap.coe_mk,
      LinearEquiv.coe_coe, Matrix.transposeLinearEquiv_apply]
    constructor
    · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩; exact ⟨M, hM, rfl⟩
    · rintro ⟨M, hM, rfl⟩; exact ⟨Mᵀ, ⟨M, hM, rfl⟩, rfl⟩
  exact allSingular_rank_three_dim_u_eq_three_fin_four ST hET hDetT hNoLT (hMapEq ▸ hV3)


/-- If every matrix in a subspace `S ⊆ M_4(ℂ)` is singular and none has rank `3`, then every
matrix in `S` has rank at most `2`. -/
theorem allSingular_rank_le_two_of_no_rank_three_fin_four
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hDet : ∀ M ∈ S, M.det = 0)
    (hNo3 : ∀ M ∈ S, finrank ℂ (LinearMap.range M.mulVecLin) ≠ 3) :
    ∀ M ∈ S, finrank ℂ (LinearMap.range M.mulVecLin) ≤ 2 := fun M hM => by
  have hle4 : finrank ℂ (LinearMap.range M.mulVecLin) ≤ 4 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range M.mulVecLin)
  have hne4 : finrank ℂ (LinearMap.range M.mulVecLin) ≠ 4 := fun h4 => by
    have hker : LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by
      have hr := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      rw [h4, Module.finrank_fin_fun] at hr; omega)
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hDet M hM)
    exact hv0 ((Submodule.mem_bot (R := ℂ)).mp (hker ▸ LinearMap.mem_ker.mpr hMv))
  have hne3 : finrank ℂ (LinearMap.range M.mulVecLin) ≠ 3 := hNo3 M hM
  omega

/-- Complete algebraic classification of all-singular subspaces `S ⊆ M_4(ℂ)`: every subspace of
singular `4 × 4` complex matrices either has a nonzero common right kernel, has a nonzero common
left kernel, is `(3, 1)`-compressed, is `(2, 1)`-compressed (or its transpose is), satisfies
`IsRowBorderedSkewThree` (or its transpose does), or satisfies `IsKoszulSubspace` (or its
transpose does). -/
theorem allSingular_classification_fin_four
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hDet : ∀ M ∈ S, M.det = 0) :
    (∃ x : Fin 4 → ℂ, x ≠ 0 ∧ ∀ M ∈ S, M *ᵥ x = 0) ∨
    (∃ y : Fin 4 → ℂ, y ≠ 0 ∧ ∀ M ∈ S, Mᵀ *ᵥ y = 0) ∨
    (∃ V W : Submodule ℂ (Fin 4 → ℂ), finrank ℂ V = 3 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
    (∃ V W : Submodule ℂ (Fin 4 → ℂ), finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
    (∃ V W : Submodule ℂ (Fin 4 → ℂ), finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S, ∀ v ∈ V, Mᵀ *ᵥ v ∈ W) ∨
    IsRowBorderedSkewThree S ∨
    IsRowBorderedSkewThree
      (S.map (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap) ∨
    IsKoszulSubspace S ∨
    IsKoszulSubspace
      (S.map (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap) := by
  by_cases hR : ∃ x : Vec4, x ≠ 0 ∧ ∀ M ∈ S, M *ᵥ x = 0
  · exact Or.inl hR
  by_cases hL : ∃ y : Vec4, y ≠ 0 ∧ ∀ M ∈ S, Mᵀ *ᵥ y = 0
  · exact Or.inr (Or.inl hL)
  have hNoR : ∀ x : Vec4, (∀ M ∈ S, M *ᵥ x = 0) → x = 0 := fun x hx =>
    by_contra fun hx0 => hR ⟨x, hx0, hx⟩
  have hNoL : ∀ y : Vec4, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0 := fun y hy =>
    by_contra fun hy0 => hL ⟨y, hy0, hy⟩
  by_cases hRk3 : ∃ A ∈ S, finrank ℂ (LinearMap.range A.mulVecLin) = 3
  · obtain ⟨A, hAS, hAr⟩ := hRk3
    obtain ⟨P, Q, hPu, hQu, hPAQ⟩ := exists_units_mul_eq_diag1110 hAr
    let S' : Submodule ℂ Mat4 := S.map ((LinearMap.mulRight ℂ Q).comp (LinearMap.mulLeft ℂ P))
    have hE' : Matrix.diagonal ![1, 1, 1, 0] ∈ S' := ⟨A, hAS, hPAQ⟩
    have hDet' : ∀ M ∈ S', M.det = 0 := by rintro _ ⟨M, hM, rfl⟩; simp [Matrix.det_mul, hDet M hM]
    obtain ⟨⟨P, Pinv, hPPi, hPiP⟩, rfl⟩ := hPu; obtain ⟨⟨Q, Qinv, hQQi, hQiQ⟩, rfl⟩ := hQu
    have hP' : IsUnit P := ⟨⟨P, Pinv, hPPi, hPiP⟩, rfl⟩
    have hQ' : IsUnit Q := ⟨⟨Q, Qinv, hQQi, hQiQ⟩, rfl⟩
    have hNoR' : ∀ x : Vec4, (∀ M ∈ S', M *ᵥ x = 0) → x = 0 := fun x hx => by
      have hQx : Q *ᵥ x = 0 := hNoR (Q *ᵥ x) fun M hM => by
        have h1 := congrArg (Pinv *ᵥ ·) (hx (P * M * Q) ⟨M, hM, rfl⟩)
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPiP, Matrix.one_mul,
          ← Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h1
        exact h1
      simpa [Matrix.mulVec_mulVec, hQiQ] using congrArg (Qinv *ᵥ ·) hQx
    have hNoL' : ∀ y : Vec4, (∀ M ∈ S', Mᵀ *ᵥ y = 0) → y = 0 := fun y hy => by
      have hPy : Pᵀ *ᵥ y = 0 := hNoL (Pᵀ *ᵥ y) fun M hM => by
        have h1 := congrArg (Qinvᵀ *ᵥ ·) (hy (P * M * Q) ⟨M, hM, rfl⟩)
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, ← Matrix.transpose_mul, hQQi, Matrix.transpose_one, Matrix.one_mul,
          ← Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h1
        exact h1
      have h2 := congrArg (Pinvᵀ *ᵥ ·) hPy
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPPi, Matrix.transpose_one,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h2
      exact h2
    let u3LM : Mat4 →ₗ[ℂ] Vec3 := ⟨⟨fun B i => B i.castSucc 3, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let v3LM : Mat4 →ₗ[ℂ] Vec3 := ⟨⟨fun B j => B 3 j.castSucc, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have hIds' (M : Mat4) (hM : M ∈ S') :=
      det_add_diag1110_identities M fun t => hDet' _ (S'.add_mem (S'.smul_mem t hE') hM)
    have hUpos : 0 < finrank ℂ (S'.map u3LM) := Nat.pos_of_ne_zero fun h0 => by
      have hbot := Submodule.finrank_eq_zero.mp h0
      have h3 := hNoR' ![0, 0, 0, 1] fun M hM => funext fun i => by
        have hu0 : u3LM M = 0 := (Submodule.mem_bot (R := ℂ)).mp (hbot ▸ ⟨M, hM, rfl⟩)
        have h03 : M 0 3 = 0 := congrFun hu0 0
        have h13 : M 1 3 = 0 := congrFun hu0 1
        have h23 : M 2 3 = 0 := congrFun hu0 2
        fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h03, h13, h23, (hIds' M hM).1]
      exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h3 3)
    have hVpos : 0 < finrank ℂ (S'.map v3LM) := Nat.pos_of_ne_zero fun h0 => by
      have hbot := Submodule.finrank_eq_zero.mp h0
      have h3 := hNoL' ![0, 0, 0, 1] fun M hM => funext fun j => by
        have hv0 : v3LM M = 0 := (Submodule.mem_bot (R := ℂ)).mp (hbot ▸ ⟨M, hM, rfl⟩)
        have h30 : M 3 0 = 0 := congrFun hv0 0
        have h31 : M 3 1 = 0 := congrFun hv0 1
        have h32 : M 3 2 = 0 := congrFun hv0 2
        fin_cases j <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h30, h31, h32, (hIds' M hM).1]
      exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h3 3)
    have hUle : finrank ℂ (S'.map u3LM) ≤ 3 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (S'.map u3LM)
    have hVle : finrank ℂ (S'.map v3LM) ≤ 3 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (S'.map v3LM)
    have hPull21 (h : ∃ V W : Submodule ℂ Vec4, finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
        ∀ M ∈ S', ∀ v ∈ V, M *ᵥ v ∈ W) :
        ∃ V W : Submodule ℂ Vec4, finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
          ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W := by
      obtain ⟨V, W, hV, hW, hVW⟩ := h
      have hinjQ : Function.Injective Q.mulVecLin := fun _ _ e => by
        simpa [Matrix.mulVec_mulVec, hQiQ] using congrArg (Qinv *ᵥ ·) e
      have hinjPi : Function.Injective Pinv.mulVecLin := fun _ _ e => by
        simpa [Matrix.mulVec_mulVec, hPPi] using congrArg (P *ᵥ ·) e
      refine ⟨V.map Q.mulVecLin, W.map Pinv.mulVecLin,
        (Submodule.equivMapOfInjective _ hinjQ V).symm.finrank_eq.trans hV,
        (Submodule.equivMapOfInjective _ hinjPi W).symm.finrank_eq.trans hW, ?_⟩
      rintro M hM _ ⟨v, hv, rfl⟩
      refine Submodule.mem_map.mpr ⟨(P * M * Q) *ᵥ v, hVW _ ⟨M, hM, rfl⟩ v hv, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPiP,
        Matrix.one_mul]
    have hPull21T (h : ∃ V W : Submodule ℂ Vec4, finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
        ∀ M ∈ S', ∀ v ∈ V, Mᵀ *ᵥ v ∈ W) :
        ∃ V W : Submodule ℂ Vec4, finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
          ∀ M ∈ S, ∀ v ∈ V, Mᵀ *ᵥ v ∈ W := by
      obtain ⟨V, W, hV, hW, hVW⟩ := h
      have hinjPt : Function.Injective Pᵀ.mulVecLin := fun x y e => by
        have h := congrArg (Pinvᵀ *ᵥ ·) e
        change Pinvᵀ *ᵥ (Pᵀ *ᵥ x) = Pinvᵀ *ᵥ (Pᵀ *ᵥ y) at h
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPPi,
          Matrix.transpose_one, Matrix.one_mulVec, Matrix.one_mulVec] at h
        exact h
      have hinjQit : Function.Injective Qinvᵀ.mulVecLin := fun x y e => by
        have h := congrArg (Qᵀ *ᵥ ·) e
        change Qᵀ *ᵥ (Qinvᵀ *ᵥ x) = Qᵀ *ᵥ (Qinvᵀ *ᵥ y) at h
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hQiQ,
          Matrix.transpose_one, Matrix.one_mulVec, Matrix.one_mulVec] at h
        exact h
      refine ⟨V.map Pᵀ.mulVecLin, W.map Qinvᵀ.mulVecLin,
        (Submodule.equivMapOfInjective _ hinjPt V).symm.finrank_eq.trans hV,
        (Submodule.equivMapOfInjective _ hinjQit W).symm.finrank_eq.trans hW, ?_⟩
      rintro M hM _ ⟨v, hv, rfl⟩
      refine Submodule.mem_map.mpr ⟨(P * M * Q)ᵀ *ᵥ v, hVW _ ⟨M, hM, rfl⟩ v hv, ?_⟩
      change Qinvᵀ *ᵥ ((P * M * Q)ᵀ *ᵥ v) = Mᵀ *ᵥ (Pᵀ *ᵥ v)
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hQQi, Matrix.transpose_one,
        Matrix.one_mul]
    by_cases hU1 : finrank ℂ (S'.map u3LM) = 1
    · obtain ⟨u₀, ⟨B₀, hB₀S, rfl⟩, hu₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (p := S'.map u3LM) fun hb => by rw [hb, finrank_bot] at hU1; omega
      have hUsp : Submodule.span ℂ {u3LM B₀} = S'.map u3LM := Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨B₀, hB₀S, rfl⟩))
        (by rw [finrank_span_singleton hu₀0, hU1])
      rcases allSingular_rank_three_dim_u_eq_one_fin_four S' hE' hDet' hNoL'
        ⟨u3LM B₀, hu₀0, ⟨B₀, hB₀S, fun _ => rfl⟩, fun M hM => by
          obtain ⟨c, hc⟩ :=
            Submodule.mem_span_singleton.mp (by rw [hUsp]; exact ⟨M, hM, rfl⟩)
          exact ⟨c, fun i => (congrFun hc i).symm⟩⟩ with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hPull21 h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hPull21T h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.of_mul_left_right hP' hQ'))))))
    · by_cases hV1 : finrank ℂ (S'.map v3LM) = 1
      · obtain ⟨v₀, ⟨B₀, hB₀S, rfl⟩, hv₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (p := S'.map v3LM) fun hb => by rw [hb, finrank_bot] at hV1; omega
        have hVsp : Submodule.span ℂ {v3LM B₀} = S'.map v3LM := Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨B₀, hB₀S, rfl⟩))
          (by rw [finrank_span_singleton hv₀0, hV1])
        rcases allSingular_rank_three_dim_v_eq_one_fin_four S' hE' hDet' hNoR'
          ⟨v3LM B₀, hv₀0, ⟨B₀, hB₀S, fun _ => rfl⟩, fun M hM => by
            obtain ⟨c, hc⟩ :=
              Submodule.mem_span_singleton.mp (by rw [hVsp]; exact ⟨M, hM, rfl⟩)
            exact ⟨c, fun i => (congrFun hc i).symm⟩⟩ with h | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hPull21 h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hPull21T h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (isRowBorderedSkewThree_transpose_of_mul_left_right hP' hQ' h)))))))
      · by_cases hU3 : finrank ℂ (S'.map u3LM) = 3
        · rcases allSingular_rank_three_dim_u_eq_three_fin_four S' hE' hDet' hNoL' hU3 with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.of_mul_left_right hP' hQ'))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (h.of_mul_left_right hP' hQ'))))))))
        · by_cases hV3 : finrank ℂ (S'.map v3LM) = 3
          · rcases allSingular_rank_three_dim_v_eq_three_fin_four S' hE' hDet' hNoR' hV3 with h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (isRowBorderedSkewThree_transpose_of_mul_left_right hP' hQ' h)))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (isKoszulSubspace_transpose_of_mul_left_right hP' hQ' h))))))))
          · rcases allSingular_rank_three_dim_u_v_eq_two_fin_four S' hE' hDet'
              (show finrank ℂ (S'.map u3LM) = 2 by omega)
              (show finrank ℂ (S'.map v3LM) = 2 by omega) with h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (h.of_mul_left_right hP' hQ'))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (isRowBorderedSkewThree_transpose_of_mul_left_right hP' hQ' h)))))))
  · push Not at hRk3
    exact Or.inr (Or.inr (Or.inl
      (allSingular_rank_le_two_compressed_three_one_fin_four S hNoR hNoL
        (allSingular_rank_le_two_of_no_rank_three_fin_four S hDet hRk3))))

end Matrix
