/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularRankTwo

/-!
# Rank-3 all-singular subspaces of `M_4(ℂ)` with 1D border column or row

Handles the normalized rank-3 branches (`diag(1, 1, 1, 0) ∈ S`) where the border column
`u(M) = (M 0 3, M 1 3, M 2 3)` or border row `v(M) = (M 3 0, M 3 1, M 3 2)` spans a
1-dimensional subspace of `ℂ³`, together with the two non-compressed normal-form predicates
needed for the full `M_4(ℂ)` all-singular classification feeding
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. `Matrix.IsRowBorderedSkewThree`: left-right equivalence to a surjective row-bordered
   `Skew_3(ℂ)` subspace with nonzero `(3, 3)` entry.
2. `Matrix.IsKoszulSubspace`: 4-dimensional Koszul subspace `φ : ℂ⁴ ≃ₗ[ℂ] S` with
   `φ(w) *ᵥ w = 0`.
3. `Matrix.allSingular_rank_three_dim_u_eq_one_fin_four` and
   `Matrix.allSingular_rank_three_dim_v_eq_one_fin_four`: the `dim U = 1` and `dim V = 1`
   classification branches.

**Scope restriction (algebraic `M_4(ℂ)` classification):** Supplies the 1D-border rank-3
classification branches on `M_4(ℂ)` feeding the unconditional `D = 4` root-rank proof; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open Module (finrank)
open scoped Matrix BigOperators Pointwise

namespace Matrix

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Vec4 := Fin 4 → ℂ
private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ
private abbrev Vec3 := Fin 3 → ℂ

/-- A subspace `S ⊆ M_4(ℂ)` is left-right equivalent to a surjective row-bordered
`Skew_3(ℂ)` subspace: there exist invertible `P, Q ∈ GL_4(ℂ)` such that every `M ∈ S` maps
to `[[K(M), 0], [r(M)ᵀ, λ(M)]]` with `K(M)` skew-symmetric, `K(S) = Skew_3(ℂ)`, and some
`M ∈ S` having `λ(M) ≠ 0`. -/
def IsRowBorderedSkewThree (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) : Prop :=
  ∃ P Q : Matrix (Fin 4) (Fin 4) ℂ, IsUnit P ∧ IsUnit Q ∧
    (∀ M ∈ S, (∀ i : Fin 3, (P * M * Q) i.castSucc 3 = 0) ∧
      (∀ i j : Fin 3,
        (P * M * Q) j.castSucc i.castSucc = -(P * M * Q) i.castSucc j.castSucc)) ∧
    (∀ K : Matrix (Fin 3) (Fin 3) ℂ, Kᵀ = -K →
      ∃ M ∈ S, ∀ i j : Fin 3, (P * M * Q) i.castSucc j.castSucc = K i j) ∧
    (∃ M ∈ S, (P * M * Q) 3 3 ≠ 0)

/-- A subspace `S ⊆ M_4(ℂ)` is a 4-dimensional Koszul subspace: there exists a linear
equivalence `φ : ℂ⁴ ≃ₗ[ℂ] S` such that `φ(w) *ᵥ w = 0` for all `w ∈ ℂ⁴`. -/
def IsKoszulSubspace (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) : Prop :=
  ∃ φ : (Fin 4 → ℂ) ≃ₗ[ℂ] S, ∀ w : Fin 4 → ℂ, (φ w : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ w = 0

/-- Pullback of `IsRowBorderedSkewThree` along an invertible left-right transformation
`M ↦ P * M * Q`. -/
theorem IsRowBorderedSkewThree.of_mul_left_right
    {S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)} {P Q : Matrix (Fin 4) (Fin 4) ℂ}
    (hP : IsUnit P) (hQ : IsUnit Q)
    (h : IsRowBorderedSkewThree (S.map ((LinearMap.mulRight ℂ Q).comp (LinearMap.mulLeft ℂ P)))) :
    IsRowBorderedSkewThree S := by
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hForm, hSurj, hLam⟩ := h
  refine ⟨P₁ * P, Q * Q₁, hP₁.mul hP, hQ.mul hQ₁, fun M hM => ?_, fun K hK => ?_, ?_⟩
  · simpa [Matrix.mul_assoc] using hForm (P * M * Q) ⟨M, hM, rfl⟩
  · obtain ⟨_, ⟨M, hM, rfl⟩, hEq⟩ := hSurj K hK
    exact ⟨M, hM, by simpa [Matrix.mul_assoc] using hEq⟩
  · obtain ⟨_, ⟨M, hM, rfl⟩, hne⟩ := hLam
    exact ⟨M, hM, by simpa [Matrix.mul_assoc] using hne⟩

/-- Pullback of `IsKoszulSubspace` along an invertible left-right transformation
`M ↦ P * M * Q`. -/
theorem IsKoszulSubspace.of_mul_left_right
    {S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)} {P Q : Matrix (Fin 4) (Fin 4) ℂ}
    (hP : IsUnit P) (hQ : IsUnit Q)
    (h : IsKoszulSubspace (S.map ((LinearMap.mulRight ℂ Q).comp (LinearMap.mulLeft ℂ P)))) :
    IsKoszulSubspace S := by
  obtain ⟨⟨P, Pinv, hPPi, hPiP⟩, rfl⟩ := hP
  obtain ⟨⟨Q, Qinv, hQQi, hQiQ⟩, rfl⟩ := hQ
  obtain ⟨ψ, hψ⟩ := h
  let f := (LinearMap.mulRight ℂ Q).comp (LinearMap.mulLeft ℂ P)
  have hlrInj : Function.Injective f := fun X Y hEq => by
    have h1 := congrArg (fun M => Pinv * M * Qinv) hEq
    simp only [f, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
      ← Matrix.mul_assoc, hPiP, Matrix.one_mul] at h1
    simpa [Matrix.mul_assoc, hQQi] using h1
  let eS : S ≃ₗ[ℂ] S.map f := Submodule.equivMapOfInjective f hlrInj S
  let eQ : Vec4 ≃ₗ[ℂ] Vec4 := LinearEquiv.ofLinearMap Qinv.mulVecLin Q.mulVecLin
    (LinearMap.ext fun w => by simp [Matrix.mulVec_mulVec, hQiQ])
    (LinearMap.ext fun w => by simp [Matrix.mulVec_mulVec, hQQi])
  refine ⟨(eQ.trans ψ).trans eS.symm, fun w => ?_⟩
  have hMeq : P * ((eS.symm (ψ (Qinv *ᵥ w)) : S) : Mat4) * Q = (ψ (Qinv *ᵥ w) : Mat4) :=
    congrArg Subtype.val (eS.apply_symm_apply (ψ (Qinv *ᵥ w)))
  have h1 := congrArg (Pinv *ᵥ ·) (hψ (Qinv *ᵥ w))
  rw [← hMeq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h1
  have h2 : Pinv * (P * ((eS.symm (ψ (Qinv *ᵥ w)) : S) : Mat4) * Q) * Qinv =
      ((eS.symm (ψ (Qinv *ᵥ w)) : S) : Mat4) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPiP, Matrix.one_mul,
      Matrix.mul_assoc, hQQi, Matrix.mul_one]
  rw [h2, Matrix.mulVec_zero] at h1
  exact h1

/-- Two-variable cubic polarization lemma: if linear functionals `a, b, c, d, s, t` on a
complex vector space satisfy `c x * (s x)^2 + (d x - a x) * s x * t x - b x * (t x)^2 = 0`
and dual vectors `M₀, M₁` satisfy `(s, t, a)(M₀) = (1, 0, 0)` and `(s, t, d)(M₁) = (0, 1, 0)`,
then `c, b, d - a` vanish on `ker s ∩ ker t` and satisfy the skew-compatibility relations
`c M₀ = b M₁ = 0`, `c M₁ + d M₀ = 0`, and `a M₁ + b M₀ = 0`. -/
theorem cubic_skew_two_var {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a b c d s t : V →ₗ[ℂ] ℂ) {M₀ M₁ : V}
    (h0 : s M₀ = 1 ∧ t M₀ = 0 ∧ a M₀ = 0) (h1 : s M₁ = 0 ∧ t M₁ = 1 ∧ d M₁ = 0)
    (hCub : ∀ x : V, c x * (s x) ^ 2 + (d x - a x) * s x * t x - b x * (t x) ^ 2 = 0) :
    (c M₀ = 0 ∧ b M₁ = 0 ∧ c M₁ + d M₀ = 0 ∧ a M₁ + b M₀ = 0) ∧
    ∀ K : V, s K = 0 → t K = 0 → c K = 0 ∧ b K = 0 ∧ d K = a K := by
  have h2 : ∀ z : ℂ, 2 * z = 0 → z = 0 := fun _ h => (mul_eq_zero.mp h).resolve_left two_ne_zero
  have hAll (K : V) (hs : s K = 0) (ht : t K = 0) :
      (c K = 0 ∧ b K = 0 ∧ d K = a K) ∧
      (c M₀ = 0 ∧ b M₁ = 0 ∧ c M₁ + d M₀ = 0 ∧ a M₁ + b M₀ = 0) := by
    have ev (u v : ℂ) : (c K + u * c M₀ + v * c M₁) * u ^ 2 +
        ((d K - a K) + u * d M₀ - v * a M₁) * u * v -
        (b K + u * b M₀ + v * b M₁) * v ^ 2 = 0 := by
      have h := hCub (K + u • M₀ + v • M₁)
      simp only [map_add, map_smul, smul_eq_mul, hs, ht, h0.1, h0.2.1, h0.2.2,
        h1.1, h1.2.1, h1.2.2] at h
      linear_combination h
    have hcK : c K = 0 := h2 _ (by linear_combination ev 1 0 + ev (-1) 0)
    have hc0 : c M₀ = 0 := h2 _ (by linear_combination ev 1 0 - ev (-1) 0)
    have hbK : b K = 0 := h2 _ (by linear_combination -(ev 0 1 + ev 0 (-1)))
    have hb1 : b M₁ = 0 := h2 _ (by linear_combination -(ev 0 1 - ev 0 (-1)))
    have hC1 : c M₁ + d M₀ = 0 :=
      h2 _ (by linear_combination ev 1 1 + ev (-1) 1 - 2 * hcK + 2 * hbK + 2 * hb1)
    have hC2 : -(a M₁ + b M₀) = 0 :=
      h2 _ (by linear_combination ev 1 1 + ev 1 (-1) - 2 * hcK - 2 * hc0 + 2 * hbK)
    exact ⟨⟨hcK, hbK, by linear_combination ev 1 1 - hcK - hc0 - hC1 - hC2 + hbK + hb1⟩,
      ⟨hc0, hb1, hC1, by linear_combination -hC2⟩⟩
  exact ⟨(hAll 0 (map_zero s) (map_zero t)).2, fun K hs ht => (hAll K hs ht).1⟩

private def blockDiag31 (T : Mat3) : Mat4 :=
  Matrix.of ![![T 0 0, T 0 1, T 0 2, 0],
    ![T 1 0, T 1 1, T 1 2, 0],
    ![T 2 0, T 2 1, T 2 2, 0],
    ![0, 0, 0, 1]]

private theorem blockDiag31_mul (A B : Mat3) :
    blockDiag31 A * blockDiag31 B = blockDiag31 (A * B) := by
  ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [blockDiag31, Matrix.mul_apply, Fin.sum_univ_three]

private theorem blockDiag31_one : blockDiag31 (1 : Mat3) = (1 : Mat4) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag31]

private theorem blockDiag31_conj_diag1110 {T Tinv : Mat3} (hTiT : Tinv * T = 1) :
    blockDiag31 Tinv * Matrix.diagonal ![1, 1, 1, 0] * blockDiag31 T =
      Matrix.diagonal ![1, 1, 1, 0] := by
  ext i j
  have hEntry (a b : Fin 3) :
      Tinv a 0 * T 0 b + Tinv a 1 * T 1 b + Tinv a 2 * T 2 b = if a = b then 1 else 0 := by
    have h := congrFun (congrFun hTiT a) b
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] using h
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [blockDiag31, hEntry]

private theorem pullback_comp21 {S : Submodule ℂ Mat4} {P Q : Mat4} (hP : IsUnit P) (hQ : IsUnit Q)
    (h : ∃ V W : Submodule ℂ Vec4, finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S.map ((LinearMap.mulRight ℂ Q).comp (LinearMap.mulLeft ℂ P)), ∀ v ∈ V, M *ᵥ v ∈ W) :
    ∃ V W : Submodule ℂ Vec4, finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W := by
  obtain ⟨⟨P, Pinv, hPPi, hPiP⟩, rfl⟩ := hP; obtain ⟨⟨Q, Qinv, hQQi, hQiQ⟩, rfl⟩ := hQ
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
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPiP, Matrix.one_mul]

private theorem pullback_comp21T {S : Submodule ℂ Mat4} {P Q : Mat4}
    (hP : IsUnit P) (hQ : IsUnit Q)
    (h : ∃ V W : Submodule ℂ Vec4, finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S.map ((LinearMap.mulRight ℂ Q).comp (LinearMap.mulLeft ℂ P)), ∀ v ∈ V, Mᵀ *ᵥ v ∈ W) :
    ∃ V W : Submodule ℂ Vec4, finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S, ∀ v ∈ V, Mᵀ *ᵥ v ∈ W := by
  obtain ⟨⟨P, Pinv, hPPi, hPiP⟩, rfl⟩ := hP; obtain ⟨⟨Q, Qinv, hQQi, hQiQ⟩, rfl⟩ := hQ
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

private theorem exists_unit_col0_fin_three {u₀ : Vec3} (hu0 : u₀ ≠ 0) :
    ∃ T : Mat3, IsUnit T ∧ T *ᵥ ![1, 0, 0] = u₀ := by
  by_cases h0 : u₀ 0 ≠ 0
  · refine ⟨Matrix.of ![![u₀ 0, 0, 0], ![u₀ 1, 1, 0], ![u₀ 2, 0, 1]],
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
        rw [Matrix.det_fin_three]; simpa using h0)),
      funext fun i => by fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
  · by_cases h1 : u₀ 1 ≠ 0
    · refine ⟨Matrix.of ![![u₀ 0, 1, 0], ![u₀ 1, 0, 0], ![u₀ 2, 0, 1]],
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
          rw [Matrix.det_fin_three]; simpa using neg_ne_zero.mpr h1)),
        funext fun i => by fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
    · push Not at h0 h1
      have h2 : u₀ 2 ≠ 0 := fun h2 => hu0 (funext fun i => by fin_cases i <;> assumption)
      refine ⟨Matrix.of ![![u₀ 0, 1, 0], ![u₀ 1, 0, 1], ![u₀ 2, 0, 0]],
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
          rw [Matrix.det_fin_three]; simpa [h0, h1] using h2)),
        funext fun i => by fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩

private theorem comp21_of_zero_cols03 {U : Submodule ℂ Mat4}
    (hZ : ∀ M ∈ U, M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 3 0 = 0 ∧ M 1 3 = 0 ∧ M 2 3 = 0 ∧ M 3 3 = 0) :
    ∃ V W : Submodule ℂ Vec4, finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ U, ∀ v ∈ V, M *ᵥ v ∈ W := by
  let V2 : Submodule ℂ Vec4 :=
    LinearMap.ker (LinearMap.proj (1 : Fin 4)) ⊓ LinearMap.ker (LinearMap.proj (2 : Fin 4))
  refine ⟨V2, ℂ ∙ (Pi.single (0 : Fin 4) (1 : ℂ) : Vec4), ?_,
    finrank_span_singleton fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 0),
    fun M hM v hv => ?_⟩
  · let f : Vec4 →ₗ[ℂ] (Fin 2 → ℂ) :=
      ⟨⟨fun x => ![x 1, x 2], fun _ _ => by ext i; fin_cases i <;> rfl⟩,
       fun _ _ => by ext i; fin_cases i <;> rfl⟩
    have hker : LinearMap.ker f = V2 := by
      ext x; simp only [LinearMap.mem_ker, Submodule.mem_inf, V2, LinearMap.proj_apply]
      exact ⟨fun hx => ⟨congrFun hx 0, congrFun hx 1⟩, fun ⟨h1, h2⟩ => by
        ext i; fin_cases i <;> assumption⟩
    have hr := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr fun w => ⟨![0, w 0, w 1, 0], by ext i; fin_cases i <;> rfl⟩,
      finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun, hker] at hr
    omega
  · obtain ⟨h10, h20, h30, h13, h23, h33⟩ := hZ M hM
    have hv1 : v 1 = 0 := hv.1; have hv2 : v 2 = 0 := hv.2
    refine Submodule.mem_span_singleton.mpr ⟨(M *ᵥ v) 0, funext fun i => ?_⟩
    fin_cases i
    · simp
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv1, hv2, h10, h13]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv1, hv2, h20, h23]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv1, hv2, h30, h33]

/-! ## Rank-3 Branch A: 1D border column (`dim U = 1`) and transpose (`dim V = 1`) -/

private theorem allSingular_dim_u_eq_one_v_eq_one
    (S1 : Submodule ℂ Mat4)
    (hu12 : ∀ M ∈ S1, M 1 3 = 0 ∧ M 2 3 = 0 ∧ M 3 3 = 0) (hv30 : ∀ M ∈ S1, M 3 0 = 0)
    (hI3' : ∀ M : S1, M.1 3 1 * M.1 1 0 + M.1 3 2 * M.1 2 0 = 0)
    (hI4' : ∀ M : S1, M.1 3 1 * (M.1 1 1 * M.1 1 0 + M.1 1 2 * M.1 2 0) +
      M.1 3 2 * (M.1 2 1 * M.1 1 0 + M.1 2 2 * M.1 2 0) = 0)
    {Bv : Mat4} (hBvS : Bv ∈ S1) (hBvne : (![Bv 3 1, Bv 3 2] : Fin 2 → ℂ) ≠ 0)
    (hVprop : ∀ B ∈ S1, ∃ c : ℂ, B 3 1 = c * Bv 3 1 ∧ B 3 2 = c * Bv 3 2) :
    (∃ V W : Submodule ℂ Vec4, finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S1, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
    (∃ V W : Submodule ℂ Vec4, finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S1, ∀ v ∈ V, Mᵀ *ᵥ v ∈ W) := by
  let a1 : ℂ := Bv 3 1; let a2 : ℂ := Bv 3 2
  have ha12 : a1 ≠ 0 ∨ a2 ≠ 0 := by
    by_contra h; push Not at h
    exact hBvne (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
  obtain ⟨T2, hT2u, hT2r1⟩ : ∃ T2 : Matrix (Fin 2) (Fin 2) ℂ, IsUnit T2 ∧
      T2ᵀ *ᵥ ![0, 1] = ![a1, a2] := by
    by_cases h2 : a2 ≠ 0
    · exact ⟨Matrix.of ![![1, 0], ![a1, a2]],
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
          rw [Matrix.det_fin_two]; simpa using h2)),
        funext fun j => by fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
    · have h1 : a1 ≠ 0 := ha12.resolve_right h2
      exact ⟨Matrix.of ![![0, 1], ![a1, a2]],
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
          rw [Matrix.det_fin_two]; simpa using neg_ne_zero.mpr h1)),
        funext fun j => by fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  obtain ⟨⟨T2, T2i, hT2T2i, hT2iT2⟩, rfl⟩ := hT2u
  let P2 : Mat4 :=
    Matrix.of ![![1, 0, 0, 0], ![0, T2 0 0, T2 0 1, 0], ![0, T2 1 0, T2 1 1, 0], ![0, 0, 0, 1]]
  let Q2 : Mat4 :=
    Matrix.of ![![1, 0, 0, 0], ![0, T2i 0 0, T2i 0 1, 0], ![0, T2i 1 0, T2i 1 1, 0], ![0, 0, 0, 1]]
  have hP2Q2 : P2 * Q2 = 1 := by
    have e00 := congrFun (congrFun hT2T2i 0) 0; have e01 := congrFun (congrFun hT2T2i 0) 1
    have e10 := congrFun (congrFun hT2T2i 1) 0; have e11 := congrFun (congrFun hT2T2i 1) 1
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue,
      Fin.reduceEq, ↓reduceIte] at e00 e01 e10 e11
    ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [P2, Q2, e00, e01, e10, e11]
  have hQ2P2 : Q2 * P2 = 1 := by
    have e00 := congrFun (congrFun hT2iT2 0) 0; have e01 := congrFun (congrFun hT2iT2 0) 1
    have e10 := congrFun (congrFun hT2iT2 1) 0; have e11 := congrFun (congrFun hT2iT2 1) 1
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue,
      Fin.reduceEq, ↓reduceIte] at e00 e01 e10 e11
    ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [P2, Q2, e00, e01, e10, e11]
  have hP2u : IsUnit P2 := ⟨⟨P2, Q2, hP2Q2, hQ2P2⟩, rfl⟩
  have hQ2u : IsUnit Q2 := ⟨⟨Q2, P2, hQ2P2, hP2Q2⟩, rfl⟩
  let S2 : Submodule ℂ Mat4 := S1.map ((LinearMap.mulRight ℂ Q2).comp (LinearMap.mulLeft ℂ P2))
  have ha1eq : T2 1 0 = a1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hT2r1 0
  have ha2eq : T2 1 1 = a2 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hT2r1 1
  have hS2z (M : Mat4) (hM : M ∈ S2) :
      M 1 3 = 0 ∧ M 2 3 = 0 ∧ M 3 3 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0 ∧
      M 3 2 * M 2 0 = 0 ∧ M 3 2 * (M 2 1 * M 1 0 + M 2 2 * M 2 0) = 0 := by
    obtain ⟨B, hBS, rfl⟩ := hM
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
    obtain ⟨b13, b23, b33⟩ := hu12 B hBS
    have b30 := hv30 B hBS; obtain ⟨c, hb31, hb32⟩ := hVprop B hBS
    have h10 := congrFun (congrFun hT2T2i 1) 0
    have h11 := congrFun (congrFun hT2T2i 1) 1
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue,
      Fin.reduceEq, ↓reduceIte] at h10 h11
    have hM31 : (P2 * B * Q2) 3 1 = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [P2, Q2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, one_mul, mul_zero, zero_add, add_zero, hb31, hb32]
      change c * a1 * T2i 0 0 + c * a2 * T2i 1 0 = 0
      rw [← ha1eq, ← ha2eq]; linear_combination c * h10
    have hM32_eq : (P2 * B * Q2) 3 2 = c := by
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [P2, Q2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, one_mul, mul_zero, zero_add, add_zero, hb31, hb32]
      change c * a1 * T2i 0 1 + c * a2 * T2i 1 1 = c
      rw [← ha1eq, ← ha2eq]; linear_combination c * h11
    have hI3_2 : (P2 * B * Q2) 3 2 * (P2 * B * Q2) 2 0 = 0 := by
      have hi3 : B 3 1 * B 1 0 + B 3 2 * B 2 0 = 0 := hI3' ⟨B, hBS⟩
      rw [hb31, hb32] at hi3
      change c * a1 * B 1 0 + c * a2 * B 2 0 = 0 at hi3
      rw [← ha1eq, ← ha2eq] at hi3
      rw [hM32_eq]; simp only [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [P2, Q2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, mul_zero, zero_add, add_zero]
      linear_combination hi3
    have hI4_2 : (P2 * B * Q2) 3 2 * ((P2 * B * Q2) 2 1 * (P2 * B * Q2) 1 0 +
        (P2 * B * Q2) 2 2 * (P2 * B * Q2) 2 0) = 0 := by
      have hi4 : B 3 1 * (B 1 1 * B 1 0 + B 1 2 * B 2 0) +
          B 3 2 * (B 2 1 * B 1 0 + B 2 2 * B 2 0) = 0 := hI4' ⟨B, hBS⟩
      rw [hb31, hb32] at hi4
      change c * a1 * (B 1 1 * B 1 0 + B 1 2 * B 2 0) +
        c * a2 * (B 2 1 * B 1 0 + B 2 2 * B 2 0) = 0 at hi4
      rw [← ha1eq, ← ha2eq] at hi4
      have e00 := congrFun (congrFun hT2iT2 0) 0; have e01 := congrFun (congrFun hT2iT2 0) 1
      have e10 := congrFun (congrFun hT2iT2 1) 0; have e11 := congrFun (congrFun hT2iT2 1) 1
      simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue,
        Fin.reduceEq, ↓reduceIte] at e00 e01 e10 e11
      rw [hM32_eq]; simp only [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [P2, Q2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, mul_zero, zero_add, add_zero]
      linear_combination hi4 + c * (T2 1 0 * B 1 1 + T2 1 1 * B 2 1) * B 1 0 * e00 +
        c * (T2 1 0 * B 1 1 + T2 1 1 * B 2 1) * B 2 0 * e01 +
        c * (T2 1 0 * B 1 2 + T2 1 1 * B 2 2) * B 1 0 * e10 +
        c * (T2 1 0 * B 1 2 + T2 1 1 * B 2 2) * B 2 0 * e11
    exact ⟨by simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [P2, Q2, b13, b23],
      by simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [P2, Q2, b13, b23],
      by simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [P2, Q2, b33],
      by simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [P2, Q2, b30], hM31, hI3_2, hI4_2⟩
  have hmuNz : ∃ M : S2, M.1 3 2 ≠ 0 := by
    refine ⟨⟨P2 * Bv * Q2, ⟨Bv, hBvS, rfl⟩⟩, ?_⟩
    have h11 := congrFun (congrFun hT2T2i 1) 1
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte] at h11
    change (P2 * Bv * Q2) 3 2 ≠ 0
    rw [show (P2 * Bv * Q2) 3 2 = 1 by
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [P2, Q2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, one_mul, mul_zero, zero_add, add_zero]
      change a1 * T2i 0 1 + a2 * T2i 1 1 = 1; rw [← ha1eq, ← ha2eq]; exact h11]
    exact one_ne_zero
  let muLM : S2 →ₗ[ℂ] ℂ := ⟨⟨fun M => M.1 3 2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hM20 (M : S2) : M.1 2 0 = 0 := eq_zero_of_lin_mul_cubic_eq_zero muLM hmuNz
    (fun Z => Z.1 2 0) (fun X Y => ⟨X.1 2 0, Y.1 2 0, 0, 0, fun t => by simp; ring⟩)
    (fun Z => (hS2z Z.1 Z.2).2.2.2.2.2.1) M
  have hM21_10 (M : S2) : M.1 2 1 * M.1 1 0 = 0 := eq_zero_of_lin_mul_cubic_eq_zero muLM hmuNz
    (fun Z => Z.1 2 1 * Z.1 1 0)
    (fun X Y => ⟨X.1 2 1 * X.1 1 0, X.1 2 1 * Y.1 1 0 + Y.1 2 1 * X.1 1 0,
      Y.1 2 1 * Y.1 1 0, 0, fun t => by simp; ring⟩)
    (fun Z => by
      have h := (hS2z Z.1 Z.2).2.2.2.2.2.2; rw [hM20 Z, mul_zero, add_zero] at h; exact h) M
  rcases eq_zero_or_eq_zero_of_quad_mul_quad (fun Z : S2 => Z.1 1 0) (fun Z : S2 => Z.1 2 1)
    (fun X Y => ⟨X.1 1 0, Y.1 1 0, 0, fun t => by simp; ring⟩)
    (fun X Y => ⟨X.1 2 1, Y.1 2 1, 0, fun t => by simp; ring⟩)
    (fun Z => by rw [mul_comm]; exact hM21_10 Z) with h10 | h21
  · refine Or.inl (pullback_comp21 hP2u hQ2u (comp21_of_zero_cols03 fun M hM => ?_))
    obtain ⟨h13, h23, h33, h30, _, _, _⟩ := hS2z M hM
    exact ⟨h10 ⟨M, hM⟩, hM20 ⟨M, hM⟩, h30, h13, h23, h33⟩
  · refine Or.inr (pullback_comp21T hP2u hQ2u ?_)
    let V2 : Submodule ℂ Vec4 :=
      LinearMap.ker (LinearMap.proj (0 : Fin 4)) ⊓ LinearMap.ker (LinearMap.proj (1 : Fin 4))
    refine ⟨V2, ℂ ∙ (Pi.single (2 : Fin 4) (1 : ℂ) : Vec4), ?_,
      finrank_span_singleton fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 2),
      fun M hM v hv => ?_⟩
    · let f : Vec4 →ₗ[ℂ] (Fin 2 → ℂ) :=
        ⟨⟨fun x => ![x 0, x 1], fun _ _ => by ext i; fin_cases i <;> rfl⟩,
         fun _ _ => by ext i; fin_cases i <;> rfl⟩
      have hker : LinearMap.ker f = V2 := by
        ext x; simp only [LinearMap.mem_ker, Submodule.mem_inf, V2, LinearMap.proj_apply]
        exact ⟨fun hx => ⟨congrFun hx 0, congrFun hx 1⟩, fun ⟨h0, h1⟩ => by
          ext i; fin_cases i <;> assumption⟩
      have hr := LinearMap.finrank_range_add_finrank_ker f
      rw [LinearMap.range_eq_top.mpr fun w => ⟨![w 0, w 1, 0, 0], by ext i; fin_cases i <;> rfl⟩,
        finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun, hker] at hr
      omega
    · obtain ⟨_, h23, h33, h30, h31, _, _⟩ := hS2z M hM
      have hv0 : v 0 = 0 := hv.1; have hv1 : v 1 = 0 := hv.2
      have h20 : M 2 0 = 0 := hM20 ⟨M, hM⟩
      have h21' : M 2 1 = 0 := h21 ⟨M, hM⟩
      refine Submodule.mem_span_singleton.mpr ⟨(Mᵀ *ᵥ v) 2, funext fun j => ?_⟩
      fin_cases j
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv0, hv1, h20, h30]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv0, hv1, h21', h31]
      · simp
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv0, hv1, h23, h33]

private theorem allSingular_dim_u_eq_one_v_eq_two
    (S1 : Submodule ℂ Mat4) (hES1 : Matrix.diagonal ![1, 1, 1, 0] ∈ S1)
    {B₀' : Mat4} (hB₀'S : B₀' ∈ S1) (hB01 : B₀' 0 3 = 1)
    (hu12 : ∀ M ∈ S1, M 1 3 = 0 ∧ M 2 3 = 0 ∧ M 3 3 = 0) (hv30 : ∀ M ∈ S1, M 3 0 = 0)
    (hI3' : ∀ M : S1, M.1 3 1 * M.1 1 0 + M.1 3 2 * M.1 2 0 = 0)
    (hI4' : ∀ M : S1, M.1 3 1 * (M.1 1 1 * M.1 1 0 + M.1 1 2 * M.1 2 0) +
      M.1 3 2 * (M.1 2 1 * M.1 1 0 + M.1 2 2 * M.1 2 0) = 0)
    {A1 A2 : Mat4} (hA1S : A1 ∈ S1) (hA2S : A2 ∈ S1)
    (hA1v : A1 3 1 = 1 ∧ A1 3 2 = 0) (hA2v : A2 3 1 = 0 ∧ A2 3 2 = 1) :
    (∃ V W : Submodule ℂ Vec4, finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S1, ∀ v ∈ V, M *ᵥ v ∈ W) ∨ IsRowBorderedSkewThree S1 := by
  let M1 : Mat4 := A1 - A1 1 1 • Matrix.diagonal ![1, 1, 1, 0]
  let M2 : Mat4 := A2 - A2 2 2 • Matrix.diagonal ![1, 1, 1, 0]
  have hM1S : M1 ∈ S1 := S1.sub_mem hA1S (S1.smul_mem _ hES1)
  have hM2S : M2 ∈ S1 := S1.sub_mem hA2S (S1.smul_mem _ hES1)
  have hM1v : M1 3 1 = 1 ∧ M1 3 2 = 0 ∧ M1 1 1 = 0 :=
    ⟨by simp [M1, hA1v.1], by simp [M1, hA1v.2], by simp [M1]⟩
  have hM2v : M2 3 1 = 0 ∧ M2 3 2 = 1 ∧ M2 2 2 = 0 :=
    ⟨by simp [M2, hA2v.1], by simp [M2, hA2v.2], by simp [M2]⟩
  let κ : ℂ := M1 2 0
  have hPol (X Y : Mat4) (hX : X ∈ S1) (hY : Y ∈ S1) :
      X 3 1 * Y 1 0 + X 3 2 * Y 2 0 + Y 3 1 * X 1 0 + Y 3 2 * X 2 0 = 0 := by
    have hxy := hI3' ⟨X + Y, S1.add_mem hX hY⟩
    have hx := hI3' ⟨X, hX⟩; have hy := hI3' ⟨Y, hY⟩
    simp only [Matrix.add_apply] at hxy; linear_combination hxy - hx - hy
  have hM1_10 : M1 1 0 = 0 := by
    have h := hI3' ⟨M1, hM1S⟩
    simp only [hM1v.1, hM1v.2.1, one_mul, zero_mul, add_zero] at h; exact h
  have hM2_20 : M2 2 0 = 0 := by
    have h := hI3' ⟨M2, hM2S⟩
    simp only [hM2v.1, hM2v.2.1, zero_mul, one_mul, zero_add] at h; exact h
  have hM2_10 : M2 1 0 = -κ := by
    have h := hPol M1 M2 hM1S hM2S
    simp only [hM1v.1, hM1v.2.1, hM2v.1, hM2v.2.1, hM1_10, hM2_20] at h; linear_combination h
  have hwForm (B : Mat4) (hB : B ∈ S1) : B 1 0 = -κ * B 3 2 ∧ B 2 0 = κ * B 3 1 := by
    have p1 := hPol B M1 hB hM1S; have p2 := hPol B M2 hB hM2S
    simp only [hM1v.1, hM1v.2.1, hM2v.1, hM2v.2.1, hM1_10, hM2_20, hM2_10] at p1 p2
    exact ⟨by linear_combination p1, by linear_combination p2⟩
  by_cases hκ0 : κ = 0
  · refine Or.inl (comp21_of_zero_cols03 fun M hM => ?_)
    obtain ⟨h10, h20⟩ := hwForm M hM; obtain ⟨h13, h23, h33⟩ := hu12 M hM
    exact ⟨by simp [h10, hκ0], by simp [h20, hκ0], hv30 M hM, h13, h23, h33⟩
  · have hCub (B : S1) :
        B.1 1 2 * (B.1 3 1) ^ 2 + (B.1 2 2 - B.1 1 1) * B.1 3 1 * B.1 3 2 -
          B.1 2 1 * (B.1 3 2) ^ 2 = 0 := by
      have h := hI4' B; obtain ⟨h10, h20⟩ := hwForm B.1 B.2; rw [h10, h20] at h
      exact (mul_eq_zero.mp (show κ * _ = 0 by linear_combination h)).resolve_left hκ0
    let ent (i j : Fin 4) : S1 →ₗ[ℂ] ℂ := ⟨⟨fun Z => Z.1 i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    obtain ⟨⟨hM1_12, hM2_21, hC1, hC2⟩, hKer⟩ := cubic_skew_two_var
      (ent 1 1) (ent 2 1) (ent 1 2) (ent 2 2) (ent 3 1) (ent 3 2)
      (M₀ := ⟨M1, hM1S⟩) (M₁ := ⟨M2, hM2S⟩) hM1v hM2v hCub
    let p : ℂ := M2 1 1; let q : ℂ := M2 1 2
    have hM1_12' : M1 1 2 = 0 := hM1_12
    have hM2_21' : M2 2 1 = 0 := hM2_21
    have hM1_22 : M1 2 2 = -q := by linear_combination hC1
    have hM1_21 : M1 2 1 = -p := by linear_combination hC2
    let P₁ : Mat4 := Matrix.of ![![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, -1], ![1, 0, 0, 0]]
    let Q₁ : Mat4 :=
      Matrix.of ![![p / κ, q / κ, 1 / κ, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]
    have hP₁ : IsUnit P₁ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
      rw [det_fin_four_row3]; simp [P₁]))
    have hQ₁ : IsUnit Q₁ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
      rw [det_fin_four_row3]; simp [Q₁, hκ0]))
    have hForm (B : Mat4) (hB : B ∈ S1) :
        let K := B - B 3 1 • M1 - B 3 2 • M2
        (∀ i : Fin 3, (P₁ * B * Q₁) i.castSucc 3 = 0) ∧
        (P₁ * B * Q₁) 0 0 = 0 ∧ (P₁ * B * Q₁) 0 1 = K 1 1 ∧ (P₁ * B * Q₁) 0 2 = B 3 1 ∧
        (P₁ * B * Q₁) 1 0 = -K 1 1 ∧ (P₁ * B * Q₁) 1 1 = 0 ∧ (P₁ * B * Q₁) 1 2 = B 3 2 ∧
        (P₁ * B * Q₁) 2 0 = -B 3 1 ∧ (P₁ * B * Q₁) 2 1 = -B 3 2 ∧ (P₁ * B * Q₁) 2 2 = 0 ∧
        (P₁ * B * Q₁) 3 3 = B 0 3 := by
      intro K
      have hKS : K ∈ S1 := S1.sub_mem (S1.sub_mem hB (S1.smul_mem _ hM1S)) (S1.smul_mem _ hM2S)
      obtain ⟨hK12, hK21, hK22⟩ := hKer ⟨K, hKS⟩
        (by change K 3 1 = 0; simp [K, hM1v.1, hM2v.1])
        (by change K 3 2 = 0; simp [K, hM1v.2.1, hM2v.2.1])
      change K 1 2 = 0 at hK12; change K 2 1 = 0 at hK21; change K 2 2 = K 1 1 at hK22
      obtain ⟨b10, b20⟩ := hwForm B hB; obtain ⟨b13, b23, b33⟩ := hu12 B hB
      have b11 : B 1 1 = K 1 1 + p * B 3 2 := by
        have h : K 1 1 = B 1 1 - B 3 1 * M1 1 1 - B 3 2 * M2 1 1 := rfl
        rw [hM1v.2.2] at h; linear_combination -h
      have b12 : B 1 2 = q * B 3 2 := by
        have h : K 1 2 = B 1 2 - B 3 1 * M1 1 2 - B 3 2 * M2 1 2 := rfl
        rw [hK12, hM1_12'] at h; linear_combination -h
      have b21 : B 2 1 = -p * B 3 1 := by
        have h : K 2 1 = B 2 1 - B 3 1 * M1 2 1 - B 3 2 * M2 2 1 := rfl
        rw [hK21, hM1_21, hM2_21'] at h; linear_combination -h
      have b22 : B 2 2 = K 1 1 - q * B 3 1 := by
        have h : K 2 2 = B 2 2 - B 3 1 * M1 2 2 - B 3 2 * M2 2 2 := rfl
        rw [hK22, hM1_22, hM2v.2.2] at h; linear_combination -h
      have hcol3 : ∀ i : Fin 3, (P₁ * B * Q₁) i.castSucc 3 = 0 := fun i => by
        simp only [Matrix.mul_apply, Fin.sum_univ_four]
        fin_cases i <;> simp [P₁, Q₁, b13, b23, b33]
      refine ⟨hcol3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [Matrix.mul_apply, Fin.sum_univ_four];
         simp only [P₁, Q₁, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
           Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
           b10, b20, b11, b12, b21, b22, hv30 B hB, b13, b23, b33];
         field_simp [hκ0]; ring)
    refine Or.inr ⟨P₁, Q₁, hP₁, hQ₁, fun B hB => ?_, fun K hK => ?_, ?_⟩
    · obtain ⟨hc3, e00, e01, e02, e10, e11, e12, e20, e21, e22, _⟩ := hForm B hB
      refine ⟨hc3, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;>
        simp [e00, e01, e02, e10, e11, e12, e20, e21, e22]
    · have hdiag (i : Fin 3) : K i i = 0 := (mul_eq_zero.mp (show (2 : ℂ) * K i i = 0 by
        have h := congrFun (congrFun hK i) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        linear_combination h)).resolve_left two_ne_zero
      have hoff (i j : Fin 3) : K j i = -K i j := congrFun (congrFun hK i) j
      let B : Mat4 := K 0 1 • Matrix.diagonal ![1, 1, 1, 0] + K 0 2 • M1 + K 1 2 • M2
      have hBS : B ∈ S1 :=
        S1.add_mem (S1.add_mem (S1.smul_mem _ hES1) (S1.smul_mem _ hM1S)) (S1.smul_mem _ hM2S)
      obtain ⟨_, e00, e01, e02, e10, e11, e12, e20, e21, e22, _⟩ := hForm B hBS
      have hB31 : B 3 1 = K 0 2 := by simp [B, hM1v.1, hM2v.1]
      have hB32 : B 3 2 = K 1 2 := by simp [B, hM1v.2.1, hM2v.2.1]
      have hK11 : (B - B 3 1 • M1 - B 3 2 • M2) 1 1 = K 0 1 := by
        rw [hB31, hB32]; simp [B, hM1v.2.2]
      rw [hK11] at e01 e10
      refine ⟨B, hBS, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;>
        simp [e00, e01, e02, e10, e11, e12, e20, e21, e22, hB31, hB32,
          hdiag 0, hdiag 1, hdiag 2, hoff 0 1, hoff 0 2, hoff 1 2]
    · refine ⟨B₀', hB₀'S, ?_⟩
      rw [(hForm B₀' hB₀'S).2.2.2.2.2.2.2.2.2.2, hB01]; exact one_ne_zero

/-- For a kernel-free all-singular subspace `S ⊆ M_4(ℂ)` containing `diag(1, 1, 1, 0)` whose
border column `M ↦ (M 0 3, M 1 3, M 2 3)` spans a 1-dimensional subspace of `ℂ³`, either `S`
is `(2, 1)`-compressed, `Sᵀ` is `(2, 1)`-compressed, or `S` satisfies
`IsRowBorderedSkewThree S`. -/
theorem allSingular_rank_three_dim_u_eq_one_fin_four
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hE : Matrix.diagonal ![1, 1, 1, 0] ∈ S) (hDet : ∀ M ∈ S, M.det = 0)
    (hNoL : ∀ y : Fin 4 → ℂ, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0)
    (hU1 : ∃ u₀ : Fin 3 → ℂ, u₀ ≠ 0 ∧ (∃ B₀ ∈ S, ∀ i : Fin 3, B₀ i.castSucc 3 = u₀ i) ∧
      ∀ M ∈ S, ∃ c : ℂ, ∀ i : Fin 3, M i.castSucc 3 = c * u₀ i) :
    (∃ V W : Submodule ℂ (Fin 4 → ℂ), finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
    (∃ V W : Submodule ℂ (Fin 4 → ℂ), finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S, ∀ v ∈ V, Mᵀ *ᵥ v ∈ W) ∨
    IsRowBorderedSkewThree S := by
  obtain ⟨u₀, hu₀0, ⟨B₀, hB₀S, hB₀u⟩, hUprop⟩ := hU1
  obtain ⟨T3, ⟨⟨T3, T3inv, hTTi, hTiT⟩, rfl⟩, hT3c0⟩ := exists_unit_col0_fin_three hu₀0
  let P0 : Mat4 := blockDiag31 T3inv; let Q0 : Mat4 := blockDiag31 T3
  have hP0u : IsUnit P0 := ⟨⟨P0, Q0, by rw [blockDiag31_mul, hTiT, blockDiag31_one],
    by rw [blockDiag31_mul, hTTi, blockDiag31_one]⟩, rfl⟩
  have hQ0u : IsUnit Q0 := ⟨⟨Q0, P0, by rw [blockDiag31_mul, hTTi, blockDiag31_one],
    by rw [blockDiag31_mul, hTiT, blockDiag31_one]⟩, rfl⟩
  let S1 : Submodule ℂ Mat4 := S.map ((LinearMap.mulRight ℂ Q0).comp (LinearMap.mulLeft ℂ P0))
  suffices hS1 :
      (∃ V W : Submodule ℂ Vec4, finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
        ∀ M ∈ S1, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
      (∃ V W : Submodule ℂ Vec4, finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
        ∀ M ∈ S1, ∀ v ∈ V, Mᵀ *ᵥ v ∈ W) ∨
      IsRowBorderedSkewThree S1 by
    rcases hS1 with h | h | h
    · exact Or.inl (pullback_comp21 hP0u hQ0u h)
    · exact Or.inr (Or.inl (pullback_comp21T hP0u hQ0u h))
    · exact Or.inr (Or.inr (h.of_mul_left_right hP0u hQ0u))
  have hES1 : Matrix.diagonal ![1, 1, 1, 0] ∈ S1 :=
    ⟨Matrix.diagonal ![1, 1, 1, 0], hE, blockDiag31_conj_diag1110 hTiT⟩
  have hDet1 (M : Mat4) (hM : M ∈ S1) : M.det = 0 := by
    obtain ⟨B, hBS, rfl⟩ := hM; simp [Matrix.det_mul, hDet B hBS]
  have hIds1 (M : Mat4) (hM : M ∈ S1) :=
    det_add_diag1110_identities M fun t => hDet1 _ (S1.add_mem (S1.smul_mem t hES1) hM)
  have huConj (B : Mat4) (i : Fin 3) :
      (P0 * B * Q0) i.castSucc 3 = (T3inv *ᵥ fun k : Fin 3 => B k.castSucc 3) i := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;>
      simp [P0, Q0, blockDiag31, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hu12 (M : Mat4) (hM : M ∈ S1) : M 1 3 = 0 ∧ M 2 3 = 0 ∧ M 3 3 = 0 := by
    obtain ⟨B, hBS, rfl⟩ := hM
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
    obtain ⟨c, hc⟩ := hUprop B hBS
    have huEq : (T3inv *ᵥ fun k : Fin 3 => B k.castSucc 3) = c • ![1, 0, 0] := by
      have hfu : (fun k : Fin 3 => B k.castSucc 3) = c • u₀ := funext hc
      rw [hfu, Matrix.mulVec_smul, ← hT3c0, Matrix.mulVec_mulVec, hTiT, Matrix.one_mulVec]
    exact ⟨by simpa [← huConj B 1] using congrFun huEq 1,
      by simpa [← huConj B 2] using congrFun huEq 2, (hIds1 _ ⟨B, hBS, rfl⟩).1⟩
  have hB01 : (P0 * B₀ * Q0) 0 3 = 1 := by
    have hfu : (fun k : Fin 3 => B₀ k.castSucc 3) = u₀ := funext hB₀u
    have huEq : (T3inv *ᵥ fun k : Fin 3 => B₀ k.castSucc 3) = ![1, 0, 0] := by
      rw [hfu, ← hT3c0, Matrix.mulVec_mulVec, hTiT, Matrix.one_mulVec]
    simpa [← huConj B₀ 0] using congrFun huEq 0
  have hB₀'S : P0 * B₀ * Q0 ∈ S1 := ⟨B₀, hB₀S, rfl⟩
  have hv30 (M : Mat4) (hM : M ∈ S1) : M 3 0 = 0 := by
    have h12 := (hIds1 (M + P0 * B₀ * Q0) (S1.add_mem hM hB₀'S)).2.1
    have h1 := (hIds1 M hM).2.1; have h2 := (hIds1 (P0 * B₀ * Q0) hB₀'S).2.1
    obtain ⟨m13, m23, _⟩ := hu12 M hM; obtain ⟨b13, b23, _⟩ := hu12 (P0 * B₀ * Q0) hB₀'S
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.reduceCastSucc, Matrix.add_apply, m13, m23, b13, b23, hB01] at h12 h1 h2
    linear_combination h12 - h1 - (M 0 3 + 1) * h2
  let lam : S1 →ₗ[ℂ] ℂ := ⟨⟨fun M => M.1 0 3, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hlamNz : ∃ M : S1, lam M ≠ 0 := ⟨⟨P0 * B₀ * Q0, hB₀'S⟩, by
    change (P0 * B₀ * Q0) 0 3 ≠ 0; rw [hB01]; exact one_ne_zero⟩
  have hI3' (M : S1) : M.1 3 1 * M.1 1 0 + M.1 3 2 * M.1 2 0 = 0 :=
    eq_zero_of_lin_mul_cubic_eq_zero lam hlamNz
      (fun Z => Z.1 3 1 * Z.1 1 0 + Z.1 3 2 * Z.1 2 0)
      (fun X Y => ⟨X.1 3 1 * X.1 1 0 + X.1 3 2 * X.1 2 0,
        X.1 3 1 * Y.1 1 0 + Y.1 3 1 * X.1 1 0 + X.1 3 2 * Y.1 2 0 + Y.1 3 2 * X.1 2 0,
        Y.1 3 1 * Y.1 1 0 + Y.1 3 2 * Y.1 2 0, 0, fun t => by simp; ring⟩)
      (fun Z => by
        have h := (hIds1 Z.1 Z.2).2.2.1; obtain ⟨z13, z23, _⟩ := hu12 Z.1 Z.2
        have z30 := hv30 Z.1 Z.2
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue,
          Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, z13, z23, z30] at h
        change Z.1 0 3 * (Z.1 3 1 * Z.1 1 0 + Z.1 3 2 * Z.1 2 0) = 0; linear_combination h) M
  have hI4' (M : S1) :
      M.1 3 1 * (M.1 1 1 * M.1 1 0 + M.1 1 2 * M.1 2 0) +
        M.1 3 2 * (M.1 2 1 * M.1 1 0 + M.1 2 2 * M.1 2 0) = 0 :=
    eq_zero_of_lin_mul_cubic_eq_zero lam hlamNz
      (fun Z => Z.1 3 1 * (Z.1 1 1 * Z.1 1 0 + Z.1 1 2 * Z.1 2 0) +
        Z.1 3 2 * (Z.1 2 1 * Z.1 1 0 + Z.1 2 2 * Z.1 2 0))
      (fun X Y =>
        let p (A B C : S1) : ℂ := A.1 3 1 * (B.1 1 1 * C.1 1 0 + B.1 1 2 * C.1 2 0) +
          A.1 3 2 * (B.1 2 1 * C.1 1 0 + B.1 2 2 * C.1 2 0)
        ⟨p X X X, p X X Y + p X Y X + p Y X X, p X Y Y + p Y X Y + p Y Y X, p Y Y Y,
          fun t => by simp [p]; ring⟩)
      (fun Z => by
        have h := (hIds1 Z.1 Z.2).2.2.2; obtain ⟨z13, z23, _⟩ := hu12 Z.1 Z.2
        have z30 := hv30 Z.1 Z.2; have hi3 := hI3' Z
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three,
          Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, z13, z23, z30] at h
        change Z.1 0 3 * _ = 0; linear_combination h - Z.1 0 0 * Z.1 0 3 * hi3) M
  let vTilde : Mat4 →ₗ[ℂ] (Fin 2 → ℂ) :=
    ⟨⟨fun M => ![M 3 1, M 3 2], fun _ _ => by ext i; fin_cases i <;> rfl⟩,
     fun _ _ => by ext i; fin_cases i <;> rfl⟩
  have hvTildeNe : S1.map vTilde ≠ ⊥ := fun hbot => by
    have hNoL1 : ∀ y : Vec4, (∀ M ∈ S1, Mᵀ *ᵥ y = 0) → y = 0 := fun y hy => by
      have hPy : P0ᵀ *ᵥ y = 0 := hNoL (P0ᵀ *ᵥ y) fun M hM => by
        have h1 := congrArg (P0ᵀ *ᵥ ·) (hy (P0 * M * Q0) ⟨M, hM, rfl⟩)
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_zero,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
          show Q0 * P0 = 1 by rw [blockDiag31_mul, hTTi, blockDiag31_one],
          Matrix.transpose_one, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
        exact h1
      have h2 := congrArg (Q0ᵀ *ᵥ ·) hPy
      simpa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        show P0 * Q0 = 1 by rw [blockDiag31_mul, hTiT, blockDiag31_one]] using h2
    have h0 := hNoL1 ![0, 0, 0, 1] fun M hM => funext fun j => by
      have hv0 : vTilde M = 0 := (Submodule.mem_bot (R := ℂ)).mp (hbot ▸ ⟨M, hM, rfl⟩)
      have h31 : M 3 1 = 0 := congrFun hv0 0; have h32 : M 3 2 = 0 := congrFun hv0 1
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv30 M hM, h31, h32,
        (hu12 M hM).2.2]
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 3)
  have hle2 : finrank ℂ (S1.map vTilde) ≤ 2 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (S1.map vTilde)
  by_cases hV1 : finrank ℂ (S1.map vTilde) = 1
  · obtain ⟨_, ⟨Bv, hBvS, rfl⟩, hBvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hvTildeNe
    have hVsp : Submodule.span ℂ {vTilde Bv} = S1.map vTilde := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨Bv, hBvS, rfl⟩))
      (by rw [finrank_span_singleton hBvne, hV1])
    rcases allSingular_dim_u_eq_one_v_eq_one S1 hu12 hv30 hI3' hI4' hBvS hBvne
      (fun B hBS => by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by rw [hVsp]; exact ⟨B, hBS, rfl⟩)
        exact ⟨c, (congrFun hc 0).symm, (congrFun hc 1).symm⟩) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hVtop : S1.map vTilde = ⊤ := Submodule.eq_top_of_finrank_eq (by
      have hpos : 0 < finrank ℂ (S1.map vTilde) :=
        Nat.pos_of_ne_zero fun h0 => hvTildeNe (Submodule.finrank_eq_zero.mp h0)
      rw [Module.finrank_fin_fun]; omega)
    obtain ⟨A1, hA1S, hA1v⟩ :=
      Submodule.mem_map.mp (hVtop ▸ Submodule.mem_top : ![1, 0] ∈ S1.map vTilde)
    obtain ⟨A2, hA2S, hA2v⟩ :=
      Submodule.mem_map.mp (hVtop ▸ Submodule.mem_top : ![0, 1] ∈ S1.map vTilde)
    rcases allSingular_dim_u_eq_one_v_eq_two S1 hES1 hB₀'S hB01 hu12 hv30 hI3' hI4'
      hA1S hA2S ⟨by simpa [vTilde] using congrFun hA1v 0, by simpa [vTilde] using congrFun hA1v 1⟩
      ⟨by simpa [vTilde] using congrFun hA2v 0, by simpa [vTilde] using congrFun hA2v 1⟩ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- Transpose of `allSingular_rank_three_dim_u_eq_one_fin_four`: for a kernel-free all-singular
subspace `S ⊆ M_4(ℂ)` containing `diag(1, 1, 1, 0)` whose border row `M ↦ (M 3 0, M 3 1, M 3 2)`
spans a 1-dimensional subspace of `ℂ³`, either `S` is `(2, 1)`-compressed, `Sᵀ` is
`(2, 1)`-compressed, or `Sᵀ` satisfies `IsRowBorderedSkewThree`. -/
theorem allSingular_rank_three_dim_v_eq_one_fin_four
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hE : Matrix.diagonal ![1, 1, 1, 0] ∈ S) (hDet : ∀ M ∈ S, M.det = 0)
    (hNoR : ∀ x : Fin 4 → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    (hV1 : ∃ v₀ : Fin 3 → ℂ, v₀ ≠ 0 ∧ (∃ B₀ ∈ S, ∀ i : Fin 3, B₀ 3 i.castSucc = v₀ i) ∧
      ∀ M ∈ S, ∃ c : ℂ, ∀ i : Fin 3, M 3 i.castSucc = c * v₀ i) :
    (∃ V W : Submodule ℂ (Fin 4 → ℂ), finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
    (∃ V W : Submodule ℂ (Fin 4 → ℂ), finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S, ∀ v ∈ V, Mᵀ *ᵥ v ∈ W) ∨
    IsRowBorderedSkewThree
      (S.map (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap) := by
  let ST := S.map (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap
  have hET : Matrix.diagonal ![1, 1, 1, 0] ∈ ST :=
    ⟨Matrix.diagonal ![1, 1, 1, 0], hE, Matrix.diagonal_transpose _⟩
  have hDetT : ∀ M ∈ ST, M.det = 0 := by
    rintro _ ⟨M, hM, rfl⟩; simpa using hDet M hM
  have hNoLT : ∀ y : Vec4, (∀ M ∈ ST, Mᵀ *ᵥ y = 0) → y = 0 := fun y hy =>
    hNoR y fun M hM => by simpa using hy Mᵀ ⟨M, hM, rfl⟩
  obtain ⟨v₀, hv₀0, ⟨B₀, hB₀S, hB₀v⟩, hVprop⟩ := hV1
  have hU1T : ∃ u₀ : Vec3, u₀ ≠ 0 ∧ (∃ B ∈ ST, ∀ i : Fin 3, B i.castSucc 3 = u₀ i) ∧
      ∀ M ∈ ST, ∃ c : ℂ, ∀ i : Fin 3, M i.castSucc 3 = c * u₀ i :=
    ⟨v₀, hv₀0, ⟨B₀ᵀ, ⟨B₀, hB₀S, rfl⟩, hB₀v⟩, by
      rintro _ ⟨M, hM, rfl⟩; exact hVprop M hM⟩
  rcases allSingular_rank_three_dim_u_eq_one_fin_four ST hET hDetT hNoLT hU1T with h | h | h
  · obtain ⟨V, W, hV, hW, hVW⟩ := h
    exact Or.inr (Or.inl ⟨V, W, hV, hW, fun M hM v hv => hVW Mᵀ ⟨M, hM, rfl⟩ v hv⟩)
  · obtain ⟨V, W, hV, hW, hVW⟩ := h
    exact Or.inl ⟨V, W, hV, hW, fun M hM v hv => by simpa using hVW Mᵀ ⟨M, hM, rfl⟩ v hv⟩
  · exact Or.inr (Or.inr h)

end Matrix
