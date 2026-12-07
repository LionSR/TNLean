/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
import TNLean.MPS.FundamentalTheorem.Refinement.RectRankThreeFourByGeFive
import TNLean.MPS.FundamentalTheorem.Refinement.LowDimWordExpansion

/-!
# Compression Elimination and Row-Bordered `Skew_3(ℂ)` Reduction at Dimension Five

This module proves the transpose-invariance lemmas for irreducible matrix subspaces, eliminates all
three rectangular compression branches (`(n - 1, 1)`, `(n - 2, 1)`, and `(n - 1, 2)`) for a minimal
dimension-five counterexample `dim(S ^ q) = n ≥ 5`, `dim(S ^ (q + 1)) = 4`, and extracts the two
structural consequences of `Matrix.IsRowBorderedSkewThreeRect` (left rank-one subspace and right
skew-column projection) needed to complete `Matrix.five_le_finrank_pow_of_irreducible`.

## Main results

- `Matrix.isIrreducible_transpose`: irreducibility of a matrix subspace is preserved by transpose.
- `Matrix.pow_map_transpose`: powers commute with matrix transpose on subspaces of `M_d(ℂ)`.
- `Matrix.elim_comp_pred_two_of_pow_four`: elimination of `(n - 1, 2)`-compression at a minimal
  dimension-five counterexample.
- `Matrix.exists_rank_one_left_subspace_of_pow_four`: extraction of a `2`-dimensional subspace
  `S₁ ≤ S` mapping `S ^ q` into a `1`-dimensional line `ℂ ∙ C₀`.
- `Matrix.exists_skew_three_col_proj_of_pow_four`: extraction of the surjective border map
  `projR : S → ℂ³` and target projection `π : S ^ (q + 1) → ℂ³` realizing all three
  `Skew_3(ℂ)` columns on `S ^ q * Z`.

## Source reference

- `arXiv:1708.00029`, Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open Module (finrank)
open Submodule (finrank_mono mul_mem_mul)

namespace Matrix

/-! ## Section 1: Transpose invariance for irreducible matrix subspaces -/

private def transposeMatLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  ⟨⟨Matrix.transpose, fun _ _ => Matrix.transpose_add _ _⟩,
    fun _ _ => Matrix.transpose_smul _ _⟩

private lemma transposeMatLM_inj (d : ℕ) :
    Function.Injective (transposeMatLM d) := fun _ _ h => by
  simpa [transposeMatLM] using congrArg Matrix.transpose h

/-- Irreducibility of a complex matrix subspace `S ≤ M_d(ℂ)` is preserved under transpose: if
`S` has no nontrivial invariant subspace in `ℂ^d`, then neither does `{Xᵀ | X ∈ S}`.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isIrreducible_transpose {d : ℕ} {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S.map (⟨⟨Matrix.transpose, fun _ _ => Matrix.transpose_add _ _⟩,
        fun _ _ => Matrix.transpose_smul _ _⟩ :
        Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ),
        ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤ := fun W hW => by
  let ann : Submodule ℂ (Fin d → ℂ) :=
    ⟨⟨⟨{x | ∀ y ∈ W, y ⬝ᵥ x = 0},
      fun ha hb y hy => by rw [dotProduct_add, ha y hy, hb y hy, add_zero]⟩,
      fun _ _ => dotProduct_zero _⟩,
      fun _ _ hx y hy => by rw [dotProduct_smul, hx y hy, smul_zero]⟩
  have hAnnInv : ∀ X ∈ S, ∀ x ∈ ann, X *ᵥ x ∈ ann := fun X hX x hx y hy => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact hx (Xᵀ *ᵥ y) (hW Xᵀ ⟨X, hX, rfl⟩ y hy)
  have hsum := finrank_dotProduct_annihilator_add W
  change finrank ℂ ann + finrank ℂ W = d at hsum
  rcases hIrr ann hAnnInv with hbot | htop
  · rw [hbot, finrank_bot, zero_add] at hsum
    exact Or.inr (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hsum))
  · rw [htop, finrank_top, Module.finrank_fin_fun] at hsum
    exact Or.inl (Submodule.finrank_eq_zero.mp (by omega))

/-- Powers of a matrix subspace `S ≤ M_d(ℂ)` commute with matrix transpose:
`(Sᵀ) ^ k = (S ^ k)ᵀ`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem pow_map_transpose {d : ℕ} (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) :
    ∀ k : ℕ, (S.map (⟨⟨Matrix.transpose, fun _ _ => Matrix.transpose_add _ _⟩,
      fun _ _ => Matrix.transpose_smul _ _⟩ :
      Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)) ^ k =
      (S ^ k).map (⟨⟨Matrix.transpose, fun _ _ => Matrix.transpose_add _ _⟩,
        fun _ _ => Matrix.transpose_smul _ _⟩ :
        Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
  | 0 => by rw [pow_zero, pow_zero, Submodule.one_eq_span, Submodule.map_span]; simp
  | k + 1 => by
      rw [pow_succ, pow_succ', pow_map_transpose S k]
      refine le_antisymm (Submodule.mul_le.mpr ?_) ?_
      · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
        exact ⟨B * A, mul_mem_mul hB hA, by simp [Matrix.transpose_mul]⟩
      · rintro _ ⟨Z, hZ, rfl⟩
        have hSub : S * S ^ k ≤ ((S ^ k).map (transposeMatLM d) * S.map (transposeMatLM d)).comap
            (transposeMatLM d) := Submodule.mul_le.mpr fun B hB A hA => by
          change (B * A)ᵀ ∈ (S ^ k).map (transposeMatLM d) * S.map (transposeMatLM d)
          rw [Matrix.transpose_mul]; exact mul_mem_mul ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
        exact hSub hZ

private lemma pow_map_transposeMatLM {d : ℕ}
    (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) (k : ℕ) :
    (S.map (transposeMatLM d)) ^ k = (S ^ k).map (transposeMatLM d) :=
  pow_map_transpose S k

/-! ## Section 2: Left-multiplication representation and compression elimination -/

private structure CounterEx5 {d : ℕ}
    (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) (q : ℕ) : Prop where
  hd : 2 ≤ d
  hq : 1 ≤ q
  hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
    (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤
  hS5 : 5 ≤ finrank ℂ S
  hM5 : 5 ≤ finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
  hT4 : finrank ℂ (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) = 4
  hPow4 : ∀ k : ℕ, 0 < k →
    4 ≤ finrank ℂ (S ^ k : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))

private lemma CounterEx5.of_data {d q : ℕ} {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hS5 : 5 ≤ finrank ℂ S)
    (hM5 : 5 ≤ finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))
    (hT4 : finrank ℂ (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) = 4) :
    CounterEx5 S q :=
  ⟨hd, hq, hIrr, hS5, hM5, hT4,
    fun _ hk => four_le_finrank_pow_of_irreducible S hIrr (by omega) hk⟩

private lemma CounterEx5.transpose {d q : ℕ} {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (h : CounterEx5 S q) : CounterEx5 (S.map (transposeMatLM d)) q := by
  have hDim (K : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) :
      finrank ℂ (K.map (transposeMatLM d)) = finrank ℂ K :=
    (Submodule.equivMapOfInjective (transposeMatLM d) (transposeMatLM_inj d) K).symm.finrank_eq
  refine ⟨h.hd, h.hq, isIrreducible_transpose h.hIrr, by rw [hDim]; exact h.hS5,
    by rw [pow_map_transposeMatLM, hDim]; exact h.hM5,
    by rw [pow_map_transposeMatLM, hDim]; exact h.hT4,
    fun k hk => by rw [pow_map_transposeMatLM, hDim]; exact h.hPow4 k hk⟩

private noncomputable def CounterEx5.leftMult {d q : ℕ}
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (h : CounterEx5 S q) :
    S →ₗ[ℂ] Matrix (Fin 4)
      (Fin (finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))) ℂ :=
  let bM := Module.finBasisOfFinrankEq ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) rfl
  let bT := Module.finBasisOfFinrankEq ℂ
    (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) h.hT4
  ⟨⟨fun X => Matrix.of fun i j =>
      bT.equivFun ⟨X.1 * (bM j).1, (pow_succ' S q).symm ▸ mul_mem_mul X.2 (bM j).2⟩ i,
    fun X Y => Matrix.ext fun i j => by
      change bT.equivFun _ i = bT.equivFun _ i + bT.equivFun _ i
      have hEq : (⟨(X + Y).1 * (bM j).1,
            (pow_succ' S q).symm ▸ mul_mem_mul (X + Y).2 (bM j).2⟩ :
          (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) =
          ⟨X.1 * (bM j).1, (pow_succ' S q).symm ▸ mul_mem_mul X.2 (bM j).2⟩ +
          ⟨Y.1 * (bM j).1, (pow_succ' S q).symm ▸ mul_mem_mul Y.2 (bM j).2⟩ :=
        Subtype.ext (Matrix.add_mul X.1 Y.1 (bM j).1)
      rw [hEq, map_add]; rfl⟩,
    fun c X => Matrix.ext fun i j => by
      change bT.equivFun _ i = c * bT.equivFun _ i
      have hEq : (⟨(c • X).1 * (bM j).1,
            (pow_succ' S q).symm ▸ mul_mem_mul (c • X).2 (bM j).2⟩ :
          (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) =
          c • ⟨X.1 * (bM j).1, (pow_succ' S q).symm ▸ mul_mem_mul X.2 (bM j).2⟩ :=
        Subtype.ext (Matrix.smul_mul c X.1 (bM j).1)
      rw [hEq, map_smul]; rfl⟩

private lemma CounterEx5.leftMult_mulVec {d q : ℕ}
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (h : CounterEx5 S q) (X : S)
    (v : Fin (finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) → ℂ) :
    h.leftMult X *ᵥ v =
      (Module.finBasisOfFinrankEq ℂ
        (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) h.hT4).equivFun
        ⟨X.1 * ((Module.finBasisOfFinrankEq ℂ
          (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) rfl).equivFun.symm v).1,
        (pow_succ' S q).symm ▸ mul_mem_mul X.2 ((Module.finBasisOfFinrankEq ℂ
          (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) rfl).equivFun.symm v).2⟩ := by
  let bM := Module.finBasisOfFinrankEq ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) rfl
  let bT := Module.finBasisOfFinrankEq ℂ
    (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) h.hT4
  have hEq : (⟨X.1 * (bM.equivFun.symm v).1,
        (pow_succ' S q).symm ▸ mul_mem_mul X.2 (bM.equivFun.symm v).2⟩ :
        (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) =
      ∑ j, v j • (⟨X.1 * (bM j).1, (pow_succ' S q).symm ▸ mul_mem_mul X.2 (bM j).2⟩ :
        (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) := by
    apply Subtype.ext; change X.1 * (bM.equivFun.symm v).1 = _
    rw [show (bM.equivFun.symm v).1 = ∑ j, v j • (bM j).1 from by
      rw [bM.equivFun_symm_apply v, Submodule.coe_sum]; rfl, Matrix.mul_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun j _ => by simp
  change h.leftMult X *ᵥ v = bT.equivFun _
  rw [hEq, map_sum]; simp_rw [map_smul]; ext i
  simp [Matrix.mulVec, dotProduct, CounterEx5.leftMult, Finset.sum_apply, mul_comm, bM, bT]

private lemma CounterEx5.leftMult_props {d q : ℕ} {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (h : CounterEx5 S q) :
    (∀ v, (∀ A ∈ LinearMap.range h.leftMult, A *ᵥ v = 0) → v = 0) ∧
    (∀ y, (∀ A ∈ LinearMap.range h.leftMult, Aᵀ *ᵥ y = 0) → y = 0) ∧
    (∀ A ∈ LinearMap.range h.leftMult, finrank ℂ (LinearMap.range A.mulVecLin) ≤ 3) ∧
    5 ≤ finrank ℂ (LinearMap.range h.leftMult) := by
  let bM := Module.finBasisOfFinrankEq ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) rfl
  let bT := Module.finBasisOfFinrankEq ℂ
    (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) h.hT4
  have hInj : Function.Injective h.leftMult :=
    LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun X hX => by
      have h0 : h.leftMult X = 0 := LinearMap.mem_ker.mp hX
      apply Subtype.ext; by_contra hXne
      obtain ⟨Y, hYM, hXYne⟩ := mul_pow_ne_zero_of_irreducible h.hd h.hIrr q hXne
      have hv := h.leftMult_mulVec X (bM.equivFun ⟨Y, hYM⟩)
      rw [h0, Matrix.zero_mulVec, bM.equivFun.symm_apply_apply] at hv
      exact hXYne (congrArg Subtype.val (bT.equivFun.injective (hv.symm.trans (map_zero _).symm)))
  have hNoR : ∀ v, (∀ A ∈ LinearMap.range h.leftMult, A *ᵥ v = 0) → v = 0 :=
    fun v hv => by
    have hY0 : (bM.equivFun.symm v).1 = 0 := by_contra fun hne => by
      obtain ⟨X, hXS, hXY⟩ := pow_mul_ne_zero_of_irreducible h.hd h.hIrr 1 hne
      rw [pow_one] at hXS
      have h0 := hv (h.leftMult ⟨X, hXS⟩) ⟨⟨X, hXS⟩, rfl⟩; rw [h.leftMult_mulVec] at h0
      exact hXY (congrArg Subtype.val (bT.equivFun.injective (h0.trans (map_zero _).symm)))
    rw [← bM.equivFun.apply_symm_apply v, show bM.equivFun.symm v = 0 from Subtype.ext hY0,
      map_zero]
  have hNoL : ∀ y, (∀ A ∈ LinearMap.range h.leftMult, Aᵀ *ᵥ y = 0) → y = 0 :=
    fun y hy => by
    let φ : (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) →ₗ[ℂ] ℂ :=
      ⟨⟨fun t => y ⬝ᵥ bT.equivFun t, fun _ _ => by simp [dotProduct_add]⟩,
        fun _ _ => by simp [dotProduct_smul]⟩
    have hLe : S * S ^ q ≤ (LinearMap.ker φ).map (S ^ (q + 1)).subtype :=
      Submodule.mul_le.mpr fun X hX Y hY =>
        ⟨⟨X * Y, (pow_succ' S q).symm ▸ mul_mem_mul hX hY⟩, LinearMap.mem_ker.mpr <| by
          have hdot : y ⬝ᵥ (h.leftMult ⟨X, hX⟩ *ᵥ bM.equivFun ⟨Y, hY⟩) = 0 := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hy _ ⟨⟨X, hX⟩, rfl⟩,
              zero_dotProduct]
          rwa [h.leftMult_mulVec, bM.equivFun.symm_apply_apply] at hdot, rfl⟩
    ext i
    obtain ⟨t', ht'ker, ht'eq⟩ :=
      hLe (show (bT i).1 ∈ S * S ^ q by rw [← pow_succ']; exact (bT i).2)
    have hi : y ⬝ᵥ bT.equivFun (bT i) = 0 :=
      (show t' = bT i from Subtype.ext ht'eq) ▸ LinearMap.mem_ker.mp ht'ker
    simpa [bT.equivFun_self, dotProduct] using hi
  have hRank : ∀ A ∈ LinearMap.range h.leftMult,
      finrank ℂ (LinearMap.range A.mulVecLin) ≤ 3 := by
    rintro _ ⟨X, rfl⟩; by_contra hgt; push Not at hgt
    have hle4 : finrank ℂ (LinearMap.range (h.leftMult X).mulVecLin) ≤ 4 := by
      simpa [Module.finrank_fin_fun] using
        Submodule.finrank_le (LinearMap.range (h.leftMult X).mulVecLin)
    have hTop : LinearMap.range (h.leftMult X).mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    have hSurj (t : (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) :
        ∃ Y : (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)), X.1 * Y.1 = t.1 := by
      obtain ⟨v, hv⟩ := (eq_top_iff.mp hTop : ⊤ ≤ LinearMap.range (h.leftMult X).mulVecLin)
        (Submodule.mem_top : bT.equivFun t ∈ ⊤)
      refine ⟨bM.equivFun.symm v, ?_⟩
      change h.leftMult X *ᵥ v = bT.equivFun t at hv; rw [h.leftMult_mulVec] at hv
      exact congrArg Subtype.val (bT.equivFun.injective hv)
    obtain ⟨v₀, hv₀ker, hv₀ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker (h.leftMult X).mulVecLin)
        fun hbot => by
          have hr := LinearMap.finrank_range_add_finrank_ker (h.leftMult X).mulVecLin
          rw [hbot, finrank_bot, Module.finrank_fin_fun, add_zero] at hr; have := h.hM5; omega
    let Y₀ := bM.equivFun.symm v₀
    have hY₀ne : Y₀.1 ≠ 0 := fun h0 => hv₀ne <| by
      rw [← bM.equivFun.apply_symm_apply v₀, show bM.equivFun.symm v₀ = 0 from Subtype.ext h0,
        map_zero]
    have hXY₀ : X.1 * Y₀.1 = 0 := by
      have h0 : h.leftMult X *ᵥ v₀ = 0 := LinearMap.mem_ker.mp hv₀ker
      rw [h.leftMult_mulVec] at h0
      exact congrArg Subtype.val (bT.equivFun.injective (h0.trans (map_zero _).symm))
    obtain ⟨W, hWS, hY₀Wne⟩ := mul_pow_ne_zero_of_irreducible h.hd h.hIrr 1 hY₀ne
    rw [pow_one] at hWS
    have hPowLe : S ^ (q + 2) ≤ (S ^ (q + 1)).map (LinearMap.mulLeft ℂ X.1) := by
      rw [show q + 2 = (q + 1) + 1 by omega, pow_succ]
      refine Submodule.mul_le.mpr fun t ht Z hZ => ?_
      obtain ⟨Y, hXY⟩ := hSurj ⟨t, ht⟩
      exact ⟨Y.1 * Z, (pow_succ S q).symm ▸ mul_mem_mul Y.2 hZ, by
        change X.1 * (Y.1 * Z) = t * Z; rw [← Matrix.mul_assoc, hXY]⟩
    have hKer1 : 1 ≤ finrank ℂ ((S ^ (q + 1) ⊓ LinearMap.ker (LinearMap.mulLeft ℂ X.1) :
        Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) :=
      (finrank_span_singleton (K := ℂ) hY₀Wne).symm.trans_le
        (finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          ⟨(pow_succ S q).symm ▸ mul_mem_mul Y₀.2 hWS, LinearMap.mem_ker.mpr (by
            change X.1 * (Y₀.1 * W) = 0; rw [← Matrix.mul_assoc, hXY₀, Matrix.zero_mul])⟩)))
    have hrn := Submodule.finrank_map_add_finrank_inf_ker (LinearMap.mulLeft ℂ X.1) (S ^ (q + 1))
    have hge4 := h.hPow4 (q + 2) (Nat.succ_pos _); have hle3 := finrank_mono hPowLe
    have hT4 := h.hT4; omega
  exact ⟨hNoR, hNoL, hRank, by
    rw [(LinearEquiv.ofInjective h.leftMult hInj).symm.finrank_eq]; exact h.hS5⟩

private lemma CounterEx5.finrank_mulRight_le_three {d q : ℕ}
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (h : CounterEx5 S q)
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ S) :
    finrank ℂ ((S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)).map
      (LinearMap.mulRight ℂ X)) ≤ 3 := by
  have ht := h.transpose
  have hRkX := ht.leftMult_props.2.2.1 _ ⟨⟨Xᵀ, ⟨X, hX, rfl⟩⟩, rfl⟩
  let bMt := Module.finBasisOfFinrankEq ℂ
    ((S.map (transposeMatLM d)) ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) rfl
  let bTt := Module.finBasisOfFinrankEq ℂ
    ((S.map (transposeMatLM d)) ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) ht.hT4
  have hLe : ((S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)).map
      (LinearMap.mulRight ℂ X)).map (transposeMatLM d) ≤
      (LinearMap.range (ht.leftMult ⟨Xᵀ, ⟨X, hX, rfl⟩⟩).mulVecLin).map
      (((S.map (transposeMatLM d)) ^ (q + 1)).subtype.comp bTt.equivFun.symm.toLinearMap) := by
    rintro _ ⟨_, ⟨Y, hYM, rfl⟩, rfl⟩
    have hYt : Yᵀ ∈ (S.map (transposeMatLM d)) ^ q := by
      rw [pow_map_transposeMatLM]; exact ⟨Y, hYM, rfl⟩
    refine ⟨bTt.equivFun ⟨Xᵀ * Yᵀ,
        (pow_succ' (S.map (transposeMatLM d)) q).symm ▸ mul_mem_mul ⟨X, hX, rfl⟩ hYt⟩,
      ⟨bMt.equivFun ⟨Yᵀ, hYt⟩, ?_⟩, ?_⟩
    · change ht.leftMult ⟨Xᵀ, ⟨X, hX, rfl⟩⟩ *ᵥ bMt.equivFun ⟨Yᵀ, hYt⟩ = _
      rw [ht.leftMult_mulVec, bMt.equivFun.symm_apply_apply]
    · change (bTt.equivFun.symm (bTt.equivFun _)).1 = (Y * X)ᵀ
      rw [bTt.equivFun.symm_apply_apply]; exact (Matrix.transpose_mul Y X).symm
  have hEq := (Submodule.equivMapOfInjective (transposeMatLM d) (transposeMatLM_inj d)
    ((S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)).map
      (LinearMap.mulRight ℂ X))).symm.finrank_eq
  rw [← hEq]
  exact (finrank_mono hLe).trans ((Submodule.finrank_map_le _ _).trans hRkX)

private lemma CounterEx5.elim_comp_one {d q : ℕ} {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (h : CounterEx5 S q) {V : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (hVM : V ≤ S ^ q)
    (hV3 : 3 ≤ finrank ℂ V) {C : Matrix (Fin d) (Fin d) ℂ} (hCne : C ≠ 0)
    (hSV : ∀ X ∈ S, ∀ Y ∈ V, X * Y ∈ ℂ ∙ C) : False := by
  have hInjOnV {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ S) (hCX : C * X ≠ 0) :
      V ⊓ LinearMap.ker (LinearMap.mulRight ℂ X) = ⊥ :=
    eq_bot_iff.mpr fun Y ⟨hYV, hYX⟩ => by
    change Y * X = 0 at hYX; by_contra hYne
    obtain ⟨Z, hZS, hZYne⟩ := pow_mul_ne_zero_of_irreducible h.hd h.hIrr 1 hYne
    rw [pow_one] at hZS
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hSV Z hZS Y hYV)
    have hc0 : c ≠ 0 := fun h0 => hZYne (by rw [← hc, h0, zero_smul])
    exact hCX ((smul_eq_zero.mp (show c • (C * X) = 0 by
      rw [← Matrix.smul_mul, hc, Matrix.mul_assoc, hYX, Matrix.mul_zero])).resolve_left hc0)
  obtain ⟨X₀, hX₀S, hCX₀⟩ := mul_pow_ne_zero_of_irreducible h.hd h.hIrr 1 hCne
  rw [pow_one] at hX₀S
  have hVX₀le : V.map (LinearMap.mulRight ℂ X₀) ≤ S ^ (q + 1) := by
    rintro _ ⟨Y, hYV, rfl⟩; exact (pow_succ S q).symm ▸ mul_mem_mul (hVM hYV) hX₀S
  have hVX₀dim : finrank ℂ (V.map (LinearMap.mulRight ℂ X₀)) = finrank ℂ V := by
    have hr := Submodule.finrank_map_add_finrank_inf_ker (LinearMap.mulRight ℂ X₀) V
    rw [hInjOnV hX₀S hCX₀, finrank_bot, add_zero] at hr; exact hr
  by_cases hV4 : 4 ≤ finrank ℂ V
  · have hVeqT : V.map (LinearMap.mulRight ℂ X₀) = S ^ (q + 1) :=
      Submodule.eq_of_le_of_finrank_eq
        hVX₀le (by have := finrank_mono hVX₀le; have := h.hT4; omega)
    have hPowLe : S ^ (q + 2) ≤ ℂ ∙ (C * X₀) := by
      rw [show q + 2 = (q + 1) + 1 by omega, pow_succ']
      refine Submodule.mul_le.mpr fun Z hZS t ht => ?_
      obtain ⟨Y, hYV, hYX₀⟩ := Submodule.mem_map.mp (hVeqT.symm ▸ ht)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hSV Z hZS Y hYV)
      exact Submodule.mem_span_singleton.mpr ⟨c, by
        rw [← Matrix.smul_mul, hc, Matrix.mul_assoc]; exact congrArg (Z * ·) hYX₀⟩
    have hge4 := h.hPow4 (q + 2) (Nat.succ_pos _)
    have hle1 := (finrank_mono hPowLe).trans_eq (finrank_span_singleton hCX₀)
    omega
  · have hVeq3 : finrank ℂ V = 3 := by omega
    let U : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) := V * S
    have hUT : U ≤ S ^ (q + 1) := (pow_succ S q).symm ▸
      Submodule.mul_le.mpr fun Y hYV Z hZS => mul_mem_mul (hVM hYV) hZS
    have hVX₀U : V.map (LinearMap.mulRight ℂ X₀) ≤ U := by
      rintro _ ⟨Y, hYV, rfl⟩; exact mul_mem_mul hYV hX₀S
    have hUge3 : 3 ≤ finrank ℂ U := by rw [← hVeq3, ← hVX₀dim]; exact finrank_mono hVX₀U
    have hUle4 : finrank ℂ U ≤ 4 := (finrank_mono hUT).trans_eq h.hT4
    rcases (by omega : finrank ℂ U = 4 ∨ finrank ℂ U = 3) with hU4 | hU3
    · have hUeqT : U = S ^ (q + 1) := Submodule.eq_of_le_of_finrank_eq hUT (by rw [hU4, h.hT4])
      obtain ⟨i₀, j₀, hCij⟩ : ∃ i₀ j₀ : Fin d, C i₀ j₀ ≠ 0 :=
        by_contra fun hn => hCne (Matrix.ext (by push Not at hn; exact hn))
      let η : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ :=
        ⟨⟨fun Z => Z i₀ j₀ / C i₀ j₀, fun _ _ => by simp [add_div]⟩,
          fun _ _ => by simp [mul_div_assoc]⟩
      let bV := Module.finBasisOfFinrankEq ℂ V hVeq3
      let ev : S →ₗ[ℂ] (Fin 3 → ℂ) :=
        ⟨⟨fun X i => η (X.1 * (bV i).1),
            fun _ _ => funext fun i => by simp [Matrix.add_mul]⟩,
          fun _ _ => funext fun i => by simp⟩
      obtain ⟨X₁, hX₁ker, hX₁ne⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker ev)
        fun hbot => by
          have hr := LinearMap.finrank_range_add_finrank_ker ev
          have hle3 : finrank ℂ (LinearMap.range ev) ≤ 3 := by
            simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range ev)
          rw [hbot, finrank_bot, add_zero] at hr; have := h.hS5; omega
      have hX₁V : ∀ Y ∈ V, X₁.1 * Y = 0 := fun Y hYV => by
        have hYsum : Y = ∑ i : Fin 3, bV.repr ⟨Y, hYV⟩ i • (bV i).1 := by
          have h1 := congrArg Subtype.val (bV.sum_repr ⟨Y, hYV⟩).symm
          rwa [Submodule.coe_sum] at h1
        rw [hYsum, Matrix.mul_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hSV X₁.1 X₁.2 (bV i).1 (bV i).2)
        have h0 : η (X₁.1 * (bV i).1) = 0 := congrFun (LinearMap.mem_ker.mp hX₁ker) i
        have hc0 : c = 0 := by rw [← hc, map_smul, show η C = 1 by simp [η, div_self hCij],
          smul_eq_mul, mul_one] at h0; exact h0
        rw [Matrix.mul_smul, ← hc, hc0, zero_smul, smul_zero]
      have hX₁T : S ^ (q + 1) ≤ LinearMap.ker (LinearMap.mulLeft ℂ X₁.1) :=
        hUeqT ▸ Submodule.mul_le.mpr fun Y hYV Z _ => LinearMap.mem_ker.mpr <| by
          change X₁.1 * (Y * Z) = 0; rw [← Matrix.mul_assoc, hX₁V Y hYV, Matrix.zero_mul]
      obtain ⟨t, htT, htne⟩ := mul_pow_ne_zero_of_irreducible h.hd h.hIrr (q + 1)
        (show X₁.1 ≠ 0 from fun h0 => hX₁ne (Subtype.ext h0))
      exact htne (LinearMap.mem_ker.mp (hX₁T htT))
    · have hMXU {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ S) (hCX : C * X ≠ 0) :
          (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)).map
            (LinearMap.mulRight ℂ X) = U := by
        have hVXU : V.map (LinearMap.mulRight ℂ X) ≤ U := by
          rintro _ ⟨Y, hYV, rfl⟩; exact mul_mem_mul hYV hX
        have hVXdim : finrank ℂ (V.map (LinearMap.mulRight ℂ X)) = 3 := by
          have hr := Submodule.finrank_map_add_finrank_inf_ker (LinearMap.mulRight ℂ X) V
          rw [hInjOnV hX hCX, finrank_bot, add_zero, hVeq3] at hr; exact hr
        have hVeqU : V.map (LinearMap.mulRight ℂ X) = U :=
          Submodule.eq_of_le_of_finrank_eq hVXU (by rw [hVXdim, hU3])
        have hUMX : U ≤ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)).map
            (LinearMap.mulRight ℂ X) := hVeqU ▸ Submodule.map_mono hVM
        exact (Submodule.eq_of_le_of_finrank_eq hUMX (by
          have hle := h.finrank_mulRight_le_three hX; have hge := finrank_mono hUMX; omega)).symm
      have hTleU : S ^ (q + 1) ≤ U :=
        (pow_succ S q).symm ▸ Submodule.mul_le.mpr fun Y hYM X hXS => by
          by_cases hCX : C * X ≠ 0
          · exact hMXU hXS hCX ▸ ⟨Y, hYM, rfl⟩
          · push Not at hCX
            have hCX' : C * (X₀ + X) ≠ 0 := by rwa [Matrix.mul_add, hCX, add_zero]
            have h1 : Y * (X₀ + X) ∈ U := hMXU (S.add_mem hX₀S hXS) hCX' ▸ ⟨Y, hYM, rfl⟩
            have h2 : Y * X₀ ∈ U := hMXU hX₀S hCX₀ ▸ ⟨Y, hYM, rfl⟩
            simpa [Matrix.mul_add] using U.sub_mem h1 h2
      have h4le3 := finrank_mono hTleU; rw [h.hT4, hU3] at h4le3; omega

/-- Elimination of `(n - 1, 2)`-compression at a minimal dimension-five counterexample: no
codimension-`1` subspace `V ≤ S ^ q` can be mapped by `S` into a `2`-dimensional subspace
`W ≤ S ^ (q + 1)`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem elim_comp_pred_two_of_pow_four {d q : ℕ} {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hS5 : 5 ≤ finrank ℂ S)
    (hM5 : 5 ≤ finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))
    (hT4 : finrank ℂ (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) = 4)
    {V W : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (hVM : V ≤ S ^ q)
    (hVdim : finrank ℂ V = finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) - 1)
    (hWdim : finrank ℂ W = 2) (hSVW : ∀ X ∈ S, ∀ Y ∈ V, X * Y ∈ W) : False := by
  have h := CounterEx5.of_data hd hq hIrr hS5 hM5 hT4
  let ΦR : S →ₗ[ℂ] (W →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :=
    ⟨⟨fun X => ⟨⟨fun w => w.1 * X.1, fun _ _ => Matrix.add_mul _ _ _⟩,
        fun _ _ => Matrix.smul_mul _ _ _⟩,
      fun _ _ => LinearMap.ext fun _ => by simp [Matrix.mul_add]⟩,
      fun _ _ => LinearMap.ext fun _ => by simp⟩
  have hRank1 (X : S) : finrank ℂ (LinearMap.range (ΦR X)) ≤ 1 := by
    obtain ⟨Y₀, ⟨hY₀V, hY₀X⟩, hY₀ne⟩ :
        ∃ Y₀ ∈ V ⊓ LinearMap.ker (LinearMap.mulRight ℂ X.1), Y₀ ≠ 0 := by
      by_contra hbot; push Not at hbot
      have hInf : V ⊓ LinearMap.ker (LinearMap.mulRight ℂ X.1) = ⊥ :=
        eq_bot_iff.mpr fun y hy => hbot y hy
      have hr := Submodule.finrank_map_add_finrank_inf_ker (LinearMap.mulRight ℂ X.1) V
      rw [hInf, finrank_bot, add_zero] at hr
      have hVXT : V.map (LinearMap.mulRight ℂ X.1) ≤ S ^ (q + 1) := by
        rintro _ ⟨Y, hYV, rfl⟩; exact (pow_succ S q).symm ▸ mul_mem_mul (hVM hYV) X.2
      have hle4 := (finrank_mono hVXT).trans_eq h.hT4
      have hVeqT : V.map (LinearMap.mulRight ℂ X.1) = S ^ (q + 1) :=
        Submodule.eq_of_le_of_finrank_eq hVXT (by omega)
      have hPowLe : S ^ (q + 2) ≤ W.map (LinearMap.mulRight ℂ X.1) := by
        rw [show q + 2 = (q + 1) + 1 by omega, pow_succ']
        refine Submodule.mul_le.mpr fun Z hZS t ht => ?_
        obtain ⟨Y, hYV, hYX⟩ := Submodule.mem_map.mp (hVeqT.symm ▸ ht)
        change Y * X.1 = t at hYX
        exact ⟨Z * Y, hSVW Z hZS Y hYV, by
          change (Z * Y) * X.1 = Z * t; rw [Matrix.mul_assoc, hYX]⟩
      have hge4 := h.hPow4 (q + 2) (Nat.succ_pos _)
      have hle2 := (finrank_mono hPowLe).trans ((Submodule.finrank_map_le _ _).trans_eq hWdim)
      omega
    change Y₀ * X.1 = 0 at hY₀X
    obtain ⟨Z, hZS, hZY₀ne⟩ := pow_mul_ne_zero_of_irreducible h.hd h.hIrr 1 hY₀ne
    rw [pow_one] at hZS
    let w₀ : W := ⟨Z * Y₀, hSVW Z hZS Y₀ hY₀V⟩
    have hKer1 : 1 ≤ finrank ℂ (LinearMap.ker (ΦR X)) := by
      rw [← finrank_span_singleton (K := ℂ)
        (show w₀ ≠ 0 from fun h0 => hZY₀ne (congrArg (·.1) h0))]
      exact finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (LinearMap.mem_ker.mpr <| by
          change (Z * Y₀) * X.1 = 0; rw [Matrix.mul_assoc, hY₀X, Matrix.mul_zero])))
    have hr := LinearMap.finrank_range_add_finrank_ker (ΦR X); omega
  obtain ⟨D, hDne, hWD⟩ :
      ∃ D : Matrix (Fin d) (Fin d) ℂ,
        D ≠ 0 ∧ ∀ X ∈ S, ∀ w ∈ W, w * X ∈ ℂ ∙ D := by
    rcases rank_le_one_dichotomy_linearMap (LinearMap.range ΦR)
        (by rintro _ ⟨X, rfl⟩; exact hRank1 X) with ⟨D, hDne, hImg⟩ | ⟨K, hK, hKer⟩
    · exact ⟨D, hDne, fun X hX w hw =>
        hImg (ΦR ⟨X, hX⟩) ⟨⟨X, hX⟩, rfl⟩ ⟨⟨w, hw⟩, rfl⟩⟩
    · exfalso
      obtain ⟨w, hwK, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := K)
        fun hbot => by rw [hbot, finrank_bot] at hK; omega
      obtain ⟨X, hXS, hwX⟩ := mul_pow_ne_zero_of_irreducible h.hd h.hIrr 1
        (show w.1 ≠ 0 from fun h0 => hwne (Subtype.ext h0))
      rw [pow_one] at hXS; exact hwX (hKer (ΦR ⟨X, hXS⟩) ⟨⟨X, hXS⟩, rfl⟩ w hwK)
  obtain ⟨i₀, j₀, hDij⟩ : ∃ i₀ j₀ : Fin d, D i₀ j₀ ≠ 0 :=
    by_contra fun hn => hDne (Matrix.ext (by push Not at hn; exact hn))
  let η : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ :=
    ⟨⟨fun Z => Z i₀ j₀ / D i₀ j₀, fun _ _ => by simp [add_div]⟩,
      fun _ _ => by simp [mul_div_assoc]⟩
  let bW := Module.finBasisOfFinrankEq ℂ W hWdim
  let evW : S →ₗ[ℂ] (Fin 2 → ℂ) :=
    ⟨⟨fun X i => η ((bW i).1 * X.1), fun _ _ => funext fun i => by simp [Matrix.mul_add]⟩,
      fun _ _ => funext fun i => by simp⟩
  let S₀ : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) := (LinearMap.ker evW).map S.subtype
  have hS₀S : S₀ ≤ S := by rintro _ ⟨X, _, rfl⟩; exact X.2
  have hS₀dim : 3 ≤ finrank ℂ S₀ := by
    have hEq : finrank ℂ S₀ = finrank ℂ (LinearMap.ker evW) :=
      (Submodule.equivMapOfInjective S.subtype Subtype.val_injective
        (LinearMap.ker evW)).symm.finrank_eq
    have hr := LinearMap.finrank_range_add_finrank_ker evW
    have hle2 : finrank ℂ (LinearMap.range evW) ≤ 2 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range evW)
    omega
  have hWS₀ : ∀ w ∈ W, ∀ X ∈ S₀, w * X = 0 := fun w hw X hXS₀ => by
    obtain ⟨X', hX'ker, rfl⟩ := Submodule.mem_map.mp hXS₀
    have hwSum : w = ∑ i : Fin 2, bW.repr ⟨w, hw⟩ i • (bW i).1 := by
      have h1 := congrArg Subtype.val (bW.sum_repr ⟨w, hw⟩).symm
      rwa [Submodule.coe_sum] at h1
    rw [hwSum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hWD X'.1 X'.2 (bW i).1 (bW i).2)
    have h0 : η ((bW i).1 * X'.1) = 0 := congrFun (LinearMap.mem_ker.mp hX'ker) i
    have hc0 : c = 0 := by rw [← hc, map_smul, show η D = 1 by simp [η, div_self hDij],
      smul_eq_mul, mul_one] at h0; exact h0
    change (bW.repr ⟨w, hw⟩ i • (bW i).1) * X'.1 = 0
    rw [Matrix.smul_mul, ← hc, hc0, zero_smul, smul_zero]
  have hVS₀ : ∀ Y ∈ V, ∀ X ∈ S₀, Y * X = 0 :=
    fun Y hYV X hXS₀ => by_contra fun hne => by
    obtain ⟨Z, hZS, hZYX⟩ := pow_mul_ne_zero_of_irreducible h.hd h.hIrr 1 hne
    rw [pow_one] at hZS
    exact hZYX (by rw [← Matrix.mul_assoc]; exact hWS₀ (Z * Y) (hSVW Z hZS Y hYV) X hXS₀)
  have hSupM {Y : Matrix (Fin d) (Fin d) ℂ} (hYM : Y ∈ S ^ q) (hYV : Y ∉ V) :
      V ⊔ ℂ ∙ Y = S ^ q := by
    have hle : V ⊔ ℂ ∙ Y ≤ S ^ q :=
      sup_le hVM (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hYM))
    have hInf : V ⊓ ℂ ∙ Y = ⊥ := eq_bot_iff.mpr fun z ⟨hzV, hzY⟩ => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hzY
      by_cases hc : c = 0; · simp [hc]
      · exfalso; exact hYV (by simpa [hc] using V.smul_mem c⁻¹ hzV)
    have hY0 : Y ≠ 0 := fun h0 => hYV (h0 ▸ V.zero_mem)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq V (ℂ ∙ Y)
    rw [hInf, finrank_bot, add_zero, finrank_span_singleton hY0, hVdim] at hdim
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hq1 : (q - 1) + 1 = q := by omega
  have hSpM : S * S ^ (q - 1) = S ^ q := by rw [← pow_succ', hq1]
  have hMpS : S ^ (q - 1) * S = S ^ q := by rw [← pow_succ, hq1]
  by_cases hSub : S ^ (q - 1) * S₀ ≤ V
  · obtain ⟨Y₁, hY₁M, hY₁V⟩ : ∃ Y₁ ∈ S ^ q, Y₁ ∉ V := by
      by_contra hn; push Not at hn
      have hEq : V = S ^ q := le_antisymm hVM hn; rw [hEq] at hVdim; omega
    have hInj : S₀ ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Y₁) = ⊥ :=
      eq_bot_iff.mpr fun X ⟨hXS₀, hY₁X⟩ => by
        change Y₁ * X = 0 at hY₁X; by_contra hXne
        obtain ⟨Y, hYM, hYXne⟩ := pow_mul_ne_zero_of_irreducible h.hd h.hIrr q hXne
        rw [← hSupM hY₁M hY₁V] at hYM
        obtain ⟨v, hvV, z, hzY₁, rfl⟩ := Submodule.mem_sup.mp hYM
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hzY₁
        exact hYXne (by
          rw [Matrix.add_mul, hVS₀ v hvV X hXS₀, zero_add, Matrix.smul_mul, hY₁X, smul_zero])
    have hMapLe : S₀.map (LinearMap.mulLeft ℂ Y₁) ≤ W := by
      rintro _ ⟨X, hXS₀, rfl⟩
      have hMem : Y₁ * X ∈ S * (S ^ (q - 1) * S₀) := by
        rw [← mul_assoc, hSpM]; exact mul_mem_mul hY₁M hXS₀
      exact (Submodule.mul_le.mpr hSVW)
        (Submodule.mul_le.mpr (fun a ha b hb => mul_mem_mul ha (hSub hb)) hMem)
    have hr := Submodule.finrank_map_add_finrank_inf_ker (LinearMap.mulLeft ℂ Y₁) S₀
    rw [hInj, finrank_bot, add_zero] at hr
    have hle2 := (finrank_mono hMapLe).trans_eq hWdim; omega
  · obtain ⟨B, hBq, X₀, hX₀S₀, hBX₀V⟩ :
        ∃ B ∈ S ^ (q - 1), ∃ X₀ ∈ S₀, B * X₀ ∉ V := by
      by_contra hn; push Not at hn; exact hSub (Submodule.mul_le.mpr hn)
    let Ys := B * X₀
    have hYsM : Ys ∈ S ^ q := hMpS ▸ mul_mem_mul hBq (hS₀S hX₀S₀)
    have hTle : S ^ (q + 1) ≤ W ⊔ ℂ ∙ (Ys * X₀) :=
      (pow_succ' S q).symm ▸ Submodule.mul_le.mpr fun Z hZS Y hYM => by
        rw [← hSupM hYsM hBX₀V] at hYM
        obtain ⟨v, hvV, z, hzYs, rfl⟩ := Submodule.mem_sup.mp hYM
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hzYs
        have hZB : Z * B ∈ S ^ q := hSpM ▸ mul_mem_mul hZS hBq
        rw [← hSupM hYsM hBX₀V] at hZB
        obtain ⟨v', hv'V, z', hz'Ys, hZBeq⟩ := Submodule.mem_sup.mp hZB
        obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.mp hz'Ys
        have hZYs : Z * Ys = c' • (Ys * X₀) := by
          change Z * (B * X₀) = c' • (Ys * X₀)
          rw [← Matrix.mul_assoc, ← hZBeq, Matrix.add_mul,
            hVS₀ v' hv'V X₀ hX₀S₀, zero_add, Matrix.smul_mul]
        rw [Matrix.mul_add, Matrix.mul_smul, hZYs, smul_smul]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (hSVW Z hZS v hvV))
          (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨c * c', rfl⟩))
    have hle3 :
        finrank ℂ (W ⊔ ℂ ∙ (Ys * X₀) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) ≤ 3 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (ℂ ∙ (Ys * X₀))
      have h2 : finrank ℂ (ℂ ∙ (Ys * X₀)) ≤ 1 := by
        by_cases h0 : Ys * X₀ = 0
        · rw [h0, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; exact Nat.zero_le 1
        · rw [finrank_span_singleton h0]
      omega
    have h4le3 := (finrank_mono hTle).trans hle3; rw [h.hT4] at h4le3; omega

/-! ## Section 3: Reduction to `IsRowBorderedSkewThreeRect` and its left/right consequences -/

private lemma CounterEx5.isRowBorderedSkewThreeRect {d q : ℕ}
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (h : CounterEx5 S q) :
    IsRowBorderedSkewThreeRect (LinearMap.range h.leftMult) := by
  let bM := Module.finBasisOfFinrankEq ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) rfl
  let bT := Module.finBasisOfFinrankEq ℂ
    (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) h.hT4
  obtain ⟨hNoR, hNoL, hRank, hDim5⟩ := h.leftMult_props
  have liftComp {a b : ℕ}
      (hC : ∃ (V' : Submodule ℂ
          (Fin (finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) → ℂ))
        (W' : Submodule ℂ (Fin 4 → ℂ)), finrank ℂ V' = a ∧ finrank ℂ W' = b ∧
          ∀ A ∈ LinearMap.range h.leftMult, ∀ v ∈ V', A *ᵥ v ∈ W') :
      ∃ (V W : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)),
        V ≤ S ^ q ∧ W ≤ S ^ (q + 1) ∧ finrank ℂ V = a ∧ finrank ℂ W = b ∧
        ∀ X ∈ S, ∀ Y ∈ V, X * Y ∈ W := by
    obtain ⟨V', W', hV', hW', hM⟩ := hC
    let fM := (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)).subtype.comp
      bM.equivFun.symm.toLinearMap
    let fT := (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)).subtype.comp
      bT.equivFun.symm.toLinearMap
    refine ⟨V'.map fM, W'.map fT, by rintro _ ⟨v, _, rfl⟩; exact (bM.equivFun.symm v).2,
      by rintro _ ⟨w, _, rfl⟩; exact (bT.equivFun.symm w).2,
      (Submodule.equivMapOfInjective fM (Subtype.val_injective.comp bM.equivFun.symm.injective)
        V').symm.finrank_eq.trans hV',
      (Submodule.equivMapOfInjective fT (Subtype.val_injective.comp bT.equivFun.symm.injective)
        W').symm.finrank_eq.trans hW', ?_⟩
    rintro X hX _ ⟨v, hvV', rfl⟩
    refine ⟨h.leftMult ⟨X, hX⟩ *ᵥ v, hM _ ⟨⟨X, hX⟩, rfl⟩ v hvV', ?_⟩
    change (bT.equivFun.symm (h.leftMult ⟨X, hX⟩ *ᵥ v)).1 = X * (bM.equivFun.symm v).1
    rw [h.leftMult_mulVec ⟨X, hX⟩ v, bT.equivFun.symm_apply_apply]
  rcases rank_le_three_four_by_ge_five_classification h.hM5 (LinearMap.range h.leftMult)
      hNoR hNoL hRank hDim5 with h1 | h2 | h3 | h4
  · exfalso; obtain ⟨V, W, hVM, _, hV, hW, hSVW⟩ := liftComp h1
    obtain ⟨C, hCW, hCne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W)
      fun hbot => by rw [hbot, finrank_bot] at hW; omega
    have hWeq : ℂ ∙ C = W := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hCW))
      (by rw [finrank_span_singleton hCne, hW])
    exact h.elim_comp_one hVM (by have := h.hM5; omega) hCne
      fun X hX Y hY => hWeq.symm ▸ hSVW X hX Y hY
  · exfalso; obtain ⟨V, W, hVM, _, hV, hW, hSVW⟩ := liftComp h2
    obtain ⟨C, hCW, hCne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W)
      fun hbot => by rw [hbot, finrank_bot] at hW; omega
    have hWeq : ℂ ∙ C = W := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hCW))
      (by rw [finrank_span_singleton hCne, hW])
    exact h.elim_comp_one hVM (by have := h.hM5; omega) hCne
      fun X hX Y hY => hWeq.symm ▸ hSVW X hX Y hY
  · exfalso; obtain ⟨V, W, hVM, _, hV, hW, hSVW⟩ := liftComp h3
    exact elim_comp_pred_two_of_pow_four h.hd h.hq h.hIrr h.hS5 h.hM5 h.hT4 hVM hV hW hSVW
  · exact h4

/-- At a minimal dimension-five counterexample (`dim(S ^ q) ≥ 5`, `dim(S ^ (q + 1)) = 4`), the
left-multiplication reduction to `IsRowBorderedSkewThreeRect` yields a subspace `S₁ ≤ S` of
dimension at least `2` and a nonzero matrix `C₀` such that `X * Y ∈ ℂ ∙ C₀` for all `X ∈ S₁`
and `Y ∈ S ^ q`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_rank_one_left_subspace_of_pow_four {d q : ℕ}
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hS5 : 5 ≤ finrank ℂ S)
    (hM5 : 5 ≤ finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))
    (hT4 : finrank ℂ (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) = 4) :
    ∃ (S₁ : Submodule ℂ S) (C₀ : Matrix (Fin d) (Fin d) ℂ),
      2 ≤ finrank ℂ S₁ ∧ C₀ ≠ 0 ∧
      ∀ X ∈ S₁, ∀ Y ∈ S ^ q, X.1 * Y ∈ ℂ ∙ C₀ := by
  have h := CounterEx5.of_data hd hq hIrr hS5 hM5 hT4
  let bM := Module.finBasisOfFinrankEq ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) rfl
  let bT := Module.finBasisOfFinrankEq ℂ
    (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) h.hT4
  obtain ⟨hn3, PL, QL, ⟨⟨PL, PLi, hPLi, hPiL⟩, rfl⟩,
    ⟨⟨QL, QLi, hQLi, hQiL⟩, rfl⟩, hFormL, _⟩ := h.isRowBorderedSkewThreeRect
  let projL : S →ₗ[ℂ] (Fin 3 → ℂ) :=
    ⟨⟨fun X => ![(PL * h.leftMult X * QL) 3 ⟨1, by omega⟩,
        (PL * h.leftMult X * QL) 3 ⟨2, by omega⟩, (PL * h.leftMult X * QL) 1 ⟨1, by omega⟩],
      fun _ _ => funext fun i => by fin_cases i <;> simp [Matrix.mul_add, Matrix.add_mul]⟩,
      fun _ _ => funext fun i => by fin_cases i <;> simp [Matrix.mul_smul, Matrix.smul_mul]⟩
  let C₀ : Matrix (Fin d) (Fin d) ℂ := (bT.equivFun.symm (PLi *ᵥ Pi.single 0 1)).1
  refine ⟨LinearMap.ker projL, C₀, ?_, fun h0 => ?_, fun X hXS₁ Y hYM => ?_⟩
  · have hr := LinearMap.finrank_range_add_finrank_ker projL
    have hle3 : finrank ℂ (LinearMap.range projL) ≤ 3 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range projL)
    omega
  · have hv : PLi *ᵥ (Pi.single 0 1 : Fin 4 → ℂ) = 0 := by
      rw [← bT.equivFun.apply_symm_apply (PLi *ᵥ Pi.single 0 1),
        show bT.equivFun.symm (PLi *ᵥ Pi.single 0 1) = 0 from Subtype.ext h0, map_zero]
    have h1 := congrFun (congrArg (PL *ᵥ ·) hv) 0
    rw [Matrix.mulVec_mulVec, hPLi, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simp at h1)
  · have hpk := congrFun (LinearMap.mem_ker.mp hXS₁)
    have h31 : (PL * h.leftMult X * QL) 3 ⟨1, by omega⟩ = 0 := hpk 0
    have h32 : (PL * h.leftMult X * QL) 3 ⟨2, by omega⟩ = 0 := hpk 1
    have h11 : (PL * h.leftMult X * QL) 1 ⟨1, by omega⟩ = 0 := hpk 2
    obtain ⟨hZ, h10, h20, h22, h12, h21, h30⟩ := hFormL (h.leftMult X) ⟨X, rfl⟩
    have hRowGe1 (i : Fin 4) (hi : 1 ≤ (i : ℕ)) (j : Fin (finrank ℂ (S ^ q :
        Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))) : (PL * h.leftMult X * QL) i j = 0 := by
      by_cases hj : 3 ≤ (j : ℕ); · exact hZ i j hi hj
      · rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2) with hj' | hj' | hj'
        · rw [show j = ⟨0, by omega⟩ from Fin.ext hj']
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢
          · omega
          · rw [h10, h32]
          · rw [h20, h31, neg_zero]
          · exact h30
        · rw [show j = ⟨1, by omega⟩ from Fin.ext hj']
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢
          · omega
          · exact h11
          · exact h21
          · exact h31
        · rw [show j = ⟨2, by omega⟩ from Fin.ext hj']
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢
          · omega
          · exact h12
          · rw [← h22, h11]
          · exact h32
    let u := QLi *ᵥ bM.equivFun ⟨Y, hYM⟩
    let c := ((PL * h.leftMult X * QL) *ᵥ u) 0
    have hEqVec : (PL * h.leftMult X * QL) *ᵥ u = c • Pi.single 0 1 := funext fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul, mul_one, mul_zero, Fin.reduceEq, ↓reduceIte,
        Matrix.mulVec, dotProduct]
      · rfl
      · exact Finset.sum_eq_zero fun j _ => by rw [hRowGe1 1 (by omega) j, zero_mul]
      · exact Finset.sum_eq_zero fun j _ => by rw [hRowGe1 2 (by omega) j, zero_mul]
      · exact Finset.sum_eq_zero fun j _ => by rw [hRowGe1 3 (by omega) j, zero_mul]
    have hΦY : h.leftMult X *ᵥ bM.equivFun ⟨Y, hYM⟩ = c • (PLi *ᵥ Pi.single 0 1) := by
      have h1 := congrArg (PLi *ᵥ ·) hEqVec
      simpa [u, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc PLi PL, hPiL, hQLi,
        Matrix.mulVec_smul] using h1
    rw [h.leftMult_mulVec X (bM.equivFun ⟨Y, hYM⟩), bM.equivFun.symm_apply_apply] at hΦY
    have hEqC := congrArg (fun v => (bT.equivFun.symm v).1) hΦY
    rw [bT.equivFun.symm_apply_apply, map_smul] at hEqC
    exact Submodule.mem_span_singleton.mpr ⟨c, hEqC.symm⟩

/-- At a minimal dimension-five counterexample (`dim(S ^ q) ≥ 5`, `dim(S ^ (q + 1)) = 4`),
applying the `IsRowBorderedSkewThreeRect` reduction to `Sᵀ` yields a surjective map
`projR : S → ℂ³` and a projection `π : S ^ (q + 1) → ℂ³` such that for every `Z ∈ S`, all three
columns `![projR Z 1, -projR Z 0, 0]`, `![projR Z 2, 0, projR Z 0]`, `![0, projR Z 2, projR Z 1]`
are realized as `π (Y * Z)` for elements `Y ∈ S ^ q`. Source context: arXiv:1708.00029,
Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_skew_three_col_proj_of_pow_four {d q : ℕ}
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hS5 : 5 ≤ finrank ℂ S)
    (hM5 : 5 ≤ finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))
    (hT4 : finrank ℂ (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) = 4) :
    ∃ (projR : S →ₗ[ℂ] (Fin 3 → ℂ))
      (π : (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) →ₗ[ℂ] (Fin 3 → ℂ)),
      LinearMap.range projR = ⊤ ∧
      ∀ Z : S,
        (∃ (Y : Matrix (Fin d) (Fin d) ℂ) (hY : Y ∈ S ^ q),
          π ⟨Y * Z.1, (pow_succ S q).symm ▸ mul_mem_mul hY Z.2⟩ =
            ![projR Z 1, -projR Z 0, 0]) ∧
        (∃ (Y : Matrix (Fin d) (Fin d) ℂ) (hY : Y ∈ S ^ q),
          π ⟨Y * Z.1, (pow_succ S q).symm ▸ mul_mem_mul hY Z.2⟩ =
            ![projR Z 2, 0, projR Z 0]) ∧
        (∃ (Y : Matrix (Fin d) (Fin d) ℂ) (hY : Y ∈ S ^ q),
          π ⟨Y * Z.1, (pow_succ S q).symm ▸ mul_mem_mul hY Z.2⟩ =
            ![0, projR Z 2, projR Z 1]) := by
  have ht := (CounterEx5.of_data hd hq hIrr hS5 hM5 hT4).transpose
  let bMt := Module.finBasisOfFinrankEq ℂ
    ((S.map (transposeMatLM d)) ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) rfl
  let bTt := Module.finBasisOfFinrankEq ℂ
    ((S.map (transposeMatLM d)) ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) ht.hT4
  obtain ⟨hn3', PR, QR, ⟨⟨PR, PRi, _, _⟩, rfl⟩,
    ⟨⟨QR, QRi, _, _⟩, rfl⟩, hFormR, hSurjR⟩ := ht.isRowBorderedSkewThreeRect
  let liftT : S →ₗ[ℂ] S.map (transposeMatLM d) :=
    ⟨⟨fun Z => ⟨Z.1ᵀ, ⟨Z.1, Z.2, rfl⟩⟩,
        fun _ _ => Subtype.ext (Matrix.transpose_add _ _)⟩,
      fun _ _ => Subtype.ext (Matrix.transpose_smul _ _)⟩
  let ΦR := ht.leftMult.comp liftT
  let projR : S →ₗ[ℂ] (Fin 3 → ℂ) :=
    ⟨⟨fun Z => ![(PR * ΦR Z * QR) 3 ⟨1, by omega⟩, (PR * ΦR Z * QR) 3 ⟨2, by omega⟩,
        (PR * ΦR Z * QR) 1 ⟨1, by omega⟩],
      fun _ _ => funext fun i => by fin_cases i <;> simp [Matrix.mul_add, Matrix.add_mul]⟩,
      fun _ _ => funext fun i => by fin_cases i <;> simp [Matrix.mul_smul, Matrix.smul_mul]⟩
  let π : (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) →ₗ[ℂ] (Fin 3 → ℂ) :=
    ⟨⟨fun t k => (PR *ᵥ bTt.equivFun ⟨t.1ᵀ, by
          rw [pow_map_transposeMatLM]; exact ⟨t.1, t.2, rfl⟩⟩) k.succ,
      fun x y => funext fun k => by
        have hEq : (⟨(x + y).1ᵀ,
              by rw [pow_map_transposeMatLM]; exact ⟨_, (x + y).2, rfl⟩⟩ :
            ((S.map (transposeMatLM d)) ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) =
            ⟨x.1ᵀ, by rw [pow_map_transposeMatLM]; exact ⟨x.1, x.2, rfl⟩⟩ +
            ⟨y.1ᵀ, by rw [pow_map_transposeMatLM]; exact ⟨y.1, y.2, rfl⟩⟩ :=
          Subtype.ext (Matrix.transpose_add _ _)
        rw [hEq, map_add, Matrix.mulVec_add]; rfl⟩,
      fun c x => funext fun k => by
        have hEq : (⟨(c • x).1ᵀ,
              by rw [pow_map_transposeMatLM]; exact ⟨_, (c • x).2, rfl⟩⟩ :
            ((S.map (transposeMatLM d)) ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) =
            c • ⟨x.1ᵀ, by rw [pow_map_transposeMatLM]; exact ⟨x.1, x.2, rfl⟩⟩ :=
          Subtype.ext (Matrix.transpose_smul _ _)
        change (PR *ᵥ bTt.equivFun ⟨(c • x).1ᵀ, _⟩) k.succ =
          c * (PR *ᵥ bTt.equivFun ⟨x.1ᵀ, _⟩) k.succ
        rw [hEq, map_smul, Matrix.mulVec_smul]; rfl⟩
  refine ⟨projR, π, eq_top_iff.mpr fun v _ => ?_, fun Z => ?_⟩
  · obtain ⟨_, ⟨Zt, rfl⟩, h1, h2, h3⟩ := hSurjR (v 0) (v 1) (v 2)
    obtain ⟨Z, hZS, hZeq⟩ := Submodule.mem_map.mp Zt.2
    have hZtEq : Zt = liftT ⟨Z, hZS⟩ := Subtype.ext hZeq.symm
    rw [hZtEq] at h1 h2 h3
    refine ⟨⟨Z, hZS⟩, funext fun i => ?_⟩
    fin_cases i
    · simpa [projR, ΦR] using h1
    · simpa [projR, ΦR] using h2
    · simpa [projR, ΦR] using h3
  · obtain ⟨_, h10, h20, h22, h12, h21, h30⟩ := hFormR (ΦR Z) ⟨liftT Z, rfl⟩
    have hCol (c : Fin (finrank ℂ ((S.map (transposeMatLM d)) ^ q :
        Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))) :
        ∃ (Y : Matrix (Fin d) (Fin d) ℂ) (hY : Y ∈ S ^ q),
          π ⟨Y * Z.1, (pow_succ S q).symm ▸ mul_mem_mul hY Z.2⟩ =
            fun k : Fin 3 => (PR * ΦR Z * QR) k.succ c := by
      let Yt := bMt.equivFun.symm (QR *ᵥ Pi.single c 1)
      have hYM : Yt.1ᵀ ∈ S ^ q := by
        have hmem : Yt.1 ∈ (S ^ q).map (transposeMatLM d) := pow_map_transposeMatLM S q ▸ Yt.2
        obtain ⟨Y, hYM, hYeq⟩ := hmem
        change Yᵀ = Yt.1 at hYeq; rw [← hYeq, Matrix.transpose_transpose]; exact hYM
      refine ⟨Yt.1ᵀ, hYM, funext fun k => ?_⟩
      change (PR *ᵥ bTt.equivFun ⟨(Yt.1ᵀ * Z.1)ᵀ, _⟩) k.succ = (PR * ΦR Z * QR) k.succ c
      have hTr : (⟨(Yt.1ᵀ * Z.1)ᵀ, by
            rw [pow_map_transposeMatLM]
            exact ⟨_, (pow_succ S q).symm ▸ mul_mem_mul hYM Z.2, rfl⟩⟩ :
            ((S.map (transposeMatLM d)) ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) =
          ⟨(liftT Z).1 * Yt.1,
            (pow_succ' (S.map (transposeMatLM d)) q).symm ▸ mul_mem_mul (liftT Z).2 Yt.2⟩ :=
        Subtype.ext (by simp [liftT, Matrix.transpose_mul])
      rw [hTr, ← ht.leftMult_mulVec (liftT Z) (QR *ᵥ Pi.single c 1)]
      change (PR *ᵥ (ΦR Z *ᵥ (QR *ᵥ Pi.single c 1))) k.succ = _
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨Y, hY, hEq⟩ := hCol ⟨0, by omega⟩
      exact ⟨Y, hY, hEq.trans (funext fun k => by fin_cases k <;> simp [projR, h10, h20, h30])⟩
    · obtain ⟨Y, hY, hEq⟩ := hCol ⟨1, by omega⟩
      exact ⟨Y, hY, hEq.trans (funext fun k => by fin_cases k <;> simp [projR, h21])⟩
    · obtain ⟨Y, hY, hEq⟩ := hCol ⟨2, by omega⟩
      exact ⟨Y, hY, hEq.trans (funext fun k => by fin_cases k <;> simp [projR, h12, ← h22])⟩

end Matrix
