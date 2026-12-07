/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularLowRank

/-!
# Rank-two all-singular `(3, 1)`-compression on `M_4(ℂ)`

Proves the `M_2(ℂ)` all-singular kernel-or-range dichotomy, `3 × 3` minor vanishing for rank-`≤ 2`
matrices, and the rank-`≤ 2` branch of the kernel-free all-singular classification on `M_4(ℂ)`
used for de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines
715--818:

1. `allSingular_fin_two_kernel_or_range`: every all-singular subspace of `M_2(ℂ)` has a nonzero
   common right kernel vector or a common 1-dimensional range.
2. `submatrix_three_det_eq_zero_of_rank_le_two`: every `3 × 3` minor of a rank-`≤ 2` matrix in
   `M_4(ℂ)` vanishes.
3. `allSingular_rank_le_two_compressed_three_one_fin_four`: every kernel-free all-singular
   subspace of `M_4(ℂ)` whose elements all have rank at most `2` is `(3, 1)`-compressed.

**Scope restriction (rank-`≤ 2` all-singular classification on `M_4(ℂ)`):** Supplies the
max-rank-`≤ 2` branch of `allSingular_classification_fin_four`; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open Module (finrank)
open scoped Matrix BigOperators Pointwise

namespace Matrix

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Vec4 := Fin 4 → ℂ

/-- Every all-singular complex subspace of `M_2(ℂ)` has either a nonzero common right kernel
vector or a common 1-dimensional range containing the image of every matrix in `S`. -/
theorem allSingular_fin_two_kernel_or_range
    (S : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (hDet : ∀ M ∈ S, M.det = 0) :
    (∃ x : Fin 2 → ℂ, x ≠ 0 ∧ ∀ M ∈ S, M *ᵥ x = 0) ∨
    (∃ a : Fin 2 → ℂ, a ≠ 0 ∧ ∀ M ∈ S, ∀ v : Fin 2 → ℂ, M *ᵥ v ∈ ℂ ∙ a) := by
  by_cases hBot : S = ⊥
  · exact Or.inl ⟨Pi.single 0 1,
      fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 0), fun M hM => by
      rw [show M = 0 from (Submodule.mem_bot (R := ℂ)).mp (hBot ▸ hM), Matrix.zero_mulVec]⟩
  have hDep {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det = 0) {u : Fin 2 → ℂ} (v : Fin 2 → ℂ)
      (hu : M *ᵥ u ≠ 0) : ∃ d : ℂ, M *ᵥ v = d • (M *ᵥ u) := by
    have hcross : (M *ᵥ u) 0 * (M *ᵥ v) 1 - (M *ᵥ u) 1 * (M *ᵥ v) 0 = 0 := by
      rw [Matrix.det_fin_two] at hM; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination (u 0 * v 1 - u 1 * v 0) * hM
    by_cases h0 : (M *ᵥ u) 0 ≠ 0
    · refine ⟨(M *ᵥ v) 0 / (M *ᵥ u) 0, funext fun i => ?_⟩; fin_cases i
      · change (M *ᵥ v) 0 = (M *ᵥ v) 0 / (M *ᵥ u) 0 * (M *ᵥ u) 0; rw [div_mul_cancel₀ _ h0]
      · change (M *ᵥ v) 1 = (M *ᵥ v) 0 / (M *ᵥ u) 0 * (M *ᵥ u) 1
        exact mul_left_cancel₀ h0 (by
          rw [← mul_assoc, mul_div_cancel₀ _ h0]; linear_combination hcross)
    · push Not at h0
      have h1 : (M *ᵥ u) 1 ≠ 0 := fun h1 => hu (funext fun i => by fin_cases i <;> assumption)
      refine ⟨(M *ᵥ v) 1 / (M *ᵥ u) 1, funext fun i => ?_⟩; fin_cases i
      · change (M *ᵥ v) 0 = (M *ᵥ v) 1 / (M *ᵥ u) 1 * (M *ᵥ u) 0
        rw [h0, mul_zero]; rw [h0, zero_mul, zero_sub, neg_eq_zero] at hcross
        exact (mul_eq_zero.mp hcross).resolve_left h1
      · change (M *ᵥ v) 1 = (M *ᵥ v) 1 / (M *ᵥ u) 1 * (M *ᵥ u) 1; rw [div_mul_cancel₀ _ h1]
  obtain ⟨A, hAS, hAne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hBot
  obtain ⟨w, haw⟩ : ∃ w : Fin 2 → ℂ, A *ᵥ w ≠ 0 := by_contra fun h => hAne <| by
    push Not at h; ext i j
    simpa [Matrix.mulVec_single_one] using congrFun (h (Pi.single j 1)) i
  obtain ⟨x, hx0, hAx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hDet A hAS)
  set a : Fin 2 → ℂ := A *ᵥ w
  have hEither (B : Matrix (Fin 2) (Fin 2) ℂ) (hBS : B ∈ S) :
      B *ᵥ x = 0 ∨ (B *ᵥ x ∈ ℂ ∙ a ∧ B *ᵥ w ∈ ℂ ∙ a) := by
    by_cases hBx : B *ᵥ x = 0
    · exact Or.inl hBx
    · right; obtain ⟨d, hd⟩ := hDep (hDet B hBS) w hBx
      have hABx : (A + B) *ᵥ x = B *ᵥ x := by rw [Matrix.add_mulVec, hAx, zero_add]
      obtain ⟨t, ht⟩ := hDep (hDet (A + B) (S.add_mem hAS hBS)) w (hABx ▸ hBx)
      rw [hABx, Matrix.add_mulVec, hd] at ht
      have ha : a = (t - d) • (B *ᵥ x) := by rw [sub_smul]; exact eq_sub_of_add_eq ht
      have htd : t - d ≠ 0 := fun h0 => haw (by rw [ha, h0, zero_smul])
      have hBxa : B *ᵥ x = (t - d)⁻¹ • a := by rw [ha, smul_smul, inv_mul_cancel₀ htd, one_smul]
      exact ⟨Submodule.mem_span_singleton.mpr ⟨(t - d)⁻¹, hBxa.symm⟩,
        Submodule.mem_span_singleton.mpr ⟨d * (t - d)⁻¹, by rw [hd, hBxa, smul_smul]⟩⟩
  by_cases hAllK : ∀ B ∈ S, B *ᵥ x = 0
  · exact Or.inl ⟨x, hx0, hAllK⟩
  · right; push Not at hAllK; obtain ⟨B₀, hB₀S, hB₀x⟩ := hAllK
    have hB₀R := (hEither B₀ hB₀S).resolve_left hB₀x
    have hAllR (C : Matrix (Fin 2) (Fin 2) ℂ) (hCS : C ∈ S) :
        C *ᵥ x ∈ ℂ ∙ a ∧ C *ᵥ w ∈ ℂ ∙ a := by
      rcases hEither C hCS with hCx | hCR
      · have hSum := (hEither (B₀ + C) (S.add_mem hB₀S hCS)).resolve_left
          (by rw [Matrix.add_mulVec, hCx, add_zero]; exact hB₀x)
        exact ⟨hCx ▸ Submodule.zero_mem _, by
          rw [show C *ᵥ w = (B₀ + C) *ᵥ w - B₀ *ᵥ w by simp [Matrix.add_mulVec]]
          exact Submodule.sub_mem _ hSum.2 hB₀R.2⟩
      · exact hCR
    have hxwLi : LinearIndependent ℂ ![x, w] := Fintype.linearIndependent_iff.mpr fun c hc => by
      have hsum : c 0 • x + c 1 • w = 0 := by simpa [Fin.sum_univ_two] using hc
      have hca : c 1 • a = 0 := by
        have := congrArg (A *ᵥ ·) hsum
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hAx, smul_zero, zero_add,
          Matrix.mulVec_zero] at this
        exact this
      have h1 : c 1 = 0 := (smul_eq_zero.mp hca).resolve_right haw
      have h0 : c 0 = 0 := (smul_eq_zero.mp (by simpa [h1] using hsum)).resolve_right hx0
      intro i; fin_cases i <;> assumption
    have hSpanTop : Submodule.span ℂ {x, w} = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [show ({x, w} : Set (Fin 2 → ℂ)) = Set.range ![x, w] by
        ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
          Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm],
        finrank_span_eq_card hxwLi, Fintype.card_fin, Module.finrank_fin_fun])
    refine ⟨a, haw, fun C hCS v => ?_⟩
    have hv : v ∈ Submodule.span ℂ {x, w} := hSpanTop ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ => by
      rw [Matrix.mulVec_add]; exact Submodule.add_mem _ h₁ h₂) (fun c _ _ h₁ => by
      rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c h₁) hv
    rintro u (rfl | rfl); exacts [(hAllR C hCS).1, (hAllR C hCS).2]

/-- Every `3 × 3` minor of a rank-`≤ 2` matrix in `M_4(ℂ)` vanishes. -/
theorem submatrix_three_det_eq_zero_of_rank_le_two {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hRank : finrank ℂ (LinearMap.range M.mulVecLin) ≤ 2) (r c : Fin 3 → Fin 4) :
    (M.submatrix r c).det = 0 := by
  by_contra hne
  have hli := Matrix.linearIndependent_col_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  have hliR : LinearIndependent ℂ (fun k : Fin 3 =>
      (⟨M *ᵥ Pi.single (c k) 1, ⟨Pi.single (c k) 1, rfl⟩⟩ : LinearMap.range M.mulVecLin)) := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    refine Fintype.linearIndependent_iff.mp hli a (funext fun i => ?_)
    have hri := congrFun (congrArg Subtype.val ha) (r i)
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec_single_one, ZeroMemClass.coe_zero, Pi.zero_apply] at hri
    simpa [Finset.sum_apply, Matrix.submatrix_apply] using hri
  have h3 := hliR.fintype_card_le_finrank
  simp only [Fintype.card_fin] at h3; omega

private def uBlkLM : Mat4 →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  ⟨⟨fun B i j => B i.castSucc.castSucc (Fin.natAdd 2 j), fun _ _ => rfl⟩, fun _ _ => rfl⟩

private def vBlkLM : Mat4 →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  ⟨⟨fun B i j => B (Fin.natAdd 2 i) j.castSucc.castSucc, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private lemma uBlkLM_apply (B : Mat4) (i j : Fin 2) :
    uBlkLM B i j = B i.castSucc.castSucc (Fin.natAdd 2 j) := rfl

private lemma vBlkLM_apply (B : Mat4) (i j : Fin 2) :
    vBlkLM B i j = B (Fin.natAdd 2 i) j.castSucc.castSucc := rfl

/-! ## Branch 1: Kernel-free all-singular subspaces of rank `≤ 2` -/

private theorem rank_le_two_diag1100_factor (S' : Submodule ℂ Mat4)
    (hE₂ : Matrix.diagonal ![1, 1, 0, 0] ∈ S')
    (hNoR' : ∀ x : Vec4, (∀ M ∈ S', M *ᵥ x = 0) → x = 0)
    (hNoL' : ∀ y : Vec4, (∀ M ∈ S', Mᵀ *ᵥ y = 0) → y = 0)
    (hRank' : ∀ M ∈ S', finrank ℂ (LinearMap.range M.mulVecLin) ≤ 2) :
    ∃ a b s t : Fin 2 → ℂ, s ⬝ᵥ a = 1 ∧ t ⬝ᵥ b = 1 ∧ b ⬝ᵥ a = 0 ∧ b ≠ 0 ∧
      (∀ B ∈ S', B 2 2 = 0 ∧ B 2 3 = 0 ∧ B 3 2 = 0 ∧ B 3 3 = 0) ∧
      (∀ B ∈ S', ∀ r j : Fin 2, uBlkLM B r j = a r * ((uBlkLM B)ᵀ *ᵥ s) j) ∧
      (∀ B ∈ S', ∀ i c : Fin 2, vBlkLM B i c = (vBlkLM B *ᵥ t) i * b c) ∧
      (∃ B ∈ S', ((uBlkLM B)ᵀ *ᵥ s) 0 ≠ 0) ∧ (∃ B ∈ S', (vBlkLM B *ᵥ t) 0 ≠ 0) := by
  let E₂ : Mat4 := Matrix.diagonal ![1, 1, 0, 0]
  have hMinor (B : Mat4) (hB : B ∈ S') (r c : Fin 3 → Fin 4) : (B.submatrix r c).det = 0 :=
    submatrix_three_det_eq_zero_of_rank_le_two (hRank' B hB) r c
  have hYVU (B : Mat4) (hB : B ∈ S') {a b : Fin 4} (ha : a = 2 ∨ a = 3) (hb : b = 2 ∨ b = 3) :
      B a b = 0 ∧ B a 0 * B 0 b + B a 1 * B 1 b = 0 := by
    have h0 := hMinor B hB ![0, 1, a] ![0, 1, b]
    have h1 := hMinor (E₂ + B) (S'.add_mem hE₂ hB) ![0, 1, a] ![0, 1, b]
    have hm1 := hMinor ((-1 : ℂ) • E₂ + B) (S'.add_mem (S'.smul_mem (-1) hE₂) hB)
      ![0, 1, a] ![0, 1, b]
    rw [Matrix.det_fin_three] at h0 h1 hm1
    have h2 : ∀ z : ℂ, 2 * z = 0 → z = 0 := fun _ h => (mul_eq_zero.mp h).resolve_left two_ne_zero
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    · simp only [E₂, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.reduceEq, ↓reduceIte, zero_add, mul_zero, mul_one] at h0 h1 hm1
      constructor
      · exact h2 _ (by linear_combination h1 + hm1 - 2 * h0)
      · exact h2 _ (by linear_combination -(h1 - hm1) + (B 0 0 + B 1 1) * (h1 + hm1 - 2 * h0))
  have hY0 (B : Mat4) (hB : B ∈ S') :
      B 2 2 = 0 ∧ B 2 3 = 0 ∧ B 3 2 = 0 ∧ B 3 3 = 0 :=
    ⟨(hYVU B hB (.inl rfl) (.inl rfl)).1, (hYVU B hB (.inl rfl) (.inr rfl)).1,
     (hYVU B hB (.inr rfl) (.inl rfl)).1, (hYVU B hB (.inr rfl) (.inr rfl)).1⟩
  have hUnot0 : ∃ B ∈ S', ∃ r j : Fin 2, uBlkLM B r j ≠ 0 := by
    by_contra h; push Not at h
    have h0 := hNoR' ![0, 0, 1, 0] fun B hB => funext fun i => by
      obtain ⟨h22, _, h32, _⟩ := hY0 B hB
      fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, zero_add, add_zero, Pi.zero_apply]
      exacts [h B hB 0 0, h B hB 1 0, h22, h32]
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 2)
  have hVnot0 : ∃ B ∈ S', ∃ i c : Fin 2, vBlkLM B i c ≠ 0 := by
    by_contra h; push Not at h
    have h0 := hNoL' ![0, 0, 1, 0] fun B hB => funext fun j => by
      obtain ⟨h22, h23, _, _⟩ := hY0 B hB
      fin_cases j <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, zero_add,
        add_zero, Pi.zero_apply]
      exacts [h B hB 0 0, h B hB 0 1, h22, h23]
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 2)
  have hUdet (B : Mat4) (hB : B ∈ S') : (uBlkLM B).det = 0 := by
    obtain ⟨BV, hBVS, i, c, hVic⟩ := hVnot0
    let fV : S' →ₗ[ℂ] ℂ := ⟨⟨fun M => vBlkLM M.1 i c, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    exact eq_zero_of_lin_mul_cubic_eq_zero fV ⟨⟨BV, hBVS⟩, hVic⟩ (fun M => (uBlkLM M.1).det)
      (fun X Y => ⟨(uBlkLM X.1).det,
        uBlkLM X.1 0 0 * uBlkLM Y.1 1 1 + uBlkLM Y.1 0 0 * uBlkLM X.1 1 1 -
          uBlkLM X.1 0 1 * uBlkLM Y.1 1 0 - uBlkLM Y.1 0 1 * uBlkLM X.1 1 0,
        (uBlkLM Y.1).det, 0, fun t => by
          simp only [Matrix.det_fin_two, Submodule.coe_add, SetLike.val_smul, map_add, map_smul,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring⟩)
      (fun M => by
        obtain ⟨h22, h23, h32, h33⟩ := hY0 M.1 M.2
        change vBlkLM M.1 i c * (uBlkLM M.1).det = 0; rw [Matrix.det_fin_two]
        have hm := hMinor M.1 M.2 ![0, 1, Fin.natAdd 2 i] ![c.castSucc.castSucc, 2, 3]
        rw [Matrix.det_fin_three] at hm
        fin_cases i <;> fin_cases c <;>
        · simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.zero_eta,
            Fin.mk_one, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceNatAdd] at hm
          simp only [uBlkLM_apply, vBlkLM_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
            Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceNatAdd]
          try rw [h22] at hm
          try rw [h23] at hm
          try rw [h32] at hm
          try rw [h33] at hm
          linear_combination hm) ⟨B, hB⟩
  have hVdet (B : Mat4) (hB : B ∈ S') : (vBlkLM B).det = 0 := by
    obtain ⟨BU, hBUS, r, j, hUrj⟩ := hUnot0
    let fU : S' →ₗ[ℂ] ℂ := ⟨⟨fun M => uBlkLM M.1 r j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    exact eq_zero_of_lin_mul_cubic_eq_zero fU ⟨⟨BU, hBUS⟩, hUrj⟩ (fun M => (vBlkLM M.1).det)
      (fun X Y => ⟨(vBlkLM X.1).det,
        vBlkLM X.1 0 0 * vBlkLM Y.1 1 1 + vBlkLM Y.1 0 0 * vBlkLM X.1 1 1 -
          vBlkLM X.1 0 1 * vBlkLM Y.1 1 0 - vBlkLM Y.1 0 1 * vBlkLM X.1 1 0,
        (vBlkLM Y.1).det, 0, fun t => by
          simp only [Matrix.det_fin_two, Submodule.coe_add, SetLike.val_smul, map_add, map_smul,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring⟩)
      (fun M => by
        obtain ⟨h22, h23, h32, h33⟩ := hY0 M.1 M.2
        change uBlkLM M.1 r j * (vBlkLM M.1).det = 0; rw [Matrix.det_fin_two]
        have hm := hMinor M.1 M.2 ![r.castSucc.castSucc, 2, 3] ![0, 1, Fin.natAdd 2 j]
        rw [Matrix.det_fin_three] at hm
        fin_cases r <;> fin_cases j <;>
        · simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.zero_eta,
            Fin.mk_one, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceNatAdd] at hm
          simp only [uBlkLM_apply, vBlkLM_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
            Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceNatAdd]
          try rw [h22] at hm
          try rw [h23] at hm
          try rw [h32] at hm
          try rw [h33] at hm
          linear_combination hm) ⟨B, hB⟩
  obtain ⟨a, ha0, haImg⟩ : ∃ a : Fin 2 → ℂ, a ≠ 0 ∧ ∀ B ∈ S', ∀ z : Fin 2 → ℂ,
      uBlkLM B *ᵥ z ∈ ℂ ∙ a := by
    rcases allSingular_fin_two_kernel_or_range (S'.map uBlkLM)
      (by rintro _ ⟨B, hB, rfl⟩; exact hUdet B hB) with ⟨x, hx0, hx⟩ | ⟨a, ha0, ha⟩
    · exfalso; apply hx0
      have h0 := hNoR' ![0, 0, x 0, x 1] fun B hB => funext fun i => by
        have hUx := hx (uBlkLM B) ⟨B, hB, rfl⟩; obtain ⟨h22, h23, h32, h33⟩ := hY0 B hB
        fin_cases i
        · have h := congrFun hUx 0
          simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, uBlkLM_apply,
            Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.castSucc_zero, Fin.castSucc_one,
            Fin.reduceNatAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add,
            Pi.zero_apply] using h
        · have h := congrFun hUx 1
          simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, uBlkLM_apply,
            Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.castSucc_zero, Fin.castSucc_one,
            Fin.reduceNatAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add,
            Pi.zero_apply] using h
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h22, h23]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h32, h33]
      ext i; fin_cases i <;> [simpa using congrFun h0 2; simpa using congrFun h0 3]
    · exact ⟨a, ha0, fun B hB z => ha (uBlkLM B) ⟨B, hB, rfl⟩ z⟩
  let vBlkT : Mat4 →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    ⟨⟨fun B => (vBlkLM B)ᵀ, fun _ _ => by simp⟩, fun _ _ => by simp⟩
  obtain ⟨b, hb0, hbImg⟩ : ∃ b : Fin 2 → ℂ, b ≠ 0 ∧ ∀ B ∈ S', ∀ z : Fin 2 → ℂ,
      (vBlkLM B)ᵀ *ᵥ z ∈ ℂ ∙ b := by
    rcases allSingular_fin_two_kernel_or_range (S'.map vBlkT)
      (by rintro _ ⟨B, hB, rfl⟩; simp [vBlkT, Matrix.det_transpose, hVdet B hB]) with
      ⟨y, hy0, hy⟩ | ⟨b, hb0, hb⟩
    · exfalso; apply hy0
      have h0 := hNoL' ![0, 0, y 0, y 1] fun B hB => funext fun j => by
        have hVy := hy (vBlkT B) ⟨B, hB, rfl⟩; obtain ⟨h22, h23, h32, h33⟩ := hY0 B hB
        fin_cases j
        · have h := congrFun hVy 0
          simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, vBlkT,
            LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_apply, vBlkLM_apply, Fin.isValue,
            Fin.zero_eta, Fin.mk_one, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceNatAdd,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, Pi.zero_apply] using h
        · have h := congrFun hVy 1
          simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, vBlkT,
            LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_apply, vBlkLM_apply, Fin.isValue,
            Fin.zero_eta, Fin.mk_one, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceNatAdd,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, Pi.zero_apply] using h
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h22, h32]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h23, h33]
      ext j; fin_cases j <;> [simpa using congrFun h0 2; simpa using congrFun h0 3]
    · exact ⟨b, hb0, fun B hB z => hb (vBlkT B) ⟨B, hB, rfl⟩ z⟩
  have hexDual (v : Fin 2 → ℂ) (hv : v ≠ 0) : ∃ w : Fin 2 → ℂ, w ⬝ᵥ v = 1 := by
    by_cases h0 : v 0 ≠ 0
    · exact ⟨![(v 0)⁻¹, 0], by simp [dotProduct, Fin.sum_univ_two, inv_mul_cancel₀ h0]⟩
    · push Not at h0
      have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> assumption)
      exact ⟨![0, (v 1)⁻¹], by simp [dotProduct, Fin.sum_univ_two, inv_mul_cancel₀ h1]⟩
  obtain ⟨s, hsa⟩ := hexDual a ha0; obtain ⟨t, htb⟩ := hexDual b hb0
  have hUfact (B : Mat4) (hB : B ∈ S') (r j : Fin 2) :
      uBlkLM B r j = a r * ((uBlkLM B)ᵀ *ᵥ s) j := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (haImg B hB (Pi.single j 1))
    have hcEq : ((uBlkLM B)ᵀ *ᵥ s) j = c := by
      have h1 : s ⬝ᵥ (uBlkLM B *ᵥ Pi.single j 1) = c := by
        rw [← hc, dotProduct_smul, hsa, smul_eq_mul, mul_one]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_single, mul_one] at h1
      exact h1
    simpa [Matrix.mulVec_single_one, hcEq, mul_comm] using (congrFun hc r).symm
  have hVfact (B : Mat4) (hB : B ∈ S') (i c : Fin 2) :
      vBlkLM B i c = (vBlkLM B *ᵥ t) i * b c := by
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (hbImg B hB (Pi.single i 1))
    have hdEq : (vBlkLM B *ᵥ t) i = d := by
      have h1 : t ⬝ᵥ ((vBlkLM B)ᵀ *ᵥ Pi.single i 1) = d := by
        rw [← hd, dotProduct_smul, htb, smul_eq_mul, mul_one]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        dotProduct_single, mul_one] at h1
      exact h1
    simpa [Matrix.mulVec_single_one, hdEq] using (congrFun hd c).symm
  have hp0nz : ∃ B ∈ S', ((uBlkLM B)ᵀ *ᵥ s) 0 ≠ 0 := by
    by_contra h; push Not at h
    have h0 := hNoR' ![0, 0, 1, 0] fun B hB => funext fun i => by
      obtain ⟨h22, _, h32, _⟩ := hY0 B hB
      fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, mul_zero, mul_one, zero_add, add_zero, Pi.zero_apply]
        change uBlkLM B 0 0 = 0; rw [hUfact B hB 0 0, h B hB, mul_zero]
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, mul_zero, mul_one, zero_add, add_zero, Pi.zero_apply]
        change uBlkLM B 1 0 = 0; rw [hUfact B hB 1 0, h B hB, mul_zero]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h22]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h32]
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 2)
  have hq0nz : ∃ B ∈ S', (vBlkLM B *ᵥ t) 0 ≠ 0 := by
    by_contra h; push Not at h
    have h0 := hNoL' ![0, 0, 1, 0] fun B hB => funext fun j => by
      obtain ⟨h22, h23, _, _⟩ := hY0 B hB
      fin_cases j
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, zero_add, add_zero, Pi.zero_apply]
        change vBlkLM B 0 0 = 0; rw [hVfact B hB 0 0, h B hB, zero_mul]
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, zero_add, add_zero, Pi.zero_apply]
        change vBlkLM B 0 1 = 0; rw [hVfact B hB 0 1, h B hB, zero_mul]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h22]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h23]
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 2)
  have hba : b ⬝ᵥ a = 0 := by
    obtain ⟨B₁, hB₁, hp₁⟩ := hp0nz; obtain ⟨B₂, hB₂, hq₂⟩ := hq0nz
    obtain ⟨B₀, hB₀, hp₀, hq₀⟩ : ∃ B ∈ S', ((uBlkLM B)ᵀ *ᵥ s) 0 ≠ 0 ∧ (vBlkLM B *ᵥ t) 0 ≠ 0 := by
      by_cases h1 : (vBlkLM B₁ *ᵥ t) 0 ≠ 0; · exact ⟨B₁, hB₁, hp₁, h1⟩
      by_cases h2 : ((uBlkLM B₂)ᵀ *ᵥ s) 0 ≠ 0; · exact ⟨B₂, hB₂, h2, hq₂⟩
      push Not at h1 h2
      exact ⟨B₁ + B₂, S'.add_mem hB₁ hB₂,
        by simp [Matrix.transpose_add, Matrix.add_mulVec, h2, hp₁],
        by simp [Matrix.add_mulVec, h1, hq₂]⟩
    have hvu := (hYVU B₀ hB₀ (.inl rfl) (.inl rfl)).2
    have e20 : B₀ 2 0 = (vBlkLM B₀ *ᵥ t) 0 * b 0 := hVfact B₀ hB₀ 0 0
    have e21 : B₀ 2 1 = (vBlkLM B₀ *ᵥ t) 0 * b 1 := hVfact B₀ hB₀ 0 1
    have e02 : B₀ 0 2 = a 0 * ((uBlkLM B₀)ᵀ *ᵥ s) 0 := hUfact B₀ hB₀ 0 0
    have e12 : B₀ 1 2 = a 1 * ((uBlkLM B₀)ᵀ *ᵥ s) 0 := hUfact B₀ hB₀ 1 0
    rw [e20, e21, e02, e12] at hvu
    have hfac : ((vBlkLM B₀ *ᵥ t) 0 * ((uBlkLM B₀)ᵀ *ᵥ s) 0) * (b ⬝ᵥ a) = 0 := by
      simp only [dotProduct, Fin.sum_univ_two]; linear_combination hvu
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hq₀ hp₀)
  exact ⟨a, b, s, t, hsa, htb, hba, hb0, hY0, hUfact, hVfact, hp0nz, hq0nz⟩

private theorem rank_le_two_diag1100_finish (S' : Submodule ℂ Mat4)
    (hRank' : ∀ M ∈ S', finrank ℂ (LinearMap.range M.mulVecLin) ≤ 2)
    {a b s t : Fin 2 → ℂ} (hsa : s ⬝ᵥ a = 1) (hba : b ⬝ᵥ a = 0) (hb0 : b ≠ 0)
    (hY0 : ∀ B ∈ S', B 2 2 = 0 ∧ B 2 3 = 0 ∧ B 3 2 = 0 ∧ B 3 3 = 0)
    (hUfact : ∀ B ∈ S', ∀ r j : Fin 2, uBlkLM B r j = a r * ((uBlkLM B)ᵀ *ᵥ s) j)
    (hVfact : ∀ B ∈ S', ∀ i c : Fin 2, vBlkLM B i c = (vBlkLM B *ᵥ t) i * b c)
    (hp0nz : ∃ B ∈ S', ((uBlkLM B)ᵀ *ᵥ s) 0 ≠ 0) (hq0nz : ∃ B ∈ S', (vBlkLM B *ᵥ t) 0 ≠ 0) :
    ∃ V W : Submodule ℂ Vec4,
      finrank ℂ V = 3 ∧ finrank ℂ W = 1 ∧ ∀ M ∈ S', ∀ v ∈ V, M *ᵥ v ∈ W := by
  let T4 : Mat4 := ![![s 0, s 1, 0, 0], ![b 0, b 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  have hT4det : T4.det ≠ 0 := by
    have hsb : s 0 * b 1 - s 1 * b 0 ≠ 0 := by
      intro h0
      have hb0_0 : b 0 * (s ⬝ᵥ a) - s 0 * (b ⬝ᵥ a) = 0 := by
        simp only [dotProduct, Fin.sum_univ_two]; linear_combination -a 1 * h0
      have hb1_0 : b 1 * (s ⬝ᵥ a) - s 1 * (b ⬝ᵥ a) = 0 := by
        simp only [dotProduct, Fin.sum_univ_two]; linear_combination a 0 * h0
      rw [hsa, hba, mul_one, mul_zero, sub_zero] at hb0_0 hb1_0
      exact hb0 (funext fun i => by fin_cases i <;> assumption)
    rw [det_fin_four_row3]; simp only [T4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    convert hsb using 1; ring
  obtain ⟨⟨T, Tinv, hTTi, hTiT⟩, hTeq⟩ := (Matrix.isUnit_iff_isUnit_det T4).mpr
    (isUnit_iff_ne_zero.mpr hT4det)
  change T = T4 at hTeq
  let conjT : Mat4 →ₗ[ℂ] Mat4 :=
    ⟨⟨fun M => T * M * Tinv, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩,
      fun _ _ => by simp⟩
  let S'' : Submodule ℂ Mat4 := S'.map conjT
  have hT_a : T *ᵥ ![a 0, a 1, 0, 0] = ![1, 0, 0, 0] := by
    ext i; fin_cases i
    · simpa [hTeq, T4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] using hsa
    · simpa [hTeq, T4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] using hba
    · simp [hTeq, T4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [hTeq, T4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hTi_e2 : Tinv *ᵥ Pi.single (2 : Fin 4) (1 : ℂ) = Pi.single 2 1 := by
    have hT : T *ᵥ Pi.single (2 : Fin 4) (1 : ℂ) = Pi.single 2 1 := by
      ext i; fin_cases i <;> simp [hTeq, T4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    calc Tinv *ᵥ Pi.single 2 1 = Tinv *ᵥ (T *ᵥ Pi.single 2 1) := congrArg (Tinv *ᵥ ·) hT.symm
      _ = Pi.single 2 1 := by rw [Matrix.mulVec_mulVec, hTiT, Matrix.one_mulVec]
  have hTi_e3 : Tinv *ᵥ Pi.single (3 : Fin 4) (1 : ℂ) = Pi.single 3 1 := by
    have hT : T *ᵥ Pi.single (3 : Fin 4) (1 : ℂ) = Pi.single 3 1 := by
      ext i; fin_cases i <;> simp [hTeq, T4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    calc Tinv *ᵥ Pi.single 3 1 = Tinv *ᵥ (T *ᵥ Pi.single 3 1) := congrArg (Tinv *ᵥ ·) hT.symm
      _ = Pi.single 3 1 := by rw [Matrix.mulVec_mulVec, hTiT, Matrix.one_mulVec]
  have hT_r2 : Tᵀ *ᵥ Pi.single (2 : Fin 4) (1 : ℂ) = Pi.single 2 1 := by
    rw [Matrix.mulVec_single_one, hTeq]; ext j; fin_cases j <;> simp [T4] <;> rfl
  have hT_r3 : Tᵀ *ᵥ Pi.single (3 : Fin 4) (1 : ℂ) = Pi.single 3 1 := by
    rw [Matrix.mulVec_single_one, hTeq]; ext j; fin_cases j <;> simp [T4] <;> rfl
  have hTi_b : Tinvᵀ *ᵥ ![b 0, b 1, 0, 0] = ![0, 1, 0, 0] := by
    have hTb : Tᵀ *ᵥ ![0, 1, 0, 0] = ![b 0, b 1, 0, 0] := by
      rw [hTeq]; ext j; fin_cases j <;>
        simp [T4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> rfl
    calc Tinvᵀ *ᵥ ![b 0, b 1, 0, 0] = Tinvᵀ *ᵥ (Tᵀ *ᵥ ![0, 1, 0, 0]) :=
          congrArg (Tinvᵀ *ᵥ ·) hTb.symm
      _ = ![0, 1, 0, 0] := by
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hTTi, Matrix.transpose_one,
            Matrix.one_mulVec]
  have hS''form (B : Mat4) (hB : B ∈ S') :
      let M := T * B * Tinv
      M 1 2 = 0 ∧ M 1 3 = 0 ∧ M 2 0 = 0 ∧ M 3 0 = 0 ∧
      M 2 2 = 0 ∧ M 2 3 = 0 ∧ M 3 2 = 0 ∧ M 3 3 = 0 ∧
      M 0 2 = ((uBlkLM B)ᵀ *ᵥ s) 0 ∧ M 2 1 = (vBlkLM B *ᵥ t) 0 := by
    intro M; obtain ⟨h22, h23, h32, h33⟩ := hY0 B hB
    have hMc2 : M *ᵥ Pi.single 2 1 = ![((uBlkLM B)ᵀ *ᵥ s) 0, 0, 0, 0] := by
      have h1 : B *ᵥ Pi.single 2 1 = ((uBlkLM B)ᵀ *ᵥ s) 0 • ![a 0, a 1, 0, 0] := by
        ext i; fin_cases i
        · simpa [uBlkLM_apply, mul_comm] using hUfact B hB 0 0
        · simpa [uBlkLM_apply, mul_comm] using hUfact B hB 1 0
        · simpa using h22
        · simpa using h32
      calc M *ᵥ Pi.single 2 1 = T *ᵥ (B *ᵥ (Tinv *ᵥ Pi.single 2 1)) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = ((uBlkLM B)ᵀ *ᵥ s) 0 • ![1, 0, 0, 0] := by
            rw [hTi_e2, h1, Matrix.mulVec_smul, hT_a]
        _ = ![((uBlkLM B)ᵀ *ᵥ s) 0, 0, 0, 0] := by ext i; fin_cases i <;> simp
    have hMc3 : M *ᵥ Pi.single 3 1 = ![((uBlkLM B)ᵀ *ᵥ s) 1, 0, 0, 0] := by
      have h1 : B *ᵥ Pi.single 3 1 = ((uBlkLM B)ᵀ *ᵥ s) 1 • ![a 0, a 1, 0, 0] := by
        ext i; fin_cases i
        · simpa [uBlkLM_apply, mul_comm] using hUfact B hB 0 1
        · simpa [uBlkLM_apply, mul_comm] using hUfact B hB 1 1
        · simpa using h23
        · simpa using h33
      calc M *ᵥ Pi.single 3 1 = T *ᵥ (B *ᵥ (Tinv *ᵥ Pi.single 3 1)) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = ((uBlkLM B)ᵀ *ᵥ s) 1 • ![1, 0, 0, 0] := by
            rw [hTi_e3, h1, Matrix.mulVec_smul, hT_a]
        _ = ![((uBlkLM B)ᵀ *ᵥ s) 1, 0, 0, 0] := by ext i; fin_cases i <;> simp
    have hMr2 : Mᵀ *ᵥ Pi.single 2 1 = ![0, (vBlkLM B *ᵥ t) 0, 0, 0] := by
      have h1 : Bᵀ *ᵥ Pi.single 2 1 = (vBlkLM B *ᵥ t) 0 • ![b 0, b 1, 0, 0] := by
        ext j; fin_cases j
        · simpa [vBlkLM_apply] using hVfact B hB 0 0
        · simpa [vBlkLM_apply] using hVfact B hB 0 1
        · simpa using h22
        · simpa using h23
      calc Mᵀ *ᵥ Pi.single 2 1 = Tinvᵀ *ᵥ (Bᵀ *ᵥ (Tᵀ *ᵥ Pi.single 2 1)) := by
            rw [show Mᵀ = Tinvᵀ * Bᵀ * Tᵀ by simp [M, Matrix.transpose_mul, Matrix.mul_assoc],
              Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (vBlkLM B *ᵥ t) 0 • ![0, 1, 0, 0] := by rw [hT_r2, h1, Matrix.mulVec_smul, hTi_b]
        _ = ![0, (vBlkLM B *ᵥ t) 0, 0, 0] := by ext j; fin_cases j <;> simp
    have hMr3 : Mᵀ *ᵥ Pi.single 3 1 = ![0, (vBlkLM B *ᵥ t) 1, 0, 0] := by
      have h1 : Bᵀ *ᵥ Pi.single 3 1 = (vBlkLM B *ᵥ t) 1 • ![b 0, b 1, 0, 0] := by
        ext j; fin_cases j
        · simpa [vBlkLM_apply] using hVfact B hB 1 0
        · simpa [vBlkLM_apply] using hVfact B hB 1 1
        · simpa using h32
        · simpa using h33
      calc Mᵀ *ᵥ Pi.single 3 1 = Tinvᵀ *ᵥ (Bᵀ *ᵥ (Tᵀ *ᵥ Pi.single 3 1)) := by
            rw [show Mᵀ = Tinvᵀ * Bᵀ * Tᵀ by simp [M, Matrix.transpose_mul, Matrix.mul_assoc],
              Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (vBlkLM B *ᵥ t) 1 • ![0, 1, 0, 0] := by rw [hT_r3, h1, Matrix.mulVec_smul, hTi_b]
        _ = ![0, (vBlkLM B *ᵥ t) 1, 0, 0] := by ext j; fin_cases j <;> simp
    exact ⟨by simpa using congrFun hMc2 1, by simpa using congrFun hMc3 1,
      by simpa using congrFun hMr2 0, by simpa using congrFun hMr3 0,
      by simpa using congrFun hMc2 2, by simpa using congrFun hMc3 2,
      by simpa using congrFun hMc2 3, by simpa using congrFun hMc3 3,
      by simpa using congrFun hMc2 0, by simpa using congrFun hMr2 1⟩
  have hRank'' (M : Mat4) (hM : M ∈ S'') : finrank ℂ (LinearMap.range M.mulVecLin) ≤ 2 := by
    obtain ⟨B, hB, rfl⟩ := hM
    have hle1 : LinearMap.range (T * B * Tinv).mulVecLin ≤
        (LinearMap.range B.mulVecLin).map T.mulVecLin := by
      rintro _ ⟨v, rfl⟩; exact ⟨B *ᵥ (Tinv *ᵥ v), ⟨Tinv *ᵥ v, rfl⟩, by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
    exact (Submodule.finrank_mono hle1).trans ((Submodule.finrank_map_le _ _).trans (hRank' B hB))
  have hM10 (M : S'') : M.1 1 0 = 0 := by
    let e02 : S'' →ₗ[ℂ] ℂ := ⟨⟨fun Z => Z.1 0 2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let e21 : S'' →ₗ[ℂ] ℂ := ⟨⟨fun Z => Z.1 2 1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let e10 : S'' →ₗ[ℂ] ℂ := ⟨⟨fun Z => Z.1 1 0, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    obtain ⟨Bp, hBp, hp0⟩ := hp0nz; obtain ⟨Bq, hBq, hq0⟩ := hq0nz
    exact mul_three_lin_force_third e02 e21 e10 (fun Z => by
      obtain ⟨B, hB, hZeq⟩ := Z.2
      obtain ⟨h12, _, h20, _, h22, _, _, _, _, _⟩ := hS''form B hB
      have hm := submatrix_three_det_eq_zero_of_rank_le_two (hRank'' Z.1 Z.2) ![0, 1, 2] ![0, 1, 2]
      rw [Matrix.det_fin_three] at hm
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← hZeq, conjT,
        LinearMap.coe_mk, AddHom.coe_mk] at hm
      change Z.1 0 2 * Z.1 2 1 * Z.1 1 0 = 0; rw [← hZeq]
      change (T * B * Tinv) 0 2 * (T * B * Tinv) 2 1 * (T * B * Tinv) 1 0 = 0
      rw [h12, h20, h22] at hm; linear_combination hm)
      ⟨⟨T * Bp * Tinv, ⟨Bp, hBp, rfl⟩⟩, by
        change (T * Bp * Tinv) 0 2 ≠ 0; rw [(hS''form Bp hBp).2.2.2.2.2.2.2.2.1]; exact hp0⟩
      ⟨⟨T * Bq * Tinv, ⟨Bq, hBq, rfl⟩⟩, by
        change (T * Bq * Tinv) 2 1 ≠ 0; rw [(hS''form Bq hBq).2.2.2.2.2.2.2.2.2]; exact hq0⟩ M
  let V'' : Submodule ℂ Vec4 := LinearMap.ker (LinearMap.proj (1 : Fin 4))
  let W'' : Submodule ℂ Vec4 := ℂ ∙ (Pi.single (0 : Fin 4) (1 : ℂ) : Vec4)
  have hV'' : finrank ℂ V'' = 3 := by
    have hr := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 1)
    rw [LinearMap.range_eq_top.mpr fun c => ⟨Pi.single 1 c, by simp⟩,
      finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hr
    change finrank ℂ (LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 1)) = 3
    omega
  have hW'' : finrank ℂ W'' = 1 :=
    finrank_span_singleton fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 0)
  have hinjTi : Function.Injective Tinv.mulVecLin := fun x y h => by
    simpa [Matrix.mulVec_mulVec, hTTi] using congrArg (T *ᵥ ·) h
  refine ⟨V''.map Tinv.mulVecLin, W''.map Tinv.mulVecLin,
    (Submodule.equivMapOfInjective _ hinjTi V'').symm.finrank_eq.trans hV'',
    (Submodule.equivMapOfInjective _ hinjTi W'').symm.finrank_eq.trans hW'', ?_⟩
  rintro B hB _ ⟨v, hv, rfl⟩
  have hComp : (T * B * Tinv) *ᵥ v ∈ W'' := by
    obtain ⟨h12, h13, h20, h30, h22, h23, h32, h33, _, _⟩ := hS''form B hB
    have h10 : (T * B * Tinv) 1 0 = 0 := hM10 ⟨T * B * Tinv, ⟨B, hB, rfl⟩⟩
    have hv1 : v 1 = 0 := LinearMap.mem_ker.mp hv
    refine Submodule.mem_span_singleton.mpr ⟨((T * B * Tinv) *ᵥ v) 0, funext fun i => ?_⟩
    fin_cases i
    · simp
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv1, h10, h12, h13]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv1, h20, h22, h23]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv1, h30, h32, h33]
  refine Submodule.mem_map.mpr ⟨(T * B * Tinv) *ᵥ v, hComp, ?_⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hTiT,
    Matrix.one_mul]

/-- Every kernel-free all-singular complex subspace `S ⊆ M_4(ℂ)` whose elements all have rank at
most `2` is `(3, 1)`-compressed (`∃ V₃ W₁, dim V₃ = 3, dim W₁ = 1, S(V₃) ⊆ W₁`).
Source context: arXiv:1708.00029, Thm. 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem allSingular_rank_le_two_compressed_three_one_fin_four
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hNoR : ∀ x : Fin 4 → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    (hNoL : ∀ y : Fin 4 → ℂ, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0)
    (hRank : ∀ M ∈ S, finrank ℂ (LinearMap.range M.mulVecLin) ≤ 2) :
    ∃ V W : Submodule ℂ (Fin 4 → ℂ),
      finrank ℂ V = 3 ∧ finrank ℂ W = 1 ∧ ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W := by
  have hNotLe1 : ¬ ∀ M ∈ S, finrank ℂ (LinearMap.range M.mulVecLin) ≤ 1 := by
    intro h1
    rcases allSingular_rank_le_one_fin_four S h1 with ⟨a, ha0, hImg⟩ | ⟨V₃, hV₃, hKer⟩
    · obtain ⟨y, hy0, hya⟩ : ∃ y : Vec4, y ≠ 0 ∧ y ⬝ᵥ a = 0 := by
        by_cases h0 : a 0 = 0
        · exact ⟨![1, 0, 0, 0],
            fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 0),
            by simp [dotProduct, Fin.sum_univ_four, h0]⟩
        · exact ⟨![-a 1, a 0, 0, 0], fun h => h0 (by simpa using congrFun h 1),
            by simp [dotProduct, Fin.sum_univ_four]; ring⟩
      exact hy0 (hNoL y fun M hM => funext fun j => by
        rw [show (Mᵀ *ᵥ y) j = y ⬝ᵥ (M *ᵥ Pi.single j 1) by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_single, mul_one]]
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hImg M hM ⟨Pi.single j 1, rfl⟩)
        change c • a = M *ᵥ Pi.single j 1 at hc
        rw [← hc, dotProduct_smul, hya, smul_zero]; rfl)
    · obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := V₃)
        fun hb => by rw [hb, finrank_bot] at hV₃; omega
      exact hx0 (hNoR x fun M hM => hKer M hM x hxV)
  push Not at hNotLe1; obtain ⟨A, hAS, hAgt1⟩ := hNotLe1
  have hA2 : finrank ℂ (LinearMap.range A.mulVecLin) = 2 := by have := hRank A hAS; omega
  obtain ⟨P, Q, ⟨⟨P, Pinv, hPPi, hPiP⟩, rfl⟩, ⟨⟨Q, Qinv, hQQi, hQiQ⟩, rfl⟩, hPAQ⟩ :=
    exists_units_mul_eq_diag1100 hA2
  let lr : Mat4 →ₗ[ℂ] Mat4 :=
    ⟨⟨fun M => P * M * Q, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => by simp⟩
  let S' : Submodule ℂ Mat4 := S.map lr
  have hNoR' (x : Vec4) (hx : ∀ M ∈ S', M *ᵥ x = 0) : x = 0 := by
    have hQx : Q *ᵥ x = 0 := hNoR (Q *ᵥ x) fun M hM => by
      have h1 := congrArg (Pinv *ᵥ ·) (hx (P * M * Q) ⟨M, hM, rfl⟩)
      simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPiP] using h1
    simpa [Matrix.mulVec_mulVec, hQiQ] using congrArg (Qinv *ᵥ ·) hQx
  have hNoL' (y : Vec4) (hy : ∀ M ∈ S', Mᵀ *ᵥ y = 0) : y = 0 := by
    have hPy : Pᵀ *ᵥ y = 0 := hNoL (Pᵀ *ᵥ y) fun M hM => by
      have h1 := congrArg (Qinvᵀ *ᵥ ·) (hy (P * M * Q) ⟨M, hM, rfl⟩)
      rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_zero,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hQQi,
        Matrix.transpose_one, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
    simpa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPPi] using congrArg (Pinvᵀ *ᵥ ·) hPy
  have hRank' (M : Mat4) (hM : M ∈ S') : finrank ℂ (LinearMap.range M.mulVecLin) ≤ 2 := by
    obtain ⟨B, hBS, rfl⟩ := hM
    have hle1 : LinearMap.range (P * B * Q).mulVecLin ≤
        (LinearMap.range B.mulVecLin).map P.mulVecLin := by
      rintro _ ⟨v, rfl⟩; exact ⟨B *ᵥ (Q *ᵥ v), ⟨Q *ᵥ v, rfl⟩, by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
    exact (Submodule.finrank_mono hle1).trans ((Submodule.finrank_map_le _ _).trans (hRank B hBS))
  obtain ⟨a, b, s, t, hsa, _, hba, hb0, hY0, hUfact, hVfact, hp0nz, hq0nz⟩ :=
    rank_le_two_diag1100_factor S' ⟨A, hAS, hPAQ⟩ hNoR' hNoL' hRank'
  obtain ⟨V', W', hV', hW', hComp'⟩ :=
    rank_le_two_diag1100_finish S' hRank' hsa hba hb0 hY0 hUfact hVfact hp0nz hq0nz
  have hinjQ : Function.Injective Q.mulVecLin := fun x y h => by
    simpa [Matrix.mulVec_mulVec, hQiQ] using congrArg (Qinv *ᵥ ·) h
  have hinjPi : Function.Injective Pinv.mulVecLin := fun x y h => by
    simpa [Matrix.mulVec_mulVec, hPPi] using congrArg (P *ᵥ ·) h
  refine ⟨V'.map Q.mulVecLin, W'.map Pinv.mulVecLin,
    (Submodule.equivMapOfInjective _ hinjQ V').symm.finrank_eq.trans hV',
    (Submodule.equivMapOfInjective _ hinjPi W').symm.finrank_eq.trans hW', ?_⟩
  rintro M hM _ ⟨v, hv, rfl⟩
  refine Submodule.mem_map.mpr ⟨(P * M * Q) *ᵥ v, hComp' _ ⟨M, hM, rfl⟩ v hv, ?_⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPiP,
    Matrix.one_mul]

end Matrix
