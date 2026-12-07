/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularLowRank
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticWordExpansion

/-!
# Rectangular rank-at-most-two compression and arbitrary-dimension rank-two word expansion

Proves the arbitrary-size rectangular rank-`≤ 1` dichotomy, left-right diagonal normalization,
and `(n - 1, 1)`-compression for kernel-free rank-`≤ 2` subspaces of `M_{m × n}(ℂ)` (`m ≥ 3`,
`n ≥ 4`), together with arbitrary-dimension `HasWordExpansion` for irreducible rank-`≤ 2` matrix
subspaces, advancing de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1,
lines 715--818:

1. `Matrix.rank_le_one_dichotomy_linearMap` and `Matrix.rank_le_one_dichotomy_rect`: every complex
   subspace of rank-`≤ 1` linear maps (or `p × q` matrices) has either a common 1-dimensional range
   or a common codimension-1 right kernel.
2. `Matrix.exists_units_mul_eq_diag_rect` and `Matrix.exists_units_mul_eq_diag11_rect`: left-right
   diagonal normal form for rectangular complex matrices of given rank.
3. `Matrix.submatrix_three_det_eq_zero_of_rank_le_two_rect`: vanishing of all `3 × 3` minors on
   rank-`≤ 2` rectangular matrices.
4. `Matrix.rank_le_two_compressed_pred_one_rect` (`m ≥ 3`, `n ≥ 4`) and
   `Matrix.allSingular_rank_le_two_compressed_pred_one` (`d ≥ 4`): every kernel-free subspace of
   rank-`≤ 2` matrices is `(n - 1, 1)`-compressed.
5. `Matrix.hasWordExpansion_of_irreducible_rank_le_two` (all `d ∈ ℕ`): every irreducible subspace
   of `M_d(ℂ)` whose elements all have rank at most `2` satisfies `HasWordExpansion`.

**Scope restriction (rank-`≤ 2` rectangular compression and word expansion):** Supplies the
arbitrary-dimension rank-`≤ 2` compression and word-expansion foundation for arXiv:1708.00029,
Theorem 4.1; see `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open Module (finrank)
open Submodule (finrank_mono mem_map mem_map_of_mem)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators

namespace Matrix

/-! ## Section 1: General rank-`≤ 1` dichotomy for linear maps and rectangular matrices -/

/-- Every complex subspace of rank-`≤ 1` linear maps `U →ₗ[ℂ] W` between finite-dimensional complex
vector spaces has either a common 1-dimensional range `ℂ ∙ a` or a common codimension-1 kernel
`V ≤ U` (`finrank ℂ V = finrank ℂ U - 1`). Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem rank_le_one_dichotomy_linearMap {U W : Type*}
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (S : Submodule ℂ (U →ₗ[ℂ] W))
    (hRank : ∀ f ∈ S, finrank ℂ (range f) ≤ 1) :
    (∃ a : W, a ≠ 0 ∧ ∀ f ∈ S, range f ≤ ℂ ∙ a) ∨
    (∃ V : Submodule ℂ U, finrank ℂ V = finrank ℂ U - 1 ∧
      ∀ f ∈ S, ∀ v ∈ V, f v = 0) := by
  by_cases hBot : S = ⊥
  · right
    by_cases hU0 : finrank ℂ U = 0
    · exact ⟨⊥, by simp [hU0], fun f hf _ _ => by
        rw [show f = 0 from (Submodule.mem_bot (R := ℂ)).mp (hBot ▸ hf)]; simp⟩
    · let b := Module.finBasisOfFinrankEq ℂ U rfl
      let i0 : Fin (finrank ℂ U) := ⟨0, Nat.pos_of_ne_zero hU0⟩
      let φ : U →ₗ[ℂ] ℂ := b.coord i0
      refine ⟨ker φ, ?_, fun f hf _ _ => by
        rw [show f = 0 from (Submodule.mem_bot (R := ℂ)).mp (hBot ▸ hf)]; simp⟩
      have hr := LinearMap.finrank_range_add_finrank_ker φ
      have htop : range φ = ⊤ := eq_top_iff.mpr fun c _ =>
        ⟨c • b i0, by simp [φ, map_smul, b.coord_apply, b.repr_self]⟩
      rw [htop, finrank_top, Module.finrank_self] at hr; omega
  have hSp {f : U →ₗ[ℂ] W} (hf : f ∈ S) {u : U} (hu : f u ≠ 0) : (ℂ ∙ f u) = range f :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨u, rfl⟩))
      (by rw [finrank_span_singleton hu]
          exact (le_antisymm (hRank f hf) (Nat.pos_of_ne_zero fun h0 =>
            hu ((Submodule.mem_bot (R := ℂ)).mp
              (Submodule.finrank_eq_zero.mp h0 ▸ ⟨u, rfl⟩)))).symm)
  obtain ⟨A, hAS, hAne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hBot
  obtain ⟨w, haw⟩ : ∃ w : U, A w ≠ 0 := by_contra fun h =>
    hAne (LinearMap.ext (by push Not at h; exact h))
  set a : W := A w
  by_cases hImg : ∀ B ∈ S, range B ≤ ℂ ∙ a
  · exact Or.inl ⟨a, haw, hImg⟩
  · right; push Not at hImg; obtain ⟨B₀, hB₀S, hB₀Img⟩ := hImg
    have hKer (B : U →ₗ[ℂ] W) (hBS : B ∈ S) (hBI : ¬ range B ≤ ℂ ∙ a) : ker A ≤ ker B := by
      obtain ⟨v, hbv⟩ : ∃ v : U, B v ∉ ℂ ∙ a := by_contra fun h =>
        hBI fun _ ⟨v, hv⟩ => by push Not at h; exact hv ▸ h v
      have hBsp := hSp hBS fun h => hbv (h ▸ Submodule.zero_mem _)
      intro x hxA; rw [mem_ker] at hxA ⊢; by_contra hBx
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by rw [hBsp]; exact ⟨x, rfl⟩)
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (by rw [hBsp]; exact ⟨w, rfl⟩)
      have hu1 : (A + B) x = c • B v := by simp [hxA, hc]
      have hABsp := hSp (S.add_mem hAS hBS) (u := x) (hu1 ▸ smul_ne_zero
        (fun h0 => hBx (by rw [← hc, h0, zero_smul])) fun h => hbv (h ▸ Submodule.zero_mem _))
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (by
        rw [hABsp]; exact ⟨w, show (A + B) w = a + d • B v by simp [a, hd]⟩)
      rw [hu1, smul_smul] at ht
      have ha : a = (t * c - d) • B v := by rw [sub_smul]; exact eq_sub_of_add_eq ht.symm
      exact hbv (Submodule.mem_span_singleton.mpr ⟨(t * c - d)⁻¹, by
        rw [ha, smul_smul, inv_mul_cancel₀ fun h0 => haw (by rw [ha, h0, zero_smul]), one_smul]⟩)
    have hKerDim : finrank ℂ (ker A) = finrank ℂ U - 1 := by
      have hr := LinearMap.finrank_range_add_finrank_ker A
      rw [← hSp hAS haw, finrank_span_singleton haw] at hr; omega
    refine ⟨ker A, hKerDim, fun C hCS x hxK => ?_⟩
    by_cases hC : range C ≤ ℂ ∙ a
    · have hBC : ¬ range (B₀ + C) ≤ ℂ ∙ a := fun hle => hB₀Img fun _ ⟨v, hv⟩ =>
        hv ▸ (show B₀ v = (B₀ + C) v - C v by simp) ▸
          Submodule.sub_mem _ (hle ⟨v, rfl⟩) (hC ⟨v, rfl⟩)
      have h1 : B₀ x = 0 := mem_ker.mp (hKer B₀ hB₀S hB₀Img hxK)
      simpa [h1] using mem_ker.mp (hKer _ (S.add_mem hB₀S hCS) hBC hxK)
    · exact mem_ker.mp (hKer C hCS hC hxK)

/-- **Rectangular rank-`≤ 1` dichotomy.** Every complex subspace `S ≤ M_{p × q}(ℂ)` of rank-`≤ 1`
matrices has either a common 1-dimensional column space `ℂ ∙ a` or a common codimension-1 right
kernel `V ≤ ℂ^q` (`finrank ℂ V = q - 1`). Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem rank_le_one_dichotomy_rect {p q : ℕ} (S : Submodule ℂ (Matrix (Fin p) (Fin q) ℂ))
    (hRank : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 1) :
    (∃ a : Fin p → ℂ, a ≠ 0 ∧ ∀ M ∈ S, range M.mulVecLin ≤ ℂ ∙ a) ∨
    (∃ V : Submodule ℂ (Fin q → ℂ), finrank ℂ V = q - 1 ∧ ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v = 0) := by
  let e : Matrix (Fin p) (Fin q) ℂ ≃ₗ[ℂ] ((Fin q → ℂ) →ₗ[ℂ] (Fin p → ℂ)) := Matrix.toLin'
  rcases rank_le_one_dichotomy_linearMap (S.map e.toLinearMap) (by
      rintro _ ⟨M, hM, rfl⟩; exact hRank M hM) with ⟨a, ha0, ha⟩ | ⟨V, hV, hKer⟩
  · exact Or.inl ⟨a, ha0, fun M hM => ha (e M) (mem_map_of_mem hM)⟩
  · rw [Module.finrank_fin_fun] at hV
    exact Or.inr ⟨V, hV, fun M hM v hv => hKer (e M) (mem_map_of_mem hM) v hv⟩

/-! ## Section 2: Rectangular left-right diagonal normal form and `3 × 3` minors -/

private theorem isUnit_of_isCompl_cols_gen {d r s : ℕ} (hrs : r + s = d)
    {U K : Submodule ℂ (Fin d → ℂ)} (hDisj : U ⊓ K = ⊥)
    {u : Fin r → (Fin d → ℂ)} {k : Fin s → (Fin d → ℂ)}
    (huM : ∀ i, u i ∈ U) (hkM : ∀ j, k j ∈ K)
    (huLi : LinearIndependent ℂ u) (hkLi : LinearIndependent ℂ k) :
    let e : Fin r ⊕ Fin s ≃ Fin d := finSumFinEquiv.trans (finCongr hrs)
    IsUnit (Matrix.of fun i j : Fin d => Sum.elim u k (e.symm j) i) := by
  intro e; refine Matrix.linearIndependent_col_iff_isUnit.mp ?_
  change LinearIndependent ℂ (fun j : Fin d => Sum.elim u k (e.symm j))
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : (∑ a : Fin r, c (e (.inl a)) • u a) + (∑ b : Fin s, c (e (.inr b)) • k b) = 0 := by
    rw [show (∑ a : Fin r, c (e (.inl a)) • u a) + (∑ b : Fin s, c (e (.inr b)) • k b) =
        ∑ x : Fin r ⊕ Fin s, c (e x) • Sum.elim u k x by rw [Fintype.sum_sum_type]; rfl]
    exact (Finset.sum_congr rfl fun x _ => by simp only [Equiv.symm_apply_apply]).trans
      ((Equiv.sum_comp e _).trans hc)
  have hU0 : (∑ a : Fin r, c (e (.inl a)) • u a) = 0 := (Submodule.mem_bot (R := ℂ)).mp <|
    hDisj ▸ ⟨Submodule.sum_mem _ fun a _ => U.smul_mem _ (huM a), eq_neg_of_add_eq_zero_left hsum ▸
      Submodule.neg_mem _ (Submodule.sum_mem _ fun b _ => K.smul_mem _ (hkM b))⟩
  have hU := Fintype.linearIndependent_iff.mp huLi (fun a => c (e (.inl a))) hU0
  have hK := Fintype.linearIndependent_iff.mp hkLi (fun b => c (e (.inr b)))
    (by rwa [hU0, zero_add] at hsum)
  intro j; rcases h : e.symm j with a | b
  · simpa [show e (.inl a) = j from by rw [← h, e.apply_symm_apply]] using hU a
  · simpa [show e (.inr b) = j from by rw [← h, e.apply_symm_apply]] using hK b

/-- **Rectangular left-right diagonal normal form.** Any matrix `A ∈ M_{m × n}(ℂ)` of rank `r`
satisfies `P * A * Q = diag(1, …, 1, 0, …, 0)` (`r` ones) for invertible `P ∈ M_m(ℂ)` and
`Q ∈ M_n(ℂ)`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_units_mul_eq_diag_rect {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hRank : finrank ℂ (range A.mulVecLin) = r) :
    ∃ (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ),
      IsUnit P ∧ IsUnit Q ∧
      P * A * Q = Matrix.of fun (i : Fin m) (j : Fin n) =>
        if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r then (1 : ℂ) else 0 := by
  have hhr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [hRank, Module.finrank_fin_fun] at hhr
  have hrm : r ≤ m := by
    simpa [hRank, Module.finrank_fin_fun] using Submodule.finrank_le (range A.mulVecLin)
  have hKdim : finrank ℂ (ker A.mulVecLin) = n - r := by omega
  obtain ⟨U, hKU⟩ := Submodule.exists_isCompl (ker A.mulVecLin)
  have hUdim : finrank ℂ U = r := by
    have h := Submodule.finrank_add_eq_of_isCompl hKU
    rw [hKdim, Module.finrank_fin_fun] at h; omega
  let bU := Module.finBasisOfFinrankEq ℂ U hUdim
  let bK := Module.finBasisOfFinrankEq ℂ (ker A.mulVecLin) hKdim
  let u : Fin r → (Fin n → ℂ) := fun i => (bU i : Fin n → ℂ)
  let k : Fin (n - r) → (Fin n → ℂ) := fun j => (bK j : Fin n → ℂ)
  have huLi : LinearIndependent ℂ u := bU.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have hkLi : LinearIndependent ℂ k :=
    bK.linearIndependent.map' (ker A.mulVecLin).subtype (Submodule.ker_subtype _)
  have hrs_n : r + (n - r) = n := by omega
  have hrs_m : r + (m - r) = m := by omega
  let en : Fin r ⊕ Fin (n - r) ≃ Fin n := finSumFinEquiv.trans (finCongr hrs_n)
  let em : Fin r ⊕ Fin (m - r) ≃ Fin m := finSumFinEquiv.trans (finCongr hrs_m)
  let Q : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => Sum.elim u k (en.symm j) i
  have hQ : IsUnit Q := isUnit_of_isCompl_cols_gen hrs_n hKU.symm.inf_eq_bot
    (fun i => (bU i).2) (fun j => (bK j).2) huLi hkLi
  have hAuLi : LinearIndependent ℂ (fun i => A *ᵥ u i) :=
    Fintype.linearIndependent_iff.mpr fun c hc => Fintype.linearIndependent_iff.mp huLi c <|
      (Submodule.mem_bot (R := ℂ)).mp <| hKU.inf_eq_bot ▸
        ⟨mem_ker.mpr (by simpa [Matrix.mulVec_sum, Matrix.mulVec_smul] using hc),
        Submodule.sum_mem _ fun i _ => U.smul_mem _ (bU i).2⟩
  obtain ⟨W, hRW⟩ := Submodule.exists_isCompl (range A.mulVecLin)
  have hWdim : finrank ℂ W = m - r := by
    have h := Submodule.finrank_add_eq_of_isCompl hRW
    rw [hRank, Module.finrank_fin_fun] at h; omega
  let bW := Module.finBasisOfFinrankEq ℂ W hWdim
  obtain ⟨⟨P₀, P₀i, hP₀P₀i, hP₀iP₀⟩, hP₀eq⟩ := isUnit_of_isCompl_cols_gen hrs_m hRW.inf_eq_bot
    (fun i => (⟨u i, rfl⟩ : A *ᵥ u i ∈ range A.mulVecLin)) (fun j => (bW j).2) hAuLi
    (bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W))
  change P₀ = Matrix.of
    (fun i j => Sum.elim (fun i => A *ᵥ u i) (fun j => (bW j : Fin m → ℂ)) (em.symm j) i) at hP₀eq
  let Er : Matrix (Fin m) (Fin n) ℂ :=
    Matrix.of fun (i : Fin m) (j : Fin n) => if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r then (1 : ℂ) else 0
  refine ⟨P₀i, Q, ⟨⟨P₀i, P₀, hP₀iP₀, hP₀P₀i⟩, rfl⟩, hQ, ?_⟩
  rw [Matrix.mul_assoc, show A * Q = P₀ * Er by
    ext i j; rcases h : en.symm j with a | b
    · have hjv : (j : ℕ) = (a : ℕ) := by
        simp [show j = en (.inl a) by rw [← h, en.apply_symm_apply], en]
      have hAQ : (A * Q) i j = (A *ᵥ u a) i := by
        simp [Matrix.mul_apply, Q, h, Matrix.mulVec, dotProduct]
      rw [hAQ, Matrix.mul_apply, Finset.sum_eq_single (em (.inl a)) (fun l _ hl => by
        simp only [Er, Matrix.of_apply]
        have hne : (l : ℕ) ≠ (j : ℕ) := fun heq => hl <| Fin.ext <| by simp [em, hjv, heq]
        simp [hne]) (fun hmem => absurd (Finset.mem_univ _) hmem)]
      have hemv : ((em (.inl a) : Fin m) : ℕ) = (a : ℕ) := by simp [em]
      simp [Er, hP₀eq, hemv, hjv, a.2]
    · have hge : ¬ (j : ℕ) < r := by
        simp [show j = en (.inr b) by rw [← h, en.apply_symm_apply], en]
      have hk0 : (A *ᵥ k b) i = 0 := congrFun (mem_ker.mp (bK b).2) i
      have hAQ : (A * Q) i j = 0 := by
        simpa [Matrix.mul_apply, Q, h, Matrix.mulVec, dotProduct] using hk0
      rw [hAQ, Matrix.mul_apply]; symm
      exact Finset.sum_eq_zero fun l _ => by
        simp only [Er, Matrix.of_apply]
        have hf : ¬ ((l : ℕ) = (j : ℕ) ∧ (l : ℕ) < r) := fun ⟨heq, hlt⟩ => hge (heq ▸ hlt)
        simp [hf],
    ← Matrix.mul_assoc, hP₀iP₀, Matrix.one_mul]

/-- Left-right normal form `diag(1, 1, 0, …)` for a rank-2 matrix in `M_{m × n}(ℂ)`.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_units_mul_eq_diag11_rect {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hRank : finrank ℂ (range A.mulVecLin) = 2) :
    ∃ (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ),
      IsUnit P ∧ IsUnit Q ∧
      P * A * Q = Matrix.of fun (i : Fin m) (j : Fin n) =>
        if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < 2 then (1 : ℂ) else 0 :=
  exists_units_mul_eq_diag_rect hRank

/-- Every `3 × 3` minor of a rank-`≤ 2` rectangular complex matrix vanishes.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem submatrix_three_det_eq_zero_of_rank_le_two_rect {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ}
    (hRank : finrank ℂ (range M.mulVecLin) ≤ 2) (r : Fin 3 → Fin m) (c : Fin 3 → Fin n) :
    (M.submatrix r c).det = 0 := by
  by_contra hne
  have hli := Matrix.linearIndependent_col_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  have hliR : LinearIndependent ℂ (fun k : Fin 3 =>
      (⟨M *ᵥ Pi.single (c k) 1, ⟨Pi.single (c k) 1, rfl⟩⟩ : range M.mulVecLin)) := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    refine Fintype.linearIndependent_iff.mp hli a (funext fun i => ?_)
    have hri := congrFun (congrArg Subtype.val ha) (r i)
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec_single_one, ZeroMemClass.coe_zero, Pi.zero_apply] at hri
    simpa [Finset.sum_apply, Matrix.submatrix_apply] using hri
  have h3 := hliR.fintype_card_le_finrank
  simp only [Fintype.card_fin] at h3; omega

/-! ## Section 3: Rectangular rank-`≤ 2` `(n - 1, 1)`-compression (`m ≥ 3`, `n ≥ 4`) -/

private theorem eq_zero_of_lin_mul_lin_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f g : V →ₗ[ℂ] ℂ) (hf : ∃ x, f x ≠ 0) (hZ : ∀ v, f v * g v = 0) : ∀ v, g v = 0 := by
  obtain ⟨x, hx⟩ := hf; have hgx : g x = 0 := (mul_eq_zero.mp (hZ x)).resolve_left hx; intro v
  by_cases hfv : f v ≠ 0
  · exact (mul_eq_zero.mp (hZ v)).resolve_left hfv
  · push Not at hfv
    have hgxv : g (x + v) = 0 :=
      (mul_eq_zero.mp (hZ (x + v))).resolve_left (by simp [map_add, hfv, hx])
    simpa [map_add, hgx] using hgxv

private theorem finrank_range_le_one_of_two_rows_minor_zero {k : ℕ}
    {M : Matrix (Fin 2) (Fin k) ℂ}
    (hMin : ∀ j₁ j₂ : Fin k, M 0 j₁ * M 1 j₂ - M 0 j₂ * M 1 j₁ = 0) :
    finrank ℂ (range M.mulVecLin) ≤ 1 := by
  by_cases hM0 : M = 0
  · rw [hM0, Matrix.mulVecLin_zero, LinearMap.range_zero, finrank_bot]; exact Nat.zero_le _
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, M *ᵥ Pi.single j₀ 1 ≠ 0 := by_contra fun h => hM0 <| by
    push Not at h; ext i j; simpa [Matrix.mulVec_single_one] using congrFun (h j) i
  set w : Fin 2 → ℂ := M *ᵥ Pi.single j₀ 1
  have hCol (j : Fin k) : M *ᵥ Pi.single j 1 ∈ ℂ ∙ w := by
    have hcr : w 0 * M 1 j - M 0 j * w 1 = 0 := by
      simpa [w, Matrix.mulVec_single_one] using hMin j₀ j
    by_cases hw0 : w 0 ≠ 0
    · refine Submodule.mem_span_singleton.mpr ⟨M 0 j / w 0, funext fun i => ?_⟩
      fin_cases i
      · exact (div_mul_cancel₀ _ hw0).trans (by rw [Matrix.mulVec_single_one]; rfl)
      · change M 0 j / w 0 * w 1 = (M *ᵥ Pi.single j 1) 1
        rw [Matrix.mulVec_single_one, Matrix.col_apply]
        exact mul_left_cancel₀ hw0 (by
          rw [mul_comm (w 0), mul_assoc, mul_comm (w 1), ← mul_assoc, div_mul_cancel₀ _ hw0]
          linear_combination -hcr)
    · push Not at hw0
      have hw1 : w 1 ≠ 0 := fun h1 => hj₀ (funext fun i => by fin_cases i <;> assumption)
      refine Submodule.mem_span_singleton.mpr ⟨M 1 j / w 1, funext fun i => ?_⟩
      fin_cases i
      · change M 1 j / w 1 * w 0 = (M *ᵥ Pi.single j 1) 0
        rw [hw0, mul_zero, Matrix.mulVec_single_one, Matrix.col_apply]
        rw [hw0, zero_mul, zero_sub, neg_eq_zero] at hcr
        exact ((mul_eq_zero.mp hcr).resolve_right hw1).symm
      · exact (div_mul_cancel₀ _ hw1).trans (by rw [Matrix.mulVec_single_one]; rfl)
  refine (finrank_mono (show range M.mulVecLin ≤ ℂ ∙ w by
    rintro _ ⟨v, rfl⟩
    rw [show v = ∑ j : Fin k, v j • Pi.single j (1 : ℂ) from funext fun a => by
      simp [Finset.sum_apply, Pi.single_apply], map_sum]
    exact Submodule.sum_mem _ fun j _ => by
      rw [map_smul]; exact Submodule.smul_mem _ _ (hCol j))).trans
    (by rw [finrank_span_singleton hj₀])

private lemma sum_fin_two_of_eq_zero_ge {d : ℕ} (hd : 2 ≤ d) (f : Fin d → ℂ)
    (hf : ∀ l : Fin d, 2 ≤ (l : ℕ) → f l = 0) :
    ∑ l : Fin d, f l = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := fun h => by simpa using congrArg Fin.val h
  rw [← Finset.sum_subset (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin d)))
    (fun l _ hl => hf l <| by
      by_contra hlt; apply hl; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases (by omega : (l : ℕ) = 0 ∨ (l : ℕ) = 1) with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)), Finset.sum_pair h01]

private def blockDiag2Id (d : ℕ) (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j =>
    if hi : (i : ℕ) < 2 then if hj : (j : ℕ) < 2 then T ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if i = j then 1 else 0

private lemma blockDiag2Id_apply_lt_lt {d : ℕ} (T : Matrix (Fin 2) (Fin 2) ℂ)
    {i j : Fin d} (hi : (i : ℕ) < 2) (hj : (j : ℕ) < 2) :
    blockDiag2Id d T i j = T ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp only [blockDiag2Id, Matrix.of_apply, hi, hj, ↓reduceDIte]

private lemma blockDiag2Id_apply_lt_ge {d : ℕ} (T : Matrix (Fin 2) (Fin 2) ℂ)
    {i j : Fin d} (hi : (i : ℕ) < 2) (hj : ¬ (j : ℕ) < 2) : blockDiag2Id d T i j = 0 := by
  simp only [blockDiag2Id, Matrix.of_apply, hi, hj, ↓reduceDIte]

private lemma blockDiag2Id_apply_ge {d : ℕ} (T : Matrix (Fin 2) (Fin 2) ℂ)
    {i j : Fin d} (hi : ¬ (i : ℕ) < 2) : blockDiag2Id d T i j = if i = j then 1 else 0 := by
  simp only [blockDiag2Id, Matrix.of_apply, hi, ↓reduceDIte]

private theorem blockDiag2Id_mul {d : ℕ} (hd : 2 ≤ d) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiag2Id d A * blockDiag2Id d B = blockDiag2Id d (A * B) := by
  ext i j; rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < 2
  · by_cases hj : (j : ℕ) < 2
    · rw [blockDiag2Id_apply_lt_lt _ hi hj, sum_fin_two_of_eq_zero_ge hd _ (fun l hl => by
        rw [blockDiag2Id_apply_lt_ge _ hi (by omega), zero_mul]),
        blockDiag2Id_apply_lt_lt _ hi (by simp), blockDiag2Id_apply_lt_lt _ (by simp) hj,
        blockDiag2Id_apply_lt_lt _ hi (by simp), blockDiag2Id_apply_lt_lt _ (by simp) hj]
      simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]
    · rw [blockDiag2Id_apply_lt_ge _ hi hj]
      exact Finset.sum_eq_zero fun l _ => by
        by_cases hl : (l : ℕ) < 2
        · rw [blockDiag2Id_apply_lt_ge _ hl hj, mul_zero]
        · rw [blockDiag2Id_apply_lt_ge _ hi hl, zero_mul]
  · rw [blockDiag2Id_apply_ge _ hi, Finset.sum_eq_single i (fun l _ hli => by
        rw [blockDiag2Id_apply_ge _ hi]; simp [hli.symm])
      (fun h => absurd (Finset.mem_univ i) h),
      blockDiag2Id_apply_ge _ hi, blockDiag2Id_apply_ge _ hi]; simp

private theorem blockDiag2Id_one (d : ℕ) :
    blockDiag2Id d (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j; simp only [blockDiag2Id, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : (i : ℕ) < 2
  · by_cases hj : (j : ℕ) < 2
    · simp only [hi, hj, ↓reduceDIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i, hi⟩ : Fin 2) ≠ ⟨j, hj⟩ := fun h =>
          hij (Fin.ext (congrArg (Fin.val (n := 2)) h))
        simp [hij, hne]
    · simp [hi, hj, show i ≠ j from fun h => hj (h ▸ hi)]
  · simp [hi]

private def uBlkRect {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n) :
    Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin (n - 2)) ℂ :=
  ⟨⟨fun B a b => B ⟨a.1, by omega⟩ ⟨2 + b.1, by omega⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private def vBlkRect {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n) :
    Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin (m - 2)) (Fin 2) ℂ :=
  ⟨⟨fun B a b => B ⟨2 + a.1, by omega⟩ ⟨b.1, by omega⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private lemma uBlkRect_apply {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n) (B : Matrix (Fin m) (Fin n) ℂ)
    (a : Fin 2) (b : Fin (n - 2)) :
    uBlkRect hm hn B a b = B ⟨a.1, by omega⟩ ⟨2 + b.1, by omega⟩ := rfl

private lemma vBlkRect_apply {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n) (B : Matrix (Fin m) (Fin n) ℂ)
    (a : Fin (m - 2)) (b : Fin 2) :
    vBlkRect hm hn B a b = B ⟨2 + a.1, by omega⟩ ⟨b.1, by omega⟩ := rfl

private theorem rank_le_two_diag11_rect_factor {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n)
    (S' : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ))
    (hE₂ : (Matrix.of fun (i : Fin m) (j : Fin n) =>
        if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < 2 then (1 : ℂ) else 0) ∈ S')
    (hNoR' : ∀ x : Fin n → ℂ, (∀ M ∈ S', M *ᵥ x = 0) → x = 0)
    (hNoL' : ∀ y : Fin m → ℂ, (∀ M ∈ S', Mᵀ *ᵥ y = 0) → y = 0)
    (hRank' : ∀ M ∈ S', finrank ℂ (range M.mulVecLin) ≤ 2) :
    let uBlk := uBlkRect hm hn; let vBlk := vBlkRect hm hn
    ∃ a s : Fin 2 → ℂ, s ⬝ᵥ a = 1 ∧
      (∀ B ∈ S', ∀ (r : Fin m), 2 ≤ (r : ℕ) → ∀ (c : Fin n), 2 ≤ (c : ℕ) → B r c = 0) ∧
      (∀ B ∈ S', ∀ r : Fin 2, ∀ j : Fin (n - 2), uBlk B r j = a r * ((uBlk B)ᵀ *ᵥ s) j) ∧
      (∀ B ∈ S', ∀ i : Fin (m - 2), ∀ c : Fin 2,
        vBlk B i c = (vBlk B *ᵥ ![-s 1, s 0]) i * (![-a 1, a 0] : Fin 2 → ℂ) c) ∧
      (∃ B ∈ S', ((uBlk B)ᵀ *ᵥ s) ⟨0, by omega⟩ ≠ 0) ∧
      (∃ B ∈ S', (vBlk B *ᵥ ![-s 1, s 0]) ⟨0, by omega⟩ ≠ 0) := by
  intro uBlk vBlk
  let E₂ : Matrix (Fin m) (Fin n) ℂ :=
    Matrix.of fun (i : Fin m) (j : Fin n) => if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < 2 then (1 : ℂ) else 0
  let r0 : Fin m := ⟨0, by omega⟩; let r1 : Fin m := ⟨1, by omega⟩
  let c0 : Fin n := ⟨0, by omega⟩; let c1 : Fin n := ⟨1, by omega⟩
  have hMinor (B : Matrix (Fin m) (Fin n) ℂ) (hB : B ∈ S') (r : Fin 3 → Fin m) (c : Fin 3 → Fin n) :
      (B.submatrix r c).det = 0 := submatrix_three_det_eq_zero_of_rank_le_two_rect (hRank' B hB) r c
  have hYVU (B : Matrix (Fin m) (Fin n) ℂ) (hB : B ∈ S') {a : Fin m} {b : Fin n}
      (ha : 2 ≤ (a : ℕ)) (hb : 2 ≤ (b : ℕ)) :
      B a b = 0 ∧ B a c0 * B r0 b + B a c1 * B r1 b = 0 := by
    have h0 := hMinor B hB ![r0, r1, a] ![c0, c1, b]
    have h1 := hMinor (E₂ + B) (S'.add_mem hE₂ hB) ![r0, r1, a] ![c0, c1, b]
    have hm1 := hMinor ((-1 : ℂ) • E₂ + B) (S'.add_mem (S'.smul_mem (-1) hE₂) hB)
      ![r0, r1, a] ![c0, c1, b]
    rw [Matrix.det_fin_three] at h0 h1 hm1
    have ha0 : ¬ (a : ℕ) < 2 := by omega
    have hr0b : (r0 : ℕ) ≠ (b : ℕ) := by dsimp [r0]; omega
    have hr1b : (r1 : ℕ) ≠ (b : ℕ) := by dsimp [r1]; omega
    have hac0 : (a : ℕ) ≠ (c0 : ℕ) := by dsimp [c0]; omega
    have hac1 : (a : ℕ) ≠ (c1 : ℕ) := by dsimp [c1]; omega
    simp only [E₂, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, r0, r1, c0, c1, ha0, hr0b, hr1b, hac0, hac1,
      and_false, false_and, ↓reduceIte, zero_add, mul_zero, Nat.reduceEqDiff, Nat.reduceLT,
      and_self, mul_one] at h0 h1 hm1
    have h2 : ∀ z : ℂ, 2 * z = 0 → z = 0 := fun _ h => (mul_eq_zero.mp h).resolve_left two_ne_zero
    exact ⟨h2 _ (by linear_combination h1 + hm1 - 2 * h0),
      h2 _ (by linear_combination -(h1 - hm1) + (B r0 c0 + B r1 c1) * (h1 + hm1 - 2 * h0))⟩
  have hY0 (B : Matrix (Fin m) (Fin n) ℂ) (hB : B ∈ S') (a : Fin m) (ha : 2 ≤ (a : ℕ))
      (b : Fin n) (hb : 2 ≤ (b : ℕ)) : B a b = 0 := (hYVU B hB ha hb).1
  have hVnot0 : ∃ B ∈ S', ∃ c : Fin 2, vBlk B ⟨0, by omega⟩ c ≠ 0 := by
    by_contra h; push Not at h; let r2 : Fin m := ⟨2, by omega⟩
    have h0 := hNoL' (Pi.single r2 1) fun B hB => funext fun j => by
      simp only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply, Pi.zero_apply]
      by_cases hj : (j : ℕ) < 2
      · have hv := h B hB ⟨j.1, hj⟩; rw [vBlkRect_apply] at hv
        rwa [show (⟨j.1, by omega⟩ : Fin n) = j from Fin.ext rfl,
          show (⟨2 + (⟨0, by omega⟩ : Fin (m - 2)).1, by omega⟩ : Fin m) = r2 from
            Fin.ext (by simp [r2])] at hv
      · exact hY0 B hB r2 (by simp [r2]) j (by omega)
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 r2)
  have hUNoR (z : Fin (n - 2) → ℂ) (hz : ∀ B ∈ S', uBlk B *ᵥ z = 0) : z = 0 := by
    let x : Fin n → ℂ := fun j => if hj : 2 ≤ (j : ℕ) then z ⟨j.1 - 2, by omega⟩ else 0
    have hx0 : x = 0 := hNoR' x fun B hB => funext fun r => by
      by_cases hr : (r : ℕ) < 2
      · have hsum : (B *ᵥ x) r = (uBlk B *ᵥ z) ⟨r.1, hr⟩ := by
          simp only [Matrix.mulVec, dotProduct]
          let S2 : Finset (Fin n) := Finset.univ.filter fun j : Fin n => 2 ≤ (j : ℕ)
          rw [← Finset.sum_subset (Finset.subset_univ S2) (fun j _ hj => by
            have hlt : ¬ 2 ≤ (j : ℕ) := fun h2 => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
            simp [x, hlt])]
          refine Finset.sum_bij (fun j hj => (⟨j.1 - 2, by
              have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (n - 2)))
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb hab => Fin.ext <| by
              have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
              have := congrArg Fin.val hab; dsimp at this; omega)
            (fun b _ => ⟨⟨2 + b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
              Fin.ext (by simp)⟩)
            (fun j hj => by
              have hj2 := (Finset.mem_filter.mp hj).2; rw [uBlkRect_apply]
              simp only [x, hj2, ↓reduceDIte,
                show (⟨r.1, by omega⟩ : Fin m) = r from Fin.ext rfl,
                show (⟨2 + (j.1 - 2), by omega⟩ : Fin n) = j from Fin.ext (by dsimp; omega)])
        simp [hsum, hz B hB]
      · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        exact Finset.sum_eq_zero fun j _ => by
          by_cases hj : 2 ≤ (j : ℕ)
          · rw [hY0 B hB r (by omega) j hj, zero_mul]
          · simp [x, hj]
    exact funext fun b => by simpa [x] using congrFun hx0 ⟨2 + b.1, by omega⟩
  have hURank (B : Matrix (Fin m) (Fin n) ℂ) (hB : B ∈ S') :
      finrank ℂ (range (uBlk B).mulVecLin) ≤ 1 := by
    refine finrank_range_le_one_of_two_rows_minor_zero fun j₁ j₂ => ?_
    obtain ⟨BV, hBVS, c, hVc⟩ := hVnot0
    let fV : S' →ₗ[ℂ] ℂ := ⟨⟨fun M => vBlk M.1 ⟨0, by omega⟩ c, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let q : S' → ℂ := fun M => uBlk M.1 0 j₁ * uBlk M.1 1 j₂ - uBlk M.1 0 j₂ * uBlk M.1 1 j₁
    exact eq_zero_of_lin_mul_cubic_eq_zero fV ⟨⟨BV, hBVS⟩, hVc⟩ q
      (fun X Y => ⟨q X,
        uBlk X.1 0 j₁ * uBlk Y.1 1 j₂ + uBlk Y.1 0 j₁ * uBlk X.1 1 j₂ -
          uBlk X.1 0 j₂ * uBlk Y.1 1 j₁ - uBlk Y.1 0 j₂ * uBlk X.1 1 j₁,
        q Y, 0, fun t => by
          simp only [q, Submodule.coe_add, SetLike.val_smul, map_add, map_smul,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring⟩)
      (fun M => by
        let r2 : Fin m := ⟨2, by omega⟩; let cc : Fin n := ⟨c.1, by omega⟩
        let cj1 : Fin n := ⟨2 + j₁.1, by omega⟩; let cj2 : Fin n := ⟨2 + j₂.1, by omega⟩
        have hm' := hMinor M.1 M.2 ![r0, r1, r2] ![cc, cj1, cj2]
        rw [Matrix.det_fin_three] at hm'
        have hz1 := hY0 M.1 M.2 r2 (by simp [r2]) cj1 (by simp [cj1])
        have hz2 := hY0 M.1 M.2 r2 (by simp [r2]) cj2 (by simp [cj2])
        simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hz1, hz2] at hm'
        change M.1 r2 cc * (M.1 r0 cj1 * M.1 r1 cj2 - M.1 r0 cj2 * M.1 r1 cj1) = 0
        linear_combination hm') ⟨B, hB⟩
  obtain ⟨a, ha0, haImg⟩ : ∃ a : Fin 2 → ℂ, a ≠ 0 ∧ ∀ B ∈ S', range (uBlk B).mulVecLin ≤ ℂ ∙ a := by
    rcases rank_le_one_dichotomy_rect (S'.map uBlk)
      (by rintro _ ⟨B, hB, rfl⟩; exact hURank B hB) with ⟨a, ha0, ha⟩ | ⟨V, hV, hKer⟩
    · exact ⟨a, ha0, fun B hB => ha (uBlk B) (mem_map_of_mem hB)⟩
    · exfalso
      obtain ⟨z, hzV, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := V)
        fun hbot => by rw [hbot, finrank_bot] at hV; omega
      exact hz0 (hUNoR z fun B hB => hKer (uBlk B) (mem_map_of_mem hB) z hzV)
  obtain ⟨s, hsa⟩ : ∃ s : Fin 2 → ℂ, s ⬝ᵥ a = 1 := by
    by_cases h0 : a 0 ≠ 0
    · exact ⟨![(a 0)⁻¹, 0], by simp [dotProduct, Fin.sum_univ_two, inv_mul_cancel₀ h0]⟩
    · push Not at h0
      have h1 : a 1 ≠ 0 := fun h1 => ha0 (funext fun i => by fin_cases i <;> assumption)
      exact ⟨![0, (a 1)⁻¹], by simp [dotProduct, Fin.sum_univ_two, inv_mul_cancel₀ h1]⟩
  have hUfact (B : Matrix (Fin m) (Fin n) ℂ) (hB : B ∈ S') (r : Fin 2) (j : Fin (n - 2)) :
      uBlk B r j = a r * ((uBlk B)ᵀ *ᵥ s) j := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (haImg B hB ⟨Pi.single j 1, rfl⟩)
    change c • a = uBlk B *ᵥ Pi.single j 1 at hc
    have hcEq : ((uBlk B)ᵀ *ᵥ s) j = c := by
      have h1 : s ⬝ᵥ (uBlk B *ᵥ Pi.single j 1) = c := by
        rw [← hc, dotProduct_smul, hsa, smul_eq_mul, mul_one]
      rwa [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_single, mul_one] at h1
    simpa [Matrix.mulVec_single_one, hcEq, mul_comm] using (congrFun hc r).symm
  have hp0nz : ∃ B ∈ S', ((uBlk B)ᵀ *ᵥ s) ⟨0, by omega⟩ ≠ 0 := by
    by_contra h; push Not at h
    have h0 := hUNoR (Pi.single ⟨0, by omega⟩ 1) fun B hB => funext fun r => by
      rw [Matrix.mulVec_single_one, Matrix.col_apply, hUfact B hB r ⟨0, by omega⟩, h B hB,
        mul_zero]; rfl
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 ⟨0, by omega⟩)
  have hVa (B : Matrix (Fin m) (Fin n) ℂ) (hB : B ∈ S') (i : Fin (m - 2)) :
      vBlk B i 0 * a 0 + vBlk B i 1 * a 1 = 0 := by
    let fp : S' →ₗ[ℂ] ℂ :=
      ⟨⟨fun M => ((uBlk M.1)ᵀ *ᵥ s) ⟨0, by omega⟩, fun _ _ => by simp [Matrix.add_mulVec]⟩,
        fun _ _ => by simp [Matrix.smul_mulVec]⟩
    let fv : S' →ₗ[ℂ] ℂ :=
      ⟨⟨fun M => vBlk M.1 i 0 * a 0 + vBlk M.1 i 1 * a 1, fun _ _ => by simp; ring⟩,
        fun _ _ => by simp; ring⟩
    obtain ⟨B₁, hB₁, hp₁⟩ := hp0nz
    exact eq_zero_of_lin_mul_lin_eq_zero fp fv ⟨⟨B₁, hB₁⟩, hp₁⟩ (fun M => by
      have hvu := (hYVU M.1 M.2 (a := ⟨2 + i.1, by omega⟩) (b := ⟨2, by omega⟩)
        (by dsimp; omega) (by dsimp; omega)).2
      rw [show M.1 r0 ⟨2, by omega⟩ = a 0 * fp M from hUfact M.1 M.2 0 ⟨0, by omega⟩,
        show M.1 r1 ⟨2, by omega⟩ = a 1 * fp M from hUfact M.1 M.2 1 ⟨0, by omega⟩] at hvu
      change fp M * (M.1 ⟨2 + i.1, by omega⟩ c0 * a 0 + M.1 ⟨2 + i.1, by omega⟩ c1 * a 1) = 0
      linear_combination hvu) ⟨B, hB⟩
  have hVfact (B : Matrix (Fin m) (Fin n) ℂ) (hB : B ∈ S') (i : Fin (m - 2)) (c : Fin 2) :
      vBlk B i c = (vBlk B *ᵥ ![-s 1, s 0]) i * (![-a 1, a 0] : Fin 2 → ℂ) c := by
    have hdot := hVa B hB i
    have hsa' : s 0 * a 0 + s 1 * a 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hsa
    fin_cases c <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      first | linear_combination -(vBlk B i 0) * hsa' + s 0 * hdot
            | linear_combination -(vBlk B i 1) * hsa' + s 1 * hdot
  have hq0nz : ∃ B ∈ S', (vBlk B *ᵥ ![-s 1, s 0]) ⟨0, by omega⟩ ≠ 0 := by
    obtain ⟨B, hB, c, hVc⟩ := hVnot0
    exact ⟨B, hB, fun h0 => hVc (by rw [hVfact B hB ⟨0, by omega⟩ c, h0, zero_mul])⟩
  exact ⟨a, s, hsa, hY0, hUfact, hVfact, hp0nz, hq0nz⟩

private theorem rank_le_two_diag11_rect_finish {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n)
    (S' : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ))
    (hRank' : ∀ M ∈ S', finrank ℂ (range M.mulVecLin) ≤ 2)
    {a s : Fin 2 → ℂ} (hsa : s ⬝ᵥ a = 1)
    (hY0 : ∀ B ∈ S', ∀ (r : Fin m), 2 ≤ (r : ℕ) → ∀ (c : Fin n), 2 ≤ (c : ℕ) → B r c = 0)
    (hUfact : ∀ B ∈ S', ∀ r : Fin 2, ∀ j : Fin (n - 2),
      uBlkRect hm hn B r j = a r * ((uBlkRect hm hn B)ᵀ *ᵥ s) j)
    (hVfact : ∀ B ∈ S', ∀ i : Fin (m - 2), ∀ c : Fin 2,
      vBlkRect hm hn B i c =
        (vBlkRect hm hn B *ᵥ ![-s 1, s 0]) i * (![-a 1, a 0] : Fin 2 → ℂ) c)
    (hp0nz : ∃ B ∈ S', ((uBlkRect hm hn B)ᵀ *ᵥ s) ⟨0, by omega⟩ ≠ 0)
    (hq0nz : ∃ B ∈ S', (vBlkRect hm hn B *ᵥ ![-s 1, s 0]) ⟨0, by omega⟩ ≠ 0) :
    ∃ (V : Submodule ℂ (Fin n → ℂ)) (W : Submodule ℂ (Fin m → ℂ)),
      finrank ℂ V = n - 1 ∧ finrank ℂ W = 1 ∧ ∀ M ∈ S', ∀ v ∈ V, M *ᵥ v ∈ W := by
  let T2 : Matrix (Fin 2) (Fin 2) ℂ := ![![s 0, s 1], ![-a 1, a 0]]
  let T2i : Matrix (Fin 2) (Fin 2) ℂ := ![![a 0, -s 1], ![a 1, s 0]]
  have hsa' : s 0 * a 0 + s 1 * a 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hsa
  have hT2T2i : T2 * T2i = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
      (simp only [T2, T2i, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
        one_ne_zero, not_false_eq_true]; first | linear_combination hsa' | ring)
  have hT2iT2 : T2i * T2 = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
      (simp only [T2, T2i, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
        one_ne_zero, not_false_eq_true]; first | linear_combination hsa' | ring)
  let Tm := blockDiag2Id m T2; let Tim := blockDiag2Id m T2i
  let Tn := blockDiag2Id n T2; let Tin := blockDiag2Id n T2i
  have hTmTi : Tm * Tim = 1 := by rw [blockDiag2Id_mul (by omega), hT2T2i, blockDiag2Id_one]
  have hTiTm : Tim * Tm = 1 := by rw [blockDiag2Id_mul (by omega), hT2iT2, blockDiag2Id_one]
  have hTnTi : Tn * Tin = 1 := by rw [blockDiag2Id_mul (by omega), hT2T2i, blockDiag2Id_one]
  let lrT : Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin n) ℂ :=
    ⟨⟨fun B => Tm * B * Tin, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩,
      fun _ _ => by simp⟩
  let S'' : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ) := S'.map lrT
  let r0 : Fin m := ⟨0, by omega⟩; let r1 : Fin m := ⟨1, by omega⟩; let r2 : Fin m := ⟨2, by omega⟩
  let c0 : Fin n := ⟨0, by omega⟩; let c1 : Fin n := ⟨1, by omega⟩; let c2 : Fin n := ⟨2, by omega⟩
  have hS''form (B : Matrix (Fin m) (Fin n) ℂ) (hB : B ∈ S') : let M := Tm * B * Tin
      (∀ c : Fin n, 2 ≤ (c : ℕ) → M r0 c = ((uBlkRect hm hn B)ᵀ *ᵥ s) ⟨c.1 - 2, by omega⟩ ∧
        M r1 c = 0 ∧ ∀ r : Fin m, 2 ≤ (r : ℕ) → M r c = 0) ∧
      (∀ r : Fin m, 2 ≤ (r : ℕ) →
        M r c0 = 0 ∧ M r c1 = (vBlkRect hm hn B *ᵥ ![-s 1, s 0]) ⟨r.1 - 2, by omega⟩) := by
    intro M
    have hTinc (c : Fin n) (hc : 2 ≤ (c : ℕ)) : Tin *ᵥ Pi.single c 1 = Pi.single c 1 :=
      funext fun l => by
        rw [Matrix.mulVec_single_one, Matrix.col_apply]; dsimp only [Tin]
        have hnc : ¬ (c : ℕ) < 2 := by omega
        by_cases hl : (l : ℕ) < 2
        · rw [blockDiag2Id_apply_lt_ge _ hl hnc, Pi.single_eq_of_ne (fun h : l = c => hnc (h ▸ hl))]
        · rw [blockDiag2Id_apply_ge _ hl]; simp [Pi.single_apply]
    have hTmr (r : Fin m) (hr : 2 ≤ (r : ℕ)) : Tmᵀ *ᵥ Pi.single r 1 = Pi.single r 1 :=
      funext fun l => by
        rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply]; dsimp only [Tm]
        rw [blockDiag2Id_apply_ge _ (by omega)]; simp [Pi.single_apply, eq_comm]
    constructor
    · intro c hc; let j : Fin (n - 2) := ⟨c.1 - 2, by omega⟩
      have hcj : (⟨2 + j.1, by omega⟩ : Fin n) = c := Fin.ext (by simp [j]; omega)
      have hBc : B *ᵥ Pi.single c 1 = fun (i : Fin m) =>
          if hi : (i : ℕ) < 2 then a ⟨i.1, hi⟩ * ((uBlkRect hm hn B)ᵀ *ᵥ s) j else 0 :=
        funext fun i => by
          rw [Matrix.mulVec_single_one, Matrix.col_apply]
          by_cases hi : (i : ℕ) < 2
          · simp only [hi, ↓reduceDIte]; simpa [uBlkRect_apply, hcj] using hUfact B hB ⟨i.1, hi⟩ j
          · simp only [hi, ↓reduceDIte]; exact hY0 B hB i (by omega) c hc
      have hMc (r : Fin m) : M r c = (Tm *ᵥ (B *ᵥ Pi.single c 1)) r := by
        simpa [Matrix.mulVec_single_one] using congrFun (show M *ᵥ Pi.single c 1 =
          Tm *ᵥ (B *ᵥ Pi.single c 1) by rw [show M = Tm * B * Tin from rfl, Matrix.mul_assoc,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hTinc c hc]) r
      have hSum2 (r : Fin m) (hr : (r : ℕ) < 2) : (Tm *ᵥ (B *ᵥ Pi.single c 1)) r =
          (T2 ⟨r.1, hr⟩ 0 * a 0 + T2 ⟨r.1, hr⟩ 1 * a 1) * ((uBlkRect hm hn B)ᵀ *ᵥ s) j := by
        rw [hBc]; simp only [Matrix.mulVec, dotProduct]
        rw [sum_fin_two_of_eq_zero_ge (by omega) _ (fun l hl => by
          have hlt : ¬ (l : ℕ) < 2 := by omega
          simp only [hlt, ↓reduceDIte, mul_zero])]
        simp only [Tm, blockDiag2Id, Matrix.of_apply, hr, Nat.reduceLT, ↓reduceDIte,
          Fin.zero_eta, Fin.mk_one]; ring
      refine ⟨by rw [hMc r0, hSum2 r0 (by simp [r0])]; simp only [T2, r0, Fin.zero_eta,
          Matrix.cons_val_zero, Matrix.cons_val_one, hsa', one_mul]; rfl,
        by rw [hMc r1, hSum2 r1 (by simp [r1])]; simp only [T2, r1, Fin.mk_one,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring,
        fun r hr => by
          rw [hMc r, hBc]; simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun l _ => by
            by_cases hl : (l : ℕ) < 2
            · dsimp only [Tm]
              rw [blockDiag2Id_apply_ge _ (show ¬ (r : ℕ) < 2 by omega)]; simp [show r ≠ l by omega]
            · simp only [hl, ↓reduceDIte, mul_zero]⟩
    · intro r hr; let i : Fin (m - 2) := ⟨r.1 - 2, by omega⟩
      have hri : (⟨2 + i.1, by omega⟩ : Fin m) = r := Fin.ext (by simp [i]; omega)
      have hBr : Bᵀ *ᵥ Pi.single r 1 = fun (j : Fin n) =>
          if hj : (j : ℕ) < 2 then
            (vBlkRect hm hn B *ᵥ ![-s 1, s 0]) i * (![-a 1, a 0] : Fin 2 → ℂ) ⟨j.1, hj⟩
          else 0 := funext fun j => by
        rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply]
        by_cases hj : (j : ℕ) < 2
        · simp only [hj, ↓reduceDIte]; simpa [vBlkRect_apply, hri] using hVfact B hB i ⟨j.1, hj⟩
        · simp only [hj, ↓reduceDIte]; exact hY0 B hB r hr j (by omega)
      have hMr (c : Fin n) : M r c = (Tinᵀ *ᵥ (Bᵀ *ᵥ Pi.single r 1)) c := by
        simpa [Matrix.mulVec_single_one, Matrix.transpose_apply] using congrFun (show
          Mᵀ *ᵥ Pi.single r 1 = Tinᵀ *ᵥ (Bᵀ *ᵥ Pi.single r 1) by
            rw [show Mᵀ = Tinᵀ * Bᵀ * Tmᵀ by simp [M, Matrix.transpose_mul, Matrix.mul_assoc],
              Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hTmr r hr]) c
      have hSum2 (c : Fin n) (hc : (c : ℕ) < 2) : (Tinᵀ *ᵥ (Bᵀ *ᵥ Pi.single r 1)) c =
          (vBlkRect hm hn B *ᵥ ![-s 1, s 0]) i *
            (T2i 0 ⟨c.1, hc⟩ * (-a 1) + T2i 1 ⟨c.1, hc⟩ * a 0) := by
        rw [hBr]; simp only [Matrix.mulVec, dotProduct]
        rw [sum_fin_two_of_eq_zero_ge (by omega) _ (fun l hl => by
          have hlt : ¬ (l : ℕ) < 2 := by omega
          simp only [hlt, ↓reduceDIte, mul_zero])]
        simp only [Tin, blockDiag2Id, Matrix.transpose_apply, Matrix.of_apply, hc,
          Nat.reduceLT, ↓reduceDIte, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one]; ring
      exact ⟨by rw [hMr c0, hSum2 c0 (by simp [c0])]; simp only [T2i, c0, Fin.zero_eta,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring,
        by rw [hMr c1, hSum2 c1 (by simp [c1])]; simp only [T2i, c1, Fin.mk_one,
          Matrix.cons_val_zero, Matrix.cons_val_one]
           linear_combination (vBlkRect hm hn B *ᵥ ![-s 1, s 0]) i * hsa'⟩
  have hRank'' (M : Matrix (Fin m) (Fin n) ℂ) (hM : M ∈ S'') :
      finrank ℂ (range M.mulVecLin) ≤ 2 := by
    obtain ⟨B, hB, rfl⟩ := hM
    exact (finrank_mono (show range (Tm * B * Tin).mulVecLin ≤ (range B.mulVecLin).map Tm.mulVecLin
      by rintro _ ⟨v, rfl⟩; exact ⟨B *ᵥ (Tin *ᵥ v), ⟨Tin *ᵥ v, rfl⟩, by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩)).trans
      ((Submodule.finrank_map_le _ _).trans (hRank' B hB))
  have hM10 (M : S'') : M.1 r1 c0 = 0 := by
    let e02 : S'' →ₗ[ℂ] ℂ := ⟨⟨fun Z => Z.1 r0 c2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let e21 : S'' →ₗ[ℂ] ℂ := ⟨⟨fun Z => Z.1 r2 c1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let e10 : S'' →ₗ[ℂ] ℂ := ⟨⟨fun Z => Z.1 r1 c0, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    obtain ⟨Bp, hBp, hp0⟩ := hp0nz; obtain ⟨Bq, hBq, hq0⟩ := hq0nz
    exact mul_three_lin_force_third e02 e21 e10 (fun Z => by
      obtain ⟨B, hB, hZeq⟩ := Z.2; obtain ⟨hC, hR⟩ := hS''form B hB
      have h12 := (hC c2 (by simp [c2])).2.1; have h20 := (hR r2 (by simp [r2])).1
      have h22 := (hC c2 (by simp [c2])).2.2 r2 (by simp [r2])
      have hm' := submatrix_three_det_eq_zero_of_rank_le_two_rect (hRank'' Z.1 Z.2)
        ![r0, r1, r2] ![c0, c1, c2]
      rw [Matrix.det_fin_three] at hm'
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← hZeq, lrT,
        LinearMap.coe_mk, AddHom.coe_mk] at hm'
      change Z.1 r0 c2 * Z.1 r2 c1 * Z.1 r1 c0 = 0; rw [← hZeq]
      change (Tm * B * Tin) r0 c2 * (Tm * B * Tin) r2 c1 * (Tm * B * Tin) r1 c0 = 0
      rw [h12, h20, h22] at hm'; linear_combination hm')
      ⟨⟨Tm * Bp * Tin, ⟨Bp, hBp, rfl⟩⟩, by
        change (Tm * Bp * Tin) r0 c2 ≠ 0; rw [((hS''form Bp hBp).1 c2 (by simp [c2])).1]; exact hp0⟩
      ⟨⟨Tm * Bq * Tin, ⟨Bq, hBq, rfl⟩⟩, by
        change (Tm * Bq * Tin) r2 c1 ≠ 0; rw [((hS''form Bq hBq).2 r2 (by simp [r2])).2]; exact hq0⟩
      M
  let V'' : Submodule ℂ (Fin n → ℂ) := ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) c1)
  let W'' : Submodule ℂ (Fin m → ℂ) := ℂ ∙ (Pi.single r0 (1 : ℂ) : Fin m → ℂ)
  have hV'' : finrank ℂ V'' = n - 1 := by
    have hr := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) c1)
    rw [LinearMap.range_eq_top.mpr fun c => ⟨Pi.single c1 c, by simp⟩,
      finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hr
    change finrank ℂ (ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) c1)) = n - 1; omega
  have hW'' : finrank ℂ W'' = 1 :=
    finrank_span_singleton fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h r0)
  have hinjTin : Function.Injective Tin.mulVecLin := fun _ _ h => by
    simpa [Matrix.mulVec_mulVec, hTnTi] using congrArg (Tn *ᵥ ·) h
  have hinjTim : Function.Injective Tim.mulVecLin := fun _ _ h => by
    simpa [Matrix.mulVec_mulVec, hTmTi] using congrArg (Tm *ᵥ ·) h
  refine ⟨V''.map Tin.mulVecLin, W''.map Tim.mulVecLin,
    (Submodule.equivMapOfInjective _ hinjTin V'').symm.finrank_eq.trans hV'',
    (Submodule.equivMapOfInjective _ hinjTim W'').symm.finrank_eq.trans hW'', ?_⟩
  rintro B hB _ ⟨v, hv, rfl⟩
  refine mem_map.mpr ⟨(Tm * B * Tin) *ᵥ v, ?_, by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hTiTm,
      Matrix.one_mul]⟩
  obtain ⟨hC, hR⟩ := hS''form B hB; have hv1 : v c1 = 0 := mem_ker.mp hv
  have h10 : (Tm * B * Tin) r1 c0 = 0 := hM10 ⟨Tm * B * Tin, ⟨B, hB, rfl⟩⟩
  refine Submodule.mem_span_singleton.mpr ⟨((Tm * B * Tin) *ᵥ v) r0, funext fun r => ?_⟩
  by_cases hr0 : r = r0
  · subst hr0; simp
  · simp only [Pi.smul_apply, Pi.single_eq_of_ne hr0, smul_zero]; symm
    simp only [Matrix.mulVec, dotProduct]; have hr0' : (r : ℕ) ≠ 0 := fun h => hr0 (Fin.ext h)
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : 2 ≤ (c : ℕ)
    · by_cases hr1 : r = r1
      · subst hr1; rw [(hC c hc).2.1, zero_mul]
      · rw [(hC c hc).2.2 r (by have : (r : ℕ) ≠ 1 := fun h => hr1 (Fin.ext h); omega), zero_mul]
    · rcases (by omega : (c : ℕ) = 0 ∨ (c : ℕ) = 1) with hc0 | hc1
      · have hceq : c = c0 := Fin.ext hc0; subst hceq
        by_cases hr1 : r = r1
        · subst hr1; rw [h10, zero_mul]
        · rw [(hR r (by have : (r : ℕ) ≠ 1 := fun h => hr1 (Fin.ext h); omega)).1, zero_mul]
      · rw [show c = c1 from Fin.ext hc1, hv1, mul_zero]

/-- **Rectangular rank-`≤ 2` `(n - 1, 1)`-compression (`m ≥ 3`, `n ≥ 4`).** Every kernel-free
complex subspace `S ≤ M_{m × n}(ℂ)` whose elements all have rank at most `2` is
`(n - 1, 1)`-compressed: there exist `V ≤ ℂ^n` of dimension `n - 1` and `W ≤ ℂ^m` of dimension `1`
with `M *ᵥ v ∈ W` for all `M ∈ S` and `v ∈ V`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem rank_le_two_compressed_pred_one_rect {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n)
    (S : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ))
    (hNoR : ∀ x : Fin n → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    (hNoL : ∀ y : Fin m → ℂ, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0)
    (hRank : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 2) :
    ∃ (V : Submodule ℂ (Fin n → ℂ)) (W : Submodule ℂ (Fin m → ℂ)),
      finrank ℂ V = n - 1 ∧ finrank ℂ W = 1 ∧ ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W := by
  have hNotLe1 : ¬ ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 1 := fun h1 => by
    rcases rank_le_one_dichotomy_rect S h1 with ⟨a, _, hImg⟩ | ⟨V, hV, hKer⟩
    · let r0 : Fin m := ⟨0, by omega⟩; let r1 : Fin m := ⟨1, by omega⟩
      have h01 : r0 ≠ r1 := fun h => by simpa [r0, r1] using congrArg Fin.val h
      obtain ⟨y, hy0, hya⟩ : ∃ y : Fin m → ℂ, y ≠ 0 ∧ y ⬝ᵥ a = 0 := by
        by_cases h0 : a r0 = 0
        · exact ⟨Pi.single r0 1, fun h => (one_ne_zero : (1 : ℂ) ≠ 0)
            (by simpa using congrFun h r0), by simp [h0]⟩
        · exact ⟨(-a r1) • Pi.single r0 1 + a r0 • Pi.single r1 1,
            fun h => h0 (by simpa [Pi.single_eq_of_ne h01.symm] using congrFun h r1),
            by simp [add_dotProduct, smul_dotProduct]; ring⟩
      exact hy0 (hNoL y fun M hM => funext fun j => by
        rw [show (Mᵀ *ᵥ y) j = y ⬝ᵥ (M *ᵥ Pi.single j 1) by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_single, mul_one]]
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hImg M hM ⟨Pi.single j 1, rfl⟩)
        rw [show M *ᵥ Pi.single j 1 = c • a from hc.symm, dotProduct_smul, hya, smul_zero]; rfl)
    · obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := V)
        fun hb => by rw [hb, finrank_bot] at hV; omega
      exact hx0 (hNoR x fun M hM => hKer M hM x hxV)
  push Not at hNotLe1; obtain ⟨A, hAS, hAgt1⟩ := hNotLe1
  have hA2 : finrank ℂ (range A.mulVecLin) = 2 := by have := hRank A hAS; omega
  obtain ⟨P, Q, ⟨⟨P, Pinv, hPPi, hPiP⟩, rfl⟩, ⟨⟨Q, Qinv, hQQi, hQiQ⟩, rfl⟩, hPAQ⟩ :=
    exists_units_mul_eq_diag11_rect hA2
  let lr : Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin n) ℂ :=
    ⟨⟨fun M => P * M * Q, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => by simp⟩
  let S' : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ) := S.map lr
  have hNoR' (x : Fin n → ℂ) (hx : ∀ M ∈ S', M *ᵥ x = 0) : x = 0 := by
    have hQx : Q *ᵥ x = 0 := hNoR (Q *ᵥ x) fun M hM => by
      simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPiP] using
        congrArg (Pinv *ᵥ ·) (hx (P * M * Q) ⟨M, hM, rfl⟩)
    simpa [Matrix.mulVec_mulVec, hQiQ] using congrArg (Qinv *ᵥ ·) hQx
  have hNoL' (y : Fin m → ℂ) (hy : ∀ M ∈ S', Mᵀ *ᵥ y = 0) : y = 0 := by
    have hPy : Pᵀ *ᵥ y = 0 := hNoL (Pᵀ *ᵥ y) fun M hM => by
      have h1 := congrArg (Qinvᵀ *ᵥ ·) (hy (P * M * Q) ⟨M, hM, rfl⟩)
      rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_zero,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hQQi,
        Matrix.transpose_one, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
    simpa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPPi] using congrArg (Pinvᵀ *ᵥ ·) hPy
  have hRank' : ∀ M ∈ S', finrank ℂ (range M.mulVecLin) ≤ 2 := by
    rintro _ ⟨B, hBS, rfl⟩
    exact (finrank_mono (show range (P * B * Q).mulVecLin ≤ (range B.mulVecLin).map P.mulVecLin by
      rintro _ ⟨v, rfl⟩; exact ⟨B *ᵥ (Q *ᵥ v), ⟨Q *ᵥ v, rfl⟩, by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩)).trans
      ((Submodule.finrank_map_le _ _).trans (hRank B hBS))
  obtain ⟨a, s, hsa, hY0, hUfact, hVfact, hp0nz, hq0nz⟩ :=
    rank_le_two_diag11_rect_factor hm hn S' ⟨A, hAS, hPAQ⟩ hNoR' hNoL' hRank'
  obtain ⟨V', W', hV', hW', hComp'⟩ :=
    rank_le_two_diag11_rect_finish hm hn S' hRank' hsa hY0 hUfact hVfact hp0nz hq0nz
  have hinjQ : Function.Injective Q.mulVecLin := fun _ _ h => by
    simpa [Matrix.mulVec_mulVec, hQiQ] using congrArg (Qinv *ᵥ ·) h
  have hinjPi : Function.Injective Pinv.mulVecLin := fun _ _ h => by
    simpa [Matrix.mulVec_mulVec, hPPi] using congrArg (P *ᵥ ·) h
  refine ⟨V'.map Q.mulVecLin, W'.map Pinv.mulVecLin,
    (Submodule.equivMapOfInjective _ hinjQ V').symm.finrank_eq.trans hV',
    (Submodule.equivMapOfInjective _ hinjPi W').symm.finrank_eq.trans hW',
    fun M hM _ hw => by
      obtain ⟨v, hv, rfl⟩ := hw
      exact mem_map.mpr ⟨(P * M * Q) *ᵥ v, hComp' _ ⟨M, hM, rfl⟩ v hv, by
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPiP,
          Matrix.one_mul]⟩⟩

/-- **Arbitrary-dimension square rank-`≤ 2` `(d - 1, 1)`-compression (`d ≥ 4`).** Every kernel-free
complex subspace `S ≤ M_d(ℂ)` whose elements all have rank at most `2` is `(d - 1, 1)`-compressed.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem allSingular_rank_le_two_compressed_pred_one {d : ℕ} (hd : 4 ≤ d)
    (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hNoR : ∀ x : Fin d → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    (hNoL : ∀ y : Fin d → ℂ, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0)
    (hRank : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 2) :
    ∃ V W : Submodule ℂ (Fin d → ℂ),
      finrank ℂ V = d - 1 ∧ finrank ℂ W = 1 ∧ ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W :=
  rank_le_two_compressed_pred_one_rect (by omega) hd S hNoR hNoL hRank

/-- **Arbitrary-dimension word expansion for irreducible rank-`≤ 2` subspaces.** Every irreducible
complex subspace `S ≤ M_d(ℂ)` (`d ∈ ℕ`) whose elements all have rank at most `2` satisfies
`HasWordExpansion S`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem hasWordExpansion_of_irreducible_rank_le_two {d : ℕ}
    (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hRank : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 2) :
    HasWordExpansion S := by
  by_cases hd : d ≤ 3
  · exact hasWordExpansion_of_irreducible_le_three hd S hIrr
  · obtain ⟨V, W, hV, hW, hComp⟩ := allSingular_rank_le_two_compressed_pred_one (by omega) S
      (no_right_ker_of_irreducible (by omega) hIrr)
      (no_left_ker_of_irreducible (by omega) hIrr) hRank
    exact hasWordExpansion_of_compressed_pred_one (by omega) S hIrr V W hV hW hComp

end Matrix
