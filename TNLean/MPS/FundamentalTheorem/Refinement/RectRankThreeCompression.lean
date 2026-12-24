/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.RectRankTwoCompression

/-!
# Rectangular rank-at-most-three compression

Establishes rectangular compression for kernel-free complex matrix subspaces of rank at most `3`
and its square specialization (`d ≥ 5`), advancing de las Cuevas--Cirac--Schuch--Pérez-García,
arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. `Matrix.submatrix_four_det_eq_zero_of_rank_le_three_rect`: every `4 × 4` minor of a rectangular
   matrix of rank at most `3` vanishes.
2. `Matrix.finrank_range_le_one_of_two_minor`: a rectangular complex matrix whose `2 × 2` minors
   all vanish has rank at most `1`.
3. `Matrix.compressed_transpose_rect`: rectangular transpose duality sending an `(a, b)`-compressed
   subspace of `M_{m × n}(ℂ)` to an `(m - b, n - a)`-compressed subspace of `M_{n × m}(ℂ)`.
4. `Matrix.rank_le_three_compressed_rect`: for `m ≥ 5` and `n ≥ 5`, every kernel-free subspace
   `S ≤ M_{m × n}(ℂ)` whose elements all have rank at most `3` is either `(n - 2, 1)`-compressed
   or `(n - 1, 2)`-compressed.
5. `Matrix.allSingular_rank_le_three_compressed_codim_two_or_transpose`: for `d ≥ 5`, every
   kernel-free subspace `S ≤ M_d(ℂ)` whose elements all have rank at most `3` is either
   `(d - 2, 1)`-compressed or its transpose is `(d - 2, 1)`-compressed.

Also exposes the general-`(m, n)` `3 + (d - 3)` block-diagonal conjugation, `Fin 3` unit
normalizations, and invertible left-right equivalence helpers shared with
`RectRankThreeFourByGeFive`.

**Scope restriction (`m, n ≥ 5` rank-`≤ 3` compression):** Applies to
`rank_le_three_compressed_rect` and `allSingular_rank_le_three_compressed_codim_two_or_transpose`
(minors and transpose duality hold for all `m, n`); see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (finrank_mono mem_map mem_map_of_mem)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace Matrix

/-! ## Section 1: `4 × 4` minors, polynomial cancellation, and transpose compression duality -/

/-- Rectangular `(a, b)`-compression of a subspace `S ≤ M_{m × n}(ℂ)`: there exist subspaces
`V ≤ ℂⁿ` of dimension `a` and `W ≤ ℂᵐ` of dimension `b` such that `M *ᵥ v ∈ W` for all
`M ∈ S` and `v ∈ V`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
abbrev IsRectCompressed {m n : ℕ} (S : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)) (a b : ℕ) : Prop :=
  ∃ (V : Submodule ℂ (Fin n → ℂ)) (W : Submodule ℂ (Fin m → ℂ)),
    finrank ℂ V = a ∧ finrank ℂ W = b ∧ ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W

/-- The `m × n` rectangular matrix `diag(1, 1, 1, 0, …)` with ones on the first three diagonal
entries and zeros elsewhere. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
abbrev diag3Mat (m n : ℕ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j => if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < 3 then (1 : ℂ) else 0

/-- Left-right matrix multiplication linear map `M ↦ P * M * Q` on `M_{m × n}(ℂ)`.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
abbrev lrMap {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin n) ℂ :=
  ⟨⟨fun M => P * M * Q, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => by simp⟩

/-- Every `4 × 4` minor of a rank-`≤ 3` rectangular complex matrix vanishes.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem submatrix_four_det_eq_zero_of_rank_le_three_rect {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℂ} (hRank : finrank ℂ (range M.mulVecLin) ≤ 3)
    (r : Fin 4 → Fin m) (c : Fin 4 → Fin n) : (M.submatrix r c).det = 0 := by
  by_contra hne
  have hli := Matrix.linearIndependent_col_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  have hliR : LinearIndependent ℂ (fun k : Fin 4 =>
      (⟨M *ᵥ Pi.single (c k) 1, ⟨Pi.single (c k) 1, rfl⟩⟩ : range M.mulVecLin)) := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    refine Fintype.linearIndependent_iff.mp hli a (funext fun i => ?_)
    have hri := congrFun (congrArg Subtype.val ha) (r i)
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec_single_one, ZeroMemClass.coe_zero, Pi.zero_apply] at hri
    simpa [Finset.sum_apply, Matrix.submatrix_apply] using hri
  have h4 := hliR.fintype_card_le_finrank; simp only [Fintype.card_fin] at h4; omega

private def dotAnn {k : ℕ} (U : Submodule ℂ (Fin k → ℂ)) : Submodule ℂ (Fin k → ℂ) :=
  ⟨⟨⟨{x | ∀ y ∈ U, y ⬝ᵥ x = 0}, fun a b y hy => by rw [dotProduct_add, a y hy, b y hy, add_zero]⟩,
    fun _ _ => dotProduct_zero _⟩, fun _ _ hx y hy => by rw [dotProduct_smul, hx y hy, smul_zero]⟩

/-- Rectangular transpose duality for compression: if `S ≤ M_{m × n}(ℂ)` is `(a, b)`-compressed,
then its transpose `Sᵀ ≤ M_{n × m}(ℂ)` is `(m - b, n - a)`-compressed. Source context:
arXiv:1708.00029, Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem compressed_transpose_rect {m n a b : ℕ} {S : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)}
    {V : Submodule ℂ (Fin n → ℂ)} {W : Submodule ℂ (Fin m → ℂ)}
    (hV : finrank ℂ V = a) (hW : finrank ℂ W = b) (hComp : ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) :
    ∃ (V' : Submodule ℂ (Fin m → ℂ)) (W' : Submodule ℂ (Fin n → ℂ)),
      finrank ℂ V' = m - b ∧ finrank ℂ W' = n - a ∧ ∀ M ∈ S, ∀ y ∈ V', Mᵀ *ᵥ y ∈ W' := by
  have hV' : finrank ℂ (dotAnn W) + finrank ℂ W = m := finrank_dotProduct_annihilator_add W
  have hW' : finrank ℂ (dotAnn V) + finrank ℂ V = n := finrank_dotProduct_annihilator_add V
  refine ⟨dotAnn W, dotAnn V, by omega, by omega, fun M hM y hy v hv => ?_⟩
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  exact hy (M *ᵥ v) (hComp M hM v hv)

/-- A rectangular complex matrix whose `2 × 2` minors all vanish has rank at most `1`.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem finrank_range_le_one_of_two_minor {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℂ}
    (hMin : ∀ i₁ i₂ : Fin p, ∀ j₁ j₂ : Fin q,
      M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ = 0) :
    finrank ℂ (range M.mulVecLin) ≤ 1 := by
  by_cases hM0 : M = 0
  · rw [hM0, Matrix.mulVecLin_zero, LinearMap.range_zero, finrank_bot]; exact Nat.zero_le _
  obtain ⟨i₀, j₀, hMij⟩ : ∃ i₀ : Fin p, ∃ j₀ : Fin q, M i₀ j₀ ≠ 0 := by_contra fun h => hM0 <| by
    push Not at h; exact Matrix.ext h
  set w : Fin p → ℂ := M *ᵥ Pi.single j₀ 1
  refine (finrank_mono (show range M.mulVecLin ≤ ℂ ∙ w by
    rintro _ ⟨v, rfl⟩
    rw [show v = ∑ j : Fin q, v j • Pi.single j (1 : ℂ) from funext fun a => by
      simp [Finset.sum_apply, Pi.single_apply], map_sum]
    refine Submodule.sum_mem _ fun j _ => by
      rw [map_smul]; refine Submodule.smul_mem _ _ (Submodule.mem_span_singleton.mpr
        ⟨M i₀ j / M i₀ j₀, funext fun i => ?_⟩)
      change M i₀ j / M i₀ j₀ * (M *ᵥ Pi.single j₀ 1) i = (M *ᵥ Pi.single j 1) i
      simp only [Matrix.mulVec_single_one, Matrix.col_apply]
      exact mul_left_cancel₀ hMij (by
        rw [mul_comm (M i₀ j₀), mul_assoc, mul_comm (M i j₀), ← mul_assoc,
          div_mul_cancel₀ _ hMij]; linear_combination -(hMin i₀ i j₀ j)))).trans
    (by rw [finrank_span_singleton fun h0 => hMij (by
      simpa [w, Matrix.mulVec_single_one] using congrFun h0 i₀)])

private theorem det2_quad {V : Type*} [AddCommGroup V] [Module ℂ V] (a b c d : V →ₗ[ℂ] ℂ)
    (x y : V) : ∃ c0 c1 c2 : ℂ, ∀ t : ℂ,
      a (x + t • y) * d (x + t • y) - b (x + t • y) * c (x + t • y) = c0 + c1 * t + c2 * t ^ 2 :=
  ⟨a x * d x - b x * c x, a x * d y + a y * d x - b x * c y - b y * c x,
    a y * d y - b y * c y, fun t => by simp only [map_add, map_smul, smul_eq_mul]; ring⟩

private theorem lin_quad_elim {V : Type*} [AddCommGroup V] [Module ℂ V]
    (p r : V →ₗ[ℂ] ℂ) (q : V → ℂ) (hqP : ∀ x y, ∃ c0 c1 c2 : ℂ, ∀ t, q (x + t • y) =
      c0 + c1 * t + c2 * t ^ 2) (hp : ∃ x, p x ≠ 0) (hq : ∃ y, q y ≠ 0)
    (hZ : ∀ v, p v * (r v * q v) = 0) : ∀ v, r v = 0 := by
  obtain ⟨y, hy⟩ := hq
  exact (eq_zero_or_eq_zero_of_quad_mul_quad (fun v => r v) q
    (fun x y => ⟨r x, r y, 0, fun t => by simp only [map_add, map_smul, smul_eq_mul]; ring⟩) hqP
    (eq_zero_of_lin_mul_cubic_eq_zero p hp _ (fun x y => by
      obtain ⟨c0, c1, c2, hqt⟩ := hqP x y
      exact ⟨r x * c0, r y * c0 + r x * c1, r x * c2 + r y * c1, r y * c2,
        fun t => by rw [hqt t]; simp only [map_add, map_smul, smul_eq_mul]; ring⟩) hZ)
    ).resolve_right fun hall => hy (hall y)

private theorem lin_four_dichotomy {V : Type*} [AddCommGroup V] [Module ℂ V]
    (p q r s : V →ₗ[ℂ] ℂ) (hp : ∃ x, p x ≠ 0) (hq : ∃ y, q y ≠ 0)
    (hZ : ∀ v, p v * (q v * (r v * s v)) = 0) : (∀ v, r v = 0) ∨ (∀ v, s v = 0) := by
  by_cases hs : ∀ v, s v = 0; · exact Or.inr hs
  push Not at hs; obtain ⟨y, hy⟩ := hs; obtain ⟨x, hx⟩ := hq
  refine Or.inl (lin_quad_elim p r (fun v => q v * s v)
    (fun a b => ⟨q a * s a, q a * s b + q b * s a, q b * s b,
      fun t => by simp only [map_add, map_smul, smul_eq_mul]; ring⟩) hp
    (by by_contra h0; push Not at h0
        exact hy ((eq_zero_or_eq_zero_of_quad_mul_quad (fun v => q v) (fun v => s v)
          (fun a b => ⟨q a, q b, 0, fun t => by simp only [map_add, map_smul, smul_eq_mul]; ring⟩)
          (fun a b => ⟨s a, s b, 0, fun t => by simp only [map_add, map_smul, smul_eq_mul]; ring⟩)
          h0).resolve_left (fun h => hx (h x)) y)) fun v => by linear_combination hZ v)

private def split3Equiv {d : ℕ} (hd : 3 ≤ d) : Fin 3 ⊕ Fin (d - 3) ≃ Fin d :=
  finSumFinEquiv.trans (finCongr (by omega))

private lemma split3Equiv_inl {d : ℕ} (hd : 3 ≤ d) (r : Fin 3) :
    split3Equiv hd (Sum.inl r) = ⟨r.val, by omega⟩ := rfl

private lemma split3Equiv_inr {d : ℕ} (hd : 3 ≤ d) (k : Fin (d - 3)) :
    split3Equiv hd (Sum.inr k) = ⟨3 + k.val, by omega⟩ := rfl

private theorem sum_ge_three_eq_sum_sub {d : ℕ} (hd : 3 ≤ d) (f : Fin d → ℂ)
    (h0 : ∀ i : Fin d, (i : ℕ) < 3 → f i = 0) :
    ∑ i : Fin d, f i = ∑ k : Fin (d - 3), f ⟨3 + k.val, by omega⟩ := by
  rw [← (split3Equiv hd).sum_comp, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun r _ => h0 _ r.isLt, zero_add]; rfl

private theorem compressed_codim_two_of_blocks {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n)
    {S : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)}
    (hU12 : ∀ M ∈ S, ∀ {i : Fin m} {b : Fin n}, ((i : ℕ) = 1 ∨ (i : ℕ) = 2) → 3 ≤ (b : ℕ) →
      M i b = 0)
    (hV0 : ∀ M ∈ S, ∀ {a : Fin m}, 3 ≤ (a : ℕ) → M a ⟨0, by omega⟩ = 0)
    (hY : ∀ M ∈ S, ∀ {a : Fin m} {b : Fin n}, 3 ≤ (a : ℕ) → 3 ≤ (b : ℕ) → M a b = 0)
    (hX10 : ∀ M ∈ S, M ⟨1, by omega⟩ ⟨0, by omega⟩ = 0)
    (hX20 : ∀ M ∈ S, M ⟨2, by omega⟩ ⟨0, by omega⟩ = 0) : IsRectCompressed S (n - 2) 1 := by
  let r0 : Fin m := ⟨0, by omega⟩; let c1 : Fin n := ⟨1, by omega⟩; let c2 : Fin n := ⟨2, by omega⟩
  let f12 : (Fin n → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    ⟨⟨fun v => ![v c1, v c2], fun _ _ => funext fun i => by fin_cases i <;> simp⟩,
     fun _ _ => funext fun i => by fin_cases i <;> simp⟩
  refine ⟨ker f12, ℂ ∙ (Pi.single r0 (1 : ℂ) : Fin m → ℂ), by
    have hr := LinearMap.finrank_range_add_finrank_ker f12
    rw [LinearMap.range_eq_top.mpr fun w => ⟨w 0 • Pi.single c1 1 + w 1 • Pi.single c2 1,
      funext fun i => by fin_cases i <;> simp [f12, Fin.ext_iff, c1, c2]⟩,
      finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hr; omega,
    finrank_span_singleton fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h r0),
    fun M hM v hv => Submodule.mem_span_singleton.mpr ⟨(M *ᵥ v) r0, funext fun i => ?_⟩⟩
  have hv' := congrFun (mem_ker.mp hv); have hv1 : v c1 = 0 := hv' 0; have hv2 : v c2 = 0 := hv' 1
  by_cases hi0 : i = r0; · subst hi0; simp
  simp only [Pi.smul_apply, Pi.single_eq_of_ne hi0, smul_zero, Matrix.mulVec, dotProduct]; symm
  have hi' : (i : ℕ) = 1 ∨ (i : ℕ) = 2 ∨ 3 ≤ (i : ℕ) := by
    have : (i : ℕ) ≠ 0 := fun h => hi0 (Fin.ext h); omega
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 ∨ 3 ≤ (j : ℕ)) with h | h | h | h
  · rcases hi' with h1 | h2 | h3 <;>
      [rw [show j = ⟨0, by omega⟩ from Fin.ext h, show i = ⟨1, by omega⟩ from Fin.ext h1,
        hX10 M hM, zero_mul];
       rw [show j = ⟨0, by omega⟩ from Fin.ext h, show i = ⟨2, by omega⟩ from Fin.ext h2,
        hX20 M hM, zero_mul];
       rw [show j = ⟨0, by omega⟩ from Fin.ext h, hV0 M hM h3, zero_mul]]
  · rw [show j = c1 from Fin.ext h, hv1, mul_zero]
  · rw [show j = c2 from Fin.ext h, hv2, mul_zero]
  · rcases hi' with h1 | h2 | h3 <;>
      [rw [hU12 M hM (Or.inl h1) h, zero_mul]; rw [hU12 M hM (Or.inr h2) h, zero_mul];
       rw [hY M hM h3 h, zero_mul]]

/-! ## Section 2: `3 + (d - 3)` block-diagonal conjugation and basis normalizations -/

/-- The `3 + (d - 3)` block-diagonal embedding `diag(T, I_{d - 3}) ∈ M_d(ℂ)` for `3 ≤ d`.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
def blockDiag3Id {d : ℕ} (hd : 3 ≤ d) (T : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (Matrix.fromBlocks T 0 0 (1 : Matrix (Fin (d - 3)) (Fin (d - 3)) ℂ)).submatrix
    (finSumFinEquiv.trans (finCongr (by omega))).symm
    (finSumFinEquiv.trans (finCongr (by omega))).symm

/-- `blockDiag3Id` preserves inverse pairs: if `A * B = 1`, then
`blockDiag3Id hd A * blockDiag3Id hd B = 1`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem blockDiag3Id_mul_inv {d : ℕ} (hd : 3 ≤ d) {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (hAB : A * B = 1) : blockDiag3Id hd A * blockDiag3Id hd B = 1 := by
  rw [blockDiag3Id, blockDiag3Id,
    show finSumFinEquiv.trans (finCongr (by omega)) = split3Equiv hd from rfl]
  simp [Matrix.fromBlocks_multiply, hAB, Matrix.fromBlocks_one]

/-- Block-diagonal `3 + (d - 3)` conjugation preserves `diag3Mat m n`. Source context:
arXiv:1708.00029, Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem blockDiag3Id_conj_diag3 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {T Tinv : Matrix (Fin 3) (Fin 3) ℂ} (hTiT : Tinv * T = 1) :
    blockDiag3Id hm Tinv * diag3Mat m n * blockDiag3Id hn T = diag3Mat m n := by
  have hE : diag3Mat m n =
      (Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℂ) (0 : Matrix (Fin 3) (Fin (n - 3)) ℂ)
        (0 : Matrix (Fin (m - 3)) (Fin 3) ℂ) 0).submatrix
        (split3Equiv hm).symm (split3Equiv hn).symm := by
    refine Matrix.submatrix_injective (split3Equiv hm).surjective (split3Equiv hn).surjective ?_
    ext i j; simp only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [diag3Mat, split3Equiv_inl, split3Equiv_inr, Matrix.one_apply, Fin.ext_iff]
    omega
  rw [hE, blockDiag3Id, blockDiag3Id,
    show finSumFinEquiv.trans (finCongr (by omega)) = split3Equiv hm from rfl,
    show finSumFinEquiv.trans (finCongr (by omega)) = split3Equiv hn from rfl,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp [Matrix.fromBlocks_multiply, hTiT]

private lemma blockDiag3Id_conj_blocks {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (T1 T2 : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin m) (Fin n) ℂ) :
    let B' := B.submatrix (split3Equiv hm) (split3Equiv hn)
    blockDiag3Id hm T1 * B * blockDiag3Id hn T2 =
      (Matrix.fromBlocks (T1 * B'.toBlocks₁₁ * T2) (T1 * B'.toBlocks₁₂)
        (B'.toBlocks₂₁ * T2) B'.toBlocks₂₂).submatrix
        (split3Equiv hm).symm (split3Equiv hn).symm := by
  intro B'
  conv_lhs => rw [show B = B'.submatrix (split3Equiv hm).symm (split3Equiv hn).symm by simp [B']]
  rw [blockDiag3Id, blockDiag3Id, show finSumFinEquiv.trans (finCongr (by omega)) = split3Equiv hm
    from rfl, show finSumFinEquiv.trans (finCongr (by omega)) = split3Equiv hn from rfl,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← Matrix.fromBlocks_toBlocks B', Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- Action of `blockDiag3Id` conjugation on the upper-right block (`i < 3`, `3 ≤ j`).
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem blockDiag3Id_conj_lt_ge {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (T1 T2 : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
    {i : Fin m} {j : Fin n} (hi : (i : ℕ) < 3) (hj : 3 ≤ (j : ℕ)) :
    (blockDiag3Id hm T1 * B * blockDiag3Id hn T2) i j =
      (T1 *ᵥ fun r : Fin 3 => B ⟨r.val, by omega⟩ j) ⟨i.val, hi⟩ := by
  rw [blockDiag3Id_conj_blocks hm hn]
  simp only [Matrix.submatrix_apply,
    show (split3Equiv hm).symm i = Sum.inl ⟨i.val, hi⟩ from
      (split3Equiv hm).symm_apply_eq.mpr (Fin.ext rfl),
    show (split3Equiv hn).symm j = Sum.inr ⟨j.val - 3, by omega⟩ from
      (split3Equiv hn).symm_apply_eq.mpr (Fin.ext (by simp [split3Equiv_inr]; omega)),
    Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.toBlocks₁₂,
    Matrix.of_apply, split3Equiv_inl, split3Equiv_inr,
    show (⟨3 + (j.val - 3), by omega⟩ : Fin n) = j from Fin.ext (by dsimp; omega)]

/-- Action of `blockDiag3Id` conjugation on the lower-left block (`3 ≤ i`, `j < 3`).
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem blockDiag3Id_conj_ge_lt {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (T1 T2 : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
    {i : Fin m} {j : Fin n} (hi : 3 ≤ (i : ℕ)) (hj : (j : ℕ) < 3) :
    (blockDiag3Id hm T1 * B * blockDiag3Id hn T2) i j =
      (T2ᵀ *ᵥ fun c : Fin 3 => B i ⟨c.val, by omega⟩) ⟨j.val, hj⟩ := by
  rw [blockDiag3Id_conj_blocks hm hn]
  simp only [Matrix.submatrix_apply,
    show (split3Equiv hm).symm i = Sum.inr ⟨i.val - 3, by omega⟩ from
      (split3Equiv hm).symm_apply_eq.mpr (Fin.ext (by simp [split3Equiv_inr]; omega)),
    show (split3Equiv hn).symm j = Sum.inl ⟨j.val, hj⟩ from
      (split3Equiv hn).symm_apply_eq.mpr (Fin.ext rfl),
    Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.toBlocks₂₁, Matrix.of_apply, split3Equiv_inl, split3Equiv_inr,
    show (⟨3 + (i.val - 3), by omega⟩ : Fin m) = i from Fin.ext (by dsimp; omega), mul_comm]

private lemma fin3_mul_one {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (h : ∀ i j : Fin 3, A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j = if i = j then 1 else 0) :
    A * B = 1 := by
  ext i j; simpa [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] using h i j

/-- Every nonzero vector `a : Fin 3 → ℂ` can be sent to `e₀` by an invertible `3 × 3` matrix.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_unit_fin_three_map_zero {a : Fin 3 → ℂ} (ha : a ≠ 0) :
    ∃ T Tinv : Matrix (Fin 3) (Fin 3) ℂ,
      T * Tinv = 1 ∧ Tinv * T = 1 ∧ Tinv *ᵥ a = Pi.single 0 1 := by
  have mk (T Tinv : Matrix (Fin 3) (Fin 3) ℂ) (h1 : T * Tinv = 1) (h3 : T *ᵥ Pi.single 0 1 = a) :
      ∃ T Tinv : Matrix (Fin 3) (Fin 3) ℂ,
        T * Tinv = 1 ∧ Tinv * T = 1 ∧ Tinv *ᵥ a = Pi.single 0 1 :=
    have h2 := mul_eq_one_comm.mp h1
    ⟨T, Tinv, h1, h2, by rw [← h3, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]⟩
  by_cases h0 : a 0 ≠ 0
  · exact mk (Matrix.of ![![a 0, 0, 0], ![a 1, 1, 0], ![a 2, 0, 1]])
      (Matrix.of ![![(a 0)⁻¹, 0, 0], ![-a 1 * (a 0)⁻¹, 1, 0], ![-a 2 * (a 0)⁻¹, 0, 1]])
      (fin3_mul_one fun i j => by
        fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ h0, mul_comm])
      (funext fun i => by fin_cases i <;> simp)
  · push Not at h0; by_cases h1 : a 1 ≠ 0
    · exact mk (Matrix.of ![![0, 1, 0], ![a 1, 0, 0], ![a 2, 0, 1]])
        (Matrix.of ![![0, (a 1)⁻¹, 0], ![1, 0, 0], ![0, -a 2 * (a 1)⁻¹, 1]])
        (fin3_mul_one fun i j => by
          fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ h1, mul_comm])
        (funext fun i => by fin_cases i <;> simp [h0])
    · push Not at h1
      have h2 : a 2 ≠ 0 := fun h2 => ha (funext fun i => by fin_cases i <;> assumption)
      exact mk (Matrix.of ![![0, 0, 1], ![0, 1, 0], ![a 2, 0, 0]])
        (Matrix.of ![![0, 0, (a 2)⁻¹], ![0, 1, 0], ![1, 0, 0]])
        (fin3_mul_one fun i j => by fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ h2])
        (funext fun i => by fin_cases i <;> simp [h0, h1])

/-- For any nonzero `u : Fin 2 → ℂ`, there is a block-diagonal `1 ⊕ GL₂(ℂ)` matrix `T` fixing
`e₀` (in both row `0` and column `0`) whose second column is `![0, u 0, u 1]`, so
`Tinv *ᵥ ![0, u 0, u 1] = e₁`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_unit_fin_three_fix_zero_col1 {u : Fin 2 → ℂ} (hu : u ≠ 0) :
    ∃ T Tinv : Matrix (Fin 3) (Fin 3) ℂ,
      T * Tinv = 1 ∧ Tinv * T = 1 ∧ T 0 1 = 0 ∧ T 0 2 = 0 ∧ Tinv 0 0 = 1 ∧
      (∀ i : Fin 3, T i 0 = if i = 0 then 1 else 0) ∧
      (∀ i : Fin 3, Tinv i 0 = if i = 0 then 1 else 0) ∧
      T 1 1 = u 0 ∧ T 2 1 = u 1 ∧ Tinv *ᵥ ![0, u 0, u 1] = Pi.single 1 1 := by
  have hvec (T Tinv : Matrix (Fin 3) (Fin 3) ℂ) (hTiT : Tinv * T = 1)
      (h01 : T 0 1 = 0) (h11 : T 1 1 = u 0) (h21 : T 2 1 = u 1) :
      Tinv *ᵥ ![0, u 0, u 1] = Pi.single 1 1 := by
    have hcol : T *ᵥ Pi.single 1 1 = ![0, u 0, u 1] := funext fun i => by
      fin_cases i <;> simp [h01, h11, h21]
    rw [← hcol, Matrix.mulVec_mulVec, hTiT, Matrix.one_mulVec]
  by_cases h0 : u 0 ≠ 0
  · have h1 : Matrix.of ![![1, 0, 0], ![0, u 0, 0], ![0, u 1, 1]] *
        Matrix.of ![![1, 0, 0], ![0, (u 0)⁻¹, 0], ![0, -u 1 * (u 0)⁻¹, 1]] = 1 :=
      fin3_mul_one fun i j => by fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ h0, mul_comm]
    have h2 := mul_eq_one_comm.mp h1
    exact ⟨_, _, h1, h2, rfl, rfl, rfl,
      fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl, rfl, rfl,
      hvec _ _ h2 rfl rfl rfl⟩
  · push Not at h0
    have h1u : u 1 ≠ 0 := fun h1 => hu (funext fun i => by fin_cases i <;> assumption)
    have h1 : Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, u 1, 0]] *
        Matrix.of ![![1, 0, 0], ![0, 0, (u 1)⁻¹], ![0, 1, 0]] = 1 :=
      fin3_mul_one fun i j => by fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ h1u]
    have h2 := mul_eq_one_comm.mp h1
    exact ⟨_, _, h1, h2, rfl, rfl, rfl,
      fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl, h0.symm, rfl,
      hvec _ _ h2 rfl h0.symm rfl⟩

/-! ## Section 3: Rectangular rank-`≤ 3` compression (`m ≥ 5`, `n ≥ 5`) -/

private def u3BlkRect {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n) :
    Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin (n - 3)) ℂ :=
  ⟨⟨fun B a b => B ⟨a.val, by omega⟩ ⟨3 + b.val, by omega⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private def v3BlkRect {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n) :
    Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin (m - 3)) (Fin 3) ℂ :=
  ⟨⟨fun B a b => B ⟨3 + a.val, by omega⟩ ⟨b.val, by omega⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- Pulling back `(a, b)`-compression along an invertible left-right equivalence `M ↦ P * M * Q`.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isRectCompressed_of_map_lrMap {m n a b : ℕ}
    {S : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)}
    {P Pinv : Matrix (Fin m) (Fin m) ℂ} {Q Qinv : Matrix (Fin n) (Fin n) ℂ}
    (hPPi : P * Pinv = 1) (hPiP : Pinv * P = 1) (hQiQ : Qinv * Q = 1)
    (hC : IsRectCompressed (S.map (lrMap P Q)) a b) : IsRectCompressed S a b := by
  obtain ⟨V', W', hV', hW', hM⟩ := hC
  refine ⟨V'.map Q.mulVecLin, W'.map Pinv.mulVecLin,
    (Submodule.equivMapOfInjective _ (fun _ _ h => by
      simpa [Matrix.mulVec_mulVec, hQiQ] using congrArg (Qinv *ᵥ ·) h) V').symm.finrank_eq.trans
      hV',
    (Submodule.equivMapOfInjective _ (fun _ _ h => by
      simpa [Matrix.mulVec_mulVec, hPPi] using congrArg (P *ᵥ ·) h) W').symm.finrank_eq.trans
      hW',
    fun M hMS _ ⟨v, hv, hEq⟩ => hEq ▸ mem_map.mpr ⟨(P * M * Q) *ᵥ v, hM _ ⟨M, hMS, rfl⟩ v hv, by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPiP,
        Matrix.one_mul]⟩⟩

/-- An invertible left-right equivalence `M ↦ P * M * Q` preserves trivial right and left common
kernels, rank bounds, and subspace dimension. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem map_lrMap_kernel_rank_finrank {m n k : ℕ}
    {S : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)}
    {P Pinv : Matrix (Fin m) (Fin m) ℂ} {Q Qinv : Matrix (Fin n) (Fin n) ℂ}
    (hPPi : P * Pinv = 1) (hPiP : Pinv * P = 1) (hQQi : Q * Qinv = 1) (hQiQ : Qinv * Q = 1)
    (hNoR : ∀ x : Fin n → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    (hNoL : ∀ y : Fin m → ℂ, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0)
    (hRank : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ k) :
    (∀ x : Fin n → ℂ, (∀ M ∈ S.map (lrMap P Q), M *ᵥ x = 0) → x = 0) ∧
    (∀ y : Fin m → ℂ, (∀ M ∈ S.map (lrMap P Q), Mᵀ *ᵥ y = 0) → y = 0) ∧
    (∀ M ∈ S.map (lrMap P Q), finrank ℂ (range M.mulVecLin) ≤ k) ∧
    finrank ℂ (S.map (lrMap P Q)) = finrank ℂ S := by
  have hInj : Function.Injective (lrMap P Q) := fun A B h => by
    simpa [lrMap, Matrix.mul_assoc, ← Matrix.mul_assoc Pinv P, hPiP, hQQi] using
      congrArg (fun M => Pinv * M * Qinv) h
  refine ⟨fun x hx => by
      have hQx : Q *ᵥ x = 0 := hNoR (Q *ᵥ x) fun M hM => by
        simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPiP] using
          congrArg (Pinv *ᵥ ·) (hx (P * M * Q) ⟨M, hM, rfl⟩)
      simpa [Matrix.mulVec_mulVec, hQiQ] using congrArg (Qinv *ᵥ ·) hQx,
    fun y hy => by
      have hPy : Pᵀ *ᵥ y = 0 := hNoL (Pᵀ *ᵥ y) fun M hM => by
        have h1 := congrArg (Qinvᵀ *ᵥ ·) (hy (P * M * Q) ⟨M, hM, rfl⟩)
        rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_zero,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hQQi,
          Matrix.transpose_one, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
      simpa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPPi] using
        congrArg (Pinvᵀ *ᵥ ·) hPy,
    by rintro _ ⟨B, hBS, rfl⟩
       exact (finrank_mono (show range (P * B * Q).mulVecLin ≤ (range B.mulVecLin).map P.mulVecLin
         by rintro _ ⟨v, rfl⟩; exact ⟨B *ᵥ (Q *ᵥ v), ⟨Q *ᵥ v, rfl⟩, by
           simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩)).trans
         ((Submodule.finrank_map_le _ _).trans (hRank B hBS)),
    (Submodule.equivMapOfInjective (lrMap P Q) hInj S).symm.finrank_eq⟩

private theorem lr_conj_step {m n : ℕ} {S : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)}
    {P Pinv : Matrix (Fin m) (Fin m) ℂ} {Q Qinv : Matrix (Fin n) (Fin n) ℂ}
    (hPPi : P * Pinv = 1) (hPiP : Pinv * P = 1) (hQQi : Q * Qinv = 1) (hQiQ : Qinv * Q = 1)
    (hNoR : ∀ x : Fin n → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    (hNoL : ∀ y : Fin m → ℂ, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0)
    (hRank : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 3)
    (hCont : let S' := S.map (lrMap P Q)
      (∀ x : Fin n → ℂ, (∀ M ∈ S', M *ᵥ x = 0) → x = 0) →
      (∀ y : Fin m → ℂ, (∀ M ∈ S', Mᵀ *ᵥ y = 0) → y = 0) →
      (∀ M ∈ S', finrank ℂ (range M.mulVecLin) ≤ 3) →
      IsRectCompressed S' (n - 2) 1 ∨ IsRectCompressed S' (n - 1) 2) :
    IsRectCompressed S (n - 2) 1 ∨ IsRectCompressed S (n - 1) 2 := by
  obtain ⟨hNoR', hNoL', hRank', _⟩ :=
    map_lrMap_kernel_rank_finrank hPPi hPiP hQQi hQiQ hNoR hNoL hRank
  exact (hCont hNoR' hNoL' hRank').imp
    (isRectCompressed_of_map_lrMap hPPi hPiP hQiQ)
    (isRectCompressed_of_map_lrMap hPPi hPiP hQiQ)

private theorem blockDiag3_conj_step {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {S : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)} (hE₃ : diag3Mat m n ∈ S)
    (hNoR : ∀ x : Fin n → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    (hNoL : ∀ y : Fin m → ℂ, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0)
    (hRank : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 3)
    {T Tinv : Matrix (Fin 3) (Fin 3) ℂ} (hTTi : T * Tinv = 1) (hTiT : Tinv * T = 1)
    (hCont : let S' := S.map (lrMap (blockDiag3Id hm Tinv) (blockDiag3Id hn T))
      diag3Mat m n ∈ S' → (∀ x : Fin n → ℂ, (∀ M ∈ S', M *ᵥ x = 0) → x = 0) →
      (∀ y : Fin m → ℂ, (∀ M ∈ S', Mᵀ *ᵥ y = 0) → y = 0) →
      (∀ M ∈ S', finrank ℂ (range M.mulVecLin) ≤ 3) →
      IsRectCompressed S' (n - 2) 1 ∨ IsRectCompressed S' (n - 1) 2) :
    IsRectCompressed S (n - 2) 1 ∨ IsRectCompressed S (n - 1) 2 :=
  lr_conj_step (blockDiag3Id_mul_inv hm hTiT) (blockDiag3Id_mul_inv hm hTTi)
    (blockDiag3Id_mul_inv hn hTTi) (blockDiag3Id_mul_inv hn hTiT) hNoR hNoL hRank
    (hCont ⟨_, hE₃, blockDiag3Id_conj_diag3 hm hn hTiT⟩)

private theorem diag3_block_identities {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n)
    {S : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)} (hE₃ : diag3Mat m n ∈ S)
    (hRank : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 3)
    {B : Matrix (Fin m) (Fin n) ℂ} (hB : B ∈ S)
    {a : Fin m} {b : Fin n} (ha : 3 ≤ (a : ℕ)) (hb : 3 ≤ (b : ℕ)) :
    B a b = 0 ∧
    B a ⟨0, by omega⟩ * B ⟨0, by omega⟩ b + B a ⟨1, by omega⟩ * B ⟨1, by omega⟩ b +
      B a ⟨2, by omega⟩ * B ⟨2, by omega⟩ b = 0 ∧
    ∑ j : Fin 3, (∑ k : Fin 3, B a ⟨k.val, by omega⟩ * B ⟨k.val, by omega⟩ ⟨j.val, by omega⟩) *
      B ⟨j.val, by omega⟩ b = 0 := by
  let rFn : Fin 4 → Fin m := ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, a]
  let cFn : Fin 4 → Fin n := ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, b]
  let B4 : Matrix (Fin 4) (Fin 4) ℂ := B.submatrix rFn cFn
  have hDet (t : ℂ) : (t • Matrix.diagonal ![1, 1, 1, 0] + B4).det = 0 := by
    rw [show t • Matrix.diagonal (![1, 1, 1, 0] : Fin 4 → ℂ) + B4 =
        (t • diag3Mat m n + B).submatrix rFn cFn by
      ext i j; have hlt (k : ℕ) (hk : k < 3) : k ≠ (b : ℕ) := by omega
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply,
        Matrix.diagonal_apply, B4, diag3Mat, Matrix.of_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;>
        simp [rFn, cFn, show ¬ (a : ℕ) < 3 by omega, hlt 0 (by omega), hlt 1 (by omega),
          hlt 2 (by omega)]]
    exact submatrix_four_det_eq_zero_of_rank_le_three_rect
      (hRank _ (S.add_mem (S.smul_mem t hE₃) hB)) _ _
  obtain ⟨hY, hVU, hVXU, _⟩ := det_add_diag1110_identities B4 hDet
  refine ⟨by simpa [B4, rFn, cFn] using hY,
    by simpa [B4, rFn, cFn, dotProduct, Fin.sum_univ_three] using hVU, ?_⟩
  simp only [B4, rFn, cFn, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.submatrix_apply, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two] at hVXU ⊢
  linear_combination hVXU

private theorem rank_le_three_u0_v01_zero {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n)
    (S₂ : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)) (hE₃₂ : diag3Mat m n ∈ S₂)
    (hNoL₂ : ∀ y : Fin m → ℂ, (∀ M ∈ S₂, Mᵀ *ᵥ y = 0) → y = 0)
    (hRank₂ : ∀ M ∈ S₂, finrank ℂ (range M.mulVecLin) ≤ 3)
    (hU12₂ : ∀ M ∈ S₂, ∀ {i : Fin m} {b : Fin n},
      ((i : ℕ) = 1 ∨ (i : ℕ) = 2) → 3 ≤ (b : ℕ) → M i b = 0)
    (hV0₂ : ∀ M ∈ S₂, ∀ {a : Fin m}, 3 ≤ (a : ℕ) → M a ⟨0, by omega⟩ = 0)
    (hV1₂ : ∀ M ∈ S₂, ∀ {a : Fin m}, 3 ≤ (a : ℕ) → M a ⟨1, by omega⟩ = 0)
    (hp0₂ : ∃ M ∈ S₂, M ⟨0, by omega⟩ ⟨3, by omega⟩ ≠ 0) :
    IsRectCompressed S₂ (n - 2) 1 ∨ IsRectCompressed S₂ (n - 1) 2 := by
  let r0 : Fin m := ⟨0, by omega⟩; let r1 : Fin m := ⟨1, by omega⟩
  let r2 : Fin m := ⟨2, by omega⟩; let r3 : Fin m := ⟨3, by omega⟩
  let c0 : Fin n := ⟨0, by omega⟩; let c1 : Fin n := ⟨1, by omega⟩
  let c2 : Fin n := ⟨2, by omega⟩; let c3 : Fin n := ⟨3, by omega⟩
  have hY₂ (M : Matrix (Fin m) (Fin n) ℂ) (hM : M ∈ S₂) {a : Fin m} {b : Fin n}
      (ha : 3 ≤ (a : ℕ)) (hb : 3 ≤ (b : ℕ)) : M a b = 0 :=
    (diag3_block_identities hm hn hE₃₂ hRank₂ hM ha hb).1
  obtain ⟨Mp, hMp, hMp0⟩ := hp0₂
  obtain ⟨Mq, hMq, hMq0⟩ : ∃ M ∈ S₂, M r3 c2 ≠ 0 := by
    by_contra h; push Not at h
    have h0 := hNoL₂ (Pi.single r3 1) fun M hM => funext fun j => by
      simp only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply, Pi.zero_apply]
      rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 ∨ 3 ≤ (j : ℕ)) with
        h' | h' | h' | h' <;> [(exact (show j = c0 from Fin.ext h') ▸ hV0₂ M hM (le_refl 3));
        (exact (show j = c1 from Fin.ext h') ▸ hV1₂ M hM (le_refl 3));
        (exact (show j = c2 from Fin.ext h') ▸ h M hM); exact hY₂ M hM (le_refl 3) h']
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 r3)
  let ev (r : Fin m) (c : Fin n) : S₂ →ₗ[ℂ] ℂ :=
    ⟨⟨fun Z => Z.val r c, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hX20₂ (M : Matrix (Fin m) (Fin n) ℂ) (hM : M ∈ S₂) : M r2 c0 = 0 :=
    mul_three_lin_force_third (ev r0 c3) (ev r3 c2) (ev r2 c0) (fun Z => by
      have hvxu := (diag3_block_identities hm hn hE₃₂ hRank₂ Z.property (a := r3) (b := c3)
        (le_refl 3) (le_refl 3)).2.2
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two] at hvxu
      rw [hU12₂ Z.val Z.property (i := r1) (b := c3) (Or.inl rfl) (le_refl 3),
        hU12₂ Z.val Z.property (i := r2) (b := c3) (Or.inr rfl) (le_refl 3),
        hV0₂ Z.val Z.property (a := r3) (le_refl 3),
        hV1₂ Z.val Z.property (a := r3) (le_refl 3)] at hvxu
      change Z.val r0 c3 * Z.val r3 c2 * Z.val r2 c0 = 0; linear_combination hvxu)
      ⟨⟨Mp, hMp⟩, hMp0⟩ ⟨⟨Mq, hMq⟩, hMq0⟩ ⟨M, hM⟩
  rcases lin_four_dichotomy (ev r0 c3) (ev r3 c2) (ev r1 c0) (ev r2 c1)
      ⟨⟨Mp, hMp⟩, hMp0⟩ ⟨⟨Mq, hMq⟩, hMq0⟩ (fun W => by
        have hdet := submatrix_four_det_eq_zero_of_rank_le_three_rect (hRank₂ W.val W.property)
          ![r0, r1, r2, r3] ![c0, c1, c2, c3]
        rw [det_fin_four_row3] at hdet
        simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          hU12₂ W.val W.property (i := r1) (b := c3) (Or.inl rfl) (le_refl 3),
          hU12₂ W.val W.property (i := r2) (b := c3) (Or.inr rfl) (le_refl 3),
          hY₂ W.val W.property (a := r3) (b := c3) (le_refl 3) (le_refl 3), hX20₂ W.val W.property,
          show W.val r3 c0 = 0 from hV0₂ W.val W.property (le_refl 3),
          show W.val r3 c1 = 0 from hV1₂ W.val W.property (le_refl 3)] at hdet
        change W.val r0 c3 * (W.val r3 c2 * (W.val r1 c0 * W.val r2 c1)) = 0
        linear_combination -hdet) with h10 | h21
  · exact Or.inl (compressed_codim_two_of_blocks hm hn hU12₂ hV0₂ hY₂
      (fun M hM => h10 ⟨M, hM⟩) hX20₂)
  · right
    let pr := LinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) c2
    let W : Submodule ℂ (Fin m → ℂ) :=
      Submodule.span ℂ (Set.range ![(Pi.single r0 (1 : ℂ) : Fin m → ℂ), Pi.single r1 1])
    refine ⟨ker pr, W, by
      have hr := LinearMap.finrank_range_add_finrank_ker pr
      rw [LinearMap.range_eq_top.mpr fun c => ⟨Pi.single c2 c, by simp [pr]⟩,
        finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hr; omega, by
      rw [finrank_span_eq_card (Fintype.linearIndependent_iff.mpr fun a ha i => by
        have h0 := congrFun ha r0; have h1 := congrFun ha r1
        simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_apply, Fin.ext_iff, r0, r1,
          Pi.zero_apply] at h0 h1; fin_cases i <;> [simpa using h0; simpa using h1]),
        Fintype.card_fin], fun M hM v hv => ?_⟩
    have hv2 : v c2 = 0 := mem_ker.mp hv; have hM21 : M r2 c1 = 0 := h21 ⟨M, hM⟩
    rw [show M *ᵥ v = (M *ᵥ v) r0 • Pi.single r0 1 + (M *ᵥ v) r1 • Pi.single r1 1 from
      funext fun i => by
        by_cases hi0 : i = r0; · subst hi0; simp [Fin.ext_iff, r0, r1]
        by_cases hi1 : i = r1; · subst hi1; simp [Fin.ext_iff, r0, r1]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hi0,
          Pi.single_eq_of_ne hi1, smul_zero, add_zero, Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi' : (i : ℕ) = 2 ∨ 3 ≤ (i : ℕ) := by
          have : (i : ℕ) ≠ 0 := fun h => hi0 (Fin.ext h)
          have : (i : ℕ) ≠ 1 := fun h => hi1 (Fin.ext h); omega
        rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 ∨ 3 ≤ (j : ℕ)) with
          hj | hj | hj | hj
        · rcases hi' with h2 | h3 <;> [rw [show i = r2 from Fin.ext h2, show j = c0 from Fin.ext hj,
            hX20₂ M hM, zero_mul]; rw [show j = c0 from Fin.ext hj, hV0₂ M hM h3, zero_mul]]
        · rcases hi' with h2 | h3 <;> [rw [show i = r2 from Fin.ext h2, show j = c1 from Fin.ext hj,
            hM21, zero_mul]; rw [show j = c1 from Fin.ext hj, hV1₂ M hM h3, zero_mul]]
        · rw [show j = c2 from Fin.ext hj, hv2, mul_zero]
        · rcases hi' with h2 | h3 <;>
            [rw [hU12₂ M hM (Or.inr h2) hj, zero_mul]; rw [hY₂ M hM h3 hj, zero_mul]]]
    exact W.add_mem (W.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
      (W.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))

private theorem rank_le_three_compressed_of_u_rank_le_one {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n)
    (S' : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)) (hE₃ : diag3Mat m n ∈ S')
    (hNoR' : ∀ x : Fin n → ℂ, (∀ M ∈ S', M *ᵥ x = 0) → x = 0)
    (hNoL' : ∀ y : Fin m → ℂ, (∀ M ∈ S', Mᵀ *ᵥ y = 0) → y = 0)
    (hRank' : ∀ M ∈ S', finrank ℂ (range M.mulVecLin) ≤ 3)
    (hURank : ∀ B ∈ S', finrank ℂ (range (u3BlkRect hm hn B).mulVecLin) ≤ 1) :
    IsRectCompressed S' (n - 2) 1 ∨ IsRectCompressed S' (n - 1) 2 := by
  let uBlk := u3BlkRect hm hn
  obtain ⟨a, ha0, haImg⟩ : ∃ a : Fin 3 → ℂ, a ≠ 0 ∧ ∀ B ∈ S', range (uBlk B).mulVecLin ≤ ℂ ∙ a := by
    rcases rank_le_one_dichotomy_rect (S'.map uBlk)
      (by rintro _ ⟨B, hB, rfl⟩; exact hURank B hB) with ⟨a, ha0, ha⟩ | ⟨V, hV, hKer⟩
    · exact ⟨a, ha0, fun B hB => ha (uBlk B) (mem_map_of_mem hB)⟩
    · exfalso
      obtain ⟨z, hzV, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := V)
        fun hbot => by rw [hbot, finrank_bot] at hV; omega
      let x : Fin n → ℂ := fun j => if hj : 3 ≤ (j : ℕ) then z ⟨j.val - 3, by omega⟩ else 0
      have hx0 : x = 0 := hNoR' x fun B hB => funext fun r => by
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        by_cases hr : (r : ℕ) < 3
        · rw [sum_ge_three_eq_sum_sub (by omega) _ (fun j hj => by
            simp [x, show ¬ 3 ≤ (j : ℕ) by omega]),
            show ∑ k : Fin (n - 3), B r ⟨3 + k.val, by omega⟩ * x ⟨3 + k.val, by omega⟩ =
              (uBlk B *ᵥ z) ⟨r.val, hr⟩ from Finset.sum_congr rfl fun k _ => by
                simp only [x, show 3 ≤ ((⟨3 + k.val, by omega⟩ : Fin n) : ℕ) by simp, ↓reduceDIte,
                  show (⟨(3 + k.val) - 3, by omega⟩ : Fin (n - 3)) = k from Fin.ext (by simp)]; rfl]
          simp [hKer (uBlk B) (mem_map_of_mem hB) z hzV]
        · exact Finset.sum_eq_zero fun j _ => by
            by_cases hj : 3 ≤ (j : ℕ)
            · rw [(diag3_block_identities hm hn hE₃ hRank' hB (by omega) hj).1, zero_mul]
            · simp [x, hj]
      exact hz0 (funext fun b => by simpa [x] using congrFun hx0 ⟨3 + b.val, by omega⟩)
  obtain ⟨T, Tinv, hTTi, hTiT, hTia⟩ := exists_unit_fin_three_map_zero ha0
  have hm3 : 3 ≤ m := by omega
  have hn3 : 3 ≤ n := by omega
  refine blockDiag3_conj_step hm3 hn3 hE₃ hNoR' hNoL' hRank' hTTi hTiT
    fun hE₃₁ hNoR₁ hNoL₁ hRank₁ => ?_
  let S₁ := S'.map (lrMap (blockDiag3Id hm3 Tinv) (blockDiag3Id hn3 T))
  let r0 : Fin m := ⟨0, by omega⟩; let r1 : Fin m := ⟨1, by omega⟩; let r2 : Fin m := ⟨2, by omega⟩
  let c0 : Fin n := ⟨0, by omega⟩; let c1 : Fin n := ⟨1, by omega⟩
  let c2 : Fin n := ⟨2, by omega⟩; let c3 : Fin n := ⟨3, by omega⟩
  have hU12 (M : Matrix (Fin m) (Fin n) ℂ) (hM : M ∈ S₁) {i : Fin m} {b : Fin n}
      (hi : (i : ℕ) = 1 ∨ (i : ℕ) = 2) (hb : 3 ≤ (b : ℕ)) : M i b = 0 := by
    obtain ⟨B, hB, rfl⟩ := hM; change (blockDiag3Id hm3 Tinv * B * blockDiag3Id hn3 T) i b = 0
    rw [blockDiag3Id_conj_lt_ge hm3 hn3 _ _ _ (by omega) hb]
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      (haImg B hB ⟨Pi.single ⟨b.val - 3, by omega⟩ 1, rfl⟩)
    rw [show (fun r : Fin 3 => B ⟨r.val, by omega⟩ b) =
          uBlk B *ᵥ Pi.single ⟨b.val - 3, by omega⟩ 1 from
        funext fun r => by
          have hb' : (⟨3 + (b.val - 3), by omega⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
          simp only [Matrix.mulVec_single_one, Matrix.col_apply, uBlk, u3BlkRect, LinearMap.coe_mk]
          exact congrArg (B ⟨r.val, by omega⟩) hb'.symm,
      show uBlk B *ᵥ Pi.single ⟨b.val - 3, by omega⟩ 1 = t • a from ht.symm,
      Matrix.mulVec_smul, hTia]
    simp [Pi.single_eq_of_ne (show (⟨i.val, by omega⟩ : Fin 3) ≠ 0 by
      rcases hi with h | h <;> simp [Fin.ext_iff, h])]
  have hY₁ (M : Matrix (Fin m) (Fin n) ℂ) (hM : M ∈ S₁) {a : Fin m} {b : Fin n}
      (ha : 3 ≤ (a : ℕ)) (hb : 3 ≤ (b : ℕ)) : M a b = 0 :=
    (diag3_block_identities hm hn hE₃₁ hRank₁ hM ha hb).1
  obtain ⟨Mp, hMp, hMp0⟩ : ∃ M ∈ S₁, M r0 c3 ≠ 0 := by
    by_contra h; push Not at h
    have h0 := hNoR₁ (Pi.single c3 1) fun M hM => funext fun i => by
      simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply]
      rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 ∨ 3 ≤ (i : ℕ)) with
        h' | h' | h' | h' <;> [(exact (show i = r0 from Fin.ext h') ▸ h M hM);
        exact hU12 M hM (Or.inl h') (le_refl 3); exact hU12 M hM (Or.inr h') (le_refl 3);
        exact hY₁ M hM h' (le_refl 3)]
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 c3)
  let ev₁ (r : Fin m) (c : Fin n) : S₁ →ₗ[ℂ] ℂ :=
    ⟨⟨fun Z => Z.val r c, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hVcol0 (M : Matrix (Fin m) (Fin n) ℂ) (hM : M ∈ S₁) {a : Fin m} (ha : 3 ≤ (a : ℕ)) :
      M a c0 = 0 :=
    mul_three_lin_force_third (ev₁ r0 c3) (ev₁ r0 c3) (ev₁ a c0) (fun Z => by
      have hvu := (diag3_block_identities hm hn hE₃₁ hRank₁ Z.property (b := c3) ha (le_refl 3)).2.1
      rw [hU12 Z.val Z.property (i := r1) (b := c3) (Or.inl rfl) (le_refl 3),
        hU12 Z.val Z.property (i := r2) (b := c3) (Or.inr rfl) (le_refl 3)] at hvu
      change Z.val r0 c3 * Z.val r0 c3 * Z.val a c0 = 0; linear_combination Z.val r0 c3 * hvu)
      ⟨⟨Mp, hMp⟩, hMp0⟩ ⟨⟨Mp, hMp⟩, hMp0⟩ ⟨M, hM⟩
  let v12Blk : Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin (m - 3)) (Fin 2) ℂ :=
    ⟨⟨fun M i j => M ⟨3 + i.val, by omega⟩ ⟨1 + j.val, by omega⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hv12 (M : Matrix (Fin m) (Fin n) ℂ) (i : Fin (m - 3)) (j : Fin 2) :
      v12Blk M i j = M ⟨3 + i.val, by omega⟩ ⟨1 + j.val, by omega⟩ := rfl
  by_cases hV12rk2 : ∃ Mv ∈ S₁, ∃ i₁ i₂ : Fin (m - 3),
      v12Blk Mv i₁ 0 * v12Blk Mv i₂ 1 - v12Blk Mv i₁ 1 * v12Blk Mv i₂ 0 ≠ 0
  · obtain ⟨Mv, hMvS, i₁, i₂, hMinNe⟩ := hV12rk2
    let a₁ : Fin m := ⟨3 + i₁.val, by omega⟩; let a₂ : Fin m := ⟨3 + i₂.val, by omega⟩
    have hXr0 (r : Fin m) (hr : (r : ℕ) = 1 ∨ (r : ℕ) = 2) (M : Matrix (Fin m) (Fin n) ℂ)
        (hM : M ∈ S₁) : M r c0 = 0 :=
      lin_quad_elim (ev₁ r0 c3) (ev₁ r c0)
        (fun Z => Z.val a₁ c1 * Z.val a₂ c2 - Z.val a₁ c2 * Z.val a₂ c1)
        (det2_quad (ev₁ a₁ c1) (ev₁ a₁ c2) (ev₁ a₂ c1) (ev₁ a₂ c2))
        ⟨⟨Mp, hMp⟩, hMp0⟩ ⟨⟨Mv, hMvS⟩, hMinNe⟩ (fun Z => by
          have hdet := submatrix_four_det_eq_zero_of_rank_le_three_rect (hRank₁ Z.val Z.property)
            ![r0, r, a₁, a₂] ![c0, c1, c2, c3]
          rw [det_fin_four_row3] at hdet
          simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
            hU12 Z.val Z.property (i := r) (b := c3) hr (le_refl 3),
            hY₁ Z.val Z.property (a := a₁) (b := c3) (by simp [a₁]) (le_refl 3),
            hY₁ Z.val Z.property (a := a₂) (b := c3) (by simp [a₂]) (le_refl 3),
            hVcol0 Z.val Z.property (a := a₁) (by simp [a₁]),
            hVcol0 Z.val Z.property (a := a₂) (by simp [a₂])]
            at hdet
          change Z.val r0 c3 *
            (Z.val r c0 * (Z.val a₁ c1 * Z.val a₂ c2 - Z.val a₁ c2 * Z.val a₂ c1)) = 0
          linear_combination -hdet) ⟨M, hM⟩
    exact Or.inl (compressed_codim_two_of_blocks hm hn hU12 hVcol0 hY₁
      (hXr0 r1 (Or.inl rfl)) (hXr0 r2 (Or.inr rfl)))
  · push Not at hV12rk2
    have hV12rk : ∀ N ∈ S₁.map v12Blk, finrank ℂ (range N.mulVecLin) ≤ 1 := by
      rintro _ ⟨M, hM, rfl⟩
      refine finrank_range_le_one_of_two_minor fun i₁ i₂ j₁ j₂ => ?_
      fin_cases j₁ <;> fin_cases j₂ <;> [ring; exact hV12rk2 M hM i₁ i₂;
        linear_combination -(hV12rk2 M hM i₁ i₂); ring]
    obtain ⟨u, hu0, huKer⟩ : ∃ u : Fin 2 → ℂ, u ≠ 0 ∧ ∀ M ∈ S₁, v12Blk M *ᵥ u = 0 := by
      rcases rank_le_one_dichotomy_rect (S₁.map v12Blk) hV12rk with ⟨w, _, hwImg⟩ | ⟨U, hU, hUKer⟩
      · exfalso
        let i0 : Fin (m - 3) := ⟨0, by omega⟩; let i1 : Fin (m - 3) := ⟨1, by omega⟩
        obtain ⟨z, hz0, hzw⟩ : ∃ z : Fin (m - 3) → ℂ, z ≠ 0 ∧ z ⬝ᵥ w = 0 := by
          by_cases h0 : w i0 = 0
          · exact ⟨Pi.single i0 1, fun h => (one_ne_zero : (1 : ℂ) ≠ 0)
              (by simpa using congrFun h i0), by simp [h0]⟩
          · exact ⟨(-w i1) • Pi.single i0 1 + w i0 • Pi.single i1 1,
              fun h => h0 (by simpa [Pi.single_eq_of_ne (show i0 ≠ i1 from fun e => by
                simpa [i0, i1] using congrArg Fin.val e).symm] using congrFun h i1),
              by simp [add_dotProduct, smul_dotProduct]; ring⟩
        let y : Fin m → ℂ := fun i => if hi : 3 ≤ (i : ℕ) then z ⟨i.val - 3, by omega⟩ else 0
        have hy0 : y = 0 := hNoL₁ y fun M hM => funext fun j => by
          have hCol (k : Fin 2) : ∑ i : Fin m, M i ⟨1 + k.val, by omega⟩ * y i = 0 := by
            rw [sum_ge_three_eq_sum_sub hm3 _ (fun i hi => by
              simp [y, show ¬ 3 ≤ (i : ℕ) by omega]),
              show ∑ l : Fin (m - 3), M ⟨3 + l.val, by omega⟩ ⟨1 + k.val, by omega⟩ *
                y ⟨3 + l.val, by omega⟩ = z ⬝ᵥ (v12Blk M *ᵥ Pi.single k 1) from
                Finset.sum_congr rfl fun l _ => by
                  simp only [y, show 3 ≤ ((⟨3 + l.val, by omega⟩ : Fin m) : ℕ) by simp, ↓reduceDIte,
                    Matrix.mulVec_single_one, Matrix.col_apply, hv12,
                    show (⟨(3 + l.val) - 3, by omega⟩ : Fin (m - 3)) = l from Fin.ext (by simp),
                    mul_comm]]
            obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
              (hwImg (v12Blk M) (mem_map_of_mem hM) ⟨Pi.single k 1, rfl⟩)
            rw [show v12Blk M *ᵥ Pi.single k 1 = t • w from ht.symm, dotProduct_smul, hzw,
              smul_zero]
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
          rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 ∨ 3 ≤ (j : ℕ)) with
            h | h | h | h
          · exact Finset.sum_eq_zero fun i _ => by
              by_cases hi : 3 ≤ (i : ℕ); · rw [show j = c0 from Fin.ext h, hVcol0 M hM hi, zero_mul]
              · simp [y, hi]
          · exact (show j = ⟨1 + (0 : Fin 2).val, by omega⟩ from Fin.ext (by simp [h])) ▸ hCol 0
          · exact (show j = ⟨1 + (1 : Fin 2).val, by omega⟩ from Fin.ext (by simp [h])) ▸ hCol 1
          · exact Finset.sum_eq_zero fun i _ => by
              by_cases hi : 3 ≤ (i : ℕ); · rw [hY₁ M hM hi h, zero_mul]
              · simp [y, hi]
        exact hz0 (funext fun i => by simpa [y] using congrFun hy0 ⟨3 + i.val, by omega⟩)
      · obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U)
          fun hbot => by rw [hbot, finrank_bot] at hU; omega
        exact ⟨u, hu0, fun M hM => hUKer (v12Blk M) (mem_map_of_mem hM) u huU⟩
    obtain ⟨R, Rinv, hRRi, hRiR, hR01, _, hRi00, hRc0, hRic0, hR11, hR21, _⟩ :=
      exists_unit_fin_three_fix_zero_col1 hu0
    refine blockDiag3_conj_step hm3 hn3 hE₃₁ hNoR₁ hNoL₁ hRank₁ hRRi hRiR
      fun hE₃₂ _ hNoL₂ hRank₂ => rank_le_three_u0_v01_zero hm hn _ hE₃₂ hNoL₂ hRank₂ ?_ ?_ ?_ ?_
    · rintro _ ⟨B, hB, rfl⟩ i b hi hb
      rw [show lrMap _ _ B i b = _ from blockDiag3Id_conj_lt_ge hm3 hn3 _ _ _ (by omega) hb]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, r1, r2,
        show Rinv ⟨i.val, by omega⟩ 0 = 0 by rcases hi with h | h <;> simp [hRic0, Fin.ext_iff, h],
        hU12 B hB (i := r1) (b := b) (Or.inl rfl) hb, hU12 B hB (i := r2) (b := b) (Or.inr rfl) hb]
    · rintro _ ⟨B, hB, rfl⟩ a ha
      rw [show lrMap _ _ B a c0 = _ from blockDiag3Id_conj_ge_lt hm3 hn3 _ _ _ ha (by simp)]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, c0, hVcol0 B hB ha, hRc0 1, hRc0 2]
    · rintro _ ⟨B, hB, rfl⟩ a ha
      rw [show lrMap _ _ B a c1 = _ from
        blockDiag3Id_conj_ge_lt hm3 hn3 _ _ _ ha (show (1 : ℕ) < 3 by omega)]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply]
      have h1 := congrFun (huKer B hB) ⟨a.val - 3, by omega⟩
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv12, Pi.zero_apply,
        show (⟨3 + (a.val - 3), by omega⟩ : Fin m) = a from Fin.ext (by dsimp; omega)] at h1
      change R 0 1 * B a c0 + R 1 1 * B a c1 + R 2 1 * B a c2 = 0
      rw [hR01, hR11, hR21]; linear_combination h1
    · refine ⟨_, ⟨Mp, hMp, rfl⟩, ?_⟩
      rw [show lrMap _ _ Mp r0 c3 = _ from
        blockDiag3Id_conj_lt_ge hm3 hn3 _ _ _ (Nat.zero_lt_succ 2) (le_refl 3)]
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, r0, r1, r2, c3, hRi00,
        hU12 Mp hMp (i := r1) (b := c3) (Or.inl rfl) (le_refl 3),
        hU12 Mp hMp (i := r2) (b := c3) (Or.inr rfl) (le_refl 3)] using hMp0

/-- **Rectangular rank-`≤ 3` compression (`m ≥ 5`, `n ≥ 5`).** Every kernel-free complex subspace
`S ≤ M_{m × n}(ℂ)` whose elements all have rank at most `3` is either `(n - 2, 1)`-compressed or
`(n - 1, 2)`-compressed. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem rank_le_three_compressed_rect {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n)
    (S : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ))
    (hNoR : ∀ x : Fin n → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    (hNoL : ∀ y : Fin m → ℂ, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0)
    (hRank : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 3) :
    (∃ (V : Submodule ℂ (Fin n → ℂ)) (W : Submodule ℂ (Fin m → ℂ)),
      finrank ℂ V = n - 2 ∧ finrank ℂ W = 1 ∧ ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
    (∃ (V : Submodule ℂ (Fin n → ℂ)) (W : Submodule ℂ (Fin m → ℂ)),
      finrank ℂ V = n - 1 ∧ finrank ℂ W = 2 ∧ ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) := by
  by_cases hLe2 : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 2
  · left
    obtain ⟨V, W, hV, hW, hComp⟩ :=
      rank_le_two_compressed_pred_one_rect (by omega) (by omega) S hNoR hNoL hLe2
    let bV := Module.finBasisOfFinrankEq ℂ V hV; let φ : V →ₗ[ℂ] ℂ := bV.coord ⟨0, by omega⟩
    have hr := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr fun c => ⟨c • bV ⟨0, by omega⟩, by
      simp [φ, map_smul, bV.coord_apply, bV.repr_self]⟩,
      finrank_top, Module.finrank_self, hV] at hr
    exact ⟨(ker φ).map V.subtype, W,
      (Submodule.equivMapOfInjective _ (Submodule.injective_subtype V) _).symm.finrank_eq.trans
        (by omega), hW, fun M hM _ ⟨v, _, hv⟩ => hv ▸ hComp M hM v.val v.property⟩
  · push Not at hLe2; obtain ⟨A, hAS, hAgt2⟩ := hLe2
    obtain ⟨P, Q, ⟨⟨P, Pinv, hPPi, hPiP⟩, rfl⟩, ⟨⟨Q, Qinv, hQQi, hQiQ⟩, rfl⟩, hPAQ⟩ :=
      exists_units_mul_eq_diag_rect (show finrank ℂ (range A.mulVecLin) = 3 by
        have := hRank A hAS; omega)
    refine lr_conj_step hPPi hPiP hQQi hQiQ hNoR hNoL hRank fun hNoR' hNoL' hRank' => ?_
    let S' := S.map (lrMap P Q)
    have hE₃ : diag3Mat m n ∈ S' := ⟨A, hAS, hPAQ⟩
    by_cases hURk : ∀ B ∈ S', finrank ℂ (range (u3BlkRect hm hn B).mulVecLin) ≤ 1
    · exact rank_le_three_compressed_of_u_rank_le_one hm hn S' hE₃ hNoR' hNoL' hRank' hURk
    · have hVRk : ∀ B ∈ S', finrank ℂ (range (v3BlkRect hm hn B).mulVecLin) ≤ 1 := by
        push Not at hURk; obtain ⟨BU, hBUS, hBUgt⟩ := hURk
        obtain ⟨r1, r2, b1, b2, hUmin⟩ : ∃ (r1 r2 : Fin 3) (b1 b2 : Fin (n - 3)),
            u3BlkRect hm hn BU r1 b1 * u3BlkRect hm hn BU r2 b2 -
              u3BlkRect hm hn BU r1 b2 * u3BlkRect hm hn BU r2 b1 ≠ 0 := by
          by_contra h; push Not at h
          exact hBUgt.not_ge (finrank_range_le_one_of_two_minor h)
        let evU (r : Fin 3) (b : Fin (n - 3)) : S' →ₗ[ℂ] ℂ :=
          ⟨⟨fun Z => u3BlkRect hm hn Z.val r b, fun _ _ => rfl⟩, fun _ _ => rfl⟩
        let evV (a : Fin (m - 3)) (c : Fin 3) : S' →ₗ[ℂ] ℂ :=
          ⟨⟨fun Z => v3BlkRect hm hn Z.val a c, fun _ _ => rfl⟩, fun _ _ => rfl⟩
        intro B hB; refine finrank_range_le_one_of_two_minor fun a1 a2 c1 c2 => ?_
        let r1' : Fin m := ⟨r1.val, by omega⟩; let r2' : Fin m := ⟨r2.val, by omega⟩
        let a1' : Fin m := ⟨3 + a1.val, by omega⟩; let a2' : Fin m := ⟨3 + a2.val, by omega⟩
        let c1' : Fin n := ⟨c1.val, by omega⟩; let c2' : Fin n := ⟨c2.val, by omega⟩
        let b1' : Fin n := ⟨3 + b1.val, by omega⟩; let b2' : Fin n := ⟨3 + b2.val, by omega⟩
        rcases eq_zero_or_eq_zero_of_quad_mul_quad
            (fun Z : S' => evU r1 b1 Z * evU r2 b2 Z - evU r1 b2 Z * evU r2 b1 Z)
            (fun Z : S' => evV a1 c1 Z * evV a2 c2 Z - evV a1 c2 Z * evV a2 c1 Z)
            (det2_quad (evU r1 b1) (evU r1 b2) (evU r2 b1) (evU r2 b2))
            (det2_quad (evV a1 c1) (evV a1 c2) (evV a2 c1) (evV a2 c2)) (fun Z => by
              have hY {a : Fin m} {b : Fin n} (ha : 3 ≤ (a : ℕ)) (hb : 3 ≤ (b : ℕ)) :
                  Z.val a b = 0 := (diag3_block_identities hm hn hE₃ hRank' Z.property ha hb).1
              have hdet :=
                submatrix_four_det_eq_zero_of_rank_le_three_rect (hRank' Z.val Z.property)
                ![r1', r2', a1', a2'] ![c1', c2', b1', b2']
              rw [det_fin_four_row3] at hdet
              simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
                hY (a := a1') (b := b1') (by simp [a1']) (by simp [b1']),
                hY (a := a1') (b := b2') (by simp [a1']) (by simp [b2']),
                hY (a := a2') (b := b1') (by simp [a2']) (by simp [b1']),
                hY (a := a2') (b := b2') (by simp [a2']) (by simp [b2'])] at hdet
              change (Z.val r1' b1' * Z.val r2' b2' - Z.val r1' b2' * Z.val r2' b1') *
                (Z.val a1' c1' * Z.val a2' c2' - Z.val a1' c2' * Z.val a2' c1') = 0
              linear_combination hdet) with hp0 | hq0
        · exact (hUmin (hp0 ⟨BU, hBUS⟩)).elim
        · exact hq0 ⟨B, hB⟩
      let S'T := S'.map (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℂ ℂ).toLinearMap
      have hBack {a b : ℕ} (h : IsRectCompressed S'T a b) :
          IsRectCompressed S' (n - b) (m - a) := by
        obtain ⟨VT, WT, hVT, hWT, hC⟩ := h
        obtain ⟨V, W, hV, hW, hC'⟩ := compressed_transpose_rect hVT hWT hC
        exact ⟨V, W, hV, hW, fun M hM v hv => by simpa using hC' Mᵀ (mem_map_of_mem hM) v hv⟩
      rcases (rank_le_three_compressed_of_u_rank_le_one hn hm S'T
          ⟨_, hE₃, Matrix.ext fun i j => by
            simp only [LinearEquiv.coe_toLinearMap, Matrix.transposeLinearEquiv_apply, diag3Mat,
              Matrix.of_apply]; by_cases hij : (i : ℕ) = (j : ℕ) <;> simp [hij, eq_comm]⟩
          (fun y hy => hNoL' y fun M hM => hy Mᵀ (mem_map_of_mem hM))
          (fun x hx => hNoR' x fun M hM => by simpa using hx Mᵀ (mem_map_of_mem hM))
          (by rintro _ ⟨M, hM, rfl⟩
              rw [Matrix.finrank_range_mulVecLin]
              exact (Matrix.rank_transpose M).le.trans
                ((Matrix.finrank_range_mulVecLin M).ge.trans (hRank' M hM)))
          (by rintro _ ⟨B, hB, rfl⟩
              change finrank ℂ (range (u3BlkRect hn hm Bᵀ).mulVecLin) ≤ 1
              rw [show u3BlkRect hn hm Bᵀ = (v3BlkRect hm hn B)ᵀ from Matrix.ext fun _ _ => rfl]
              rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose,
                ← Matrix.finrank_range_mulVecLin]
              exact hVRk B hB)
          ).imp hBack hBack with h1 | h2
      · right; simpa [show m - (m - 2) = 2 by omega] using h1
      · left; simpa [show m - (m - 1) = 1 by omega] using h2

/-- **Square rank-`≤ 3` compression (`d ≥ 5`).** Every kernel-free complex subspace `S ≤ M_d(ℂ)`
whose elements all have rank at most `3` is either `(d - 2, 1)`-compressed or its transpose is
`(d - 2, 1)`-compressed. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem allSingular_rank_le_three_compressed_codim_two_or_transpose {d : ℕ} (hd : 5 ≤ d)
    (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hNoR : ∀ x : Fin d → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    (hNoL : ∀ y : Fin d → ℂ, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0)
    (hRank : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 3) :
    (∃ V W : Submodule ℂ (Fin d → ℂ),
      finrank ℂ V = d - 2 ∧ finrank ℂ W = 1 ∧ ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
    (∃ V W : Submodule ℂ (Fin d → ℂ),
      finrank ℂ V = d - 2 ∧ finrank ℂ W = 1 ∧ ∀ M ∈ S, ∀ v ∈ V, Mᵀ *ᵥ v ∈ W) :=
  (rank_le_three_compressed_rect hd hd S hNoR hNoL hRank).imp id fun ⟨V, W, hV, hW, hC⟩ =>
    let ⟨V', W', hV', hW', hC'⟩ := compressed_transpose_rect hV hW hC
    ⟨V', W', hV', by omega, hC'⟩

end Matrix
