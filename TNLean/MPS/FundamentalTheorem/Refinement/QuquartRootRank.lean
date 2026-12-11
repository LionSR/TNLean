/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Refinement.DimFiveSkewReduction
import TNLean.MPS.FundamentalTheorem.Refinement.LowRankRootRank

/-!
# Dimension-Five Power Bound and Unconditional Ququart (`d ≤ 4`) Theorem 4.1

Combines the row-bordered `Skew_3(ℂ)` reduction (`DimFiveSkewReduction`) with the arbitrary-`D`
low-dimensional word-expansion lift (`LowDimWordExpansion`, `QuarticRootRank`) to prove:

1. **Arbitrary-dimension power lower bound at dimension five**
   (`Matrix.five_le_finrank_pow_of_irreducible`): every irreducible complex matrix subspace
   `S ≤ M_d(ℂ)` (`d ∈ ℕ`) with `5 ≤ finrank ℂ S` satisfies `5 ≤ finrank ℂ (S ^ p)` for every
   `p > 0`.
2. **Arbitrary-`D` faithful channel root-rank bounds for target Choi rank `≤ 4`**:
   `Channel.choiRank_le_pow_of_faithful_pow_target_choiRank_le_four` and
   `Channel.choiRank_le_pow_of_faithful_target_choiRank_le_four`.
3. **Unconditional Theorem 4.1 for all ququart (`d ≤ 4`) MPS tensors across every bond dimension
   `D ∈ ℕ`** (single-block periodic / irreducible-form-II tensors and multi-block unit-weight
   direct sums of periodic or irreducible-form-II blocks).

**Scope restriction (physical dimension / target Choi rank `d ≤ 4` across arbitrary bond
dimension):** Resolves all faithful targets with transfer Choi rank or physical dimension `d ≤ 4`
across every bond dimension `D ∈ ℕ` (single- and multi-block). General singular nonunital roots
with target physical dimension `d ≥ 5` and bond dimension `D ≥ 5` remain open; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.

## Source reference

- `arXiv:1708.00029`, Theorem 4.1, lines 715--818;
  `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open Module (finrank)
open Submodule (finrank_mono mul_mem_mul)
open MPTensor
open scoped Matrix ComplexOrder

/-! ## Section 1: Universal `dim S ≥ 5 ⇒ dim (S ^ p) ≥ 5` for irreducible matrix subspaces -/

namespace Matrix

private lemma exists_le_finrank_eq {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {U T : Submodule ℂ V} (hUT : U ≤ T) {k : ℕ}
    (hU : finrank ℂ U ≤ k) (hk : k ≤ finrank ℂ T) :
    ∃ U' : Submodule ℂ V, U ≤ U' ∧ U' ≤ T ∧ finrank ℂ U' = k := by
  obtain ⟨m, hm⟩ : ∃ m, k - finrank ℂ U = m := ⟨k - finrank ℂ U, rfl⟩
  induction m generalizing U with
  | zero => exact ⟨U, le_rfl, hUT, by omega⟩
  | succ m ih =>
      have hlt : finrank ℂ U < finrank ℂ T := by omega
      obtain ⟨x, hxT, hxU⟩ : ∃ x ∈ T, x ∉ U := by
        by_contra h; push Not at h
        have hEq : U = T := le_antisymm hUT h; rw [hEq] at hlt; exact lt_irrefl _ hlt
      have hx0 : x ≠ 0 := fun h0 => hxU (h0 ▸ U.zero_mem)
      have hInf : U ⊓ ℂ ∙ x = ⊥ := eq_bot_iff.mpr fun y ⟨hyU, hyx⟩ => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyx
        by_cases hc : c = 0; · simp [hc]
        · exfalso; exact hxU (by simpa [hc] using U.smul_mem c⁻¹ hyU)
      have hDim1 : finrank ℂ (U ⊔ ℂ ∙ x : Submodule ℂ V) = finrank ℂ U + 1 := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq U (ℂ ∙ x)
        rw [hInf, finrank_bot, add_zero, finrank_span_singleton hx0] at h; exact h
      obtain ⟨U', hU₁U', hU'T, hU'k⟩ := ih (sup_le hUT (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr hxT))) (by omega) (by omega)
      exact ⟨U', le_sup_left.trans hU₁U', hU'T, hU'k⟩

/-- In the minimal counterexample of `five_le_finrank_pow_of_irreducible`, left multiplication by
`C₀` maps `S` onto a line. -/
private lemma finrank_map_mulLeft_eq_one_of_pow_four {d q : ℕ}
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hS : 5 ≤ finrank ℂ S)
    (hM5 : 5 ≤ finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))
    (hT4 : finrank ℂ (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) = 4)
    {S₁ : Submodule ℂ S} {C₀ : Matrix (Fin d) (Fin d) ℂ} (hC₀ne : C₀ ≠ 0)
    (hS₁M : ∀ X ∈ S₁, ∀ Y ∈ S ^ q, X.val * Y ∈ ℂ ∙ C₀) {X₁ : S} (hX₁S₁ : X₁ ∈ S₁)
    (hX₁ne : X₁ ≠ 0) :
    finrank ℂ (S.map (LinearMap.mulLeft ℂ C₀)) = 1 := by
  let e := Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ
  have hDimT (K : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) :
      finrank ℂ (K.map e.toLinearMap) = finrank ℂ K :=
    (Submodule.equivMapOfInjective e.toLinearMap e.injective K).symm.finrank_eq
  have hge1 : 1 ≤ finrank ℂ (S.map (LinearMap.mulLeft ℂ C₀)) := by
    obtain ⟨Z, hZS, hC₀Z⟩ := mul_pow_ne_zero_of_irreducible hd hIrr 1 hC₀ne
    rw [pow_one] at hZS
    rw [← finrank_span_singleton (K := ℂ) hC₀Z]
    exact finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨Z, hZS, rfl⟩))
  by_contra hne1; have hge2 : 2 ≤ finrank ℂ (S.map (LinearMap.mulLeft ℂ C₀)) := by omega
  have hX₁M : (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)).map
      (LinearMap.mulLeft ℂ X₁.val) = ℂ ∙ C₀ := by
    have hle : (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)).map
        (LinearMap.mulLeft ℂ X₁.val) ≤ ℂ ∙ C₀ := by
      rintro _ ⟨Y, hYM, rfl⟩; exact hS₁M X₁ hX₁S₁ Y hYM
    obtain ⟨Y, hYM, hne⟩ := mul_pow_ne_zero_of_irreducible hd hIrr q
      (show X₁.val ≠ 0 from fun h0 => hX₁ne (Subtype.ext h0))
    have hpos : 1 ≤ finrank ℂ ((S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)).map
        (LinearMap.mulLeft ℂ X₁.val)) := by
      rw [← finrank_span_singleton (K := ℂ) hne]
      exact finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨Y, hYM, rfl⟩))
    exact Submodule.eq_of_le_of_finrank_eq hle
      (by have hle1 := (finrank_mono hle).trans_eq (finrank_span_singleton hC₀ne)
          rw [finrank_span_singleton hC₀ne]; omega)
  let V₁ : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) :=
    S ^ q ⊓ LinearMap.ker (LinearMap.mulLeft ℂ X₁.val)
  have hV₁dim : finrank ℂ V₁ =
      finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) - 1 := by
    have hr := Submodule.finrank_map_add_finrank_inf_ker (LinearMap.mulLeft ℂ X₁.val) (S ^ q)
    rw [hX₁M, finrank_span_singleton hC₀ne] at hr
    change 1 + finrank ℂ V₁ =
      finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) at hr
    omega
  let W₁ : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) :=
    S ^ (q + 1) ⊓ LinearMap.ker (LinearMap.mulLeft ℂ X₁.val)
  have hC₀Sle : S.map (LinearMap.mulLeft ℂ C₀) ≤
      (S ^ (q + 1)).map (LinearMap.mulLeft ℂ X₁.val) := by
    rintro _ ⟨Z, hZS, rfl⟩
    obtain ⟨Y, hYM, hX₁Y⟩ :=
      Submodule.mem_map.mp (hX₁M.symm ▸ Submodule.mem_span_singleton_self C₀)
    change X₁.val * Y = C₀ at hX₁Y
    exact ⟨Y * Z, (pow_succ S q).symm ▸ mul_mem_mul hYM hZS, by
      change X₁.val * (Y * Z) = C₀ * Z; rw [← Matrix.mul_assoc, hX₁Y]⟩
  have hW₁le2 : finrank ℂ W₁ ≤ 2 := by
    have hr :=
      Submodule.finrank_map_add_finrank_inf_ker (LinearMap.mulLeft ℂ X₁.val) (S ^ (q + 1))
    have hle := finrank_mono hC₀Sle; rw [hT4] at hr
    change finrank ℂ ((S ^ (q + 1)).map (LinearMap.mulLeft ℂ X₁.val)) +
      finrank ℂ W₁ = 4 at hr
    omega
  obtain ⟨W₁', hW₁W₁', _, hW₁'dim⟩ :=
    exists_le_finrank_eq (inf_le_left : W₁ ≤ S ^ (q + 1)) hW₁le2 (by rw [hT4]; norm_num)
  exact elim_comp_pred_two_of_pow_four hd hq ((isIrreducible_iff_transpose S).mp hIrr)
    (by rw [hDimT]; exact hS)
    (by rw [pow_map_transpose, hDimT]; exact hM5)
    (by rw [pow_map_transpose, hDimT]; exact hT4)
    (V := V₁.map e.toLinearMap) (W := W₁'.map e.toLinearMap)
    (by rw [pow_map_transpose]; exact Submodule.map_mono inf_le_left)
    (by rw [pow_map_transpose, hDimT, hDimT]; exact hV₁dim) (by rw [hDimT]; exact hW₁'dim)
    (by rintro _ ⟨Z, hZS, rfl⟩ _ ⟨Y, ⟨hYM, hX₁Y⟩, rfl⟩
        refine ⟨Y * Z, hW₁W₁' ⟨(pow_succ S q).symm ▸ mul_mem_mul hYM hZS,
            LinearMap.mem_ker.mpr ?_⟩, by simp [e, Matrix.transpose_mul]⟩
        change X₁.val * (Y * Z) = 0; rw [← Matrix.mul_assoc, show X₁.val * Y = 0 from hX₁Y,
          Matrix.zero_mul])

/-- **Arbitrary-dimension power lower bound at dimension five.** Every irreducible complex matrix
subspace `S ≤ M_d(ℂ)` (`d ∈ ℕ`) with `5 ≤ finrank ℂ S` satisfies `5 ≤ finrank ℂ (S ^ p)` for
every `p > 0`. Proved via `Matrix.rank_le_three_four_by_ge_five_classification` applied to left
and right multiplication at the minimal counterexample. Source context: arXiv:1708.00029,
Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem five_le_finrank_pow_of_irreducible {d : ℕ}
    (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hS : 5 ≤ finrank ℂ S) {p : ℕ} (hp : 0 < p) :
    5 ≤ finrank ℂ (S ^ p : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) := by
  have hd : 2 ≤ d := by
    by_contra hlt; push Not at hlt
    have hle : finrank ℂ S ≤ d * d := by
      simpa [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self] using
        Submodule.finrank_le S
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> omega
  by_contra hlt; push Not at hlt
  have hex : ∃ n : ℕ, 0 < n ∧
      finrank ℂ (S ^ n : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) < 5 := ⟨p, hp, hlt⟩
  classical
  let p₀ := Nat.find hex
  have hp₀ :
      0 < p₀ ∧ finrank ℂ (S ^ p₀ : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) < 5 :=
    Nat.find_spec hex
  have hp₀2 : 2 ≤ p₀ := by
    by_contra hlt2; have h5 := hp₀.2; rw [show p₀ = 1 by omega, pow_one] at h5; omega
  let q : ℕ := p₀ - 1
  have hq : 1 ≤ q := by omega
  have hM5 : 5 ≤ finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) := by
    by_contra hltq; push Not at hltq
    exact Nat.find_min hex (show q < p₀ by omega) ⟨by omega, hltq⟩
  have hT4 : finrank ℂ (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) = 4 := by
    have hge := four_le_finrank_pow_of_irreducible S hIrr (by omega) (p := q + 1) (Nat.succ_pos q)
    have hlt' : finrank ℂ (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) < 5 := by
      rw [show q + 1 = p₀ by omega]; exact hp₀.2
    omega
  obtain ⟨S₁, C₀, hS₁dim, hC₀ne, hS₁M⟩ :=
    exists_rank_one_left_subspace_of_pow_four hd hq hIrr hS hM5 hT4
  obtain ⟨X₁, hX₁S₁, hX₁ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := S₁)
    fun hbot => by rw [hbot, finrank_bot] at hS₁dim; omega
  have hC₀Sdim := finrank_map_mulLeft_eq_one_of_pow_four hd hq hIrr hS hM5 hT4 hC₀ne hS₁M
    hX₁S₁ hX₁ne
  obtain ⟨D₀, hD₀mem, hD₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := S.map (LinearMap.mulLeft ℂ C₀))
    fun hbot => by rw [hbot, finrank_bot] at hC₀Sdim; omega
  have hC₀Seq : ℂ ∙ D₀ = S.map (LinearMap.mulLeft ℂ C₀) :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hD₀mem))
      (by rw [finrank_span_singleton hD₀ne, hC₀Sdim])
  obtain ⟨X₂, hX₂S₁, hX₂span⟩ : ∃ X₂ ∈ S₁, X₂ ∉ ℂ ∙ X₁ := by
    by_contra hn; push Not at hn
    have h1 := (finrank_mono (hn : S₁ ≤ ℂ ∙ X₁)).trans_eq (finrank_span_singleton hX₁ne)
    omega
  have hX₁₂Ind (α β : ℂ) (h0 : α • X₁.val + β • X₂.val = 0) : α = 0 ∧ β = 0 := by
    by_cases hβ : β = 0
    · rw [hβ, zero_smul, add_zero] at h0
      exact ⟨(smul_eq_zero.mp h0).resolve_right (fun h1 => hX₁ne (Subtype.ext h1)), hβ⟩
    · exfalso
      refine hX₂span (Submodule.mem_span_singleton.mpr ⟨-(β⁻¹ * α), Subtype.ext ?_⟩)
      change -(β⁻¹ * α) • X₁.val = X₂.val
      have h1 := congrArg (β⁻¹ • ·) h0
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hβ, one_smul, smul_zero] at h1
      rw [neg_smul, neg_eq_iff_add_eq_zero]; exact h1
  obtain ⟨i₀, j₀, hD₀ij⟩ : ∃ i₀ j₀ : Fin d, D₀ i₀ j₀ ≠ 0 :=
    by_contra fun hn => hD₀ne (Matrix.ext (by push Not at hn; exact hn))
  let ηD : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ :=
    ⟨⟨fun Z => Z i₀ j₀ / D₀ i₀ j₀, fun _ _ => by simp [add_div]⟩,
      fun _ _ => by simp [mul_div_assoc]⟩
  have hηD : ηD D₀ = 1 := by simp [ηD, div_self hD₀ij]
  have hS₁T (X : S) (hXS₁ : X ∈ S₁) :
      S ^ (q + 1) ≤ (ℂ ∙ D₀).comap (LinearMap.mulLeft ℂ X.val) :=
    (pow_succ S q).symm ▸ Submodule.mul_le.mpr fun Y hYM Z hZS => by
      change X.val * (Y * Z) ∈ ℂ ∙ D₀
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hS₁M X hXS₁ Y hYM)
      have hMem : C₀ * Z ∈ ℂ ∙ D₀ := by rw [hC₀Seq]; exact ⟨Z, hZS, rfl⟩
      obtain ⟨d', hd'⟩ := Submodule.mem_span_singleton.mp hMem
      exact Submodule.mem_span_singleton.mpr ⟨c * d', by
        rw [mul_smul, hd', ← Matrix.smul_mul, hc, Matrix.mul_assoc]⟩
  let ψ : (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) →ₗ[ℂ] (Fin 2 → ℂ) :=
    ⟨⟨fun t => ![ηD (X₁.val * t.val), ηD (X₂.val * t.val)],
      fun _ _ => funext fun i => by fin_cases i <;> simp [Matrix.mul_add]⟩,
      fun _ _ => funext fun i => by fin_cases i <;> simp⟩
  have hψTop : LinearMap.range ψ = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφne, hφker⟩ :=
      (LinearMap.range ψ).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    let α := φ ![(1 : ℂ), 0]; let β := φ ![(0 : ℂ), 1]
    have hφeq (w : Fin 2 → ℂ) : φ w = α * w 0 + β * w 1 := by
      have hw : w = w 0 • ![(1 : ℂ), 0] + w 1 • ![(0 : ℂ), 1] := funext fun i => by
        fin_cases i <;> simp
      conv_lhs => rw [hw]
      rw [map_add, map_smul, map_smul]; simp [α, β, mul_comm]
    have hZeroT (t : (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) :
        (α • X₁.val + β • X₂.val) * t.val = 0 := by
      obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp (hS₁T X₁ hX₁S₁ t.property)
      obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp (hS₁T X₂ hX₂S₁ t.property)
      change c₁ • D₀ = X₁.val * t.val at hc₁; change c₂ • D₀ = X₂.val * t.val at hc₂
      have h0 : φ (ψ t) = 0 := LinearMap.mem_ker.mp (hφker ⟨t, rfl⟩)
      rw [hφeq] at h0
      have e1 : ηD (X₁.val * t.val) = c₁ := by rw [← hc₁, map_smul, hηD, smul_eq_mul, mul_one]
      have e2 : ηD (X₂.val * t.val) = c₂ := by rw [← hc₂, map_smul, hηD, smul_eq_mul, mul_one]
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        e1, e2] at h0
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, ← hc₁, ← hc₂,
        smul_smul, smul_smul, ← add_smul, h0, zero_smul]
    have hcomb0 : α • X₁.val + β • X₂.val = 0 := by_contra fun hne' => by
      obtain ⟨t, htT, htne⟩ := mul_pow_ne_zero_of_irreducible hd hIrr (q + 1) hne'
      exact htne (hZeroT ⟨t, htT⟩)
    obtain ⟨hα0, hβ0⟩ := hX₁₂Ind α β hcomb0
    exact hφne (LinearMap.ext fun w => by simp [hφeq, hα0, hβ0])
  have hKerψ : finrank ℂ (LinearMap.ker ψ) = 2 := by
    have hr := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hψTop, finrank_top, Module.finrank_fin_fun, hT4] at hr; omega
  let mulC₀ : S →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    ⟨⟨fun Z => C₀ * Z.val, fun _ _ => Matrix.mul_add _ _ _⟩,
      fun _ _ => Matrix.mul_smul _ _ _⟩
  let S₀ : Submodule ℂ S := LinearMap.ker mulC₀
  have hS₀dim : finrank ℂ S - 1 ≤ finrank ℂ S₀ := by
    have hr := LinearMap.finrank_range_add_finrank_ker mulC₀
    have hle : finrank ℂ (LinearMap.range mulC₀) ≤ 1 := by
      have hsub : LinearMap.range mulC₀ ≤ S.map (LinearMap.mulLeft ℂ C₀) := by
        rintro _ ⟨Z, rfl⟩; exact ⟨Z.val, Z.property, rfl⟩
      exact (finrank_mono hsub).trans_eq hC₀Sdim
    change finrank ℂ (LinearMap.range mulC₀) + finrank ℂ S₀ = finrank ℂ S at hr; omega
  let MS₀ : Submodule ℂ (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) :=
    (S ^ q * S₀.map S.subtype).comap (S ^ (q + 1)).subtype
  have hMS₀le2 : finrank ℂ MS₀ ≤ 2 :=
    (finrank_mono (show MS₀ ≤ LinearMap.ker ψ from fun t ht =>
      LinearMap.mem_ker.mpr <| by
        have hZero (X : S) (hX : X ∈ S₁) : X.val * t.val = 0 := by
          have hSub : S ^ q * S₀.map S.subtype ≤ LinearMap.ker (LinearMap.mulLeft ℂ X.val) :=
            Submodule.mul_le.mpr fun Y hYM Z' hZ' => LinearMap.mem_ker.mpr <| by
              obtain ⟨Z, hZS₀, rfl⟩ := Submodule.mem_map.mp hZ'
              obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hS₁M X hX Y hYM)
              have hC₀Z : C₀ * Z.val = 0 := LinearMap.mem_ker.mp hZS₀
              change X.val * (Y * Z.val) = 0
              rw [← Matrix.mul_assoc, ← hc, Matrix.smul_mul, hC₀Z, smul_zero]
          exact LinearMap.mem_ker.mp (hSub ht)
        ext i; fin_cases i <;> simp [ψ, hZero X₁ hX₁S₁, hZero X₂ hX₂S₁])).trans_eq hKerψ
  obtain ⟨projR, π, hProjRTop, hCols⟩ :=
    exists_skew_three_col_proj_of_pow_four hd hq hIrr hS hM5 hT4
  let H : Submodule ℂ (Fin 3 → ℂ) := S₀.map projR
  have hH2 : 2 ≤ finrank ℂ H := by
    have hr1 := Submodule.finrank_map_add_finrank_inf_ker projR S₀
    have hr2 := LinearMap.finrank_range_add_finrank_ker projR
    rw [hProjRTop, finrank_top, Module.finrank_fin_fun] at hr2
    have hinf : finrank ℂ (S₀ ⊓ LinearMap.ker projR : Submodule ℂ S) ≤
        finrank ℂ (LinearMap.ker projR) := finrank_mono inf_le_right
    change finrank ℂ H +
      finrank ℂ (S₀ ⊓ LinearMap.ker projR : Submodule ℂ S) = finrank ℂ S₀ at hr1
    omega
  have hSpanLe : Submodule.span ℂ {w : Fin 3 → ℂ | ∃ x ∈ H,
      w = ![x 1, -x 0, 0] ∨ w = ![x 2, 0, x 0] ∨ w = ![0, x 2, x 1]} ≤ MS₀.map π := by
    rw [Submodule.span_le]; rintro w ⟨x, ⟨Z, hZS₀, rfl⟩, hw⟩
    obtain ⟨⟨Y0, hY0, h0⟩, ⟨Y1, hY1, h1⟩, ⟨Y2, hY2, h2⟩⟩ := hCols Z
    rcases hw with rfl | rfl | rfl
    · exact ⟨⟨Y0 * Z.val, (pow_succ S q).symm ▸ mul_mem_mul hY0 Z.property⟩,
        mul_mem_mul hY0 ⟨Z, hZS₀, rfl⟩, h0⟩
    · exact ⟨⟨Y1 * Z.val, (pow_succ S q).symm ▸ mul_mem_mul hY1 Z.property⟩,
        mul_mem_mul hY1 ⟨Z, hZS₀, rfl⟩, h1⟩
    · exact ⟨⟨Y2 * Z.val, (pow_succ S q).symm ▸ mul_mem_mul hY2 Z.property⟩,
        mul_mem_mul hY2 ⟨Z, hZS₀, rfl⟩, h2⟩
  rw [skew_three_colSpan_eq_top_of_finrank_ge_two H hH2] at hSpanLe
  have h3le : 3 ≤ finrank ℂ (MS₀.map π) := by
    simpa [finrank_top, Module.finrank_fin_fun] using finrank_mono hSpanLe
  have hle2 := (Submodule.finrank_map_le π MS₀).trans hMS₀le2; omega

end Matrix

/-! ## Section 2: Arbitrary-`D` channel root-rank bounds for target Choi rank `≤ 4` -/

namespace Channel

private theorem isIrreducible_wordSpan_one_ququart {ι : Type*} {D : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (hIrr : Kraus.IsIrreducibleFamily K) :
    ∀ W : Submodule ℂ (Fin D → ℂ),
      (∀ M ∈ Kraus.wordSpan K 1, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤ :=
  fun W hW =>
    Kraus.isIrreducibleAction_of_isIrreducibleFamily K hIrr W fun i v hv =>
      hW (K i) (by rw [Kraus.wordSpan_one]; exact Submodule.subset_span ⟨i, rfl⟩) v hv

private def conjVLMQuquart {D d : ℕ} (V : Matrix (Fin D) (Fin d) ℂ) :
    Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  ⟨⟨fun X => Vᴴ * X * V, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩,
    fun _ _ => by simp⟩

private theorem block_wordSpan_pow_le_map_ququart {ι : Type*} {D d : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (B : MPTensor ι (Fin d))
    (V : Matrix (Fin D) (Fin d) ℂ) (hiso : Vᴴ * V = 1) (hint : ∀ i, K i * V = V * B i) :
    ∀ n : ℕ, (Kraus.wordSpan B 1) ^ n ≤
      ((Kraus.wordSpan K 1) ^ n).map (conjVLMQuquart V) := by
  have hInter : ∀ n : ℕ, (Kraus.wordSpan B 1) ^ n ≤
      ⟨⟨⟨{Y | ∃ X ∈ (Kraus.wordSpan K 1) ^ n, X * V = V * Y},
        fun ⟨X₁, hX₁, h1⟩ ⟨X₂, hX₂, h2⟩ =>
          ⟨X₁ + X₂, ((Kraus.wordSpan K 1) ^ n).add_mem hX₁ hX₂,
            by rw [Matrix.add_mul, Matrix.mul_add, h1, h2]⟩⟩,
        ⟨0, ((Kraus.wordSpan K 1) ^ n).zero_mem, by simp⟩⟩,
        fun c _ ⟨X, hX, h1⟩ => ⟨c • X, ((Kraus.wordSpan K 1) ^ n).smul_mem c hX,
          by rw [Matrix.smul_mul, Matrix.mul_smul, h1]⟩⟩ := by
    intro n; induction n with
    | zero =>
        rw [pow_zero, Submodule.one_eq_span, Submodule.span_le]
        rintro _ rfl
        exact ⟨1, by rw [pow_zero, Submodule.one_eq_span]; exact Submodule.subset_span rfl,
          by simp⟩
    | succ n ih =>
        rw [pow_succ]
        refine Submodule.mul_le.mpr fun Y₁ hY₁ Y₂ hY₂ => ?_
        obtain ⟨X₁, hX₁, h1⟩ := ih hY₁
        have hOne : Kraus.wordSpan B 1 ≤
            ⟨⟨⟨{Y | ∃ X ∈ Kraus.wordSpan K 1, X * V = V * Y},
              fun ⟨A₁, hA₁, h1'⟩ ⟨A₂, hA₂, h2'⟩ =>
                ⟨A₁ + A₂, (Kraus.wordSpan K 1).add_mem hA₁ hA₂,
                  by rw [Matrix.add_mul, Matrix.mul_add, h1', h2']⟩⟩,
              ⟨0, (Kraus.wordSpan K 1).zero_mem, by simp⟩⟩,
              fun c _ ⟨A, hA, h1'⟩ => ⟨c • A, (Kraus.wordSpan K 1).smul_mem c hA,
                by rw [Matrix.smul_mul, Matrix.mul_smul, h1']⟩⟩ := by
          rw [Kraus.wordSpan_one, Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact ⟨K i, by rw [Kraus.wordSpan_one]; exact Submodule.subset_span ⟨i, rfl⟩,
            hint i⟩
        obtain ⟨X₂, hX₂, h2⟩ := hOne hY₂
        exact ⟨X₁ * X₂, by rw [pow_succ]; exact mul_mem_mul hX₁ hX₂, by
          rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]⟩
  intro n Y hY
  obtain ⟨X, hX, hXV⟩ := hInter n hY
  exact ⟨X, hX, by
    change Vᴴ * X * V = Y
    rw [Matrix.mul_assoc, hXV, ← Matrix.mul_assoc, hiso, Matrix.one_mul]⟩

/-- **Arbitrary-`D` faithful-power channel root-rank bound for target Choi rank `≤ 4`.**
Every channel `F` on `M_D(ℂ)` (`D ∈ ℕ`) whose `p`-th power (`p > 0`) fixes a positive-definite
matrix and satisfies `choiRank (F ^ p) ≤ 4` obeys `choiRank F ≤ choiRank (F ^ p)`.
Source context: arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_pow_target_choiRank_le_four {D p : ℕ}
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hF : IsChannel F) (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : (F ^ p) ρ = ρ)
    (hTarget : choiRank (F ^ p) ≤ 4) : choiRank F ≤ choiRank (F ^ p) := by
  obtain ⟨K, hK⟩ := Channel.hasKrausCard_choiRank_of_cp hF.cp
  have hMap : Kraus.transferMap K = F := LinearMap.ext fun X => (hK X).symm
  have hTP : IsLeftCanonical K := kraus_sum_conjTranspose_mul_of_tp K F hK hF.tp
  obtain ⟨r, dim, blocks, V, _, _, _, hirr, _, hiso, hsum, horth, hint, _, _, _, _⟩ :=
    MPSTensor.exists_unitary_irreducible_blockDecomp_of_leftCanonical_of_pow_posDef_fixedPoint
      K hTP hp hρ (by rwa [hMap])
  have hPowFin :
      finrank ℂ ((Kraus.wordSpan K 1) ^ p : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)) ≤ 4 := by
    rw [← Kraus.wordSpan_eq_pow_one K p, ← Kraus.wordSpan_block_one,
      ← choiRank_mapLM_eq_finrank_wordSpan_one]
    change choiRank (Kraus.transferMap (Kraus.block K p)) ≤ 4
    rw [Kraus.transferMap_block, hMap]
    exact hTarget
  have hWE (k : Fin r) : Matrix.HasWordExpansion (Kraus.wordSpan (blocks k) 1) := by
    have hIrrk := isIrreducible_wordSpan_one_ququart (blocks k) (hirr k)
    have hBlkPowLe4 : finrank ℂ ((Kraus.wordSpan (blocks k) 1) ^ p :
        Submodule ℂ (Matrix (Fin (dim k)) (Fin (dim k)) ℂ)) ≤ 4 :=
      (finrank_mono (block_wordSpan_pow_le_map_ququart K (blocks k) (V k) (hiso k) (hint k)
        p)).trans ((Submodule.finrank_map_le _ _).trans hPowFin)
    have hBlkLe4 : finrank ℂ (Kraus.wordSpan (blocks k) 1) ≤ 4 := by
      by_contra hgt; push Not at hgt
      have hge5 := Matrix.five_le_finrank_pow_of_irreducible _ hIrrk (by omega) hp
      omega
    exact Matrix.hasWordExpansion_of_irreducible_finrank_le_four _ hIrrk hBlkLe4
  rw [← hMap]
  exact choiRank_le_pow_of_blockDecomp_hasWordExpansion K blocks V hWE hiso hsum horth hint hp

/-- **Arbitrary-`D` faithful channel root-rank bound for target Choi rank `≤ 4`.**
Every faithful channel `F` on `M_D(ℂ)` (`D ∈ ℕ`) with `choiRank (F ^ p) ≤ 4` (`p > 0`)
satisfies `choiRank F ≤ choiRank (F ^ p)`. Source context: arXiv:1708.00029, Theorem 4.1,
lines 812--818; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_target_choiRank_le_four {D p : ℕ}
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hF : IsChannel F) (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : F ρ = ρ)
    (hTarget : choiRank (F ^ p) ≤ 4) : choiRank F ≤ choiRank (F ^ p) :=
  choiRank_le_pow_of_faithful_pow_target_choiRank_le_four hF hp hρ
    (fixedPoint_pow_of_fixedPoint hFix p) hTarget

end Channel

/-! ## Section 3: Unconditional ququart (`d ≤ 4`) Theorem 4.1 across all bond dimensions -/

namespace MPSTensor

/-- **Unconditional Theorem 4.1 converse for faithful tensors with transfer Choi rank `≤ 4`
(arbitrary `D`).** Channel `p`-divisibility implies `p`-refinability for every faithful tensor
`B : MPSTensor d D` whose transfer map has Choi rank at most `4`. Source context:
arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_isPDivisibleChannel_of_faithful_of_choiRank_le_four
    {d D p : ℕ} (B : MPSTensor d D) (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : Kraus.transferMap B ρ = ρ)
    (hChoi : Channel.choiRank (Kraus.transferMap B) ≤ 4)
    (hDiv : IsPDivisibleChannel (Kraus.transferMap B) p) : IsPRefinable B p := by
  obtain ⟨F, hF, hpow⟩ := hDiv
  exact isPRefinable_of_cp_root_choiRank_le_transferMap B hp hF.cp hpow
    (hpow ▸ Channel.choiRank_le_pow_of_faithful_pow_target_choiRank_le_four hF hp hρ
      (hpow ▸ hFix) (hpow ▸ hChoi))

/-- **Unconditional Theorem 4.1 converse for all faithful ququart (`d ≤ 4`) tensors across
arbitrary bond dimension `D`.** Source context: arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_isPDivisibleChannel_of_faithful_of_physDim_le_four
    {d D p : ℕ} (hd : d ≤ 4) (B : MPSTensor d D) (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : Kraus.transferMap B ρ = ρ)
    (hDiv : IsPDivisibleChannel (Kraus.transferMap B) p) : IsPRefinable B p :=
  isPRefinable_of_isPDivisibleChannel_of_faithful_of_choiRank_le_four B hp hρ hFix
    ((Channel.choiRank_le_of_hasKrausCard ⟨B, fun _ => by simp⟩).trans hd) hDiv

/-- **Unconditional Theorem 4.1 equivalence for single-block periodic ququart (`d ≤ 4`) tensors
across all bond dimensions `D ∈ ℕ`.** Source context: arXiv:1708.00029, Theorem 4.1,
lines 715--818; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_of_isPeriodic_of_physDim_le_four
    {d D m p : ℕ} (hd : d ≤ 4) (B : MPSTensor d D) (hPer : IsPeriodic m B) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.transferMap B) p ↔ IsPRefinable B p := by
  refine ⟨fun hDiv => ?_, isPDivisibleChannel_of_isPRefinable_of_isPeriodic B hPer hp⟩
  obtain ⟨ρ, hρ, hFix⟩ := exists_posDef_fixedPoint_of_isPeriodic B hPer
  exact isPRefinable_of_isPDivisibleChannel_of_faithful_of_physDim_le_four hd B hp hρ hFix hDiv

/-- **Unconditional Theorem 4.1 equivalence for single-block irreducible-form-II ququart (`d ≤ 4`)
tensors across all bond dimensions `D ∈ ℕ`.** Source context: arXiv:1708.00029, Theorem 4.1,
lines 715--818; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_of_isIrreducibleFormIIBlock_of_physDim_le_four
    {d D p : ℕ} (hd : d ≤ 4) (B : MPSTensor d D) (hB : IsIrreducibleFormIIBlock B)
    (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.transferMap B) p ↔ IsPRefinable B p :=
  let ⟨_, hPer⟩ := hB.exists_isPeriodic
  isPDivisibleChannel_iff_isPRefinable_of_isPeriodic_of_physDim_le_four hd B hPer hp

/-- **Unconditional multi-block Theorem 4.1 equivalence for all unit-weight periodic ququart
(`d ≤ 4`) block sums across arbitrary bond dimensions.** Source context: arXiv:1708.00029,
Theorem 4.1, lines 715--818; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_physDim_le_four
    {d r p : ℕ} {dim : Fin r → ℕ} (hd : d ≤ 4)
    (B : (k : Fin r) → MPSTensor d (dim k)) (μ : Fin r → ℂ) (hμ : ∀ k, ‖μ k‖ = 1)
    (period : Fin r → ℕ) (hPer : ∀ k, IsPeriodic (period k) (B k)) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.transferMap (toTensorFromBlocks μ B)) p ↔
      IsPRefinable (toTensorFromBlocks μ B) p := by
  refine ⟨fun hDiv => ?_,
    isPDivisibleChannel_of_isPRefinable_toTensorFromBlocks B μ hμ period hPer hp⟩
  obtain ⟨ρ, hρ, hFix⟩ :=
    exists_posDef_fixedPoint_toTensorFromBlocks_of_isPeriodic B μ hμ period hPer
  exact isPRefinable_of_isPDivisibleChannel_of_faithful_of_physDim_le_four hd _ hp hρ hFix hDiv

set_option linter.style.longLine false in
/-- **Unconditional multi-block Theorem 4.1 equivalence for all unit-weight irreducible-form-II
ququart (`d ≤ 4`) block sums across arbitrary bond dimensions.** Source context: arXiv:1708.00029,
Theorem 4.1, lines 715--818; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem
    isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_isIrreducibleFormIIBlock_of_physDim_le_four
    {d r p : ℕ} {dim : Fin r → ℕ} (hd : d ≤ 4)
    (B : (k : Fin r) → MPSTensor d (dim k)) (μ : Fin r → ℂ) (hμ : ∀ k, ‖μ k‖ = 1)
    (hFormII : ∀ k, IsIrreducibleFormIIBlock (B k)) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.transferMap (toTensorFromBlocks μ B)) p ↔
      IsPRefinable (toTensorFromBlocks μ B) p := by
  classical
  choose period hPer using fun k => (hFormII k).exists_isPeriodic
  exact isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_physDim_le_four hd B μ hμ
    period hPer hp

end MPSTensor
