/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoCompressedStepTwo
import TNLean.MPS.FundamentalTheorem.Refinement.LowDimWordExpansion

/-!
# Dimension-1 `â` normalization, step-3 expansion, and triple-product block algebra

Establishes the shear normalization, step-3 expansion (`dim K ≤ dim (wordExpand S K 3)`), and
left row-reduction triple-product formulas for `(m, 1)`-compressed subspaces `S ≤ M_{m+2}(ℂ)`
(`m ≥ 3`) in `CodimTwoStd` form with `dim â(S) = 1`. Source context:
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818.

1. `Matrix.finrank_add_le_of_dotProduct_zero`: bilinear dot-product orthogonality dimension bound
   `dim U + dim V ≤ m` on `ℂᵐ`.
2. `Matrix.finrank_map_le_inf_ker_add_one` and `Matrix.finrank_le_inf_ker_add_one`: codimension-1
   kernel intersection bounds.
3. `Matrix.exists_conj_dim_ahat_one_std`: shears `dim â(S) = 1` to `a ≡ 0`, `b(S) = ℂᵐ`, and
   `∃ A₀ ∈ S', f(A₀) = 1 ∧ c(A₀) = 0`.
4. `Matrix.finrank_le_wordExpand_three_of_codimTwoStd_a_zero`: step-3 expansion for `a ≡ 0`
   (`m ≥ 3`).
5. `Matrix.c2DimOneLeftOp` and `Matrix.c2DimOneLeftOp_mul_three`: lower-triangular row operation
   killing `d(A_i), g(A_i)` and exact block entries of `L * (M₁ * M₂ * M₃)`.

**Scope restriction (dimension-1 `â` step-3 expansion):** Supplies the normalization, step-3
expansion, and triple-product block identities for `dim â(S) = 1` (`m ≥ 3`); see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open Module (finrank)
open Submodule (mem_map mem_map_of_mem mul_mem_mul)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators

namespace Matrix

/-- Orthogonal subspaces under the bilinear dot product on `ℂᵐ` have total dimension `≤ m`. -/
lemma finrank_add_le_of_dotProduct_zero {m : ℕ}
    {U V : Submodule ℂ (Fin m → ℂ)} (hOrth : ∀ u ∈ U, ∀ v ∈ V, u ⬝ᵥ v = 0) :
    finrank ℂ U + finrank ℂ V ≤ m := by
  let bU := Module.finBasis ℂ U
  let f : Fin (finrank ℂ U) → (Fin m → ℂ) := fun i j => star (bU i : Fin m → ℂ) j
  have hLI : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' : ∑ l : Fin (finrank ℂ U), star (c l) • (bU l : Fin m → ℂ) = 0 := funext fun j => by
      have hj := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, f] at hj ⊢
      have := congrArg star hj
      simpa [map_sum, map_mul] using this
    have h0 := (Fintype.linearIndependent_iff.mp bU.linearIndependent) (fun l => star (c l))
      (Subtype.ext (by simpa [Submodule.coe_sum, Submodule.coe_smul] using hc')) i
    exact star_eq_zero.mp h0
  let Ustar : Submodule ℂ (Fin m → ℂ) := Submodule.span ℂ (Set.range f)
  have hUstarDim : finrank ℂ Ustar = finrank ℂ U := by
    rw [finrank_span_eq_card hLI, Fintype.card_fin]
  have hDisj : Disjoint Ustar V := by
    rw [Submodule.disjoint_def]
    intro v hvU hvV
    rw [Submodule.mem_span_range_iff_exists_fun] at hvU
    obtain ⟨c, rfl⟩ := hvU
    have hStarU : (fun j => star ((∑ l, c l • f l) j)) ∈ U := by
      have hEq : (fun j => star ((∑ l, c l • f l) j)) =
          ∑ l, star (c l) • (bU l : Fin m → ℂ) := funext fun j => by
        simp [f]
      rw [hEq]; exact Submodule.sum_mem U fun l _ => U.smul_mem _ (bU l).2
    have h0 := hOrth _ hStarU _ hvV
    ext j
    have hSum : ∑ l : Fin m, Complex.normSq ((∑ k, c k • f k) l) = 0 := by
      have hr := congrArg Complex.re h0
      simp only [dotProduct, Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, neg_mul, sub_neg_eq_add, Complex.zero_re] at hr
      simpa only [Complex.normSq_apply] using hr
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun l _ => Complex.normSq_nonneg _)).mp
        hSum j (Finset.mem_univ j))
  have hSup := Submodule.finrank_sup_add_finrank_inf_eq Ustar V
  rw [hDisj.eq_bot, finrank_bot, add_zero, hUstarDim] at hSup
  calc finrank ℂ U + finrank ℂ V = finrank ℂ (Ustar ⊔ V : Submodule ℂ _) := hSup.symm
    _ ≤ finrank ℂ (Fin m → ℂ) := Submodule.finrank_le _
    _ = m := Module.finrank_fin_fun ℂ

/-- Intersecting `S` with the kernel of a scalar linear functional drops `dim (S.map L)` by at
most `1`. -/
lemma finrank_map_le_inf_ker_add_one {M N : Type*}
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
    (S : Submodule ℂ M) (L : M →ₗ[ℂ] N) (φ : M →ₗ[ℂ] ℂ) :
    finrank ℂ (S.map L) ≤ finrank ℂ ((S ⊓ ker φ).map L) + 1 := by
  have h1 := Submodule.finrank_map_add_finrank_inf_ker φ S
  have hφ : finrank ℂ (S.map φ) ≤ 1 := by
    calc finrank ℂ (S.map φ) ≤ finrank ℂ ℂ := Submodule.finrank_le _
      _ = 1 := Module.finrank_self ℂ
  have h2 := Submodule.finrank_map_add_finrank_inf_ker L S
  have h3 := Submodule.finrank_map_add_finrank_inf_ker L (S ⊓ ker φ)
  have hKerLe : finrank ℂ (S ⊓ ker φ ⊓ ker L : Submodule ℂ _) ≤
      finrank ℂ (S ⊓ ker L : Submodule ℂ _) :=
    Submodule.finrank_mono (inf_le_inf_right _ inf_le_left)
  omega

/-- Intersecting `S` with the kernel of a scalar linear functional drops `dim S` by at most `1`. -/
lemma finrank_le_inf_ker_add_one {M : Type*}
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (S : Submodule ℂ M) (φ : M →ₗ[ℂ] ℂ) :
    finrank ℂ S ≤ finrank ℂ (S ⊓ ker φ : Submodule ℂ _) + 1 := by
  have h := finrank_map_le_inf_ker_add_one S LinearMap.id φ
  rw [Submodule.map_id, Submodule.map_id] at h; exact h

/-- If every `M ∈ S` with `a(M) = 0` satisfies `CodimTwoStd S`, then `b(S) = ℂᵐ`. -/
private lemma c2b_surj_of_a_zero {m : ℕ}
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (hStd : CodimTwoStd S) (ha0 : ∀ M ∈ S, c2aLM m M = 0) :
    ∀ y : Fin m → ℂ, ∃ M ∈ S, c2bLM m M = y := by
  have hTop : S.map (c2bLM m) = ⊤ := by
    by_contra hne
    obtain ⟨C, hCompl⟩ := Submodule.exists_isCompl (S.map (c2bLM m))
    have hCne : C ≠ ⊥ := fun h => hne (by rw [← top_le_iff, ← hCompl.sup_eq_top, h, sup_bot_eq])
    obtain ⟨v₀, hv₀C, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hCne
    let e := Submodule.prodEquivOfIsCompl (S.map (c2bLM m)) C hCompl
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, v₀ i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hv₀ne (funext h)
    let φ : (Fin m → ℂ) →ₗ[ℂ] ℂ :=
      LinearMap.proj i₀ ∘ₗ C.subtype ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ e.symm.toLinearMap
    have hφZero (x : Fin m → ℂ) (hx : x ∈ S.map (c2bLM m)) : φ x = 0 := by
      have heq : e.symm x = (⟨x, hx⟩, 0) := by
        apply e.injective; rw [e.apply_symm_apply]
        change x = x + (0 : Fin m → ℂ); exact (add_zero x).symm
      simp [φ, heq]
    have hφv0 : φ v₀ = v₀ i₀ := by
      have heq : e.symm v₀ = (0, ⟨v₀, hv₀C⟩) := by
        apply e.injective; rw [e.apply_symm_apply]
        change v₀ = (0 : Fin m → ℂ) + v₀; exact (zero_add v₀).symm
      simp [φ, heq]
    let w : Fin m → ℂ := fun i => φ (Pi.single i 1)
    have hwDot (x : Fin m → ℂ) : w ⬝ᵥ x = φ x := by
      have hx : x = ∑ i : Fin m, x i • (Pi.single i (1 : ℂ) : Fin m → ℂ) := by
        ext j; simp [Pi.single_apply]
      conv_rhs => rw [hx, map_sum]
      simp [w, dotProduct, mul_comm]
    have hw0 : w = 0 := hStd.ab_no_ann w fun M hMS =>
      ⟨by rw [ha0 M hMS, dotProduct_zero], by rw [hwDot, hφZero _ (mem_map_of_mem hMS)]⟩
    exact hi₀ (by rw [← hφv0, ← hwDot, hw0, zero_dotProduct])
  intro y
  have hy : y ∈ S.map (c2bLM m) := hTop.symm ▸ Submodule.mem_top
  exact mem_map.mp hy

/-- Normalization for `dim â(S) = 1`: a shear conjugation sends `S` to `S'` satisfying
`CodimTwoStd S'`, `a ≡ 0`, `b(S') = ℂᵐ`, and `∃ A₀ ∈ S', f(A₀) = 1 ∧ c(A₀) = 0`. -/
theorem exists_conj_dim_ahat_one_std {m : ℕ}
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (hStd : CodimTwoStd S) (hDim1 : finrank ℂ (S.map (c2ahatLM m)) = 1) :
    ∃ u : Fin (m + 1) → ℂ,
      let h1 := c2ShearMat_mul_neg u
      let h2 := mul_eq_one_comm.mp h1
      let S' := S.map (conjByMat (c2ShearMat u) (c2ShearMat (-u)) h1 h2).toAlgHom.toLinearMap
      CodimTwoStd S' ∧ (∀ M ∈ S', c2aLM m M = 0) ∧
      (∀ y : Fin m → ℂ, ∃ M ∈ S', c2bLM m M = y) ∧
      ∃ A₀ ∈ S', c2fLM m A₀ = 1 ∧ c2cLM m A₀ = 0 := by
  obtain ⟨Mf, hMfS, hMf1⟩ := hStd.f_ne_zero
  have hAhatProp (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hM : M ∈ S) :
      c2aLM m M = c2fLM m M • c2aLM m Mf := by
    have hMfNe : c2ahatLM m Mf ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by
      have h := congrFun h0 ⟨m, by omega⟩
      rw [c2ahatLM_apply_last] at h
      have hF : Mf (idxE m) (idxW m) = 1 := hMf1
      simp [hF] at h)
    have hSpan : Submodule.span ℂ {c2ahatLM m Mf} = S.map (c2ahatLM m) :=
      Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_map_of_mem hMfS))
        (by rw [finrank_span_singleton hMfNe, hDim1])
    have hMem : c2ahatLM m M ∈ Submodule.span ℂ {c2ahatLM m Mf} := hSpan.symm ▸ mem_map_of_mem hM
    obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp hMem
    have hlamEq : lam = c2fLM m M := by
      have h := congrFun hlam ⟨m, by omega⟩
      have hF : Mf (idxE m) (idxW m) = 1 := hMf1
      simp only [Pi.smul_apply, smul_eq_mul, c2ahatLM_apply_last, hF, mul_one] at h
      exact h
    ext i
    have h := congrFun hlam ⟨i.1, by omega⟩
    simp only [Pi.smul_apply, smul_eq_mul, c2ahatLM_apply_cast, hlamEq] at h
    exact h.symm
  let u : Fin (m + 1) → ℂ := fun i =>
    if hi : (i : ℕ) < m then c2aLM m Mf ⟨i.1, hi⟩ else c2cLM m Mf
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · exact c2ShearConj_codimTwoStd hStd u
  · rintro _ ⟨M, hM, rfl⟩
    ext i
    have he := (c2ShearConj_entry u (fun r l hr => hStd.zero_left_ne_W hM hr l)).2.2.2.1 i
    change c2aLM m (c2ShearMat (-u) * M * c2ShearMat u) i = 0
    rw [he, hAhatProp M hM]; simp [u, i.2]
  · refine c2b_surj_of_a_zero (c2ShearConj_codimTwoStd hStd u) ?_
    rintro _ ⟨M, hM, rfl⟩
    ext i
    have he := (c2ShearConj_entry u (fun r l hr => hStd.zero_left_ne_W hM hr l)).2.2.2.1 i
    change c2aLM m (c2ShearMat (-u) * M * c2ShearMat u) i = 0
    rw [he, hAhatProp M hM]; simp [u, i.2]
  · refine ⟨_, mem_map_of_mem hMfS, ?_, ?_⟩
    · exact (c2ShearConj_entry u (fun r l hr => hStd.zero_left_ne_W hMfS hr l)).2.2.1.trans hMf1
    · have he := (c2ShearConj_entry u (fun r l hr => hStd.zero_left_ne_W hMfS hr l)).2.2.2.2.2.1
      change c2cLM m (c2ShearMat (-u) * Mf * c2ShearMat u) = 0
      rw [he, hMf1]; simp [u]

/-- Top-left `m × m` projection of `M_{m+2}(ℂ)`. -/
private def c2piTL (m : ℕ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ where
  toFun M := M.submatrix castM castM
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Triple-product formula for `a ≡ 0` codimension-2 matrices:
`πTL (M₁ * M₂ * M₃) = (f(M₂) • b(M₁)) ⊗ v(M₃)`. -/
private lemma c2piTL_mul_three {m : ℕ}
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (hStd : CodimTwoStd S) (ha0 : ∀ M ∈ S, c2aLM m M = 0)
    {M₁ M₂ M₃ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (h1 : M₁ ∈ S) (h2 : M₂ ∈ S) (h3 : M₃ ∈ S) :
    c2piTL m (M₁ * M₂ * M₃) =
      Matrix.of fun r c => c2bLM m M₁ r * c2fLM m M₂ * c2vLM m M₃ c := Matrix.ext fun r c => by
  have hM1a : M₁ (castM r) (idxW m) = 0 := congrFun (ha0 M₁ h1) r
  have hM23_e : (M₂ * M₃) (idxE m) (castM c) = c2fLM m M₂ * c2vLM m M₃ c := by
    rw [Matrix.mul_apply, sum_fin_add_two]
    simp [hStd.zero_botLeft M₂ h2, hStd.zero_botLeft M₃ h3]
  change (M₁ * M₂ * M₃) (castM r) (castM c) = _
  rw [Matrix.mul_assoc, Matrix.mul_apply, sum_fin_add_two]
  simp only [hStd.zero_topLeft M₁ h1, zero_mul, Finset.sum_const_zero, zero_add, hM1a, hM23_e,
    c2bLM_apply, Matrix.of_apply]
  ring

/-- Step-3 expansion for `a ≡ 0` codimension-2 subspaces (`m ≥ 3`):
`dim K ≤ dim (wordExpand S K 3)` for every `K ≤ S`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem finrank_le_wordExpand_three_of_codimTwoStd_a_zero {m : ℕ} (hm : 3 ≤ m)
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (hIrred : ∀ U : Submodule ℂ (Fin (m + 2) → ℂ),
      (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hStd : CodimTwoStd S) (ha0 : ∀ M ∈ S, c2aLM m M = 0)
    (hbSurj : ∀ y : Fin m → ℂ, ∃ M ∈ S, c2bLM m M = y)
    {K : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)} (hKS : K ≤ S) :
    finrank ℂ K ≤ finrank ℂ (wordExpand S K 3) := by
  obtain ⟨A₀, hA0S, hA0f⟩ := hStd.f_ne_zero
  let T := (wordExpand S K 3).map (c2piTL m)
  have hTle : finrank ℂ T ≤ finrank ℂ (wordExpand S K 3) := Submodule.finrank_map_le _ _
  have hKSS : K * S * S ≤ wordExpand S K 3 := by
    rw [wordExpand_three, Submodule.add_eq_sup, Submodule.add_eq_sup, sq, ← mul_assoc]
    exact le_sup_right
  have hSKS : S * K * S ≤ wordExpand S K 3 := by
    rw [wordExpand_three, Submodule.add_eq_sup, Submodule.add_eq_sup]
    exact le_sup_of_le_left le_sup_right
  have hSSK : S * S * K ≤ wordExpand S K 3 := by
    rw [wordExpand_three, Submodule.add_eq_sup, Submodule.add_eq_sup, sq]
    exact le_sup_of_le_left le_sup_left
  let Φ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ]
      (Fin m → ℂ) × (Fin m → ℂ) × ℂ × ℂ × ℂ × ℂ :=
    { toFun := fun M => (c2bLM m M, c2vLM m M, c2cLM m M, c2dLM m M, c2fLM m M, c2gLM m M)
      map_add' := fun M N => by simp
      map_smul' := fun c M => by simp }
  have hΦinj : ∀ M ∈ S, Φ M = 0 → M = 0 := fun M hM h0 => Matrix.ext fun i j => by
    have hb : c2bLM m M = 0 := congrArg Prod.fst h0
    have hv : c2vLM m M = 0 := congrArg (fun x => x.2.1) h0
    have hc : c2cLM m M = 0 := congrArg (fun x => x.2.2.1) h0
    have hd : c2dLM m M = 0 := congrArg (fun x => x.2.2.2.1) h0
    have hf : c2fLM m M = 0 := congrArg (fun x => x.2.2.2.2.1) h0
    have hg : c2gLM m M = 0 := congrArg (fun x => x.2.2.2.2.2) h0
    rcases (by omega : (i : ℕ) < m ∨ (i : ℕ) = m ∨ (i : ℕ) = m + 1) with hi | hi | hi <;>
    rcases (by omega : (j : ℕ) < m ∨ (j : ℕ) = m ∨ (j : ℕ) = m + 1) with hj | hj | hj
    · rw [show i = castM ⟨i.1, hi⟩ from Fin.ext rfl, show j = castM ⟨j.1, hj⟩ from Fin.ext rfl]
      exact hStd.zero_topLeft M hM _ _
    · rw [show i = castM ⟨i.1, hi⟩ from Fin.ext rfl, show j = idxW m from Fin.ext hj]
      exact congrFun (ha0 M hM) _
    · rw [show i = castM ⟨i.1, hi⟩ from Fin.ext rfl, show j = idxE m from Fin.ext hj]
      exact congrFun hb _
    · rw [show i = idxW m from Fin.ext hi, show j = castM ⟨j.1, hj⟩ from Fin.ext rfl]
      exact congrFun hv _
    · rw [show i = idxW m from Fin.ext hi, show j = idxW m from Fin.ext hj]; exact hc
    · rw [show i = idxW m from Fin.ext hi, show j = idxE m from Fin.ext hj]; exact hd
    · rw [show i = idxE m from Fin.ext hi, show j = castM ⟨j.1, hj⟩ from Fin.ext rfl]
      exact hStd.zero_botLeft M hM _
    · rw [show i = idxE m from Fin.ext hi, show j = idxW m from Fin.ext hj]; exact hf
    · rw [show i = idxE m from Fin.ext hi, show j = idxE m from Fin.ext hj]; exact hg
  have hKdimLe : finrank ℂ K ≤ 2 * m + 4 := by
    have hKer : K ⊓ ker Φ = ⊥ := eq_bot_iff.mpr fun M ⟨hMK, hMker⟩ =>
      hΦinj M (hKS hMK) (mem_ker.mp hMker)
    have hrn := Submodule.finrank_map_add_finrank_inf_ker Φ K
    rw [hKer, finrank_bot, add_zero] at hrn
    have hCod : finrank ℂ ((Fin m → ℂ) × (Fin m → ℂ) × ℂ × ℂ × ℂ × ℂ) = 2 * m + 4 := by
      simp only [Module.finrank_prod, Module.finrank_fin_fun ℂ, Module.finrank_self ℂ]; omega
    calc finrank ℂ K = finrank ℂ (K.map Φ) := hrn.symm
      _ ≤ finrank ℂ ((Fin m → ℂ) × (Fin m → ℂ) × ℂ × ℂ × ℂ × ℂ) := Submodule.finrank_le _
      _ = 2 * m + 4 := hCod
  by_cases hfK : ∃ M₂ ∈ K, c2fLM m M₂ ≠ 0
  · obtain ⟨M₂, hM2K, hM2f⟩ := hfK
    have hTtop : T = ⊤ := eq_top_iff.mpr fun X _ => by
      have hSingle (r c : Fin m) : Matrix.single r c (1 : ℂ) ∈ T := by
        obtain ⟨M₁, hM1S, hM1b⟩ := hbSurj (Pi.single r 1)
        obtain ⟨M₃, hM3S, hM3v⟩ := hStd.v_surj (Pi.single c 1)
        refine ⟨(c2fLM m M₂)⁻¹ • (M₁ * M₂ * M₃), (wordExpand S K 3).smul_mem _
          (hSKS (mul_mem_mul (mul_mem_mul hM1S hM2K) hM3S)), ?_⟩
        rw [map_smul, c2piTL_mul_three hStd ha0 hM1S (hKS hM2K) hM3S]
        ext i j
        simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hM1b, hM3v,
          Matrix.single_apply, Pi.single_apply]
        by_cases hi : i = r <;> by_cases hj : j = c
        · subst hi hj
          simp only [↓reduceIte, mul_one, one_mul]
          exact inv_mul_cancel₀ hM2f
        · simp [hi, hj, Ne.symm hj]
        · simp [hi, hj, Ne.symm hi]
        · simp [hi, hj, Ne.symm hi]
      have hX : X = ∑ r : Fin m, ∑ c : Fin m, X r c • Matrix.single r c (1 : ℂ) := by
        ext i j
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single i (fun r _ hr => Finset.sum_eq_zero fun c _ => by simp [hr])
          (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single j (fun c _ hc => by simp [hc])
            (fun h => absurd (Finset.mem_univ _) h)]
        simp
      rw [hX]
      exact Submodule.sum_mem T fun r _ => Submodule.sum_mem T fun c _ =>
        T.smul_mem _ (hSingle r c)
    have hTdim : finrank ℂ T = m * m := by
      rw [hTtop, finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self ℂ,
        mul_one]
    by_cases hSmall : finrank ℂ K ≤ m * m
    · exact hSmall.trans (hTdim ▸ hTle)
    · have hm3 : m = 3 ∧ finrank ℂ K = 10 := by
        have hGe : m * m < 2 * m + 4 := by omega
        have hmLe3 : m ≤ 3 := by nlinarith
        have hmEq : m = 3 := by omega
        have h9 : m * m = 9 := by rw [hmEq]
        have h10 : 2 * m + 4 = 10 := by rw [hmEq]
        exact ⟨hmEq, by omega⟩
      have hΦsurj : K.map Φ = ⊤ := Submodule.eq_top_of_finrank_eq (by
        have hKer : K ⊓ ker Φ = ⊥ := eq_bot_iff.mpr fun M ⟨hMK, hMker⟩ =>
          hΦinj M (hKS hMK) (mem_ker.mp hMker)
        have hrn := Submodule.finrank_map_add_finrank_inf_ker Φ K
        rw [hKer, finrank_bot, add_zero] at hrn
        simp only [Module.finrank_prod, Module.finrank_fin_fun ℂ, Module.finrank_self ℂ]; omega)
      have hExElem (y : (Fin m → ℂ) × (Fin m → ℂ) × ℂ × ℂ × ℂ × ℂ) : ∃ M ∈ K, Φ M = y :=
        mem_map.mp (hΦsurj.symm ▸ Submodule.mem_top)
      let i0 : Fin m := ⟨0, by omega⟩
      obtain ⟨M₁, hM1K, hM1⟩ := hExElem (Pi.single i0 1, 0, 0, 0, 0, 0)
      obtain ⟨M₂', hM2'K, hM2'⟩ := hExElem (0, 0, 0, 0, 1, 0)
      obtain ⟨M₃, hM3K, hM3⟩ := hExElem (0, 0, 1, 0, 0, 0)
      have hMem : M₁ * M₂' * M₃ ∈ wordExpand S K 3 ⊓ ker (c2piTL m) := by
        refine ⟨hSKS (mul_mem_mul (mul_mem_mul (hKS hM1K) hM2'K) (hKS hM3K)), mem_ker.mpr ?_⟩
        rw [c2piTL_mul_three hStd ha0 (hKS hM1K) (hKS hM2'K) (hKS hM3K)]
        have hv3 : c2vLM m M₃ = 0 := congrArg (fun x => x.2.1) hM3
        ext r c; rw [Matrix.of_apply, hv3]; simp
      have hNe : M₁ * M₂' * M₃ ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by
        have hEntry := congrFun (congrFun h0 (castM i0)) (idxW m)
        have hM1b : M₁ (castM i0) (idxE m) = 1 := by
          simpa [Φ, c2bLM_apply, Pi.single_eq_same] using congrFun (congrArg Prod.fst hM1) i0
        have hM1a : M₁ (castM i0) (idxW m) = 0 := congrFun (ha0 M₁ (hKS hM1K)) i0
        have hM2'f : M₂' (idxE m) (idxW m) = 1 := congrArg (fun x => x.2.2.2.2.1) hM2'
        have hM2'g : M₂' (idxE m) (idxE m) = 0 := congrArg (fun x => x.2.2.2.2.2) hM2'
        have hM3c : M₃ (idxW m) (idxW m) = 1 := congrArg (fun x => x.2.2.1) hM3
        have hM23 : (M₂' * M₃) (idxE m) (idxW m) = 1 := by
          rw [Matrix.mul_apply, sum_fin_add_two]
          simp [hStd.zero_botLeft M₂' (hKS hM2'K), hM2'f, hM2'g, hM3c]
        rw [Matrix.mul_assoc, Matrix.mul_apply, sum_fin_add_two] at hEntry
        simp [hStd.zero_topLeft M₁ (hKS hM1K), hM1a, hM1b, hM23] at hEntry)
      have hKer1 : 1 ≤ finrank ℂ (wordExpand S K 3 ⊓ ker (c2piTL m) : Submodule ℂ _) := by
        rw [← finrank_span_singleton (K := ℂ) hNe]
        exact Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hMem)
      have hrn := Submodule.finrank_map_add_finrank_inf_ker (c2piTL m) (wordExpand S K 3)
      have hrn' : finrank ℂ T + finrank ℂ (wordExpand S K 3 ⊓ ker (c2piTL m) : Submodule ℂ _) =
          finrank ℂ (wordExpand S K 3) := hrn
      have h9 : m * m = 9 := by rw [hm3.1]
      omega
  · push Not at hfK
    let Ub := K.map (c2bLM m)
    let Uv := K.map (c2vLM m)
    have hOuterLe : m * finrank ℂ Ub + (m - finrank ℂ Ub) * finrank ℂ Uv ≤ finrank ℂ T := by
      have h := finrank_outer_add_compl_le (p := m) (q := m) (Q₁ := Ub) (Q₂ := ⊤) le_top Uv
        (U := T) (fun u hu v => by
          obtain ⟨M₁, hM1K, rfl⟩ := mem_map.mp hu
          obtain ⟨M₃, hM3S, hM3v⟩ := hStd.v_surj v
          refine ⟨M₁ * A₀ * M₃, hKSS (mul_mem_mul (mul_mem_mul hM1K hA0S) hM3S), ?_⟩
          rw [c2piTL_mul_three hStd ha0 (hKS hM1K) hA0S hM3S, hA0f, hM3v]
          ext r c; simp) (fun u _ v hv => by
          obtain ⟨M₃, hM3K, rfl⟩ := mem_map.mp hv
          obtain ⟨M₁, hM1S, hM1b⟩ := hbSurj u
          refine ⟨M₁ * A₀ * M₃, hSSK (mul_mem_mul (mul_mem_mul hM1S hA0S) hM3K), ?_⟩
          rw [c2piTL_mul_three hStd ha0 hM1S hA0S (hKS hM3K), hA0f, hM1b]
          ext r c; simp)
      rw [finrank_top, Module.finrank_fin_fun ℂ] at h; exact h
    let bvLM : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] (Fin m → ℂ) × (Fin m → ℂ) :=
      (c2bLM m).prod (c2vLM m)
    let K00 : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) := K ⊓ ker bvLM
    let cdgLM : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] ℂ × ℂ × ℂ :=
      { toFun := fun M => (c2cLM m M, c2dLM m M, c2gLM m M)
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp }
    have hK00inj : ∀ M ∈ K00, cdgLM M = 0 → M = 0 := fun M ⟨hMK, hMbv⟩ h0 => by
      apply hΦinj M (hKS hMK)
      have hbv0 := mem_ker.mp hMbv
      have hb : c2bLM m M = 0 := congrArg Prod.fst hbv0
      have hv : c2vLM m M = 0 := congrArg Prod.snd hbv0
      have hc : c2cLM m M = 0 := congrArg Prod.fst h0
      have hd : c2dLM m M = 0 := congrArg (fun x => x.2.1) h0
      have hg : c2gLM m M = 0 := congrArg (fun x => x.2.2) h0
      exact Prod.ext hb (Prod.ext hv (Prod.ext hc (Prod.ext hd (Prod.ext (hfK M hMK) hg))))
    have hK00le : finrank ℂ K00 ≤ 3 := by
      have hKer : K00 ⊓ ker cdgLM = ⊥ := eq_bot_iff.mpr fun M ⟨hM0, hMc⟩ =>
        hK00inj M hM0 (mem_ker.mp hMc)
      have hrn := Submodule.finrank_map_add_finrank_inf_ker cdgLM K00
      rw [hKer, finrank_bot, add_zero] at hrn
      calc finrank ℂ K00 = finrank ℂ (K00.map cdgLM) := hrn.symm
        _ ≤ finrank ℂ (ℂ × ℂ × ℂ) := Submodule.finrank_le _
        _ = 3 := by simp [Module.finrank_prod]
    have hKrn : finrank ℂ K ≤ finrank ℂ Ub + finrank ℂ Uv + finrank ℂ K00 := by
      have hrn := Submodule.finrank_map_add_finrank_inf_ker bvLM K
      have hMapLe : K.map bvLM ≤ Ub.prod Uv := by
        rintro _ ⟨M, hMK, rfl⟩; exact ⟨mem_map_of_mem hMK, mem_map_of_mem hMK⟩
      have hDimLe := Submodule.finrank_mono hMapLe
      have hProdDim : finrank ℂ (Ub.prod Uv : Submodule ℂ _) = finrank ℂ Ub + finrank ℂ Uv := by
        let e : (Ub × Uv) ≃ₗ[ℂ] (Ub.prod Uv : Submodule ℂ _) :=
          { toFun := fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
            invFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl }
        rw [← e.finrank_eq, Module.finrank_prod]
      rw [hProdDim] at hDimLe
      dsimp only [K00]; omega
    have hUble : finrank ℂ Ub ≤ m :=
      (Submodule.finrank_le _).trans (Module.finrank_fin_fun ℂ).le
    have hUvle : finrank ℂ Uv ≤ m :=
      (Submodule.finrank_le _).trans (Module.finrank_fin_fun ℂ).le
    by_cases hZero : finrank ℂ Ub = 0 ∧ finrank ℂ Uv = 0
    · have hK3 : finrank ℂ K ≤ 3 := by omega
      rcases (by omega : finrank ℂ K = 0 ∨ finrank ℂ K = 1 ∨ finrank ℂ K = 2 ∨
          finrank ℂ K = 3) with h0 | h1 | h2 | h3
      · omega
      · obtain ⟨X, hXK, hXne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := K)
          (fun hb => by rw [hb, finrank_bot] at h1; omega)
        obtain ⟨Y, hYS2, hYXne⟩ := pow_mul_ne_zero_of_irreducible (by omega) hIrred 2 hXne
        have hMem : Y * X ∈ wordExpand S K 3 := by
          rw [sq] at hYS2; exact hSSK (mul_mem_mul hYS2 hXK)
        have hGe1 : 1 ≤ finrank ℂ (wordExpand S K 3) := by
          rw [← finrank_span_singleton (K := ℂ) hYXne]
          exact Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hMem)
        omega
      · calc finrank ℂ K = 2 := h2
          _ ≤ finrank ℂ (wordExpand S K 3) :=
            two_le_finrank_wordExpand_of_irreducible (by omega) hIrred (by omega) (by omega)
      · calc finrank ℂ K = 3 := h3
          _ ≤ finrank ℂ (wordExpand S K 3) :=
            three_le_finrank_wordExpand_of_irreducible (by omega) hIrred (by omega) (by omega)
    · by_cases hEdge : finrank ℂ K00 = 3 ∧
          ((finrank ℂ Ub = 1 ∧ finrank ℂ Uv = 0) ∨ (finrank ℂ Ub = 0 ∧ finrank ℂ Uv = 1))
      · have hCdgTop : K00.map cdgLM = ⊤ := Submodule.eq_top_of_finrank_eq (by
          have hKer : K00 ⊓ ker cdgLM = ⊥ := eq_bot_iff.mpr fun M ⟨hM0, hMc⟩ =>
            hK00inj M hM0 (mem_ker.mp hMc)
          have hrn := Submodule.finrank_map_add_finrank_inf_ker cdgLM K00
          rw [hKer, finrank_bot, add_zero] at hrn
          simp [Module.finrank_prod]; omega)
        obtain ⟨Eww, hEww0, hEww⟩ := mem_map.mp (hCdgTop.symm ▸ Submodule.mem_top :
          ((1 : ℂ), (0 : ℂ), (0 : ℂ)) ∈ K00.map cdgLM)
        obtain ⟨Eee, hEee0, hEee⟩ := mem_map.mp (hCdgTop.symm ▸ Submodule.mem_top :
          ((0 : ℂ), (0 : ℂ), (1 : ℂ)) ∈ K00.map cdgLM)
        have hSingle0 {r₁ c₁ r₂ c₂ : Fin (m + 2)} (h : r₁.1 ≠ r₂.1 ∨ c₁.1 ≠ c₂.1) :
            (Matrix.single r₁ c₁ (1 : ℂ)) r₂ c₂ = 0 := by
          simp only [Matrix.single_apply, ite_eq_right_iff]
          rintro ⟨h1, h2⟩
          rcases h with h | h
          · exact absurd (congrArg Fin.val h1) h
          · exact absurd (congrArg Fin.val h2) h
        have hEwwEq : Eww = Matrix.single (idxW m) (idxW m) 1 := by
          have hEwwK : Eww ∈ K := hEww0.1
          have hbv := mem_ker.mp hEww0.2
          ext i j
          rcases (by omega : (i : ℕ) < m ∨ (i : ℕ) = m ∨ (i : ℕ) = m + 1) with hi | hi | hi <;>
          rcases (by omega : (j : ℕ) < m ∨ (j : ℕ) = m ∨ (j : ℕ) = m + 1) with hj | hj | hj
          · rw [show i = castM ⟨i.1, hi⟩ from Fin.ext rfl,
              show j = castM ⟨j.1, hj⟩ from Fin.ext rfl, hStd.zero_topLeft Eww (hKS hEwwK),
              hSingle0 (Or.inl (by simp; omega))]
          · rw [show i = castM ⟨i.1, hi⟩ from Fin.ext rfl, show j = idxW m from Fin.ext hj,
              show Eww (castM ⟨i.1, hi⟩) (idxW m) = 0 from congrFun (ha0 Eww (hKS hEwwK)) _,
              hSingle0 (Or.inl (by simp; omega))]
          · rw [show i = castM ⟨i.1, hi⟩ from Fin.ext rfl, show j = idxE m from Fin.ext hj,
              show Eww (castM ⟨i.1, hi⟩) (idxE m) = 0 from congrFun (congrArg Prod.fst hbv) _,
              hSingle0 (Or.inl (by simp; omega))]
          · rw [show i = idxW m from Fin.ext hi, show j = castM ⟨j.1, hj⟩ from Fin.ext rfl,
              show Eww (idxW m) (castM ⟨j.1, hj⟩) = 0 from congrFun (congrArg Prod.snd hbv) _,
              hSingle0 (Or.inr (by simp; omega))]
          · rw [show i = idxW m from Fin.ext hi, show j = idxW m from Fin.ext hj,
              Matrix.single_apply_same]
            exact congrArg Prod.fst hEww
          · rw [show i = idxW m from Fin.ext hi, show j = idxE m from Fin.ext hj,
              hSingle0 (Or.inr (by simp))]
            exact congrArg (fun x => x.2.1) hEww
          · rw [show i = idxE m from Fin.ext hi, show j = castM ⟨j.1, hj⟩ from Fin.ext rfl,
              hStd.zero_botLeft Eww (hKS hEwwK), hSingle0 (Or.inl (by simp))]
          · rw [show i = idxE m from Fin.ext hi, show j = idxW m from Fin.ext hj,
              hSingle0 (Or.inl (by simp))]
            exact hfK Eww hEwwK
          · rw [show i = idxE m from Fin.ext hi, show j = idxE m from Fin.ext hj,
              hSingle0 (Or.inl (by simp))]
            exact congrArg (fun x => x.2.2) hEww
        have hEeeEq : Eee = Matrix.single (idxE m) (idxE m) 1 := by
          have hEeeK : Eee ∈ K := hEee0.1
          have hbv := mem_ker.mp hEee0.2
          ext i j
          rcases (by omega : (i : ℕ) < m ∨ (i : ℕ) = m ∨ (i : ℕ) = m + 1) with hi | hi | hi <;>
          rcases (by omega : (j : ℕ) < m ∨ (j : ℕ) = m ∨ (j : ℕ) = m + 1) with hj | hj | hj
          · rw [show i = castM ⟨i.1, hi⟩ from Fin.ext rfl,
              show j = castM ⟨j.1, hj⟩ from Fin.ext rfl, hStd.zero_topLeft Eee (hKS hEeeK),
              hSingle0 (Or.inl (by simp; omega))]
          · rw [show i = castM ⟨i.1, hi⟩ from Fin.ext rfl, show j = idxW m from Fin.ext hj,
              show Eee (castM ⟨i.1, hi⟩) (idxW m) = 0 from congrFun (ha0 Eee (hKS hEeeK)) _,
              hSingle0 (Or.inl (by simp; omega))]
          · rw [show i = castM ⟨i.1, hi⟩ from Fin.ext rfl, show j = idxE m from Fin.ext hj,
              show Eee (castM ⟨i.1, hi⟩) (idxE m) = 0 from congrFun (congrArg Prod.fst hbv) _,
              hSingle0 (Or.inl (by simp; omega))]
          · rw [show i = idxW m from Fin.ext hi, show j = castM ⟨j.1, hj⟩ from Fin.ext rfl,
              show Eee (idxW m) (castM ⟨j.1, hj⟩) = 0 from congrFun (congrArg Prod.snd hbv) _,
              hSingle0 (Or.inl (by simp))]
          · rw [show i = idxW m from Fin.ext hi, show j = idxW m from Fin.ext hj,
              hSingle0 (Or.inl (by simp))]
            exact congrArg Prod.fst hEee
          · rw [show i = idxW m from Fin.ext hi, show j = idxE m from Fin.ext hj,
              hSingle0 (Or.inl (by simp))]
            exact congrArg (fun x => x.2.1) hEee
          · rw [show i = idxE m from Fin.ext hi, show j = castM ⟨j.1, hj⟩ from Fin.ext rfl,
              hStd.zero_botLeft Eee (hKS hEeeK), hSingle0 (Or.inr (by simp; omega))]
          · rw [show i = idxE m from Fin.ext hi, show j = idxW m from Fin.ext hj,
              hSingle0 (Or.inr (by simp))]
            exact hfK Eee hEeeK
          · rw [show i = idxE m from Fin.ext hi, show j = idxE m from Fin.ext hj,
              Matrix.single_apply_same]
            exact congrArg (fun x => x.2.2) hEee
        have hMem : Eee * A₀ * Eww ∈ wordExpand S K 3 ⊓ ker (c2piTL m) := by
          refine ⟨hKSS (mul_mem_mul (mul_mem_mul hEee0.1 hA0S) (hKS hEww0.1)), mem_ker.mpr ?_⟩
          rw [c2piTL_mul_three hStd ha0 (hKS hEee0.1) hA0S (hKS hEww0.1)]
          have hv0 : c2vLM m Eww = 0 := congrArg Prod.snd (mem_ker.mp hEww0.2)
          ext r c; rw [Matrix.of_apply, hv0]; simp
        have hNe : Eee * A₀ * Eww ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by
          have hE := congrFun (congrFun h0 (idxE m)) (idxW m)
          rw [hEeeEq, hEwwEq] at hE
          simp [Matrix.mul_apply, Matrix.single_apply, show A₀ (idxE m) (idxW m) = 1 from hA0f]
            at hE)
        have hKer1 : 1 ≤ finrank ℂ (wordExpand S K 3 ⊓ ker (c2piTL m) : Submodule ℂ _) := by
          rw [← finrank_span_singleton (K := ℂ) hNe]
          exact Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hMem)
        have hrn := Submodule.finrank_map_add_finrank_inf_ker (c2piTL m) (wordExpand S K 3)
        have hrn' : finrank ℂ T + finrank ℂ (wordExpand S K 3 ⊓ ker (c2piTL m) : Submodule ℂ _) =
            finrank ℂ (wordExpand S K 3) := hrn
        rcases hEdge.2 with ⟨hb1, hv0⟩ | ⟨hb0, hv1⟩ <;>
          [simp only [hb1, hv0, mul_one, mul_zero, add_zero] at hOuterLe;
           simp only [hb0, hv1, mul_zero, Nat.sub_zero, zero_add, mul_one] at hOuterLe] <;> omega
      · have hArith : finrank ℂ Ub + finrank ℂ Uv + finrank ℂ K00 ≤
            m * finrank ℂ Ub + (m - finrank ℂ Ub) * finrank ℂ Uv := by
          set a := finrank ℂ Ub; set b := finrank ℂ Uv
          have hCast : ((a + b + finrank ℂ K00 : ℕ) : ℤ) ≤
              ((m * a + (m - a) * b : ℕ) : ℤ) := by
            push_cast [Nat.cast_sub hUble]
            by_cases ha : a = 0
            · have hb : 1 ≤ b := by omega
              by_cases hb1 : b = 1
              · have hk2 : finrank ℂ K00 ≤ 2 := by
                  by_contra hc; exact hEdge ⟨by omega, Or.inr ⟨ha, hb1⟩⟩
                zify at hm ha hb1 hk2; nlinarith
              · have hb2 : 2 ≤ b := by omega
                zify at hm ha hb2 hK00le; nlinarith
            · by_cases hb : b = 0
              · by_cases ha1 : a = 1
                · have hk2 : finrank ℂ K00 ≤ 2 := by
                    by_contra hc; exact hEdge ⟨by omega, Or.inl ⟨ha1, hb⟩⟩
                  zify at hm hb ha1 hk2; nlinarith
                · have ha2 : 2 ≤ a := by omega
                  zify at hm hb ha2 hK00le; nlinarith
              · by_cases ham : a = m
                · zify at hm ham hUvle hK00le; nlinarith
                · by_cases ha1 : a = 1
                  · have hb1 : 1 ≤ b := by omega
                    zify at hm ha1 hb1 hUvle hK00le; nlinarith
                  · have ha2 : 2 ≤ a := by omega
                    have ham' : a ≤ m - 1 := by omega
                    have hb1 : 1 ≤ b := by omega
                    zify at hm ha2 ham' hb1 hUvle hK00le
                    have h1 : (0 : ℤ) ≤ (m - 1 - a) * (b - 1) :=
                      mul_nonneg (by omega) (by omega)
                    have h2 : (0 : ℤ) ≤ (m - 3) * (a - 2) :=
                      mul_nonneg (by omega) (by omega)
                    nlinarith
          exact_mod_cast hCast
        omega

/-- Left lower-triangular row operation on `M_{m+2}(ℂ)` subtracting `d_r • row_r` from row `idxW`
and `g_r • row_r` from row `idxE`. -/
def c2DimOneLeftOp {m : ℕ} (dr gr : Fin m → ℂ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0
    (Matrix.of fun (k : Fin 2) (j : Fin m) => if k = 0 then -dr j else -gr j)
    (1 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Exact block entries of `c2DimOneLeftOp dr gr * (M₁ * M₂ * M₃)` for `a ≡ 0` codimension-2
matrices. -/
lemma c2DimOneLeftOp_mul_three {m : ℕ}
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (hStd : CodimTwoStd S) (ha0 : ∀ M ∈ S, c2aLM m M = 0)
    (dr gr : Fin m → ℂ)
    {M₁ M₂ M₃ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (h1 : M₁ ∈ S) (h2 : M₂ ∈ S) (h3 : M₃ ∈ S) :
    let L := c2DimOneLeftOp dr gr
    let dt := c2dLM m M₁ - dr ⬝ᵥ c2bLM m M₁
    let gt := c2gLM m M₁ - gr ⬝ᵥ c2bLM m M₁
    (∀ r c : Fin m, (L * (M₁ * M₂ * M₃)) (castM r) (castM c) =
      c2bLM m M₁ r * c2fLM m M₂ * c2vLM m M₃ c) ∧
    (∀ c : Fin m, (L * (M₁ * M₂ * M₃)) (idxW m) (castM c) =
      (c2cLM m M₁ * c2cLM m M₂ + dt * c2fLM m M₂) * c2vLM m M₃ c) ∧
    (∀ c : Fin m, (L * (M₁ * M₂ * M₃)) (idxE m) (castM c) =
      (c2fLM m M₁ * c2cLM m M₂ + gt * c2fLM m M₂) * c2vLM m M₃ c) ∧
    (L * (M₁ * M₂ * M₃)) (idxW m) (idxW m) =
      (c2vLM m M₁ ⬝ᵥ c2bLM m M₂) * c2fLM m M₃ +
      c2cLM m M₁ * (c2cLM m M₂ * c2cLM m M₃ + c2dLM m M₂ * c2fLM m M₃) +
      dt * (c2fLM m M₂ * c2cLM m M₃ + c2gLM m M₂ * c2fLM m M₃) ∧
    (L * (M₁ * M₂ * M₃)) (idxW m) (idxE m) =
      (c2vLM m M₁ ⬝ᵥ c2bLM m M₂) * c2gLM m M₃ +
      c2cLM m M₁ * (c2vLM m M₂ ⬝ᵥ c2bLM m M₃ + c2cLM m M₂ * c2dLM m M₃ +
        c2dLM m M₂ * c2gLM m M₃) +
      dt * (c2fLM m M₂ * c2dLM m M₃ + c2gLM m M₂ * c2gLM m M₃) ∧
    (L * (M₁ * M₂ * M₃)) (idxE m) (idxW m) =
      c2fLM m M₁ * (c2cLM m M₂ * c2cLM m M₃ + c2dLM m M₂ * c2fLM m M₃) +
      gt * (c2fLM m M₂ * c2cLM m M₃ + c2gLM m M₂ * c2fLM m M₃) ∧
    (L * (M₁ * M₂ * M₃)) (idxE m) (idxE m) =
      c2fLM m M₁ * (c2vLM m M₂ ⬝ᵥ c2bLM m M₃ + c2cLM m M₂ * c2dLM m M₃ +
        c2dLM m M₂ * c2gLM m M₃) +
      gt * (c2fLM m M₂ * c2dLM m M₃ + c2gLM m M₂ * c2gLM m M₃) := by
  intro L dt gt
  have hLmul (X : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
      (∀ r j, (L * X) (castM r) j = X (castM r) j) ∧
      (∀ j, (L * X) (idxW m) j = X (idxW m) j - ∑ r : Fin m, dr r * X (castM r) j) ∧
      (∀ j, (L * X) (idxE m) j = X (idxE m) j - ∑ r : Fin m, gr r * X (castM r) j) := by
    have hInl (r : Fin m) : finSumFinEquiv.symm (castM r) = Sum.inl r :=
      finSumFinEquiv.symm_apply_eq.mpr (Fin.ext rfl)
    have hW : finSumFinEquiv.symm (idxW m) = Sum.inr 0 :=
      finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp))
    have hE : finSumFinEquiv.symm (idxE m) = Sum.inr 1 :=
      finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp))
    refine ⟨fun r j => ?_, fun j => ?_, fun j => ?_⟩
    · rw [Matrix.mul_apply, sum_fin_add_two]
      simp [L, c2DimOneLeftOp, hInl, hW, hE, Matrix.one_apply]
    · rw [Matrix.mul_apply, sum_fin_add_two]
      simp [L, c2DimOneLeftOp, hInl, hW, hE, sub_eq_add_neg,
        Finset.sum_neg_distrib, add_comm]
    · rw [Matrix.mul_apply, sum_fin_add_two]
      simp [L, c2DimOneLeftOp, hInl, hW, hE, sub_eq_add_neg,
        Finset.sum_neg_distrib, add_comm]
  have h23_rc (r c : Fin m) : (M₂ * M₃) (castM r) (castM c) = 0 := by
    rw [Matrix.mul_apply, sum_fin_add_two]
    have ha2 : M₂ (castM r) (idxW m) = 0 := congrFun (ha0 M₂ h2) r
    simp [hStd.zero_topLeft M₂ h2, ha2, hStd.zero_botLeft M₃ h3]
  have h23_rw (r : Fin m) : (M₂ * M₃) (castM r) (idxW m) = c2bLM m M₂ r * c2fLM m M₃ := by
    rw [Matrix.mul_apply, sum_fin_add_two]
    have ha2 : M₂ (castM r) (idxW m) = 0 := congrFun (ha0 M₂ h2) r
    simp [hStd.zero_topLeft M₂ h2, ha2]
  have h23_re (r : Fin m) : (M₂ * M₃) (castM r) (idxE m) = c2bLM m M₂ r * c2gLM m M₃ := by
    rw [Matrix.mul_apply, sum_fin_add_two]
    have ha2 : M₂ (castM r) (idxW m) = 0 := congrFun (ha0 M₂ h2) r
    simp [hStd.zero_topLeft M₂ h2, ha2]
  have h23_wc (c : Fin m) : (M₂ * M₃) (idxW m) (castM c) = c2cLM m M₂ * c2vLM m M₃ c := by
    rw [Matrix.mul_apply, sum_fin_add_two]
    simp [hStd.zero_topLeft M₃ h3, hStd.zero_botLeft M₃ h3]
  have h23_ww : (M₂ * M₃) (idxW m) (idxW m) =
      c2cLM m M₂ * c2cLM m M₃ + c2dLM m M₂ * c2fLM m M₃ := by
    rw [Matrix.mul_apply, sum_fin_add_two]
    have ha3 : ∀ r : Fin m, M₃ (castM r) (idxW m) = 0 := fun r => congrFun (ha0 M₃ h3) r
    simp [ha3]
  have h23_we : (M₂ * M₃) (idxW m) (idxE m) =
      c2vLM m M₂ ⬝ᵥ c2bLM m M₃ + c2cLM m M₂ * c2dLM m M₃ + c2dLM m M₂ * c2gLM m M₃ := by
    rw [Matrix.mul_apply, sum_fin_add_two]; simp [dotProduct]
  have h23_ec (c : Fin m) : (M₂ * M₃) (idxE m) (castM c) = c2fLM m M₂ * c2vLM m M₃ c := by
    rw [Matrix.mul_apply, sum_fin_add_two]
    simp [hStd.zero_botLeft M₂ h2, hStd.zero_botLeft M₃ h3]
  have h23_ew : (M₂ * M₃) (idxE m) (idxW m) =
      c2fLM m M₂ * c2cLM m M₃ + c2gLM m M₂ * c2fLM m M₃ := by
    rw [Matrix.mul_apply, sum_fin_add_two]; simp [hStd.zero_botLeft M₂ h2]
  have h23_ee : (M₂ * M₃) (idxE m) (idxE m) =
      c2fLM m M₂ * c2dLM m M₃ + c2gLM m M₂ * c2gLM m M₃ := by
    rw [Matrix.mul_apply, sum_fin_add_two]; simp [hStd.zero_botLeft M₂ h2]
  have h123_r (r : Fin m) (j : Fin (m + 2)) :
      (M₁ * M₂ * M₃) (castM r) j = c2bLM m M₁ r * (M₂ * M₃) (idxE m) j := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, sum_fin_add_two]
    have ha1 : M₁ (castM r) (idxW m) = 0 := congrFun (ha0 M₁ h1) r
    simp [hStd.zero_topLeft M₁ h1, ha1]
  have hSub (v : Fin m → ℂ) (x : ℂ) (j : Fin (m + 2)) :
      x * (M₂ * M₃) (idxE m) j - ∑ r : Fin m, v r * (M₁ * M₂ * M₃) (castM r) j =
      (x - v ⬝ᵥ c2bLM m M₁) * (M₂ * M₃) (idxE m) j := by
    simp_rw [h123_r, dotProduct, ← mul_assoc, ← Finset.sum_mul]; ring
  refine ⟨fun r c => ?_, fun c => ?_, fun c => ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hLmul _).1 r (castM c), h123_r, h23_ec]; ring
  · rw [(hLmul _).2.1 (castM c), Matrix.mul_assoc, Matrix.mul_apply, sum_fin_add_two]
    simp only [h23_rc, mul_zero, Finset.sum_const_zero, zero_add, h23_wc, h23_ec, c2cLM_apply,
      ← Matrix.mul_assoc]
    have hs := hSub dr (c2dLM m M₁) (castM c); rw [h23_ec] at hs
    simp only [c2dLM_apply, dt] at hs ⊢; linear_combination hs
  · rw [(hLmul _).2.2 (castM c), Matrix.mul_assoc, Matrix.mul_apply, sum_fin_add_two]
    simp only [hStd.zero_botLeft M₁ h1, zero_mul, Finset.sum_const_zero, zero_add, h23_wc, h23_ec,
      c2fLM_apply, ← Matrix.mul_assoc]
    have hs := hSub gr (c2gLM m M₁) (castM c); rw [h23_ec] at hs
    simp only [c2fLM_apply, c2gLM_apply, gt] at hs ⊢; linear_combination hs
  · rw [(hLmul _).2.1 (idxW m), Matrix.mul_assoc, Matrix.mul_apply, sum_fin_add_two]
    simp only [h23_rw, h23_ww, h23_ew, ← Matrix.mul_assoc]
    have hs := hSub dr (c2dLM m M₁) (idxW m); rw [h23_ew] at hs
    have hv : ∑ k : Fin m, M₁ (idxW m) (castM k) * (c2bLM m M₂ k * c2fLM m M₃) =
        (c2vLM m M₁ ⬝ᵥ c2bLM m M₂) * c2fLM m M₃ := by
      simp [dotProduct, Finset.sum_mul, mul_assoc]
    rw [hv]; simp only [c2cLM_apply, c2dLM_apply, dt] at hs ⊢; linear_combination hs
  · rw [(hLmul _).2.1 (idxE m), Matrix.mul_assoc, Matrix.mul_apply, sum_fin_add_two]
    simp only [h23_re, h23_we, h23_ee, ← Matrix.mul_assoc]
    have hs := hSub dr (c2dLM m M₁) (idxE m); rw [h23_ee] at hs
    have hv : ∑ k : Fin m, M₁ (idxW m) (castM k) * (c2bLM m M₂ k * c2gLM m M₃) =
        (c2vLM m M₁ ⬝ᵥ c2bLM m M₂) * c2gLM m M₃ := by
      simp [dotProduct, Finset.sum_mul, mul_assoc]
    rw [hv]; simp only [c2cLM_apply, c2dLM_apply, dt] at hs ⊢; linear_combination hs
  · rw [(hLmul _).2.2 (idxW m), Matrix.mul_assoc, Matrix.mul_apply, sum_fin_add_two]
    simp only [hStd.zero_botLeft M₁ h1, zero_mul, Finset.sum_const_zero, zero_add, h23_ww, h23_ew,
      ← Matrix.mul_assoc]
    have hs := hSub gr (c2gLM m M₁) (idxW m); rw [h23_ew] at hs
    simp only [c2fLM_apply, c2gLM_apply, gt] at hs ⊢; linear_combination hs
  · rw [(hLmul _).2.2 (idxE m), Matrix.mul_assoc, Matrix.mul_apply, sum_fin_add_two]
    simp only [hStd.zero_botLeft M₁ h1, zero_mul, Finset.sum_const_zero, zero_add, h23_we, h23_ee,
      ← Matrix.mul_assoc]
    have hs := hSub gr (c2gLM m M₁) (idxE m); rw [h23_ee] at hs
    simp only [c2fLM_apply, c2gLM_apply, gt] at hs ⊢; linear_combination hs

end Matrix
