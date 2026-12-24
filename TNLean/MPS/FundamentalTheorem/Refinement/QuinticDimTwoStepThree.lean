/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoCompressedNormForm
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.PiTensorProduct
import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoCompressedStepTwo
import TNLean.MPS.FundamentalTheorem.Refinement.LowDimWordExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.MultiThreeBlockRootRank
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Quintic dimension-2 `â` normal form, step-3 expansion, and `(2 + 3)` row gauge

Establishes the normalized `QuinticDimTwoStd` structure, step-3 expansion
(`dim K ≤ dim (wordExpand S K 3)`), and the reordered `(2 + 3)` block row gauge used to prove
`S^3` invertibility for irreducible `(3, 1)`-compressed subspaces `S ≤ M_5(ℂ)` with
`dim â(S) = 2`. Source context: de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029,
Theorem 4.1, lines 715--818.

1. `Matrix.QuinticDimTwoStd`: normalized structure on `S ≤ M_5(ℂ)` combining `CodimTwoStd S`,
   `a_1 ≡ a_2 ≡ 0`, canonical witnesses `M_f, M_a ∈ S`, and surjectivity of `(b_1, b_2)` onto `ℂ²`.
2. `Matrix.exists_conj_quintic_dim_ahat_two_std`: shears and `GL_3(ℂ) ⊕ I_2`-conjugates any
   `CodimTwoStd` subspace `S ≤ M_5(ℂ)` with `dim â(S) = 2` into `QuinticDimTwoStd`.
3. `Matrix.finrank_le_wordExpand_three_of_quinticDimTwoStd`: step-3 expansion
   `dim K ≤ dim (wordExpand S K 3)` for every `K ≤ S`.
4. `Matrix.q23Perm`, `Matrix.q23Perm_inr0`, `Matrix.q23Perm_inr1`, `Matrix.q23Perm_inr2`, and
   `Matrix.q23LeftOp`: reordered `(e_1, e_2 | e_0, e_3, e_4)` permutation and left row gauge.

**Scope restriction (quintic dimension-2 `â` step-3 expansion):** Supplies the normal form,
step-3 expansion, and `(2 + 3)` block gauge for `d = 5`, `m = 3`, `dim â(S) = 2`; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (mem_map mem_map_of_mem mul_mem_mul)
open LinearMap (ker mem_ker)
open scoped Matrix

namespace Matrix

private lemma castM3_0 : castM (m := 3) 0 = 0 := rfl
private lemma castM3_1 : castM (m := 3) 1 = 1 := rfl
private lemma castM3_2 : castM (m := 3) 2 = 2 := rfl
private lemma idxW3 : idxW 3 = 3 := rfl
private lemma idxE3 : idxE 3 = 4 := rfl

/-- Normalized structure for a `(3, 1)`-compressed subspace `S ≤ M_5(ℂ)` (`m = 3`) with
`dim â(S) = 2`: `a_1 ≡ a_2 ≡ 0`, canonical witnesses `Mf, Ma ∈ S`, and `(b_1, b_2)(S) = ℂ²`. -/
structure QuinticDimTwoStd (S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)) : Prop where
  std : CodimTwoStd (m := 3) S
  a1_zero : ∀ M ∈ S, M 1 3 = 0
  a2_zero : ∀ M ∈ S, M 2 3 = 0
  exists_Mf : ∃ Mf ∈ S, Mf 0 3 = 0 ∧ Mf 3 3 = 0 ∧ Mf 4 3 = 1
  exists_Ma : ∃ Ma ∈ S, Ma 0 3 = 1 ∧ Ma 4 3 = 0
  b12_surj : ∀ y : Fin 2 → ℂ, ∃ M ∈ S, M 1 4 = y 0 ∧ M 2 4 = y 1

lemma QuinticDimTwoStd.zero_TL {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hQ : QuinticDimTwoStd S) {M : Matrix (Fin 5) (Fin 5) ℂ} (hM : M ∈ S)
    {i j : Fin 5} (hi : i.val < 3) (hj : j.val < 3) : M i j = 0 :=
  hQ.std.zero_topLeft M hM ⟨i.val, hi⟩ ⟨j.val, hj⟩

lemma QuinticDimTwoStd.zero_BL {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hQ : QuinticDimTwoStd S) {M : Matrix (Fin 5) (Fin 5) ℂ} (hM : M ∈ S)
    {j : Fin 5} (hj : j.val < 3) : M 4 j = 0 :=
  hQ.std.zero_botLeft M hM ⟨j.val, hj⟩

lemma QuinticDimTwoStd.zero_of_coords {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hQ : QuinticDimTwoStd S) {M : Matrix (Fin 5) (Fin 5) ℂ} (hM : M ∈ S)
    (ha0 : M 0 3 = 0) (hb0 : M 0 4 = 0) (hb1 : M 1 4 = 0) (hb2 : M 2 4 = 0)
    (hv0 : M 3 0 = 0) (hv1 : M 3 1 = 0) (hv2 : M 3 2 = 0)
    (hc : M 3 3 = 0) (hd : M 3 4 = 0) (hf : M 4 3 = 0) (hg : M 4 4 = 0) : M = 0 :=
  Matrix.ext fun i j => by
    have hTL (r c : Fin 3) : M (castM r) (castM c) = 0 := hQ.std.zero_topLeft M hM r c
    have hBL (c : Fin 3) : M (idxE 3) (castM c) = 0 := hQ.std.zero_botLeft M hM c
    fin_cases i <;> fin_cases j
    · exact hTL 0 0
    · exact hTL 0 1
    · exact hTL 0 2
    · exact ha0
    · exact hb0
    · exact hTL 1 0
    · exact hTL 1 1
    · exact hTL 1 2
    · exact hQ.a1_zero M hM
    · exact hb1
    · exact hTL 2 0
    · exact hTL 2 1
    · exact hTL 2 2
    · exact hQ.a2_zero M hM
    · exact hb2
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hc
    · exact hd
    · exact hBL 0
    · exact hBL 1
    · exact hBL 2
    · exact hf
    · exact hg

lemma QuinticDimTwoStd.af_surj {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hQ : QuinticDimTwoStd S) (x y : ℂ) : ∃ M ∈ S, M 0 3 = x ∧ M 4 3 = y := by
  obtain ⟨Mf, hMfS, hMf0, _, hMf4⟩ := hQ.exists_Mf
  obtain ⟨Ma, hMaS, hMa0, hMa4⟩ := hQ.exists_Ma
  refine ⟨x • Ma + y • Mf, S.add_mem (S.smul_mem _ hMaS) (S.smul_mem _ hMfS), ?_, ?_⟩ <;>
    simp [hMf0, hMf4, hMa0, hMa4]

lemma QuinticDimTwoStd.v_surj_fin5 {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hQ : QuinticDimTwoStd S) (y : Fin 3 → ℂ) :
    ∃ M ∈ S, M 3 0 = y 0 ∧ M 3 1 = y 1 ∧ M 3 2 = y 2 := by
  obtain ⟨M, hMS, hMv⟩ := hQ.std.v_surj y
  exact ⟨M, hMS, congrFun hMv 0, congrFun hMv 1, congrFun hMv 2⟩

/-- In a `CodimTwoStd` subspace of `M_5(ℂ)` whose `a`-column vanishes in rows `1, 2`, the entries
`(1, 4)` and `(2, 4)` take every pair of values. -/
private lemma exists_b12_of_codimTwoStd_a12_zero {S₂ : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hStd2 : CodimTwoStd (m := 3) S₂) (ha12 : ∀ M ∈ S₂, M 1 3 = 0 ∧ M 2 3 = 0) :
    ∀ y : Fin 2 → ℂ, ∃ M ∈ S₂, M 1 4 = y 0 ∧ M 2 4 = y 1 := by
  let b12LM : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun M => ![M 1 4, M 2 4]
      map_add' := fun M N => funext fun i => by fin_cases i <;> simp
      map_smul' := fun c M => funext fun i => by fin_cases i <;> simp }
  have hTop : S₂.map b12LM = ⊤ := by
    by_contra hne
    obtain ⟨D, hDc⟩ := Submodule.exists_isCompl (S₂.map b12LM)
    have hDne : D ≠ ⊥ := fun h => hne (by rw [← top_le_iff, ← hDc.sup_eq_top, h, sup_bot_eq])
    obtain ⟨z₀, hz₀D, hz₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hDne
    let eD := Submodule.prodEquivOfIsCompl (S₂.map b12LM) D hDc
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, z₀ i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hz₀ne (funext h)
    let φ : (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
      LinearMap.proj i₀ ∘ₗ D.subtype ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ eD.symm.toLinearMap
    have hφ0 (x : Fin 2 → ℂ) (hx : x ∈ S₂.map b12LM) : φ x = 0 := by
      have heq : eD.symm x = (⟨x, hx⟩, 0) := by
        apply eD.injective; rw [eD.apply_symm_apply]
        change x = x + (0 : Fin 2 → ℂ); exact (add_zero x).symm
      simp [φ, heq]
    have hφz0 : φ z₀ = z₀ i₀ := by
      have heq : eD.symm z₀ = (0, ⟨z₀, hz₀D⟩) := by
        apply eD.injective; rw [eD.apply_symm_apply]
        change z₀ = (0 : Fin 2 → ℂ) + z₀; exact (zero_add z₀).symm
      simp [φ, heq]
    let w : Fin 3 → ℂ := ![0, φ (Pi.single 0 1), φ (Pi.single 1 1)]
    have hw0 : w = 0 := hStd2.ab_no_ann w fun M hMS => by
      refine ⟨?_, ?_⟩
      · simp [w, dotProduct, Fin.sum_univ_three, castM3_1, castM3_2, idxW3,
          (ha12 M hMS).1, (ha12 M hMS).2]
      · have hx : b12LM M = M 1 4 • (Pi.single 0 1 : Fin 2 → ℂ) +
            M 2 4 • (Pi.single 1 1 : Fin 2 → ℂ) := funext fun i => by fin_cases i <;> simp [b12LM]
        have h0 := hφ0 (b12LM M) (mem_map_of_mem hMS)
        rw [hx, map_add, map_smul, map_smul] at h0
        simpa [w, dotProduct, Fin.sum_univ_three, castM3_1, castM3_2, idxE3, mul_comm] using h0
    have hw1 : φ (Pi.single 0 1) = 0 := by simpa [w] using congrFun hw0 1
    have hw2 : φ (Pi.single 1 1) = 0 := by simpa [w] using congrFun hw0 2
    have hzEq : z₀ = z₀ 0 • (Pi.single 0 1 : Fin 2 → ℂ) + z₀ 1 • (Pi.single 1 1 : Fin 2 → ℂ) :=
      funext fun i => by fin_cases i <;> simp
    exact hi₀ (by rw [← hφz0, hzEq, map_add, map_smul, map_smul, hw1, hw2]; simp)
  intro y
  obtain ⟨M, hMS, hMy⟩ := mem_map.mp (hTop.symm ▸ Submodule.mem_top (x := y))
  exact ⟨M, hMS, by simpa [b12LM] using congrFun hMy 0, by simpa [b12LM] using congrFun hMy 1⟩

/-- Normalization for quintic `dim â(S) = 2`: a composition of shear and `GL_3(ℂ) ⊕ I_2`
conjugations sends any `CodimTwoStd` subspace `S ≤ M_5(ℂ)` with `dim â(S) = 2` into
`QuinticDimTwoStd`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_conj_quintic_dim_ahat_two_std
    {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hStd : CodimTwoStd (m := 3) S) (hDim2 : finrank ℂ (S.map (c2ahatLM 3)) = 2) :
    ∃ (P Pinv : Matrix (Fin 5) (Fin 5) ℂ) (h1 : P * Pinv = 1) (h2 : Pinv * P = 1),
      QuinticDimTwoStd (S.map (conjByMat P Pinv h1 h2).toAlgHom.toLinearMap) := by
  obtain ⟨Mf0, hMf0S, hMf0f⟩ := hStd.f_ne_zero
  let u : Fin 4 → ℂ := fun i =>
    if hi : (i : ℕ) < 3 then c2aLM 3 Mf0 ⟨i.val, hi⟩ else c2cLM 3 Mf0
  have hs1 := c2ShearMat_mul_neg u
  have hs2 := mul_eq_one_comm.mp hs1
  let cS := conjByMat (c2ShearMat u) (c2ShearMat (-u)) hs1 hs2
  let S₁ := S.map cS.toAlgHom.toLinearMap
  have hStd1 : CodimTwoStd (m := 3) S₁ := c2ShearConj_codimTwoStd hStd u
  have hDim1 : finrank ℂ (S₁.map (c2ahatLM 3)) = 2 :=
    (c2ShearConj_finrank_ahat hStd u).trans hDim2
  let Mf1 := cS Mf0
  have hMf1S : Mf1 ∈ S₁ := mem_map_of_mem hMf0S
  have hMf1f : c2fLM 3 Mf1 = 1 :=
    (c2ShearConj_entry u (fun r k hr => hStd.zero_left_ne_W hMf0S hr k)).2.2.1.trans hMf0f
  have hMf1a : c2aLM 3 Mf1 = 0 := funext fun i => by
    have he := (c2ShearConj_entry u (fun r k hr => hStd.zero_left_ne_W hMf0S hr k)).2.2.2.1 i
    change c2aLM 3 (c2ShearMat (-u) * Mf0 * c2ShearMat u) i = 0
    rw [he, hMf0f]; simp [u, i.isLt]
  have hMf1c : c2cLM 3 Mf1 = 0 := by
    have he := (c2ShearConj_entry u (fun r k hr => hStd.zero_left_ne_W hMf0S hr k)).2.2.2.2.2.1
    change c2cLM 3 (c2ShearMat (-u) * Mf0 * c2ShearMat u) = 0
    rw [he, hMf0f]; simp [u]
  have hA1dim : finrank ℂ (S₁.map (c2aLM 3)) = 1 := by
    let ι : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
      { toFun := fun x i => if hi : (i : ℕ) < 3 then x ⟨i.val, hi⟩ else 0
        map_add' := fun x y => funext fun i => by by_cases h : (i : ℕ) < 3 <;> simp [h]
        map_smul' := fun c x => funext fun i => by by_cases h : (i : ℕ) < 3 <;> simp [h] }
    have hιInj : Function.Injective ι := fun x y h => funext fun j => by
      simpa [ι, j.isLt] using congrFun h ⟨j.val, by omega⟩
    let e3 : Fin 4 → ℂ := Pi.single 3 1
    have he3Mem : e3 ∈ S₁.map (c2ahatLM 3) := ⟨Mf1, hMf1S, funext fun i => by
      fin_cases i
      · simpa [e3, c2ahatLM, castM3_0, idxW3] using congrFun hMf1a 0
      · simpa [e3, c2ahatLM, castM3_1, idxW3] using congrFun hMf1a 1
      · simpa [e3, c2ahatLM, castM3_2, idxW3] using congrFun hMf1a 2
      · simpa [e3, c2ahatLM, idxE3, idxW3] using hMf1f⟩
    have hSup : S₁.map (c2ahatLM 3) = (S₁.map (c2aLM 3)).map ι ⊔ Submodule.span ℂ {e3} := by
      refine le_antisymm ?_ (sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr he3Mem))
      · rintro _ ⟨M, hM, rfl⟩
        have hEq : c2ahatLM 3 M = ι (c2aLM 3 M) + c2fLM 3 M • e3 := funext fun i => by
          fin_cases i <;> simp [ι, e3, c2ahatLM, castM3_0, castM3_1, castM3_2]
        rw [hEq]
        exact Submodule.add_mem_sup (mem_map_of_mem (mem_map_of_mem hM))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
      · rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
        refine ⟨M - c2fLM 3 M • Mf1, S₁.sub_mem hM (S₁.smul_mem _ hMf1S), funext fun i => ?_⟩
        fin_cases i
        · simp [ι, c2ahatLM, castM3_0, idxW3, show Mf1 0 3 = 0 from congrFun hMf1a 0]
        · simp [ι, c2ahatLM, castM3_1, idxW3, show Mf1 1 3 = 0 from congrFun hMf1a 1]
        · simp [ι, c2ahatLM, castM3_2, idxW3, show Mf1 2 3 = 0 from congrFun hMf1a 2]
        · simp [ι, c2ahatLM, idxE3, idxW3, show Mf1 4 3 = 1 from hMf1f]
    have hDisj : Disjoint ((S₁.map (c2aLM 3)).map ι) (Submodule.span ℂ {e3}) := by
      rw [Submodule.disjoint_def]
      rintro v ⟨x, _, rfl⟩ hv2
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv2
      have h3 := congrFun hc 3
      simp only [Pi.smul_apply, smul_eq_mul, e3, Pi.single_eq_same, mul_one, ι,
        LinearMap.coe_mk, AddHom.coe_mk, show ¬((3 : Fin 4) : ℕ) < 3 by decide, ↓reduceDIte] at h3
      rw [← hc, h3, zero_smul]
    have he3Ne : e3 ≠ 0 := fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e3] using congrFun h 3)
    have hEq := Submodule.finrank_sup_add_finrank_inf_eq
      ((S₁.map (c2aLM 3)).map ι) (Submodule.span ℂ {e3})
    rw [← hSup, hDim1, hDisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton he3Ne,
      ← (Submodule.equivMapOfInjective ι hιInj _).finrank_eq] at hEq
    omega
  obtain ⟨v₀, hv₀Mem, hv₀Ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := S₁.map (c2aLM 3))
    (fun hb => by rw [hb, finrank_bot] at hA1dim; omega)
  obtain ⟨Ma0, hMa0S, hMa0a⟩ := mem_map.mp hv₀Mem
  let Ma1 := Ma0 - c2fLM 3 Ma0 • Mf1
  have hMa1S : Ma1 ∈ S₁ := S₁.sub_mem hMa0S (S₁.smul_mem _ hMf1S)
  have hMa1a : c2aLM 3 Ma1 = v₀ := by
    dsimp only [Ma1]; rw [map_sub, map_smul, hMf1a, smul_zero, sub_zero, hMa0a]
  have hMa1f : c2fLM 3 Ma1 = 0 := by
    dsimp only [Ma1]; rw [map_sub, map_smul, hMf1f]; simp
  obtain ⟨C, hCompl⟩ := Submodule.exists_isCompl (Submodule.span ℂ {v₀})
  have hCdim : finrank ℂ C = 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ {v₀}) C
    rw [hCompl.sup_eq_top, finrank_top, Module.finrank_fin_fun ℂ, hCompl.inf_eq_bot, finrank_bot,
      add_zero, finrank_span_singleton hv₀Ne] at h
    omega
  let bC := (Module.finBasis ℂ C).reindex (finCongr hCdim)
  let cols : Fin 3 → (Fin 3 → ℂ) := ![v₀, (bC 0 : Fin 3 → ℂ), (bC 1 : Fin 3 → ℂ)]
  have hColsLI : LinearIndependent ℂ cols := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hSum : c 0 • v₀ + (c 1 • (bC 0 : Fin 3 → ℂ) + c 2 • (bC 1 : Fin 3 → ℂ)) = 0 := by
      rw [Fin.sum_univ_three] at hc
      exact (add_assoc _ _ _).symm.trans hc
    have hInC : c 1 • (bC 0 : Fin 3 → ℂ) + c 2 • (bC 1 : Fin 3 → ℂ) ∈ C :=
      C.add_mem (C.smul_mem _ (bC 0).property) (C.smul_mem _ (bC 1).property)
    have hInV : c 0 • v₀ ∈ Submodule.span ℂ {v₀} :=
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hc0v : c 0 • v₀ = 0 := by
      have hNeg : c 0 • v₀ ∈ C := by
        rw [show c 0 • v₀ = -(c 1 • (bC 0 : Fin 3 → ℂ) + c 2 • (bC 1 : Fin 3 → ℂ)) from
          eq_neg_of_add_eq_zero_left hSum]
        exact C.neg_mem hInC
      exact (Submodule.mem_bot (R := ℂ)).mp (hCompl.inf_eq_bot ▸ ⟨hInV, hNeg⟩)
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hc0v).resolve_right hv₀Ne
    rw [hc0v, zero_add] at hSum
    have hC0 : c 1 • bC 0 + c 2 • bC 1 = 0 := Subtype.ext (by simpa using hSum)
    have hc12 := Fintype.linearIndependent_iff.mp bC.linearIndependent ![c 1, c 2]
      (by simpa [Fin.sum_univ_two] using hC0)
    intro i; fin_cases i
    · exact hc0
    · exact hc12 0
    · exact hc12 1
  let T : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => cols j i
  obtain ⟨⟨T', Tinv, hTTi, hTiT⟩, hTeq⟩ := Matrix.linearIndependent_col_iff_isUnit.mp hColsLI
  have hT' : T' = T := hTeq; subst hT'
  have hT0 : T *ᵥ Pi.single 0 1 = v₀ := funext fun i => by simp [T, cols, Function.swap]
  have hTinv_v0 : Tinv *ᵥ v₀ = Pi.single 0 1 := by
    rw [← hT0, Matrix.mulVec_mulVec, hTiT, Matrix.one_mulVec]
  have hb1 : c2BlockDiagMat T * c2BlockDiagMat Tinv = 1 := by
    rw [c2BlockDiagMat_mul, hTTi, c2BlockDiagMat_one]
  have hb2 : c2BlockDiagMat Tinv * c2BlockDiagMat T = 1 := by
    rw [c2BlockDiagMat_mul, hTiT, c2BlockDiagMat_one]
  let cB := conjByMat (c2BlockDiagMat T) (c2BlockDiagMat Tinv) hb1 hb2
  let S₂ := S₁.map cB.toAlgHom.toLinearMap
  have hStd2 : CodimTwoStd (m := 3) S₂ := c2BlockDiagConj_codimTwoStd hStd1 hTTi hTiT
  have hSpan1 : S₁.map (c2aLM 3) = Submodule.span ℂ {v₀} :=
    (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₀Mem)
      (by rw [finrank_span_singleton hv₀Ne, hA1dim])).symm
  have ha12 : ∀ M ∈ S₂, M 1 3 = 0 ∧ M 2 3 = 0 := by
    rintro _ ⟨M, hM, rfl⟩
    have haM : c2aLM 3 M ∈ Submodule.span ℂ {v₀} := hSpan1 ▸ mem_map_of_mem hM
    obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp haM
    have he := (c2BlockDiagConj_entry (T := T) (Tinv := Tinv) M
      (fun r k hr => hStd1.zero_left_ne_W hM hr k)).2.1
    change c2aLM 3 (cB M) = Tinv *ᵥ c2aLM 3 M at he
    rw [← hlam, Matrix.mulVec_smul, hTinv_v0] at he
    exact ⟨by simpa [castM3_1, idxW3] using congrFun he 1,
      by simpa [castM3_2, idxW3] using congrFun he 2⟩
  have hb12Surj := exists_b12_of_codimTwoStd_a12_zero hStd2 ha12
  let P := c2ShearMat u * c2BlockDiagMat T
  let Pinv := c2BlockDiagMat Tinv * c2ShearMat (-u)
  have hP1 : P * Pinv = 1 := by
    dsimp only [P, Pinv]
    calc c2ShearMat u * c2BlockDiagMat T * (c2BlockDiagMat Tinv * c2ShearMat (-u))
        = c2ShearMat u * (c2BlockDiagMat T * c2BlockDiagMat Tinv) * c2ShearMat (-u) := by
          simp [Matrix.mul_assoc]
      _ = 1 := by rw [hb1, Matrix.mul_one, hs1]
  have hP2 : Pinv * P = 1 := by
    dsimp only [P, Pinv]
    calc c2BlockDiagMat Tinv * c2ShearMat (-u) * (c2ShearMat u * c2BlockDiagMat T)
        = c2BlockDiagMat Tinv * (c2ShearMat (-u) * c2ShearMat u) * c2BlockDiagMat T := by
          simp [Matrix.mul_assoc]
      _ = 1 := by rw [hs2, Matrix.mul_one, hb2]
  have hS2eq : S.map (conjByMat P Pinv hP1 hP2).toAlgHom.toLinearMap = S₂ := by
    ext N; constructor
    · rintro ⟨M, hM, rfl⟩
      refine ⟨cS M, mem_map_of_mem hM, ?_⟩
      change c2BlockDiagMat Tinv * (c2ShearMat (-u) * M * c2ShearMat u) * c2BlockDiagMat T =
        Pinv * M * P
      simp [P, Pinv, Matrix.mul_assoc]
    · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
      refine ⟨M, hM, ?_⟩
      change Pinv * M * P =
        c2BlockDiagMat Tinv * (c2ShearMat (-u) * M * c2ShearMat u) * c2BlockDiagMat T
      simp [P, Pinv, Matrix.mul_assoc]
  refine ⟨P, Pinv, hP1, hP2, hS2eq.symm ▸ ⟨hStd2, fun M hM => (ha12 M hM).1,
    fun M hM => (ha12 M hM).2, ?_, ?_, hb12Surj⟩⟩
  · refine ⟨cB Mf1, mem_map_of_mem hMf1S, ?_, ?_, ?_⟩
    · have he := (c2BlockDiagConj_entry (T := T) (Tinv := Tinv) Mf1
        (fun r k hr => hStd1.zero_left_ne_W hMf1S hr k)).2.1
      change c2aLM 3 (cB Mf1) = Tinv *ᵥ c2aLM 3 Mf1 at he
      rw [hMf1a, Matrix.mulVec_zero] at he
      exact congrFun he 0
    · exact (c2BlockDiagConj_entry (T := T) (Tinv := Tinv) Mf1
        (fun r k hr => hStd1.zero_left_ne_W hMf1S hr k)).2.2.2.2.1.trans hMf1c
    · exact (c2BlockDiagConj_entry (T := T) (Tinv := Tinv) Mf1
        (fun r k hr => hStd1.zero_left_ne_W hMf1S hr k)).2.2.2.2.2.2.1.trans hMf1f
  · refine ⟨cB Ma1, mem_map_of_mem hMa1S, ?_, ?_⟩
    · have he := (c2BlockDiagConj_entry (T := T) (Tinv := Tinv) Ma1
        (fun r k hr => hStd1.zero_left_ne_W hMa1S hr k)).2.1
      change c2aLM 3 (cB Ma1) = Tinv *ᵥ c2aLM 3 Ma1 at he
      rw [hMa1a, hTinv_v0] at he
      simpa [castM3_0, idxW3] using congrFun he 0
    · exact (c2BlockDiagConj_entry (T := T) (Tinv := Tinv) Ma1
        (fun r k hr => hStd1.zero_left_ne_W hMa1S hr k)).2.2.2.2.2.2.1.trans hMa1f

/-- Left `5 × 3` projection of `M_5(ℂ)` onto the first three columns. -/
private def q5piL : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] Matrix (Fin 5) (Fin 3) ℂ where
  toFun M := M.submatrix id castM
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- In `QuinticDimTwoStd`, the vectors `M₁ q(M₂)` (`q` the column of index `3`) span a space of
dimension at least three. -/
private lemma three_le_finrank_span_mulVec_col_three
    {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)} (hQ : QuinticDimTwoStd S) :
    3 ≤ finrank ℂ (Submodule.span ℂ
      {w | ∃ M₁ ∈ S, ∃ M₂ ∈ S, w = M₁ *ᵥ (M₂ *ᵥ Pi.single 3 1)}) := by
  obtain ⟨Mf, hMfS, hMf0, hMfc, hMff⟩ := hQ.exists_Mf
  obtain ⟨Ma, hMaS, hMa0, hMaf⟩ := hQ.exists_Ma
  let qVec (M : Matrix (Fin 5) (Fin 5) ℂ) : Fin 5 → ℂ := M *ᵥ Pi.single 3 1
  let WS : Submodule ℂ (Fin 5 → ℂ) :=
    Submodule.span ℂ {w | ∃ M₁ ∈ S, ∃ M₂ ∈ S, w = M₁ *ᵥ qVec M₂}
  have hCol4 (M₁ : Matrix (Fin 5) (Fin 5) ℂ) :
      M₁ *ᵥ qVec Mf = M₁ *ᵥ Pi.single 4 1 := by
    have hqMf : qVec Mf = Pi.single 4 1 := funext fun i => by
      fin_cases i
      · simpa [qVec, Matrix.mulVec_single_one] using hMf0
      · simpa [qVec, Matrix.mulVec_single_one] using hQ.a1_zero Mf hMfS
      · simpa [qVec, Matrix.mulVec_single_one] using hQ.a2_zero Mf hMfS
      · simpa [qVec, Matrix.mulVec_single_one] using hMfc
      · simpa [qVec, Matrix.mulVec_single_one] using hMff
    rw [hqMf]
  change 3 ≤ finrank ℂ WS
  obtain ⟨A₁, hA1S, hA1b1, hA1b2⟩ := hQ.b12_surj ![1, 0]
  obtain ⟨A₂, hA2S, hA2b1, hA2b2⟩ := hQ.b12_surj ![0, 1]
  have hW1 : A₁ *ᵥ qVec Mf ∈ WS := Submodule.subset_span ⟨A₁, hA1S, Mf, hMfS, rfl⟩
  have hW2 : A₂ *ᵥ qVec Mf ∈ WS := Submodule.subset_span ⟨A₂, hA2S, Mf, hMfS, rfl⟩
  obtain ⟨w₃, hw₃WS, hw3_1, hw3_2, hw3_ne⟩ :
      ∃ w₃ ∈ WS, w₃ 1 = 0 ∧ w₃ 2 = 0 ∧ w₃ ≠ 0 := by
    have hqMa : qVec Ma = fun i => if i = 0 then 1 else if i = 3 then Ma 3 3 else 0 :=
      funext fun i => by
        fin_cases i
        · simpa [qVec, Matrix.mulVec_single_one] using hMa0
        · simpa [qVec, Matrix.mulVec_single_one] using hQ.a1_zero Ma hMaS
        · simpa [qVec, Matrix.mulVec_single_one] using hQ.a2_zero Ma hMaS
        · simp [qVec]
        · simpa [qVec, Matrix.mulVec_single_one] using hMaf
    by_cases hcMa : Ma 3 3 = 0
    · obtain ⟨B₀, hB0S, hB0v0, _, _⟩ := hQ.v_surj_fin5 ![1, 0, 0]
      refine ⟨B₀ *ᵥ qVec Ma, Submodule.subset_span ⟨B₀, hB0S, Ma, hMaS, rfl⟩, ?_, ?_, ?_⟩
      · simp [Matrix.mulVec, dotProduct, hqMa, hcMa,
          hQ.zero_TL hB0S (i := 1) (j := 0) (by decide) (by decide)]
      · simp [Matrix.mulVec, dotProduct, hqMa, hcMa,
          hQ.zero_TL hB0S (i := 2) (j := 0) (by decide) (by decide)]
      · intro h0; have h3 := congrFun h0 3
        simp [Matrix.mulVec, dotProduct, hqMa, hcMa, hB0v0] at h3
    · refine ⟨Ma *ᵥ qVec Ma, Submodule.subset_span ⟨Ma, hMaS, Ma, hMaS, rfl⟩, ?_, ?_, ?_⟩
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hqMa,
          hQ.zero_TL hMaS (i := 1) (j := 0) (by decide) (by decide), hQ.a1_zero Ma hMaS]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hqMa,
          hQ.zero_TL hMaS (i := 2) (j := 0) (by decide) (by decide), hQ.a2_zero Ma hMaS]
      · intro h0; exact hcMa (by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hqMa,
            hQ.zero_TL hMaS (i := 0) (j := 0) (by decide) (by decide), hMa0] using congrFun h0 0)
  let vecs : Fin 3 → (Fin 5 → ℂ) := ![A₁ *ᵥ qVec Mf, A₂ *ᵥ qVec Mf, w₃]
  have hLI : LinearIndependent ℂ vecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : c 0 = 0 := by
      have h := congrFun hc 1
      simpa [Fin.sum_univ_three, vecs, hCol4, Matrix.mulVec_single_one, hA1b1, hA2b1,
        hw3_1] using h
    have h2 : c 1 = 0 := by
      have h := congrFun hc 2
      simpa [Fin.sum_univ_three, vecs, hCol4, Matrix.mulVec_single_one, hA1b2, hA2b2,
        hw3_2] using h
    have h3 : c 2 • w₃ = 0 := by
      simpa [Fin.sum_univ_three, vecs, h1, h2] using hc
    have hc2 : c 2 = 0 := (smul_eq_zero.mp h3).resolve_right hw3_ne
    intro i; fin_cases i
    · exact h1
    · exact h2
    · exact hc2
  have hSpanLe : Submodule.span ℂ (Set.range vecs) ≤ WS :=
    Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact hW1
      · exact hW2
      · exact hw₃WS)
  calc 3 = Fintype.card (Fin 3) := (Fintype.card_fin 3).symm
    _ = finrank ℂ (Submodule.span ℂ (Set.range vecs)) := (finrank_span_eq_card hLI).symm
    _ ≤ finrank ℂ WS := Submodule.finrank_mono hSpanLe

/-- In `QuinticDimTwoStd`, if the vectors `M₁ q(M₂)` with one factor in `K ≤ S` span at most a
line, then the entry `(4, 3)` vanishes on `K`. -/
private lemma entry_four_three_eq_zero_of_finrank_le_one
    {S K : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)} (hQ : QuinticDimTwoStd S)
    (hWK1 : finrank ℂ (Submodule.span ℂ
      ({w | ∃ M₁ ∈ K, ∃ M₂ ∈ S, w = M₁ *ᵥ (M₂ *ᵥ Pi.single 3 1)} ∪
        {w | ∃ M₁ ∈ S, ∃ M₂ ∈ K, w = M₁ *ᵥ (M₂ *ᵥ Pi.single 3 1)})) ≤ 1) :
    ∀ M₂ ∈ K, M₂ 4 3 = 0 := fun M₂ hM2K => by
  let qVec (M : Matrix (Fin 5) (Fin 5) ℂ) : Fin 5 → ℂ := M *ᵥ Pi.single 3 1
  let WK : Submodule ℂ (Fin 5 → ℂ) :=
    Submodule.span ℂ ({w | ∃ M₁ ∈ K, ∃ M₂ ∈ S, w = M₁ *ᵥ qVec M₂} ∪
      {w | ∃ M₁ ∈ S, ∃ M₂ ∈ K, w = M₁ *ᵥ qVec M₂})
  change finrank ℂ WK ≤ 1 at hWK1
  by_contra hne
  obtain ⟨A₁, hA1S, hA1b1, hA1b2⟩ := hQ.b12_surj ![1, 0]
  obtain ⟨A₂, hA2S, hA2b1, hA2b2⟩ := hQ.b12_surj ![0, 1]
  let u₁ := A₁ *ᵥ qVec M₂
  let u₂ := A₂ *ᵥ qVec M₂
  have hu1 : u₁ ∈ WK := Submodule.subset_span (Or.inr ⟨A₁, hA1S, M₂, hM2K, rfl⟩)
  have hu2 : u₂ ∈ WK := Submodule.subset_span (Or.inr ⟨A₂, hA2S, M₂, hM2K, rfl⟩)
  have hu1_1 : u₁ 1 = M₂ 4 3 := by
    dsimp only [u₁, qVec]; rw [Matrix.mulVec_single_one]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      hQ.zero_TL hA1S (i := 1) (j := 0) (by decide) (by decide),
      hQ.zero_TL hA1S (i := 1) (j := 1) (by decide) (by decide),
      hQ.zero_TL hA1S (i := 1) (j := 2) (by decide) (by decide), hQ.a1_zero A₁ hA1S, hA1b1]
  have hu1_2 : u₁ 2 = 0 := by
    dsimp only [u₁, qVec]; rw [Matrix.mulVec_single_one]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      hQ.zero_TL hA1S (i := 2) (j := 0) (by decide) (by decide),
      hQ.zero_TL hA1S (i := 2) (j := 1) (by decide) (by decide),
      hQ.zero_TL hA1S (i := 2) (j := 2) (by decide) (by decide), hQ.a2_zero A₁ hA1S, hA1b2]
  have hu2_1 : u₂ 1 = 0 := by
    dsimp only [u₂, qVec]; rw [Matrix.mulVec_single_one]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      hQ.zero_TL hA2S (i := 1) (j := 0) (by decide) (by decide),
      hQ.zero_TL hA2S (i := 1) (j := 1) (by decide) (by decide),
      hQ.zero_TL hA2S (i := 1) (j := 2) (by decide) (by decide), hQ.a1_zero A₂ hA2S, hA2b1]
  have hu2_2 : u₂ 2 = M₂ 4 3 := by
    dsimp only [u₂, qVec]; rw [Matrix.mulVec_single_one]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      hQ.zero_TL hA2S (i := 2) (j := 0) (by decide) (by decide),
      hQ.zero_TL hA2S (i := 2) (j := 1) (by decide) (by decide),
      hQ.zero_TL hA2S (i := 2) (j := 2) (by decide) (by decide), hQ.a2_zero A₂ hA2S, hA2b2]
  have hLI : LinearIndependent ℂ ![u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : c 0 * M₂ 4 3 = 0 := by
      simpa [Fin.sum_univ_two, hu1_1, hu2_1] using congrFun hc 1
    have h2 : c 1 * M₂ 4 3 = 0 := by
      simpa [Fin.sum_univ_two, hu1_2, hu2_2] using congrFun hc 2
    intro i; fin_cases i
    · exact (mul_eq_zero.mp h1).resolve_right hne
    · exact (mul_eq_zero.mp h2).resolve_right hne
  have hGe2 : 2 ≤ finrank ℂ WK := by
    calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ = finrank ℂ (Submodule.span ℂ (Set.range ![u₁, u₂])) := (finrank_span_eq_card hLI).symm
      _ ≤ finrank ℂ WK := Submodule.finrank_mono (Submodule.span_le.mpr (by
        rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption))
  omega

/-- Dimension count closing the generic case of the quintic step-3 expansion. -/
private lemma quintic_dim_arith {b wK wS k : ℕ} (hWSge3 : 3 ≤ wS)
    (hKvpLe2 : wK ≤ 1 → k ≤ 2) (hKvpLe3 : k ≤ 3) (hUvle : b ≤ 3) (hWKle : wK ≤ wS)
    (hZero : ¬(wK = 0 ∧ b = 0)) :
    b + wK + k ≤ 3 * wK + (wS - wK) * b := by
  by_cases hw0 : wK = 0
  · have hk2 := hKvpLe2 (by omega)
    have hb1 : 1 ≤ b := by omega
    have hCast : ((b + 0 + k : ℕ) : ℤ) ≤ ((0 + wS * b : ℕ) : ℤ) := by
      push_cast; zify at hWSge3 hb1 hk2; nlinarith only [hWSge3, hb1, hk2]
    simp only [hw0, Nat.sub_zero, mul_zero]; exact_mod_cast hCast
  · by_cases hw1 : wK = 1
    · have hk2 := hKvpLe2 (by omega)
      have hCast : ((b + 1 + k : ℕ) : ℤ) ≤
          ((3 + (wS - 1) * b : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ wS)]
        zify at hWSge3 hk2; nlinarith only [hWSge3, hk2]
      simp only [hw1, mul_one]; exact_mod_cast hCast
    · by_cases hEq : wK = wS
      · simp only [hEq, Nat.sub_self, zero_mul, add_zero]; omega
      · have hDiff : 1 ≤ wS - wK := by omega
        have hMul : b ≤ (wS - wK) * b := Nat.le_mul_of_pos_left b (by omega)
        omega

/-- Step-3 expansion for quintic dimension-2 `â` subspaces (`S ≤ M_5(ℂ)` in `QuinticDimTwoStd`):
`dim K ≤ dim (wordExpand S K 3)` for every `K ≤ S`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem finrank_le_wordExpand_three_of_quinticDimTwoStd
    {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hIrred : ∀ U : Submodule ℂ (Fin 5 → ℂ),
      (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hQ : QuinticDimTwoStd S)
    {K : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)} (hKS : K ≤ S) :
    finrank ℂ K ≤ finrank ℂ (wordExpand S K 3) := by
  obtain ⟨Mf, hMfS, hMf0, hMfc, hMff⟩ := hQ.exists_Mf
  obtain ⟨Ma, hMaS, hMa0, hMaf⟩ := hQ.exists_Ma
  have hKSS : K * S * S ≤ wordExpand S K 3 := by
    rw [wordExpand_three, Submodule.add_eq_sup, Submodule.add_eq_sup, sq, ← mul_assoc]
    exact le_sup_right
  have hSKS : S * K * S ≤ wordExpand S K 3 := by
    rw [wordExpand_three, Submodule.add_eq_sup, Submodule.add_eq_sup]
    exact le_sup_of_le_left le_sup_right
  have hSSK : S * S * K ≤ wordExpand S K 3 := by
    rw [wordExpand_three, Submodule.add_eq_sup, Submodule.add_eq_sup, sq]
    exact le_sup_of_le_left le_sup_left
  have hPiL (M₁ M₂ M₃ : Matrix (Fin 5) (Fin 5) ℂ) (h3 : M₃ ∈ S) :
      q5piL (M₁ * M₂ * M₃) =
        Matrix.of fun r (c : Fin 3) => ((M₁ * M₂) *ᵥ Pi.single 3 1) r * c2vLM 3 M₃ c :=
    Matrix.ext fun r c => by
      change (M₁ * M₂ * M₃) r (castM c) = _
      have hCol : ∀ k : Fin 5, k ≠ 3 → M₃ k (castM c) = 0 := fun k hk =>
        hQ.std.zero_left_ne_W h3 hk c
      rw [Matrix.mul_apply, Finset.sum_eq_single (3 : Fin 5)
        (fun k _ hk => by rw [hCol k hk, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
      simp [idxW3]
  let T := (wordExpand S K 3).map q5piL
  have hTle : finrank ℂ T ≤ finrank ℂ (wordExpand S K 3) := Submodule.finrank_map_le _ _
  let qVec (M : Matrix (Fin 5) (Fin 5) ℂ) : Fin 5 → ℂ := M *ᵥ Pi.single 3 1
  let WS : Submodule ℂ (Fin 5 → ℂ) :=
    Submodule.span ℂ {w | ∃ M₁ ∈ S, ∃ M₂ ∈ S, w = M₁ *ᵥ qVec M₂}
  let WK : Submodule ℂ (Fin 5 → ℂ) :=
    Submodule.span ℂ ({w | ∃ M₁ ∈ K, ∃ M₂ ∈ S, w = M₁ *ᵥ qVec M₂} ∪
      {w | ∃ M₁ ∈ S, ∃ M₂ ∈ K, w = M₁ *ᵥ qVec M₂})
  have hWKleWS : WK ≤ WS := Submodule.span_mono (Set.union_subset
    (fun _ ⟨M₁, h1, M₂, h2, hw⟩ => ⟨M₁, hKS h1, M₂, h2, hw⟩)
    (fun _ ⟨M₁, h1, M₂, h2, hw⟩ => ⟨M₁, h1, M₂, hKS h2, hw⟩))
  have hCol4 (M₁ : Matrix (Fin 5) (Fin 5) ℂ) :
      M₁ *ᵥ qVec Mf = M₁ *ᵥ Pi.single 4 1 := by
    have hqMf : qVec Mf = Pi.single 4 1 := funext fun i => by
      fin_cases i
      · simpa [qVec, Matrix.mulVec_single_one] using hMf0
      · simpa [qVec, Matrix.mulVec_single_one] using hQ.a1_zero Mf hMfS
      · simpa [qVec, Matrix.mulVec_single_one] using hQ.a2_zero Mf hMfS
      · simpa [qVec, Matrix.mulVec_single_one] using hMfc
      · simpa [qVec, Matrix.mulVec_single_one] using hMff
    rw [hqMf]
  have hWSge3 : 3 ≤ finrank ℂ WS := three_le_finrank_span_mulVec_col_three hQ
  let Uv := K.map (c2vLM 3)
  have hOuterLe : 3 * finrank ℂ WK + (finrank ℂ WS - finrank ℂ WK) * finrank ℂ Uv ≤
      finrank ℂ T := by
    refine finrank_outer_add_compl_le (p := 5) (q := 3) hWKleWS Uv (U := T) (fun u hu v => ?_)
      (fun u hu v hv => ?_)
    · refine Submodule.span_induction ?_ (by
        have h0 : Matrix.of (fun r c => (0 : Fin 5 → ℂ) r * v c) = 0 :=
          Matrix.ext fun _ _ => zero_mul _
        rw [h0]; exact T.zero_mem) (fun x y _ _ hx hy => by
        have hEq : Matrix.of (fun r c => (x + y) r * v c) =
            Matrix.of (fun r c => x r * v c) + Matrix.of (fun r c => y r * v c) :=
          Matrix.ext fun _ _ => add_mul _ _ _
        rw [hEq]; exact T.add_mem hx hy) (fun a x _ hx => by
        have hEq : Matrix.of (fun r c => (a • x) r * v c) =
            a • Matrix.of (fun r c => x r * v c) :=
          Matrix.ext fun _ _ => mul_assoc _ _ _
        rw [hEq]; exact T.smul_mem a hx) hu
      rintro w (⟨M₁, h1, M₂, h2, rfl⟩ | ⟨M₁, h1, M₂, h2, rfl⟩)
      · obtain ⟨M₃, h3, h3v⟩ := hQ.std.v_surj v
        refine ⟨M₁ * M₂ * M₃, hKSS (mul_mem_mul (mul_mem_mul h1 h2) h3), ?_⟩
        rw [hPiL M₁ M₂ M₃ h3, h3v]
        ext r c; rw [Matrix.of_apply, Matrix.of_apply, Matrix.mulVec_mulVec]
      · obtain ⟨M₃, h3, h3v⟩ := hQ.std.v_surj v
        refine ⟨M₁ * M₂ * M₃, hSKS (mul_mem_mul (mul_mem_mul h1 h2) h3), ?_⟩
        rw [hPiL M₁ M₂ M₃ h3, h3v]
        ext r c; rw [Matrix.of_apply, Matrix.of_apply, Matrix.mulVec_mulVec]
    · obtain ⟨M₃, h3K, rfl⟩ := mem_map.mp hv
      refine Submodule.span_induction ?_ (by
        have h0 : Matrix.of (fun r c => (0 : Fin 5 → ℂ) r * c2vLM 3 M₃ c) = 0 :=
          Matrix.ext fun _ _ => zero_mul _
        rw [h0]; exact T.zero_mem) (fun x y _ _ hx hy => by
        have hEq : Matrix.of (fun r c => (x + y) r * c2vLM 3 M₃ c) =
            Matrix.of (fun r c => x r * c2vLM 3 M₃ c) +
            Matrix.of (fun r c => y r * c2vLM 3 M₃ c) :=
          Matrix.ext fun _ _ => add_mul _ _ _
        rw [hEq]; exact T.add_mem hx hy) (fun a x _ hx => by
        have hEq : Matrix.of (fun r c => (a • x) r * c2vLM 3 M₃ c) =
            a • Matrix.of (fun r c => x r * c2vLM 3 M₃ c) :=
          Matrix.ext fun _ _ => mul_assoc _ _ _
        rw [hEq]; exact T.smul_mem a hx) hu
      rintro w ⟨M₁, h1, M₂, h2, rfl⟩
      refine ⟨M₁ * M₂ * M₃, hSSK (mul_mem_mul (mul_mem_mul h1 h2) h3K), ?_⟩
      rw [hPiL M₁ M₂ M₃ (hKS h3K)]
      ext r c; rw [Matrix.of_apply, Matrix.of_apply, Matrix.mulVec_mulVec]
  let p4LM : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] (Fin 5 → ℂ) :=
    { toFun := fun M => M *ᵥ Pi.single 4 1
      map_add' := fun M N => Matrix.add_mulVec M N _
      map_smul' := fun c M => Matrix.smul_mulVec c M _ }
  have hp4Le : K.map p4LM ≤ WK := by
    rintro _ ⟨M, hMK, rfl⟩
    exact Submodule.subset_span (Or.inl ⟨M, hMK, Mf, hMfS, (hCol4 M).symm⟩)
  let vpLM : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] (Fin 3 → ℂ) × (Fin 5 → ℂ) := (c2vLM 3).prod p4LM
  let Kvp : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ) := K ⊓ ker vpLM
  let acfLM : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] ℂ × ℂ × ℂ :=
    { toFun := fun M => (M 0 3, M 3 3, M 4 3)
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  have hKvpinj : ∀ M ∈ Kvp, acfLM M = 0 → M = 0 := fun M ⟨hMK, hMvp⟩ h0 => by
    have hvp := mem_ker.mp hMvp
    have hv : c2vLM 3 M = 0 := congrArg Prod.fst hvp
    have hp : M *ᵥ Pi.single 4 1 = 0 := congrArg Prod.snd hvp
    exact hQ.zero_of_coords (hKS hMK) (congrArg Prod.fst h0)
      (by simpa [Matrix.mulVec_single_one] using congrFun hp 0)
      (by simpa [Matrix.mulVec_single_one] using congrFun hp 1)
      (by simpa [Matrix.mulVec_single_one] using congrFun hp 2)
      (congrFun hv 0) (congrFun hv 1) (congrFun hv 2)
      (congrArg (fun x => x.2.1) h0)
      (by simpa [Matrix.mulVec_single_one] using congrFun hp 3)
      (congrArg (fun x => x.2.2) h0)
      (by simpa [Matrix.mulVec_single_one] using congrFun hp 4)
  have hKvpLe3 : finrank ℂ Kvp ≤ 3 := by
    have hKer : Kvp ⊓ ker acfLM = ⊥ := eq_bot_iff.mpr fun M ⟨h1, h2⟩ =>
      hKvpinj M h1 (mem_ker.mp h2)
    have hrn := Submodule.finrank_map_add_finrank_inf_ker acfLM Kvp
    rw [hKer, finrank_bot, add_zero] at hrn
    calc finrank ℂ Kvp = finrank ℂ (Kvp.map acfLM) := hrn.symm
      _ ≤ finrank ℂ (ℂ × ℂ × ℂ) := Submodule.finrank_le _
      _ = 3 := by simp [Module.finrank_prod]
  have hKvpLe2 : finrank ℂ WK ≤ 1 → finrank ℂ Kvp ≤ 2 := fun hWK1 => by
    have hf0 := entry_four_three_eq_zero_of_finrank_le_one hQ hWK1
    let acLM : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] ℂ × ℂ :=
      { toFun := fun M => (M 0 3, M 3 3)
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp }
    have hKer : Kvp ⊓ ker acLM = ⊥ := eq_bot_iff.mpr fun M ⟨h1, h2⟩ => by
      have h2' : (M 0 3, M 3 3) = ((0 : ℂ), (0 : ℂ)) := mem_ker.mp h2
      have ha : M 0 3 = 0 := congrArg Prod.fst h2'
      have hc : M 3 3 = 0 := congrArg Prod.snd h2'
      exact hKvpinj M h1 (Prod.ext ha (Prod.ext hc (hf0 M h1.1)))
    have hrn := Submodule.finrank_map_add_finrank_inf_ker acLM Kvp
    rw [hKer, finrank_bot, add_zero] at hrn
    calc finrank ℂ Kvp = finrank ℂ (Kvp.map acLM) := hrn.symm
      _ ≤ finrank ℂ (ℂ × ℂ) := Submodule.finrank_le _
      _ = 2 := by simp [Module.finrank_prod]
  have hKrn : finrank ℂ K ≤ finrank ℂ Uv + finrank ℂ WK + finrank ℂ Kvp := by
    have hrn := Submodule.finrank_map_add_finrank_inf_ker vpLM K
    have hMapLe : K.map vpLM ≤ Uv.prod WK := by
      rintro _ ⟨M, hMK, rfl⟩; exact ⟨mem_map_of_mem hMK, hp4Le (mem_map_of_mem hMK)⟩
    have hProdDim : finrank ℂ (Uv.prod WK : Submodule ℂ _) = finrank ℂ Uv + finrank ℂ WK := by
      let e : (Uv × WK) ≃ₗ[ℂ] (Uv.prod WK : Submodule ℂ _) :=
        { toFun := fun p => ⟨(p.1.val, p.2.val), p.1.property, p.2.property⟩
          invFun := fun x => (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl }
      rw [← e.finrank_eq, Module.finrank_prod]
    have hDimLe := Submodule.finrank_mono hMapLe
    rw [hProdDim] at hDimLe
    dsimp only [Kvp]; omega
  have hUvle : finrank ℂ Uv ≤ 3 :=
    (Submodule.finrank_le _).trans (Module.finrank_fin_fun ℂ).le
  have hWKle : finrank ℂ WK ≤ finrank ℂ WS := Submodule.finrank_mono hWKleWS
  by_cases hZero : finrank ℂ WK = 0 ∧ finrank ℂ Uv = 0
  · have hK2 : finrank ℂ K ≤ 2 := by
      have hk := hKvpLe2 (by omega); omega
    rcases (by omega : finrank ℂ K = 0 ∨ finrank ℂ K = 1 ∨ finrank ℂ K = 2) with h0 | h1 | h2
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
  · have hArith := quintic_dim_arith hWSge3 hKvpLe2 hKvpLe3 hUvle hWKle hZero
    omega

/-- Reordered `(2 + 3)` permutation `Fin 2 ⊕ Fin 3 ≃ Fin 5` mapping `inl (0, 1)` to `(1, 2)` and
`inr (0, 1, 2)` to `(0, 3, 4)`. -/
def q23Perm : Fin 2 ⊕ Fin 3 ≃ Fin 5 where
  toFun x := match x with
    | Sum.inl i => if i = 0 then 1 else 2
    | Sum.inr j => if j = 0 then 0 else if j = 1 then 3 else 4
  invFun k :=
    if k = 0 then Sum.inr 0 else if k = 1 then Sum.inl 0
    else if k = 2 then Sum.inl 1 else if k = 3 then Sum.inr 1 else Sum.inr 2
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv k := by fin_cases k <;> rfl

@[simp] lemma q23Perm_inr0 : q23Perm (Sum.inr 0) = 0 := rfl
@[simp] lemma q23Perm_inr1 : q23Perm (Sum.inr 1) = 3 := rfl
@[simp] lemma q23Perm_inr2 : q23Perm (Sum.inr 2) = 4 := rfl

/-- Unitriangular left row gauge on `M_5(ℂ)` subtracting `r0 k • row (k+1)` from row `0`,
`r3 k • row (k+1)` from row `3`, and `r4 k • row (k+1)` from row `4`. -/
noncomputable def q23LeftOp (r0 r3 r4 : Fin 2 → ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0
    (Matrix.of fun (i : Fin 3) (j : Fin 2) =>
      if i = 0 then -r0 j else if i = 1 then -r3 j else -r4 j)
    (1 : Matrix (Fin 3) (Fin 3) ℂ)).submatrix q23Perm.symm q23Perm.symm

lemma q23LeftOp_mul_apply (r0 r3 r4 : Fin 2 → ℂ) (Z : Matrix (Fin 5) (Fin 5) ℂ) (j : Fin 5) :
    (q23LeftOp r0 r3 r4 * Z) 1 j = Z 1 j ∧
    (q23LeftOp r0 r3 r4 * Z) 2 j = Z 2 j ∧
    (q23LeftOp r0 r3 r4 * Z) 0 j = Z 0 j - r0 0 * Z 1 j - r0 1 * Z 2 j ∧
    (q23LeftOp r0 r3 r4 * Z) 3 j = Z 3 j - r3 0 * Z 1 j - r3 1 * Z 2 j ∧
    (q23LeftOp r0 r3 r4 * Z) 4 j = Z 4 j - r4 0 * Z 1 j - r4 1 * Z 2 j := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [q23LeftOp, q23Perm, Matrix.mul_apply, Fin.sum_univ_five]
  all_goals ring

end Matrix
