/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoCompressedNormForm
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.PiTensorProduct
import TNLean.MPS.FundamentalTheorem.Refinement.MultiThreeBlockRootRank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# Step-2 word expansion for `(m, 1)`-compressed subspaces in `M_{m+2}(ℂ)`

Proves the general outer-product dimension bound and step-2 word expansion for `(m, 1)`-compressed
subspaces in standard normal form `CodimTwoStd` (`m ≥ 2`, i.e. `d = m + 2 ≥ 4`), feeding the
Theorem 4.1 development for de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029,
Theorem 4.1, lines 715--818:

1. `Matrix.finrank_outer_add_compl_le`: dimension lower bound for sums of rank-1 outer products
   `Q₁ ⊗ ℂ^q + Q₂ ⊗ V` inside `M_{p × q}(ℂ)`.
2. `Matrix.finrank_le_mul_add_mul_of_codimTwoStd`: step-2 word expansion
   `dim K ≤ dim (S * K + K * S)` for every `K ≤ S` whenever `m ≥ 2` and `CodimTwoStd S`.
3. `Matrix.finrank_le_mul_add_mul_of_compressed_codimTwo`: step-2 word expansion for every
   irreducible `(m, 1)`-compressed subspace `S ≤ M_{m+2}(ℂ)` (`m ≥ 2`).

**Scope restriction (codimension-2 `(m, 1)`-compressed step-2 expansion):**
Establishes step-2 word expansion for irreducible `(m, 1)`-compressed subspaces (`m ≥ 2`, `d ≥ 4`);
see `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (finrank_mono mem_map_of_mem mul_mem_mul mem_sup_left mem_sup_right)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators

namespace Matrix

/-- Dimension lower bound for sums of rank-1 outer products in `M_{p × q}(ℂ)`: if `U` contains
`Q₁ ⊗ ℂ^q` and `Q₂ ⊗ V` with `Q₁ ≤ Q₂`, then `q dim Q₁ + (dim Q₂ - dim Q₁) dim V ≤ dim U`.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem finrank_outer_add_compl_le {p q : ℕ}
    {Q₁ Q₂ : Submodule ℂ (Fin p → ℂ)} (hQ : Q₁ ≤ Q₂) (V : Submodule ℂ (Fin q → ℂ))
    {U : Submodule ℂ (Matrix (Fin p) (Fin q) ℂ)}
    (h1 : ∀ u ∈ Q₁, ∀ w : Fin q → ℂ, Matrix.of (fun i j => u i * w j) ∈ U)
    (h2 : ∀ u ∈ Q₂, ∀ w ∈ V, Matrix.of (fun i j => u i * w j) ∈ U) :
    q * finrank ℂ Q₁ + (finrank ℂ Q₂ - finrank ℂ Q₁) * finrank ℂ V ≤ finrank ℂ U := by
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (Q₁.comap Q₂.subtype)
  let C : Submodule ℂ (Fin p → ℂ) := C'.map Q₂.subtype
  have hCle : C ≤ Q₂ := Submodule.map_le_iff_le_comap.mpr fun _ _ => by simp
  have hDisjQC : Q₁ ⊓ C = ⊥ := (Submodule.eq_bot_iff _).mpr fun x ⟨hx1, ⟨y, hyC, hyeq⟩⟩ => by
    have hy1 : y ∈ Q₁.comap Q₂.subtype := by simpa [Submodule.mem_comap, hyeq] using hx1
    have hy0 : y = 0 := (Submodule.mem_bot (R := ℂ)).mp (hC'.inf_eq_bot ▸ ⟨hy1, hyC⟩)
    rw [← hyeq, hy0, LinearMap.map_zero]
  have hSupQC : Q₁ ⊔ C = Q₂ := le_antisymm (sup_le hQ hCle) fun x hx2 => by
    obtain ⟨u, hu1, v, hvC, huv⟩ :=
      Submodule.mem_sup.mp (hC'.sup_eq_top ▸ Submodule.mem_top (x := (⟨x, hx2⟩ : Q₂)))
    exact Submodule.mem_sup.mpr ⟨u.val, hu1, v.val, ⟨v, hvC, rfl⟩, congrArg Subtype.val huv⟩
  have hCdim : finrank ℂ C = finrank ℂ Q₂ - finrank ℂ Q₁ := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq Q₁ C
    rw [hSupQC, hDisjQC, finrank_bot, add_zero] at hs; exact Nat.eq_sub_of_add_eq' hs.symm
  let A : Submodule ℂ (Matrix (Fin p) (Fin q) ℂ) :=
    ⟨⟨⟨{Z | ∀ j : Fin q, (fun i => Z i j) ∈ Q₁}, fun a b j => Q₁.add_mem (a j) (b j)⟩,
      fun _ => Q₁.zero_mem⟩, fun c _ hZ j => Q₁.smul_mem c (hZ j)⟩
  let B : Submodule ℂ (Matrix (Fin p) (Fin q) ℂ) :=
    ⟨⟨⟨{Z | ∀ j : Fin q, (fun i => Z i j) ∈ C}, fun a b j => C.add_mem (a j) (b j)⟩,
      fun _ => C.zero_mem⟩, fun c _ hZ j => C.smul_mem c (hZ j)⟩
  have hAleU : A ≤ U := fun Z hZ => by
    rw [show Z = ∑ j : Fin q, Matrix.of (fun i k => Z i j * (Pi.single j (1 : ℂ) : Fin q → ℂ) k)
      from Matrix.ext fun i k => by simp [Matrix.sum_apply, Pi.single_apply]]
    exact Submodule.sum_mem U fun j _ => h1 _ (hZ j) (Pi.single j 1)
  have hAdim : finrank ℂ A = q * finrank ℂ Q₁ := by
    let e : A ≃ₗ[ℂ] (Fin q → Q₁) :=
      ⟨⟨⟨fun Z j => ⟨fun i => Z.val i j, Z.property j⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
       fun f => ⟨Matrix.of fun i j => (f j).val i, fun j => (f j).property⟩,
       fun Z => Subtype.ext (Matrix.ext fun _ _ => rfl), fun _ => funext fun _ => Subtype.ext rfl⟩
    rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  let bC := Module.finBasisOfFinrankEq ℂ C rfl
  let bV := Module.finBasisOfFinrankEq ℂ V rfl
  let φ : (Fin (finrank ℂ C) × Fin (finrank ℂ V) → ℂ) →ₗ[ℂ] Matrix (Fin p) (Fin q) ℂ :=
    ⟨⟨fun c => ∑ a : Fin (finrank ℂ C), ∑ b : Fin (finrank ℂ V),
        c (a, b) • Matrix.of (fun i j => (bC a : Fin p → ℂ) i * (bV b : Fin q → ℂ) j),
      fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩,
     fun r x => by simp only [Pi.smul_apply, smul_assoc, Finset.smul_sum, RingHom.id_apply]⟩
  have hφInj : Function.Injective φ := LinearMap.ker_eq_bot.mp <|
    (Submodule.eq_bot_iff _).mpr fun c hc => funext fun ⟨a, b⟩ => by
      have h0 : φ c = 0 := mem_ker.mp hc
      have hcol (j : Fin q) : ∑ a' : Fin (finrank ℂ C),
          (∑ b' : Fin (finrank ℂ V), c (a', b') * (bV b' : Fin q → ℂ) j) •
          (bC a' : Fin p → ℂ) = 0 := funext fun i => by
        have hij : ∑ a', ∑ b',
            c (a', b') * ((bC a' : Fin p → ℂ) i * (bV b' : Fin q → ℂ) j) = 0 := by
          simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
            Matrix.of_apply, smul_eq_mul, Matrix.zero_apply] using
            congrFun (congrFun h0 i) j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Pi.zero_apply]
        rw [← hij]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have hvec : ∑ b' : Fin (finrank ℂ V), c (a, b') • (bV b' : Fin q → ℂ) = 0 :=
        funext fun j => by
        simpa [Finset.sum_apply, smul_eq_mul] using Fintype.linearIndependent_iff.mp
          (bC.linearIndependent.map' C.subtype (Submodule.ker_subtype C)) _ (hcol j) a
      exact Fintype.linearIndependent_iff.mp
        (bV.linearIndependent.map' V.subtype (Submodule.ker_subtype V)) _ hvec b
  have hφLeB : range φ ≤ B := by
    rintro _ ⟨c, rfl⟩ j
    have hEq : (fun i => (φ c) i j) =
        ∑ a, (∑ b, c (a, b) * (bV b : Fin q → ℂ) j) • (bC a : Fin p → ℂ) := funext fun i => by
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    change (fun i => (φ c) i j) ∈ C
    rw [hEq]; exact Submodule.sum_mem C fun a _ => C.smul_mem _ (bC a).property
  have hφLeU : range φ ≤ U := by
    rintro _ ⟨c, rfl⟩
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    exact Submodule.sum_mem U fun a _ => Submodule.sum_mem U fun b _ =>
      U.smul_mem _ (h2 _ (hCle (bC a).property) _ (bV b).property)
  have hDisjAB : A ⊓ range φ = ⊥ := (Submodule.eq_bot_iff _).mpr fun Z ⟨hZA, hZφ⟩ =>
    Matrix.ext fun i j => by
      have hcol : (fun k => Z k j) ∈ Q₁ ⊓ C := ⟨hZA j, hφLeB hZφ j⟩
      rw [hDisjQC, Submodule.mem_bot] at hcol; exact congrFun hcol i
  have hs := Submodule.finrank_sup_add_finrank_inf_eq A (range φ)
  rw [hDisjAB, finrank_bot, add_zero, hAdim, LinearMap.finrank_range_of_inj hφInj,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hs
  rw [← hCdim, ← hs]; exact finrank_mono (sup_le hAleU hφLeU)

private theorem finrank_le_mul_add_mul_of_sq_one_codimTwo {m : ℕ}
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)} (hStd : CodimTwoStd S)
    (ha0 : ∀ M ∈ S, c2aLM m M = 0) (hc0 : ∀ M ∈ S, c2cLM m M = 0)
    {K : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)} (hKS : K ≤ S) :
    finrank ℂ K ≤
      finrank ℂ (S * K + K * S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)) := by
  obtain ⟨Mf, hMfS, hMf1⟩ := hStd.f_ne_zero
  have hMf1' : Mf (idxE m) (idxW m) = 1 := hMf1
  let T : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) := S * K + K * S
  let Kv := K ⊓ ker (c2vLM m); let K0 := Kv ⊓ ker (c2fLM m)
  have hKrn := Submodule.finrank_map_add_finrank_inf_ker (c2vLM m) K
  have hKvrn := Submodule.finrank_map_add_finrank_inf_ker (c2fLM m) Kv
  have hTrn := Submodule.finrank_map_add_finrank_inf_ker (c2piL m) T
  have hqZero (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hM : M ∈ S) {i : Fin (m + 2)}
      (hi : i ≠ idxE m) : M i (idxW m) = 0 := by
    rcases (by omega : (i : ℕ) < m ∨ (i : ℕ) = m ∨ (i : ℕ) = m + 1) with h1 | h2 | h3
    · rw [show i = castM ⟨i.val, h1⟩ from Fin.ext rfl]; exact congrFun (ha0 M hM) ⟨i.val, h1⟩
    · rw [show i = idxW m from Fin.ext h2]; exact hc0 M hM
    · exact absurd (Fin.ext h3) hi
  have hMulW (X M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hM : M ∈ S) (i : Fin (m + 2)) :
      (X * M) i (idxW m) = X i (idxE m) * c2fLM m M := by
    simp only [Matrix.mul_apply, sum_fin_add_two, show M (idxW m) (idxW m) = 0 from hc0 M hM,
      mul_zero, add_zero, c2fLM_apply]
    rw [Finset.sum_eq_zero fun k _ => by
      rw [show M (castM k) (idxW m) = 0 from congrFun (ha0 M hM) k, mul_zero], zero_add]
  have hVle : finrank ℂ (K.map (c2vLM m)) ≤ finrank ℂ (T.map (c2piL m)) := by
    let emb : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin (m + 2)) (Fin m) ℂ :=
      ⟨⟨fun w => Matrix.of fun i j => c2qLM m Mf i * w j,
        fun _ _ => Matrix.ext fun _ _ => by simp [mul_add]⟩,
       fun _ _ => Matrix.ext fun _ _ => by simp [mul_left_comm]⟩
    have hInj : Function.Injective emb := fun x y hxy => funext fun j => by
      simpa [emb, hMf1'] using congrFun (congrFun hxy (idxE m)) j
    rw [(Submodule.equivMapOfInjective emb hInj (K.map (c2vLM m))).finrank_eq]
    refine finrank_mono ?_; rintro _ ⟨_, ⟨N, hNK, rfl⟩, rfl⟩
    exact ⟨Mf * N, mem_sup_left (mul_mem_mul hMfS hNK), hStd.c2piL_mul Mf (hKS hNK)⟩
  have hP0inj : Function.Injective ((c2pLM m).comp K0.subtype) := fun A B hAB =>
    Subtype.ext <| Matrix.ext fun i j => by
      rcases (by omega : (j : ℕ) < m ∨ (j : ℕ) = m ∨ (j : ℕ) = m + 1) with h1 | h2 | h3
      · rw [show j = castM ⟨j.val, h1⟩ from Fin.ext rfl]
        by_cases hiW : i = idxW m
        · subst hiW
          exact (congrFun (mem_ker.mp A.property.1.2) ⟨j.val, h1⟩).trans
            (congrFun (mem_ker.mp B.property.1.2) ⟨j.val, h1⟩).symm
        · rw [hStd.zero_left_ne_W (hKS A.property.1.1) hiW, hStd.zero_left_ne_W
            (hKS B.property.1.1) hiW]
      · rw [show j = idxW m from Fin.ext h2]
        by_cases hiE : i = idxE m
        · subst hiE; exact (mem_ker.mp A.property.2).trans (mem_ker.mp B.property.2).symm
        · rw [hqZero A.val (hKS A.property.1.1) hiE, hqZero B.val (hKS B.property.1.1) hiE]
      · exact (show j = idxE m from Fin.ext h3) ▸ congrFun hAB i
  have hP0dim : finrank ℂ K0 = finrank ℂ (K0.map (c2pLM m)) := by
    rw [← show range ((c2pLM m).comp K0.subtype) = K0.map (c2pLM m) by
        rw [LinearMap.range_comp, K0.range_subtype], LinearMap.finrank_range_of_inj hP0inj]
  have hFdim : finrank ℂ (Kv.map (c2fLM m)) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (Kv.map (c2fLM m))
  have hKerLe : finrank ℂ Kv ≤ finrank ℂ (T ⊓ ker (c2piL m) : Submodule ℂ _) := by
    rcases (by omega : finrank ℂ (Kv.map (c2fLM m)) = 0 ∨ finrank ℂ (Kv.map (c2fLM m)) = 1) with
      hf0 | hf1
    · have hMulInj : Function.Injective ((LinearMap.mulRight ℂ Mf).comp K0.subtype) :=
        fun A B hAB => hP0inj <| funext fun i => by
          have h := congrFun (congrFun hAB i) (idxW m)
          change (A.val * Mf) i (idxW m) = (B.val * Mf) i (idxW m) at h
          rw [hMulW A.val Mf hMfS i, hMulW B.val Mf hMfS i, hMf1, mul_one, mul_one] at h; exact h
      have hMulLe : K0.map (LinearMap.mulRight ℂ Mf) ≤ (T ⊓ ker (c2piL m) : Submodule ℂ _) := by
        rintro _ ⟨N, hN0, rfl⟩
        refine ⟨mem_sup_right (mul_mem_mul hN0.1.1 hMfS), mem_ker.mpr ?_⟩
        change c2piL m (N * Mf) = 0; rw [hStd.c2piL_mul N hMfS]; ext i j
        by_cases hiE : i = idxE m
        · subst hiE; simp [show N (idxE m) (idxW m) = 0 from mem_ker.mp hN0.2]
        · simp [hqZero N (hKS hN0.1.1) hiE]
      have hK0le : finrank ℂ K0 ≤ finrank ℂ (T ⊓ ker (c2piL m) : Submodule ℂ _) := by
        rw [← LinearMap.finrank_range_of_inj hMulInj, LinearMap.range_comp, K0.range_subtype]
        exact finrank_mono hMulLe
      dsimp only [K0] at hK0le; omega
    · obtain ⟨_, ⟨Nf, hNfKv, hNf1'⟩, _⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (p := Kv.map (c2fLM m)) fun hb => by rw [hb, finrank_bot] at hf1; omega
      let Nf1 := (c2fLM m Nf)⁻¹ • Nf
      have hNf1Kv : Nf1 ∈ Kv := Kv.smul_mem _ hNfKv
      have hNf1f : c2fLM m Nf1 = 1 := by
        have hne : c2fLM m Nf ≠ 0 := by rwa [hNf1']
        change (c2fLM m Nf)⁻¹ * c2fLM m Nf = 1; exact inv_mul_cancel₀ hne
      have hPsLe : S.map (c2pLM m) ≤ (T ⊓ ker (c2piL m) : Submodule ℂ _).map (c2qLM m) := by
        rintro _ ⟨M, hMS, rfl⟩
        refine ⟨M * Nf1, ⟨mem_sup_left (mul_mem_mul hMS hNf1Kv.1), mem_ker.mpr ?_⟩,
          funext fun i => ?_⟩
        · rw [hStd.c2piL_mul M (hKS hNf1Kv.1), mem_ker.mp hNf1Kv.2]; ext r c; simp
        · change (M * Nf1) i (idxW m) = M i (idxE m)
          rw [hMulW M Nf1 (hKS hNf1Kv.1) i, hNf1f, mul_one]
      have hK0leS : K0.map (c2pLM m) ≤ S.map (c2pLM m) :=
        Submodule.map_mono (inf_le_left.trans (inf_le_left.trans hKS))
      have hDimLe := finrank_mono hK0leS
      by_cases hStrict : finrank ℂ (K0.map (c2pLM m)) < finrank ℂ (S.map (c2pLM m))
      · have h1 := (finrank_mono hPsLe).trans (Submodule.finrank_map_le (c2qLM m)
          (T ⊓ ker (c2piL m) : Submodule ℂ _))
        dsimp only [K0] at hP0dim hStrict; omega
      · have hEqP : K0.map (c2pLM m) = S.map (c2pLM m) :=
          Submodule.eq_of_le_of_finrank_eq hK0leS (by omega)
        have hPsNe : S.map (c2pLM m) ≠ ⊥ := fun hbot => (one_ne_zero : (1 : ℂ) ≠ 0) (by
          have h0 := hStd.no_right_ker (Pi.single (idxE m) 1) fun M hM => funext fun i => by
            have hp0 : c2pLM m M = 0 :=
              (Submodule.mem_bot (R := ℂ)).mp (hbot ▸ mem_map_of_mem hM)
            simpa [Matrix.mulVec_single_one] using congrFun hp0 i
          simpa using congrFun h0 (idxE m))
        obtain ⟨_, ⟨N0, hN0, rfl⟩, hpN0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (p := K0.map (c2pLM m)) (hEqP.symm ▸ hPsNe)
        obtain ⟨M0, hM0S, hM0p⟩ : ∃ M0 ∈ S, M0 *ᵥ c2pLM m N0 ≠ 0 := by
          by_contra h; push Not at h; exact hpN0 (hStd.no_right_ker _ h)
        have hMem : M0 * N0 ∈ (T ⊓ ker (c2piL m) : Submodule ℂ _) ⊓ ker (c2qLM m) := by
          refine ⟨⟨mem_sup_left (mul_mem_mul hM0S hN0.1.1), mem_ker.mpr ?_⟩, mem_ker.mpr ?_⟩
          · rw [hStd.c2piL_mul M0 (hKS hN0.1.1), mem_ker.mp hN0.1.2]; ext r c; simp
          · ext i; change (M0 * N0) i (idxW m) = 0
            rw [hMulW M0 N0 (hKS hN0.1.1) i, mem_ker.mp hN0.2, mul_zero]
        have hNe : M0 * N0 ≠ 0 := fun h0 => hM0p (funext fun i => by
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, c2pLM_apply] using
            congrFun (congrFun h0 i) (idxE m))
        have hKerPos : 1 ≤ finrank ℂ ((T ⊓ ker (c2piL m) : Submodule ℂ _) ⊓ ker (c2qLM m) :
            Submodule ℂ _) := Nat.pos_of_ne_zero fun h0 => hNe ((Submodule.mem_bot (R := ℂ)).mp
          (Submodule.finrank_eq_zero.mp h0 ▸ hMem))
        have hQrn := Submodule.finrank_map_add_finrank_inf_ker (c2qLM m)
          (T ⊓ ker (c2piL m) : Submodule ℂ _)
        have hMapGe := finrank_mono hPsLe
        dsimp only [K0] at hP0dim hDimLe; omega
  have hKeq : finrank ℂ K = finrank ℂ (K.map (c2vLM m)) + finrank ℂ Kv := hKrn.symm
  have hTeq : finrank ℂ T = finrank ℂ (T.map (c2piL m)) +
      finrank ℂ (T ⊓ ker (c2piL m) : Submodule ℂ _) := hTrn.symm
  change finrank ℂ K ≤ finrank ℂ T; rw [hKeq, hTeq]; omega

/-- **Step-2 expansion for `CodimTwoStd` (`m ≥ 2`)**: for every subspace `S ≤ M_{m+2}(ℂ)` in
standard `(m, 1)`-compressed normal form (`m ≥ 2`) and every `K ≤ S`,
`dim K ≤ dim (S * K + K * S)`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem finrank_le_mul_add_mul_of_codimTwoStd {m : ℕ} (hm : 2 ≤ m)
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)} (hStd : CodimTwoStd S)
    {K : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)} (hKS : K ≤ S) :
    finrank ℂ K ≤
      finrank ℂ (S * K + K * S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)) := by
  obtain ⟨Mf, hMfS, hMf1⟩ := hStd.f_ne_zero
  have hMf1' : Mf (idxE m) (idxW m) = 1 := hMf1
  have hSqPos : 1 ≤ finrank ℂ (S.map (c2qLM m)) := Nat.pos_of_ne_zero fun h0 =>
    (one_ne_zero : (1 : ℂ) ≠ 0) (by
      have h := (Submodule.mem_bot (R := ℂ)).mp
        (Submodule.finrank_eq_zero.mp h0 ▸ mem_map_of_mem hMfS)
      simpa [hMf1'] using congrFun h (idxE m))
  by_cases hSq1 : finrank ℂ (S.map (c2qLM m)) = 1
  · let u : Fin (m + 1) → ℂ := fun i => Mf ⟨i.val, by omega⟩ (idxW m)
    have h1 := c2ShearMat_mul_neg u; have h2 := mul_eq_one_comm.mp h1
    let c := conjByMat (c2ShearMat u) (c2ShearMat (-u)) h1 h2
    have hqMf0 : c2qLM m Mf ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by
      simpa [hMf1'] using congrFun h0 (idxE m))
    have hQsp : Submodule.span ℂ {c2qLM m Mf} = S.map (c2qLM m) :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_map_of_mem hMfS)))
        (by rw [finrank_span_singleton hqMf0, hSq1])
    have hProp (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hM : M ∈ S) (k : Fin (m + 1)) :
        M ⟨k.val, by omega⟩ (idxW m) = c2fLM m M * u k := by
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hQsp.symm ▸ mem_map_of_mem hM)
      have htEq : t = c2fLM m M := by simpa [hMf1'] using congrFun ht (idxE m)
      simpa [u, htEq] using (congrFun ht ⟨k.val, by omega⟩).symm
    let S' := S.map c.toAlgHom.toLinearMap; let K' := K.map c.toAlgHom.toLinearMap
    have ha0' : ∀ N ∈ S', c2aLM m N = 0 := by
      rintro _ ⟨M, hM, rfl⟩; ext i
      have he := (c2ShearConj_entry u (fun r k hr => hStd.zero_left_ne_W hM hr k)).2.2.2.1 i
      change c2aLM m (c2ShearMat (-u) * M * c2ShearMat u) i = 0
      rw [he]; simp [hProp M hM ⟨i.val, by omega⟩]
    have hc0' : ∀ N ∈ S', c2cLM m N = 0 := by
      rintro _ ⟨M, hM, rfl⟩
      have he := (c2ShearConj_entry u (fun r k hr => hStd.zero_left_ne_W hM hr k)).2.2.2.2.2.1
      change c2cLM m (c2ShearMat (-u) * M * c2ShearMat u) = 0
      rw [he]; simp [hProp M hM ⟨m, by omega⟩]
    have hRes := finrank_le_mul_add_mul_of_sq_one_codimTwo (c2ShearConj_codimTwoStd hStd u)
      ha0' hc0' (Submodule.map_mono hKS)
    have hMapT : (S * K + K * S : Submodule ℂ _).map c.toAlgHom.toLinearMap =
        S' * K' + K' * S' := by
      rw [Submodule.add_eq_sup, Submodule.add_eq_sup, Submodule.map_sup,
        Submodule.map_mul, Submodule.map_mul]
    rw [(Submodule.equivMapOfInjective c.toAlgHom.toLinearMap c.injective K).finrank_eq,
      (Submodule.equivMapOfInjective c.toAlgHom.toLinearMap c.injective
        (S * K + K * S : Submodule ℂ _)).finrank_eq, hMapT]
    exact hRes
  · have hSq2 : 2 ≤ finrank ℂ (S.map (c2qLM m)) := by omega
    let T : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) := S * K + K * S
    let Kv := K ⊓ ker (c2vLM m); let K0 := Kv ⊓ ker (c2qLM m)
    have hKrn := Submodule.finrank_map_add_finrank_inf_ker (c2vLM m) K
    have hKvrn := Submodule.finrank_map_add_finrank_inf_ker (c2qLM m) Kv
    have hTrn := Submodule.finrank_map_add_finrank_inf_ker (c2piL m) T
    have hRvLe : finrank ℂ (K.map (c2vLM m)) ≤ m := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (K.map (c2vLM m))
    have hRqLeSq : finrank ℂ (K.map (c2qLM m)) ≤ finrank ℂ (S.map (c2qLM m)) :=
      finrank_mono (Submodule.map_mono hKS)
    have hKvQle : finrank ℂ (Kv.map (c2qLM m)) ≤ finrank ℂ (K.map (c2qLM m)) :=
      finrank_mono (Submodule.map_mono inf_le_left)
    have hPiL_ge :
        m * finrank ℂ (K.map (c2qLM m)) +
          (finrank ℂ (S.map (c2qLM m)) - finrank ℂ (K.map (c2qLM m))) *
            finrank ℂ (K.map (c2vLM m)) ≤ finrank ℂ (T.map (c2piL m)) := by
      refine finrank_outer_add_compl_le (Submodule.map_mono hKS) (K.map (c2vLM m)) ?_ ?_
      · rintro _ ⟨N, hNK, rfl⟩ w
        obtain ⟨M, hMS, hMv⟩ := hStd.v_surj w
        exact ⟨N * M, mem_sup_right (mul_mem_mul hNK hMS), by rw [hStd.c2piL_mul N hMS, hMv]⟩
      · rintro _ ⟨M, hMS, rfl⟩ _ ⟨N, hNK, rfl⟩
        exact ⟨M * N, mem_sup_left (mul_mem_mul hMS hNK), hStd.c2piL_mul M (hKS hNK)⟩
    have hArith : finrank ℂ (K.map (c2vLM m)) + finrank ℂ (K.map (c2qLM m)) ≤
        m * finrank ℂ (K.map (c2qLM m)) +
          (finrank ℂ (S.map (c2qLM m)) - finrank ℂ (K.map (c2qLM m))) *
            finrank ℂ (K.map (c2vLM m)) := by
      set rv := finrank ℂ (K.map (c2vLM m))
      set rq := finrank ℂ (K.map (c2qLM m))
      set sq := finrank ℂ (S.map (c2qLM m))
      rcases (by omega : rq = 0 ∨ rq = 1 ∨ 2 ≤ rq) with hr0 | hr1 | hr2
      · rw [hr0]; simp only [mul_zero, zero_add, add_zero, Nat.sub_zero]
        exact Nat.le_mul_of_pos_left rv (by omega)
      · rw [hr1]; simp only [mul_one]
        have : rv ≤ (sq - 1) * rv := Nat.le_mul_of_pos_left rv (by omega); omega
      · have h1 : m + rq ≤ m * rq := Nat.add_le_mul (by omega) hr2
        omega
    have hMulInj : Function.Injective ((LinearMap.mulRight ℂ Mf).comp K0.subtype) :=
      fun A B hAB => Subtype.ext <| Matrix.ext fun i j => by
        have hvA : c2vLM m A.val = 0 := mem_ker.mp A.property.1.2
        have hvB : c2vLM m B.val = 0 := mem_ker.mp B.property.1.2
        have hqA : A.val i (idxW m) = 0 := congrFun (mem_ker.mp A.property.2) i
        have hqB : B.val i (idxW m) = 0 := congrFun (mem_ker.mp B.property.2) i
        have hAleft (k : Fin m) : A.val i (castM k) = 0 := by
          by_cases hiW : i = idxW m
          · subst hiW; exact congrFun hvA k
          · exact hStd.zero_left_ne_W (hKS A.property.1.1) hiW k
        have hBleft (k : Fin m) : B.val i (castM k) = 0 := by
          by_cases hiW : i = idxW m
          · subst hiW; exact congrFun hvB k
          · exact hStd.zero_left_ne_W (hKS B.property.1.1) hiW k
        rcases (by omega : (j : ℕ) < m ∨ (j : ℕ) = m ∨ (j : ℕ) = m + 1) with h1 | h2 | h3
        · rw [show j = castM ⟨j.val, h1⟩ from Fin.ext rfl, hAleft, hBleft]
        · rw [show j = idxW m from Fin.ext h2, hqA, hqB]
        · rw [show j = idxE m from Fin.ext h3]
          have h := congrFun (congrFun hAB i) (idxW m)
          simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, Submodule.coe_subtype,
            Matrix.mul_apply, sum_fin_add_two, hAleft, hBleft, hqA, hqB, hMf1',
            zero_mul, Finset.sum_const_zero, zero_add, mul_one] at h; exact h
    have hMulLe : K0.map (LinearMap.mulRight ℂ Mf) ≤ (T ⊓ ker (c2piL m) : Submodule ℂ _) := by
      rintro _ ⟨N, hN0, rfl⟩
      refine ⟨mem_sup_right (mul_mem_mul hN0.1.1 hMfS), mem_ker.mpr ?_⟩
      change c2piL m (N * Mf) = 0; rw [hStd.c2piL_mul N hMfS, mem_ker.mp hN0.2]; ext i j; simp
    have hK0le : finrank ℂ K0 ≤ finrank ℂ (T ⊓ ker (c2piL m) : Submodule ℂ _) := by
      rw [← LinearMap.finrank_range_of_inj hMulInj, LinearMap.range_comp, K0.range_subtype]
      exact finrank_mono hMulLe
    have hKeq : finrank ℂ K = finrank ℂ (K.map (c2vLM m)) + finrank ℂ Kv := hKrn.symm
    have hTeq : finrank ℂ T = finrank ℂ (T.map (c2piL m)) +
        finrank ℂ (T ⊓ ker (c2piL m) : Submodule ℂ _) := hTrn.symm
    dsimp only [K0] at hK0le
    change finrank ℂ K ≤ finrank ℂ T; rw [hKeq, hTeq]; omega

/-- **Step-2 expansion for irreducible `(m, 1)`-compressed subspaces (`m ≥ 2`)**: every irreducible
`(m, 1)`-compressed subspace `S ≤ M_{m+2}(ℂ)` satisfies `dim K ≤ dim (S * K + K * S)` for all
`K ≤ S`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem finrank_le_mul_add_mul_of_compressed_codimTwo {m : ℕ} (hm : 2 ≤ m)
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (hIrred : ∀ U : Submodule ℂ (Fin (m + 2) → ℂ),
      (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    {V W : Submodule ℂ (Fin (m + 2) → ℂ)} (hV : finrank ℂ V = m) (hW : finrank ℂ W = 1)
    (hComp : ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W)
    {K : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)} (hKS : K ≤ S) :
    finrank ℂ K ≤
      finrank ℂ (S * K + K * S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)) := by
  obtain ⟨P, Pinv, h1, h2, _, hStd⟩ :=
    exists_conj_codimTwoStd_of_compressed (by omega) S hIrred hV hW hComp
  let c := conjByMat P Pinv h1 h2
  have hMapT : (S * K + K * S : Submodule ℂ _).map c.toAlgHom.toLinearMap =
      S.map c.toAlgHom.toLinearMap * K.map c.toAlgHom.toLinearMap +
      K.map c.toAlgHom.toLinearMap * S.map c.toAlgHom.toLinearMap := by
    rw [Submodule.add_eq_sup, Submodule.add_eq_sup, Submodule.map_sup,
      Submodule.map_mul, Submodule.map_mul]
  rw [(Submodule.equivMapOfInjective c.toAlgHom.toLinearMap c.injective K).finrank_eq,
    (Submodule.equivMapOfInjective c.toAlgHom.toLinearMap c.injective
      (S * K + K * S : Submodule ℂ _)).finrank_eq, hMapT]
  exact finrank_le_mul_add_mul_of_codimTwoStd hm hStd (Submodule.map_mono hKS)

end Matrix
