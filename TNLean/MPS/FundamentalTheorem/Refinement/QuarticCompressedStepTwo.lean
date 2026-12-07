/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularLowRank
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticWordExpansion

/-!
# Step-2 expansion for `D = 4` `(2, 1)`-compressed subspaces

Develops the step-2 word-expansion bound (Part I.1) for normalized `(2, 1)`-compressed subspaces
of `M_4(ℂ)` feeding the unconditional `D = 4` and multi-4-block Theorem 4.1 proofs for
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. `Matrix.finrank_outer42_add_compl_le`: dimension lower bound for sums of rank-1 outer products
   `Q₁ ⊗ ℂ² + Q₂ ⊗ V` inside `M_{4×2}(ℂ)`.
2. `Matrix.finrank_le_mul_add_mul_of_sq_one_std`: step-2 expansion `dim K ≤ dim (S * K + K * S)`
   for the `s_q = 1` subcase (`a ≡ 0`, `c ≡ 0`, `f(S) = ℂ`, trivial common right kernel).
3. `Matrix.finrank_le_mul_add_mul_of_compressed_two_one_std`: full Part I.1 step-2 expansion
   `dim K ≤ dim (S * K + K * S)` for every normalized `(2, 1)`-compressed subspace `S ≤ M_4(ℂ)`
   with `v(S) = ℂ²`, `f(S) = ℂ`, and trivial common right kernel.

**Scope restriction (Class I step-2 expansion):** Supplies the `m = 2` expansion step for
`(2, 1)`-compressed subspaces in `M_4(ℂ)`; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open Module (finrank)
open Submodule (finrank_mono mem_map mem_map_of_mem mul_mem_mul mem_sup_left mem_sup_right)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators Pointwise

namespace Matrix

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Vec4 := Fin 4 → ℂ
private abbrev Vec2 := Fin 2 → ℂ
private abbrev Mat42 := Matrix (Fin 4) (Fin 2) ℂ

private def vLM : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Vec2 :=
  ⟨⟨fun M => ![M 2 0, M 2 1], fun _ _ => funext fun i => by fin_cases i <;> simp⟩,
   fun _ _ => funext fun i => by fin_cases i <;> simp⟩

private lemma vLM_apply (M : Matrix (Fin 4) (Fin 4) ℂ) : vLM M = ![M 2 0, M 2 1] := rfl

private def qLM : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Vec4 :=
  ⟨⟨fun M i => M i 2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private lemma qLM_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) : qLM M i = M i 2 := rfl

private def pLM : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Vec4 :=
  ⟨⟨fun M i => M i 3, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private lemma pLM_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) : pLM M i = M i 3 := rfl

private def fLM : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ :=
  ⟨⟨fun M => M 3 2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private lemma fLM_apply (M : Matrix (Fin 4) (Fin 4) ℂ) : fLM M = M 3 2 := rfl

private def piL : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Mat42 :=
  ⟨⟨fun Z => Matrix.of fun i j => Z i j.castSucc.castSucc,
    fun _ _ => Matrix.ext fun _ _ => rfl⟩,
   fun _ _ => Matrix.ext fun _ _ => rfl⟩

private lemma piL_apply (Z : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) (j : Fin 2) :
    piL Z i j = Z i j.castSucc.castSucc := rfl

private theorem finrank_map_add_finrank_inf_ker' {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W)
    (M : Submodule ℂ V) :
    finrank ℂ (M.map f) + finrank ℂ (M ⊓ ker f : Submodule ℂ V) = finrank ℂ M := by
  have hEq : (ker (f.comp M.subtype)).map M.subtype = M ⊓ ker f := by
    ext x; simp [mem_ker, Submodule.mem_inf]; tauto
  rw [← hEq, Submodule.finrank_map_subtype_eq,
    ← show range (f.comp M.subtype) = M.map f by rw [LinearMap.range_comp, M.range_subtype]]
  exact LinearMap.finrank_range_add_finrank_ker _

/-- Dimension lower bound for sums of rank-1 outer products in `M_{4×2}(ℂ)`: if `U` contains
`Q₁ ⊗ ℂ²` and `Q₂ ⊗ V` with `Q₁ ≤ Q₂`, then `2 dim Q₁ + (dim Q₂ - dim Q₁) dim V ≤ dim U`. -/
theorem finrank_outer42_add_compl_le
    {Q₁ Q₂ : Submodule ℂ (Fin 4 → ℂ)} (hQ : Q₁ ≤ Q₂) (V : Submodule ℂ (Fin 2 → ℂ))
    {U : Submodule ℂ (Matrix (Fin 4) (Fin 2) ℂ)}
    (h1 : ∀ q ∈ Q₁, ∀ w : Fin 2 → ℂ, Matrix.of (fun i j => q i * w j) ∈ U)
    (h2 : ∀ q ∈ Q₂, ∀ w ∈ V, Matrix.of (fun i j => q i * w j) ∈ U) :
    2 * finrank ℂ Q₁ + (finrank ℂ Q₂ - finrank ℂ Q₁) * finrank ℂ V ≤ finrank ℂ U := by
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (Q₁.comap Q₂.subtype)
  let C : Submodule ℂ Vec4 := C'.map Q₂.subtype
  have hCle : C ≤ Q₂ := Submodule.map_le_iff_le_comap.mpr fun _ _ => by simp
  have hDisjQC : Q₁ ⊓ C = ⊥ := (Submodule.eq_bot_iff _).mpr fun x ⟨hx1, ⟨y, hyC, hyeq⟩⟩ => by
    have hy1 : y ∈ Q₁.comap Q₂.subtype := by simpa [Submodule.mem_comap, hyeq] using hx1
    have hy0 : y = 0 := (Submodule.mem_bot (R := ℂ)).mp (hC'.inf_eq_bot ▸ ⟨hy1, hyC⟩)
    rw [← hyeq, hy0, map_zero]
  have hSupQC : Q₁ ⊔ C = Q₂ := le_antisymm (sup_le hQ hCle) fun x hx2 => by
    have hmem : (⟨x, hx2⟩ : Q₂) ∈ Q₁.comap Q₂.subtype ⊔ C' := hC'.sup_eq_top ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hmem
    obtain ⟨u, hu1, v, hvC, huv⟩ := hmem
    rw [Submodule.mem_sup]
    exact ⟨u.1, hu1, v.1, ⟨v, hvC, rfl⟩, congrArg Subtype.val huv⟩
  have hCdim : finrank ℂ C = finrank ℂ Q₂ - finrank ℂ Q₁ := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq Q₁ C
    rw [hSupQC, hDisjQC, finrank_bot, add_zero] at hs
    exact Nat.eq_sub_of_add_eq' hs.symm
  let A : Submodule ℂ Mat42 :=
    ⟨⟨⟨{Z | ∀ j : Fin 2, (fun i => Z i j) ∈ Q₁},
      fun ha hb j => Q₁.add_mem (ha j) (hb j)⟩,
      fun _ => Q₁.zero_mem⟩,
      fun c _ hZ j => Q₁.smul_mem c (hZ j)⟩
  let B : Submodule ℂ Mat42 :=
    ⟨⟨⟨{Z | ∀ j : Fin 2, (fun i => Z i j) ∈ C},
      fun ha hb j => C.add_mem (ha j) (hb j)⟩,
      fun _ => C.zero_mem⟩,
      fun c _ hZ j => C.smul_mem c (hZ j)⟩
  have hAleU : A ≤ U := fun Z hZ => by
    have hZeq : Z = Matrix.of (fun i j => Z i 0 * (![1, 0] : Vec2) j) +
        Matrix.of (fun i j => Z i 1 * (![0, 1] : Vec2) j) := Matrix.ext fun i j => by
      fin_cases j <;> simp
    rw [hZeq]
    exact U.add_mem (h1 _ (hZ 0) ![1, 0]) (h1 _ (hZ 1) ![0, 1])
  have hAdim : finrank ℂ A = 2 * finrank ℂ Q₁ := by
    let e : A ≃ₗ[ℂ] (Q₁ × Q₁) :=
      ⟨⟨⟨fun Z => (⟨fun i => Z.1 i 0, Z.2 0⟩, ⟨fun i => Z.1 i 1, Z.2 1⟩),
         fun _ _ => rfl⟩, fun _ _ => rfl⟩,
       fun p => ⟨Matrix.of fun i j => Fin.cases (p.1.1 i) (fun _ => p.2.1 i) j, fun j => by
         fin_cases j
         · exact p.1.2
         · exact p.2.2⟩,
       fun Z => Subtype.ext <| Matrix.ext fun i j => by fin_cases j <;> rfl,
       fun p => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩
    rw [e.finrank_eq, Module.finrank_prod]; omega
  let bC := Module.finBasisOfFinrankEq ℂ C rfl
  let bV := Module.finBasisOfFinrankEq ℂ V rfl
  let φ : (Fin (finrank ℂ C) × Fin (finrank ℂ V) → ℂ) →ₗ[ℂ] Mat42 :=
    ⟨⟨fun c => ∑ a : Fin (finrank ℂ C), ∑ b : Fin (finrank ℂ V),
        c (a, b) • Matrix.of (fun i j => (bC a : Vec4) i * (bV b : Vec2) j),
      fun x y => Matrix.ext fun i j => by
        simp [Matrix.sum_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩,
     fun r x => Matrix.ext fun i j => by
       simp [Matrix.sum_apply, Pi.smul_apply, Finset.mul_sum, mul_assoc]⟩
  have hφInj : Function.Injective φ := (LinearMap.ker_eq_bot).mp <|
    (Submodule.eq_bot_iff _).mpr fun c hc => funext fun ⟨a, b⟩ => by
      have h0 : φ c = 0 := mem_ker.mp hc
      have hcol (j : Fin 2) : ∑ a' : Fin (finrank ℂ C),
          (∑ b' : Fin (finrank ℂ V), c (a', b') * (bV b' : Vec2) j) • (bC a' : Vec4) = 0 :=
        funext fun i => by
          have hij : ∑ a' : Fin (finrank ℂ C), ∑ b' : Fin (finrank ℂ V),
              c (a', b') * ((bC a' : Vec4) i * (bV b' : Vec2) j) = 0 := by
            simpa [φ, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] using
              congrFun (congrFun h0 i) j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Pi.zero_apply]
          rw [← hij]
          exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
      have hcoeff (j : Fin 2) :
          ∑ b' : Fin (finrank ℂ V), c (a, b') * (bV b' : Vec2) j = 0 :=
        Fintype.linearIndependent_iff.mp
          (bC.linearIndependent.map' C.subtype (Submodule.ker_subtype C)) _ (hcol j) a
      have hvec : ∑ b' : Fin (finrank ℂ V), c (a, b') • (bV b' : Vec2) = 0 := funext fun j => by
        simpa [Finset.sum_apply, smul_eq_mul] using hcoeff j
      exact Fintype.linearIndependent_iff.mp
        (bV.linearIndependent.map' V.subtype (Submodule.ker_subtype V)) _ hvec b
  have hφLeB : range φ ≤ B := by
    rintro _ ⟨c, rfl⟩ j
    change (fun i => (∑ a, ∑ b, c (a, b) •
      Matrix.of (fun i j => (bC a : Vec4) i * (bV b : Vec2) j) : Mat42) i j) ∈ C
    have hEq : (fun i => (∑ a, ∑ b, c (a, b) •
        Matrix.of (fun i j => (bC a : Vec4) i * (bV b : Vec2) j) : Mat42) i j) =
        ∑ a, (∑ b, c (a, b) * (bV b : Vec2) j) • (bC a : Vec4) := funext fun i => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hEq]; exact Submodule.sum_mem C fun a _ => C.smul_mem _ (bC a).2
  have hφLeU : range φ ≤ U := by
    rintro _ ⟨c, rfl⟩
    change (∑ a : Fin (finrank ℂ C), ∑ b : Fin (finrank ℂ V),
      c (a, b) • Matrix.of (fun i j => (bC a : Vec4) i * (bV b : Vec2) j)) ∈ U
    exact Submodule.sum_mem U fun a _ => Submodule.sum_mem U fun b _ =>
      U.smul_mem _ (h2 _ (hCle (bC a).2) _ (bV b).2)
  have hDisjAB : A ⊓ range φ = ⊥ := (Submodule.eq_bot_iff _).mpr fun Z ⟨hZA, hZφ⟩ =>
    Matrix.ext fun i j => by
      have hcol : (fun k => Z k j) ∈ Q₁ ⊓ C := ⟨hZA j, hφLeB hZφ j⟩
      rw [hDisjQC, Submodule.mem_bot] at hcol
      exact congrFun hcol i
  have hφDim : finrank ℂ (range φ) = finrank ℂ C * finrank ℂ V := by
    rw [LinearMap.finrank_range_of_inj hφInj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hs := Submodule.finrank_sup_add_finrank_inf_eq A (range φ)
  rw [hDisjAB, finrank_bot, add_zero, hAdim, hφDim] at hs
  calc 2 * finrank ℂ Q₁ + (finrank ℂ Q₂ - finrank ℂ Q₁) * finrank ℂ V
      = 2 * finrank ℂ Q₁ + finrank ℂ C * finrank ℂ V := by rw [hCdim]
    _ = finrank ℂ (A ⊔ range φ : Submodule ℂ Mat42) := hs.symm
    _ ≤ finrank ℂ U := finrank_mono (sup_le hAleU hφLeU)

private theorem piL_mul_of_compressed_two_one {M N : Matrix (Fin 4) (Fin 4) ℂ}
    (hN : N 0 0 = 0 ∧ N 0 1 = 0 ∧ N 1 0 = 0 ∧ N 1 1 = 0 ∧ N 3 0 = 0 ∧ N 3 1 = 0) :
    piL (M * N) = Matrix.of (fun i j => qLM M i * vLM N j) := Matrix.ext fun i j => by
  rw [piL_apply, Matrix.of_apply, qLM_apply, vLM_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases j
  · simp [hN.1, hN.2.2.1, hN.2.2.2.2.1]
  · simp [hN.2.1, hN.2.2.2.1, hN.2.2.2.2.2]

/-- **Step-2 expansion for the `s_q = 1` normal form**: if every `M ∈ S` satisfies `a ≡ 0`,
`c ≡ 0` alongside `(2, 1)`-compression, `f(S) = ℂ`, and `S` has trivial common right kernel,
then `dim K ≤ dim (S * K + K * S)` for every `K ≤ S`. -/
theorem finrank_le_mul_add_mul_of_sq_one_std
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hForm : ∀ M ∈ S, M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧
      M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 2 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0)
    (hf : ∃ M ∈ S, M 3 2 = 1)
    (hNoR : ∀ x : Fin 4 → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    {K : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)} (hKS : K ≤ S) :
    finrank ℂ K ≤ finrank ℂ (S * K + K * S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) := by
  have h21 (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : M ∈ S) :
      M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0 := by
    have h := hForm M hM
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
  obtain ⟨Mf, hMfS, hMf1⟩ := hf
  let T : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) := S * K + K * S
  let Kv : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) := K ⊓ ker vLM
  let K0 : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) := Kv ⊓ ker fLM
  have hKrn := finrank_map_add_finrank_inf_ker' vLM K
  have hKvrn := finrank_map_add_finrank_inf_ker' fLM Kv
  have hTrn := finrank_map_add_finrank_inf_ker' piL T
  have hVle : finrank ℂ (K.map vLM) ≤ finrank ℂ (T.map piL) := by
    let emb : Vec2 →ₗ[ℂ] Mat42 :=
      ⟨⟨fun w => Matrix.of fun i j => qLM Mf i * w j,
        fun _ _ => Matrix.ext fun _ _ => by simp [mul_add]⟩,
       fun _ _ => Matrix.ext fun _ _ => by simp [mul_left_comm]⟩
    have hInj : Function.Injective emb := fun x y hxy => funext fun j => by
      have h3 := congrFun (congrFun hxy 3) j
      simpa [emb, qLM_apply, hMf1] using h3
    have hLe : (K.map vLM).map emb ≤ T.map piL := by
      rintro _ ⟨_, ⟨N, hNK, rfl⟩, rfl⟩
      exact ⟨Mf * N, mem_sup_left (mul_mem_mul hMfS hNK),
        piL_mul_of_compressed_two_one (h21 N (hKS hNK))⟩
    rw [(Submodule.equivMapOfInjective emb hInj (K.map vLM)).finrank_eq]
    exact finrank_mono hLe
  have hP0inj : Function.Injective (pLM.comp K0.subtype) := fun A B hAB =>
    Subtype.ext <| Matrix.ext fun i j => by
      have hA := hForm A.1 (hKS A.2.1.1); have hB := hForm B.1 (hKS B.2.1.1)
      have hvA : vLM A.1 = 0 := mem_ker.mp A.2.1.2; have hvB : vLM B.1 = 0 := mem_ker.mp B.2.1.2
      have hfA : A.1 3 2 = 0 := mem_ker.mp A.2.2; have hfB : B.1 3 2 = 0 := mem_ker.mp B.2.2
      fin_cases j
      · fin_cases i
        · simp [hA.1, hB.1]
        · simp [hA.2.2.2.1, hB.2.2.2.1]
        · exact (congrFun hvA 0).trans (congrFun hvB 0).symm
        · simp [hA.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1]
      · fin_cases i
        · simp [hA.2.1, hB.2.1]
        · simp [hA.2.2.2.2.1, hB.2.2.2.2.1]
        · exact (congrFun hvA 1).trans (congrFun hvB 1).symm
        · simp [hA.2.2.2.2.2.2.2.2, hB.2.2.2.2.2.2.2.2]
      · fin_cases i
        · simp [hA.2.2.1, hB.2.2.1]
        · simp [hA.2.2.2.2.2.1, hB.2.2.2.2.2.1]
        · simp [hA.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.1]
        · simp [hfA, hfB]
      · exact congrFun hAB i
  have hP0dim : finrank ℂ K0 = finrank ℂ (K0.map pLM) := by
    rw [← show range (pLM.comp K0.subtype) = K0.map pLM by
        rw [LinearMap.range_comp, K0.range_subtype],
      LinearMap.finrank_range_of_inj hP0inj]
  have hFdim : finrank ℂ (Kv.map fLM) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (Kv.map fLM)
  have hKerLe :
      finrank ℂ Kv ≤ finrank ℂ (T ⊓ ker piL : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) := by
    rcases (by omega : finrank ℂ (Kv.map fLM) = 0 ∨ finrank ℂ (Kv.map fLM) = 1) with hf0 | hf1
    · have hMulInj : Function.Injective ((LinearMap.mulRight ℂ Mf).comp K0.subtype) :=
        fun A B hAB => hP0inj <| funext fun i => by
          have h := congrFun (congrFun hAB i) 2
          have hMf := hForm Mf hMfS
          simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, Submodule.coe_subtype,
            Matrix.mul_apply, Fin.sum_univ_four, hMf.2.2.1, hMf.2.2.2.2.2.1, hMf.2.2.2.2.2.2.1,
            hMf1, mul_zero, mul_one, zero_add] at h
          exact h
      have hMulLe : K0.map (LinearMap.mulRight ℂ Mf) ≤
          (T ⊓ ker piL : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) := by
        rintro _ ⟨N, hN0, rfl⟩
        refine ⟨mem_sup_right (mul_mem_mul hN0.1.1 hMfS), mem_ker.mpr ?_⟩
        change piL (N * Mf) = 0
        rw [piL_mul_of_compressed_two_one (h21 Mf hMfS)]
        have hN := hForm N (hKS hN0.1.1); have hfN : N 3 2 = 0 := mem_ker.mp hN0.2
        ext i j; fin_cases i <;>
          simp [qLM_apply, hN.2.2.1, hN.2.2.2.2.2.1, hN.2.2.2.2.2.2.1, hfN]
      have hK0le : finrank ℂ K0 ≤
          finrank ℂ (T ⊓ ker piL : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) := by
        calc finrank ℂ K0 = finrank ℂ (K0.map (LinearMap.mulRight ℂ Mf)) := by
              rw [← show range ((LinearMap.mulRight ℂ Mf).comp K0.subtype) =
                    K0.map (LinearMap.mulRight ℂ Mf) by
                  rw [LinearMap.range_comp, K0.range_subtype],
                LinearMap.finrank_range_of_inj hMulInj]
          _ ≤ finrank ℂ (T ⊓ ker piL : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) :=
            finrank_mono hMulLe
      dsimp only [K0] at hK0le; omega
    · obtain ⟨_, ⟨Nf, hNfKv, hNf1'⟩, _⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (p := Kv.map fLM) fun hb => by rw [hb, finrank_bot] at hf1; omega
      let Nf1 : Matrix (Fin 4) (Fin 4) ℂ := (fLM Nf)⁻¹ • Nf
      have hNf1Kv : Nf1 ∈ Kv := Kv.smul_mem _ hNfKv
      have hNf1f : Nf1 3 2 = 1 := by
        have hne : fLM Nf ≠ 0 := by rwa [hNf1']
        change (fLM Nf)⁻¹ * fLM Nf = 1; exact inv_mul_cancel₀ hne
      have hPsLe : S.map pLM ≤
          (T ⊓ ker piL : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)).map qLM := by
        rintro _ ⟨M, hMS, rfl⟩
        refine ⟨M * Nf1, ⟨mem_sup_left (mul_mem_mul hMS hNf1Kv.1), mem_ker.mpr ?_⟩,
          funext fun i => ?_⟩
        · rw [piL_mul_of_compressed_two_one (h21 Nf1 (hKS hNf1Kv.1)), mem_ker.mp hNf1Kv.2]
          ext r c; simp
        · have hNf1 := hForm Nf1 (hKS hNf1Kv.1)
          rw [qLM_apply, pLM_apply]
          simp [Matrix.mul_apply, Fin.sum_univ_four, hNf1.2.2.1, hNf1.2.2.2.2.2.1,
            hNf1.2.2.2.2.2.2.1, hNf1f]
      have hK0leS : K0.map pLM ≤ S.map pLM :=
        Submodule.map_mono (inf_le_left.trans (inf_le_left.trans hKS))
      have hDimLe := finrank_mono hK0leS
      by_cases hStrict : finrank ℂ (K0.map pLM) < finrank ℂ (S.map pLM)
      · have h1 := (finrank_mono hPsLe).trans (Submodule.finrank_map_le qLM
          (T ⊓ ker piL : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)))
        dsimp only [K0] at hP0dim hStrict; omega
      · have hEqP : K0.map pLM = S.map pLM :=
          Submodule.eq_of_le_of_finrank_eq hK0leS (by omega)
        have hPsNe : S.map pLM ≠ ⊥ := fun hbot =>
          (one_ne_zero : (1 : ℂ) ≠ 0) (by
            have h0 := hNoR ![0, 0, 0, 1] fun M hM => funext fun i => by
              have hp0 : pLM M = 0 :=
                (Submodule.mem_bot (R := ℂ)).mp (hbot ▸ mem_map_of_mem hM)
              simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, pLM_apply] using congrFun hp0 i
            simpa using congrFun h0 3)
        obtain ⟨_, ⟨N0, hN0, rfl⟩, hpN0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (p := K0.map pLM) (hEqP.symm ▸ hPsNe)
        obtain ⟨M0, hM0S, hM0p⟩ : ∃ M0 ∈ S, M0 *ᵥ pLM N0 ≠ 0 := by
          by_contra h; push Not at h; exact hpN0 (hNoR _ h)
        have hM0N0_mem : M0 * N0 ∈
            (T ⊓ ker piL : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) ⊓ ker qLM := by
          refine ⟨⟨mem_sup_left (mul_mem_mul hM0S hN0.1.1), mem_ker.mpr ?_⟩, mem_ker.mpr ?_⟩
          · rw [piL_mul_of_compressed_two_one (h21 N0 (hKS hN0.1.1)), mem_ker.mp hN0.1.2]
            ext r c; simp
          · have hN0f := hForm N0 (hKS hN0.1.1); have hf0 : N0 3 2 = 0 := mem_ker.mp hN0.2
            ext i; rw [qLM_apply]
            simp [Matrix.mul_apply, Fin.sum_univ_four, hN0f.2.2.1, hN0f.2.2.2.2.2.1,
              hN0f.2.2.2.2.2.2.1, hf0]
        have hM0N0_ne : M0 * N0 ≠ 0 := fun h0 => hM0p (funext fun i => by
          have h := congrFun (congrFun h0 i) 3
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, pLM_apply] using h)
        have hKerPos : 1 ≤ finrank ℂ ((T ⊓ ker piL : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) ⊓
            ker qLM : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) :=
          Nat.pos_of_ne_zero fun h0 => hM0N0_ne ((Submodule.mem_bot (R := ℂ)).mp
            (Submodule.finrank_eq_zero.mp h0 ▸ hM0N0_mem))
        have hQrn := finrank_map_add_finrank_inf_ker' qLM
          (T ⊓ ker piL : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
        have hMapGe : finrank ℂ (S.map pLM) ≤
            finrank ℂ ((T ⊓ ker piL : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)).map qLM) :=
          finrank_mono hPsLe
        dsimp only [K0] at hP0dim hDimLe; omega
  have hKeq : finrank ℂ K = finrank ℂ (K.map vLM) + finrank ℂ Kv := hKrn.symm
  have hTeq : finrank ℂ T = finrank ℂ (T.map piL) +
      finrank ℂ (T ⊓ ker piL : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) := hTrn.symm
  change finrank ℂ K ≤ finrank ℂ T; rw [hKeq, hTeq]; omega

/-- **Part I.1 (Step-2 expansion for ALL `(2, 1)`-compressed subspaces in `M_4(ℂ)`)**:
if every `M ∈ S` maps `span(e₀, e₁)` into `ℂ e₂`, `v(S) = ℂ²`, `f(S) = ℂ`, and `S` has trivial
common right kernel, then `dim K ≤ dim (S * K + K * S)` for every `K ≤ S`. -/
theorem finrank_le_mul_add_mul_of_compressed_two_one_std
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (h21 : ∀ M ∈ S, M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0)
    (hv : ∀ w : Fin 2 → ℂ, ∃ M ∈ S, M 2 0 = w 0 ∧ M 2 1 = w 1)
    (hf : ∃ M ∈ S, M 3 2 = 1)
    (hNoR : ∀ x : Fin 4 → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    {K : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)} (hKS : K ≤ S) :
    finrank ℂ K ≤ finrank ℂ (S * K + K * S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) := by
  obtain ⟨Mf, hMfS, hMf1⟩ := hf
  have hSqPos : 1 ≤ finrank ℂ (S.map qLM) := Nat.pos_of_ne_zero fun h0 =>
    (one_ne_zero : (1 : ℂ) ≠ 0) (by
      have h := (Submodule.mem_bot (R := ℂ)).mp
        (Submodule.finrank_eq_zero.mp h0 ▸ mem_map_of_mem hMfS)
      simpa [qLM_apply, hMf1] using congrFun h 3)
  by_cases hSq1 : finrank ℂ (S.map qLM) = 1
  · let a0 := Mf 0 2; let a1 := Mf 1 2; let c0 := Mf 2 2
    let G : Mat4 := Matrix.of ![![1, 0, 0, a0], ![0, 1, 0, a1], ![0, 0, 1, c0], ![0, 0, 0, 1]]
    let Ginv : Mat4 := Matrix.of ![![1, 0, 0, -a0], ![0, 1, 0, -a1], ![0, 0, 1, -c0], ![0, 0, 0, 1]]
    have hGGi : G * Ginv = 1 := Matrix.ext fun i j => by
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;> simp [G, Ginv]
    have hGiG : Ginv * G = 1 := Matrix.ext fun i j => by
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;> simp [G, Ginv]
    let c : Mat4 ≃ₐ[ℂ] Mat4 := AlgEquiv.ofLinearEquiv
      ⟨⟨⟨fun M => Ginv * M * G, fun _ _ => by simp [mul_add, add_mul]⟩, fun _ _ => by simp⟩,
       fun M => G * M * Ginv,
       fun M => by
         calc G * (Ginv * M * G) * Ginv = (G * Ginv) * M * (G * Ginv) := by simp [Matrix.mul_assoc]
           _ = M := by simp [hGGi],
       fun M => by
         calc Ginv * (G * M * Ginv) * G = (Ginv * G) * M * (Ginv * G) := by simp [Matrix.mul_assoc]
           _ = M := by simp [hGiG]⟩
      (by simp [hGiG])
      (fun A B => by
        calc Ginv * (A * B) * G = Ginv * A * (G * Ginv) * B * G := by simp [hGGi, Matrix.mul_assoc]
          _ = (Ginv * A * G) * (Ginv * B * G) := by simp [Matrix.mul_assoc])
    have hqMf0 : qLM Mf ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by
      simpa [qLM_apply, hMf1] using congrFun h0 3)
    have hQsp : Submodule.span ℂ {qLM Mf} = S.map qLM := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_map_of_mem hMfS)))
      (by rw [finrank_span_singleton hqMf0, hSq1])
    have hqProp (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : M ∈ S) :
        M 0 2 = M 3 2 * a0 ∧ M 1 2 = M 3 2 * a1 ∧ M 2 2 = M 3 2 * c0 := by
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (by rw [hQsp]; exact mem_map_of_mem hM)
      have htEq : t = M 3 2 := by simpa [qLM_apply, hMf1] using congrFun ht 3
      refine ⟨?_, ?_, ?_⟩
      · simpa [qLM_apply, a0, htEq] using (congrFun ht 0).symm
      · simpa [qLM_apply, a1, htEq] using (congrFun ht 1).symm
      · simpa [qLM_apply, c0, htEq] using (congrFun ht 2).symm
    let S' := S.map c.toAlgHom.toLinearMap
    let K' := K.map c.toAlgHom.toLinearMap
    have hForm' : ∀ M ∈ S', M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧
        M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 2 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0 := by
      rintro _ ⟨M, hM, rfl⟩
      have h := h21 M hM; have hp := hqProp M hM
      change (Ginv * M * G) 0 0 = 0 ∧ (Ginv * M * G) 0 1 = 0 ∧ (Ginv * M * G) 0 2 = 0 ∧
        (Ginv * M * G) 1 0 = 0 ∧ (Ginv * M * G) 1 1 = 0 ∧ (Ginv * M * G) 1 2 = 0 ∧
        (Ginv * M * G) 2 2 = 0 ∧ (Ginv * M * G) 3 0 = 0 ∧ (Ginv * M * G) 3 1 = 0
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [Matrix.mul_apply, Fin.sum_univ_four];
         simp [G, Ginv, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
           hp.1, hp.2.1, hp.2.2]; try ring)
    have hf' : ∃ M ∈ S', M 3 2 = 1 := ⟨c Mf, mem_map_of_mem hMfS, by
      change (Ginv * Mf * G) 3 2 = 1
      simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [G, Ginv, hMf1]⟩
    have hNoR' : ∀ x : Vec4, (∀ M ∈ S', M *ᵥ x = 0) → x = 0 := fun x hx => by
      have hGx : G *ᵥ x = 0 := hNoR (G *ᵥ x) fun M hM => by
        have h := congrArg (G *ᵥ ·) (hx (c M) (mem_map_of_mem hM))
        change G *ᵥ ((Ginv * M * G) *ᵥ x) = G *ᵥ 0 at h
        rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hGGi, Matrix.one_mul,
          ← Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h
      simpa [Matrix.mulVec_mulVec, hGiG] using congrArg (Ginv *ᵥ ·) hGx
    have hRes := finrank_le_mul_add_mul_of_sq_one_std S' hForm' hf' hNoR' (Submodule.map_mono hKS)
    have hMapT : (S * K + K * S : Submodule ℂ Mat4).map c.toAlgHom.toLinearMap =
        S' * K' + K' * S' := by
      rw [Submodule.add_eq_sup, Submodule.add_eq_sup, Submodule.map_sup,
        Submodule.map_mul, Submodule.map_mul]
    rw [(Submodule.equivMapOfInjective c.toAlgHom.toLinearMap c.injective K).finrank_eq,
      (Submodule.equivMapOfInjective c.toAlgHom.toLinearMap c.injective
        (S * K + K * S : Submodule ℂ Mat4)).finrank_eq, hMapT]
    exact hRes
  · have hSq2 : 2 ≤ finrank ℂ (S.map qLM) := by omega
    let T : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) := S * K + K * S
    let Kv : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) := K ⊓ ker vLM
    let K0 : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) := Kv ⊓ ker qLM
    have hKrn := finrank_map_add_finrank_inf_ker' vLM K
    have hKvrn := finrank_map_add_finrank_inf_ker' qLM Kv
    have hTrn := finrank_map_add_finrank_inf_ker' piL T
    have hRvLe2 : finrank ℂ (K.map vLM) ≤ 2 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (K.map vLM)
    have hRqLeSq : finrank ℂ (K.map qLM) ≤ finrank ℂ (S.map qLM) :=
      finrank_mono (Submodule.map_mono hKS)
    have hKvQle : finrank ℂ (Kv.map qLM) ≤ finrank ℂ (K.map qLM) :=
      finrank_mono (Submodule.map_mono inf_le_left)
    have hPiL_ge :
        2 * finrank ℂ (K.map qLM) +
          (finrank ℂ (S.map qLM) - finrank ℂ (K.map qLM)) * finrank ℂ (K.map vLM) ≤
        finrank ℂ (T.map piL) := by
      refine finrank_outer42_add_compl_le (Submodule.map_mono hKS) (K.map vLM) ?_ ?_
      · rintro _ ⟨N, hNK, rfl⟩ w
        obtain ⟨M, hMS, hM0, hM1⟩ := hv w
        refine ⟨N * M, mem_sup_right (mul_mem_mul hNK hMS), ?_⟩
        rw [piL_mul_of_compressed_two_one (h21 M hMS)]
        ext i j; fin_cases j <;> simp [vLM_apply, hM0, hM1]
      · rintro _ ⟨M, hMS, rfl⟩ _ ⟨N, hNK, rfl⟩
        exact ⟨M * N, mem_sup_left (mul_mem_mul hMS hNK),
          piL_mul_of_compressed_two_one (h21 N (hKS hNK))⟩
    have hArith : finrank ℂ (K.map vLM) + finrank ℂ (K.map qLM) ≤
        2 * finrank ℂ (K.map qLM) +
          (finrank ℂ (S.map qLM) - finrank ℂ (K.map qLM)) * finrank ℂ (K.map vLM) := by
      rcases (by omega : finrank ℂ (K.map vLM) = 0 ∨ finrank ℂ (K.map vLM) = 1 ∨
          finrank ℂ (K.map vLM) = 2) with h | h | h <;> rw [h] <;> omega
    have hMulInj : Function.Injective ((LinearMap.mulRight ℂ Mf).comp K0.subtype) :=
      fun A B hAB => Subtype.ext <| Matrix.ext fun i j => by
        have hA := h21 A.1 (hKS A.2.1.1); have hB := h21 B.1 (hKS B.2.1.1)
        have hvA : vLM A.1 = 0 := mem_ker.mp A.2.1.2; have hvB : vLM B.1 = 0 := mem_ker.mp B.2.1.2
        have hqA : qLM A.1 = 0 := mem_ker.mp A.2.2; have hqB : qLM B.1 = 0 := mem_ker.mp B.2.2
        fin_cases j
        · fin_cases i
          · simp [hA.1, hB.1]
          · simp [hA.2.2.1, hB.2.2.1]
          · exact (congrFun hvA 0).trans (congrFun hvB 0).symm
          · simp [hA.2.2.2.2.1, hB.2.2.2.2.1]
        · fin_cases i
          · simp [hA.2.1, hB.2.1]
          · simp [hA.2.2.2.1, hB.2.2.2.1]
          · exact (congrFun hvA 1).trans (congrFun hvB 1).symm
          · simp [hA.2.2.2.2.2, hB.2.2.2.2.2]
        · exact (congrFun hqA i).trans (congrFun hqB i).symm
        · have h := congrFun (congrFun hAB i) 2
          have hA0 : A.1 i 0 = 0 := by
            fin_cases i <;> [exact hA.1; exact hA.2.2.1; exact congrFun hvA 0; exact hA.2.2.2.2.1]
          have hA1 : A.1 i 1 = 0 := by
            fin_cases i <;>
              [exact hA.2.1; exact hA.2.2.2.1; exact congrFun hvA 1; exact hA.2.2.2.2.2]
          have hA2 : A.1 i 2 = 0 := congrFun hqA i
          have hB0 : B.1 i 0 = 0 := by
            fin_cases i <;> [exact hB.1; exact hB.2.2.1; exact congrFun hvB 0; exact hB.2.2.2.2.1]
          have hB1 : B.1 i 1 = 0 := by
            fin_cases i <;>
              [exact hB.2.1; exact hB.2.2.2.1; exact congrFun hvB 1; exact hB.2.2.2.2.2]
          have hB2 : B.1 i 2 = 0 := congrFun hqB i
          simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, Submodule.coe_subtype,
            Matrix.mul_apply, Fin.sum_univ_four, hA0, hA1, hA2, hB0, hB1, hB2, hMf1,
            zero_mul, zero_add, mul_one] at h
          exact h
    have hMulLe : K0.map (LinearMap.mulRight ℂ Mf) ≤
        (T ⊓ ker piL : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) := by
      rintro _ ⟨N, hN0, rfl⟩
      refine ⟨mem_sup_right (mul_mem_mul hN0.1.1 hMfS), mem_ker.mpr ?_⟩
      change piL (N * Mf) = 0
      rw [piL_mul_of_compressed_two_one (h21 Mf hMfS), mem_ker.mp hN0.2]
      ext i j; simp
    have hK0le : finrank ℂ K0 ≤
        finrank ℂ (T ⊓ ker piL : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) := by
      calc finrank ℂ K0 = finrank ℂ (K0.map (LinearMap.mulRight ℂ Mf)) := by
            rw [← show range ((LinearMap.mulRight ℂ Mf).comp K0.subtype) =
                  K0.map (LinearMap.mulRight ℂ Mf) by
                rw [LinearMap.range_comp, K0.range_subtype],
              LinearMap.finrank_range_of_inj hMulInj]
        _ ≤ finrank ℂ (T ⊓ ker piL : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) :=
          finrank_mono hMulLe
    have hKeq : finrank ℂ K = finrank ℂ (K.map vLM) + finrank ℂ Kv := hKrn.symm
    have hTeq : finrank ℂ T = finrank ℂ (T.map piL) +
        finrank ℂ (T ⊓ ker piL : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) := hTrn.symm
    dsimp only [K0] at hK0le
    change finrank ℂ K ≤ finrank ℂ T; rw [hKeq, hTeq]; omega

end Matrix
