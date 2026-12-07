/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Refinement.LowDimWordExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticRootRank

/-!
# Low-rank arbitrary-dimension channel root-rank bounds and unconditional qubit/qutrit Theorem 4.1

Combines arbitrary-dimension word expansion for low-dimensional and rank-`≤ 2` irreducible matrix
subspaces (`LowDimWordExpansion`, `RectRankTwoCompression`) with multi-block lifting
(`Matrix.finrank_le_wordExpand_pi`) to establish arbitrary-bond-dimension root-rank bounds and the
unconditional qubit/qutrit (`d ≤ 3`) Theorem 4.1 equivalence for
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. **Unified multi-block lift (`Channel.choiRank_le_pow_of_blockDecomp_hasWordExpansion`)**:
   lifts blockwise `Matrix.HasWordExpansion` across arbitrarily many orthogonal irreducible blocks
   in arbitrary bond dimension `D`.
2. **Low-rank faithful channel inequalities (arbitrary `D ∈ ℕ`, `p > 0`)**:
   - `Channel.choiRank_le_pow_of_faithful_pow_choiRank_le_four` /
     `Channel.choiRank_le_pow_of_faithful_choiRank_le_four`: every faithful (or faithful-power)
     channel `F` with `choiRank F ≤ 4` satisfies `choiRank F ≤ choiRank (F ^ p)`.
   - `Channel.choiRank_le_pow_of_faithful_pow_target_choiRank_le_three` /
     `Channel.choiRank_le_pow_of_faithful_target_choiRank_le_three`: every faithful (or
     faithful-power) channel `F` whose power satisfies `choiRank (F ^ p) ≤ 3` obeys
     `choiRank F ≤ choiRank (F ^ p)`.
   - `Channel.choiRank_le_pow_of_irreducible_krausRank_le_two`: every irreducible Kraus family
     whose operator span consists of rank-`≤ 2` matrices satisfies
     `choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p)` in arbitrary bond dimension `D`.
3. **Unconditional Theorem 4.1 for all qubit (`d ≤ 2`) and qutrit (`d ≤ 3`) MPS tensors across all
   bond dimensions `D ∈ ℕ`**:
   - Faithful converse for target Choi rank `≤ 3` and physical dimension `d ≤ 3`.
   - Full `IsPDivisibleChannel ↔ IsPRefinable` equivalence for all single-block periodic and
     irreducible-form-II tensors, and all multi-block unit-weight direct sums of periodic or
     irreducible-form-II blocks, with `d ≤ 3` and arbitrary bond dimensions.

**Scope restriction (low Choi rank / physical dimension `d ≤ 3` across arbitrary bond dimension):**
Resolves all qubit and qutrit (`d ≤ 3`) faithful targets across every bond dimension `D ∈ ℕ`
(single- and multi-block), all faithful channels of Choi rank `≤ 4`, and all irreducible rank-`≤ 2`
Kraus families across every `D ∈ ℕ`. General singular nonunital roots with target physical
dimension `d ≥ 4` and bond dimension `D ≥ 5` remain open; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open Module (finrank)
open Submodule (finrank_mono mul_mem_mul)
open MPTensor
open scoped Matrix BigOperators ComplexOrder

/-! ## Section 1: Unified arbitrary-`D` channel root-rank bounds -/

namespace Channel

private theorem wordSpan_eq_pow_one {ι : Type*} {D : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) :
    ∀ n : ℕ, Kraus.wordSpan K n = (Kraus.wordSpan K 1) ^ n
  | 0 => by rw [pow_zero, Kraus.wordSpan_zero, Submodule.one_eq_span]
  | n + 1 => by rw [Kraus.wordSpan_succ, pow_succ, wordSpan_eq_pow_one K n]

private theorem isIrreducible_wordSpan_one {ι : Type*} {D : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (hIrr : Kraus.IsIrreducibleFamily K) :
    ∀ W : Submodule ℂ (Fin D → ℂ),
      (∀ M ∈ Kraus.wordSpan K 1, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤ := fun W hW =>
  Kraus.isIrreducibleAction_of_isIrreducibleFamily K hIrr W fun i v hv =>
    hW (K i) (by rw [Kraus.wordSpan_one]; exact Submodule.subset_span ⟨i, rfl⟩) v hv

/-- **Unified arbitrary-`D` multi-block word-expansion lift.**
For any Kraus family `K` decomposing orthogonally into blocks whose Kraus spans each satisfy
`Matrix.HasWordExpansion`, `choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p)` holds for
every `p > 0` across arbitrary bond dimension `D`. Source context: arXiv:1708.00029, Theorem 4.1,
lines 812--818; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_blockDecomp_hasWordExpansion
    {ι : Type*} [Fintype ι] {D r : ℕ} {dim : Fin r → ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (blocks : (k : Fin r) → MPTensor ι (Fin (dim k)))
    (V : (k : Fin r) → Matrix (Fin D) (Fin (dim k)) ℂ)
    (hWE : ∀ k, Matrix.HasWordExpansion (Kraus.wordSpan (blocks k) 1))
    (hiso : ∀ k, (V k)ᴴ * V k = 1) (hsum : ∑ k, V k * (V k)ᴴ = 1)
    (horth : ∀ k l, k ≠ l → (V k)ᴴ * V l = 0)
    (hint : ∀ k i, K i * V k = V k * blocks k i) {p : ℕ} (hp : 0 < p) :
    choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p) := by
  let emb : (∀ k : Fin r, Matrix (Fin (dim k)) (Fin (dim k)) ℂ) →ₐ[ℂ]
      Matrix (Fin D) (Fin D) ℂ :=
    { toFun := fun X => ∑ k : Fin r, V k * X k * (V k)ᴴ, map_one' := by simpa using hsum
      map_mul' := fun X Y => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.sum_eq_single k (fun l _ h => by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (V k)ᴴ (V l), horth k l h.symm]
          simp) (fun h => absurd (Finset.mem_univ k) h)]
        simp only [Pi.mul_apply, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (V k)ᴴ (V k), hiso k, Matrix.one_mul]
      map_zero' := by simp
      map_add' := fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      commutes' := fun _ => by simp [Algebra.algebraMap_eq_smul_one, ← Finset.smul_sum, hsum] }
  have hembInj : Function.Injective emb := fun X Y hXY => funext fun k => by
    have hcomp (Z) : (V k)ᴴ * emb Z * V k = Z k := by
      simp only [emb, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        Matrix.mul_sum, Matrix.sum_mul]
      rw [Finset.sum_eq_single k (fun l _ h => by simp [← Matrix.mul_assoc, horth k l h.symm])
        (fun h => absurd (Finset.mem_univ k) h), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hiso k, Matrix.one_mul, Matrix.mul_assoc, hiso k, Matrix.mul_one]
    simpa only [hcomp] using congrArg (fun M => (V k)ᴴ * M * V k) hXY
  let S : Submodule ℂ (∀ k : Fin r, Matrix (Fin (dim k)) (Fin (dim k)) ℂ) :=
    Submodule.span ℂ (Set.range fun i k => blocks k i)
  have hMapOne : S.map emb.toLinearMap = Kraus.wordSpan K 1 := by
    rw [Kraus.wordSpan_one, Submodule.map_span, ← Set.range_comp]; congr 1; congr 1; funext i
    change ∑ k : Fin r, V k * blocks k i * (V k)ᴴ = K i
    rw [Finset.sum_congr rfl fun k _ => by rw [← hint k i, Matrix.mul_assoc],
      ← Matrix.mul_sum, hsum, mul_one]
  have hProj (k) : S.map (Pi.evalAlgHom ℂ _ k).toLinearMap = Kraus.wordSpan (blocks k) 1 := by
    rw [Kraus.wordSpan_one, Submodule.map_span, ← Set.range_comp]; rfl
  have hFin : finrank ℂ S ≤ finrank ℂ
      (S ^ p : Submodule ℂ (∀ k : Fin r, Matrix (Fin (dim k)) (Fin (dim k)) ℂ)) := by
    rw [← Matrix.wordExpand_self_eq_pow S hp]
    exact Matrix.finrank_le_wordExpand_pi S (fun k => by rw [hProj k]; exact hWE k) hp le_rfl
  rw [choiRank_mapLM_eq_finrank_wordSpan_one, ← Kraus.transferMap_block K p,
    choiRank_mapLM_eq_finrank_wordSpan_one, Kraus.wordSpan_block_one, wordSpan_eq_pow_one K p,
    ← hMapOne, ← Submodule.map_pow S emb p,
    (Submodule.equivMapOfInjective emb.toLinearMap hembInj S).symm.finrank_eq,
    (Submodule.equivMapOfInjective emb.toLinearMap hembInj (S ^ p)).symm.finrank_eq]
  exact hFin

/-- **Arbitrary-`D` faithful-power channel root-rank bound for `choiRank F ≤ 4`.**
Every channel `F` on `M_D(ℂ)` (`D ∈ ℕ`) with `choiRank F ≤ 4` whose `p`-th power (`p > 0`) fixes a
positive-definite matrix satisfies `choiRank F ≤ choiRank (F ^ p)`. Source context:
arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_pow_choiRank_le_four {D p : ℕ}
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hF : IsChannel F) (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : (F ^ p) ρ = ρ)
    (hRank : choiRank F ≤ 4) : choiRank F ≤ choiRank (F ^ p) := by
  obtain ⟨K, hK⟩ := Channel.hasKrausCard_choiRank_of_cp hF.cp
  have hMap : Kraus.transferMap K = F := LinearMap.ext fun X => (hK X).symm
  have hTP : IsLeftCanonical K := kraus_sum_conjTranspose_mul_of_tp K F hK hF.tp
  obtain ⟨r, dim, blocks, V, _, _, _, hirr, _, hiso, hsum, horth, hint, _, _, _, _⟩ :=
    MPSTensor.exists_unitary_irreducible_blockDecomp_of_leftCanonical_of_pow_posDef_fixedPoint
      K hTP hp hρ (by rwa [hMap])
  have hWE (k : Fin r) : Matrix.HasWordExpansion (Kraus.wordSpan (blocks k) 1) := by
    have hDim : finrank ℂ (Kraus.wordSpan (blocks k) 1) ≤ 4 := by
      rw [← choiRank_mapLM_eq_finrank_wordSpan_one]
      exact (choiRank_le_of_hasKrausCard ⟨blocks k, fun _ => rfl⟩).trans hRank
    exact Matrix.hasWordExpansion_of_irreducible_finrank_le_four _
      (isIrreducible_wordSpan_one (blocks k) (hirr k)) hDim
  rw [← hMap]
  exact choiRank_le_pow_of_blockDecomp_hasWordExpansion K blocks V hWE hiso hsum horth hint hp

/-- **Arbitrary-`D` faithful channel root-rank bound for `choiRank F ≤ 4`.**
Every faithful channel `F` on `M_D(ℂ)` (`D ∈ ℕ`) with `choiRank F ≤ 4` satisfies
`choiRank F ≤ choiRank (F ^ p)` for all `p > 0`. Source context: arXiv:1708.00029, Theorem 4.1,
lines 812--818; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_choiRank_le_four {D p : ℕ}
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hF : IsChannel F) (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : F ρ = ρ)
    (hRank : choiRank F ≤ 4) : choiRank F ≤ choiRank (F ^ p) :=
  choiRank_le_pow_of_faithful_pow_choiRank_le_four hF hp hρ
    (fixedPoint_pow_of_fixedPoint hFix p) hRank

private def conjVLM {D d : ℕ} (V : Matrix (Fin D) (Fin d) ℂ) :
    Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  ⟨⟨fun X => Vᴴ * X * V, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩,
    fun _ _ => by simp⟩

private theorem block_wordSpan_pow_le_map {ι : Type*} {D d : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (B : MPTensor ι (Fin d))
    (V : Matrix (Fin D) (Fin d) ℂ) (hiso : Vᴴ * V = 1) (hint : ∀ i, K i * V = V * B i) :
    ∀ n : ℕ, (Kraus.wordSpan B 1) ^ n ≤ ((Kraus.wordSpan K 1) ^ n).map (conjVLM V) := by
  have hInter : ∀ n : ℕ, (Kraus.wordSpan B 1) ^ n ≤
      ⟨⟨⟨{Y | ∃ X ∈ (Kraus.wordSpan K 1) ^ n, X * V = V * Y},
        fun ⟨X₁, hX₁, h1⟩ ⟨X₂, hX₂, h2⟩ => ⟨X₁ + X₂, ((Kraus.wordSpan K 1) ^ n).add_mem hX₁ hX₂,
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
              fun ⟨A₁, hA₁, h1'⟩ ⟨A₂, hA₂, h2'⟩ => ⟨A₁ + A₂, (Kraus.wordSpan K 1).add_mem hA₁ hA₂,
                by rw [Matrix.add_mul, Matrix.mul_add, h1', h2']⟩⟩,
              ⟨0, (Kraus.wordSpan K 1).zero_mem, by simp⟩⟩,
              fun c _ ⟨A, hA, h1'⟩ => ⟨c • A, (Kraus.wordSpan K 1).smul_mem c hA,
                by rw [Matrix.smul_mul, Matrix.mul_smul, h1']⟩⟩ := by
          rw [Kraus.wordSpan_one, Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact ⟨K i, by rw [Kraus.wordSpan_one]; exact Submodule.subset_span ⟨i, rfl⟩, hint i⟩
        obtain ⟨X₂, hX₂, h2⟩ := hOne hY₂
        exact ⟨X₁ * X₂, by rw [pow_succ]; exact mul_mem_mul hX₁ hX₂, by
          rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]⟩
  intro n Y hY
  obtain ⟨X, hX, hXV⟩ := hInter n hY
  exact ⟨X, hX, by
    change Vᴴ * X * V = Y
    rw [Matrix.mul_assoc, hXV, ← Matrix.mul_assoc, hiso, Matrix.one_mul]⟩

/-- **Arbitrary-`D` faithful-power channel root-rank bound for target Choi rank `≤ 3`.**
Every channel `F` on `M_D(ℂ)` (`D ∈ ℕ`) whose `p`-th power (`p > 0`) fixes a positive-definite
matrix and satisfies `choiRank (F ^ p) ≤ 3` obeys `choiRank F ≤ choiRank (F ^ p)`. Source context:
arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_pow_target_choiRank_le_three {D p : ℕ}
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hF : IsChannel F) (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : (F ^ p) ρ = ρ)
    (hTarget : choiRank (F ^ p) ≤ 3) : choiRank F ≤ choiRank (F ^ p) := by
  obtain ⟨K, hK⟩ := Channel.hasKrausCard_choiRank_of_cp hF.cp
  have hMap : Kraus.transferMap K = F := LinearMap.ext fun X => (hK X).symm
  have hTP : IsLeftCanonical K := kraus_sum_conjTranspose_mul_of_tp K F hK hF.tp
  obtain ⟨r, dim, blocks, V, _, _, _, hirr, _, hiso, hsum, horth, hint, _, _, _, _⟩ :=
    MPSTensor.exists_unitary_irreducible_blockDecomp_of_leftCanonical_of_pow_posDef_fixedPoint
      K hTP hp hρ (by rwa [hMap])
  have hPowFin : finrank ℂ ((Kraus.wordSpan K 1) ^ p : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)) ≤
      3 := by
    rw [← wordSpan_eq_pow_one K p, ← Kraus.wordSpan_block_one,
      ← choiRank_mapLM_eq_finrank_wordSpan_one]
    change choiRank (Kraus.transferMap (Kraus.block K p)) ≤ 3
    rw [Kraus.transferMap_block, hMap]
    exact hTarget
  have hWE (k : Fin r) : Matrix.HasWordExpansion (Kraus.wordSpan (blocks k) 1) := by
    have hIrrk := isIrreducible_wordSpan_one (blocks k) (hirr k)
    have hBlkPowLe3 : finrank ℂ ((Kraus.wordSpan (blocks k) 1) ^ p :
        Submodule ℂ (Matrix (Fin (dim k)) (Fin (dim k)) ℂ)) ≤ 3 :=
      (finrank_mono (block_wordSpan_pow_le_map K (blocks k) (V k) (hiso k) (hint k) p)).trans
        ((Submodule.finrank_map_le _ _).trans hPowFin)
    have hBlkLe4 : finrank ℂ (Kraus.wordSpan (blocks k) 1) ≤ 4 := by
      by_contra hgt; push Not at hgt
      have hge4 := Matrix.four_le_finrank_pow_of_irreducible _ hIrrk (by omega) hp
      omega
    exact Matrix.hasWordExpansion_of_irreducible_finrank_le_four _ hIrrk hBlkLe4
  rw [← hMap]
  exact choiRank_le_pow_of_blockDecomp_hasWordExpansion K blocks V hWE hiso hsum horth hint hp

/-- **Arbitrary-`D` faithful channel root-rank bound for target Choi rank `≤ 3`.**
Every faithful channel `F` on `M_D(ℂ)` (`D ∈ ℕ`) with `choiRank (F ^ p) ≤ 3` (`p > 0`) satisfies
`choiRank F ≤ choiRank (F ^ p)`. Source context: arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_target_choiRank_le_three {D p : ℕ}
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hF : IsChannel F) (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : F ρ = ρ)
    (hTarget : choiRank (F ^ p) ≤ 3) : choiRank F ≤ choiRank (F ^ p) :=
  choiRank_le_pow_of_faithful_pow_target_choiRank_le_three hF hp hρ
    (fixedPoint_pow_of_fixedPoint hFix p) hTarget

/-- **Arbitrary-`D` irreducible rank-`≤ 2` Kraus-span root-rank bound.**
Every irreducible finite Kraus family `K` on `M_D(ℂ)` (`D ∈ ℕ`) whose operator span consists of
matrices of rank at most `2` satisfies `choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p)`
for all `p > 0`. Source context: arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_irreducible_krausRank_le_two
    {ι : Type*} [Fintype ι] {D p : ℕ} (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hIrr : Kraus.IsIrreducibleFamily K)
    (hRank : ∀ M ∈ Kraus.wordSpan K 1, finrank ℂ (LinearMap.range M.mulVecLin) ≤ 2)
    (hp : 0 < p) :
    choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p) := by
  have hWE := Matrix.hasWordExpansion_of_irreducible_rank_le_two (Kraus.wordSpan K 1)
    (isIrreducible_wordSpan_one K hIrr) hRank
  calc choiRank (Kraus.mapLM K)
      = finrank ℂ (Kraus.wordSpan K 1) := choiRank_mapLM_eq_finrank_wordSpan_one K
    _ ≤ finrank ℂ ((Kraus.wordSpan K 1) ^ p : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)) := by
        rw [← Matrix.wordExpand_self_eq_pow _ hp]; exact hWE p hp _ le_rfl
    _ = choiRank ((Kraus.mapLM K) ^ p) := by
        rw [← wordSpan_eq_pow_one K p, ← Kraus.wordSpan_block_one,
          ← choiRank_mapLM_eq_finrank_wordSpan_one]
        exact congrArg choiRank (Kraus.transferMap_block K p)

end Channel

/-! ## Section 2: Unconditional qubit/qutrit (`d ≤ 3`) Theorem 4.1 across all bond dimensions -/

namespace MPSTensor

private theorem exists_posDef_fixedPoint_of_isPeriodic {d D m : ℕ} (B : MPSTensor d D)
    (hPer : IsPeriodic m B) :
    ∃ ρ : Matrix (Fin D) (Fin D) ℂ, ρ.PosDef ∧ Kraus.transferMap B ρ = ρ := by
  obtain ⟨U, hFormII, _, _, _⟩ := hPer.exists_unitary_isIrreducibleFormIIBlock
  obtain ⟨Λ, hΛpd, _, _, hΛfix⟩ := hFormII.exists_diag_fixedPoint
  let Um : Matrix (Fin D) (Fin D) ℂ := U
  have hUUh : Um * Umᴴ = 1 := Unitary.mul_star_self_of_mem U.2
  have hPD : (Um * Λ * Umᴴ).PosDef :=
    hΛpd.mul_mul_conjTranspose_same (B := Um) fun x y hxy => by
      have h := congrArg (· ᵥ* Umᴴ) hxy
      rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hUUh, Matrix.vecMul_one,
        Matrix.vecMul_one] at h
  refine ⟨Um * Λ * Umᴴ, hPD, ?_⟩
  have hconj : Kraus.transferMap (fun i => Umᴴ * B i * Um) Λ =
      Umᴴ * Kraus.transferMap B (Um * Λ * Umᴴ) * Um := transferMap_unitaryConj B U Λ
  simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc Um Umᴴ, hUUh, Matrix.one_mul,
    Matrix.mul_one] using congrArg (fun M => Um * M * Umᴴ) (hconj.symm.trans hΛfix)

/-- **Unconditional Theorem 4.1 converse for faithful tensors with transfer Choi rank `≤ 3`
(arbitrary `D`).** Channel `p`-divisibility implies `p`-refinability for every faithful tensor
`B : MPSTensor d D` whose transfer map has Choi rank at most `3`. Source context:
arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_isPDivisibleChannel_of_faithful_of_choiRank_le_three
    {d D p : ℕ} (B : MPSTensor d D) (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : Kraus.transferMap B ρ = ρ)
    (hChoi : Channel.choiRank (Kraus.transferMap B) ≤ 3)
    (hDiv : IsPDivisibleChannel (Kraus.transferMap B) p) : IsPRefinable B p := by
  obtain ⟨F, hF, hpow⟩ := hDiv
  exact isPRefinable_of_cp_root_choiRank_le_transferMap B hp hF.cp hpow
    (hpow ▸ Channel.choiRank_le_pow_of_faithful_pow_target_choiRank_le_three hF hp hρ
      (hpow ▸ hFix) (hpow ▸ hChoi))

/-- **Unconditional Theorem 4.1 converse for all faithful qubit and qutrit (`d ≤ 3`) tensors across
arbitrary bond dimension `D`.** Source context: arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_isPDivisibleChannel_of_faithful_of_physDim_le_three
    {d D p : ℕ} (hd : d ≤ 3) (B : MPSTensor d D) (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : Kraus.transferMap B ρ = ρ)
    (hDiv : IsPDivisibleChannel (Kraus.transferMap B) p) : IsPRefinable B p :=
  isPRefinable_of_isPDivisibleChannel_of_faithful_of_choiRank_le_three B hp hρ hFix
    ((Channel.choiRank_le_of_hasKrausCard ⟨B, fun _ => by simp⟩).trans hd) hDiv

/-- **Unconditional Theorem 4.1 equivalence for single-block periodic qubit/qutrit (`d ≤ 3`)
tensors across all bond dimensions `D ∈ ℕ`.** Source context: arXiv:1708.00029, Theorem 4.1,
lines 715--818; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_of_isPeriodic_of_physDim_le_three
    {d D m p : ℕ} (hd : d ≤ 3) (B : MPSTensor d D) (hPer : IsPeriodic m B) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.transferMap B) p ↔ IsPRefinable B p := by
  refine ⟨fun hDiv => ?_, isPDivisibleChannel_of_isPRefinable_of_isPeriodic B hPer hp⟩
  obtain ⟨ρ, hρ, hFix⟩ := exists_posDef_fixedPoint_of_isPeriodic B hPer
  exact isPRefinable_of_isPDivisibleChannel_of_faithful_of_physDim_le_three hd B hp hρ hFix hDiv

/-- **Unconditional Theorem 4.1 equivalence for single-block irreducible-form-II qubit/qutrit
(`d ≤ 3`) tensors across all bond dimensions `D ∈ ℕ`.** Source context: arXiv:1708.00029,
Theorem 4.1, lines 715--818; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_of_isIrreducibleFormIIBlock_of_physDim_le_three
    {d D p : ℕ} (hd : d ≤ 3) (B : MPSTensor d D) (hB : IsIrreducibleFormIIBlock B) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.transferMap B) p ↔ IsPRefinable B p :=
  let ⟨_, hPer⟩ := hB.exists_isPeriodic
  isPDivisibleChannel_iff_isPRefinable_of_isPeriodic_of_physDim_le_three hd B hPer hp

/-- **Unconditional multi-block Theorem 4.1 equivalence for all unit-weight periodic qubit/qutrit
(`d ≤ 3`) block sums across arbitrary bond dimensions.** Source context: arXiv:1708.00029,
Theorem 4.1, lines 715--818; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_physDim_le_three
    {d r p : ℕ} {dim : Fin r → ℕ} (hd : d ≤ 3)
    (B : (k : Fin r) → MPSTensor d (dim k)) (μ : Fin r → ℂ) (hμ : ∀ k, ‖μ k‖ = 1)
    (period : Fin r → ℕ) (hPer : ∀ k, IsPeriodic (period k) (B k)) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.transferMap (toTensorFromBlocks μ B)) p ↔
      IsPRefinable (toTensorFromBlocks μ B) p := by
  refine ⟨fun hDiv => ?_,
    isPDivisibleChannel_of_isPRefinable_toTensorFromBlocks B μ hμ period hPer hp⟩
  obtain ⟨ρ, hρ, hFix⟩ :=
    exists_posDef_fixedPoint_toTensorFromBlocks_of_isPeriodic B μ hμ period hPer
  exact isPRefinable_of_isPDivisibleChannel_of_faithful_of_physDim_le_three hd _ hp hρ hFix hDiv

set_option linter.style.longLine false in
/-- **Unconditional multi-block Theorem 4.1 equivalence for all unit-weight irreducible-form-II
qubit/qutrit (`d ≤ 3`) block sums across arbitrary bond dimensions.** Source context:
arXiv:1708.00029, Theorem 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem
    isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_isIrreducibleFormIIBlock_of_physDim_le_three
    {d r p : ℕ} {dim : Fin r → ℕ} (hd : d ≤ 3)
    (B : (k : Fin r) → MPSTensor d (dim k)) (μ : Fin r → ℂ) (hμ : ∀ k, ‖μ k‖ = 1)
    (hFormII : ∀ k, IsIrreducibleFormIIBlock (B k)) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.transferMap (toTensorFromBlocks μ B)) p ↔
      IsPRefinable (toTensorFromBlocks μ B) p := by
  classical
  choose period hPer using fun k => (hFormII k).exists_isPeriodic
  exact isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_physDim_le_three hd B μ hμ
    period hPer hp

end MPSTensor
