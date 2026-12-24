/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Irreducible.InvariantProjection
public import QICLean.Channel.KrausMap.KrausRank
public import QICLean.Kraus.WordSpan
public import TNLean.MPS.Tensor
import TNLean.MPS.FundamentalTheorem.Refinement.LowDimWordExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticRootRank
import QICLean.Kraus.Wielandt.KrausIterateChoi
import TNLean.MPS.FundamentalTheorem.Refinement.FaithfulBlockDecomp
import TNLean.MPS.FundamentalTheorem.Refinement.QutritRootRank
import QICLean.Channel.KrausMap.KrausRepresentation

/-!
# Low-rank arbitrary-dimension channel root-rank bounds

Combines arbitrary-dimension word expansion for low-dimensional and matrix-rank-`≤ 2` irreducible
matrix subspaces (`LowDimWordExpansion`, `QutritRootRank`) with the unified multi-block
word-expansion lift (`Channel.choiRank_le_pow_of_blockDecomp_hasWordExpansion` in
`QuarticRootRank`) to establish arbitrary-bond-dimension low-rank root-channel bounds for
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. `Channel.choiRank_le_pow_of_faithful_pow_choiRank_le_four` /
   `Channel.choiRank_le_pow_of_faithful_choiRank_le_four`: every faithful (or faithful-power)
   channel `F` with `choiRank F ≤ 4` satisfies `choiRank F ≤ choiRank (F ^ p)` across arbitrary
   bond dimension `D ∈ ℕ`.
2. `Channel.choiRank_le_pow_of_irreducible_wordSpan_rank_le_two`: every irreducible Kraus family
   whose operator span consists of matrices of rank at most `2` satisfies
   `choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p)` in arbitrary bond dimension `D`.
3. `Channel.finrank_block_wordSpan_pow_le`: isometric block-intertwining dimension bound on
   word-span powers used by `QuquartRootRank` (which establishes unconditional `d ≤ 4`, including
   qubit/qutrit `d ≤ 3`, Theorem 4.1 equivalence across arbitrary bond dimension `D`).

**Scope restriction (low Choi rank / rank-`≤ 2` operator spans across arbitrary bond dimension):**
Resolves all faithful channels of Choi rank `≤ 4` and all irreducible Kraus families whose operator
spans consist of matrices of rank at most `2` across every bond dimension `D ∈ ℕ`. General singular
nonunital roots with target physical dimension `d ≥ 5` and bond dimension `D ≥ 5` remain open; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (finrank_mono mul_mem_mul)
open MPTensor
open scoped Matrix BigOperators ComplexOrder

/-! ## Arbitrary-`D` low-rank channel root-rank bounds -/

namespace Channel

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
  have hMap : Kraus.mapLM K = F := LinearMap.ext fun X => (hK X).symm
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

/-- Isometric block-intertwining dimension bound on word-span powers: if `Vᴴ * V = 1` and
`K i * V = V * B i` for all `i`, then `dim ((wordSpan B 1) ^ n) ≤ dim ((wordSpan K 1) ^ n)`. -/
theorem finrank_block_wordSpan_pow_le {ι : Type*} {D d : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (B : MPTensor ι (Fin d))
    (V : Matrix (Fin D) (Fin d) ℂ) (hiso : Vᴴ * V = 1) (hint : ∀ i, K i * V = V * B i) (n : ℕ) :
    finrank ℂ ((Kraus.wordSpan B 1) ^ n : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) ≤
      finrank ℂ ((Kraus.wordSpan K 1) ^ n : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)) := by
  let conjV : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    ⟨⟨fun X => Vᴴ * X * V, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩,
      fun _ _ => by simp⟩
  have hInter : ∀ m : ℕ, (Kraus.wordSpan B 1) ^ m ≤
      ⟨⟨⟨{Y | ∃ X ∈ (Kraus.wordSpan K 1) ^ m, X * V = V * Y},
        fun ⟨X₁, hX₁, h1⟩ ⟨X₂, hX₂, h2⟩ => ⟨X₁ + X₂, ((Kraus.wordSpan K 1) ^ m).add_mem hX₁ hX₂,
          by rw [Matrix.add_mul, Matrix.mul_add, h1, h2]⟩⟩,
        ⟨0, ((Kraus.wordSpan K 1) ^ m).zero_mem, by simp⟩⟩,
        fun c _ ⟨X, hX, h1⟩ => ⟨c • X, ((Kraus.wordSpan K 1) ^ m).smul_mem c hX,
          by rw [Matrix.smul_mul, Matrix.mul_smul, h1]⟩⟩ := by
    intro m; induction m with
    | zero =>
        rw [pow_zero, Submodule.one_eq_span, Submodule.span_le]
        rintro _ rfl
        exact ⟨1, by rw [pow_zero, Submodule.one_eq_span]; exact Submodule.subset_span rfl,
          by simp⟩
    | succ m ih =>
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
  have hSub : (Kraus.wordSpan B 1) ^ n ≤ ((Kraus.wordSpan K 1) ^ n).map conjV := fun Y hY => by
    obtain ⟨X, hX, hXV⟩ := hInter n hY
    exact ⟨X, hX, by
      change Vᴴ * X * V = Y
      rw [Matrix.mul_assoc, hXV, ← Matrix.mul_assoc, hiso, Matrix.one_mul]⟩
  exact (finrank_mono hSub).trans (Submodule.finrank_map_le _ _)

/-- **Arbitrary-`D` irreducible matrix-rank-`≤ 2` operator-span root-rank bound.**
Every irreducible finite Kraus family `K` on `M_D(ℂ)` (`D ∈ ℕ`) whose operator span consists of
matrices of rank at most `2` satisfies `choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p)`
for all `p > 0`. Source context: arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_irreducible_wordSpan_rank_le_two
    {ι : Type*} [Fintype ι] {D p : ℕ} (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hIrr : Kraus.IsIrreducibleFamily K)
    (hRank : ∀ M ∈ Kraus.wordSpan K 1, finrank ℂ (LinearMap.range M.mulVecLin) ≤ 2)
    (hp : 0 < p) :
    choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p) :=
  choiRank_le_pow_of_hasWordExpansion K
    (Matrix.hasWordExpansion_of_irreducible_rank_le_two (Kraus.wordSpan K 1)
      (isIrreducible_wordSpan_one K hIrr) hRank) hp

end Channel
