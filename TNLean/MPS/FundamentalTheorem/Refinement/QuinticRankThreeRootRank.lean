/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticRootRank
import TNLean.MPS.FundamentalTheorem.Refinement.LowDimWordExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.QuinticCompressedExpansion

/-!
# Quintic rank-at-most-three, `(3, 1)`-, and `(4, 2)`-compressed root-rank bounds

Assembles `Matrix.allSingular_rank_le_three_compressed_codim_two_or_transpose`
(`RectRankThreeCompression`) and `Matrix.hasWordExpansion_of_compressed_three_one` /
`Matrix.hasWordExpansion_of_compressed_four_two` (`QuinticCompressedExpansion`) with the multi-block
word-expansion lift (`Channel.choiRank_le_pow_of_blockDecomp_hasWordExpansion` in
`QuarticRootRank`) and reducible `D = 5` resolution to advance de las
Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818, at `D = 5`:

1. **Matrix word expansion (`Matrix` namespace)**:
   - `Matrix.hasWordExpansion_of_irreducible_rank_le_three_fin_five` and
     `Matrix.hasWordExpansion_of_irreducible_rank_le_three_le_five`: full `HasWordExpansion` for
     every irreducible subspace of `M_d(ℂ)` (`d ≤ 5`) whose elements all have rank at most `3`.
   - `Matrix.hasWordExpansion_of_irreducible_fin_five_frontier`: unified `D = 5` irreducible
     word-expansion criterion covering invertible-containing, dimension-`≤ 4`, rank-`≤ 3`,
     `(4, 1)`-compressed, `(3, 1)`-compressed, `(4, 2)`-compressed, and skew-equivalent subspaces.
2. **Channel Choi-rank bounds and multi-block lifting (`Channel` namespace)**:
   - `Channel.choiRank_le_pow_of_irreducible_rank_le_three_fin_five`,
     `Channel.choiRank_le_pow_of_irreducible_compressed_three_one`, and
     `Channel.choiRank_le_pow_of_irreducible_compressed_four_two` for irreducible Kraus families on
     `M_5(ℂ)`.
   - `Channel.choiRank_le_pow_of_faithful_pow_rank_le_three_fin_five`,
     `Channel.choiRank_le_pow_of_faithful_pow_compressed_three_one`, and
     `Channel.choiRank_le_pow_of_faithful_pow_compressed_four_two` for channels on `M_5(ℂ)` with a
     faithful power (no irreducibility assumption on the root).
   - `Channel.choiRank_le_pow_of_irreducible_blockDecomp_le_five_rank_le_three`: arbitrary-`D`
     multi-block lifting when every irreducible block has dimension `≤ 4` or dimension `5` with
     operator-span rank at most `3`.
3. **MPS Theorem 4.1 converses and equivalences (`MPSTensor` namespace)**:
   - Converse (`IsPDivisibleChannel → IsPRefinable`) and periodic equivalence
     (`IsPDivisibleChannel ↔ IsPRefinable`) for irreducible `D = 5` tensors whose channel roots
     have operator-span rank at most `3`, `(3, 1)`-compressed span, or `(4, 2)`-compressed span.

**Scope restriction (quintic rank-`≤ 3` and `(3, 1)`/`(4, 2)`-compressed roots):** Resolves all
`D = 5` irreducible roots with operator-span rank `≤ 3` or `(3, 1)`- or `(4, 2)`-compressed span
(and their faithful-power and multi-block lifts), narrowing the remaining `D = 5` frontier strictly
to irreducible all-singular nonunital roots of Choi rank `≥ 5` containing a rank-`4` matrix that are
not `(4, 1)`-, `(3, 1)`-, `(4, 2)`-compressed, or skew-equivalent. See
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open Module (finrank)
open LinearMap (range)
open MPTensor
open scoped Matrix BigOperators ComplexOrder

/-! ## Section 1: Quintic and `d ≤ 5` rank-at-most-three word expansion -/

namespace Matrix

/-- **Word expansion for irreducible rank-`≤ 3` subspaces of `M_5(ℂ)`.**
Combines `allSingular_rank_le_three_compressed_codim_two_or_transpose` with
`hasWordExpansion_of_compressed_three_one` and transpose duality (`hasWordExpansion_iff_transpose`).
Source context: arXiv:1708.00029, Theorem 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem hasWordExpansion_of_irreducible_rank_le_three_fin_five
    (S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ))
    (hIrred : ∀ U : Submodule ℂ (Fin 5 → ℂ),
      (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hRank : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 3) :
    HasWordExpansion S := by
  have hNoR := no_right_ker_of_irreducible (d := 5) (by omega) hIrred
  have hNoL := no_left_ker_of_irreducible (d := 5) (by omega) hIrred
  rcases allSingular_rank_le_three_compressed_codim_two_or_transpose (d := 5) (by omega) S
      hNoR hNoL hRank with ⟨V, W, hV, hW, hComp⟩ | ⟨V, W, hV, hW, hComp⟩
  · exact hasWordExpansion_of_compressed_three_one S hIrred hV hW hComp
  · let ST := S.map (Matrix.transposeLinearEquiv (Fin 5) (Fin 5) ℂ ℂ).toLinearMap
    have hIrredT : ∀ U : Submodule ℂ (Fin 5 → ℂ),
        (∀ M ∈ ST, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤ :=
      (isIrreducible_iff_transpose S).mp hIrred
    have hExpT : HasWordExpansion ST :=
      hasWordExpansion_of_compressed_three_one ST hIrredT hV hW (by
        rintro _ ⟨M, hM, rfl⟩ v hv; exact hComp M hM v hv)
    exact (hasWordExpansion_iff_transpose S).mpr hExpT

/-- **Word expansion for irreducible rank-`≤ 3` subspaces of `M_d(ℂ)` (`d ≤ 5`).**
Combines unconditional `d ≤ 4` word expansion (`hasWordExpansion_of_irreducible_le_four`) with the
`d = 5` rank-`≤ 3` theorem (`hasWordExpansion_of_irreducible_rank_le_three_fin_five`). Source
context: arXiv:1708.00029, Theorem 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem hasWordExpansion_of_irreducible_rank_le_three_le_five {d : ℕ} (hd : d ≤ 5)
    (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hIrred : ∀ U : Submodule ℂ (Fin d → ℂ),
      (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hRank : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 3) :
    HasWordExpansion S := by
  by_cases hle4 : d ≤ 4
  · exact hasWordExpansion_of_irreducible_le_four hle4 S hIrred
  · have hd5 : d = 5 := by omega
    subst hd5
    exact hasWordExpansion_of_irreducible_rank_le_three_fin_five S hIrred hRank

/-- **Unified `D = 5` irreducible word-expansion frontier.**
An irreducible subspace `S ≤ M_5(ℂ)` satisfies `HasWordExpansion S` whenever it contains an
invertible matrix, has dimension at most `4`, consists of matrices of rank at most `3`, is
`(4, 1)`-, `(3, 1)`-, or `(4, 2)`-compressed, or is left-right equivalent to `Skew_5(ℂ)`. Source
context: arXiv:1708.00029, Theorem 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem hasWordExpansion_of_irreducible_fin_five_frontier
    (S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ))
    (hIrred : ∀ U : Submodule ℂ (Fin 5 → ℂ),
      (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hCase : (∃ G ∈ S, IsUnit G) ∨ finrank ℂ S ≤ 4 ∨
      (∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 3) ∨
      (∃ V W : Submodule ℂ (Fin 5 → ℂ), finrank ℂ V = 4 ∧ finrank ℂ W = 1 ∧
        ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
      (∃ V W : Submodule ℂ (Fin 5 → ℂ), finrank ℂ V = 3 ∧ finrank ℂ W = 1 ∧
        ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
      (∃ V W : Submodule ℂ (Fin 5 → ℂ), finrank ℂ V = 4 ∧ finrank ℂ W = 2 ∧
        ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
      (∃ P Q : Matrix (Fin 5) (Fin 5) ℂ, IsUnit P ∧ IsUnit Q ∧
        ∀ K : Matrix (Fin 5) (Fin 5) ℂ, Kᵀ = -K ↔ ∃ M ∈ S, P * M * Q = K)) :
    HasWordExpansion S := by
  rcases hCase with ⟨G, hG, hGu⟩ | hLe4 | hRk3 | ⟨V, W, hV, hW, hC⟩ |
    ⟨V, W, hV, hW, hC⟩ | ⟨V, W, hV, hW, hC⟩ | ⟨P, Q, hP, hQ, hSk⟩
  · exact hasWordExpansion_of_unit_mem hG hGu
  · exact hasWordExpansion_of_irreducible_finrank_le_four (by omega) hIrred hLe4
  · exact hasWordExpansion_of_irreducible_rank_le_three_fin_five S hIrred hRk3
  · exact hasWordExpansion_of_compressed_pred_one (d := 5) (by omega) S hIrred V W hV hW hC
  · exact hasWordExpansion_of_compressed_three_one S hIrred hV hW hC
  · exact hasWordExpansion_of_compressed_four_two S hIrred hV hW hC
  · exact hasWordExpansion_of_equiv_skew (d := 5) (by omega) hP hQ hSk

end Matrix

/-! ## Section 2: Quintic channel Choi-rank bounds and multi-block lifting -/

namespace Channel

private theorem isIrreducible_wordSpan_one {ι : Type*} {D : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (hIrr : Kraus.IsIrreducibleFamily K) :
    ∀ W : Submodule ℂ (Fin D → ℂ),
      (∀ M ∈ Kraus.wordSpan K 1, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤ := fun W hW =>
  Kraus.isIrreducibleAction_of_isIrreducibleFamily K hIrr W fun i v hv =>
    hW (K i) (by rw [Kraus.wordSpan_one]; exact Submodule.subset_span ⟨i, rfl⟩) v hv

private theorem choiRank_le_pow_of_hasWordExpansion {ι : Type*} [Fintype ι] {D p : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (hWE : Matrix.HasWordExpansion (Kraus.wordSpan K 1))
    (hp : 0 < p) : choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p) := by
  calc choiRank (Kraus.mapLM K)
      = finrank ℂ (Kraus.wordSpan K 1) := choiRank_mapLM_eq_finrank_wordSpan_one K
    _ ≤ finrank ℂ ((Kraus.wordSpan K 1) ^ p : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)) := by
        rw [← Matrix.wordExpand_self_eq_pow _ hp]; exact hWE p hp _ le_rfl
    _ = choiRank ((Kraus.mapLM K) ^ p) := by
        rw [← Kraus.wordSpan_eq_pow_one K p, ← Kraus.wordSpan_block_one,
          ← choiRank_mapLM_eq_finrank_wordSpan_one]
        exact congrArg choiRank (Kraus.transferMap_block K p)

/-- **`D = 5` irreducible matrix-rank-`≤ 3` operator-span root-rank bound.**
Every irreducible finite Kraus family `K` on `M_5(ℂ)` whose operator span consists of matrices of
rank at most `3` satisfies `choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p)` for all
`p > 0`. Source context: arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_irreducible_rank_le_three_fin_five
    {ι : Type*} [Fintype ι] {p : ℕ} (K : ι → Matrix (Fin 5) (Fin 5) ℂ)
    (hIrr : Kraus.IsIrreducibleFamily K)
    (hRank : ∀ M ∈ Kraus.wordSpan K 1, finrank ℂ (range M.mulVecLin) ≤ 3) (hp : 0 < p) :
    choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p) :=
  choiRank_le_pow_of_hasWordExpansion K
    (Matrix.hasWordExpansion_of_irreducible_rank_le_three_fin_five (Kraus.wordSpan K 1)
      (isIrreducible_wordSpan_one K hIrr) hRank) hp

/-- **`D = 5` irreducible `(3, 1)`-compressed operator-span root-rank bound.**
Source context: arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_irreducible_compressed_three_one
    {ι : Type*} [Fintype ι] {p : ℕ} (K : ι → Matrix (Fin 5) (Fin 5) ℂ)
    (hIrr : Kraus.IsIrreducibleFamily K)
    {V W : Submodule ℂ (Fin 5 → ℂ)} (hV : finrank ℂ V = 3) (hW : finrank ℂ W = 1)
    (hComp : ∀ M ∈ Kraus.wordSpan K 1, ∀ v ∈ V, M *ᵥ v ∈ W) (hp : 0 < p) :
    choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p) :=
  choiRank_le_pow_of_hasWordExpansion K
    (Matrix.hasWordExpansion_of_compressed_three_one (Kraus.wordSpan K 1)
      (isIrreducible_wordSpan_one K hIrr) hV hW hComp) hp

/-- **`D = 5` irreducible `(4, 2)`-compressed operator-span root-rank bound.**
Source context: arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_irreducible_compressed_four_two
    {ι : Type*} [Fintype ι] {p : ℕ} (K : ι → Matrix (Fin 5) (Fin 5) ℂ)
    (hIrr : Kraus.IsIrreducibleFamily K)
    {V W : Submodule ℂ (Fin 5 → ℂ)} (hV : finrank ℂ V = 4) (hW : finrank ℂ W = 2)
    (hComp : ∀ M ∈ Kraus.wordSpan K 1, ∀ v ∈ V, M *ᵥ v ∈ W) (hp : 0 < p) :
    choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p) :=
  choiRank_le_pow_of_hasWordExpansion K
    (Matrix.hasWordExpansion_of_compressed_four_two (Kraus.wordSpan K 1)
      (isIrreducible_wordSpan_one K hIrr) hV hW hComp) hp

/-- **Faithful-power `D = 5` channel root-rank bound for rank-`≤ 3` operator spans (no
irreducibility hypothesis on the root).** Combines the reducible `D = 5` resolution with
`choiRank_le_pow_of_irreducible_rank_le_three_fin_five`. Source context: arXiv:1708.00029,
Theorem 4.1, lines 812--818; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_pow_rank_le_three_fin_five
    {ι : Type*} [Fintype ι] {p : ℕ} (K : ι → Matrix (Fin 5) (Fin 5) ℂ)
    (hChan : IsChannel (Kraus.mapLM K)) (hp : 0 < p)
    {ρ : Matrix (Fin 5) (Fin 5) ℂ} (hρ : ρ.PosDef) (hFix : ((Kraus.mapLM K) ^ p) ρ = ρ)
    (hRank : ∀ M ∈ Kraus.wordSpan K 1, finrank ℂ (range M.mulVecLin) ≤ 3) :
    choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p) := by
  by_cases hIrr : IsIrreducibleMap (Kraus.mapLM K)
  · exact choiRank_le_pow_of_irreducible_rank_le_three_fin_five K
      (Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM K hIrr) hRank hp
  · exact choiRank_le_pow_of_faithful_pow_not_irreducible_fin_five hChan hIrr hp hρ hFix

/-- **Faithful-power `D = 5` channel root-rank bound for `(3, 1)`-compressed operator spans (no
irreducibility hypothesis on the root).** Source context: arXiv:1708.00029, Theorem 4.1,
lines 812--818; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_pow_compressed_three_one
    {ι : Type*} [Fintype ι] {p : ℕ} (K : ι → Matrix (Fin 5) (Fin 5) ℂ)
    (hChan : IsChannel (Kraus.mapLM K)) (hp : 0 < p)
    {ρ : Matrix (Fin 5) (Fin 5) ℂ} (hρ : ρ.PosDef) (hFix : ((Kraus.mapLM K) ^ p) ρ = ρ)
    {V W : Submodule ℂ (Fin 5 → ℂ)} (hV : finrank ℂ V = 3) (hW : finrank ℂ W = 1)
    (hComp : ∀ M ∈ Kraus.wordSpan K 1, ∀ v ∈ V, M *ᵥ v ∈ W) :
    choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p) := by
  by_cases hIrr : IsIrreducibleMap (Kraus.mapLM K)
  · exact choiRank_le_pow_of_irreducible_compressed_three_one K
      (Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM K hIrr) hV hW hComp hp
  · exact choiRank_le_pow_of_faithful_pow_not_irreducible_fin_five hChan hIrr hp hρ hFix

/-- **Faithful-power `D = 5` channel root-rank bound for `(4, 2)`-compressed operator spans (no
irreducibility hypothesis on the root).** Source context: arXiv:1708.00029, Theorem 4.1,
lines 812--818; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_pow_compressed_four_two
    {ι : Type*} [Fintype ι] {p : ℕ} (K : ι → Matrix (Fin 5) (Fin 5) ℂ)
    (hChan : IsChannel (Kraus.mapLM K)) (hp : 0 < p)
    {ρ : Matrix (Fin 5) (Fin 5) ℂ} (hρ : ρ.PosDef) (hFix : ((Kraus.mapLM K) ^ p) ρ = ρ)
    {V W : Submodule ℂ (Fin 5 → ℂ)} (hV : finrank ℂ V = 4) (hW : finrank ℂ W = 2)
    (hComp : ∀ M ∈ Kraus.wordSpan K 1, ∀ v ∈ V, M *ᵥ v ∈ W) :
    choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p) := by
  by_cases hIrr : IsIrreducibleMap (Kraus.mapLM K)
  · exact choiRank_le_pow_of_irreducible_compressed_four_two K
      (Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM K hIrr) hV hW hComp hp
  · exact choiRank_le_pow_of_faithful_pow_not_irreducible_fin_five hChan hIrr hp hρ hFix

/-- **Arbitrary-`D` multi-block lift for blocks of dimension `≤ 4` or rank-`≤ 3` dimension-`5`
blocks.** Source context: arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_irreducible_blockDecomp_le_five_rank_le_three
    {ι : Type*} [Fintype ι] {D r : ℕ} {dim : Fin r → ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (blocks : (k : Fin r) → MPTensor ι (Fin (dim k)))
    (V : (k : Fin r) → Matrix (Fin D) (Fin (dim k)) ℂ)
    (hle5 : ∀ k, dim k ≤ 5) (hirr : ∀ k, Kraus.IsIrreducibleFamily (blocks k))
    (hBlock : ∀ k, dim k ≤ 4 ∨
      ∀ M ∈ Kraus.wordSpan (blocks k) 1, finrank ℂ (range M.mulVecLin) ≤ 3)
    (hiso : ∀ k, (V k)ᴴ * V k = 1) (hsum : ∑ k, V k * (V k)ᴴ = 1)
    (horth : ∀ k l, k ≠ l → (V k)ᴴ * V l = 0)
    (hint : ∀ k i, K i * V k = V k * blocks k i) {p : ℕ} (hp : 0 < p) :
    choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p) :=
  choiRank_le_pow_of_blockDecomp_hasWordExpansion K blocks V (fun k => by
    rcases hBlock k with hle4 | hRk3
    · exact Matrix.hasWordExpansion_of_irreducible_le_four hle4 _
        (isIrreducible_wordSpan_one (blocks k) (hirr k))
    · exact Matrix.hasWordExpansion_of_irreducible_rank_le_three_le_five (hle5 k) _
        (isIrreducible_wordSpan_one (blocks k) (hirr k)) hRk3)
    hiso hsum horth hint hp

end Channel

/-! ## Section 3: Quintic MPS Theorem 4.1 converses and equivalences -/

namespace MPSTensor

private theorem isIrreducibleFamily_of_pow_mapLM {k D p : ℕ}
    (K : MPSTensor k D) {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hMap : Kraus.mapLM K = F) (hIrrPow : IsIrreducibleMap (F ^ p)) :
    Kraus.IsIrreducibleFamily K := by
  have hPow : Kraus.mapLM (Kraus.block K p) = F ^ p :=
    (Kraus.transferMap_block K p).trans (congrArg (· ^ p) hMap)
  exact isIrreducibleFamily_of_block K p
    (Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM (Kraus.block K p) (hPow.symm ▸ hIrrPow))

/-- **Theorem 4.1 converse for irreducible `D = 5` tensors with rank-`≤ 3` channel roots.**
Channel `p`-divisibility yields `p`-refinability for an irreducible `D = 5` tensor `B` whenever its
channel roots have operator spans of matrix rank at most `3`. Source context: arXiv:1708.00029,
Theorem 4.1, lines 812--818; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_isPDivisibleChannel_of_irreducible_rank_le_three_fin_five
    {d p : ℕ} (B : MPSTensor d 5) (hp : 0 < p) (hIrr : IsIrreducibleMap (Kraus.transferMap B))
    (hDiv : IsPDivisibleChannel (Kraus.transferMap B) p)
    (hRoot : ∀ F : Module.End ℂ (Matrix (Fin 5) (Fin 5) ℂ),
      IsChannel F → Kraus.transferMap B = F ^ p →
      ∃ K : Fin (Channel.choiRank F) → Matrix (Fin 5) (Fin 5) ℂ,
        (∀ X, F X = Kraus.mapLM K X) ∧
        ∀ M ∈ Kraus.wordSpan K 1, finrank ℂ (range M.mulVecLin) ≤ 3) :
    IsPRefinable B p := by
  obtain ⟨F, hF, hpow⟩ := hDiv
  obtain ⟨K, hK, hRk3⟩ := hRoot F hF hpow
  have hMap : Kraus.mapLM K = F := LinearMap.ext fun X => (hK X).symm
  have hIrrK := isIrreducibleFamily_of_pow_mapLM K hMap (hpow ▸ hIrr)
  exact isPRefinable_of_cp_root_choiRank_le_transferMap B hp hF.cp hpow
    (hpow ▸ hMap ▸ Channel.choiRank_le_pow_of_irreducible_rank_le_three_fin_five K hIrrK hRk3 hp)

/-- **Theorem 4.1 periodic equivalence for `D = 5` tensors with rank-`≤ 3` channel roots.**
Source context: arXiv:1708.00029, Theorem 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_of_irreducible_rank_le_three_fin_five
    {d m p : ℕ} (B : MPSTensor d 5) (hPer : IsPeriodic m B) (hp : 0 < p)
    (hRoot : ∀ F : Module.End ℂ (Matrix (Fin 5) (Fin 5) ℂ),
      IsChannel F → Kraus.transferMap B = F ^ p →
      ∃ K : Fin (Channel.choiRank F) → Matrix (Fin 5) (Fin 5) ℂ,
        (∀ X, F X = Kraus.mapLM K X) ∧
        ∀ M ∈ Kraus.wordSpan K 1, finrank ℂ (range M.mulVecLin) ≤ 3) :
    IsPDivisibleChannel (Kraus.transferMap B) p ↔ IsPRefinable B p :=
  ⟨fun hDiv => isPRefinable_of_isPDivisibleChannel_of_irreducible_rank_le_three_fin_five B hp
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B hPer.irreducible) hDiv hRoot,
    isPDivisibleChannel_of_isPRefinable_of_isPeriodic B hPer hp⟩

/-- **Theorem 4.1 converse for irreducible `D = 5` tensors with `(3, 1)`-compressed channel
roots.** Source context: arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_isPDivisibleChannel_of_irreducible_compressed_three_one
    {d p : ℕ} (B : MPSTensor d 5) (hp : 0 < p) (hIrr : IsIrreducibleMap (Kraus.transferMap B))
    (hDiv : IsPDivisibleChannel (Kraus.transferMap B) p)
    (hRoot : ∀ F : Module.End ℂ (Matrix (Fin 5) (Fin 5) ℂ),
      IsChannel F → Kraus.transferMap B = F ^ p →
      ∃ (K : Fin (Channel.choiRank F) → Matrix (Fin 5) (Fin 5) ℂ)
        (V W : Submodule ℂ (Fin 5 → ℂ)),
        (∀ X, F X = Kraus.mapLM K X) ∧ finrank ℂ V = 3 ∧ finrank ℂ W = 1 ∧
        ∀ M ∈ Kraus.wordSpan K 1, ∀ v ∈ V, M *ᵥ v ∈ W) :
    IsPRefinable B p := by
  obtain ⟨F, hF, hpow⟩ := hDiv
  obtain ⟨K, V, W, hK, hV, hW, hComp⟩ := hRoot F hF hpow
  have hMap : Kraus.mapLM K = F := LinearMap.ext fun X => (hK X).symm
  have hIrrK := isIrreducibleFamily_of_pow_mapLM K hMap (hpow ▸ hIrr)
  exact isPRefinable_of_cp_root_choiRank_le_transferMap B hp hF.cp hpow
    (hpow ▸ hMap ▸ Channel.choiRank_le_pow_of_irreducible_compressed_three_one K hIrrK
      hV hW hComp hp)

/-- **Theorem 4.1 periodic equivalence for `D = 5` tensors with `(3, 1)`-compressed channel
roots.** Source context: arXiv:1708.00029, Theorem 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_of_irreducible_compressed_three_one
    {d m p : ℕ} (B : MPSTensor d 5) (hPer : IsPeriodic m B) (hp : 0 < p)
    (hRoot : ∀ F : Module.End ℂ (Matrix (Fin 5) (Fin 5) ℂ),
      IsChannel F → Kraus.transferMap B = F ^ p →
      ∃ (K : Fin (Channel.choiRank F) → Matrix (Fin 5) (Fin 5) ℂ)
        (V W : Submodule ℂ (Fin 5 → ℂ)),
        (∀ X, F X = Kraus.mapLM K X) ∧ finrank ℂ V = 3 ∧ finrank ℂ W = 1 ∧
        ∀ M ∈ Kraus.wordSpan K 1, ∀ v ∈ V, M *ᵥ v ∈ W) :
    IsPDivisibleChannel (Kraus.transferMap B) p ↔ IsPRefinable B p :=
  ⟨fun hDiv => isPRefinable_of_isPDivisibleChannel_of_irreducible_compressed_three_one B hp
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B hPer.irreducible) hDiv hRoot,
    isPDivisibleChannel_of_isPRefinable_of_isPeriodic B hPer hp⟩

/-- **Theorem 4.1 converse for irreducible `D = 5` tensors with `(4, 2)`-compressed channel
roots.** Source context: arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_isPDivisibleChannel_of_irreducible_compressed_four_two
    {d p : ℕ} (B : MPSTensor d 5) (hp : 0 < p) (hIrr : IsIrreducibleMap (Kraus.transferMap B))
    (hDiv : IsPDivisibleChannel (Kraus.transferMap B) p)
    (hRoot : ∀ F : Module.End ℂ (Matrix (Fin 5) (Fin 5) ℂ),
      IsChannel F → Kraus.transferMap B = F ^ p →
      ∃ (K : Fin (Channel.choiRank F) → Matrix (Fin 5) (Fin 5) ℂ)
        (V W : Submodule ℂ (Fin 5 → ℂ)),
        (∀ X, F X = Kraus.mapLM K X) ∧ finrank ℂ V = 4 ∧ finrank ℂ W = 2 ∧
        ∀ M ∈ Kraus.wordSpan K 1, ∀ v ∈ V, M *ᵥ v ∈ W) :
    IsPRefinable B p := by
  obtain ⟨F, hF, hpow⟩ := hDiv
  obtain ⟨K, V, W, hK, hV, hW, hComp⟩ := hRoot F hF hpow
  have hMap : Kraus.mapLM K = F := LinearMap.ext fun X => (hK X).symm
  have hIrrK := isIrreducibleFamily_of_pow_mapLM K hMap (hpow ▸ hIrr)
  exact isPRefinable_of_cp_root_choiRank_le_transferMap B hp hF.cp hpow
    (hpow ▸ hMap ▸ Channel.choiRank_le_pow_of_irreducible_compressed_four_two K hIrrK
      hV hW hComp hp)

/-- **Theorem 4.1 periodic equivalence for `D = 5` tensors with `(4, 2)`-compressed channel
roots.** Source context: arXiv:1708.00029, Theorem 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_of_irreducible_compressed_four_two
    {d m p : ℕ} (B : MPSTensor d 5) (hPer : IsPeriodic m B) (hp : 0 < p)
    (hRoot : ∀ F : Module.End ℂ (Matrix (Fin 5) (Fin 5) ℂ),
      IsChannel F → Kraus.transferMap B = F ^ p →
      ∃ (K : Fin (Channel.choiRank F) → Matrix (Fin 5) (Fin 5) ℂ)
        (V W : Submodule ℂ (Fin 5 → ℂ)),
        (∀ X, F X = Kraus.mapLM K X) ∧ finrank ℂ V = 4 ∧ finrank ℂ W = 2 ∧
        ∀ M ∈ Kraus.wordSpan K 1, ∀ v ∈ V, M *ᵥ v ∈ W) :
    IsPDivisibleChannel (Kraus.transferMap B) p ↔ IsPRefinable B p :=
  ⟨fun hDiv => isPRefinable_of_isPDivisibleChannel_of_irreducible_compressed_four_two B hp
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B hPer.irreducible) hDiv hRoot,
    isPDivisibleChannel_of_isPRefinable_of_isPeriodic B hPer hp⟩

end MPSTensor
