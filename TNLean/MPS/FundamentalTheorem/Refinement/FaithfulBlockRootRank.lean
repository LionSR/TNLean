/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Kraus.ChoiRankSpan
import TNLean.MPS.FundamentalTheorem.Refinement.DivisibleOfRefinable
import TNLean.MPS.FundamentalTheorem.Refinement.FaithfulBlockDecomp
import TNLean.MPS.FundamentalTheorem.Refinement.MultiThreeBlockRootRank
import TNLean.MPS.FundamentalTheorem.Refinement.RootChannelRankRefinement

/-!
# Multi-block qutrit Theorem 4.1 and reducible faithful `D = 4` root-rank bounds

Applies the unconditional multi-3-block lifting of `MultiThreeBlockRootRank`
(`Channel.choiRank_le_pow_of_irreducible_blockDecomp_le_three`) to faithful channel roots for
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. **Faithful qutrit (`D = 3`) Theorem 4.1 equivalence:** Every faithful qutrit channel (or
   channel with a faithful power) satisfies `choiRank F ≤ choiRank (F ^ p)`, giving the
   unconditional equivalence `IsPDivisibleChannel ↔ IsPRefinable` for unit-weight periodic and
   irreducible-form-II block sums of total bond dimension `3`.
2. **Reducible faithful `D = 4` roots:** Every reducible faithful channel on `M_4(ℂ)` (or
   reducible channel with a faithful power) decomposes into blocks of dimension `≤ 3`, yielding
   `choiRank F ≤ choiRank (F ^ p)` and `p`-refinability from any reducible channel root.

**Scope restriction (block-dimension bound `≤ 3` on channel roots):** Covers all faithful
qutrit targets (`D = 3`) and all reducible faithful `D = 4` roots via the unrestricted
`d_j ≤ 3` lifting in `MultiThreeBlockRootRank`. Irreducible singular nonunital roots at `D ≥ 4`
outside the `(d - 1, 1)`-compressed class remain open; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open MPTensor
open scoped Matrix BigOperators Pointwise ComplexOrder

/-! ## Multi-block qutrit Theorem 4.1 and reducible faithful `D = 4` roots -/

section FaithfulQutritAndQuartic

namespace Channel

/-- Any fixed point `F ρ = ρ` of a linear endomorphism `F` is fixed by every power `F ^ n`. -/
theorem fixedPoint_pow_of_fixedPoint {D : ℕ}
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hFix : F ρ = ρ) : ∀ n : ℕ, (F ^ n) ρ = ρ
  | 0 => by simp
  | n + 1 => by rw [pow_succ', Module.End.mul_apply, fixedPoint_pow_of_fixedPoint hFix n, hFix]

/-- If a Kraus family `K` is unitarily intertwined with an irreducible Kraus family `B` via a
unitary matrix `V`, then `K` is irreducible. -/
theorem isIrreducibleFamily_of_single_isometry {ι : Type*} {D n : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (B : ι → Matrix (Fin n) (Fin n) ℂ)
    (V : Matrix (Fin D) (Fin n) ℂ) (hiso : Vᴴ * V = 1) (hco : V * Vᴴ = 1)
    (hint : ∀ i, K i * V = V * B i) (hIrr : Kraus.IsIrreducibleFamily B) :
    Kraus.IsIrreducibleFamily K := by
  intro ⟨P, hP, hP0, hP1, hLower⟩
  let Q : Matrix (Fin n) (Fin n) ℂ := Vᴴ * P * V
  have hQproj : IsOrthogonalProjection Q := ⟨by
    change (Vᴴ * P * V)ᴴ = Vᴴ * P * V
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hP.1.eq, Matrix.mul_assoc], by
    calc (Vᴴ * P * V) * (Vᴴ * P * V) = Vᴴ * P * (V * Vᴴ) * P * V := by
          simp only [Matrix.mul_assoc]
      _ = Vᴴ * (P * P) * V := by rw [hco, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * P * V := by rw [hP.2]⟩
  have hVQV : V * Q * Vᴴ = P := by
    calc V * (Vᴴ * P * V) * Vᴴ = (V * Vᴴ) * P * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = P := by rw [hco, Matrix.one_mul, Matrix.mul_one]
  refine hIrr ⟨Q, hQproj, fun h0 => hP0 (by rw [← hVQV, h0, Matrix.mul_zero, Matrix.zero_mul]),
    fun h1 => hP1 (by rw [← hVQV, h1, Matrix.mul_one, hco]), fun i => ?_⟩
  have hBi : B i = Vᴴ * K i * V := by
    rw [Matrix.mul_assoc, hint i, ← Matrix.mul_assoc, hiso, Matrix.one_mul]
  have h1Q : (1 : Matrix (Fin n) (Fin n) ℂ) - Q = Vᴴ * (1 - P) * V := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hiso]
  calc (1 - Q) * B i * Q = Vᴴ * (1 - P) * (V * Vᴴ) * K i * (V * Vᴴ) * P * V := by
        rw [h1Q, hBi]; dsimp only [Q]; simp only [Matrix.mul_assoc]
    _ = Vᴴ * ((1 - P) * K i * P) * V := by
        rw [hco, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hLower i, Matrix.mul_zero, Matrix.zero_mul]

private theorem choiRank_le_pow_of_faithful_pow_aux {D p : ℕ}
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hF : IsChannel F) (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : (F ^ p) ρ = ρ)
    (hPart : ∀ (r : ℕ) (dim : Fin r → ℕ), (∀ k, 0 < dim k) → (∑ k, dim k = D) →
      (r = 1 → IsIrreducibleMap F) → ∀ k, dim k ≤ 3) :
    choiRank F ≤ choiRank (F ^ p) := by
  obtain ⟨K, hK⟩ := Channel.hasKrausCard_choiRank_of_cp hF.cp
  have hMap : Kraus.transferMap K = F := LinearMap.ext fun X => (hK X).symm
  have hTP : IsLeftCanonical K := kraus_sum_conjTranspose_mul_of_tp K F hK hF.tp
  obtain ⟨r, dim, blocks, V, _, hpos, hsumDim, hirr, hblkTP, hiso, hsum, horth, hint, _, _, _, _⟩ :=
    MPSTensor.exists_unitary_irreducible_blockDecomp_of_leftCanonical_of_pow_posDef_fixedPoint
      K hTP hp hρ (by rwa [hMap])
  have hle3 : ∀ k, dim k ≤ 3 := hPart r dim hpos hsumDim fun hr1 => by
    subst hr1
    exact hMap ▸ Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily K
      (isIrreducibleFamily_of_single_isometry K (blocks 0) (V 0) (hiso 0) (by simpa using hsum)
        (hint 0) (hirr 0))
  rw [← hMap]
  exact choiRank_le_pow_of_irreducible_blockDecomp_le_three K blocks V hpos hle3
    hirr hblkTP hiso hsum horth hint hp

/-- **Faithful qutrit channel root-rank inequality (from a faithful power).**
Every qutrit channel `F` whose `p`-th power (`p > 0`) fixes a positive-definite matrix satisfies
`choiRank F ≤ choiRank (F ^ p)`, covering partitions `(3)`, `(2, 1)`, and `(1, 1, 1)`. Source:
arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_pow_fin_three
    {F : Module.End ℂ (Matrix (Fin 3) (Fin 3) ℂ)} (hF : IsChannel F) {p : ℕ} (hp : 0 < p)
    {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : ρ.PosDef) (hFix : (F ^ p) ρ = ρ) :
    choiRank F ≤ choiRank (F ^ p) :=
  choiRank_le_pow_of_faithful_pow_aux hF hp hρ hFix fun _ dim _ hsum _ k =>
    hsum ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (dim j)) (Finset.mem_univ k)

/-- **Faithful qutrit channel root-rank inequality.**
Every faithful qutrit channel `F` satisfies `choiRank F ≤ choiRank (F ^ p)` for all `p > 0`.
Source: arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_fin_three
    {F : Module.End ℂ (Matrix (Fin 3) (Fin 3) ℂ)} (hF : IsChannel F) {p : ℕ} (hp : 0 < p)
    {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : ρ.PosDef) (hFix : F ρ = ρ) :
    choiRank F ≤ choiRank (F ^ p) :=
  choiRank_le_pow_of_faithful_pow_fin_three hF hp hρ (fixedPoint_pow_of_fixedPoint hFix p)

/-- **Reducible faithful `D = 4` channel root-rank inequality (from a faithful power).**
Every reducible (`¬ IsIrreducibleMap F`) channel `F` on `M_4(ℂ)` whose `p`-th power (`p > 0`) fixes
a positive-definite matrix satisfies `choiRank F ≤ choiRank (F ^ p)`, covering partitions `(3, 1)`,
`(2, 2)`, `(2, 1, 1)`, and `(1, 1, 1, 1)` and narrowing `D = 4` strictly to irreducible roots.
Source: arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_pow_not_irreducible_fin_four
    {F : Module.End ℂ (Matrix (Fin 4) (Fin 4) ℂ)} (hF : IsChannel F)
    (hRed : ¬ IsIrreducibleMap F) {p : ℕ} (hp : 0 < p)
    {ρ : Matrix (Fin 4) (Fin 4) ℂ} (hρ : ρ.PosDef) (hFix : (F ^ p) ρ = ρ) :
    choiRank F ≤ choiRank (F ^ p) :=
  choiRank_le_pow_of_faithful_pow_aux hF hp hρ hFix fun r dim hpos hsum hOne => by
    have hr2 : 2 ≤ r := by
      by_contra hlt; push Not at hlt
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · simp at hsum
      · exact hRed (hOne rfl)
    intro k
    obtain ⟨j, hjk⟩ : ∃ j : Fin r, j ≠ k := by
      by_cases hk0 : k = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, fun h => by rw [hk0] at h; simpa using congrArg Fin.val h⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hk0⟩
    have := Finset.add_le_sum (fun l _ => Nat.zero_le (dim l))
      (Finset.mem_univ j) (Finset.mem_univ k) hjk
    have := hpos j; omega

/-- **Reducible faithful `D = 4` channel root-rank inequality.**
Every reducible faithful channel `F` on `M_4(ℂ)` satisfies `choiRank F ≤ choiRank (F ^ p)` for all
`p > 0`. Source: arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_not_irreducible_fin_four
    {F : Module.End ℂ (Matrix (Fin 4) (Fin 4) ℂ)} (hF : IsChannel F)
    (hRed : ¬ IsIrreducibleMap F) {p : ℕ} (hp : 0 < p)
    {ρ : Matrix (Fin 4) (Fin 4) ℂ} (hρ : ρ.PosDef) (hFix : F ρ = ρ) :
    choiRank F ≤ choiRank (F ^ p) :=
  choiRank_le_pow_of_faithful_pow_not_irreducible_fin_four hF hRed hp hρ
    (fixedPoint_pow_of_fixedPoint hFix p)

end Channel


namespace MPSTensor

/-- Channel `p`-divisibility implies `p`-refinability for every faithful qutrit tensor (single-
or multi-block). Source: arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_isPDivisibleChannel_of_faithful_fin_three
    {d p : ℕ} (B : MPSTensor d 3) (hp : 0 < p)
    {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : ρ.PosDef) (hFix : Kraus.transferMap B ρ = ρ)
    (hDiv : IsPDivisibleChannel (Kraus.transferMap B) p) : IsPRefinable B p := by
  obtain ⟨F, hF, hpow⟩ := hDiv
  exact isPRefinable_of_cp_root_choiRank_le_transferMap B hp hF.cp hpow
    (hpow ▸ Channel.choiRank_le_pow_of_faithful_pow_fin_three hF hp hρ (hpow ▸ hFix))

private theorem isPRefinable_of_isPDivisibleChannel_of_faithful_dim_eq_three
    {d D p : ℕ} (hD : D = 3) (B : MPSTensor d D) (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : Kraus.transferMap B ρ = ρ)
    (hDiv : IsPDivisibleChannel (Kraus.transferMap B) p) : IsPRefinable B p := by
  subst hD; exact isPRefinable_of_isPDivisibleChannel_of_faithful_fin_three B hp hρ hFix hDiv

/-- **Full unconditional multi-block qutrit (`D = 3`) Theorem 4.1 equivalence (periodic blocks).**
For every unit-weight direct sum `toTensorFromBlocks μ B` of left-canonical periodic blocks with
total bond dimension `3`, channel `p`-divisibility is unconditionally equivalent to
`p`-refinability for all `p > 0`. Source: arXiv:1708.00029, Theorem 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_sum_dim_eq_three
    {d r p : ℕ} {dim : Fin r → ℕ}
    (B : (k : Fin r) → MPSTensor d (dim k)) (μ : Fin r → ℂ) (hμ : ∀ k, ‖μ k‖ = 1)
    (period : Fin r → ℕ) (hPer : ∀ k, IsPeriodic (period k) (B k))
    (hDim : (∑ k, dim k) = 3) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.transferMap (toTensorFromBlocks μ B)) p ↔
      IsPRefinable (toTensorFromBlocks μ B) p := by
  refine ⟨fun hDiv => ?_,
    isPDivisibleChannel_of_isPRefinable_toTensorFromBlocks B μ hμ period hPer hp⟩
  obtain ⟨ρ, hρ, hFix⟩ :=
    exists_posDef_fixedPoint_toTensorFromBlocks_of_isPeriodic B μ hμ period hPer
  exact isPRefinable_of_isPDivisibleChannel_of_faithful_dim_eq_three hDim _ hp hρ hFix hDiv

/-- **Full unconditional multi-block qutrit (`D = 3`) Theorem 4.1 equivalence (irreducible form II
blocks).** Every unit-weight direct sum of irreducible-form-II blocks with total bond dimension `3`
satisfies `IsPDivisibleChannel ↔ IsPRefinable` unconditionally for all `p > 0`.
Source: arXiv:1708.00029, Theorem 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_isIrreducibleFormIIBlock_eq_three
    {d r p : ℕ} {dim : Fin r → ℕ}
    (B : (k : Fin r) → MPSTensor d (dim k)) (μ : Fin r → ℂ) (hμ : ∀ k, ‖μ k‖ = 1)
    (hFormII : ∀ k, IsIrreducibleFormIIBlock (B k))
    (hDim : (∑ k, dim k) = 3) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.transferMap (toTensorFromBlocks μ B)) p ↔
      IsPRefinable (toTensorFromBlocks μ B) p := by
  classical
  choose period hPer using fun k => (hFormII k).exists_isPeriodic
  exact isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_sum_dim_eq_three B μ hμ
    period hPer hDim hp

/-- Any reducible channel `p`-th root of a faithful `D = 4` tensor yields a `p`-refinement
unconditionally, narrowing the `D = 4` converse strictly to irreducible channel roots. Source:
arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_reducible_channel_root_of_faithful_fin_four
    {d p : ℕ} (B : MPSTensor d 4) (hp : 0 < p)
    {ρ : Matrix (Fin 4) (Fin 4) ℂ} (hρ : ρ.PosDef) (hFix : Kraus.transferMap B ρ = ρ)
    {F : Module.End ℂ (Matrix (Fin 4) (Fin 4) ℂ)} (hF : IsChannel F)
    (hRed : ¬ IsIrreducibleMap F) (hpow : Kraus.transferMap B = F ^ p) : IsPRefinable B p :=
  isPRefinable_of_cp_root_choiRank_le_transferMap B hp hF.cp hpow
    (hpow ▸ Channel.choiRank_le_pow_of_faithful_pow_not_irreducible_fin_four hF hRed hp hρ
      (hpow ▸ hFix))

end MPSTensor

end FaithfulQutritAndQuartic
