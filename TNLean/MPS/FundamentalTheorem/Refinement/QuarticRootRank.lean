/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Kraus.ChoiRankSpan
import TNLean.MPS.FundamentalTheorem.Refinement.DivisibleOfRefinable
import TNLean.MPS.FundamentalTheorem.Refinement.FaithfulBlockDecomp
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticCompressedExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.RootChannelRankRefinement
import TNLean.MPS.FundamentalTheorem.Refinement.RootIrreducibility

/-!
# Unconditional `D = 4` Theorem 4.1 equivalence, multi-4-block lifting, and reducible `D = 5` roots

Combines `Matrix.hasWordExpansion_of_irreducible_le_four` (`QuarticCompressedExpansion`) with
inductive multi-block word-expansion lifting to prove the full `D = 4` and multi-4-block frontier
for de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. **Unrestricted multi-block lifting (`Matrix.finrank_le_wordExpand_pi`,
   `Matrix.finrank_le_pow_pi_of_irreducible_le_four`)**: lifts `HasWordExpansion` blockwise across
   arbitrarily many irreducible blocks of dimension `≤ 4` without simultaneous-unit hypotheses.
2. **Unconditional `D = 4` Choi-rank inequalities and Theorem 4.1 equivalences**: covers every
   irreducible CP map on `M_4(ℂ)`, every faithful channel (or channel with faithful power) on
   `M_4(ℂ)`, every single-block periodic / irreducible-form-II `D = 4` tensor, and every
   multi-block unit-weight direct sum of periodic / irreducible-form-II blocks of total bond
   dimension `4`.
3. **Arbitrary-`D` multi-4-block lifting**: covers faithful channel roots with block dimensions
   `≤ 4` across arbitrary bond dimension `D` (including `D = 8` `(4, 4)` block-preserving roots).
4. **Reducible faithful `D = 5` roots**: every reducible channel on `M_5(ℂ)` whose `p`-th power is
   faithful decomposes into blocks of dimension `≤ 4`, yielding `choiRank F ≤ choiRank (F ^ p)`
   and `p`-refinability from any reducible channel root, narrowing the open frontier strictly to
   irreducible singular nonunital roots at `D ≥ 5`.

**Scope restriction (block-dimension bound `≤ 4` on channel roots):** Resolves all irreducible and
faithful `D = 4` channels, arbitrary-`D` multi-4-block roots, and all reducible faithful `D = 5`
roots; irreducible singular nonunital roots at `D ≥ 5` remain open. See
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open Module (finrank)
open Submodule (finrank_mono mem_map mem_map_of_mem mul_mem_mul)
open LinearMap (ker range mem_ker)
open MPTensor
open scoped Matrix BigOperators Pointwise ComplexOrder

/-! ## Section 1: Unrestricted multi-block lifting via `wordExpand` -/

section MultiFourBlockLifting
namespace Matrix

private theorem finrank_map_add_finrank_inf_ker_pi {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W)
    (M : Submodule ℂ V) :
    finrank ℂ (M.map f) + finrank ℂ (M ⊓ ker f : Submodule ℂ V) = finrank ℂ M := by
  have hEq : (ker (f.comp M.subtype)).map M.subtype = M ⊓ ker f := by
    ext x; simp [mem_ker, Submodule.mem_inf]; tauto
  rw [← hEq, Submodule.finrank_map_subtype_eq,
    ← show range (f.comp M.subtype) = M.map f by rw [LinearMap.range_comp, M.range_subtype]]
  exact LinearMap.finrank_range_add_finrank_ker _

private theorem wordExpand_mono_right {R : Type*} [Ring R] [Algebra ℂ R]
    (S : Submodule ℂ R) {K₁ K₂ : Submodule ℂ R} (hK : K₁ ≤ K₂) (p : ℕ) :
    wordExpand S K₁ p ≤ wordExpand S K₂ p :=
  iSup_le fun a => le_iSup_of_le a <|
    Submodule.mul_le.mpr fun _ hxy _ hz =>
      mul_mem_mul (Submodule.mul_le.mpr (fun _ hx _ hy => mul_mem_mul hx (hK hy)) hxy) hz

/-- **Unrestricted inductive multi-block word-expansion lifting.**
If every single-block projection of `S ≤ ∏ j, M_{d_j}(ℂ)` satisfies `HasWordExpansion`, then
`dim K ≤ dim (wordExpand S K p)` holds for every `p > 0` and every `K ≤ S`, without requiring
simultaneous invertible elements across blocks. Source: arXiv:1708.00029, Thm. 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem finrank_le_wordExpand_pi : ∀ {r : ℕ} {dim : Fin r → ℕ}
    (S : Submodule ℂ (∀ j : Fin r, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)),
    (∀ j, HasWordExpansion (S.map (Pi.evalAlgHom ℂ _ j).toLinearMap)) →
    ∀ {p : ℕ}, 0 < p →
    ∀ {K : Submodule ℂ (∀ j : Fin r, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)}, K ≤ S →
      finrank ℂ K ≤ finrank ℂ (wordExpand S K p)
  | 0, _, _, _, _, _, _, _ => by simp [Module.finrank_zero_of_subsingleton]
  | r + 1, dim, S, hBlock, p, hp, K, hKS => by
      let R := ∀ j : Fin (r + 1), Matrix (Fin (dim j)) (Fin (dim j)) ℂ
      let R' := ∀ j : Fin r, Matrix (Fin (dim j.succ)) (Fin (dim j.succ)) ℂ
      let π₀ : R →ₐ[ℂ] Matrix (Fin (dim 0)) (Fin (dim 0)) ℂ := Pi.evalAlgHom ℂ _ 0
      let πTail : R →ₐ[ℂ] R' := ⟨⟨⟨⟨fun X j => X j.succ, rfl⟩, fun _ _ => rfl⟩,
        rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
      set T : Submodule ℂ R := wordExpand S K p
      set K₀ : Submodule ℂ R := K ⊓ ker π₀.toLinearMap
      set T₀ : Submodule ℂ R := T ⊓ ker π₀.toLinearMap
      have hRangeLe : finrank ℂ (K.map π₀.toLinearMap) ≤
          finrank ℂ (T.map π₀.toLinearMap) := by
        rw [show T = wordExpand S K p from rfl, wordExpand_map_algHom π₀ S K p]
        exact hBlock 0 p hp (K.map π₀.toLinearMap) (Submodule.map_mono hKS)
      have hW0_le : wordExpand S K₀ p ≤ T₀ := le_inf
        (wordExpand_mono_right S inf_le_left p)
        (iSup_le fun a => Submodule.mul_le.mpr fun xy hxy z _ => by
          have hxy0 : xy ∈ ker π₀.toLinearMap :=
            Submodule.mul_le.mpr (fun x _ y hy => mem_ker.mpr <| by
              change π₀ (x * y) = 0; rw [map_mul, show π₀ y = 0 from mem_ker.mp hy.2, mul_zero]) hxy
          exact mem_ker.mpr <| by
            change π₀ (xy * z) = 0; rw [map_mul, show π₀ xy = 0 from mem_ker.mp hxy0, zero_mul])
      let S' := S.map πTail.toLinearMap
      let K' := K₀.map πTail.toLinearMap
      have hProj' (j : Fin r) : S'.map (Pi.evalAlgHom ℂ _ j).toLinearMap =
          S.map (Pi.evalAlgHom ℂ _ j.succ).toLinearMap := by
        ext X; simp only [S', mem_map]
        exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => ⟨a, ha, h⟩,
          fun ⟨a, ha, h⟩ => ⟨_, ⟨a, ha, rfl⟩, h⟩⟩
      have hIH : finrank ℂ K' ≤ finrank ℂ (wordExpand S' K' p) :=
        finrank_le_wordExpand_pi S' (fun j => by rw [hProj' j]; exact hBlock j.succ) hp
          (Submodule.map_mono (inf_le_left.trans hKS))
      have hK₀_eq : finrank ℂ K₀ = finrank ℂ K' := by
        rw [show K' = range (πTail.toLinearMap.comp K₀.subtype) by
          rw [LinearMap.range_comp, K₀.range_subtype]]
        exact (LinearMap.finrank_range_of_inj fun X Y hEq => Subtype.ext <| funext <| Fin.cases
          ((mem_ker.mp X.2.2).trans (mem_ker.mp Y.2.2).symm) (fun i => congrFun hEq i)).symm
      have hT'_le : finrank ℂ (wordExpand S' K' p) ≤ finrank ℂ T₀ := by
        rw [← wordExpand_map_algHom πTail S K₀ p]
        exact (Submodule.finrank_map_le _ _).trans (finrank_mono hW0_le)
      have h1 := finrank_map_add_finrank_inf_ker_pi π₀.toLinearMap K
      have h2 := finrank_map_add_finrank_inf_ker_pi π₀.toLinearMap T
      change _ + finrank ℂ K₀ = finrank ℂ K at h1
      change _ + finrank ℂ T₀ = finrank ℂ T at h2
      change finrank ℂ K ≤ finrank ℂ T; omega

/-- **Unrestricted multi-four-block word-span lifting theorem.**
For any family of irreducible blocks of dimensions `dim j ≤ 4` and any `p > 0`, every matrix
subspace `S ≤ ∏ j, M_{dim j}(ℂ)` whose block projections act irreducibly satisfies
`dim S ≤ dim (S ^ p)`. Source: arXiv:1708.00029, Thm. 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem finrank_le_pow_pi_of_irreducible_le_four {r : ℕ} {dim : Fin r → ℕ}
    (hle4 : ∀ j, dim j ≤ 4)
    (S : Submodule ℂ (∀ j : Fin r, Matrix (Fin (dim j)) (Fin (dim j)) ℂ))
    (hIrr : ∀ j (W : Submodule ℂ (Fin (dim j) → ℂ)),
      (∀ M ∈ S.map (Pi.evalAlgHom ℂ _ j).toLinearMap, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    {p : ℕ} (hp : 0 < p) :
    finrank ℂ S ≤ finrank ℂ
      (S ^ p : Submodule ℂ (∀ j : Fin r, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)) := by
  rw [← wordExpand_self_eq_pow S hp]
  exact finrank_le_wordExpand_pi S
    (fun j => hasWordExpansion_of_irreducible_le_four (hle4 j) _ (hIrr j)) hp le_rfl

/-- **Unconditional single-block `D = 4` word-span power inequality.**
Every irreducible matrix subspace `S ≤ M_4(ℂ)` satisfies `dim S ≤ dim (S ^ p)` for all `p > 0`.
Source: arXiv:1708.00029, Thm. 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem finrank_le_pow_of_irreducible_fin_four
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin 4 → ℂ), (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    {p : ℕ} (hp : 0 < p) :
    finrank ℂ S ≤ finrank ℂ (S ^ p : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) := by
  rw [← wordExpand_self_eq_pow S hp]
  exact hasWordExpansion_of_irreducible_fin_four S hIrr p hp S le_rfl

end Matrix
end MultiFourBlockLifting

/-! ## Section 2: Channel Choi-rank inequalities (`D = 4`, multi-4-block, reducible `D = 5`) -/

section QuarticChannelAndMPS

private theorem lower_eq_zero_of_proj_invariant {ι : Type*} [Fintype ι] {D : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) {P : Matrix (Fin D) (Fin D) ℂ}
    (hPh : Pᴴ = P) (hPsq : P * P = P)
    (hInv : (1 - P) * Kraus.transferMap K P * (1 - P) = 0) : ∀ i, (1 - P) * K i * P = 0 :=
  Matrix.eq_zero_of_sum_mul_conjTranspose_eq_zero (fun m => (1 - P) * K m * P) <| by
    rw [Finset.sum_congr rfl fun m _ => show ((1 - P) * K m * P) * ((1 - P) * K m * P)ᴴ =
        (1 - P) * (K m * P * (K m)ᴴ) * (1 - P) by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, hPh]; simp only [mul_assoc]; rw [← mul_assoc P P, hPsq],
      ← Matrix.sum_mul, ← Matrix.mul_sum]; exact hInv

private theorem fixedPoint_pow_of_fixedPoint {D : ℕ}
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hFix : F ρ = ρ) : ∀ n : ℕ, (F ^ n) ρ = ρ
  | 0 => by simp
  | n + 1 => by rw [pow_succ', Module.End.mul_apply, fixedPoint_pow_of_fixedPoint hFix n, hFix]

private theorem isIrreducibleFamily_of_single_isometry {ι : Type*} {D n : ℕ}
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

namespace Channel

/-- **Unconditional `D = 4` irreducible Choi-rank inequality.**
Every irreducible CP endomorphism `F` of `M_4(ℂ)` satisfies `choiRank F ≤ choiRank (F ^ p)` for
all `p > 0`. Source: arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_irreducible_fin_four {F : Module.End ℂ (Matrix (Fin 4) (Fin 4) ℂ)}
    (hF : IsCPMap F) (hIrr : IsIrreducibleMap F) {p : ℕ} (hp : 0 < p) :
    choiRank F ≤ choiRank (F ^ p) := by
  obtain ⟨K, hK⟩ := Channel.hasKrausCard_choiRank_of_cp hF
  have hMap : Kraus.mapLM K = F := LinearMap.ext fun X => (hK X).symm
  have hAct := Kraus.isIrreducibleAction_of_isIrreducibleFamily K
    (Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM K (hMap.symm ▸ hIrr))
  have hWordPow : ∀ n, Kraus.wordSpan K n = (Kraus.wordSpan K 1) ^ n := Nat.rec
    (by rw [Submodule.pow_zero, Kraus.wordSpan_zero, Submodule.one_eq_span])
    (fun _ ih => by rw [Kraus.wordSpan_succ, Submodule.pow_succ, ih])
  calc choiRank F = choiRank (Kraus.mapLM K) := congrArg choiRank hMap.symm
    _ = finrank ℂ (Kraus.wordSpan K 1) := choiRank_mapLM_eq_finrank_wordSpan_one K
    _ ≤ finrank ℂ (Kraus.wordSpan K p) := by
        rw [hWordPow p]
        exact Matrix.finrank_le_pow_of_irreducible_fin_four (Kraus.wordSpan K 1) (fun W hW =>
          hAct W fun i v hv => hW (K i)
            (by rw [Kraus.wordSpan_one]; exact Submodule.subset_span ⟨i, rfl⟩) v hv) hp
    _ = choiRank (F ^ p) := by
        rw [← Kraus.wordSpan_block_one, ← choiRank_mapLM_eq_finrank_wordSpan_one]
        exact (congrArg choiRank (Kraus.transferMap_block K p)).trans
          (congrArg (fun T => choiRank (T ^ p)) hMap)

/-- **Unconditional `D = 4` root Choi-rank inequality from an irreducible power.**
If `F` is CP on `M_4(ℂ)` and `F ^ p` is irreducible (`p > 0`), then `choiRank F ≤ choiRank (F ^ p)`.
Source: arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_irreducible_pow_fin_four {F : Module.End ℂ (Matrix (Fin 4) (Fin 4) ℂ)}
    (hF : IsCPMap F) {p : ℕ} (hp : 0 < p) (hIrrPow : IsIrreducibleMap (F ^ p)) :
    choiRank F ≤ choiRank (F ^ p) := by
  obtain ⟨K, hK⟩ := Channel.hasKrausCard_choiRank_of_cp hF
  have hMap : Kraus.mapLM K = F := LinearMap.ext fun X => (hK X).symm
  have hPow : Kraus.mapLM (Kraus.block K p) = F ^ p :=
    (Kraus.transferMap_block K p).trans (congrArg (· ^ p) hMap)
  exact choiRank_le_pow_of_irreducible_fin_four hF
    (hMap ▸ Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily K
      (MPSTensor.isIrreducibleFamily_of_block K p
        (Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM _ (hPow.symm ▸ hIrrPow)))) hp

/-- **Unrestricted multi-four-block channel Choi-rank lift.**
For any Kraus family `K` decomposing orthogonally into irreducible blocks of dimensions `≤ 4`
across arbitrary bond dimension `D`, `choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p)`
for all `p > 0`. Source: arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_irreducible_blockDecomp_le_four
    {ι : Type*} [Fintype ι] {D r : ℕ} {dim : Fin r → ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (blocks : (k : Fin r) → MPTensor ι (Fin (dim k)))
    (V : (k : Fin r) → Matrix (Fin D) (Fin (dim k)) ℂ)
    (hle4 : ∀ k, dim k ≤ 4) (hirr : ∀ k, Kraus.IsIrreducibleFamily (blocks k))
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
  have hWordPow : ∀ n, Kraus.wordSpan K n = (Kraus.wordSpan K 1) ^ n := Nat.rec
    (by rw [Submodule.pow_zero, Kraus.wordSpan_zero, Submodule.one_eq_span])
    (fun _ ih => by rw [Kraus.wordSpan_succ, Submodule.pow_succ, ih])
  have hProj (k) : S.map (Pi.evalAlgHom ℂ _ k).toLinearMap = Kraus.wordSpan (blocks k) 1 := by
    rw [Kraus.wordSpan_one, Submodule.map_span, ← Set.range_comp]; rfl
  have hFin := Matrix.finrank_le_pow_pi_of_irreducible_le_four hle4 S (fun k W hW =>
    Kraus.isIrreducibleAction_of_isIrreducibleFamily (blocks k) (hirr k) W fun i v hv =>
      hW (blocks k i) (by rw [hProj k, Kraus.wordSpan_one]
                          exact Submodule.subset_span ⟨i, rfl⟩) v hv) hp
  rw [choiRank_mapLM_eq_finrank_wordSpan_one, ← Kraus.transferMap_block K p,
    choiRank_mapLM_eq_finrank_wordSpan_one, Kraus.wordSpan_block_one, hWordPow p, ← hMapOne,
    ← Submodule.map_pow S emb p,
    (Submodule.equivMapOfInjective emb.toLinearMap hembInj S).symm.finrank_eq,
    (Submodule.equivMapOfInjective emb.toLinearMap hembInj (S ^ p)).symm.finrank_eq]
  exact hFin

/-- **Faithful-power channel root-rank inequality for block dimensions `≤ 4` (arbitrary `D`).**
Source: arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_pow_blocks_le_four {D r p : ℕ} {dim : Fin r → ℕ}
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hF : IsChannel F) (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : (F ^ p) ρ = ρ)
    (V : (k : Fin r) → Matrix (Fin D) (Fin (dim k)) ℂ)
    (hle4 : ∀ k, dim k ≤ 4) (hiso : ∀ k, (V k)ᴴ * V k = 1)
    (hsum : ∑ k, V k * (V k)ᴴ = 1) (horth : ∀ k l, k ≠ l → (V k)ᴴ * V l = 0)
    (hInv : ∀ k, (1 - V k * (V k)ᴴ) * F (V k * (V k)ᴴ) * (1 - V k * (V k)ᴴ) = 0) :
    choiRank F ≤ choiRank (F ^ p) := by
  obtain ⟨K, hK⟩ := Channel.hasKrausCard_choiRank_of_cp hF.cp
  have hMap : Kraus.transferMap K = F := LinearMap.ext fun X => (hK X).symm
  have hTP : IsLeftCanonical K := kraus_sum_conjTranspose_mul_of_tp K F hK hF.tp
  have hComm (k : Fin r) (i : Fin (choiRank F)) :
      K i * (V k * (V k)ᴴ) = (V k * (V k)ᴴ) * K i := by
    let P (l : Fin r) := V l * (V l)ᴴ
    have hKP (l) : K i * P l = P l * K i * P l := by
      have h := lower_eq_zero_of_proj_invariant K (P := P l) (by simp [P, Matrix.conjTranspose_mul])
        (by simp only [P, Matrix.mul_assoc]; rw [← Matrix.mul_assoc (V l)ᴴ (V l), hiso l,
          Matrix.one_mul]) (hMap.symm ▸ hInv l) i
      rwa [sub_mul, one_mul, sub_mul, sub_eq_zero] at h
    calc K i * P k = ∑ l : Fin r, P k * K i * P l := by
          rw [hKP k, Finset.sum_eq_single k (fun l _ h => by
            rw [mul_assoc, hKP l, show P k * (P l * K i * P l) =
              V k * ((V k)ᴴ * V l) * (V l)ᴴ * K i * P l by simp only [P, Matrix.mul_assoc],
              horth k l h.symm]; simp) (fun h => absurd (Finset.mem_univ k) h)]
      _ = P k * K i := by rw [← Matrix.mul_sum, hsum, mul_one]
  obtain ⟨s, cdim, blocks, W, _, hpos, _, hirr, _, hWiso, hWsum, hWorth, hWint, _, _, _, _⟩ :=
    MPSTensor.exists_unitary_irreducible_blockDecomp_of_leftCanonical_of_pow_posDef_fixedPoint
      K hTP hp hρ (by rwa [hMap])
  have hcle4 (α : Fin s) : cdim α ≤ 4 := by
    obtain ⟨k, hk⟩ : ∃ k : Fin r, (V k)ᴴ * W α ≠ 0 := by_contra fun h => by
      push Not at h
      have hW0 : W α = 0 := by
        rw [← Matrix.one_mul (W α), ← hsum, Matrix.sum_mul]
        exact Finset.sum_eq_zero fun k _ => by rw [Matrix.mul_assoc, h k, Matrix.mul_zero]
      simpa [hW0] using congrFun (congrFun (hWiso α) ⟨0, hpos α⟩) ⟨0, hpos α⟩
    let L : (Fin (cdim α) → ℂ) →ₗ[ℂ] (Fin (dim k) → ℂ) := ((V k)ᴴ * W α).mulVecLin
    rcases Kraus.isIrreducibleAction_of_isIrreducibleFamily (blocks α) (hirr α) (ker L)
        (fun i v hv => by
          rw [mem_ker] at hv ⊢
          have hPWv : (V k * (V k)ᴴ * W α) *ᵥ v = 0 := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]; simpa [L] using congrArg (V k *ᵥ ·) hv
          have h1 : (V k * (V k)ᴴ * W α) *ᵥ (blocks α i *ᵥ v) = 0 := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (V k * (V k)ᴴ), ← hWint α i,
              ← Matrix.mul_assoc (V k * (V k)ᴴ), ← hComm k i, Matrix.mul_assoc (K i),
              ← Matrix.mulVec_mulVec, hPWv, Matrix.mulVec_zero]
          simpa [L, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hiso k] using
            congrArg ((V k)ᴴ *ᵥ ·) h1) with hbot | htop
    · have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
      simp only [Module.finrank_fin_fun] at hle; exact hle.trans (hle4 k)
    · exact (hk <| Matrix.ext fun a b => by
        have h : ((V k)ᴴ * W α) *ᵥ (Pi.single b (1 : ℂ) : Fin (cdim α) → ℂ) = 0 :=
          mem_ker.mp (htop ▸ Submodule.mem_top)
        simpa [Matrix.mulVec_single_one] using congrFun h a).elim
  rw [← hMap]
  exact choiRank_le_pow_of_irreducible_blockDecomp_le_four K blocks W hcle4 hirr
    hWiso hWsum hWorth hWint hp

private theorem choiRank_le_pow_of_faithful_pow_le_four_aux {D p : ℕ}
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hF : IsChannel F) (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : (F ^ p) ρ = ρ)
    (hPart : ∀ (r : ℕ) (dim : Fin r → ℕ), (∀ k, 0 < dim k) → (∑ k, dim k = D) →
      (r = 1 → IsIrreducibleMap F) → ∀ k, dim k ≤ 4) :
    choiRank F ≤ choiRank (F ^ p) := by
  obtain ⟨K, hK⟩ := Channel.hasKrausCard_choiRank_of_cp hF.cp
  have hMap : Kraus.transferMap K = F := LinearMap.ext fun X => (hK X).symm
  have hTP : IsLeftCanonical K := kraus_sum_conjTranspose_mul_of_tp K F hK hF.tp
  obtain ⟨r, dim, blocks, V, _, hpos, hsumDim, hirr, _, hiso, hsum, horth, hint, _, _, _, _⟩ :=
    MPSTensor.exists_unitary_irreducible_blockDecomp_of_leftCanonical_of_pow_posDef_fixedPoint
      K hTP hp hρ (by rwa [hMap])
  have hle4 : ∀ k, dim k ≤ 4 := hPart r dim hpos hsumDim fun hr1 => by
    subst hr1
    exact hMap ▸ Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily K
      (isIrreducibleFamily_of_single_isometry K (blocks 0) (V 0) (hiso 0) (by simpa using hsum)
        (hint 0) (hirr 0))
  rw [← hMap]
  exact choiRank_le_pow_of_irreducible_blockDecomp_le_four K blocks V hle4 hirr
    hiso hsum horth hint hp

/-- **Unconditional faithful `D = 4` channel root-rank inequality (from a faithful power).**
Every channel `F` on `M_4(ℂ)` whose `p`-th power (`p > 0`) fixes a positive-definite matrix
satisfies `choiRank F ≤ choiRank (F ^ p)` across all partitions of `4`. Source:
arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_pow_fin_four
    {F : Module.End ℂ (Matrix (Fin 4) (Fin 4) ℂ)} (hF : IsChannel F) {p : ℕ} (hp : 0 < p)
    {ρ : Matrix (Fin 4) (Fin 4) ℂ} (hρ : ρ.PosDef) (hFix : (F ^ p) ρ = ρ) :
    choiRank F ≤ choiRank (F ^ p) :=
  choiRank_le_pow_of_faithful_pow_le_four_aux hF hp hρ hFix fun _ dim _ hsum _ k =>
    hsum ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (dim j)) (Finset.mem_univ k)

/-- **Unconditional faithful `D = 4` channel root-rank inequality.**
Every faithful channel `F` on `M_4(ℂ)` satisfies `choiRank F ≤ choiRank (F ^ p)` for all `p > 0`.
Source: arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_fin_four
    {F : Module.End ℂ (Matrix (Fin 4) (Fin 4) ℂ)} (hF : IsChannel F) {p : ℕ} (hp : 0 < p)
    {ρ : Matrix (Fin 4) (Fin 4) ℂ} (hρ : ρ.PosDef) (hFix : F ρ = ρ) :
    choiRank F ≤ choiRank (F ^ p) :=
  choiRank_le_pow_of_faithful_pow_fin_four hF hp hρ (fixedPoint_pow_of_fixedPoint hFix p)

/-- **Reducible faithful `D = 5` channel root-rank inequality (from a faithful power).**
Every reducible (`¬ IsIrreducibleMap F`) channel `F` on `M_5(ℂ)` whose `p`-th power (`p > 0`)
fixes a positive-definite matrix decomposes into blocks of dimension `≤ 4` and therefore satisfies
`choiRank F ≤ choiRank (F ^ p)`. Source: arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_pow_not_irreducible_fin_five
    {F : Module.End ℂ (Matrix (Fin 5) (Fin 5) ℂ)} (hF : IsChannel F)
    (hRed : ¬ IsIrreducibleMap F) {p : ℕ} (hp : 0 < p)
    {ρ : Matrix (Fin 5) (Fin 5) ℂ} (hρ : ρ.PosDef) (hFix : (F ^ p) ρ = ρ) :
    choiRank F ≤ choiRank (F ^ p) :=
  choiRank_le_pow_of_faithful_pow_le_four_aux hF hp hρ hFix fun r dim hpos hsum hOne => by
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

/-- **Reducible faithful `D = 5` channel root-rank inequality.**
Every reducible faithful channel `F` on `M_5(ℂ)` satisfies `choiRank F ≤ choiRank (F ^ p)` for
all `p > 0`. Source: arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_not_irreducible_fin_five
    {F : Module.End ℂ (Matrix (Fin 5) (Fin 5) ℂ)} (hF : IsChannel F)
    (hRed : ¬ IsIrreducibleMap F) {p : ℕ} (hp : 0 < p)
    {ρ : Matrix (Fin 5) (Fin 5) ℂ} (hρ : ρ.PosDef) (hFix : F ρ = ρ) :
    choiRank F ≤ choiRank (F ^ p) :=
  choiRank_le_pow_of_faithful_pow_not_irreducible_fin_five hF hRed hp hρ
    (fixedPoint_pow_of_fixedPoint hFix p)

end Channel

/-! ## Section 3: Unconditional `D = 4`, multi-4-block, and reducible `D = 5` Theorem 4.1 -/

namespace MPSTensor

/-- Every completely positive `p`-th root of an irreducible `D = 4` tensor's transfer map yields a
`p`-refinement unconditionally. Source: arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_cp_root_of_irreducible_fin_four
    {d p : ℕ} (B : MPSTensor d 4) (hp : 0 < p) (hIrr : IsIrreducibleMap (Kraus.transferMap B))
    {F : Module.End ℂ (Matrix (Fin 4) (Fin 4) ℂ)} (hF : IsCPMap F)
    (hpow : Kraus.transferMap B = F ^ p) : IsPRefinable B p :=
  isPRefinable_of_cp_root_choiRank_le_transferMap B hp hF hpow
    (hpow ▸ Channel.choiRank_le_pow_of_irreducible_pow_fin_four hF hp (hpow ▸ hIrr))

/-- **Unconditional `D = 4` converse of Theorem 4.1 for irreducible transfer maps.**
Channel `p`-divisibility implies `p`-refinability for every irreducible `D = 4` tensor. Source:
arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_isPDivisibleChannel_of_irreducible_fin_four
    {d p : ℕ} (B : MPSTensor d 4) (hp : 0 < p) (hIrr : IsIrreducibleMap (Kraus.transferMap B))
    (hDiv : IsPDivisibleChannel (Kraus.transferMap B) p) : IsPRefinable B p :=
  let ⟨_, hF, hpow⟩ := hDiv
  isPRefinable_of_cp_root_of_irreducible_fin_four B hp hIrr hF.cp hpow

/-- **Unconditional `D = 4` converse of Theorem 4.1 for faithful tensors (single- or multi-block).**
Channel `p`-divisibility implies `p`-refinability for every faithful `D = 4` tensor. Source:
arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_isPDivisibleChannel_of_faithful_fin_four
    {d p : ℕ} (B : MPSTensor d 4) (hp : 0 < p)
    {ρ : Matrix (Fin 4) (Fin 4) ℂ} (hρ : ρ.PosDef) (hFix : Kraus.transferMap B ρ = ρ)
    (hDiv : IsPDivisibleChannel (Kraus.transferMap B) p) : IsPRefinable B p := by
  obtain ⟨F, hF, hpow⟩ := hDiv
  exact isPRefinable_of_cp_root_choiRank_le_transferMap B hp hF.cp hpow
    (hpow ▸ Channel.choiRank_le_pow_of_faithful_pow_fin_four hF hp hρ (hpow ▸ hFix))

private theorem isPRefinable_of_isPDivisibleChannel_of_faithful_dim_eq_four
    {d D p : ℕ} (hD : D = 4) (B : MPSTensor d D) (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : Kraus.transferMap B ρ = ρ)
    (hDiv : IsPDivisibleChannel (Kraus.transferMap B) p) : IsPRefinable B p := by
  subst hD; exact isPRefinable_of_isPDivisibleChannel_of_faithful_fin_four B hp hρ hFix hDiv

private theorem isPDivisibleChannel_of_isPRefinable_of_isPeriodic_aux
    {d D m p : ℕ} (B : MPSTensor d D) (hPer : IsPeriodic m B) (hp : 0 < p)
    (hRef : IsPRefinable B p) : IsPDivisibleChannel (Kraus.transferMap B) p := by
  classical
  let B₁ : MPSTensor d (∑ _ : Fin 1, D) :=
    MPTensor.toTensorFromBlocks (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => B)
  obtain ⟨R', hR'LC, hR'pow⟩ := exists_isLeftCanonical_transferMap_eq_pow_of_isPRefinable
    (fun _ : Fin 1 => B) (fun _ : Fin 1 => (1 : ℂ)) (fun _ => by simp)
    (fun _ : Fin 1 => m) (fun _ => hPer) hp (by
      obtain ⟨A, W, hW, hcoeff⟩ := hRef
      refine ⟨A, W, hW, fun N τ => (hcoeff N τ).trans (Finset.sum_congr rfl fun σ _ => ?_)⟩
      congr 1; change mpv B σ = mpv B₁ σ
      rw [show mpv B₁ σ = ∑ _ : Fin 1, (1 : ℂ) ^ N * mpv B σ from
        mpv_toTensorFromBlocks_eq_sum _ _ σ]; simp)
  let V : Matrix (Fin (∑ _ : Fin 1, D)) (Fin D) ℂ := MPSTensor.blockInclusion (fun _ => D) 0
  have hVhV : (Vᴴ * V : Matrix (Fin D) (Fin D) ℂ) = 1 :=
    MPSTensor.blockInclusion_conjTranspose_mul_self _ _
  have hVVh : (V * Vᴴ : Matrix (Fin (∑ _ : Fin 1, D)) (Fin (∑ _ : Fin 1, D)) ℂ) = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ ℂ (A := Vᴴ) (B := V) (by simp)).mp hVhV
  have hConjT (T : MPSTensor d (∑ _ : Fin 1, D)) (X : Matrix (Fin D) (Fin D) ℂ) :
      Kraus.transferMap (fun i => Vᴴ * T i * V) X = Vᴴ * Kraus.transferMap T (V * X * Vᴴ) * V := by
    simp only [Kraus.transferMap_apply, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  let R : MPSTensor d D := fun i => Vᴴ * R' i * V
  have hRLC : IsLeftCanonical R := by
    unfold IsLeftCanonical Kraus.IsTP at hR'LC ⊢
    rw [show ∑ i, (R i)ᴴ * R i = Vᴴ * (∑ i, (R' i)ᴴ * R' i) * V by
      rw [Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V Vᴴ, hVVh, Matrix.one_mul], hR'LC, Matrix.mul_one, hVhV]
  have hBeq : B = fun i => Vᴴ * B₁ i * V := funext fun i => by
    have hBi : B₁ i * V = V * B i := by
      simpa only [B₁, one_smul] using
        MPSTensor.toTensorFromBlocks_mul_blockInclusion (fun _ : Fin 1 => (1 : ℂ)) (fun _ => B) 0 i
    rw [Matrix.mul_assoc, hBi, ← Matrix.mul_assoc, hVhV, Matrix.one_mul]
  have hRConj (n : ℕ) (X : Matrix (Fin D) (Fin D) ℂ) :
      ((Kraus.transferMap R) ^ n) X = Vᴴ * (((Kraus.transferMap R') ^ n) (V * X * Vᴴ)) * V :=
    Nat.rec (by simp only [pow_zero, Module.End.one_apply, ← Matrix.mul_assoc]
                rw [hVhV, Matrix.one_mul, Matrix.mul_assoc, hVhV, Matrix.mul_one])
      (fun n ih => by
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hConjT R']
        congr 3; simp only [← Matrix.mul_assoc]
        rw [hVVh, Matrix.one_mul, Matrix.mul_assoc, hVVh, Matrix.mul_one]) n
  exact ⟨Kraus.transferMap R, Kraus.isChannel_mapLM R hRLC, LinearMap.ext fun X => by
    conv_lhs => rw [hBeq]
    rw [hConjT B₁ X, hR'pow, hRConj p X]⟩

/-- **Unconditional single-block `D = 4` Theorem 4.1 equivalence (periodic form).**
For every left-canonical periodic `D = 4` tensor `B` and `p > 0`, `𝔼_B` is `p`-divisible iff `B`
is `p`-refinable. Source: arXiv:1708.00029, Thm. 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_of_isPeriodic_fin_four
    {d m p : ℕ} (B : MPSTensor d 4) (hPer : IsPeriodic m B) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.transferMap B) p ↔ IsPRefinable B p :=
  ⟨isPRefinable_of_isPDivisibleChannel_of_irreducible_fin_four B hp
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B hPer.irreducible),
    isPDivisibleChannel_of_isPRefinable_of_isPeriodic_aux B hPer hp⟩

/-- **Unconditional single-block `D = 4` Theorem 4.1 equivalence (irreducible form II).**
Every single-block irreducible-form-II `D = 4` tensor `B` satisfies
`IsPDivisibleChannel (Kraus.transferMap B) p ↔ IsPRefinable B p` unconditionally for `p > 0`.
Source: arXiv:1708.00029, Thm. 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_of_isIrreducibleFormIIBlock_fin_four
    {d p : ℕ} (B : MPSTensor d 4) (hB : IsIrreducibleFormIIBlock B) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.transferMap B) p ↔ IsPRefinable B p :=
  let ⟨_, hPer⟩ := hB.exists_isPeriodic
  isPDivisibleChannel_iff_isPRefinable_of_isPeriodic_fin_four B hPer hp

/-- **Full unconditional multi-block `D = 4` Theorem 4.1 equivalence (periodic blocks).**
For every unit-weight direct sum `toTensorFromBlocks μ B` of left-canonical periodic blocks with
total bond dimension `4`, channel `p`-divisibility is unconditionally equivalent to
`p`-refinability for all `p > 0`. Source: arXiv:1708.00029, Thm. 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_sum_dim_eq_four
    {d r p : ℕ} {dim : Fin r → ℕ}
    (B : (k : Fin r) → MPSTensor d (dim k)) (μ : Fin r → ℂ) (hμ : ∀ k, ‖μ k‖ = 1)
    (period : Fin r → ℕ) (hPer : ∀ k, IsPeriodic (period k) (B k))
    (hDim : (∑ k, dim k) = 4) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.transferMap (toTensorFromBlocks μ B)) p ↔
      IsPRefinable (toTensorFromBlocks μ B) p := by
  refine ⟨fun hDiv => ?_,
    isPDivisibleChannel_of_isPRefinable_toTensorFromBlocks B μ hμ period hPer hp⟩
  obtain ⟨ρ, hρ, hFix⟩ :=
    exists_posDef_fixedPoint_toTensorFromBlocks_of_isPeriodic B μ hμ period hPer
  exact isPRefinable_of_isPDivisibleChannel_of_faithful_dim_eq_four hDim _ hp hρ hFix hDiv

/-- **Full unconditional multi-block `D = 4` Theorem 4.1 equivalence (irreducible form II blocks).**
Every unit-weight direct sum of irreducible-form-II blocks with total bond dimension `4` satisfies
`IsPDivisibleChannel ↔ IsPRefinable` unconditionally for all `p > 0`. Source:
arXiv:1708.00029, Thm. 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_isIrreducibleFormIIBlock_eq_four
    {d r p : ℕ} {dim : Fin r → ℕ}
    (B : (k : Fin r) → MPSTensor d (dim k)) (μ : Fin r → ℂ) (hμ : ∀ k, ‖μ k‖ = 1)
    (hFormII : ∀ k, IsIrreducibleFormIIBlock (B k))
    (hDim : (∑ k, dim k) = 4) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.transferMap (toTensorFromBlocks μ B)) p ↔
      IsPRefinable (toTensorFromBlocks μ B) p := by
  classical
  choose period hPer using fun k => (hFormII k).exists_isPeriodic
  exact isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_sum_dim_eq_four B μ hμ
    period hPer hDim hp

/-- **Theorem 4.1 converse for faithful tensors whose channel roots have blocks `≤ 4` (arbitrary
`D`).** Source: arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_isPDivisibleChannel_of_blocks_le_four {d D p : ℕ} (B : MPSTensor d D)
    (hp : 0 < p) {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef)
    (hFix : Kraus.transferMap B ρ = ρ) (hDiv : IsPDivisibleChannel (Kraus.transferMap B) p)
    (hRootBlocks : ∀ F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
      IsChannel F → Kraus.transferMap B = F ^ p →
      ∃ (r : ℕ) (dim : Fin r → ℕ) (V : (k : Fin r) → Matrix (Fin D) (Fin (dim k)) ℂ),
        (∀ k, dim k ≤ 4) ∧ (∀ k, (V k)ᴴ * V k = 1) ∧ (∑ k, V k * (V k)ᴴ = 1) ∧
        (∀ k l, k ≠ l → (V k)ᴴ * V l = 0) ∧
        ∀ k, (1 - V k * (V k)ᴴ) * F (V k * (V k)ᴴ) * (1 - V k * (V k)ᴴ) = 0) :
    IsPRefinable B p := by
  obtain ⟨F, hF, hpow⟩ := hDiv
  obtain ⟨r, dim, V, hle4, hiso, hsum, horth, hInv⟩ := hRootBlocks F hF hpow
  exact isPRefinable_of_cp_root_choiRank_le_transferMap B hp hF.cp hpow
    (hpow ▸ Channel.choiRank_le_pow_of_faithful_pow_blocks_le_four hF hp hρ (hpow ▸ hFix)
      V hle4 hiso hsum horth hInv)

/-- **Theorem 4.1 `p`-refinability for multi-block periodic tensors (`dim k ≤ 4`) under a
block-preserving channel root (arbitrary `D`).** Covers arbitrary multi-four-block periodic
targets including the `D = 8` `(4, 4)` case under block-preserving roots. Source:
arXiv:1708.00029, Thm. 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_toTensorFromBlocks_of_blocks_le_four {d r p : ℕ} {dim : Fin r → ℕ}
    (B : (k : Fin r) → MPSTensor d (dim k)) (μ : Fin r → ℂ) (hμ : ∀ k, ‖μ k‖ = 1)
    (period : Fin r → ℕ) (hPer : ∀ k, IsPeriodic (period k) (B k)) (hle4 : ∀ k, dim k ≤ 4)
    (hp : 0 < p) {F : Module.End ℂ (Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ)}
    (hF : IsChannel F) (hpow : Kraus.transferMap (toTensorFromBlocks μ B) = F ^ p)
    (hInv : ∀ k, (1 - blockInclusion dim k * (blockInclusion dim k)ᴴ) *
      F (blockInclusion dim k * (blockInclusion dim k)ᴴ) *
      (1 - blockInclusion dim k * (blockInclusion dim k)ᴴ) = 0) :
    IsPRefinable (toTensorFromBlocks μ B) p := by
  obtain ⟨ρ, hρ, hFix⟩ :=
    exists_posDef_fixedPoint_toTensorFromBlocks_of_isPeriodic B μ hμ period hPer
  exact isPRefinable_of_cp_root_choiRank_le_transferMap _ hp hF.cp hpow
    (hpow ▸ Channel.choiRank_le_pow_of_faithful_pow_blocks_le_four hF hp hρ (hpow ▸ hFix)
      (blockInclusion dim) hle4 (blockInclusion_conjTranspose_mul_self dim)
      (sum_blockInclusion_mul_conjTranspose dim)
      (fun _ _ h => blockInclusion_conjTranspose_mul_eq_zero dim h) hInv)

/-- **Reducible channel roots of faithful `D = 5` tensors yield `p`-refinements unconditionally**,
narrowing the open frontier of Theorem 4.1 strictly to irreducible singular nonunital roots at
`D ≥ 5`. Source: arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_reducible_channel_root_of_faithful_fin_five
    {d p : ℕ} (B : MPSTensor d 5) (hp : 0 < p)
    {ρ : Matrix (Fin 5) (Fin 5) ℂ} (hρ : ρ.PosDef) (hFix : Kraus.transferMap B ρ = ρ)
    {F : Module.End ℂ (Matrix (Fin 5) (Fin 5) ℂ)} (hF : IsChannel F)
    (hRed : ¬ IsIrreducibleMap F) (hpow : Kraus.transferMap B = F ^ p) : IsPRefinable B p :=
  isPRefinable_of_cp_root_choiRank_le_transferMap B hp hF.cp hpow
    (hpow ▸ Channel.choiRank_le_pow_of_faithful_pow_not_irreducible_fin_five hF hRed hp hρ
      (hpow ▸ hFix))

end MPSTensor
end QuarticChannelAndMPS
