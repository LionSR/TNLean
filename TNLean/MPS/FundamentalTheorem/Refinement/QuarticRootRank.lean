/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausRank
public import TNLean.MPS.FundamentalTheorem.Periodic.IrreducibleFormII
public import TNLean.MPS.FundamentalTheorem.Refinement.Defs
public import TNLean.MPS.FundamentalTheorem.Refinement.QuarticWordExpansion
import QICLean.Kraus.Wielandt.KrausIterateChoi
import TNLean.MPS.FundamentalTheorem.Refinement.DivisibleOfRefinable
import TNLean.MPS.FundamentalTheorem.Refinement.FaithfulBlockDecomp
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticCompressedExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.RootChannelRankRefinement
import TNLean.MPS.FundamentalTheorem.Refinement.RootIrreducibility
import QICLean.Kraus.IrreducibleAction
import TNLean.MPS.FundamentalTheorem.Refinement.MultiThreeBlockRootRank
import QICLean.Channel.KrausMap.KrausRepresentation

/-!
# Unconditional `D ≤ 4` Theorem 4.1 equivalence, multi-4-block lifting, and reducible `D = 5` roots

Combines `Matrix.hasWordExpansion_of_irreducible_le_four` (`QuarticCompressedExpansion`) with
inductive multi-block word-expansion lifting to prove the full `D ≤ 4` and multi-4-block frontier
for de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. **Unrestricted multi-block lifting (`Matrix.finrank_le_wordExpand_pi`,
   `Matrix.finrank_le_pow_pi_of_irreducible_le_four`)**: lifts `HasWordExpansion` blockwise across
   arbitrarily many irreducible blocks of dimension `≤ 4` without simultaneous-unit hypotheses.
2. **Unconditional `D ≤ 4` Choi-rank inequalities and Theorem 4.1 equivalences**: covers every
   irreducible CP map on `M_D(ℂ)` (`D ≤ 4`), every faithful channel (or channel with faithful
   power) on `M_D(ℂ)` (`D ≤ 4`), every single-block periodic / irreducible-form-II tensor with
   `D ≤ 4`, and every multi-block unit-weight direct sum of periodic / irreducible-form-II blocks
   of total bond dimension `≤ 4`.
3. **Arbitrary-`D` multi-4-block lifting**: covers faithful channel roots with block dimensions
   `≤ 4` across arbitrary bond dimension `D` (including `D = 8` `(4, 4)` block-preserving roots).
4. **Reducible faithful `D = 5` roots**: every reducible channel on `M_5(ℂ)` whose `p`-th power is
   faithful decomposes into blocks of dimension `≤ 4`, yielding `choiRank F ≤ choiRank (F ^ p)`
   and `p`-refinability from any reducible channel root, narrowing the open frontier strictly to
   irreducible singular nonunital roots at `D ≥ 5`.

**Scope restriction (block-dimension bound `≤ 4` on channel roots):** Resolves all irreducible and
faithful `D ≤ 4` channels, arbitrary-`D` multi-4-block roots, and all reducible faithful `D = 5`
roots; irreducible singular nonunital roots at `D ≥ 5` remain open. See
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (finrank_mono mem_map mul_mem_mul)
open LinearMap (ker range mem_ker)
open MPTensor
open scoped Matrix BigOperators ComplexOrder

/-! ## Section 1: Unrestricted multi-block lifting via `wordExpand` -/

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

section MultiFourBlockLifting
namespace Matrix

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
      let πTail : R →ₐ[ℂ] R' :=
        { toFun := fun X j => X j.succ, map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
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
          ((mem_ker.mp X.property.2).trans (mem_ker.mp Y.property.2).symm)
          (fun i => congrFun hEq i)).symm
      have hT'_le : finrank ℂ (wordExpand S' K' p) ≤ finrank ℂ T₀ := by
        rw [← wordExpand_map_algHom πTail S K₀ p]
        exact (Submodule.finrank_map_le _ _).trans (finrank_mono hW0_le)
      have h1 := Submodule.finrank_map_add_finrank_inf_ker π₀.toLinearMap K
      have h2 := Submodule.finrank_map_add_finrank_inf_ker π₀.toLinearMap T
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

/-- **Unconditional single-block `D ≤ 4` word-span power inequality.**
Every irreducible matrix subspace `S ≤ M_D(ℂ)` (`D ≤ 4`) satisfies `dim S ≤ dim (S ^ p)` for all
`p > 0`. Source: arXiv:1708.00029, Thm. 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem finrank_le_pow_of_irreducible_le_four {D : ℕ} (hD : D ≤ 4)
    (S : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin D → ℂ), (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    {p : ℕ} (hp : 0 < p) :
    finrank ℂ S ≤ finrank ℂ (S ^ p : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)) := by
  rw [← wordExpand_self_eq_pow S hp]
  exact hasWordExpansion_of_irreducible_le_four hD S hIrr p hp S le_rfl

end Matrix
end MultiFourBlockLifting

/-! ## Section 2: Channel Choi-rank inequalities (`D ≤ 4`, multi-4-block, reducible `D = 5`) -/

section QuarticChannelAndMPS

namespace Channel

/-- An irreducible Kraus family has an irreducible one-step operator span `Kraus.wordSpan K 1`. -/
theorem isIrreducible_wordSpan_one {ι : Type*} {D : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (hIrr : Kraus.IsIrreducibleFamily K) :
    ∀ W : Submodule ℂ (Fin D → ℂ),
      (∀ M ∈ Kraus.wordSpan K 1, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤ := fun W hW =>
  Kraus.isIrreducibleAction_of_isIrreducibleFamily K hIrr W fun i v hv =>
    hW (K i) (by rw [Kraus.wordSpan_one]; exact Submodule.subset_span ⟨i, rfl⟩) v hv

/-- If the one-step Kraus span of `K` satisfies `Matrix.HasWordExpansion`, then
`choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p)` for every `p > 0`. Source:
arXiv:1708.00029, Thm. 4.1, lines 812--818; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_hasWordExpansion {ι : Type*} [Fintype ι] {D p : ℕ}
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

/-- **Unconditional `D ≤ 4` irreducible Choi-rank inequality.**
Every irreducible CP endomorphism `F` of `M_D(ℂ)` (`D ≤ 4`) satisfies
`choiRank F ≤ choiRank (F ^ p)` for all `p > 0`. Source: arXiv:1708.00029, Thm. 4.1,
lines 812--818; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_irreducible_le_four {D : ℕ} (hD : D ≤ 4)
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hF : IsCPMap F) (hIrr : IsIrreducibleMap F) {p : ℕ} (hp : 0 < p) :
    choiRank F ≤ choiRank (F ^ p) := by
  obtain ⟨K, hK⟩ := Channel.hasKrausCard_choiRank_of_cp hF
  have hMap : Kraus.mapLM K = F := LinearMap.ext fun X => (hK X).symm
  rw [← hMap]
  exact choiRank_le_pow_of_hasWordExpansion K
    (Matrix.hasWordExpansion_of_irreducible_le_four hD _
      (isIrreducible_wordSpan_one K
        (Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM K (hMap.symm ▸ hIrr)))) hp

/-- **Unconditional `D ≤ 4` root Choi-rank inequality from an irreducible power.**
If `F` is CP on `M_D(ℂ)` (`D ≤ 4`) and `F ^ p` is irreducible (`p > 0`), then
`choiRank F ≤ choiRank (F ^ p)`. Source: arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_irreducible_pow_le_four {D : ℕ} (hD : D ≤ 4)
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hF : IsCPMap F) {p : ℕ} (hp : 0 < p) (hIrrPow : IsIrreducibleMap (F ^ p)) :
    choiRank F ≤ choiRank (F ^ p) := by
  obtain ⟨K, hK⟩ := Channel.hasKrausCard_choiRank_of_cp hF
  have hMap : Kraus.mapLM K = F := LinearMap.ext fun X => (hK X).symm
  have hPow : Kraus.mapLM (Kraus.block K p) = F ^ p :=
    (Kraus.transferMap_block K p).trans (congrArg (· ^ p) hMap)
  exact choiRank_le_pow_of_irreducible_le_four hD hF
    (hMap ▸ Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily K
      (MPSTensor.isIrreducibleFamily_of_block K p
        (Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM _ (hPow.symm ▸ hIrrPow)))) hp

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
    choiRank_mapLM_eq_finrank_wordSpan_one, Kraus.wordSpan_block_one, Kraus.wordSpan_eq_pow_one K p,
    ← hMapOne, ← Submodule.map_pow S emb p,
    (Submodule.equivMapOfInjective emb.toLinearMap hembInj S).symm.finrank_eq,
    (Submodule.equivMapOfInjective emb.toLinearMap hembInj (S ^ p)).symm.finrank_eq]
  exact hFin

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
    choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p) :=
  choiRank_le_pow_of_blockDecomp_hasWordExpansion K blocks V (fun k =>
    Matrix.hasWordExpansion_of_irreducible_le_four (hle4 k) _
      (isIrreducible_wordSpan_one (blocks k) (hirr k)))
    hiso hsum horth hint hp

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
  have hMap : Kraus.mapLM K = F := LinearMap.ext fun X => (hK X).symm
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
  have hMap : Kraus.mapLM K = F := LinearMap.ext fun X => (hK X).symm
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

/-- **Unconditional faithful `D ≤ 4` channel root-rank inequality (from a faithful power).**
Every channel `F` on `M_D(ℂ)` (`D ≤ 4`) whose `p`-th power (`p > 0`) fixes a positive-definite
matrix satisfies `choiRank F ≤ choiRank (F ^ p)` across all partitions of `D`. Source:
arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_pow_le_four {D : ℕ} (hD : D ≤ 4)
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hF : IsChannel F) {p : ℕ} (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : (F ^ p) ρ = ρ) :
    choiRank F ≤ choiRank (F ^ p) :=
  choiRank_le_pow_of_faithful_pow_le_four_aux hF hp hρ hFix fun _ dim _ hsum _ k =>
    (Finset.single_le_sum (fun j _ => Nat.zero_le (dim j)) (Finset.mem_univ k)).trans (hsum ▸ hD)

/-- **Unconditional faithful `D ≤ 4` channel root-rank inequality.**
Every faithful channel `F` on `M_D(ℂ)` (`D ≤ 4`) satisfies `choiRank F ≤ choiRank (F ^ p)` for all
`p > 0`. Source: arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_le_four {D : ℕ} (hD : D ≤ 4)
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hF : IsChannel F) {p : ℕ} (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : F ρ = ρ) :
    choiRank F ≤ choiRank (F ^ p) :=
  choiRank_le_pow_of_faithful_pow_le_four hD hF hp hρ (fixedPoint_pow_of_fixedPoint hFix p)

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
      · simp [Finset.univ_eq_empty] at hsum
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

/-! ## Section 3: Unconditional `D ≤ 4`, multi-4-block, and reducible `D = 5` Theorem 4.1 -/

namespace MPSTensor

/-- Every completely positive `p`-th root of an irreducible `D ≤ 4` tensor's transfer map yields a
`p`-refinement unconditionally. Source: arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_cp_root_of_irreducible_le_four
    {d D p : ℕ} (hD : D ≤ 4) (B : MPSTensor d D) (hp : 0 < p)
    (hIrr : IsIrreducibleMap (Kraus.mapLM B))
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hF : IsCPMap F)
    (hpow : Kraus.mapLM B = F ^ p) : IsPRefinable B p :=
  isPRefinable_of_cp_root_choiRank_le_transferMap B hp hF hpow
    (hpow ▸ Channel.choiRank_le_pow_of_irreducible_pow_le_four hD hF hp (hpow ▸ hIrr))

/-- **Unconditional `D ≤ 4` converse of Theorem 4.1 for irreducible transfer maps.**
Channel `p`-divisibility implies `p`-refinability for every irreducible `D ≤ 4` tensor. Source:
arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_isPDivisibleChannel_of_irreducible_le_four
    {d D p : ℕ} (hD : D ≤ 4) (B : MPSTensor d D) (hp : 0 < p)
    (hIrr : IsIrreducibleMap (Kraus.mapLM B))
    (hDiv : IsPDivisibleChannel (Kraus.mapLM B) p) : IsPRefinable B p :=
  let ⟨_, hF, hpow⟩ := hDiv
  isPRefinable_of_cp_root_of_irreducible_le_four hD B hp hIrr hF.cp hpow

/-- **Unconditional `D ≤ 4` converse of Theorem 4.1 for faithful tensors (single- or multi-block).**
Channel `p`-divisibility implies `p`-refinability for every faithful `D ≤ 4` tensor. Source:
arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_isPDivisibleChannel_of_faithful_le_four
    {d D p : ℕ} (hD : D ≤ 4) (B : MPSTensor d D) (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : Kraus.mapLM B ρ = ρ)
    (hDiv : IsPDivisibleChannel (Kraus.mapLM B) p) : IsPRefinable B p := by
  obtain ⟨F, hF, hpow⟩ := hDiv
  exact isPRefinable_of_cp_root_choiRank_le_transferMap B hp hF.cp hpow
    (hpow ▸ Channel.choiRank_le_pow_of_faithful_pow_le_four hD hF hp hρ (hpow ▸ hFix))

/-- **Unconditional single-block `D ≤ 4` Theorem 4.1 equivalence (periodic form).**
For every left-canonical periodic `D ≤ 4` tensor `B` and `p > 0`, `𝔼_B` is `p`-divisible iff `B`
is `p`-refinable. Source: arXiv:1708.00029, Thm. 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_of_isPeriodic_le_four
    {d D m p : ℕ} (hD : D ≤ 4) (B : MPSTensor d D) (hPer : IsPeriodic m B) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.mapLM B) p ↔ IsPRefinable B p :=
  ⟨isPRefinable_of_isPDivisibleChannel_of_irreducible_le_four hD B hp
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B hPer.irreducible),
    isPDivisibleChannel_of_isPRefinable_of_isPeriodic B hPer hp⟩

/-- **Unconditional single-block `D ≤ 4` Theorem 4.1 equivalence (irreducible form II).**
Every single-block irreducible-form-II `D ≤ 4` tensor `B` satisfies
`IsPDivisibleChannel (Kraus.mapLM B) p ↔ IsPRefinable B p` unconditionally for `p > 0`.
Source: arXiv:1708.00029, Thm. 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_of_isIrreducibleFormIIBlock_le_four
    {d D p : ℕ} (hD : D ≤ 4) (B : MPSTensor d D) (hB : IsIrreducibleFormIIBlock B) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.mapLM B) p ↔ IsPRefinable B p :=
  let ⟨_, hPer⟩ := hB.exists_isPeriodic
  isPDivisibleChannel_iff_isPRefinable_of_isPeriodic_le_four hD B hPer hp

/-- **Full unconditional multi-block `D ≤ 4` Theorem 4.1 equivalence (periodic blocks).**
For every unit-weight direct sum `toTensorFromBlocks μ B` of left-canonical periodic blocks with
total bond dimension `≤ 4`, channel `p`-divisibility is unconditionally equivalent to
`p`-refinability for all `p > 0`. Source: arXiv:1708.00029, Thm. 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_sum_dim_le_four
    {d r p : ℕ} {dim : Fin r → ℕ}
    (B : (k : Fin r) → MPSTensor d (dim k)) (μ : Fin r → ℂ) (hμ : ∀ k, ‖μ k‖ = 1)
    (period : Fin r → ℕ) (hPer : ∀ k, IsPeriodic (period k) (B k))
    (hDim : (∑ k, dim k) ≤ 4) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.mapLM (toTensorFromBlocks μ B)) p ↔
      IsPRefinable (toTensorFromBlocks μ B) p := by
  refine ⟨fun hDiv => ?_,
    isPDivisibleChannel_of_isPRefinable_toTensorFromBlocks B μ hμ period hPer hp⟩
  obtain ⟨ρ, hρ, hFix⟩ :=
    exists_posDef_fixedPoint_toTensorFromBlocks_of_isPeriodic B μ hμ period hPer
  exact isPRefinable_of_isPDivisibleChannel_of_faithful_le_four hDim _ hp hρ hFix hDiv

/-- **Full unconditional multi-block `D ≤ 4` Theorem 4.1 equivalence (irreducible form II blocks).**
Every unit-weight direct sum of irreducible-form-II blocks with total bond dimension `≤ 4` satisfies
`IsPDivisibleChannel ↔ IsPRefinable` unconditionally for all `p > 0`. Source:
arXiv:1708.00029, Thm. 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_isIrreducibleFormIIBlock_le_four
    {d r p : ℕ} {dim : Fin r → ℕ}
    (B : (k : Fin r) → MPSTensor d (dim k)) (μ : Fin r → ℂ) (hμ : ∀ k, ‖μ k‖ = 1)
    (hFormII : ∀ k, IsIrreducibleFormIIBlock (B k))
    (hDim : (∑ k, dim k) ≤ 4) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.mapLM (toTensorFromBlocks μ B)) p ↔
      IsPRefinable (toTensorFromBlocks μ B) p := by
  classical
  choose period hPer using fun k => (hFormII k).exists_isPeriodic
  exact isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_sum_dim_le_four B μ hμ
    period hPer hDim hp

/-- **Theorem 4.1 converse for faithful tensors whose channel roots have blocks `≤ 4` (arbitrary
`D`).** Source: arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_isPDivisibleChannel_of_blocks_le_four {d D p : ℕ} (B : MPSTensor d D)
    (hp : 0 < p) {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef)
    (hFix : Kraus.mapLM B ρ = ρ) (hDiv : IsPDivisibleChannel (Kraus.mapLM B) p)
    (hRootBlocks : ∀ F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
      IsChannel F → Kraus.mapLM B = F ^ p →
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
    (hF : IsChannel F) (hpow : Kraus.mapLM (toTensorFromBlocks μ B) = F ^ p)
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
    {ρ : Matrix (Fin 5) (Fin 5) ℂ} (hρ : ρ.PosDef) (hFix : Kraus.mapLM B ρ = ρ)
    {F : Module.End ℂ (Matrix (Fin 5) (Fin 5) ℂ)} (hF : IsChannel F)
    (hRed : ¬ IsIrreducibleMap F) (hpow : Kraus.mapLM B = F ^ p) : IsPRefinable B p :=
  isPRefinable_of_cp_root_choiRank_le_transferMap B hp hF.cp hpow
    (hpow ▸ Channel.choiRank_le_pow_of_faithful_pow_not_irreducible_fin_five hF hRed hp hρ
      (hpow ▸ hFix))

end MPSTensor
end QuarticChannelAndMPS
