/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PingPongCoreMPO
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Exact midpoint operator Schmidt rank lower bound for the core Ping-Pong Hamiltonian

This module proves the exact exponential midpoint operator Schmidt rank lower bound for
`Polynomial.aeval (pingPongCoreHam hq B k) P` for every bond dimension `B ≥ 2`, every local
dimension `q ≥ 2`, and every polynomial `P ∈ ℂ[X]` of degree `k = j + 4 * s` with nonzero
degree-`k` coefficient `P.coeff k ≠ 0`:

* `card_le_operatorSchmidtRank_of_bilinear_injective`: bilinear test-pairing lower bound on
  operator Schmidt rank.
* `operatorSchmidtRank_cutOperator_aeval_pingPongCoreHam_ge`:
  `B ^ j * (j + 1).choose (2 * s) ≤ operatorSchmidtRank (cutOperator midCut (aeval H_core P))`.
* `operatorSchmidtRank_cutOperator_aeval_pingPongCoreHam_bond_two_ge`:
  at `B = 2` and `k = 12 * m`, `7168 ^ m ≤ 2 ^ (8 * m) * (8 * m + 1).choose (2 * m) ≤ rank`.
* `operatorSchmidtRank_cutOperator_aeval_pingPongCoreHam_general_ge`:
  at general `B ≥ 2`, `s = m`, `j = 4 * B ^ 2 * m`, `k = (4 * B ^ 2 + 4) * m`,
  `4 ^ m * B ^ k ≤ B ^ j * j.choose (2 * s) ≤ rank`.

## References

Supporting the `B ≥ 2` exponential refutation of ALVV, arXiv:1602.08828v2, Proposition 5.7
(`prop:Cheby-AGSP-eff`, lines 1311–1333); documented in
`docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`.
-/

@[expose] public section

open ManyBody (interval mem_interval)
open Matrix
open scoped BigOperators Kronecker Matrix

noncomputable section

namespace TNLean.MPS.AreaLaw

/-! ## Bilinear test-pairing lower bound on operator Schmidt rank -/

private def siteBilin {N q : ℕ} (u v : Fin N → Fin q → ℂ)
    (X : Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ) : ℂ :=
  ∑ σ : Fin N → Fin q, ∑ τ : Fin N → Fin q,
    (∏ i : Fin N, u i (σ i)) * X σ τ * (∏ i : Fin N, v i (τ i))

private theorem siteBilin_singleSiteProductOp {N q : ℕ} (u v : Fin N → Fin q → ℂ)
    (O : Fin N → Matrix (Fin q) (Fin q) ℂ) :
    siteBilin u v (singleSiteProductOp O) =
      ∏ i : Fin N, (u i ⬝ᵥ (O i *ᵥ v i)) := by
  unfold siteBilin singleSiteProductOp
  have h1 : ∀ σ τ : Fin N → Fin q,
      (∏ i : Fin N, u i (σ i)) * (∏ i : Fin N, O i (σ i) (τ i)) *
        (∏ i : Fin N, v i (τ i)) =
      ∏ i : Fin N, (u i (σ i) * O i (σ i) (τ i) * v i (τ i)) := fun σ τ ↦ by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  calc
    ∑ σ : Fin N → Fin q, ∑ τ : Fin N → Fin q,
        ∏ i : Fin N, (u i (σ i) * O i (σ i) (τ i) * v i (τ i))
        = ∑ σ : Fin N → Fin q, ∏ i : Fin N, ∑ b : Fin q,
            (u i (σ i) * O i (σ i) b * v i b) := by
          refine Finset.sum_congr rfl fun σ _ ↦
            (Fintype.prod_sum (fun i b ↦ u i (σ i) * O i (σ i) b * v i b)).symm
    _ = ∏ i : Fin N, ∑ a : Fin q, ∑ b : Fin q, (u i a * O i a b * v i b) :=
          (Fintype.prod_sum (fun i a ↦ ∑ b : Fin q, u i a * O i a b * v i b)).symm
    _ = ∏ i : Fin N, (u i ⬝ᵥ (O i *ᵥ v i)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          ring

private theorem siteBilin_sum {N q : ℕ} {ι' : Type*} [Fintype ι']
    (u v : Fin N → Fin q → ℂ) (f : ι' → Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ) :
    siteBilin u v (∑ x, f x) = ∑ x, siteBilin u v (f x) := by
  simp only [siteBilin, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
  trans ∑ σ : Fin N → Fin q, ∑ x : ι', ∑ τ : Fin N → Fin q,
      (∏ i : Fin N, u i (σ i)) * f x σ τ * (∏ i : Fin N, v i (τ i))
  · refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm
  · exact Finset.sum_comm

private theorem siteBilin_smul {N q : ℕ} (u v : Fin N → Fin q → ℂ) (c : ℂ)
    (X : Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ) :
    siteBilin u v (c • X) = c * siteBilin u v X := by
  simp only [siteBilin, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring

private theorem cutOperator_bilin_eq_siteBilin {N q : ℕ} (S : Finset (Fin N))
    (uL vL : (v : S) → Fin q → ℂ) (uR vR : (v : {v : Fin N // v ∉ S}) → Fin q → ℂ)
    (X : Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ) :
    (∑ a₁ : S → Fin q, ∑ a₂ : S → Fin q,
      ∑ b₁ : {v : Fin N // v ∉ S} → Fin q, ∑ b₂ : {v : Fin N // v ∉ S} → Fin q,
        (∏ v : S, uL v (a₁ v)) * (∏ v : {v : Fin N // v ∉ S}, uR v (b₁ v)) *
          ManyBody.cutOperator (X := fun _ ↦ Fin q) S X (a₁, b₁) (a₂, b₂) *
          (∏ v : S, vL v (a₂ v)) * (∏ v : {v : Fin N // v ∉ S}, vR v (b₂ v))) =
      siteBilin (fun v ↦ if hv : v ∈ S then uL ⟨v, hv⟩ else uR ⟨v, hv⟩)
        (fun v ↦ if hv : v ∈ S then vL ⟨v, hv⟩ else vR ⟨v, hv⟩) X := by
  let eS := ManyBody.cutEquiv (fun _ : Fin N ↦ Fin q) S
  let uFull : Fin N → Fin q → ℂ :=
    fun v ↦ if hv : v ∈ S then uL ⟨v, hv⟩ else uR ⟨v, hv⟩
  let vFull : Fin N → Fin q → ℂ :=
    fun v ↦ if hv : v ∈ S then vL ⟨v, hv⟩ else vR ⟨v, hv⟩
  change _ = siteBilin uFull vFull X
  rw [siteBilin, ← eS.symm.sum_comp]
  simp_rw [← eS.symm.sum_comp, Fintype.sum_prod_type]
  have hprodU (a : S → Fin q) (b : {v : Fin N // v ∉ S} → Fin q) :
      ∏ i : Fin N, uFull i (eS.symm (a, b) i) =
        (∏ v : S, uL v (a v)) * (∏ v : {v : Fin N // v ∉ S}, uR v (b v)) := by
    rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_coe_sort S, ← Finset.prod_coe_sort Sᶜ]
    congr 1
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      simp [uFull, eS, ManyBody.cutEquiv, v.property]
    · refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun v ↦ Finset.mem_compl)
        _ _ fun v ↦ ?_
      have hv : v.val ∉ S := Finset.mem_compl.mp v.property
      simp [uFull, eS, ManyBody.cutEquiv, hv]; rfl
  have hprodV (a : S → Fin q) (b : {v : Fin N // v ∉ S} → Fin q) :
      ∏ i : Fin N, vFull i (eS.symm (a, b) i) =
        (∏ v : S, vL v (a v)) * (∏ v : {v : Fin N // v ∉ S}, vR v (b v)) := by
    rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_coe_sort S, ← Finset.prod_coe_sort Sᶜ]
    congr 1
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      simp [vFull, eS, ManyBody.cutEquiv, v.property]
    · refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun v ↦ Finset.mem_compl)
        _ _ fun v ↦ ?_
      have hv : v.val ∉ S := Finset.mem_compl.mp v.property
      simp [vFull, eS, ManyBody.cutEquiv, hv]; rfl
  simp_rw [hprodU, hprodV]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
    Finset.sum_congr rfl fun b₂ _ ↦ ?_
  have hcut : ManyBody.cutOperator (X := fun _ ↦ Fin q) S X (a₁, b₁) (a₂, b₂) =
      X (eS.symm (a₁, b₁)) (eS.symm (a₂, b₂)) := rfl
  rw [hcut]; ring

/-- If a bipartite matrix `M` has an injective `ι × ι` bilinear pairing matrix against product
left/right test vectors, then `Fintype.card ι ≤ Matrix.operatorSchmidtRank M`. -/
theorem card_le_operatorSchmidtRank_of_bilinear_injective
    {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (M : Matrix (α × β) (α × β) ℂ)
    (uL vL : ι → α → ℂ) (uR vR : ι → β → ℂ)
    (hinj : Function.Injective (Matrix.of fun i j : ι ↦
      ∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β,
        uL i a₁ * uR j b₁ * M (a₁, b₁) (a₂, b₂) * vL i a₂ * vR j b₂).mulVec) :
    Fintype.card ι ≤ Matrix.operatorSchmidtRank M := by
  classical
  let G : Matrix ι ι ℂ := Matrix.of fun i j ↦
    ∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β,
      uL i a₁ * uR j b₁ * M (a₁, b₁) (a₂, b₂) * vL i a₂ * vR j b₂
  obtain ⟨X, Y, hM⟩ := Matrix.hasOperatorSchmidtDecomposition_operatorSchmidtRank M
  let R := Matrix.operatorSchmidtRank M
  let U : Matrix ι (Fin R) ℂ :=
    fun i r ↦ ∑ a₁ : α, ∑ a₂ : α, uL i a₁ * X r a₁ a₂ * vL i a₂
  let V : Matrix (Fin R) ι ℂ :=
    fun r j ↦ ∑ b₁ : β, ∑ b₂ : β, uR j b₁ * Y r b₁ b₂ * vR j b₂
  have hG : G = U * V := by
    ext i j
    symm
    simp only [G, U, V, Matrix.of_apply, hM, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    calc
      (U * V) i j = ∑ r : Fin R, (∑ a₁, ∑ a₂, uL i a₁ * X r a₁ a₂ * vL i a₂) *
          (∑ b₁, ∑ b₂, uR j b₁ * Y r b₁ b₂ * vR j b₂) := rfl
      _ = ∑ r : Fin R, ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂,
            uL i a₁ * uR j b₁ * (X r a₁ a₂ * Y r b₁ b₂) * vL i a₂ * vR j b₂ := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
            Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ by ring
      _ = ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, ∑ r : Fin R,
            uL i a₁ * uR j b₁ * (X r a₁ a₂ * Y r b₁ b₂) * vL i a₂ * vR j b₂ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_comm
      _ = ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂,
            uL i a₁ * uR j b₁ * (∑ r : Fin R, X r a₁ a₂ * Y r b₁ b₂) *
              vL i a₂ * vR j b₂ := by
          refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
            Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  have hrankG : G.rank = Fintype.card ι := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
  calc
    Fintype.card ι = G.rank := hrankG.symm
    _ = (U * V).rank := by rw [hG]
    _ ≤ V.rank := Matrix.rank_mul_le_right U V
    _ ≤ Fintype.card (Fin R) := Matrix.rank_le_card_height V
    _ = Matrix.operatorSchmidtRank M := Fintype.card_fin R

/-! ## Test-vector basis for the core Ping-Pong chain -/

private abbrev PingPongIdx (B j s : ℕ) :=
  (Fin j → Fin B) × {A : Finset (Fin (j + 1)) // A.card = 2 * s}

private def targetBulkWord {B j s : ℕ} (w : Fin j → Fin B) : BoundedWord B (j + 4 * s) :=
  ⟨⟨j, by omega⟩, w⟩

private def targetClockWord {j s : ℕ}
    (A : {A : Finset (Fin (j + 1)) // A.card = 2 * s}) : BoundedWord 2 (j + 4 * s) :=
  ⟨⟨j, by omega⟩, parityWord A.val⟩

private def isoBulkScalar {q B j s : ℕ} (hq : 2 ≤ q) (w : Fin j → Fin B) : ℂ :=
  ∏ site : Fin (wordSiteCount B (j + 4 * s)),
    (wordIsolatorBra hq B (j + 4 * s) (targetBulkWord (s := s) w) site ⬝ᵥ
      (wordProdMat hq (boundedWordList (targetBulkWord (s := s) w)) *ᵥ coneInitVec hq))

private def isoClockScalar {q j s : ℕ} (hq : 2 ≤ q)
    (A : {A : Finset (Fin (j + 1)) // A.card = 2 * s}) : ℂ :=
  ∏ site : Fin (wordSiteCount 2 (j + 4 * s)),
    (wordIsolatorBra hq 2 (j + 4 * s) (targetClockWord A) site ⬝ᵥ
      (wordProdMat hq (boundedWordList (targetClockWord A)) *ᵥ coneInitVec hq))

private def e0Vec (q : ℕ) : Fin q → ℂ := fun a ↦ if a.val = 0 then 1 else 0

private def ppFullBra {q B j s : ℕ} (hq : 2 ≤ q) (idxL idxR : PingPongIdx B j s)
    (v : Fin (pingPongCoreLen B (j + 4 * s))) : Fin q → ℂ :=
  let k := j + 4 * s
  let NL := wordSiteCount 2 k
  let NM := wordSiteCount B k
  if hv0 : v.val = 0 then e0Vec q
  else if hv1 : v.val < 1 + NL then
    wordIsolatorBra hq 2 k (targetClockWord idxL.2) ⟨v.val - 1, by omega⟩
  else if hv2 : v.val < 1 + NL + NM then
    wordIsolatorBra hq B k (targetBulkWord (s := s) idxL.1) ⟨v.val - (1 + NL), by omega⟩
  else if hv3 : v.val < 1 + NL + 2 * NM then
    wordIsolatorBra hq B k (targetBulkWord (s := s) idxR.1) ⟨v.val - (1 + NL + NM), by omega⟩
  else if hv4 : v.val < 1 + 2 * NL + 2 * NM then
    wordIsolatorBra hq 2 k (targetClockWord idxR.2) ⟨v.val - (1 + NL + 2 * NM), by omega⟩
  else e0Vec q

private def ppFullKet {q B j s : ℕ} (hq : 2 ≤ q)
    (v : Fin (pingPongCoreLen B (j + 4 * s))) : Fin q → ℂ :=
  let k := j + 4 * s
  let NL := wordSiteCount 2 k
  let NM := wordSiteCount B k
  if v.val = 0 ∨ 1 + 2 * NL + 2 * NM ≤ v.val then e0Vec q else coneInitVec hq

private theorem ppFullBra_cut_eq {q B j s : ℕ} (hq : 2 ≤ q)
    (idxL idxR : PingPongIdx B j s) (v : Fin (pingPongCoreLen B (j + 4 * s))) :
    (if v ∈ interval (pingPongCoreLen B (j + 4 * s)) 0 (pingPongMidCut B (j + 4 * s)) then
      ppFullBra hq idxL idxL v
    else ppFullBra hq idxR idxR v) = ppFullBra hq idxL idxR v := by
  by_cases hv : v ∈ interval (pingPongCoreLen B (j + 4 * s)) 0 (pingPongMidCut B (j + 4 * s))
  · rw [ite_eq_left hv]
    have hlt := (mem_interval.mp hv).2
    dsimp only [pingPongMidCut] at hlt
    unfold ppFullBra
    by_cases h0 : v.val = 0
    · simp [h0]
    · by_cases h1 : v.val < 1 + wordSiteCount 2 (j + 4 * s)
      · simp [h0, h1]
      · simp [h0, h1, hlt]
  · rw [ite_eq_right hv]
    have hge : pingPongMidCut B (j + 4 * s) ≤ v.val := by
      have := mt mem_interval.mpr hv; omega
    dsimp only [pingPongMidCut] at hge
    unfold ppFullBra
    have h0 : v.val ≠ 0 := by omega
    have h1 : ¬v.val < 1 + wordSiteCount 2 (j + 4 * s) := by omega
    have h2 : ¬v.val < 1 + wordSiteCount 2 (j + 4 * s) + wordSiteCount B (j + 4 * s) := by omega
    simp [h0, h1, h2]

private theorem e0Vec_dot_mulVec {q : ℕ} (hq : 2 ≤ q) (M : Matrix (Fin q) (Fin q) ℂ) :
    e0Vec q ⬝ᵥ (M *ᵥ e0Vec q) = M ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  simp only [dotProduct, Matrix.mulVec, e0Vec]
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro b _ hb; have hbv : b.val ≠ 0 := fun h ↦ hb (Fin.ext h); simp [hbv]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; have hav : a.val ≠ 0 := fun h ↦ ha (Fin.ext h); simp [hav]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A product over an interval of a chain, reindexed by the positions inside the interval. -/
theorem prod_interval_eq_prod_fin {N M : ℕ} (a : ℕ) (ha : a + M ≤ N)
    (f : Fin N → ℂ) :
    ∏ i ∈ interval N a (a + M), f i = ∏ site : Fin M, f ⟨a + site.val, by omega⟩ := by
  refine Finset.prod_bij (fun i hi ↦ (⟨i.val - a, by
      have := mem_interval.mp hi; omega⟩ : Fin M)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ h
    have h1 := mem_interval.mp hi₁; have h2 := mem_interval.mp hi₂
    exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro site _
    exact ⟨⟨a + site.val, by omega⟩, mem_interval.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
      Fin.ext (by dsimp; omega)⟩
  · intro i hi
    have h1 := mem_interval.mp hi
    congr 1; exact Fin.ext (by dsimp; omega)

private theorem prod_ppWordSiteMat_eval {q B j s : ℕ} (hq : 2 ≤ q)
    (idxL idxR : PingPongIdx B j s) (l : List (Fin 3)) (hcnt : l.count 0 ≤ j + 4 * s)
    (α : Fin (l.count 0) → Fin 2) (w : Fin (l.count 0) → Fin B)
    (β : Fin (l.count 0) → Fin 2) :
    (∏ i : Fin (pingPongCoreLen B (j + 4 * s)),
      (ppFullBra hq idxL idxR i ⬝ᵥ
        (pingPongWordSiteMat hq B (j + 4 * s) l α w β i *ᵥ ppFullKet hq i))) =
      (pinGapProduct hq α (gapLeftCount l) ⟨0, by omega⟩ ⟨0, by omega⟩) *
      (∏ site : Fin (wordSiteCount 2 (j + 4 * s)),
        (wordIsolatorBra hq 2 (j + 4 * s) (targetClockWord idxL.2) site ⬝ᵥ
          (wordProdMat hq (boundedWordList (⟨⟨l.count 0, by omega⟩, α⟩ :
            BoundedWord 2 (j + 4 * s))) *ᵥ coneInitVec hq))) *
      (∏ site : Fin (wordSiteCount B (j + 4 * s)),
        (wordIsolatorBra hq B (j + 4 * s) (targetBulkWord (s := s) idxL.1) site ⬝ᵥ
          (wordProdMat hq (boundedWordList (⟨⟨l.count 0, by omega⟩, w⟩ :
            BoundedWord B (j + 4 * s))) *ᵥ coneInitVec hq))) *
      (∏ site : Fin (wordSiteCount B (j + 4 * s)),
        (wordIsolatorBra hq B (j + 4 * s) (targetBulkWord (s := s) idxR.1) site ⬝ᵥ
          (wordProdMat hq (boundedWordList (⟨⟨l.count 0, by omega⟩, w⟩ :
            BoundedWord B (j + 4 * s))) *ᵥ coneInitVec hq))) *
      (∏ site : Fin (wordSiteCount 2 (j + 4 * s)),
        (wordIsolatorBra hq 2 (j + 4 * s) (targetClockWord idxR.2) site ⬝ᵥ
          (wordProdMat hq (boundedWordList (⟨⟨l.count 0, by omega⟩, β⟩ :
            BoundedWord 2 (j + 4 * s))) *ᵥ coneInitVec hq))) *
      (pinGapProduct hq β (gapRightCount l) ⟨0, by omega⟩ ⟨0, by omega⟩) := by
  set k := j + 4 * s
  let N := pingPongCoreLen B k
  set NL := wordSiteCount 2 k
  set NM := wordSiteCount B k
  have hNL : wordSiteCount 2 (j + 4 * s) = NL := rfl
  have hNM : wordSiteCount B (j + 4 * s) = NM := rfl
  let f (i : Fin N) : ℂ :=
    ppFullBra hq idxL idxR i ⬝ᵥ (pingPongWordSiteMat hq B k l α w β i *ᵥ ppFullKet hq i)
  change ∏ i : Fin N, f i = _
  have hN : N = 2 * NL + 2 * NM + 2 := rfl
  have hpart : ∀ {a b c' : ℕ}, a ≤ b → b ≤ c' →
      (∏ i ∈ interval N a c', f i) =
        (∏ i ∈ interval N a b, f i) * (∏ i ∈ interval N b c', f i) :=
    fun {a b c'} hab hbc ↦ by
    have hun : interval N a c' = interval N a b ∪ interval N b c' := by
      ext v; simp only [mem_interval, Finset.mem_union]; omega
    rw [hun, Finset.prod_union (ManyBody.disjoint_interval_interval a b c')]
  have huniv : (Finset.univ : Finset (Fin N)) = interval N 0 N := by
    ext v; simp [mem_interval, v.isLt]
  rw [huniv, hpart (show 0 ≤ 1 + 2 * NL + 2 * NM by omega) (by omega),
    hpart (show 0 ≤ 1 + NL + 2 * NM by omega) (by omega),
    hpart (show 0 ≤ 1 + NL + NM by omega) (by omega),
    hpart (show 0 ≤ 1 + NL by omega) (by omega),
    hpart (show 0 ≤ 1 by omega) (by omega)]
  have h0 : ∏ i ∈ interval N 0 1, f i =
      pinGapProduct hq α (gapLeftCount l) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    have hI0 : interval N 0 1 = {⟨0, by omega⟩} := by
      ext v; simp only [mem_interval, Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hI0, Finset.prod_singleton]
    dsimp only [f, ppFullBra, ppFullKet, pingPongWordSiteMat]
    rw [dite_eq_left rfl, ite_eq_left rfl, ite_eq_left (Or.inl rfl)]
    exact e0Vec_dot_mulVec hq _
  have h1 : ∏ i ∈ interval N 1 (1 + NL), f i =
      ∏ site : Fin NL, (wordIsolatorBra hq 2 k (targetClockWord idxL.2) site ⬝ᵥ
        (wordProdMat hq (boundedWordList (⟨⟨l.count 0, by omega⟩, α⟩ :
          BoundedWord 2 k)) *ᵥ coneInitVec hq)) := by
    rw [prod_interval_eq_prod_fin 1 (by omega) f]
    refine Finset.prod_congr rfl fun site _ ↦ ?_
    dsimp only [f, ppFullBra, ppFullKet, pingPongWordSiteMat]
    rw [dite_eq_right (by omega), dite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), ite_eq_right (by omega)]
    rw [show (⟨1 + site.val - 1, by omega⟩ : Fin NL) = site from Fin.ext (by dsimp; omega)]
    rfl
  have h2 : ∏ i ∈ interval N (1 + NL) (1 + NL + NM), f i =
      ∏ site : Fin NM, (wordIsolatorBra hq B k (targetBulkWord (s := s) idxL.1) site ⬝ᵥ
        (wordProdMat hq (boundedWordList (⟨⟨l.count 0, by omega⟩, w⟩ :
          BoundedWord B k)) *ᵥ coneInitVec hq)) := by
    rw [prod_interval_eq_prod_fin (1 + NL) (by omega) f]
    refine Finset.prod_congr rfl fun site _ ↦ ?_
    dsimp only [f, ppFullBra, ppFullKet, pingPongWordSiteMat]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega)]
    rw [show (⟨1 + NL + site.val - (1 + NL), by omega⟩ : Fin NM) = site from
      Fin.ext (by dsimp; omega)]
    rfl
  have h3 : ∏ i ∈ interval N (1 + NL + NM) (1 + NL + 2 * NM), f i =
      ∏ site : Fin NM, (wordIsolatorBra hq B k (targetBulkWord (s := s) idxR.1) site ⬝ᵥ
        (wordProdMat hq (boundedWordList (⟨⟨l.count 0, by omega⟩, w⟩ :
          BoundedWord B k)) *ᵥ coneInitVec hq)) := by
    rw [show 1 + NL + 2 * NM = 1 + NL + NM + NM by omega,
      prod_interval_eq_prod_fin (1 + NL + NM) (by omega) f]
    refine Finset.prod_congr rfl fun site _ ↦ ?_
    dsimp only [f, ppFullBra, ppFullKet, pingPongWordSiteMat]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), ite_eq_right (by omega)]
    rw [show (⟨1 + NL + NM + site.val - (1 + NL + NM), by omega⟩ : Fin NM) = site from
      Fin.ext (by dsimp; omega)]
    rfl
  have h4 : ∏ i ∈ interval N (1 + NL + 2 * NM) (1 + 2 * NL + 2 * NM), f i =
      ∏ site : Fin NL, (wordIsolatorBra hq 2 k (targetClockWord idxR.2) site ⬝ᵥ
        (wordProdMat hq (boundedWordList (⟨⟨l.count 0, by omega⟩, β⟩ :
          BoundedWord 2 k)) *ᵥ coneInitVec hq)) := by
    rw [show 1 + 2 * NL + 2 * NM = 1 + NL + 2 * NM + NL by omega,
      prod_interval_eq_prod_fin (1 + NL + 2 * NM) (by omega) f]
    refine Finset.prod_congr rfl fun site _ ↦ ?_
    dsimp only [f, ppFullBra, ppFullKet, pingPongWordSiteMat]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega)]
    rw [show (⟨1 + NL + 2 * NM + site.val - (1 + NL + 2 * NM), by omega⟩ : Fin NL) = site from
      Fin.ext (by dsimp; omega)]
    rfl
  have h5 : ∏ i ∈ interval N (1 + 2 * NL + 2 * NM) N, f i =
      pinGapProduct hq β (gapRightCount l) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    have hI5 : interval N (1 + 2 * NL + 2 * NM) N = {⟨1 + 2 * NL + 2 * NM, by omega⟩} := by
      ext v; simp only [mem_interval, Finset.mem_singleton, Fin.ext_iff]
      have hv := v.isLt; omega
    rw [hI5, Finset.prod_singleton]
    dsimp only [f, ppFullBra, ppFullKet, pingPongWordSiteMat]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (Or.inr le_rfl)]
    exact e0Vec_dot_mulVec hq _
  rw [h0, h1, h2, h3, h4, h5]

private theorem siteBilin_pingPongCoreTerm_prod {q B j s d : ℕ} (hq : 2 ≤ q)
    (idxL idxR : PingPongIdx B j s) (hd : d ≤ j + 4 * s) (l : List (Fin 3))
    (hlen : l.length = d) :
    siteBilin (ppFullBra hq idxL idxR) (ppFullKet hq)
        (l.map (pingPongCoreTerm hq B (j + 4 * s))).prod =
      if ∃ hcj : l.count 0 = j, idxL.1 = idxR.1 ∧
          (∀ u : Fin (j + 1), gapLeftCount l (Fin.cast (by omega) u) =
            if u ∈ idxL.2.val then 1 else 0) ∧
          (∀ u : Fin (j + 1), gapRightCount l (Fin.cast (by omega) u) =
            if u ∈ idxR.2.val then 1 else 0) then
        (isoBulkScalar hq (s := s) idxL.1) ^ 2 * isoClockScalar hq idxL.2 *
          isoClockScalar hq idxR.2 * (1 / 2 : ℂ) ^ (4 * s)
      else 0 := by
  let k := j + 4 * s
  rw [prod_pingPongCoreTerm_eq_sum, siteBilin_sum]
  simp_rw [siteBilin_sum, siteBilin_singleSiteProductOp]
  have hcntle : l.count 0 ≤ k := List.count_le_length.trans (hlen.le.trans hd)
  simp_rw [prod_ppWordSiteMat_eval hq idxL idxR l hcntle]
  by_cases hcj : l.count 0 = j
  · by_cases hw : idxL.1 = idxR.1
    · let α₀ : Fin (l.count 0) → Fin 2 := fun i ↦ parityWord idxL.2.val (Fin.cast hcj i)
      let w₀ : Fin (l.count 0) → Fin B := fun i ↦ idxL.1 (Fin.cast hcj i)
      let β₀ : Fin (l.count 0) → Fin 2 := fun i ↦ parityWord idxR.2.val (Fin.cast hcj i)
      have hbwα :
          (⟨⟨l.count 0, by omega⟩, α₀⟩ : BoundedWord 2 k) = targetClockWord idxL.2 := by
        refine Sigma.ext (Fin.ext hcj) ?_; subst hcj; rfl
      have hbww :
          (⟨⟨l.count 0, by omega⟩, w₀⟩ : BoundedWord B k) =
            targetBulkWord (s := s) idxL.1 := by
        refine Sigma.ext (Fin.ext hcj) ?_; subst hcj; rfl
      have hbwβ :
          (⟨⟨l.count 0, by omega⟩, β₀⟩ : BoundedWord 2 k) = targetClockWord idxR.2 := by
        refine Sigma.ext (Fin.ext hcj) ?_; subst hcj; rfl
      rw [Finset.sum_eq_single α₀]
      · rw [Finset.sum_eq_single w₀]
        · rw [Finset.sum_eq_single β₀]
          · rw [hbwα, hbww, hbwβ, ← hw]
            change pinGapProduct hq α₀ (gapLeftCount l) ⟨0, by omega⟩ ⟨0, by omega⟩ *
                isoClockScalar hq idxL.2 * isoBulkScalar hq (s := s) idxL.1 *
                isoBulkScalar hq (s := s) idxL.1 * isoClockScalar hq idxR.2 *
                pinGapProduct hq β₀ (gapRightCount l) ⟨0, by omega⟩ ⟨0, by omega⟩ = _
            by_cases hLR :
                (∀ u : Fin (j + 1), gapLeftCount l (Fin.cast (by omega) u) =
                  if u ∈ idxL.2.val then 1 else 0) ∧
                (∀ u : Fin (j + 1), gapRightCount l (Fin.cast (by omega) u) =
                  if u ∈ idxR.2.val then 1 else 0)
            · rw [ite_eq_left ⟨hcj, rfl, hLR.1, hLR.2⟩]
              have hpL :
                  pinGapProduct hq α₀ (gapLeftCount l) ⟨0, by omega⟩ ⟨0, by omega⟩ =
                    (1 / 2 : ℂ) ^ (2 * s) := by
                subst hcj
                rw [show gapLeftCount l = fun u ↦ if u ∈ idxL.2.val then 1 else 0 from
                  funext hLR.1]
                exact pinGapProduct_parityWord_indicator hq idxL.2.property
              have hpR :
                  pinGapProduct hq β₀ (gapRightCount l) ⟨0, by omega⟩ ⟨0, by omega⟩ =
                    (1 / 2 : ℂ) ^ (2 * s) := by
                subst hcj
                rw [show gapRightCount l = fun u ↦ if u ∈ idxR.2.val then 1 else 0 from
                  funext hLR.2]
                exact pinGapProduct_parityWord_indicator hq idxR.2.property
              rw [hpL, hpR]
              have h4s : (1 / 2 : ℂ) ^ (2 * s) * (1 / 2 : ℂ) ^ (2 * s) =
                  (1 / 2 : ℂ) ^ (4 * s) := by
                rw [← pow_add]; congr 1; omega
              linear_combination
                (isoBulkScalar hq (s := s) idxL.1 ^ 2 * isoClockScalar hq idxL.2 *
                  isoClockScalar hq idxR.2) * h4s
            · rw [ite_eq_right (fun ⟨_, _, h1, h2⟩ ↦ hLR ⟨h1, h2⟩)]
              have hmiss :
                  (∃ u ∈ idxL.2.val, gapLeftCount l (Fin.cast (by omega) u) = 0) ∨
                  (∃ u ∈ idxR.2.val, gapRightCount l (Fin.cast (by omega) u) = 0) := by
                by_contra hboth
                push Not at hboth
                rcases hboth with ⟨hgeL, hgeR⟩
                have hside (g : Fin (l.count 0 + 1) → ℕ)
                    (C : {C : Finset (Fin (j + 1)) // C.card = 2 * s})
                    (hge : ∀ u ∈ C.val, g (Fin.cast (by omega) u) ≠ 0) :
                    2 * s ≤ ∑ u : Fin (l.count 0 + 1), g u ∧
                      ((∑ u : Fin (l.count 0 + 1), g u = 2 * s) →
                        ∀ u : Fin (j + 1), g (Fin.cast (by omega) u) =
                          if u ∈ C.val then 1 else 0) := by
                  have hle : ∀ x ∈ (Finset.univ : Finset (Fin (j + 1))),
                      (if x ∈ C.val then 1 else 0) ≤ g (Fin.cast (by omega) x) := fun x _ ↦ by
                    by_cases hx : x ∈ C.val
                    · have := hge x hx; simp [hx]; omega
                    · simp [hx]
                  have hre : ∑ u : Fin (j + 1), g (Fin.cast (by omega) u) =
                      ∑ u : Fin (l.count 0 + 1), g u :=
                    Equiv.sum_comp (finCongr (by omega)) g
                  refine ⟨?_, fun hsumEq u ↦ ?_⟩
                  · calc
                      2 * s = ∑ u : Fin (j + 1), if u ∈ C.val then 1 else 0 := by
                            simp [C.property]
                      _ ≤ ∑ u : Fin (j + 1), g (Fin.cast (by omega) u) :=
                            Finset.sum_le_sum hle
                      _ = ∑ u : Fin (l.count 0 + 1), g u := hre
                  · have hEq : ∑ x : Fin (j + 1), (if x ∈ C.val then 1 else 0) =
                        ∑ x : Fin (j + 1), g (Fin.cast (by omega) x) := by
                      rw [hre, hsumEq]; simp [C.property]
                    exact ((Finset.sum_eq_sum_iff_of_le hle).mp hEq u
                      (Finset.mem_univ u)).symm
                have hL := hside (gapLeftCount l) idxL.2 hgeL
                have hR := hside (gapRightCount l) idxR.2 hgeR
                have htot := sum_gap_counts_eq_length l
                exact hLR ⟨hL.2 (by omega), hR.2 (by omega)⟩
              rcases hmiss with hmissL | hmissR
              · have hzL : pinGapProduct hq α₀ (gapLeftCount l)
                    ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
                  subst hcj
                  exact pinGapProduct_parityWord_eq_zero hq idxL.2.property hmissL
                simp [hzL]
              · have hzR : pinGapProduct hq β₀ (gapRightCount l)
                    ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
                  subst hcj
                  exact pinGapProduct_parityWord_eq_zero hq idxR.2.property hmissR
                simp [hzR]
          · intro β _ hβ
            have hne : (⟨⟨l.count 0, by omega⟩, β⟩ : BoundedWord 2 k) ≠
                targetClockWord idxR.2 := fun h ↦ hβ <|
              eq_of_heq (Sigma.mk.inj_iff.mp (h.trans hbwβ.symm)).2
            rw [wordIsolator_prod_eq_zero_of_ne hq hne]; ring
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro w _ hw'
          refine Finset.sum_eq_zero fun β _ ↦ ?_
          have hne : (⟨⟨l.count 0, by omega⟩, w⟩ : BoundedWord B k) ≠
              targetBulkWord (s := s) idxL.1 := fun h ↦ hw' <|
            eq_of_heq (Sigma.mk.inj_iff.mp (h.trans hbww.symm)).2
          rw [wordIsolator_prod_eq_zero_of_ne hq hne]; ring
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro α _ hα
        refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
        have hne : (⟨⟨l.count 0, by omega⟩, α⟩ : BoundedWord 2 k) ≠
            targetClockWord idxL.2 := fun h ↦ hα <|
          eq_of_heq (Sigma.mk.inj_iff.mp (h.trans hbwα.symm)).2
        rw [wordIsolator_prod_eq_zero_of_ne hq hne]; ring
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right (fun ⟨_, h, _⟩ ↦ hw h)]
      refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun w _ ↦
        Finset.sum_eq_zero fun β _ ↦ ?_
      by_cases h1 :
          (⟨⟨l.count 0, by omega⟩, w⟩ : BoundedWord B k) = targetBulkWord (s := s) idxL.1
      · have h2 : (⟨⟨l.count 0, by omega⟩, w⟩ : BoundedWord B k) ≠
            targetBulkWord (s := s) idxR.1 := fun h2 ↦
          hw (eq_of_heq (Sigma.mk.inj_iff.mp (h1.symm.trans h2)).2)
        rw [wordIsolator_prod_eq_zero_of_ne hq h2]; ring
      · rw [wordIsolator_prod_eq_zero_of_ne hq h1]; ring
  · rw [ite_eq_right (fun ⟨h, _⟩ ↦ hcj h)]
    refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun w _ ↦
      Finset.sum_eq_zero fun β _ ↦ ?_
    have hne :
        (⟨⟨l.count 0, by omega⟩, w⟩ : BoundedWord B k) ≠ targetBulkWord (s := s) idxL.1 :=
      fun h ↦ hcj (congrArg (fun x : BoundedWord B k ↦ x.1.val) h)
    rw [wordIsolator_prod_eq_zero_of_ne hq hne]; ring

private theorem pingPongCoreHam_pow_eq_sum {q B k : ℕ} (hq : 2 ≤ q) (d : ℕ) :
    pingPongCoreHam hq B k ^ d =
      ∑ z : Fin d → Fin 3, ((List.ofFn z).map (pingPongCoreTerm hq B k)).prod := by
  induction d with
  | zero =>
    simp only [pow_zero]
    rw [Finset.sum_eq_single Fin.elim0]
    · simp
    · intro z _ hz; exact absurd (funext fun i ↦ Fin.elim0 i) hz
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ d ih =>
    rw [pow_succ', ih]
    have hsum : pingPongCoreHam hq B k = ∑ a : Fin 3, pingPongCoreTerm hq B k a := by
      simp [pingPongCoreHam, pingPongCoreTerm, Fin.sum_univ_three]
    rw [hsum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [← (Fin.consEquiv (fun _ : Fin (d + 1) ↦ Fin 3)).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    simp [List.ofFn_succ]

private theorem siteBilin_aeval_pingPongCoreHam {q B j s : ℕ} (hq : 2 ≤ q)
    (P : Polynomial ℂ) (hdeg : P.natDegree ≤ j + 4 * s)
    (idxL idxR : PingPongIdx B j s) :
    siteBilin (ppFullBra hq idxL idxR) (ppFullKet hq)
        (Polynomial.aeval (pingPongCoreHam hq B (j + 4 * s)) P) =
      if idxL.1 = idxR.1 then
        P.coeff (j + 4 * s) * (isoBulkScalar hq (s := s) idxL.1) ^ 2 *
          isoClockScalar hq idxL.2 * isoClockScalar hq idxR.2 * (1 / 2 : ℂ) ^ (4 * s) *
          (overlapGramMatrix (j + 1) (2 * s) idxL.2 idxR.2)
      else 0 := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range, siteBilin_sum]
  simp_rw [siteBilin_smul, pingPongCoreHam_pow_eq_sum, siteBilin_sum]
  rw [Finset.sum_eq_single (Fin.last (j + 4 * s))]
  · simp only [Fin.val_last]
    have htop : ∀ z : Fin (j + 4 * s) → Fin 3,
        siteBilin (ppFullBra hq idxL idxR) (ppFullKet hq)
          ((List.ofFn z).map (pingPongCoreTerm hq B (j + 4 * s))).prod =
        if ∃ hcj : (List.ofFn z).count 0 = j, idxL.1 = idxR.1 ∧
            (∀ u : Fin (j + 1), gapLeftCount (List.ofFn z) (Fin.cast (by omega) u) =
              if u ∈ idxL.2.val then 1 else 0) ∧
            (∀ u : Fin (j + 1), gapRightCount (List.ofFn z) (Fin.cast (by omega) u) =
              if u ∈ idxR.2.val then 1 else 0) then
          (isoBulkScalar hq (s := s) idxL.1) ^ 2 * isoClockScalar hq idxL.2 *
            isoClockScalar hq idxR.2 * (1 / 2 : ℂ) ^ (4 * s)
        else 0 := fun z ↦
      siteBilin_pingPongCoreTerm_prod hq idxL idxR le_rfl (List.ofFn z) (List.length_ofFn)
    simp_rw [htop]
    by_cases hw : idxL.1 = idxR.1
    · rw [ite_eq_left hw]
      have hcond (z : Fin (j + 4 * s) → Fin 3) :
          (∃ hcj : (List.ofFn z).count 0 = j, idxL.1 = idxR.1 ∧
            (∀ u : Fin (j + 1), gapLeftCount (List.ofFn z) (Fin.cast (by omega) u) =
              if u ∈ idxL.2.val then 1 else 0) ∧
            (∀ u : Fin (j + 1), gapRightCount (List.ofFn z) (Fin.cast (by omega) u) =
              if u ∈ idxR.2.val then 1 else 0)) ↔
          (∃ hcj : (List.ofFn z).count 0 = j,
            (∀ u : Fin (j + 1), gapLeftCount (List.ofFn z) (Fin.cast (by omega) u) =
              if u ∈ idxL.2.val then 1 else 0) ∧
            (∀ u : Fin (j + 1), gapRightCount (List.ofFn z) (Fin.cast (by omega) u) =
              if u ∈ idxR.2.val then 1 else 0)) :=
        ⟨fun ⟨hc, _, h1, h2⟩ ↦ ⟨hc, h1, h2⟩,
          fun ⟨hc, h1, h2⟩ ↦ ⟨hc, hw, h1, h2⟩⟩
      simp_rw [hcond, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      rw [card_interleaving_words idxL.2.val idxR.2.val idxL.2.property idxR.2.property]
      simp only [overlapGramMatrix, Nat.cast_pow, Nat.cast_ofNat]
      ring
    · rw [ite_eq_right hw]
      have hz : ∑ z : Fin (j + 4 * s) → Fin 3,
          (if ∃ hcj : (List.ofFn z).count 0 = j, idxL.1 = idxR.1 ∧
              (∀ u : Fin (j + 1), gapLeftCount (List.ofFn z) (Fin.cast (by omega) u) =
                if u ∈ idxL.2.val then 1 else 0) ∧
              (∀ u : Fin (j + 1), gapRightCount (List.ofFn z) (Fin.cast (by omega) u) =
                if u ∈ idxR.2.val then 1 else 0) then
            isoBulkScalar hq (s := s) idxL.1 ^ 2 * isoClockScalar hq idxL.2 *
              isoClockScalar hq idxR.2 * (1 / 2 : ℂ) ^ (4 * s)
          else 0) = 0 :=
        Finset.sum_eq_zero fun z _ ↦ ite_eq_right fun ⟨_, h, _⟩ ↦ hw h
      rw [hz, mul_zero]
  · intro d _ hd
    have hdlt : d.val < j + 4 * s := lt_of_le_of_ne (Nat.le_of_lt_succ d.isLt)
      (fun h ↦ hd (Fin.ext h))
    have hz : ∑ z : Fin d.val → Fin 3,
        siteBilin (ppFullBra hq idxL idxR) (ppFullKet hq)
          ((List.ofFn z).map (pingPongCoreTerm hq B (j + 4 * s))).prod = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      rw [siteBilin_pingPongCoreTerm_prod hq idxL idxR hdlt.le (List.ofFn z) (List.length_ofFn)]
      refine ite_eq_right fun ⟨hc, _, hL, hR⟩ ↦ ?_
      have htot := sum_gap_counts_eq_length (List.ofFn z)
      have hsumL : ∑ u : Fin ((List.ofFn z).count 0 + 1), gapLeftCount (List.ofFn z) u =
          2 * s := by
        rw [← (finCongr (show j + 1 = (List.ofFn z).count 0 + 1 by omega)).sum_comp]
        simp_rw [finCongr_apply, hL, Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Nat.cast_id, idxL.2.property]
      have hsumR : ∑ u : Fin ((List.ofFn z).count 0 + 1), gapRightCount (List.ofFn z) u =
          2 * s := by
        rw [← (finCongr (show j + 1 = (List.ofFn z).count 0 + 1 by omega)).sum_comp]
        simp_rw [finCongr_apply, hR, Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Nat.cast_id, idxR.2.property]
      simp only [List.length_ofFn] at htot
      omega
    rw [hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Exact midpoint cut-rank lower bound -/

/-- **Core Ping-Pong midpoint cut-rank lower bound:** for every bond dimension `B`, local
dimension `q ≥ 2`, `j s : ℕ`, `k = j + 4 * s`, and every polynomial `P ∈ ℂ[X]` of degree at
most `k` with nonzero degree-`k` coefficient `P.coeff k ≠ 0`, the midpoint operator Schmidt
rank of `Polynomial.aeval (pingPongCoreHam hq B k) P` is at least
`B ^ j * (j + 1).choose (2 * s)`.

Supporting the exponential refutation of the printed `B ^ k` bound in ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1311–1333; see `docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`. -/
theorem operatorSchmidtRank_cutOperator_aeval_pingPongCoreHam_ge
    {q B j s : ℕ} (hq : 2 ≤ q) (P : Polynomial ℂ)
    (hdeg : P.natDegree ≤ j + 4 * s) (hlead : P.coeff (j + 4 * s) ≠ 0) :
    B ^ j * (j + 1).choose (2 * s) ≤
      Matrix.operatorSchmidtRank
        (ManyBody.cutOperator (X := fun _ ↦ Fin q)
          (interval (pingPongCoreLen B (j + 4 * s)) 0 (pingPongMidCut B (j + 4 * s)))
          (Polynomial.aeval (pingPongCoreHam hq B (j + 4 * s)) P)) := by
  classical
  let k := j + 4 * s
  let N := pingPongCoreLen B k
  let S := interval N 0 (pingPongMidCut B k)
  have hcardIdx : Fintype.card (PingPongIdx B j s) = B ^ j * (j + 1).choose (2 * s) := by
    have he : {A : Finset (Fin (j + 1)) // A.card = 2 * s} ≃
        ↥(Finset.powersetCard (2 * s) (Finset.univ : Finset (Fin (j + 1)))) :=
      { toFun := fun A ↦
          ⟨A.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.property⟩⟩
        invFun := fun A ↦ ⟨A.val, (Finset.mem_powersetCard.mp A.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simp only [PingPongIdx, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_congr he, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
  rw [← hcardIdx]
  let uL : PingPongIdx B j s → (S → Fin q) → ℂ :=
    fun idx σL ↦ ∏ v : S, ppFullBra hq idx idx v.val (σL v)
  let vL : PingPongIdx B j s → (S → Fin q) → ℂ :=
    fun _ τL ↦ ∏ v : S, ppFullKet (B := B) (j := j) (s := s) hq v.val (τL v)
  let uR : PingPongIdx B j s → ({v : Fin N // v ∉ S} → Fin q) → ℂ :=
    fun idx σR ↦ ∏ v : {v : Fin N // v ∉ S}, ppFullBra hq idx idx v.val (σR v)
  let vR : PingPongIdx B j s → ({v : Fin N // v ∉ S} → Fin q) → ℂ :=
    fun _ τR ↦
      ∏ v : {v : Fin N // v ∉ S}, ppFullKet (B := B) (j := j) (s := s) hq v.val (τR v)
  refine card_le_operatorSchmidtRank_of_bilinear_injective _ uL vL uR vR ?_
  intro x y hxy
  have hsub : (Matrix.of fun i j' : PingPongIdx B j s ↦
      ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, uL i a₁ * uR j' b₁ *
        ManyBody.cutOperator (X := fun _ ↦ Fin q) S
          (Polynomial.aeval (pingPongCoreHam hq B k) P) (a₁, b₁) (a₂, b₂) *
        vL i a₂ * vR j' b₂) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  suffices h0 : x - y = 0 from sub_eq_zero.mp h0
  let v := x - y
  funext ⟨w, A⟩
  have hisoM_ne : isoBulkScalar hq (s := s) w ≠ 0 :=
    wordIsolator_prod_ne_zero_self hq (targetBulkWord (s := s) w)
  have hisoL_ne (B' : {B' : Finset (Fin (j + 1)) // B'.card = 2 * s}) :
      isoClockScalar hq B' ≠ 0 :=
    wordIsolator_prod_ne_zero_self hq (targetClockWord B')
  let z : {B' : Finset (Fin (j + 1)) // B'.card = 2 * s} → ℂ :=
    fun B' ↦ isoClockScalar hq B' * v (w, B')
  have hz0 : overlapGramMatrix (j + 1) (2 * s) *ᵥ z = 0 := by
    funext A'
    have hrow := congrFun hsub (w, A')
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hrow
    have hrewrite (idxR : PingPongIdx B j s) :
        (∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, uL (w, A') a₁ * uR idxR b₁ *
          ManyBody.cutOperator (X := fun _ ↦ Fin q) S
            (Polynomial.aeval (pingPongCoreHam hq B k) P) (a₁, b₁) (a₂, b₂) *
          vL (w, A') a₂ * vR idxR b₂) =
        if w = idxR.1 then
          P.coeff k * isoBulkScalar hq (s := s) w ^ 2 * isoClockScalar hq A' *
            isoClockScalar hq idxR.2 * (1 / 2 : ℂ) ^ (4 * s) *
            overlapGramMatrix (j + 1) (2 * s) A' idxR.2
        else 0 := by
      rw [cutOperator_bilin_eq_siteBilin S (fun v ↦ ppFullBra hq (w, A') (w, A') v.val)
        (fun v ↦ ppFullKet (B := B) (j := j) (s := s) hq v.val)
        (fun v ↦ ppFullBra hq idxR idxR v.val)
        (fun v ↦ ppFullKet (B := B) (j := j) (s := s) hq v.val)]
      have hu : (fun v : Fin N ↦ if v ∈ S then ppFullBra hq (w, A') (w, A') v else
          ppFullBra hq idxR idxR v) = ppFullBra hq (w, A') idxR :=
        funext (ppFullBra_cut_eq hq (w, A') idxR)
      have hv : (fun v : Fin N ↦ if v ∈ S then ppFullKet (B := B) (j := j) (s := s) hq v else
          ppFullKet (B := B) (j := j) (s := s) hq v) =
          ppFullKet (B := B) (j := j) (s := s) hq := by
        funext i; split_ifs <;> rfl
      simp only [dite_eq_ite, hu, hv]
      exact siteBilin_aeval_pingPongCoreHam hq P hdeg (w, A') idxR
    simp_rw [hrewrite] at hrow
    have hfac :
        (∑ j' : PingPongIdx B j s,
            (if w = j'.1 then
              P.coeff k * isoBulkScalar hq (s := s) w ^ 2 * isoClockScalar hq A' *
                isoClockScalar hq j'.2 * (1 / 2 : ℂ) ^ (4 * s) *
                overlapGramMatrix (j + 1) (2 * s) A' j'.2
            else 0) * v j') =
          (P.coeff k * isoBulkScalar hq (s := s) w ^ 2 * isoClockScalar hq A' *
            (1 / 2 : ℂ) ^ (4 * s)) *
            (overlapGramMatrix (j + 1) (2 * s) *ᵥ z) A' := by
      simp only [PingPongIdx, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single w]
      · simp only [↓reduceIte, Matrix.mulVec, dotProduct, z, Finset.mul_sum]
        refine Finset.sum_congr rfl fun B' _ ↦ by ring
      · intro w' _ hw'; simp [Ne.symm hw']
      · intro h; exact absurd (Finset.mem_univ w) h
    rw [hfac] at hrow
    have hscale : P.coeff k * isoBulkScalar hq (s := s) w ^ 2 * isoClockScalar hq A' *
        (1 / 2 : ℂ) ^ (4 * s) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero hlead (pow_ne_zero 2 hisoM_ne))
        (hisoL_ne A')) (pow_ne_zero (4 * s) (by norm_num))
    exact (mul_eq_zero.mp hrow).resolve_left hscale
  have hz_eq : z = 0 := overlapGramMatrix_mulVec_injective (j + 1) (2 * s)
    (by rw [hz0, Matrix.mulVec_zero])
  have hA0 : isoClockScalar hq A * v (w, A) = 0 := congrFun hz_eq A
  exact (mul_eq_zero.mp hA0).resolve_left (hisoL_ne A)

/-! ## Explicit exponential bounds for `B = 2` and general `B ≥ 2` -/

private theorem choose_pow_le_choose_mul (a c m : ℕ) :
    (a.choose c) ^ m ≤ (a * m).choose (c * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (a * m).choose (c * m) * a.choose c ≤ (a * m + a).choose (c * m + c) := by
      rw [Nat.add_choose_eq]
      have hmem : (c * m, c) ∈ Finset.HasAntidiagonal.antidiagonal (c * m + c) :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
      exact Finset.single_le_sum (f := fun p : ℕ × ℕ ↦ (a * m).choose p.1 * a.choose p.2)
        (fun _ _ ↦ Nat.zero_le _) hmem
    calc
      (a.choose c) ^ (m + 1) = (a.choose c) ^ m * a.choose c := pow_succ _ m
      _ ≤ (a * m).choose (c * m) * a.choose c := Nat.mul_le_mul_right _ ih
      _ ≤ (a * m + a).choose (c * m + c) := hstep
      _ = (a * (m + 1)).choose (c * (m + 1)) := by ring_nf

/-- Explicit exponential gap at `B = 2` and `k = 12 * m`:
`7168 ^ m ≤ 2 ^ (8 * m) * (8 * m + 1).choose (2 * m) ≤ operatorSchmidtRank`, surpassing
`2 ^ (12 * m) = 4096 ^ m` by an exponential factor `(7 / 4) ^ m`. -/
theorem operatorSchmidtRank_cutOperator_aeval_pingPongCoreHam_bond_two_ge
    {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (P : Polynomial ℂ)
    (hdeg : P.natDegree ≤ 12 * m) (hlead : P.coeff (12 * m) ≠ 0) :
    7168 ^ m ≤ 2 ^ (8 * m) * (8 * m + 1).choose (2 * m) ∧
      2 ^ (8 * m) * (8 * m + 1).choose (2 * m) ≤
        Matrix.operatorSchmidtRank
          (ManyBody.cutOperator (X := fun _ ↦ Fin q)
            (interval (pingPongCoreLen 2 (12 * m)) 0 (pingPongMidCut 2 (12 * m)))
            (Polynomial.aeval (pingPongCoreHam hq 2 (12 * m)) P)) := by
  have hk : 8 * m + 4 * m = 12 * m := by omega
  refine ⟨?_, ?_⟩
  · have h28 : Nat.choose 8 2 = 28 := by decide
    have hch : 28 ^ m ≤ (8 * m + 1).choose (2 * m) := by
      calc
        28 ^ m = (Nat.choose 8 2) ^ m := by rw [h28]
        _ ≤ (8 * m).choose (2 * m) := choose_pow_le_choose_mul 8 2 m
        _ ≤ (8 * m + 1).choose (2 * m) := Nat.choose_le_choose (2 * m) (Nat.le_succ _)
    calc
      7168 ^ m = (2 ^ 8 * 28) ^ m := by norm_num
      _ = 2 ^ (8 * m) * 28 ^ m := by rw [mul_pow, ← pow_mul]
      _ ≤ 2 ^ (8 * m) * (8 * m + 1).choose (2 * m) := Nat.mul_le_mul_left _ hch
  · rw [← hk] at hdeg hlead ⊢
    exact operatorSchmidtRank_cutOperator_aeval_pingPongCoreHam_ge
      (q := q) (B := 2) (j := 8 * m) (s := m) hq P hdeg hlead

/-- Explicit exponential lower bound for general `B ≥ 2` at `s = m`, `j = 4 * B ^ 2 * m`,
`k = (4 * B ^ 2 + 4) * m`:
`4 ^ m * B ^ k ≤ B ^ j * j.choose (2 * s) ≤ operatorSchmidtRank`. -/
theorem operatorSchmidtRank_cutOperator_aeval_pingPongCoreHam_general_ge
    {q B : ℕ} (hq : 2 ≤ q) (hB : 2 ≤ B) (m : ℕ) (P : Polynomial ℂ)
    (hdeg : P.natDegree ≤ (4 * B ^ 2 + 4) * m)
    (hlead : P.coeff ((4 * B ^ 2 + 4) * m) ≠ 0) :
    4 ^ m * B ^ ((4 * B ^ 2 + 4) * m) ≤
        B ^ (4 * B ^ 2 * m) * (4 * B ^ 2 * m).choose (2 * m) ∧
      B ^ (4 * B ^ 2 * m) * (4 * B ^ 2 * m).choose (2 * m) ≤
        Matrix.operatorSchmidtRank
          (ManyBody.cutOperator (X := fun _ ↦ Fin q)
            (interval (pingPongCoreLen B ((4 * B ^ 2 + 4) * m)) 0
              (pingPongMidCut B ((4 * B ^ 2 + 4) * m)))
            (Polynomial.aeval (pingPongCoreHam hq B ((4 * B ^ 2 + 4) * m)) P)) := by
  have hk : 4 * B ^ 2 * m + 4 * m = (4 * B ^ 2 + 4) * m := by ring
  refine ⟨?_, ?_⟩
  · have hbase : 4 * B ^ 4 ≤ (4 * B ^ 2).choose 2 := by
      rw [Nat.choose_two_right]
      have h1 : 4 * B ^ 2 * (4 * B ^ 2 - 1) / 2 = 2 * B ^ 2 * (4 * B ^ 2 - 1) := by
        have : 4 * B ^ 2 * (4 * B ^ 2 - 1) = 2 * (2 * B ^ 2 * (4 * B ^ 2 - 1)) := by ring
        rw [this, Nat.mul_div_right _ (by omega)]
      rw [h1]
      have h2 : 2 * B ^ 2 ≤ 4 * B ^ 2 - 1 := by
        have hB2 : 4 ≤ B ^ 2 := by nlinarith only [hB]
        omega
      calc
        4 * B ^ 4 = 2 * B ^ 2 * (2 * B ^ 2) := by ring
        _ ≤ 2 * B ^ 2 * (4 * B ^ 2 - 1) := Nat.mul_le_mul_left _ h2
    have hch : (4 * B ^ 4) ^ m ≤ (4 * B ^ 2 * m).choose (2 * m) :=
      (Nat.pow_le_pow_left hbase m).trans (choose_pow_le_choose_mul (4 * B ^ 2) 2 m)
    have hpoweq : 4 ^ m * B ^ ((4 * B ^ 2 + 4) * m) =
        B ^ (4 * B ^ 2 * m) * (4 * B ^ 4) ^ m := by
      rw [← hk, pow_add, mul_pow, ← pow_mul]
      ring
    rw [hpoweq]
    exact Nat.mul_le_mul_left _ hch
  · rw [← hk] at hdeg hlead ⊢
    have hstep := operatorSchmidtRank_cutOperator_aeval_pingPongCoreHam_ge
      (q := q) (B := B) (j := 4 * B ^ 2 * m) (s := m) hq P hdeg hlead
    have hmono : B ^ (4 * B ^ 2 * m) * (4 * B ^ 2 * m).choose (2 * m) ≤
        B ^ (4 * B ^ 2 * m) * (4 * B ^ 2 * m + 1).choose (2 * m) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_choose (2 * m) (Nat.le_succ _))
    exact hmono.trans hstep

end TNLean.MPS.AreaLaw

end
