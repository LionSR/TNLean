/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PingPongCoreLowerBound
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.OperatorMPOFromCutRank
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalIntervalTransport
public import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# Full-chain ALVV16 embedding and exact bond certification for the Ping-Pong MPO

This module provides:
* `operatorSchmidtRank_le_of_submatrix_prod` and `operatorSchmidtRank_sum_smul_le`:
  product-submatrix monotonicity and linear-combination subadditivity of operator Schmidt rank.
* `operatorSchmidtRank_cutOperator_pingPongCoreMPO_eq`: for `B ≥ 2`, `q ≥ 2`, and `k ≥ 1`, the
  midpoint operator Schmidt rank of `pingPongCoreMPO hq B k` is exactly `B`.
* `alvvCounterexampleLen`, `alvvCounterexampleWL`, `alvvCounterexampleWR`,
  `alvvCounterexamplePmid`, `alvvCounterexampleHam`: embedding of the Ping-Pong core into the
  full-chain two-window geometry of ALVV Proposition 5.7.
* `place_placeAlong_aeval` and `alvvCounterexampleHam_eq_place`: polynomial evaluation commutes
  with core placement into the full chain.
* `alvvCounterexample_valid`: every window term `WL r`, `WR r` is a two-local orthogonal
  projection (`Hermitian`, idempotent, `0 ≤ h ≤ 1`), `PL = PR = 0`, and `Pmid` is positive
  semidefinite.

## References

Supporting the `B ≥ 2` exponential refutation of ALVV, arXiv:1602.08828v2, Proposition 5.7
(`prop:Cheby-AGSP-eff`, lines 1311–1333); documented in
`docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`.
-/

@[expose] public section

open ManyBody (interval mem_interval)
open Matrix
open scoped BigOperators ComplexOrder Kronecker Matrix

noncomputable section

namespace TNLean.MPS.AreaLaw

/-! ## Submatrix and linear-combination operator Schmidt rank bounds -/

/-- Restricting a bipartite matrix along product maps `(fL, fR)` on the two subsystems does not
increase operator Schmidt rank. -/
theorem operatorSchmidtRank_le_of_submatrix_prod
    {α β α' β' : Type*} [Fintype α] [Finite β] [Fintype α'] [Finite β']
    (M : Matrix (α × β) (α × β) ℂ) (M' : Matrix (α' × β') (α' × β') ℂ)
    (fL : α' → α) (fR : β' → β)
    (h : ∀ a₁ a₂ b₁ b₂,
      M' (a₁, b₁) (a₂, b₂) = M (fL a₁, fR b₁) (fL a₂, fR b₂)) :
    Matrix.operatorSchmidtRank M' ≤ Matrix.operatorSchmidtRank M := by
  classical
  have := Fintype.ofFinite β
  have := Fintype.ofFinite β'
  obtain ⟨X, Y, hM⟩ := Matrix.hasOperatorSchmidtDecomposition_operatorSchmidtRank M
  refine Matrix.operatorSchmidtRank_le_of_hasOperatorSchmidtDecomposition
    ⟨fun r ↦ (X r).submatrix fL fL, fun r ↦ (Y r).submatrix fR fR, ?_⟩
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [h a₁ a₂ b₁ b₂]
  conv_lhs => rw [hM]
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply]

/-- Any `N`-term complex linear combination of bipartite matrices of operator Schmidt rank at
most `D` has operator Schmidt rank at most `N * D`. -/
theorem operatorSchmidtRank_sum_smul_le
    {α β : Type*} [Fintype α] [Finite β] {N D : ℕ}
    (c : Fin N → ℂ) (X : Fin N → Matrix (α × β) (α × β) ℂ)
    (hX : ∀ r : Fin N, Matrix.operatorSchmidtRank (X r) ≤ D) :
    Matrix.operatorSchmidtRank (∑ r : Fin N, c r • X r) ≤ N * D := by
  classical
  have := Fintype.ofFinite β
  have hdec : ∀ r : Fin N, ∃ (A : Fin D → Matrix α α ℂ) (B : Fin D → Matrix β β ℂ),
      X r = ∑ t : Fin D, A t ⊗ₖ B t := fun r ↦ by
    obtain ⟨A₀, B₀, hM⟩ := Matrix.hasOperatorSchmidtDecomposition_operatorSchmidtRank (X r)
    let R := Matrix.operatorSchmidtRank (X r)
    refine ⟨fun t ↦ if ht : t.val < R then A₀ ⟨t.val, ht⟩ else 0,
      fun t ↦ if ht : t.val < R then B₀ ⟨t.val, ht⟩ else 0, ?_⟩
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have hM' : X r (a₁, b₁) (a₂, b₂) =
        ∑ t : Fin R, A₀ t a₁ a₂ * B₀ t b₁ b₂ := by
      conv_lhs => rw [hM]
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]; rfl
    rw [hM']
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
    have hsplit : (∑ t : Fin D,
        (if ht : t.val < R then A₀ ⟨t.val, ht⟩ else 0) a₁ a₂ *
          (if ht : t.val < R then B₀ ⟨t.val, ht⟩ else 0) b₁ b₂) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin D ↦ t.val < R),
          (if ht : t.val < R then A₀ ⟨t.val, ht⟩ else 0) a₁ a₂ *
            (if ht : t.val < R then B₀ ⟨t.val, ht⟩ else 0) b₁ b₂ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin D ↦ t.val < R)]
      have hz : ∑ t ∈ Finset.univ.filter (fun t : Fin D ↦ ¬t.val < R),
          (if ht : t.val < R then A₀ ⟨t.val, ht⟩ else 0) a₁ a₂ *
            (if ht : t.val < R then B₀ ⟨t.val, ht⟩ else 0) b₁ b₂ = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have hnot : ¬t.val < R := (Finset.mem_filter.mp ht).2
        simp [hnot]
      rw [hz, add_zero]
    rw [hsplit]
    refine Finset.sum_bij (fun t _ ↦ (⟨t.val, lt_of_lt_of_le t.isLt (hX r)⟩ : Fin D))
      ?_ ?_ ?_ ?_
    · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩
    · intro t₁ _ t₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin D → ℕ) h)
    · intro t ht
      exact ⟨⟨t.val, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro t _; simp [t.isLt]
  choose A B hAB using hdec
  let Aall : Fin (N * D) → Matrix α α ℂ := fun p ↦
    c (finProdFinEquiv.symm p).1 • A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  let Ball : Fin (N * D) → Matrix β β ℂ := fun p ↦
    B (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  refine Matrix.operatorSchmidtRank_le_of_hasOperatorSchmidtDecomposition ⟨Aall, Ball, ?_⟩
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
    Aall, Ball]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hAB r]
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Equiv.symm_apply_apply]; ring

/-! ## Exact midpoint rank `B` of the core MPO -/

private theorem prod_const_site_bilin {M q : ℕ} (u v : Fin M → Fin q → ℂ)
    (O : Matrix (Fin q) (Fin q) ℂ) :
    (∑ σ : Fin M → Fin q, ∑ τ : Fin M → Fin q,
      (∏ i : Fin M, u i (σ i)) * singleSiteProductOp (fun _ : Fin M ↦ O) σ τ *
        (∏ i : Fin M, v i (τ i))) =
    ∏ i : Fin M, (u i ⬝ᵥ (O *ᵥ v i)) := by
  unfold singleSiteProductOp
  have h1 (σ τ : Fin M → Fin q) :
      (∏ i : Fin M, u i (σ i)) * (∏ i : Fin M, O (σ i) (τ i)) *
        (∏ i : Fin M, v i (τ i)) =
      ∏ i : Fin M, (u i (σ i) * O (σ i) (τ i) * v i (τ i)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  calc
    ∑ σ : Fin M → Fin q, ∑ τ : Fin M → Fin q,
        ∏ i : Fin M, (u i (σ i) * O (σ i) (τ i) * v i (τ i))
        = ∑ σ : Fin M → Fin q, ∏ i : Fin M, ∑ b : Fin q,
            (u i (σ i) * O (σ i) b * v i b) :=
          Finset.sum_congr rfl fun σ _ ↦
            (Fintype.prod_sum (fun i b ↦ u i (σ i) * O (σ i) b * v i b)).symm
    _ = ∏ i : Fin M, ∑ a : Fin q, ∑ b : Fin q, (u i a * O a b * v i b) :=
          (Fintype.prod_sum (fun i a ↦ ∑ b : Fin q, u i a * O a b * v i b)).symm
    _ = ∏ i : Fin M, (u i ⬝ᵥ (O *ᵥ v i)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private theorem card_le_operatorSchmidtRank_bulkSub {q B k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    B ≤ Matrix.operatorSchmidtRank
      (((5 : ℂ) ^ (2 * wordSiteCount 2 k)) • ∑ b : Fin B,
        singleSiteProductOp (fun _ : Fin (wordSiteCount B k) ↦ wordProdMat hq [b.val]) ⊗ₖ
        singleSiteProductOp (fun _ : Fin (wordSiteCount B k) ↦ wordProdMat hq [b.val])) := by
  classical
  set NL := wordSiteCount 2 k
  set NM := wordSiteCount B k
  let Msub : Matrix ((Fin NM → Fin q) × (Fin NM → Fin q))
      ((Fin NM → Fin q) × (Fin NM → Fin q)) ℂ :=
    ((5 : ℂ) ^ (2 * NL)) • ∑ b : Fin B,
      singleSiteProductOp (fun _ : Fin NM ↦ wordProdMat hq [b.val]) ⊗ₖ
      singleSiteProductOp (fun _ : Fin NM ↦ wordProdMat hq [b.val])
  change B ≤ Matrix.operatorSchmidtRank Msub
  let tM : Fin B → BoundedWord B k := fun b ↦ ⟨⟨1, by omega⟩, fun _ ↦ b⟩
  let uL : Fin B → (Fin NM → Fin q) → ℂ := fun b σ ↦
    ∏ site : Fin NM, wordIsolatorBra hq B k (tM b) site (σ site)
  let vL : Fin B → (Fin NM → Fin q) → ℂ := fun _ τ ↦
    ∏ site : Fin NM, coneInitVec hq (τ site)
  rw [← Fintype.card_fin B]
  refine card_le_operatorSchmidtRank_of_bilinear_injective Msub uL vL uL vL ?_
  have heval (bL bR : Fin B) :
      (∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂,
        uL bL a₁ * uL bR b₁ * Msub (a₁, b₁) (a₂, b₂) * vL bL a₂ * vL bR b₂) =
      if bL = bR then
        (5 : ℂ) ^ (2 * NL) *
          (∏ site : Fin NM, wordIsolatorBra hq B k (tM bL) site ⬝ᵥ
            (wordProdMat hq (boundedWordList (tM bL)) *ᵥ coneInitVec hq)) ^ 2
      else 0 := by
    have hMexp :
        (∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂,
          uL bL a₁ * uL bR b₁ * Msub (a₁, b₁) (a₂, b₂) * vL bL a₂ * vL bR b₂) =
        (5 : ℂ) ^ (2 * NL) * ∑ b : Fin B,
          (∏ site : Fin NM, wordIsolatorBra hq B k (tM bL) site ⬝ᵥ
            (wordProdMat hq [b.val] *ᵥ coneInitVec hq)) *
          (∏ site : Fin NM, wordIsolatorBra hq B k (tM bR) site ⬝ᵥ
            (wordProdMat hq [b.val] *ᵥ coneInitVec hq)) := by
      have hterm (b : Fin B) :
          (∑ a₁, ∑ a₂, uL bL a₁ *
            singleSiteProductOp (fun _ : Fin NM ↦ wordProdMat hq [b.val]) a₁ a₂ *
              vL bL a₂) *
          (∑ b₁, ∑ b₂, uL bR b₁ *
            singleSiteProductOp (fun _ : Fin NM ↦ wordProdMat hq [b.val]) b₁ b₂ *
              vL bR b₂) =
          (∏ site : Fin NM, wordIsolatorBra hq B k (tM bL) site ⬝ᵥ
            (wordProdMat hq [b.val] *ᵥ coneInitVec hq)) *
          (∏ site : Fin NM, wordIsolatorBra hq B k (tM bR) site ⬝ᵥ
            (wordProdMat hq [b.val] *ᵥ coneInitVec hq)) := by
        rw [prod_const_site_bilin, prod_const_site_bilin]
      simp_rw [← hterm]
      symm
      rw [Finset.mul_sum]
      calc
        ∑ b : Fin B, (5 : ℂ) ^ (2 * NL) *
            ((∑ a₁, ∑ a₂, uL bL a₁ *
              singleSiteProductOp (fun _ : Fin NM ↦ wordProdMat hq [b.val]) a₁ a₂ *
                vL bL a₂) *
            (∑ b₁, ∑ b₂, uL bR b₁ *
              singleSiteProductOp (fun _ : Fin NM ↦ wordProdMat hq [b.val]) b₁ b₂ *
                vL bR b₂))
            = ∑ b : Fin B, ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂,
                uL bL a₁ * uL bR b₁ *
                  ((5 : ℂ) ^ (2 * NL) *
                    (singleSiteProductOp (fun _ : Fin NM ↦ wordProdMat hq [b.val]) a₁ a₂ *
                     singleSiteProductOp (fun _ : Fin NM ↦ wordProdMat hq [b.val]) b₁ b₂)) *
                  vL bL a₂ * vL bR b₂ := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
                Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ by ring
        _ = ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, ∑ b : Fin B,
                uL bL a₁ * uL bR b₁ *
                  ((5 : ℂ) ^ (2 * NL) *
                    (singleSiteProductOp (fun _ : Fin NM ↦ wordProdMat hq [b.val]) a₁ a₂ *
                     singleSiteProductOp (fun _ : Fin NM ↦ wordProdMat hq [b.val]) b₁ b₂)) *
                  vL bL a₂ * vL bR b₂ := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_comm
        _ = ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂,
              uL bL a₁ * uL bR b₁ * Msub (a₁, b₁) (a₂, b₂) *
                vL bL a₂ * vL bR b₂ := by
              refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
                Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
              simp only [Msub, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
                Matrix.kroneckerMap_apply, Finset.mul_sum, Finset.sum_mul]
    rw [hMexp]
    have hbw (b : Fin B) : [b.val] = boundedWordList (tM b) := by simp [tM, boundedWordList]
    simp_rw [hbw]
    rw [Finset.sum_eq_single bL]
    · by_cases hbb : bL = bR
      · subst hbb; rw [ite_eq_left rfl]; ring
      · rw [ite_eq_right hbb]
        have hne : tM bL ≠ tM bR := fun h ↦
          hbb (congrFun (eq_of_heq (Sigma.mk.inj_iff.mp h).2) ⟨0, Nat.zero_lt_one⟩)
        rw [wordIsolator_prod_eq_zero_of_ne hq hne]; ring
    · intro b _ hb
      have hne : tM b ≠ tM bL := fun h ↦
        hb (congrFun (eq_of_heq (Sigma.mk.inj_iff.mp h).2) ⟨0, Nat.zero_lt_one⟩)
      rw [wordIsolator_prod_eq_zero_of_ne hq hne]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  intro x y hxy
  funext b
  have hrow := congrFun hxy b
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hrow
  simp_rw [heval] at hrow
  rw [Finset.sum_eq_single b, Finset.sum_eq_single b] at hrow
  · simp only [↓reduceIte] at hrow
    have hnz : (5 : ℂ) ^ (2 * NL) *
        (∏ site : Fin NM, wordIsolatorBra hq B k (tM b) site ⬝ᵥ
          (wordProdMat hq (boundedWordList (tM b)) *ᵥ coneInitVec hq)) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num))
        (pow_ne_zero 2 (wordIsolator_prod_ne_zero_self hq (tM b)))
    exact mul_left_cancel₀ hnz hrow
  · intro b' _ hb'; simp [Ne.symm hb']
  · intro h; exact absurd (Finset.mem_univ b) h
  · intro b' _ hb'; simp [Ne.symm hb']
  · intro h; exact absurd (Finset.mem_univ b) h

private theorem ofFn_eq_singleton {α : Type*} {n : ℕ} (hn : n = 1) (g : Fin n → α) :
    List.ofFn g = [g ⟨0, by omega⟩] := by
  subst hn; simp

/-- A one-letter word operator of the core chain, evaluated on configurations that vanish outside
the two middle registers. -/
private theorem singleSiteProductOp_pingPongWordSiteMat_singleton {q B k : ℕ} (hq : 2 ≤ q)
    {σ₁ σ₂ : Fin (pingPongCoreLen B k) → Fin q} {a₁ a₂ b₁ b₂ : Fin (wordSiteCount B k) → Fin q}
    (hσ₁ : ∀ v, σ₁ v =
      if hv1 : 1 + wordSiteCount 2 k ≤ v.val ∧ v.val < 1 + wordSiteCount 2 k + wordSiteCount B k
      then a₁ ⟨v.val - (1 + wordSiteCount 2 k), by omega⟩
      else if hv2 : 1 + wordSiteCount 2 k + wordSiteCount B k ≤ v.val ∧
          v.val < 1 + wordSiteCount 2 k + 2 * wordSiteCount B k
      then b₁ ⟨v.val - (1 + wordSiteCount 2 k + wordSiteCount B k), by omega⟩
      else ⟨0, by omega⟩)
    (hσ₂ : ∀ v, σ₂ v =
      if hv1 : 1 + wordSiteCount 2 k ≤ v.val ∧ v.val < 1 + wordSiteCount 2 k + wordSiteCount B k
      then a₂ ⟨v.val - (1 + wordSiteCount 2 k), by omega⟩
      else if hv2 : 1 + wordSiteCount 2 k + wordSiteCount B k ≤ v.val ∧
          v.val < 1 + wordSiteCount 2 k + 2 * wordSiteCount B k
      then b₂ ⟨v.val - (1 + wordSiteCount 2 k + wordSiteCount B k), by omega⟩
      else ⟨0, by omega⟩)
    (hcnt : ([0] : List (Fin 3)).count 0 = 1)
    (α : Fin (([0] : List (Fin 3)).count 0) → Fin 2)
    (w : Fin (([0] : List (Fin 3)).count 0) → Fin B)
    (β : Fin (([0] : List (Fin 3)).count 0) → Fin 2) :
    singleSiteProductOp (pingPongWordSiteMat hq B k [0] α w β) σ₁ σ₂ =
      (if α ⟨0, by omega⟩ = 0 ∧ β ⟨0, by omega⟩ = 0 then
        (5 : ℂ) ^ (2 * wordSiteCount 2 k) *
          singleSiteProductOp
            (fun _ : Fin (wordSiteCount B k) ↦ wordProdMat hq [(w ⟨0, by omega⟩).val]) a₁ a₂ *
          singleSiteProductOp
            (fun _ : Fin (wordSiteCount B k) ↦ wordProdMat hq [(w ⟨0, by omega⟩).val]) b₁ b₂
      else 0) := by
  let NL := wordSiteCount 2 k
  let NM := wordSiteCount B k
  have hNL : wordSiteCount 2 k = NL := rfl
  have hNM : wordSiteCount B k = NM := rfl
  change _ = if α ⟨0, by omega⟩ = 0 ∧ β ⟨0, by omega⟩ = 0 then
    (5 : ℂ) ^ (2 * NL) *
      singleSiteProductOp (fun _ : Fin NM ↦ wordProdMat hq [(w ⟨0, by omega⟩).val]) a₁ a₂ *
      singleSiteProductOp (fun _ : Fin NM ↦ wordProdMat hq [(w ⟨0, by omega⟩).val]) b₁ b₂
    else 0
  let N := pingPongCoreLen B k
  have hlist {m : ℕ} (u : Fin (([0] : List (Fin 3)).count 0) → Fin m) :
      List.ofFn (fun i ↦ (u i).val) = [(u ⟨0, by omega⟩).val] := ofFn_eq_singleton hcnt _
  have hpin0 (u : Fin (([0] : List (Fin 3)).count 0) → Fin 2)
      (μ : Fin (([0] : List (Fin 3)).count 0 + 1) → ℕ) (hμ : μ = fun _ ↦ 0) :
      pinGapProduct hq u μ ⟨0, by omega⟩ ⟨0, by omega⟩ =
        if u ⟨0, by omega⟩ = 0 then 1 else 0 := by
    rw [hμ]
    have h1 : pinGapProduct hq u (fun _ ↦ 0) = pinProj hq (u ⟨0, by omega⟩) := by
      unfold pinGapProduct
      simp only [pow_zero, one_mul, mul_one]
      rw [ofFn_eq_singleton hcnt, List.prod_singleton]
    rw [h1]
    generalize hu0 : u ⟨0, by omega⟩ = a
    fin_cases a <;> simp [pinProj]
  have hgapL : pinGapProduct hq α (gapLeftCount [0]) ⟨0, by omega⟩ ⟨0, by omega⟩ =
      if α ⟨0, by omega⟩ = 0 then 1 else 0 :=
    hpin0 α (gapLeftCount [0]) (funext fun u ↦ by fin_cases u <;> decide)
  have hgapR : pinGapProduct hq β (gapRightCount [0]) ⟨0, by omega⟩ ⟨0, by omega⟩ =
      if β ⟨0, by omega⟩ = 0 then 1 else 0 :=
    hpin0 β (gapRightCount [0]) (funext fun u ↦ by fin_cases u <;> decide)
  have h5 : wordProdMat hq [0] ⟨0, by omega⟩ ⟨0, by omega⟩ = 5 := by
    simp only [wordProdMat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [coneMat_apply_zero_zero hq 0]
    norm_num
  unfold singleSiteProductOp
  let f (v : Fin N) : ℂ := pingPongWordSiteMat hq B k [0] α w β v (σ₁ v) (σ₂ v)
  change ∏ v : Fin N, f v = _
  have hN : N = 2 * NL + 2 * NM + 2 := rfl
  have hpart {a' b' c' : ℕ} (hab : a' ≤ b') (hbc : b' ≤ c') :
      (∏ i ∈ interval N a' c', f i) =
        (∏ i ∈ interval N a' b', f i) * (∏ i ∈ interval N b' c', f i) := by
    have hun : interval N a' c' = interval N a' b' ∪ interval N b' c' := by
      ext v; simp only [mem_interval, Finset.mem_union]; omega
    rw [hun, Finset.prod_union (ManyBody.disjoint_interval_interval a' b' c')]
  have huniv : (Finset.univ : Finset (Fin N)) = interval N 0 N := by
    ext v; simp [mem_interval, v.isLt]
  rw [huniv, hpart (show 0 ≤ 1 + 2 * NL + 2 * NM by omega) (by omega),
    hpart (show 0 ≤ 1 + NL + 2 * NM by omega) (by omega),
    hpart (show 0 ≤ 1 + NL + NM by omega) (by omega),
    hpart (show 0 ≤ 1 + NL by omega) (by omega),
    hpart (show 0 ≤ 1 by omega) (by omega)]
  have h0 : ∏ i ∈ interval N 0 1, f i = if α ⟨0, by omega⟩ = 0 then 1 else 0 := by
    have hI : interval N 0 1 = {⟨0, by omega⟩} := by
      ext v; simp only [mem_interval, Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hI, Finset.prod_singleton]
    dsimp only [f]; rw [hσ₁, hσ₂]
    simp [pingPongWordSiteMat, hgapL]
  have h5_end : ∏ i ∈ interval N (1 + 2 * NL + 2 * NM) N, f i =
      if β ⟨0, by omega⟩ = 0 then 1 else 0 := by
    have hI : interval N (1 + 2 * NL + 2 * NM) N = {⟨1 + 2 * NL + 2 * NM, by omega⟩} := by
      ext v; simp only [mem_interval, Finset.mem_singleton, Fin.ext_iff]
      have := v.isLt; omega
    rw [hI, Finset.prod_singleton]
    dsimp only [f]; rw [hσ₁, hσ₂]
    have hne0 : 1 + 2 * NL + 2 * NM ≠ 0 := by omega
    have h1 : ¬1 + 2 * NL + 2 * NM < 1 + NL := by omega
    have h2 : ¬1 + 2 * NL + 2 * NM < 1 + NL + 2 * NM := by omega
    have h3 : ¬1 + 2 * NL + 2 * NM < 1 + 2 * NL + 2 * NM := by omega
    have hnot1 :
        ¬(1 + NL ≤ 1 + 2 * NL + 2 * NM ∧ 1 + 2 * NL + 2 * NM < 1 + NL + NM) := by omega
    have hnot2 :
        ¬(1 + NL + NM ≤ 1 + 2 * NL + 2 * NM ∧
          1 + 2 * NL + 2 * NM < 1 + NL + 2 * NM) := by omega
    dsimp only [pingPongWordSiteMat]
    simp only [hNL, hNM, ite_eq_right hne0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
      dite_eq_right hnot1, dite_eq_right hnot2, hgapR]
  by_cases hαβ : α ⟨0, by omega⟩ = 0 ∧ β ⟨0, by omega⟩ = 0
  · rw [ite_eq_left hαβ, h0, h5_end, ite_eq_left hαβ.1, ite_eq_left hαβ.2]
    have hLprod : ∏ i ∈ interval N 1 (1 + NL), f i = (5 : ℂ) ^ NL := by
      rw [prod_interval_eq_prod_fin 1 (by omega) f]
      calc
        ∏ site : Fin NL, f ⟨1 + site.val, by omega⟩
            = ∏ _site : Fin NL, (5 : ℂ) := by
              refine Finset.prod_congr rfl fun site _ ↦ ?_
              dsimp only [f]; rw [hσ₁, hσ₂]
              have hne0 : 1 + site.val ≠ 0 := by omega
              have hlt : 1 + site.val < 1 + NL := by omega
              have hnot1 :
                  ¬(1 + NL ≤ 1 + site.val ∧ 1 + site.val < 1 + NL + NM) := by omega
              have hnot2 :
                  ¬(1 + NL + NM ≤ 1 + site.val ∧
                    1 + site.val < 1 + NL + 2 * NM) := by omega
              dsimp only [pingPongWordSiteMat]
              simp only [hNL, hNM, ite_eq_right hne0, ite_eq_left hlt, dite_eq_right hnot1,
                dite_eq_right hnot2, hlist, hαβ.1, Fin.val_zero, h5]
        _ = (5 : ℂ) ^ NL := by simp
    have hRprod : ∏ i ∈ interval N (1 + NL + 2 * NM) (1 + 2 * NL + 2 * NM), f i =
        (5 : ℂ) ^ NL := by
      rw [show 1 + 2 * NL + 2 * NM = 1 + NL + 2 * NM + NL by omega,
        prod_interval_eq_prod_fin (1 + NL + 2 * NM) (by omega) f]
      calc
        ∏ site : Fin NL, f ⟨1 + NL + 2 * NM + site.val, by omega⟩
            = ∏ _site : Fin NL, (5 : ℂ) := by
              refine Finset.prod_congr rfl fun site _ ↦ ?_
              dsimp only [f]; rw [hσ₁, hσ₂]
              have hne0 : 1 + NL + 2 * NM + site.val ≠ 0 := by omega
              have h1 : ¬1 + NL + 2 * NM + site.val < 1 + NL := by omega
              have h2 : ¬1 + NL + 2 * NM + site.val < 1 + NL + 2 * NM := by omega
              have h3 : 1 + NL + 2 * NM + site.val < 1 + 2 * NL + 2 * NM := by omega
              have hnot1 :
                  ¬(1 + NL ≤ 1 + NL + 2 * NM + site.val ∧
                    1 + NL + 2 * NM + site.val < 1 + NL + NM) := by omega
              have hnot2 :
                  ¬(1 + NL + NM ≤ 1 + NL + 2 * NM + site.val ∧
                    1 + NL + 2 * NM + site.val < 1 + NL + 2 * NM) := by omega
              dsimp only [pingPongWordSiteMat]
              simp only [hNL, hNM, ite_eq_right hne0, ite_eq_right h1, ite_eq_right h2,
                ite_eq_left h3, dite_eq_right hnot1, dite_eq_right hnot2, hlist, hαβ.2,
                Fin.val_zero, h5]
        _ = (5 : ℂ) ^ NL := by simp
    have hM1 : ∏ i ∈ interval N (1 + NL) (1 + NL + NM), f i =
        ∏ site : Fin NM, wordProdMat hq [(w ⟨0, by omega⟩).val]
          (a₁ site) (a₂ site) := by
      rw [prod_interval_eq_prod_fin (1 + NL) (by omega) f]
      refine Finset.prod_congr rfl fun site _ ↦ ?_
      dsimp only [f]; rw [hσ₁, hσ₂]
      have hne0 : 1 + NL + site.val ≠ 0 := by omega
      have h1 : ¬1 + NL + site.val < 1 + NL := by omega
      have h2 : 1 + NL + site.val < 1 + NL + 2 * NM := by omega
      have hb : 1 + NL ≤ 1 + NL + site.val ∧ 1 + NL + site.val < 1 + NL + NM := by omega
      dsimp only [pingPongWordSiteMat]
      simp only [hNL, hNM, ite_eq_right hne0, ite_eq_right h1, ite_eq_left h2,
        dite_eq_left hb, hlist]
      have hidx : (⟨1 + NL + site.val - (1 + NL), by omega⟩ : Fin NM) = site :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
    have hM2 : ∏ i ∈ interval N (1 + NL + NM) (1 + NL + 2 * NM), f i =
        ∏ site : Fin NM, wordProdMat hq [(w ⟨0, by omega⟩).val]
          (b₁ site) (b₂ site) := by
      rw [show 1 + NL + 2 * NM = 1 + NL + NM + NM by omega,
        prod_interval_eq_prod_fin (1 + NL + NM) (by omega) f]
      refine Finset.prod_congr rfl fun site _ ↦ ?_
      dsimp only [f]; rw [hσ₁, hσ₂]
      have hne0 : 1 + NL + NM + site.val ≠ 0 := by omega
      have h1 : ¬1 + NL + NM + site.val < 1 + NL := by omega
      have h2 : 1 + NL + NM + site.val < 1 + NL + 2 * NM := by omega
      have hnot1 :
          ¬(1 + NL ≤ 1 + NL + NM + site.val ∧
            1 + NL + NM + site.val < 1 + NL + NM) := by omega
      have hb :
          1 + NL + NM ≤ 1 + NL + NM + site.val ∧
            1 + NL + NM + site.val < 1 + NL + 2 * NM := by omega
      dsimp only [pingPongWordSiteMat]
      simp only [hNL, hNM, ite_eq_right hne0, ite_eq_right h1, ite_eq_left h2,
        dite_eq_right hnot1, dite_eq_left hb, hlist]
      have hidx : (⟨1 + NL + NM + site.val - (1 + NL + NM), by omega⟩ : Fin NM) = site :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
    rw [hLprod, hRprod, hM1, hM2]
    have h5pow : (5 : ℂ) ^ NL * (5 : ℂ) ^ NL = (5 : ℂ) ^ (2 * NL) := by
      rw [← pow_add, two_mul]
    linear_combination
      (∏ site : Fin NM, wordProdMat hq [(w ⟨0, by omega⟩).val] (a₁ site) (a₂ site)) *
      (∏ site : Fin NM, wordProdMat hq [(w ⟨0, by omega⟩).val]
        (b₁ site) (b₂ site)) * h5pow
  · rw [ite_eq_right hαβ, h0, h5_end]
    by_cases hα : α ⟨0, by omega⟩ = 0
    · have hβ : β ⟨0, by omega⟩ ≠ 0 := fun h ↦ hαβ ⟨hα, h⟩
      simp [hβ]
    · simp [hα]

/-- For `B ≥ 2`, `q ≥ 2`, and `k ≥ 1`, the midpoint operator Schmidt rank of
`pingPongCoreMPO hq B k` is exactly `B`. Combined with `pingPongCoreMPO_isOpenMPS`, this
certifies exact open-boundary MPO bond dimension `B`. -/
theorem operatorSchmidtRank_cutOperator_pingPongCoreMPO_eq
    {q B k : ℕ} (hq : 2 ≤ q) (hB : 2 ≤ B) (hk : 1 ≤ k) :
    Matrix.operatorSchmidtRank
        (ManyBody.cutOperator (X := fun _ ↦ Fin q)
          (interval (pingPongCoreLen B k) 0 (pingPongMidCut B k))
          (pingPongCoreMPO hq B k)) = B := by
  classical
  have hle : Matrix.operatorSchmidtRank
      (ManyBody.cutOperator (X := fun _ ↦ Fin q)
        (interval (pingPongCoreLen B k) 0 (pingPongMidCut B k))
        (pingPongCoreMPO hq B k)) ≤ B := by
    have hiff := (MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le
      (pingPongCoreMPO hq B k)).mp (pingPongCoreMPO_isOpenMPS hq hB k)
    exact hiff (pingPongMidCut B k) (by dsimp [pingPongMidCut]; omega)
      (by dsimp [pingPongMidCut, pingPongCoreLen]; omega)
  refine le_antisymm hle ?_
  let N := pingPongCoreLen B k
  let c := pingPongMidCut B k
  set NL := wordSiteCount 2 k
  set NM := wordSiteCount B k
  have hNL : wordSiteCount 2 k = NL := rfl
  have hNM : wordSiteCount B k = NM := rfl
  let S := interval N 0 c
  let Msub : Matrix ((Fin NM → Fin q) × (Fin NM → Fin q))
      ((Fin NM → Fin q) × (Fin NM → Fin q)) ℂ :=
    ((5 : ℂ) ^ (2 * NL)) • ∑ b : Fin B,
      singleSiteProductOp (fun _ : Fin NM ↦ wordProdMat hq [b.val]) ⊗ₖ
      singleSiteProductOp (fun _ : Fin NM ↦ wordProdMat hq [b.val])
  refine le_trans (card_le_operatorSchmidtRank_bulkSub hq hk) ?_
  let fL : (Fin NM → Fin q) → (S → Fin q) := fun a v ↦
    if hv : 1 + NL ≤ v.val.val then
      a ⟨v.val.val - (1 + NL), by
        have := (mem_interval.mp v.property).2; dsimp [c, pingPongMidCut] at this; omega⟩
    else ⟨0, by omega⟩
  let fR : (Fin NM → Fin q) → ({v : Fin N // v ∉ S} → Fin q) := fun b v ↦
    if hv : v.val.val < 1 + NL + 2 * NM then
      b ⟨v.val.val - (1 + NL + NM), by
        have hge : c ≤ v.val.val := by have := mt mem_interval.mpr v.property; omega
        dsimp [c, pingPongMidCut] at hge; omega⟩
    else ⟨0, by omega⟩
  refine operatorSchmidtRank_le_of_submatrix_prod _ Msub fL fR fun a₁ a₂ b₁ b₂ ↦ ?_
  have hmpo_eq : pingPongCoreMPO hq B k =
      (([0] : List (Fin 3)).map (pingPongCoreTerm hq B k)).prod := by
    simp [pingPongCoreTerm]
  dsimp only [ManyBody.cutOperator, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hmpo_eq, prod_pingPongCoreTerm_eq_sum]
  simp only [Matrix.sum_apply, Msub, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply]
  let σ₁ := (ManyBody.cutEquiv (fun _ : Fin N ↦ Fin q) S).symm (fL a₁, fR b₁)
  let σ₂ := (ManyBody.cutEquiv (fun _ : Fin N ↦ Fin q) S).symm (fL a₂, fR b₂)
  change _ = ∑ α, ∑ w, ∑ β,
    singleSiteProductOp (pingPongWordSiteMat hq B k [0] α w β) σ₁ σ₂
  have hcnt : ([0] : List (Fin 3)).count 0 = 1 := by decide
  have hσ_val (a b : Fin NM → Fin q) (v : Fin N) :
      (ManyBody.cutEquiv (fun _ : Fin N ↦ Fin q) S).symm (fL a, fR b) v =
        if hv1 : 1 + NL ≤ v.val ∧ v.val < 1 + NL + NM then
          a ⟨v.val - (1 + NL), by omega⟩
        else if hv2 : 1 + NL + NM ≤ v.val ∧ v.val < 1 + NL + 2 * NM then
          b ⟨v.val - (1 + NL + NM), by omega⟩
        else ⟨0, by omega⟩ := by
    by_cases hv : v ∈ S
    · have hlt := (mem_interval.mp hv).2; dsimp [c, pingPongMidCut] at hlt
      simp only [ManyBody.cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
        dite_eq_left hv, fL]
      by_cases h1 : 1 + NL ≤ v.val
      · rw [dite_eq_left h1, dite_eq_left ⟨h1, hlt⟩]
      · rw [dite_eq_right h1, dite_eq_right (fun h ↦ h1 h.1),
          dite_eq_right (fun h ↦ by omega)]
    · have hge : 1 + NL + NM ≤ v.val := by
        have := mt mem_interval.mpr hv; dsimp [c, pingPongMidCut] at this; omega
      simp only [ManyBody.cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
        dite_eq_right hv, fR]
      have hnot1 : ¬(1 + NL ≤ v.val ∧ v.val < 1 + NL + NM) := by omega
      rw [dite_eq_right hnot1]
      by_cases h2 : v.val < 1 + NL + 2 * NM
      · rw [dite_eq_left h2, dite_eq_left ⟨hge, h2⟩]
      · rw [dite_eq_right h2, dite_eq_right (fun h ↦ h2 h.2)]
  have hterm (α : Fin (([0] : List (Fin 3)).count 0) → Fin 2)
      (w : Fin (([0] : List (Fin 3)).count 0) → Fin B)
      (β : Fin (([0] : List (Fin 3)).count 0) → Fin 2) :
      singleSiteProductOp (pingPongWordSiteMat hq B k [0] α w β) σ₁ σ₂ =
        (if α ⟨0, by omega⟩ = 0 ∧ β ⟨0, by omega⟩ = 0 then
          (5 : ℂ) ^ (2 * NL) *
            singleSiteProductOp
              (fun _ : Fin NM ↦ wordProdMat hq [(w ⟨0, by omega⟩).val]) a₁ a₂ *
            singleSiteProductOp
              (fun _ : Fin NM ↦ wordProdMat hq [(w ⟨0, by omega⟩).val]) b₁ b₂
        else 0) :=
    singleSiteProductOp_pingPongWordSiteMat_singleton hq (hσ_val a₁ b₁) (hσ_val a₂ b₂) hcnt α w β
  simp_rw [hterm]
  let α₀ : Fin (([0] : List (Fin 3)).count 0) → Fin 2 := fun _ ↦ 0
  rw [Finset.sum_eq_single α₀]
  · symm
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun (w : Fin (([0] : List (Fin 3)).count 0) → Fin B) _ ↦
      w ⟨0, by omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro w₁ _ w₂ _ h
      funext i; have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega); rw [hi, h]
    · intro b _; exact ⟨fun _ ↦ b, Finset.mem_univ _, rfl⟩
    · intro w _
      rw [Finset.sum_eq_single α₀]
      · simp only [α₀, ↓reduceIte, and_self]; ring
      · intro β _ hβ
        have hne : β ⟨0, by omega⟩ ≠ 0 := fun h ↦ hβ <| funext fun i ↦ by
          have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega); rw [hi, h]
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  · intro α _ hα
    refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
    have hne : α ⟨0, by omega⟩ ≠ 0 := fun h ↦ hα <| funext fun i ↦ by
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega); rw [hi, h]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Full-chain ALVV16 Ping-Pong Hamiltonian instance -/

/-- Total chain length `L = 4 * ell + pingPongCoreLen B k` for the ALVV16 counterexample
geometry with `a = 0`, `b = 2 * ell + pingPongCoreLen B k - 1`, and `K = [2 * ell, b + 1)`. -/
def alvvCounterexampleLen (B k ell : ℕ) : ℕ :=
  4 * ell + pingPongCoreLen B k

/-- Left-window two-local orthogonal projections: `WL (2 * ell - 1)` is `pinWindowOp` at the
left core endpoint `2 * ell` (supported on `[2 * ell - 1, 2 * ell + 1)`), and all other left
window terms are `0`. -/
def alvvCounterexampleWL {q : ℕ} (hq : 2 ≤ q) (B k ell : ℕ) :
    Fin (2 * ell) →
      Matrix (Fin (alvvCounterexampleLen B k ell) → Fin q)
        (Fin (alvvCounterexampleLen B k ell) → Fin q) ℂ :=
  fun r ↦
    if r.val = 2 * ell - 1 then
      ManyBody.placeAt (X := fun _ : Fin (alvvCounterexampleLen B k ell) ↦ Fin q)
        ⟨2 * ell, by dsimp [alvvCounterexampleLen, pingPongCoreLen]; omega⟩
        (pinWindowOp hq)
    else 0

/-- Right-window two-local orthogonal projections: `WR 0` is `pinWindowOp` at the right core
endpoint `b = 2 * ell + pingPongCoreLen B k - 1` (supported on `[b, b + 2)`), and all other
right window terms are `0`. -/
def alvvCounterexampleWR {q : ℕ} (hq : 2 ≤ q) (B k ell : ℕ) :
    Fin (2 * ell) →
      Matrix (Fin (alvvCounterexampleLen B k ell) → Fin q)
        (Fin (alvvCounterexampleLen B k ell) → Fin q) ℂ :=
  fun r ↦
    if r.val = 0 then
      ManyBody.placeAt (X := fun _ : Fin (alvvCounterexampleLen B k ell) ↦ Fin q)
        ⟨2 * ell + pingPongCoreLen B k - 1, by
          dsimp [alvvCounterexampleLen, pingPongCoreLen]; omega⟩
        (pinWindowOp hq)
    else 0

/-- Placed middle core operator `Pmid` on `K = [2 * ell, 2 * ell + pingPongCoreLen B k)`. -/
def alvvCounterexamplePmid {q : ℕ} (hq : 2 ≤ q) (B k ell : ℕ) :
    Matrix (Fin (alvvCounterexampleLen B k ell) → Fin q)
      (Fin (alvvCounterexampleLen B k ell) → Fin q) ℂ :=
  let L := alvvCounterexampleLen B k ell
  let b := 2 * ell + pingPongCoreLen B k - 1
  let Ksites := interval L (0 + 2 * ell) (b + 1)
  let eK := intervalShiftOrderIso (L := L) (a := 0 + 2 * ell) (b := b + 1)
    (by dsimp [b, pingPongCoreLen]; omega)
    (by dsimp [L, b, alvvCounterexampleLen, pingPongCoreLen]; omega)
  let Mcore : Matrix (Fin ((b + 1) - (0 + 2 * ell)) → Fin q)
      (Fin ((b + 1) - (0 + 2 * ell)) → Fin q) ℂ :=
    (pingPongCoreMPO hq B k).submatrix
      (fun σ i ↦ σ (Fin.cast (by dsimp [b, pingPongCoreLen]; omega) i))
      (fun σ i ↦ σ (Fin.cast (by dsimp [b, pingPongCoreLen]; omega) i))
  ManyBody.place (X := fun _ ↦ Fin q) Ksites
    (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding Mcore)

/-- Full-chain ALVV16 Hamiltonian `H = ∑ a, Sum.elim (Sum.elim WL WR) ![0, Pmid, 0] a`. -/
def alvvCounterexampleHam {q : ℕ} (hq : 2 ≤ q) (B k ell : ℕ) :
    Matrix (Fin (alvvCounterexampleLen B k ell) → Fin q)
      (Fin (alvvCounterexampleLen B k ell) → Fin q) ℂ :=
  ∑ a : (Fin (2 * ell) ⊕ Fin (2 * ell)) ⊕ Fin 3,
    Sum.elim (Sum.elim (alvvCounterexampleWL hq B k ell) (alvvCounterexampleWR hq B k ell))
      ![0, alvvCounterexamplePmid hq B k ell, 0] a

/-- Polynomial evaluation commutes with placing an operator on a chain interval `Ksites`. -/
theorem place_placeAlong_aeval {L N q : ℕ} {Ksites : Finset (Fin L)}
    (eK : Fin N ≃o Ksites) (X : Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ)
    (P : Polynomial ℂ) :
    Polynomial.aeval
        (ManyBody.place (X := fun _ ↦ Fin q) Ksites
          (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding X)) P =
      ManyBody.place (X := fun _ ↦ Fin q) Ksites
        (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding
          (Polynomial.aeval X P)) := by
  classical
  have hpow (n : ℕ) :
      (ManyBody.place (X := fun _ ↦ Fin q) Ksites
        (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding X)) ^ n =
      ManyBody.place (X := fun _ ↦ Fin q) Ksites
        (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding (X ^ n)) := by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, ManyBody.placeAlong_one, ManyBody.place_one]
    | succ n ih =>
      rw [pow_succ, pow_succ, ih, ← ManyBody.place_mul, ← ManyBody.placeAlong_mul]
  have hsum (s : Finset ℕ) (f : ℕ → Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ) :
      ManyBody.place (X := fun _ ↦ Fin q) Ksites
        (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding (∑ x ∈ s, f x)) =
      ∑ x ∈ s, ManyBody.place (X := fun _ ↦ Fin q) Ksites
        (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding (f x)) := by
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding
          (0 : Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ) = 0 := by
        ext σ τ; simp [ManyBody.placeAlong_apply]
      rw [h0, ManyBody.place_zero]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ManyBody.placeAlong_add, ManyBody.place_add, ih]
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, hsum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hpow, ManyBody.placeAlong_smul, ManyBody.place_smul]

/-- The full-chain Hamiltonian `alvvCounterexampleHam` is the placement of `pingPongCoreHam`
on `K = [2 * ell, 2 * ell + pingPongCoreLen B k)`. -/
theorem alvvCounterexampleHam_eq_place {q : ℕ} (hq : 2 ≤ q) (B k ell : ℕ)
    (hell : 1 ≤ ell) :
    let L := alvvCounterexampleLen B k ell
    let Ksites := interval L (2 * ell) (2 * ell + pingPongCoreLen B k)
    let eK := intervalShiftOrderIso (L := L) (a := 2 * ell) (b := 2 * ell + pingPongCoreLen B k)
      (by omega) (by dsimp [L, alvvCounterexampleLen]; omega)
    let eK' : Fin (pingPongCoreLen B k) ≃o Ksites :=
      (Fin.castOrderIso (by omega)).trans eK
    alvvCounterexampleHam hq B k ell =
      ManyBody.place (X := fun _ ↦ Fin q) Ksites
        (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK'.toEquiv.toEmbedding
          (pingPongCoreHam hq B k)) := by
  intro L Ksites eK eK'
  have hWL : ∑ r : Fin (2 * ell), alvvCounterexampleWL hq B k ell r =
      ManyBody.placeAt (X := fun _ : Fin L ↦ Fin q)
        ⟨2 * ell, by dsimp [L, alvvCounterexampleLen, pingPongCoreLen]; omega⟩
        (pinWindowOp hq) := by
    rw [Finset.sum_eq_single ⟨2 * ell - 1, by omega⟩]
    · simp [alvvCounterexampleWL]
    · intro r _ hr
      have hne : r.val ≠ 2 * ell - 1 := fun h ↦ hr (Fin.ext h)
      simp [alvvCounterexampleWL, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hWR : ∑ r : Fin (2 * ell), alvvCounterexampleWR hq B k ell r =
      ManyBody.placeAt (X := fun _ : Fin L ↦ Fin q)
        ⟨2 * ell + pingPongCoreLen B k - 1,
          by dsimp [L, alvvCounterexampleLen, pingPongCoreLen]; omega⟩
        (pinWindowOp hq) := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [alvvCounterexampleWR]
    · intro r _ hr
      have hne : r.val ≠ 0 := fun h ↦ hr (Fin.ext h)
      simp [alvvCounterexampleWR, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum : alvvCounterexampleHam hq B k ell =
      alvvCounterexamplePmid hq B k ell +
        (∑ r : Fin (2 * ell), alvvCounterexampleWL hq B k ell r) +
        (∑ r : Fin (2 * ell), alvvCounterexampleWR hq B k ell r) := by
    unfold alvvCounterexampleHam
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_add, add_zero]
    abel
  rw [hsum, hWL, hWR, pingPongCoreHam, ManyBody.placeAlong_add, ManyBody.placeAlong_add,
    ManyBody.place_add, ManyBody.place_add]
  have hPmid : alvvCounterexamplePmid hq B k ell =
      ManyBody.place (X := fun _ ↦ Fin q) Ksites
        (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK'.toEquiv.toEmbedding
          (pingPongCoreMPO hq B k)) := by
    ext σ τ
    simp only [alvvCounterexamplePmid, ManyBody.place_apply, ManyBody.placeAlong_apply]
    have hKeq : interval L (0 + 2 * ell) (2 * ell + pingPongCoreLen B k - 1 + 1) = Ksites := by
      have h1 : 0 + 2 * ell = 2 * ell := by omega
      have h2 : 2 * ell + pingPongCoreLen B k - 1 + 1 = 2 * ell + pingPongCoreLen B k := by
        dsimp [pingPongCoreLen]; omega
      rw [h1, h2]
    have hmem_iff : (∀ v ∉ interval L (0 + 2 * ell) (2 * ell + pingPongCoreLen B k - 1 + 1),
        σ v = τ v) ↔ (∀ v ∉ Ksites, σ v = τ v) := by rw [hKeq]
    by_cases hK : ∀ v ∉ Ksites, σ v = τ v
    · rw [ite_eq_left (hmem_iff.mpr hK), ite_eq_left hK]
      let eK1 := intervalShiftOrderIso (L := L) (a := 0 + 2 * ell)
        (b := 2 * ell + pingPongCoreLen B k - 1 + 1)
        (by dsimp [pingPongCoreLen]; omega)
        (by dsimp [L, alvvCounterexampleLen, pingPongCoreLen]; omega)
      have hsurj1 : ∀ v : interval L (0 + 2 * ell) (2 * ell + pingPongCoreLen B k - 1 + 1),
          (∀ u, eK1.toEquiv.toEmbedding u ≠ v) → False :=
        fun v h ↦ h (eK1.symm v) (OrderIso.apply_symm_apply eK1 v)
      have hsurj2 : ∀ v : Ksites, (∀ u, eK'.toEquiv.toEmbedding u ≠ v) → False :=
        fun v h ↦ h (eK'.symm v) (OrderIso.apply_symm_apply _ v)
      rw [ite_eq_left (fun v hv ↦ False.elim (hsurj1 v hv)),
        ite_eq_left (fun v hv ↦ False.elim (hsurj2 v hv))]
      simp only [Matrix.submatrix_apply]
      congr 1 <;> funext i <;> congr 1 <;>
        exact Fin.ext (by simp [eK', eK, intervalShiftOrderIso])
    · rw [ite_eq_right (mt hmem_iff.mp hK), ite_eq_right hK]
  have hplace_pin (i₀ : Fin (pingPongCoreLen B k)) :
      ManyBody.placeAt (X := fun _ : Fin L ↦ Fin q) (eK' i₀).val (pinWindowOp hq) =
        ManyBody.place (X := fun _ ↦ Fin q) Ksites
          (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK'.toEquiv.toEmbedding
            (singleSiteProductOp fun i ↦ if i.val = i₀.val then pinWindowOp hq else 1)) := by
    ext σ τ
    rw [ManyBody.placeAt_apply, ManyBody.place_apply, ManyBody.placeAlong_apply]
    have hsurj : ∀ v : Ksites, (∀ u, eK'.toEquiv.toEmbedding u ≠ v) → False :=
      fun v h ↦ h (eK'.symm v) (OrderIso.apply_symm_apply _ v)
    by_cases hK : ∀ v ∉ Ksites, σ v = τ v
    · rw [ite_eq_left hK, ite_eq_left (fun v hv ↦ False.elim (hsurj v hv))]
      unfold singleSiteProductOp
      by_cases hall : ∀ u ≠ (eK' i₀).val, σ u = τ u
      · rw [ite_eq_left hall, Finset.prod_eq_single i₀]
        · simp
        · intro j _ hj
          have hjne : j.val ≠ i₀.val := fun h ↦ hj (Fin.ext h)
          have hvne : (eK' j).val ≠ (eK' i₀).val := fun h ↦ hj (eK'.injective (Subtype.ext h))
          simp [hjne, Matrix.one_apply, hall (eK' j).val hvne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hall]
        push Not at hall
        rcases hall with ⟨u, hu_ne, hστ⟩
        have huK : u ∈ Ksites := by by_contra hu_not; exact hστ (hK u hu_not)
        let j := eK'.symm ⟨u, huK⟩
        have hj_eq : (eK' j).val = u := by simp [j]
        have hjne : j.val ≠ i₀.val := fun h ↦ hu_ne (by
          rw [← hj_eq]; congr 1; exact congrArg eK' (Fin.ext h))
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        have hneq : σ (eK' j).val ≠ τ (eK' j).val := by rw [hj_eq]; exact hστ
        simp [hjne, hneq]
    · rw [ite_eq_right hK]
      have hnotall : ¬∀ u ≠ (eK' i₀).val, σ u = τ u := fun hall ↦ hK fun v hv ↦
        hall v (fun h ↦ hv (h ▸ (eK' i₀).property))
      rw [ite_eq_right hnotall]
  have hL_pt : (eK' ⟨0, by dsimp [pingPongCoreLen]; omega⟩).val =
      ⟨2 * ell, by dsimp [L, alvvCounterexampleLen, pingPongCoreLen]; omega⟩ :=
    Fin.ext (by simp [eK', eK, intervalShiftOrderIso])
  have hR_pt : (eK' ⟨pingPongCoreLen B k - 1, by dsimp [pingPongCoreLen]; omega⟩).val =
      ⟨2 * ell + pingPongCoreLen B k - 1,
        by dsimp [L, alvvCounterexampleLen, pingPongCoreLen]; omega⟩ := by
    apply Fin.ext
    change 2 * ell + (pingPongCoreLen B k - 1) = 2 * ell + pingPongCoreLen B k - 1
    dsimp [pingPongCoreLen]
  have hLeft := hplace_pin ⟨0, by dsimp [pingPongCoreLen]; omega⟩
  have hRight := hplace_pin ⟨pingPongCoreLen B k - 1, by dsimp [pingPongCoreLen]; omega⟩
  rw [hL_pt] at hLeft
  rw [hR_pt] at hRight
  rw [hPmid, hLeft, hRight]
  rfl

/-- The full-chain Ping-Pong Hamiltonian satisfies every structural hypothesis of ALVV
Proposition 5.7: two-local supports and orthogonal-projection bounds (`0 ≤ h ≤ 1`, Hermitian,
idempotent) for all window terms `WL r`, `WR r`, and positive semidefiniteness of `Pmid`. -/
theorem alvvCounterexample_valid {q : ℕ} (hq : 2 ≤ q) (B k ell : ℕ) (hell : 1 ≤ ell) :
    let L := alvvCounterexampleLen B k ell
    let b := 2 * ell + pingPongCoreLen B k - 1
    (0 + 2 * ell ≤ b ∧ b + 2 * ell ≤ L - 1) ∧
      (∀ r : Fin (2 * ell),
        ManyBody.IsSupportedOn (alvvCounterexampleWL hq B k ell r)
          (interval L (0 + r.val) (0 + r.val + 2))) ∧
      (∀ r : Fin (2 * ell),
        ManyBody.IsSupportedOn (alvvCounterexampleWR hq B k ell r)
          (interval L (b + r.val) (b + r.val + 2))) ∧
      (∀ r : Fin (2 * ell),
        (alvvCounterexampleWL hq B k ell r).IsHermitian ∧
        alvvCounterexampleWL hq B k ell r * alvvCounterexampleWL hq B k ell r =
          alvvCounterexampleWL hq B k ell r ∧
        (alvvCounterexampleWL hq B k ell r).PosSemidef ∧
        (1 - alvvCounterexampleWL hq B k ell r).PosSemidef) ∧
      (∀ r : Fin (2 * ell),
        (alvvCounterexampleWR hq B k ell r).IsHermitian ∧
        alvvCounterexampleWR hq B k ell r * alvvCounterexampleWR hq B k ell r =
          alvvCounterexampleWR hq B k ell r ∧
        (alvvCounterexampleWR hq B k ell r).PosSemidef ∧
        (1 - alvvCounterexampleWR hq B k ell r).PosSemidef) ∧
      (alvvCounterexamplePmid hq B k ell).PosSemidef := by
  intro L b
  have hpin := pinWindowOp_properties hq
  refine ⟨⟨by dsimp [b, pingPongCoreLen]; omega,
      by dsimp [L, b, alvvCounterexampleLen, pingPongCoreLen]; omega⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    unfold alvvCounterexampleWL
    split_ifs with hr
    · refine ManyBody.supportedOperators_mono (X := fun _ : Fin L ↦ Fin q) ?_
        (ManyBody.placeAt_mem_supportedOperators _ _)
      intro v hv
      rw [Finset.mem_singleton.mp hv, mem_interval]
      dsimp; omega
    · exact zero_mem (ManyBody.supportedOperators (fun _ : Fin L ↦ Fin q) _)
  · intro r
    unfold alvvCounterexampleWR
    split_ifs with hr
    · refine ManyBody.supportedOperators_mono (X := fun _ : Fin L ↦ Fin q) ?_
        (ManyBody.placeAt_mem_supportedOperators _ _)
      intro v hv
      rw [Finset.mem_singleton.mp hv, mem_interval]
      dsimp [b]; omega
    · exact zero_mem (ManyBody.supportedOperators (fun _ : Fin L ↦ Fin q) _)
  · intro r
    unfold alvvCounterexampleWL
    split_ifs
    · refine ⟨ManyBody.isHermitian_placeAt hpin.1, ?_,
        ManyBody.posSemidef_placeAt hpin.2.2.1, ?_⟩
      · rw [← ManyBody.placeAt_mul, hpin.2.1]
      · rw [← ManyBody.placeAt_one, ← ManyBody.placeAt_sub]
        exact ManyBody.posSemidef_placeAt hpin.2.2.2
    · exact ⟨Matrix.isHermitian_zero, by simp, Matrix.PosSemidef.zero,
        by rw [sub_zero]; exact Matrix.PosSemidef.one⟩
  · intro r
    unfold alvvCounterexampleWR
    split_ifs
    · refine ⟨ManyBody.isHermitian_placeAt hpin.1, ?_,
        ManyBody.posSemidef_placeAt hpin.2.2.1, ?_⟩
      · rw [← ManyBody.placeAt_mul, hpin.2.1]
      · rw [← ManyBody.placeAt_one, ← ManyBody.placeAt_sub]
        exact ManyBody.posSemidef_placeAt hpin.2.2.2
    · exact ⟨Matrix.isHermitian_zero, by simp, Matrix.PosSemidef.zero,
        by rw [sub_zero]; exact Matrix.PosSemidef.one⟩
  · unfold alvvCounterexamplePmid
    exact ManyBody.posSemidef_place (ManyBody.posSemidef_placeAlong _
      ((pingPongCoreMPO_posSemidef hq B k).submatrix _))

end TNLean.MPS.AreaLaw

end
