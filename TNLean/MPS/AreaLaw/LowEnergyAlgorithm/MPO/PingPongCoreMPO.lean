/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PingPongWordAlgebra
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.MiddleBondOne
import QICLean.Algebra.Kronecker.KroneckerFactorPositivity
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.OperatorMPOFromCutRank

/-!
# The core Ping-Pong MPO

This module defines the core Hermitian positive semidefinite Ping-Pong matrix product operator
`pingPongCoreMPO` (for every `B ≥ 2` and `q ≥ 2`), proves its positive semidefiniteness and its
open-boundary MPO bond bound `B`, and defines the core Hamiltonian
`pingPongCoreHam = H_M + h_L + h_R` with the two endpoint projections.

## References

Supporting the `B ≥ 2` refutation of the printed `B ^ k` middle-bond bound of ALVV,
arXiv:1602.08828v2, Proposition 5.7 (`prop:Cheby-AGSP-eff`, lines 1311–1333); documented in
`docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`.
-/

@[expose] public section

open ManyBody (interval mem_interval)
open Matrix
open scoped BigOperators ComplexOrder Kronecker Matrix

noncomputable section

namespace TNLean.MPS.AreaLaw

/-! ## The core operator and its window projections -/

/-- Total number of sites in the core Ping-Pong MPO for bond dimension `B` and degree `k`. -/
def pingPongCoreLen (B k : ℕ) : ℕ :=
  2 * wordSiteCount 2 k + 2 * wordSiteCount B k + 2

/-- Midpoint cut index splitting the core Ping-Pong chain into two equal halves. -/
def pingPongMidCut (B k : ℕ) : ℕ :=
  1 + wordSiteCount 2 k + wordSiteCount B k

/-- The factor at position `v` of the ping-pong core: end projections, and between them the
generators of the free word algebra. -/
def pingPongCoreFactor {q : ℕ} (hq : 2 ≤ q) (B k : ℕ)
    (α : Fin 2) (b : Fin B) (β : Fin 2) (v : Fin (pingPongCoreLen B k)) :
    Matrix (Fin q) (Fin q) ℂ :=
  let NL := wordSiteCount 2 k
  let NM := wordSiteCount B k
  if v.val = 0 then pinProj hq α
  else if v.val < 1 + NL then coneMat hq α.val
  else if v.val < 1 + NL + 2 * NM then coneMat hq b.val
  else if v.val < 1 + 2 * NL + 2 * NM then coneMat hq β.val
  else pinProj hq β

/-- The core Hermitian positive semidefinite Ping-Pong MPO `H_M` on `pingPongCoreLen B k` sites. -/
def pingPongCoreMPO {q : ℕ} (hq : 2 ≤ q) (B k : ℕ) :
    Matrix (Fin (pingPongCoreLen B k) → Fin q) (Fin (pingPongCoreLen B k) → Fin q) ℂ :=
  ∑ α : Fin 2, ∑ b : Fin B, ∑ β : Fin 2,
    singleSiteProductOp (pingPongCoreFactor hq B k α b β)

/-- The core Ping-Pong MPO is Hermitian positive semidefinite. -/
theorem pingPongCoreMPO_posSemidef {q : ℕ} (hq : 2 ≤ q) (B k : ℕ) :
    (pingPongCoreMPO hq B k).PosSemidef := by
  have hcone (b : ℕ) : (coneMat hq b).PosSemidef := by
    rw [coneMat_eq_factor_mul_conjTranspose]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have hpin (a : Fin 2) : (pinProj hq a).PosSemidef := by
    rw [pinProj_eq_mul_conjTranspose]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  refine Matrix.posSemidef_sum _ fun α _ ↦ Matrix.posSemidef_sum _ fun b _ ↦
    Matrix.posSemidef_sum _ fun β _ ↦ Matrix.piKronecker_posSemidef _ fun v ↦ ?_
  simp only [pingPongCoreFactor]
  split_ifs
  exacts [hpin _, hcone _, hcone _, hcone _, hpin _]

/-- A product operator is the Kronecker product of its factors on a region and on the
complement. -/
private theorem cutOperator_singleSiteProductOp {N q : ℕ} (S : Finset (Fin N))
    (O : Fin N → Matrix (Fin q) (Fin q) ℂ) :
    ManyBody.cutOperator (X := fun _ ↦ Fin q) S (singleSiteProductOp O) =
      singleSiteProductOp (fun v : S ↦ O v) ⊗ₖ
        singleSiteProductOp (fun v : {v : Fin N // v ∉ S} ↦ O v) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  refine Eq.trans (Fintype.prod_congr _ (fun v ↦ if hv : v ∈ S then
      O v (a ⟨v, hv⟩) (a' ⟨v, hv⟩) else O v (b ⟨v, hv⟩) (b' ⟨v, hv⟩)) fun v ↦ ?_) ?_
  · by_cases hv : v ∈ S <;> simp [hv, ManyBody.cutEquiv]
  · rw [Matrix.kroneckerMap_apply, singleSiteProductOp, singleSiteProductOp]
    convert Fintype.prod_dite (p := (· ∈ S)) (fun v hv ↦ O v (a ⟨v, hv⟩) (a' ⟨v, hv⟩))
      fun v hv ↦ O v (b ⟨v, hv⟩) (b' ⟨v, hv⟩)

/-- Only the label shared by the two factors counts for the operator Schmidt rank. -/
private theorem operatorSchmidtRank_sum_kronecker_le {ι κ α β : Type*} {n : ℕ}
    [Fintype ι] [Fintype κ] [Fintype α] [Finite β]
    (L : ι → Fin n → Matrix α α ℂ) (R : Fin n → κ → Matrix β β ℂ) :
    Matrix.operatorSchmidtRank (∑ x, ∑ c, ∑ y, L x c ⊗ₖ R c y) ≤ n := by
  refine Matrix.operatorSchmidtRank_le_of_hasOperatorSchmidtDecomposition
    ⟨fun c ↦ ∑ x, L x c, fun c ↦ ∑ y, R c y, ?_⟩
  rw [Finset.sum_comm]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [Matrix.sum_apply, Finset.sum_mul_sum]

/-- For every `B ≥ 2`, the core Ping-Pong MPO has open-boundary matrix product bond dimension
at most `B`: at each cut the factors on the two sides share a single label, `α`, `b` or `β`. -/
theorem pingPongCoreMPO_isOpenMPS {q B : ℕ} (hq : 2 ≤ q) (hB : 2 ≤ B) (k : ℕ) :
    IsOpenMPS (pingPongCoreLen B k) (q * q) B (fun w ↦ pingPongCoreMPO hq B k
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) := by
  classical
  rw [MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le]
  intro cut hcut0 _
  set S := interval (pingPongCoreLen B k) 0 cut
  let b₀ : Fin B := ⟨0, by omega⟩
  let L (α : Fin 2) (b : Fin B) (β : Fin 2) : Matrix (S → Fin q) (S → Fin q) ℂ :=
    singleSiteProductOp fun v ↦ pingPongCoreFactor hq B k α b β v
  let R (α : Fin 2) (b : Fin B) (β : Fin 2) :=
    singleSiteProductOp fun v : {v // v ∉ S} ↦ pingPongCoreFactor hq B k α b β v
  have hS (v : S) : v.val.val < cut := (mem_interval.mp v.property).2
  have hS' (v : {v // v ∉ S}) : cut ≤ v.val.val := by
    have := mt mem_interval.mpr v.property
    omega
  have hsum : ManyBody.cutOperator (X := fun _ ↦ Fin q) S (pingPongCoreMPO hq B k) =
      ∑ α, ∑ b, ∑ β, L α b β ⊗ₖ R α b β := by
    simp_rw [L, R, ← cutOperator_singleSiteProductOp]
    ext
    simp [ManyBody.cutOperator, pingPongCoreMPO, Matrix.sum_apply]
  rw [hsum]
  by_cases hc1 : cut ≤ 1 + wordSiteCount 2 k
  · have hL α b β : L α b β = L α b₀ 0 := congrArg singleSiteProductOp <| funext fun v ↦ by
      have := hS v
      simp only [pingPongCoreFactor]
      split_ifs <;> first | rfl | omega
    simp_rw [hL]
    refine le_trans ?_ hB
    simpa [Fintype.sum_prod_type] using operatorSchmidtRank_sum_kronecker_le
      (fun (_ : Unit) α ↦ L α b₀ 0) fun α (y : Fin B × Fin 2) ↦ R α y.1 y.2
  · have hR α b β : R α b β = R 0 b β := congrArg singleSiteProductOp <| funext fun v ↦ by
      have := hS' v
      simp only [pingPongCoreFactor]
      split_ifs <;> first | rfl | omega
    simp_rw [hR]
    by_cases hc2 : cut ≤ 1 + wordSiteCount 2 k + 2 * wordSiteCount B k
    · have hL α b β : L α b β = L α b 0 := congrArg singleSiteProductOp <| funext fun v ↦ by
        have := hS v
        simp only [pingPongCoreFactor]
        split_ifs <;> first | rfl | omega
      simp_rw [hL]
      exact operatorSchmidtRank_sum_kronecker_le (fun α b ↦ L α b 0) fun b β ↦ R 0 b β
    · have hR' b β : R 0 b β = R 0 b₀ β := congrArg singleSiteProductOp <| funext fun v ↦ by
        have := hS' v
        simp only [pingPongCoreFactor]
        split_ifs <;> first | rfl | omega
      simp_rw [hR']
      refine le_trans ?_ hB
      simpa [Fintype.sum_prod_type] using operatorSchmidtRank_sum_kronecker_le
        (fun (x : Fin 2 × Fin B) β ↦ L x.1 x.2 β) fun β (_ : Unit) ↦ R 0 b₀ β

/-- Left endpoint single-site projection on the core Ping-Pong chain. -/
def pingPongLeftPin {q : ℕ} (hq : 2 ≤ q) (B k : ℕ) :
    Matrix (Fin (pingPongCoreLen B k) → Fin q) (Fin (pingPongCoreLen B k) → Fin q) ℂ :=
  singleSiteProductOp fun v : Fin (pingPongCoreLen B k) ↦
    if v.val = 0 then pinWindowOp hq else 1

/-- Right endpoint single-site projection on the core Ping-Pong chain. -/
def pingPongRightPin {q : ℕ} (hq : 2 ≤ q) (B k : ℕ) :
    Matrix (Fin (pingPongCoreLen B k) → Fin q) (Fin (pingPongCoreLen B k) → Fin q) ℂ :=
  singleSiteProductOp fun v : Fin (pingPongCoreLen B k) ↦
    if v.val = pingPongCoreLen B k - 1 then pinWindowOp hq else 1

/-- The core Ping-Pong Hamiltonian `H_core = H_M + h_L + h_R`. -/
def pingPongCoreHam {q : ℕ} (hq : 2 ≤ q) (B k : ℕ) :
    Matrix (Fin (pingPongCoreLen B k) → Fin q) (Fin (pingPongCoreLen B k) → Fin q) ℂ :=
  pingPongCoreMPO hq B k + pingPongLeftPin hq B k + pingPongRightPin hq B k

end TNLean.MPS.AreaLaw

end
