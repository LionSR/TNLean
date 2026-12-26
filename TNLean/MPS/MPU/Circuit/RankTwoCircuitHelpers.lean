/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.CutMetrics.PhysicalCutConfigurations
public import TNLean.MPS.Tensor.Overlap
public import TNLean.MPS.Tensor.VaryingBond.MinimalPhysicalCuts
public import QICLean.Circuit.Core.SiteControlled
public import QICLean.Circuit.Model.Unitary
public import QICLean.Circuit.Core.LocalGate
import QICLean.Algebra.OperatorSchmidt.Bounds
import QICLean.Circuit.Protocol.ZeroRegister.GateCount

/-!
# Cut-rank inheritance and qubit-gate helpers for rank-two exact circuits

This module provides the cut-rank inheritance lemmas and ambient qubit-register
primitives used by the recursive exact circuit construction for unitaries of
consecutive operator Schmidt rank at most two:

* `MPUCircuit.cutRank_operatorCoefficientTensor_eq_operatorSchmidtRank_cutOperator`
* `MPUCircuit.cutRank_operatorCoefficientTensor_eq_operatorSchmidtRank`
* `MPUCircuit.cutRank_operatorCoefficientTensor_conjTranspose`
* `MPUCircuit.cutRank_le_of_mem_operatorBlockSpan_left`
* `MPUCircuit.cutRank_le_of_mem_operatorBlockSpan_right`
* `MPUCircuit.exists_unitary_kronecker_of_operatorSchmidtRank_one`
* `MPUCircuit.toffoliGateBound` and the `MPUCircuit.RankTwo` site-projection and
  conjunction-guard calculus.

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Sections 2--3.
-/

@[expose] public section

noncomputable section

open Matrix ManyBody MPSTensor QuantumCircuit
open scoped BigOperators ComplexOrder Kronecker Matrix

namespace MPUCircuit

/-! ### Consecutive cut ranks, operator Schmidt rank, and inheritance -/

/-- Splitting a configuration of `N` qudits into its first `k` sites and remaining
`N - k` sites, for `k ≤ N`. -/
def splitConfigEquiv (d N k : ℕ) (hk : k ≤ N) : Cfg d N ≃ Cfg d k × Cfg d (N - k) where
  toFun x := (fun i ↦ x ⟨i.val, by omega⟩, fun j ↦ x ⟨k + j.val, by omega⟩)
  invFun p s :=
    if h : s.val < k then p.1 ⟨s.val, h⟩ else p.2 ⟨s.val - k, by omega⟩
  left_inv x := funext fun s ↦ by
    by_cases h : s.val < k
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv p := Prod.ext
    (funext fun i ↦ by simp [i.isLt])
    (funext fun j ↦ by
      have hnot : ¬ k + j.val < k := by omega
      simp only [hnot, ↓reduceDIte]; exact congrArg p.2 (Fin.ext (by dsimp; omega)))

/-- Joining the sites `0, …, k - 1`, then `k, …, k + j - 1`, then the rest, in either order. -/
private lemma splitConfigEquiv_symm_join_right {d N k j : ℕ} (hk : k ≤ N) (hj : j ≤ N - k)
    (hkj : k + j ≤ N) (a : Cfg d k) (r : Cfg d j) (c : Cfg d (N - k - j)) :
    (splitConfigEquiv d N k hk).symm (a, (splitConfigEquiv d (N - k) j hj).symm (r, c)) =
      (splitConfigEquiv d N (k + j) hkj).symm
        ((splitConfigEquiv d (k + j) k (Nat.le_add_right k j)).symm
          (a, fun i ↦ r (Fin.cast (by omega) i)), fun i ↦ c (Fin.cast (by omega) i)) := by
  funext s
  change (if h : s.val < k then a ⟨s.val, h⟩ else
      if h' : s.val - k < j then r ⟨s.val - k, h'⟩ else c ⟨s.val - k - j, by omega⟩) =
    if h : s.val < k + j then
      if h' : s.val < k then a ⟨s.val, h'⟩ else r ⟨s.val - k, by omega⟩
    else c ⟨s.val - (k + j), by omega⟩
  by_cases h1 : s.val < k
  · have h2 : s.val < k + j := by omega
    simp only [h1, h2, ↓reduceDIte]
  · by_cases h2 : s.val < k + j
    · have h3 : s.val - k < j := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
    · have h3 : ¬ s.val - k < j := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      exact congrArg c (Fin.ext (Nat.sub_sub _ _ _))

/-- Joining the sites `0, …, j - 1`, then `j, …, k - 1`, then the rest, in either order. -/
private lemma splitConfigEquiv_symm_join_left {d N k j : ℕ} (hk : k ≤ N) (hj : j ≤ k)
    (hjN : j ≤ N) (r : Cfg d j) (c : Cfg d (k - j)) (a : Cfg d (N - k)) :
    (splitConfigEquiv d N k hk).symm ((splitConfigEquiv d k j hj).symm (r, c), a) =
      (splitConfigEquiv d N j hjN).symm
        (r, (splitConfigEquiv d (N - j) (k - j) (by omega)).symm
          (c, fun i ↦ a (Fin.cast (by omega) i))) := by
  funext s
  change (if h : s.val < k then
      if h' : s.val < j then r ⟨s.val, h'⟩ else c ⟨s.val - j, by omega⟩
      else a ⟨s.val - k, by omega⟩) =
    if h : s.val < j then r ⟨s.val, h⟩ else
      if h' : s.val - j < k - j then c ⟨s.val - j, h'⟩ else a ⟨s.val - j - (k - j), by omega⟩
  by_cases h1 : s.val < j
  · have h2 : s.val < k := by omega
    simp only [h1, h2, ↓reduceDIte]
  · by_cases h2 : s.val < k
    · have h3 : s.val - j < k - j := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
    · have h3 : ¬ s.val - j < k - j := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      exact congrArg a (Fin.ext (by dsimp; omega))

private def prefixRegionEquiv (d N k : ℕ) (hk : k ≤ N) :
    RegionConfig (fun _ : Fin N ↦ Fin d) (interval N 0 k) ≃ Cfg d k where
  toFun x i := x ⟨⟨i.val, by omega⟩, by rw [mem_interval]; dsimp; omega⟩
  invFun y s := y ⟨s.val.val, (mem_interval.mp s.property).2⟩
  left_inv _ := funext fun _ ↦ rfl
  right_inv _ := funext fun _ ↦ rfl

private def suffixComplEquiv (d N k : ℕ) (hk : k ≤ N) :
    ComplConfig (fun _ : Fin N ↦ Fin d) (interval N 0 k) ≃ Cfg d (N - k) where
  toFun x j := x ⟨⟨k + j.val, by omega⟩, by rw [mem_interval]; dsimp; omega⟩
  invFun y s := y ⟨s.val.val - k, by
    have h := s.property; rw [mem_interval] at h; have := s.val.isLt; omega⟩
  left_inv x := funext fun s ↦ congrArg x (Subtype.ext (Fin.ext (by
    have h := s.property; rw [mem_interval] at h; dsimp; omega)))
  right_inv y := funext fun j ↦ congrArg y (Fin.ext (by dsimp; omega))

/-- The cut rank of the site-paired coefficient tensor across any region `D` equals
the operator Schmidt rank of the corresponding bipartite cut operator.

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, introduction and §2. -/
theorem cutRank_operatorCoefficientTensor_eq_operatorSchmidtRank_cutOperator
    {d N : ℕ} (D : Finset (Fin N)) (U : Matrix (Cfg d N) (Cfg d N) ℂ) :
    cutRank D (operatorCoefficientTensor U) = operatorSchmidtRank (cutOperator D U) := by
  let eL := physicalPairConfigEquiv {v : Fin N // v ∈ D} d
  let eR := physicalPairConfigEquiv {v : Fin N // v ∉ D} d
  let M : Matrix (RegionConfig (fun _ : Fin N ↦ Fin d) D ×
        RegionConfig (fun _ : Fin N ↦ Fin d) D)
      (ComplConfig (fun _ : Fin N ↦ Fin d) D ×
        ComplConfig (fun _ : Fin N ↦ Fin d) D) ℂ :=
    fun ij kl ↦ cutOperator D U (ij.1, kl.1) (ij.2, kl.2)
  rw [operatorSchmidtRank_eq_rank_realignment, cutRank]
  have hmat : cutMatrix D (operatorCoefficientTensor U) = M.submatrix eL eR := by
    ext σ τ
    simp only [cutMatrix_apply, submatrix_apply, operatorCoefficientTensor, M, cutOperator,
      reindex_apply, eL, eR, physicalPairConfigEquiv, Equiv.coe_fn_mk]
    congr 1 <;> funext s <;> by_cases hs : s ∈ D
    · simp [hs]
    · simp [hs]
    · simp [hs]
    · simp [hs]
  rw [hmat, Matrix.rank_submatrix]

/-- The consecutive cut rank after `k` sites equals the operator Schmidt rank under
`splitConfigEquiv d N k hk`. -/
theorem cutRank_operatorCoefficientTensor_eq_operatorSchmidtRank
    {d N k : ℕ} (hk : k ≤ N) (U : Matrix (Cfg d N) (Cfg d N) ℂ) :
    cutRank (interval N 0 k) (operatorCoefficientTensor U) =
      operatorSchmidtRank
        (U.reindex (splitConfigEquiv d N k hk) (splitConfigEquiv d N k hk)) := by
  rw [cutRank_operatorCoefficientTensor_eq_operatorSchmidtRank_cutOperator]
  have heq : (cutEquiv (fun _ : Fin N ↦ Fin d) (interval N 0 k)).trans
      ((prefixRegionEquiv d N k hk).prodCongr (suffixComplEquiv d N k hk)) =
      splitConfigEquiv d N k hk := by
    ext x i <;> rfl
  rw [← operatorSchmidtRank_reindex_prodCongr (cutOperator (interval N 0 k) U)
    (prefixRegionEquiv d N k hk) (suffixComplEquiv d N k hk)]
  change operatorSchmidtRank (U.reindex
      ((cutEquiv (fun _ : Fin N ↦ Fin d) (interval N 0 k)).trans
        ((prefixRegionEquiv d N k hk).prodCongr (suffixComplEquiv d N k hk)))
      ((cutEquiv (fun _ : Fin N ↦ Fin d) (interval N 0 k)).trans
        ((prefixRegionEquiv d N k hk).prodCongr (suffixComplEquiv d N k hk)))) = _
  rw [heq]

private theorem operatorSchmidtRank_conjTranspose
    {m n : Type*} [Fintype m] [Finite n] (M : Matrix (m × n) (m × n) ℂ) :
    operatorSchmidtRank Mᴴ = operatorSchmidtRank M := by
  have hle : ∀ X : Matrix (m × n) (m × n) ℂ,
      operatorSchmidtRank Xᴴ ≤ operatorSchmidtRank X := fun X ↦ by
    obtain ⟨A, B, hX⟩ := hasOperatorSchmidtDecomposition_operatorSchmidtRank X
    refine operatorSchmidtRank_le_of_hasOperatorSchmidtDecomposition
      ⟨fun t ↦ (A t)ᴴ, fun t ↦ (B t)ᴴ, ?_⟩
    conv_lhs => rw [hX]
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun t _ ↦ conjTranspose_kronecker (A t) (B t)
  exact le_antisymm (hle M) (by simpa only [conjTranspose_conjTranspose] using hle Mᴴ)

/-- Taking the adjoint preserves every operator cut rank.

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, remark after
Lemma `lem:inheritance`. -/
theorem cutRank_operatorCoefficientTensor_conjTranspose
    {d N : ℕ} (D : Finset (Fin N)) (U : Matrix (Cfg d N) (Cfg d N) ℂ) :
    cutRank D (operatorCoefficientTensor Uᴴ) = cutRank D (operatorCoefficientTensor U) := by
  rw [cutRank_operatorCoefficientTensor_eq_operatorSchmidtRank_cutOperator,
    cutRank_operatorCoefficientTensor_eq_operatorSchmidtRank_cutOperator]
  have hct : cutOperator D Uᴴ = (cutOperator D U)ᴴ := by ext ⟨i, k⟩ ⟨j, l⟩; rfl
  rw [hct, operatorSchmidtRank_conjTranspose]

/-- **Cut-rank inheritance on the right interval (`lem:inheritance`).**
Every element of the right Schmidt space at a cut `k` inherits all internal
consecutive cut-rank bounds of the parent operator.

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Lemma `lem:inheritance`. -/
theorem cutRank_le_of_mem_operatorBlockSpan_right
    {d N k : ℕ} (hk : k ≤ N) (U : Matrix (Cfg d N) (Cfg d N) ℂ)
    {B : Matrix (Cfg d (N - k)) (Cfg d (N - k)) ℂ}
    (hB : B ∈ operatorBlockSpan
      (U.reindex (splitConfigEquiv d N k hk) (splitConfigEquiv d N k hk)))
    (j : Fin (N - k + 1)) :
    cutRank (interval (N - k) 0 j.val) (operatorCoefficientTensor B) ≤
      cutRank (interval N 0 (k + j.val)) (operatorCoefficientTensor U) := by
  have hj : j.val ≤ N - k := Nat.lt_succ_iff.mp j.isLt
  have hkj : k + j.val ≤ N := by omega
  rw [← range_operatorSchmidtMap_eq_operatorBlockSpan] at hB
  obtain ⟨X, rfl⟩ := hB
  rw [cutRank_operatorCoefficientTensor_eq_operatorSchmidtRank hj,
    cutRank_operatorCoefficientTensor_eq_operatorSchmidtRank hkj,
    operatorSchmidtRank_eq_rank_realignment, operatorSchmidtRank_eq_rank_realignment]
  let eJ : Cfg d k × Cfg d j.val ≃ Cfg d (k + j.val) :=
    ((Equiv.refl _).prodCongr
      (Equiv.arrowCongr (finCongr (by omega : j.val = k + j.val - k)) (Equiv.refl _))).trans
      (splitConfigEquiv d (k + j.val) k (Nat.le_add_right k j.val)).symm
  let eRow := (Equiv.prodProdProdComm (Cfg d k) (Cfg d k) (Cfg d j.val) (Cfg d j.val)).trans
    (eJ.prodCongr eJ)
  let eC : Cfg d (N - k - j.val) ≃ Cfg d (N - (k + j.val)) :=
    Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl _)
  let eCol := eC.prodCongr eC
  let M₀ : Matrix (Cfg d (k + j.val) × Cfg d (k + j.val))
      (Cfg d (N - (k + j.val)) × Cfg d (N - (k + j.val))) ℂ :=
    fun ij kl ↦ U.reindex (splitConfigEquiv d N (k + j.val) hkj)
      (splitConfigEquiv d N (k + j.val) hkj) (ij.1, kl.1) (ij.2, kl.2)
  let M := M₀.submatrix eRow eCol
  change _ ≤ M₀.rank
  rw [← Matrix.rank_submatrix M₀ eRow eCol]
  have hcontract :
      (fun (ij : Cfg d j.val × Cfg d j.val)
          (kl : Cfg d (N - k - j.val) × Cfg d (N - k - j.val)) ↦
        (operatorSchmidtMap (U.reindex (splitConfigEquiv d N k hk)
            (splitConfigEquiv d N k hk)) X).reindex
          (splitConfigEquiv d (N - k) j.val hj) (splitConfigEquiv d (N - k) j.val hj)
          (ij.1, kl.1) (ij.2, kl.2)) =
      fun ij kl ↦ ∑ a : Cfg d k × Cfg d k, X a.1 a.2 * M (a, ij) kl := by
    ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
    simp only [reindex_apply, submatrix_apply, operatorSchmidtMap_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, operatorBlock_apply, M, M₀, eRow, eCol, eJ, eC]
    refine Finset.sum_congr rfl fun ⟨a₁, a₂⟩ _ ↦ congrArg (X a₁ a₂ * ·) ?_
    exact congrArg₂ U (splitConfigEquiv_symm_join_right hk hj hkj a₁ r₁ c₁)
      (splitConfigEquiv_symm_join_right hk hj hkj a₂ r₂ c₂)
  rw [hcontract]
  exact Matrix.rank_contract_left_le M (fun a ↦ X a.1 a.2)

/-- **Cut-rank inheritance on the left interval (`lem:inheritance`).**
Every element of the left Schmidt space at a cut `k` inherits all internal
consecutive cut-rank bounds of the parent operator.

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Lemma `lem:inheritance`. -/
theorem cutRank_le_of_mem_operatorBlockSpan_left
    {d N k : ℕ} (hk : k ≤ N) (U : Matrix (Cfg d N) (Cfg d N) ℂ)
    {A : Matrix (Cfg d k) (Cfg d k) ℂ}
    (hA : A ∈ operatorBlockSpan
      ((U.reindex (splitConfigEquiv d N k hk) (splitConfigEquiv d N k hk)).reindex
        (Equiv.prodComm _ _) (Equiv.prodComm _ _)))
    (j : Fin (k + 1)) :
    cutRank (interval k 0 j.val) (operatorCoefficientTensor A) ≤
      cutRank (interval N 0 j.val) (operatorCoefficientTensor U) := by
  have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
  have hjN : j.val ≤ N := hj.trans hk
  rw [← range_operatorSchmidtMap_eq_operatorBlockSpan] at hA
  obtain ⟨Y, rfl⟩ := hA
  rw [cutRank_operatorCoefficientTensor_eq_operatorSchmidtRank hj,
    cutRank_operatorCoefficientTensor_eq_operatorSchmidtRank hjN,
    operatorSchmidtRank_eq_rank_realignment, operatorSchmidtRank_eq_rank_realignment]
  let eJ : Cfg d (k - j.val) × Cfg d (N - k) ≃ Cfg d (N - j.val) :=
    ((Equiv.refl _).prodCongr
      (Equiv.arrowCongr (finCongr (by omega : N - k = N - j.val - (k - j.val)))
        (Equiv.refl _))).trans
      (splitConfigEquiv d (N - j.val) (k - j.val) (by omega)).symm
  let eCol := (Equiv.prodProdProdComm (Cfg d (k - j.val)) (Cfg d (k - j.val))
    (Cfg d (N - k)) (Cfg d (N - k))).trans (eJ.prodCongr eJ)
  let M₀ : Matrix (Cfg d j.val × Cfg d j.val)
      (Cfg d (N - j.val) × Cfg d (N - j.val)) ℂ :=
    fun ij kl ↦ U.reindex (splitConfigEquiv d N j.val hjN)
      (splitConfigEquiv d N j.val hjN) (ij.1, kl.1) (ij.2, kl.2)
  let M := M₀.submatrix (Equiv.refl _) eCol
  change _ ≤ M₀.rank
  rw [← Matrix.rank_submatrix M₀ (Equiv.refl _) eCol]
  have hcontract :
      (fun (ij : Cfg d j.val × Cfg d j.val)
          (kl : Cfg d (k - j.val) × Cfg d (k - j.val)) ↦
        (operatorSchmidtMap
          ((U.reindex (splitConfigEquiv d N k hk) (splitConfigEquiv d N k hk)).reindex
            (Equiv.prodComm _ _) (Equiv.prodComm _ _)) Y).reindex
          (splitConfigEquiv d k j.val hj) (splitConfigEquiv d k j.val hj)
          (ij.1, kl.1) (ij.2, kl.2)) =
      fun ij kl ↦ ∑ a : Cfg d (N - k) × Cfg d (N - k), M ij (kl, a) * Y a.1 a.2 := by
    ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
    simp only [reindex_apply, submatrix_apply, operatorSchmidtMap_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, operatorBlock_apply, M, M₀, eCol, eJ]
    refine Finset.sum_congr rfl fun ⟨a₁, a₂⟩ _ ↦ ?_
    rw [mul_comm]
    refine congrArg (· * Y a₁ a₂) ?_
    exact congrArg₂ U (splitConfigEquiv_symm_join_left hk hj hjN r₁ c₁ a₁)
      (splitConfigEquiv_symm_join_left hk hj hjN r₂ c₂ a₂)
  rw [hcontract]
  exact Matrix.rank_contract_right_le M (fun a ↦ Y a.1 a.2)

/-- A bipartite unitary of operator Schmidt rank one factors as a Kronecker product of
two unitaries belonging to its respective Schmidt spaces.

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, proof of Theorem `thm:circuits`. -/
theorem exists_unitary_kronecker_of_operatorSchmidtRank_one
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Nonempty m] [Nonempty n]
    (U : Matrix (m × n) (m × n) ℂ) (hU : U ∈ unitaryGroup (m × n) ℂ)
    (hrank : operatorSchmidtRank U = 1) :
    ∃ (A : Matrix m m ℂ) (B : Matrix n n ℂ),
      A ∈ unitaryGroup m ℂ ∧ B ∈ unitaryGroup n ℂ ∧ U = A ⊗ₖ B ∧
      A ∈ operatorBlockSpan (U.reindex (Equiv.prodComm m n) (Equiv.prodComm m n)) ∧
      B ∈ operatorBlockSpan U := by
  have hdec : HasOperatorSchmidtDecomposition U 1 :=
    hrank ▸ hasOperatorSchmidtDecomposition_operatorSchmidtRank U
  obtain ⟨Af, Bf, hU_eq⟩ := hdec
  let A₀ := Af 0; let B₀ := Bf 0
  have hU0 : U = A₀ ⊗ₖ B₀ := by simpa only [Fin.sum_univ_one] using hU_eq
  have hgram : (A₀ᴴ * A₀) ⊗ₖ (B₀ᴴ * B₀) = 1 := by
    rw [mul_kronecker_mul, ← conjTranspose_kronecker, ← hU0]; exact mem_unitaryGroup_iff'.mp hU
  obtain ⟨i₀⟩ := ‹Nonempty m›; obtain ⟨j₀⟩ := ‹Nonempty n›
  set c : ℂ := (B₀ᴴ * B₀) j₀ j₀
  have hga : ∀ i₁ i₂ j₁ j₂,
      (A₀ᴴ * A₀) i₁ i₂ * (B₀ᴴ * B₀) j₁ j₂ = if (i₁, j₁) = (i₂, j₂) then 1 else 0 := by
    intro i₁ i₂ j₁ j₂
    simpa only [kroneckerMap_apply, Matrix.one_apply] using
      congrFun (congrFun hgram (i₁, j₁)) (i₂, j₂)
  have hc_ne : c ≠ 0 := fun hc0 ↦ by have h1 := hga i₀ i₀ j₀ j₀; simp [c, hc0] at h1
  have hdiag := (posSemidef_conjTranspose_mul_self B₀).diag_nonneg (i := j₀)
  have hc_re : 0 ≤ c.re := (RCLike.nonneg_iff.mp hdiag).1
  have hc_eq : c = (c.re : ℂ) := Complex.ext rfl (RCLike.nonneg_iff.mp hdiag).2
  have hc_pos : 0 < c.re := lt_of_le_of_ne hc_re fun h0 ↦ hc_ne (by rw [hc_eq, ← h0]; simp)
  let r : ℝ := Real.sqrt c.re
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc_pos).ne'
  have hr_sq : (r : ℂ) * (r : ℂ) = c := by rw [hc_eq]; exact_mod_cast Real.mul_self_sqrt hc_re
  let A : Matrix m m ℂ := (r : ℂ) • A₀
  let B : Matrix n n ℂ := (r : ℂ)⁻¹ • B₀
  have hU_AB : U = A ⊗ₖ B := by
    rw [hU0, smul_kronecker, kronecker_smul, smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
  have hAu : A ∈ unitaryGroup m ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]; ext i₁ i₂
    simp only [A, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    calc (r : ℂ) * ((r : ℂ) * (A₀ᴴ * A₀) i₁ i₂)
        = (A₀ᴴ * A₀) i₁ i₂ * ((r : ℂ) * (r : ℂ)) := by ring
      _ = (A₀ᴴ * A₀) i₁ i₂ * c := by rw [hr_sq]
      _ = if i₁ = i₂ then 1 else 0 := by simpa only [Prod.mk.injEq, and_true] using hga i₁ i₂ j₀ j₀
  have hBu : B ∈ unitaryGroup n ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    have hg' : (1 : Matrix m m ℂ) ⊗ₖ (Bᴴ * B) = 1 := by
      rw [← show Aᴴ * A = 1 from mem_unitaryGroup_iff'.mp hAu, mul_kronecker_mul,
        ← conjTranspose_kronecker, ← hU_AB]; exact mem_unitaryGroup_iff'.mp hU
    ext j₁ j₂
    simpa only [kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul, Prod.mk.injEq,
      true_and] using congrFun (congrFun hg' (i₀, j₁)) (i₀, j₂)
  have hneA : ∃ i₁ i₂, A i₁ i₂ ≠ 0 := by
    by_contra h; push Not at h
    have hA0 : A = 0 := Matrix.ext h
    have h1 := congrFun (congrFun (mem_unitaryGroup_iff'.mp hAu) i₀) i₀
    simp [hA0] at h1
  have hneB : ∃ j₁ j₂, B j₁ j₂ ≠ 0 := by
    by_contra h; push Not at h
    have hB0 : B = 0 := Matrix.ext h
    have h1 := congrFun (congrFun (mem_unitaryGroup_iff'.mp hBu) j₀) j₀
    simp [hB0] at h1
  obtain ⟨i₁, i₂, hi⟩ := hneA; obtain ⟨j₁, j₂, hj⟩ := hneB
  have hBm : B ∈ operatorBlockSpan U := by
    rw [show B = (A i₁ i₂)⁻¹ • operatorBlock U i₁ i₂ by
      ext k l; simp [operatorBlock, hU_AB, ← mul_assoc, inv_mul_cancel₀ hi]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i₁, i₂), rfl⟩)
  have hAm : A ∈ operatorBlockSpan (U.reindex (Equiv.prodComm m n) (Equiv.prodComm m n)) := by
    rw [show A = (B j₁ j₂)⁻¹ •
        operatorBlock (U.reindex (Equiv.prodComm m n) (Equiv.prodComm m n)) j₁ j₂ by
      ext k l; simp [operatorBlock, reindex_apply, hU_AB, mul_left_comm, inv_mul_cancel₀ hj]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j₁, j₂), rfl⟩)
  exact ⟨A, B, hAu, hBu, hU_AB, hAm, hBm⟩


/-- Constant two-qubit gate bound for a three-qubit Toffoli guard gate. -/
def toffoliGateBound : ℕ := 6 * (2 ^ 3) ^ 4

/-! ### Site projections, controlled operators, and guard Toffoli gates -/

namespace RankTwo

variable {S : Type} [Fintype S] [DecidableEq S]

/-- Operator on an ambient finite register of qubits. -/
abbrev QubitOp (S : Type) := Matrix (Config (Qudits S 2)) (Config (Qudits S 2)) ℂ

/-- Diagonal projection onto basis state `b` at qubit `s`. -/
def siteProj (s : S) (b : Fin 2) : QubitOp S :=
  diagonal fun σ ↦ if σ s = b then 1 else 0

/-- Diagonal projection onto `|0⟩` on all qubits in `A`. -/
def zeroProj (A : Finset S) : QubitOp S :=
  ctrlProj (X := Qudits S 2) A 0

/-- Control `M` on qubit `c` being in state `|1⟩`. -/
def ctrlOn (c : S) (M : QubitOp S) : QubitOp S :=
  ctrlElem (siteProj c 1) M

/-- Single-qubit Pauli `X` gate. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem pauliX_mem_unitaryGroup : pauliX ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

theorem conjTranspose_mem_supported {D : Finset S} {M : QubitOp S}
    (hM : M ∈ supportedOperators (Qudits S 2) D) :
    Mᴴ ∈ supportedOperators (Qudits S 2) D :=
  star_mem hM

theorem siteProj_isIdempotentElem (s : S) (b : Fin 2) :
    IsIdempotentElem (siteProj s b) := by
  unfold IsIdempotentElem siteProj
  rw [diagonal_mul_diagonal]; congr 1; funext σ; split_ifs <;> simp

omit [DecidableEq S] in
theorem siteProj_conjTranspose (s : S) (b : Fin 2) : (siteProj s b)ᴴ = siteProj s b := by
  unfold siteProj; rw [diagonal_conjTranspose]; congr 1; funext σ
  simp only [Pi.star_apply]; split_ifs <;> simp

omit [DecidableEq S] in
theorem siteProj_add_eq_one (s : S) : siteProj s 0 + siteProj s 1 = 1 := by
  ext σ τ; simp only [siteProj, Matrix.add_apply, diagonal_apply, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h; generalize σ s = b; fin_cases b <;> simp
  · simp [h]

theorem siteProj_mem_supportedOperators (s : S) (b : Fin 2) :
    siteProj s b ∈ supportedOperators (Qudits S 2) {s} := by
  have heq : siteProj s b = ctrlProj (X := Qudits S 2) {s} (fun _ ↦ b) := by
    unfold siteProj ctrlProj; congr 1; funext σ; simp
  rw [heq]; exact ctrlProj_mem_supportedOperators _ _

theorem zeroProj_mem_supportedOperators (A : Finset S) :
    zeroProj A ∈ supportedOperators (Qudits S 2) A :=
  ctrlProj_mem_supportedOperators A 0

theorem zeroProj_insert (s : S) (A : Finset S) :
    zeroProj (insert s A) = zeroProj A * siteProj s 0 := by
  unfold zeroProj siteProj
  rw [ctrlProj_insert]; congr 1; unfold ctrlProj; congr 1; funext σ; simp

theorem zeroProj_mul_of_subset {A B : Finset S} (h : A ⊆ B) :
    zeroProj A * zeroProj B = zeroProj B := by
  unfold zeroProj ctrlProj; rw [diagonal_mul_diagonal]; congr 1; funext σ
  simp only [Pi.zero_apply]
  by_cases hB : ∀ i ∈ B, σ i = 0
  · rw [ite_eq_left hB, mul_one, ite_eq_left fun i hi ↦ hB i (h hi)]
  · rw [ite_eq_right hB, mul_zero]

theorem commute_zeroProj_of_disjoint {D A : Finset S} {M : QubitOp S}
    (hM : M ∈ supportedOperators (Qudits S 2) D) (hDA : Disjoint D A) :
    Commute M (zeroProj A) :=
  commute_of_mem_supportedOperators_of_disjoint hM (zeroProj_mem_supportedOperators A) hDA

theorem commute_siteProj_of_notMem {D : Finset S} {s : S} (b : Fin 2) {M : QubitOp S}
    (hM : M ∈ supportedOperators (Qudits S 2) D) (hs : s ∉ D) :
    Commute (siteProj s b) M :=
  commute_of_mem_supportedOperators_of_disjoint (siteProj_mem_supportedOperators s b) hM
    (Finset.disjoint_singleton_left.mpr hs)

theorem ctrlOn_mem_supportedOperators {c : S} {D : Finset S} {M : QubitOp S}
    (hM : M ∈ supportedOperators (Qudits S 2) D) :
    ctrlOn c M ∈ supportedOperators (Qudits S 2) (insert c D) :=
  add_mem (mul_mem (supportedOperators_mono (Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_self c D)) (siteProj_mem_supportedOperators c 1))
    (supportedOperators_mono (Finset.subset_insert c D) hM))
    (sub_mem (one_mem _) (supportedOperators_mono (Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_self c D)) (siteProj_mem_supportedOperators c 1)))

theorem ctrlOn_conjTranspose {c : S} {M : QubitOp S}
    (hcomm : Commute (siteProj c 1) M) : (ctrlOn c M)ᴴ = ctrlOn c Mᴴ := by
  have hcomm' : Commute (siteProj c 1) Mᴴ := by
    change siteProj c 1 * Mᴴ = Mᴴ * siteProj c 1
    simpa only [conjTranspose_mul, siteProj_conjTranspose] using
      (congrArg conjTranspose hcomm.eq).symm
  simp only [ctrlOn, ctrlElem, conjTranspose_add, conjTranspose_mul, conjTranspose_sub,
    conjTranspose_one, siteProj_conjTranspose, hcomm'.eq]

theorem ctrlOn_mem_unitaryGroup {c : S} {M : QubitOp S}
    (hcomm : Commute (siteProj c 1) M) (hM : M ∈ unitaryGroup (Config (Qudits S 2)) ℂ) :
    ctrlOn c M ∈ unitaryGroup (Config (Qudits S 2)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ctrlOn_conjTranspose hcomm, ctrlOn, ctrlOn,
    ctrlElem_mul (siteProj_isIdempotentElem c 1) hcomm, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff.mp hM, ctrlElem_one]

theorem clean_mul {A : Finset S} {W₁ W₂ T₁ T₂ : QubitOp S}
    (h₁ : W₁ * zeroProj A = T₁ * zeroProj A) (h₂ : W₂ * zeroProj A = T₂ * zeroProj A)
    (hcomm : Commute T₂ (zeroProj A)) :
    (W₁ * W₂) * zeroProj A = (T₁ * T₂) * zeroProj A := by
  calc (W₁ * W₂) * zeroProj A = W₁ * (T₂ * zeroProj A) := by rw [Matrix.mul_assoc, h₂]
    _ = (W₁ * zeroProj A) * T₂ := by rw [hcomm.eq, ← Matrix.mul_assoc]
    _ = (T₁ * T₂) * zeroProj A := by rw [h₁, Matrix.mul_assoc, ← hcomm.eq, ← Matrix.mul_assoc]

theorem clean_mono {A B : Finset S} (hAB : A ⊆ B) {W T : QubitOp S}
    (h : W * zeroProj A = T * zeroProj A) : W * zeroProj B = T * zeroProj B := by
  rw [← zeroProj_mul_of_subset hAB, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

theorem clean_conjTranspose {A : Finset S} {W T : QubitOp S}
    (hW : W ∈ unitaryGroup (Config (Qudits S 2)) ℂ)
    (hT : T ∈ unitaryGroup (Config (Qudits S 2)) ℂ)
    (hcomm : Commute T (zeroProj A)) (h : W * zeroProj A = T * zeroProj A) :
    Wᴴ * zeroProj A = Tᴴ * zeroProj A := by
  have hTT : T * Tᴴ = 1 := mem_unitaryGroup_iff.mp hT
  have hWW : Wᴴ * W = 1 := mem_unitaryGroup_iff'.mp hW
  have hT'T : Tᴴ * T = 1 := mem_unitaryGroup_iff'.mp hT
  have hcomm' : Commute (zeroProj A) Tᴴ := by
    change zeroProj A * Tᴴ = Tᴴ * zeroProj A
    calc zeroProj A * Tᴴ = (Tᴴ * T) * zeroProj A * Tᴴ := by rw [hT'T, Matrix.one_mul]
      _ = Tᴴ * (zeroProj A * T) * Tᴴ := by rw [Matrix.mul_assoc Tᴴ, ← hcomm.eq]
      _ = Tᴴ * zeroProj A := by simp only [Matrix.mul_assoc, hTT, Matrix.mul_one]
  calc Wᴴ * zeroProj A = Wᴴ * (zeroProj A * T * Tᴴ) := by
        rw [Matrix.mul_assoc (zeroProj A), hTT, Matrix.mul_one]
    _ = (Wᴴ * W) * zeroProj A * Tᴴ := by rw [← hcomm.eq, ← h]; simp only [Matrix.mul_assoc]
    _ = Tᴴ * zeroProj A := by rw [hWW, Matrix.one_mul, hcomm'.eq]

theorem isGateProduct_placeAt_one (s : S) {u : Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ unitaryGroup (Fin 2) ℂ) :
    IsGateProduct (Geometry.sitesAndPairs S 1 1) 1 (placeAt (X := Qudits S 2) s u) :=
  IsGateProduct.of_mem_supportedOperators_singleton (X := Qudits S 2)
    (placeAt_mem_unitaryGroup (X := Qudits S 2) (v := s) hu)
    (placeAt_mem_supportedOperators (X := Qudits S 2) s u) 1

theorem isGateProduct_conj_gate {K₁ K₂ : ℕ} {G W : QubitOp S}
    (hG : IsGateProduct (Geometry.sitesAndPairs S 1 1) K₁ G)
    (hW : IsGateProduct (Geometry.sitesAndPairs S 1 1) K₂ W) :
    IsGateProduct (Geometry.sitesAndPairs S 1 1) (K₂ + 2 * K₁) (G * W * G) :=
  ((hG.mul hW).mul hG).mono (by omega)

private theorem fin2_add_one_add_one (a : Fin 2) : a + 1 + 1 = a := by fin_cases a <;> decide

/-- The permutation that flips the guard qubit `g` when qubit `c` is one and qubit `z` has the value
`b`. -/
def guardPerm {c z g : S} (hgc : g ≠ c) (hgz : g ≠ z) (b : Fin 2) :
    Equiv.Perm (Config (Qudits S 2)) where
  toFun σ := if σ c = 1 ∧ σ z = b then Function.update σ g (σ g + 1) else σ
  invFun σ := if σ c = 1 ∧ σ z = b then Function.update σ g (σ g + 1) else σ
  left_inv σ := by
    dsimp only; by_cases h : σ c = 1 ∧ σ z = b
    · rw [ite_eq_left h, Function.update_of_ne hgc.symm, Function.update_of_ne hgz.symm,
        ite_eq_left h, Function.update_idem, Function.update_self, fin2_add_one_add_one,
        Function.update_eq_self]
    · rw [ite_eq_right h, ite_eq_right h]
  right_inv σ := by
    dsimp only; by_cases h : σ c = 1 ∧ σ z = b
    · rw [ite_eq_left h, Function.update_of_ne hgc.symm, Function.update_of_ne hgz.symm,
        ite_eq_left h, Function.update_idem, Function.update_self, fin2_add_one_add_one,
        Function.update_eq_self]
    · rw [ite_eq_right h, ite_eq_right h]

/-- Three-qubit conjunction-guard permutation gate flipping `g` when `c = 1` and `z = b`. -/
def guardGate {c z g : S} (hgc : g ≠ c) (hgz : g ≠ z) (b : Fin 2) : QubitOp S :=
  (guardPerm hgc hgz b).permMatrix ℂ

private theorem guardGate_mem_supportedOperators {c z g : S} (hgc : g ≠ c) (hgz : g ≠ z)
    (b : Fin 2) :
    guardGate hgc hgz b ∈ supportedOperators (Qudits S 2) {c, z, g} := by
  have hone := one_mem (supportedOperators (Qudits S 2) {c, z, g})
  have happly : ∀ x y : Config (Qudits S 2),
      guardGate hgc hgz b x y = (1 : QubitOp S) (guardPerm hgc hgz b x) y := fun x y ↦ by
    simp [guardGate, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Matrix.one_apply]
  have h1 : ∀ x : Config (Qudits S 2), ∀ i ∉ ({c, z, g} : Finset S),
      guardPerm hgc hgz b x i = x i := fun x i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    dsimp [guardPerm]; split_ifs
    · exact Function.update_of_ne hi.2.2 _ _
    · rfl
  have h2 : ∀ x y : Config (Qudits S 2), (∀ j ∈ ({c, z, g} : Finset S), x j = y j) →
      ∀ i ∈ ({c, z, g} : Finset S), guardPerm hgc hgz b x i = guardPerm hgc hgz b y i := by
    intro x y hxy i hi
    dsimp [guardPerm]; rw [hxy c (by simp), hxy z (by simp)]
    split_ifs
    · by_cases hig : i = g
      · subst hig; simp [hxy i hi]
      · simp [Function.update_of_ne hig, hxy i hi]
    · exact hxy i hi
  refine ⟨fun x y ⟨v, hv, hne⟩ ↦ ?_, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
  · rw [happly, apply_eq_zero_of_mem_supportedOperators hone hv (by rwa [h1 x v hv])]
  · rw [happly, happly]
    exact (mem_supportedOperators_iff.mp hone).2 _ _ _ _ (h2 x x' hx) hy
      (fun i hi ↦ by rw [h1 x i hi, hxy i hi]) fun i hi ↦ by rw [h1 x' i hi, hxy' i hi]

theorem isGateProduct_guardGate {c z g : S} (hgc : g ≠ c) (hgz : g ≠ z) (b : Fin 2) :
    IsGateProduct (Geometry.sitesAndPairs S 1 1) toffoliGateBound (guardGate hgc hgz b) := by
  have h := IsGateProduct.sitesAndPairs_of_mem_supportedOperators (X := Qudits S 2)
    1 1 ⟨g, by simp⟩ (Equiv.Perm.permMatrix_mem_unitaryGroup _)
    (guardGate_mem_supportedOperators hgc hgz b)
  refine h.mono ?_
  rw [mul_one, toffoliGateBound]
  refine (unitaryGateCount_le fun _ ↦ by simp).trans ?_
  simp only [Qudits, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hcard : ({c, z, g} : Finset S).card ≤ 3 := Finset.card_le_three
  gcongr

private theorem guardGate_mul_mul_apply {c z g : S} (hgc : g ≠ c) (hgz : g ≠ z) (b : Fin 2)
    (M : QubitOp S) (x y : Config (Qudits S 2)) :
    (guardGate hgc hgz b * M * guardGate hgc hgz b) x y =
      M (guardPerm hgc hgz b x) (guardPerm hgc hgz b y) := by
  let σ := guardPerm hgc hgz b
  have hinv : ∀ u, σ (σ u) = u := fun u ↦ σ.left_inv u
  have happly : ∀ u v, guardGate hgc hgz b u v = if σ u = v then 1 else 0 := fun u v ↦ by
    simp [guardGate, σ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hL : (guardGate hgc hgz b * M) x = fun w ↦ M (σ x) w := by
    funext w; rw [Matrix.mul_apply]
    simp only [happly, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Matrix.mul_apply]; simp only [hL, happly, mul_ite, mul_one, mul_zero]
  have hiff : ∀ w, σ w = y ↔ w = σ y := fun w ↦
    ⟨fun h ↦ by rw [← h, hinv], fun h ↦ by rw [h, hinv]⟩
  simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl

/-- **Conjunction-guard conjugation.** Computing `g = (c = 1 ∧ z = b)` by a Toffoli
gate, running a clean `g`-controlled implementation of `M`, and uncomputing `g`
cleanly implements `M` controlled by `c = 1 ∧ z = b`.

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, §3. -/
theorem guardGate_conj_ctrlOn_clean {c z g : S} (hgc : g ≠ c) (hgz : g ≠ z)
    (b : Fin 2) {D A : Finset S}
    (hcD : c ∉ D) (hzD : z ∉ D) (hgD : g ∉ D) (hcA : c ∉ A) (hzA : z ∉ A) (hgA : g ∉ A)
    {M W : QubitOp S} (hM : M ∈ supportedOperators (Qudits S 2) D)
    (hW : W * zeroProj A = ctrlOn g M * zeroProj A) :
    (guardGate hgc hgz b * W * guardGate hgc hgz b) * zeroProj (insert g A) =
      ctrlElem (siteProj c 1 * siteProj z b) M * zeroProj (insert g A) := by
  let G := guardGate hgc hgz b
  have hG_comm : Commute G (zeroProj A) :=
    commute_zeroProj_of_disjoint (guardGate_mem_supportedOperators hgc hgz b)
      (by simp [hcA, hzA, hgA])
  have hz_comm : Commute (zeroProj A) (siteProj g 0) :=
    commute_of_mem_supportedOperators_of_disjoint (zeroProj_mem_supportedOperators A)
      (siteProj_mem_supportedOperators g 0) (Finset.disjoint_singleton_right.mpr hgA)
  have hstep : (G * W * G) * (zeroProj A * siteProj g 0) =
      (G * ctrlOn g M * G * siteProj g 0) * zeroProj A := by
    calc (G * W * G) * (zeroProj A * siteProj g 0)
        = G * (W * zeroProj A) * G * siteProj g 0 := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc G (zeroProj A), hG_comm.eq]
          simp only [Matrix.mul_assoc]
      _ = G * ctrlOn g M * (zeroProj A * G) * siteProj g 0 := by
          rw [hW]; simp only [Matrix.mul_assoc]
      _ = G * ctrlOn g M * G * (zeroProj A * siteProj g 0) := by
          rw [← hG_comm.eq]; simp only [Matrix.mul_assoc]
      _ = (G * ctrlOn g M * G * siteProj g 0) * zeroProj A := by
          rw [hz_comm.eq]; simp only [Matrix.mul_assoc]
  rw [zeroProj_insert, hstep]
  have hcore : G * ctrlOn g M * G * siteProj g 0 =
      ctrlElem (siteProj c 1 * siteProj z b) M * siteProj g 0 := by
    have hRHS_p : siteProj c 1 * siteProj z b =
        diagonal fun u : Config (Qudits S 2) ↦ if u c = 1 ∧ u z = b then (1 : ℂ) else 0 := by
      unfold siteProj; rw [diagonal_mul_diagonal]; congr 1; funext u
      by_cases h1 : u c = 1 <;> by_cases h2 : u z = b <;> simp [h1, h2]
    have hctrl_apply : ∀ (p : Config (Qudits S 2) → ℂ) (u v : Config (Qudits S 2)),
        ctrlElem (diagonal p) M u v = p u * M u v + (1 - p u) * (if u = v then 1 else 0) :=
      fun p u v ↦ by
        simp only [ctrlElem, Matrix.add_apply, Matrix.sub_apply, diagonal_mul, Matrix.one_apply,
          diagonal_apply]
        by_cases huv : u = v <;> simp [huv]
    ext x y
    change (G * ctrlOn g M * G *
        diagonal (fun σ : Config (Qudits S 2) ↦ if σ g = 0 then (1 : ℂ) else 0)) x y =
      (ctrlElem (siteProj c 1 * siteProj z b) M *
        diagonal (fun σ : Config (Qudits S 2) ↦ if σ g = 0 then (1 : ℂ) else 0)) x y
    rw [mul_diagonal, mul_diagonal]
    by_cases hyg : y g = 0
    · simp only [hyg, ↓reduceIte, mul_one]
      rw [guardGate_mul_mul_apply, ctrlOn, siteProj, hctrl_apply, hRHS_p, hctrl_apply]
      set σ := guardPerm hgc hgz b
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hσ_eq : (σ x = σ y) ↔ (x = y) := σ.injective.eq_iff
      have hσ_ne : ∀ u s, s ≠ g → σ u s = u s := fun u s hs ↦ by
        dsimp [σ, guardPerm]; split_ifs
        · exact Function.update_of_ne hs _ _
        · rfl
      have hσ_g : ∀ u, σ u g = if u c = 1 ∧ u z = b then u g + 1 else u g := fun u ↦ by
        dsimp [σ, guardPerm]; split_ifs <;> simp
      by_cases hx : x c = 1 ∧ x z = b
      · by_cases hxg : x g = 0
        · have hσxg : σ x g = 1 := by simp [hσ_g, hx, hxg]
          simp only [hx, and_self, hσxg, ↓reduceIte, one_mul, sub_self, zero_mul, add_zero]
          by_cases hy : y c = 1 ∧ y z = b
          · have hσyg : σ y g = 1 := by simp [hσ_g, hy, hyg]
            by_cases hout : ∀ v ∉ D, x v = y v
            · exact (mem_supportedOperators_iff.mp hM).2 (σ x) (σ y) x y
                (fun v hv ↦ hσ_ne x v fun h ↦ hgD (h ▸ hv))
                (fun v hv ↦ hσ_ne y v fun h ↦ hgD (h ▸ hv))
                (fun v hv ↦ by
                  by_cases hvg : v = g
                  · subst hvg; rw [hσxg, hσyg]
                  · rw [hσ_ne x v hvg, hσ_ne y v hvg, hout v hv])
                hout
            · push Not at hout; obtain ⟨v, hvD, hxyv⟩ := hout
              have hne : σ x v ≠ σ y v := by
                by_cases hvg : v = g
                · exact absurd (by rw [hvg, hxg, hyg]) hxyv
                · rwa [hσ_ne x v hvg, hσ_ne y v hvg]
              rw [(mem_supportedOperators_iff.mp hM).1 (σ x) (σ y) ⟨v, hvD, hne⟩,
                (mem_supportedOperators_iff.mp hM).1 x y ⟨v, hvD, hxyv⟩]
          · have hneq : ∃ v, v ∉ D ∧ x v ≠ y v ∧ σ x v ≠ σ y v := by
              by_cases h1 : x c = y c
              · refine ⟨z, hzD, fun h2 ↦ hy ⟨h1 ▸ hx.1, h2 ▸ hx.2⟩, ?_⟩
                rw [hσ_ne x z hgz.symm, hσ_ne y z hgz.symm]
                exact fun h2 ↦ hy ⟨h1 ▸ hx.1, h2 ▸ hx.2⟩
              · exact ⟨c, hcD, h1, by rwa [hσ_ne x c hgc.symm, hσ_ne y c hgc.symm]⟩
            obtain ⟨v, hvD, hne1, hne2⟩ := hneq
            rw [(mem_supportedOperators_iff.mp hM).1 (σ x) (σ y) ⟨v, hvD, hne2⟩,
              (mem_supportedOperators_iff.mp hM).1 x y ⟨v, hvD, hne1⟩]
        · have hxg1 : x g = 1 := Fin.eq_one_of_ne_zero _ hxg
          have hσxg : σ x g = 0 := by simp [hσ_g, hx, hxg1]
          have hxy_ne : x ≠ y := fun h ↦ by
            rw [h] at hxg1; exact h10 (hxg1.symm.trans hyg)
          simp only [hx, and_self, hσxg, hσ_eq, hxy_ne, h01, ↓reduceIte, zero_mul, mul_zero,
            one_mul, sub_self, add_zero]
          exact ((mem_supportedOperators_iff.mp hM).1 x y
            ⟨g, hgD, by rw [hxg1, hyg]; exact h10⟩).symm
      · by_cases hxg : x g = 0
        · have hσxg : σ x g = 0 := by simp [hσ_g, hx, hxg]
          simp only [hx, hσxg, hσ_eq, h01, ↓reduceIte, zero_mul, sub_zero, one_mul, zero_add]
        · have hxg1 : x g = 1 := Fin.eq_one_of_ne_zero _ hxg
          have hσxg : σ x g = 1 := by simp [hσ_g, hx, hxg1]
          have hxy_ne : x ≠ y := fun h ↦ by
            rw [h] at hxg1; exact h10 (hxg1.symm.trans hyg)
          simp only [hx, hσxg, hxy_ne, ↓reduceIte, one_mul, sub_self, zero_mul, mul_zero, add_zero]
          by_cases hy : y c = 1 ∧ y z = b
          · have hneq : ∃ v, v ∉ D ∧ σ x v ≠ σ y v := by
              by_cases h1 : x c = 1
              · refine ⟨z, hzD, ?_⟩; rw [hσ_ne x z hgz.symm, hσ_ne y z hgz.symm]
                exact fun h2 ↦ hx ⟨h1, h2.trans hy.2⟩
              · refine ⟨c, hcD, ?_⟩; rw [hσ_ne x c hgc.symm, hσ_ne y c hgc.symm]
                exact fun h2 ↦ h1 (h2.trans hy.1)
            obtain ⟨v, hvD, hne⟩ := hneq
            exact (mem_supportedOperators_iff.mp hM).1 (σ x) (σ y) ⟨v, hvD, hne⟩
          · have hσyg : σ y g = 0 := by simp [hσ_g, hy, hyg]
            exact (mem_supportedOperators_iff.mp hM).1 (σ x) (σ y)
              ⟨g, hgD, by rw [hσxg, hσyg]; exact h10⟩
    · simp only [hyg, ↓reduceIte, mul_zero]
  rw [hcore, Matrix.mul_assoc, ← hz_comm.eq]


end RankTwo

end MPUCircuit

end
