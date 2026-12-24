/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.OperatorMPOFromCutRank
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalIntervalTransport
public import QICLean.ManyBody.Sites.Placement.Basic
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Fintype.BigOperators

/-!
# Sharp bond-one middle family for ALVV Proposition 5.7

This module establishes the positive side (`B = 1`) of the sharp `B = 1` versus `B ≥ 2`
dichotomy for the middle-factor bond bound of ALVV, arXiv:1602.08828v2, Proposition 5.7
(`prop:Cheby-AGSP-eff`, lines 1311–1333); see `docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`.

When the core operator `Mcore` on `K = [a + 2 * ell, b + 1)` has open-boundary matrix product
bond dimension `1`, it factors as a scalar multiple of a single-site product operator. Every
exterior bulk term and every two-local window term is supported outside the strict interior
`Z = [a + 2 * ell + 1, b)`, so the full Hamiltonian takes the bipartite form
`H_ext ⊗ 1_Z + H_mid ⊗ P_Z` across `Zᶜ | Z` with `P_Z` a single-site product operator. Any
polynomial of degree at most `k` therefore expands as a sum of at most `k + 1` tensor products
`Y_r ⊗ P_Z ^ r`. Expanding each `Y_r` in matrix units on the collar `J \ Z` yields a common
middle family on `J = [a + ell, b + ell + 1)` of size `(k + 1) * q ^ (2 * |J \ Z|) ≤ D ^ 2`
whose members are single-site product operators, hence have exact open-boundary MPO bond
dimension `1 = 1 ^ k` without the `+ 2` additive term.

## Main definitions

* `TNLean.MPS.AreaLaw.singleSiteProductOp`: the tensor product of a family of single-site
  operators on a finite site set.

## Main results

* `TNLean.MPS.AreaLaw.exists_singleSiteProductOp_of_isOpenMPS_one`: every bond-one open-boundary
  MPO factors as a scalar multiple of a single-site product operator.
* `TNLean.MPS.AreaLaw.isOpenMPS_one_singleSiteProductOp`: every single-site product operator has
  open-boundary MPO bond dimension `1`.
* `TNLean.MPS.AreaLaw.exists_common_physical_aeval_mpo_family_fin_bond_one`: under the hypotheses
  of `exists_common_physical_aeval_mpo_family_fin` with `B = 1`, the common middle family achieves
  exact open-boundary bond dimension `1` and size at most `D ^ 2`.
* `TNLean.MPS.AreaLaw.exists_common_physical_aeval_periodic_family_fin_bond_one`: identity-cap
  trace-chain presentation of the same bond-one common middle family at virtual dimension `1`.
-/

@[expose] public section

open ManyBody (interval mem_interval)
open Matrix
open scoped BigOperators Kronecker Matrix

noncomputable section

namespace TNLean.MPS.AreaLaw

/-! ## Single-site product operators and bond-one characterization -/

/-- The tensor product of single-site operators `O v` across a finite set of sites `V`. -/
def singleSiteProductOp {V : Type*} [Fintype V] {q : ℕ}
    (O : V → Matrix (Fin q) (Fin q) ℂ) :
    Matrix (V → Fin q) (V → Fin q) ℂ :=
  fun σ τ ↦ ∏ v : V, O v (σ v) (τ v)

/-- The single-site product of identity matrices is the identity matrix. -/
theorem singleSiteProductOp_one {V : Type*} [Fintype V] {q : ℕ} :
    singleSiteProductOp (fun _ : V ↦ (1 : Matrix (Fin q) (Fin q) ℂ)) = 1 := by
  classical
  ext σ τ
  simp only [singleSiteProductOp, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨v, hv⟩ : ∃ v : V, σ v ≠ τ v := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

/-- Single-site product operators multiply site-by-site. -/
theorem singleSiteProductOp_mul {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (O₁ O₂ : V → Matrix (Fin q) (Fin q) ℂ) :
    singleSiteProductOp O₁ * singleSiteProductOp O₂ =
      singleSiteProductOp (fun v ↦ O₁ v * O₂ v) := by
  ext σ τ
  simp only [Matrix.mul_apply, singleSiteProductOp]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Finset.prod_mul_distrib]

/-- Powers of a single-site product operator act site-by-site. -/
theorem singleSiteProductOp_pow {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (O : V → Matrix (Fin q) (Fin q) ℂ) (r : ℕ) :
    singleSiteProductOp O ^ r = singleSiteProductOp (fun v ↦ O v ^ r) := by
  induction r with
  | zero =>
    simpa only [pow_zero] using singleSiteProductOp_one.symm
  | succ r ih =>
    rw [pow_succ, ih, singleSiteProductOp_mul]
    simp only [pow_succ]

/-- Every open-boundary matrix product operator of bond dimension `1` factors as a scalar multiple
of a single-site product operator. Supporting the `B = 1` case of ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1311–1333. -/
theorem exists_singleSiteProductOp_of_isOpenMPS_one {N q : ℕ}
    (M : Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ)
    (hM : IsOpenMPS N (q * q) 1 (fun w ↦ M
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2))) :
    ∃ (c : ℂ) (O : Fin N → Matrix (Fin q) (Fin q) ℂ), M = c • singleSiteProductOp O := by
  obtain ⟨A, c, _hA, hcoeff⟩ := hM
  by_cases hzero : ∃ k : Fin (N + 1), A.bondDim k = 0
  · obtain ⟨k₀, hk₀⟩ := hzero
    refine ⟨0, fun _ ↦ 1, ?_⟩
    rw [zero_smul]
    ext σ τ
    let w : Fin N → Fin (q * q) := fun v ↦ finProdFinEquiv (σ v, τ v)
    have hw := hcoeff w
    dsimp only at hw
    have hσ : (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1) = σ := by
      funext v; simp [w]
    have hτ : (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2) = τ := by
      funext v; simp [w]
    rw [hσ, hτ, OBCChainTensor.coeff_eq_sum_path] at hw
    have hempty : IsEmpty ((k : Fin (N + 1)) → Fin (A.bondDim k)) :=
      ⟨fun α ↦ Fin.elim0 (hk₀ ▸ α k₀)⟩
    simp only [hw, Fintype.sum_empty, mul_zero, Matrix.zero_apply]
  · push Not at hzero
    have hdim : ∀ k : Fin (N + 1), A.bondDim k = 1 := fun k ↦
      le_antisymm (A.bondDim_le k) (Nat.pos_of_ne_zero (hzero k))
    let p₀ : (k : Fin (N + 1)) → Fin (A.bondDim k) :=
      fun k ↦ ⟨0, Nat.pos_of_ne_zero (hzero k)⟩
    let O : Fin N → Matrix (Fin q) (Fin q) ℂ := fun k a b ↦
      A.tensor k (finProdFinEquiv (a, b)) (p₀ k.castSucc) (p₀ k.succ)
    refine ⟨c, O, ?_⟩
    ext σ τ
    let w : Fin N → Fin (q * q) := fun v ↦ finProdFinEquiv (σ v, τ v)
    have hw := hcoeff w
    dsimp only at hw
    have hσ : (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1) = σ := by
      funext v; simp [w]
    have hτ : (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2) = τ := by
      funext v; simp [w]
    rw [hσ, hτ, OBCChainTensor.coeff_eq_sum_path] at hw
    have huniq : ∀ α : (k : Fin (N + 1)) → Fin (A.bondDim k), α = p₀ := fun α ↦ by
      funext k
      apply Fin.ext
      have h1 := (α k).isLt
      have h2 := hdim k
      dsimp [p₀]
      omega
    rw [hw, Finset.sum_eq_single p₀]
    · rfl
    · intro α _ hα
      exact absurd (huniq α) hα
    · intro h
      exact absurd (Finset.mem_univ p₀) h

/-- Every single-site product operator on `Fin N` has open-boundary matrix product bond dimension
`1`. Supporting the `B = 1` case of ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333. -/
theorem isOpenMPS_one_singleSiteProductOp {N q : ℕ}
    (O : Fin N → Matrix (Fin q) (Fin q) ℂ) :
    IsOpenMPS N (q * q) 1 (fun w ↦ singleSiteProductOp O
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) := by
  let A : OBCChainTensor (q * q) (max 1 1) N :=
    { bondDim := fun _ ↦ 1
      bondDim_le := fun _ ↦ le_rfl
      left_dim := rfl
      right_dim := rfl
      tensor := fun k p _ _ ↦
        O k ((finProdFinEquiv (m := q) (n := q)).symm p).1
          ((finProdFinEquiv (m := q) (n := q)).symm p).2 }
  refine ⟨A, 1, fun _ _ _ ↦ le_rfl, fun w ↦ ?_⟩
  rw [one_mul, OBCChainTensor.coeff_eq_sum_path]
  let p₀ : (k : Fin (N + 1)) → Fin (A.bondDim k) := fun _ ↦ ⟨0, Nat.one_pos⟩
  rw [Finset.sum_eq_single p₀]
  · rfl
  · intro α _ hα
    exact absurd (funext fun k ↦ Subsingleton.elim (α k) (p₀ k)) hα
  · intro h
    exact absurd (Finset.mem_univ p₀) h

/-- Every single-site product operator on a set of sites enumerated by `Fin N` has open-boundary
matrix product bond dimension `1`. -/
private theorem isOpenMPS_one_singleSiteProductOp_equiv {N q : ℕ} {V : Type*} [Fintype V]
    (e : Fin N ≃ V) (O : V → Matrix (Fin q) (Fin q) ℂ) :
    IsOpenMPS N (q * q) 1 (fun w ↦ singleSiteProductOp O
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (e.symm v))).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (e.symm v))).2)) := by
  convert isOpenMPS_one_singleSiteProductOp fun u ↦ O (e u) using 2 with w
  exact (Fintype.prod_equiv e _ _ fun u ↦ by simp).symm

/-! ## Polynomial expansion of `A ⊗ 1 + B ⊗ C` -/

private theorem pow_kronecker_one_add_kronecker {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A B : Matrix α α ℂ) (C : Matrix β β ℂ) (m : ℕ) :
    ∃ Y : Fin (m + 1) → Matrix α α ℂ,
      (A ⊗ₖ (1 : Matrix β β ℂ) + B ⊗ₖ C) ^ m =
        ∑ r : Fin (m + 1), Y r ⊗ₖ (C ^ r.val) := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ 1, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨Y, hY⟩ := ih
    let Y₁ : Fin (m + 2) → Matrix α α ℂ := fun r ↦
      if h : r.val < m + 1 then Y ⟨r.val, h⟩ * A else 0
    let Y₂ : Fin (m + 2) → Matrix α α ℂ := fun r ↦
      if h : 0 < r.val then Y ⟨r.val - 1, by omega⟩ * B else 0
    refine ⟨fun r ↦ Y₁ r + Y₂ r, ?_⟩
    have hsum1 : ∑ r : Fin (m + 2), Y₁ r ⊗ₖ (C ^ r.val) =
        ∑ r : Fin (m + 1), (Y r * A) ⊗ₖ (C ^ r.val) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : Y₁ (Fin.last (m + 1)) = 0 := by simp [Y₁]
      rw [hlast, Matrix.zero_kronecker, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [Y₁, Nat.le_of_lt_succ r.isLt]
    have hsum2 : ∑ r : Fin (m + 2), Y₂ r ⊗ₖ (C ^ r.val) =
        ∑ r : Fin (m + 1), (Y r * B) ⊗ₖ (C ^ (r.val + 1)) := by
      rw [Fin.sum_univ_succ]
      have hzero : Y₂ 0 = 0 := by simp [Y₂]
      rw [hzero, Matrix.zero_kronecker, zero_add]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [Y₂]
    calc
      (A ⊗ₖ (1 : Matrix β β ℂ) + B ⊗ₖ C) ^ (m + 1)
          = (∑ r : Fin (m + 1), Y r ⊗ₖ (C ^ r.val)) * (A ⊗ₖ 1 + B ⊗ₖ C) := by
            rw [pow_succ, hY]
      _ = (∑ r : Fin (m + 1), (Y r * A) ⊗ₖ (C ^ r.val)) +
            (∑ r : Fin (m + 1), (Y r * B) ⊗ₖ (C ^ (r.val + 1))) := by
          rw [Matrix.mul_add, Finset.sum_mul, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Matrix.mul_kronecker_mul, ← pow_succ]
      _ = (∑ r : Fin (m + 2), Y₁ r ⊗ₖ (C ^ r.val)) +
            (∑ r : Fin (m + 2), Y₂ r ⊗ₖ (C ^ r.val)) := by
          rw [hsum1, hsum2]
      _ = ∑ r : Fin (m + 2), (Y₁ r + Y₂ r) ⊗ₖ (C ^ r.val) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Matrix.add_kronecker]

private theorem aeval_kronecker_one_add_kronecker {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A B : Matrix α α ℂ) (C : Matrix β β ℂ) {k : ℕ}
    (P : Polynomial ℂ) (hP : P.natDegree ≤ k) :
    ∃ Y : Fin (k + 1) → Matrix α α ℂ,
      Polynomial.aeval (A ⊗ₖ (1 : Matrix β β ℂ) + B ⊗ₖ C) P =
        ∑ r : Fin (k + 1), Y r ⊗ₖ (C ^ r.val) := by
  have hpow (m : Fin (k + 1)) := pow_kronecker_one_add_kronecker A B C m.val
  choose Ym hYm using hpow
  let Y : Fin (k + 1) → Matrix α α ℂ := fun r ↦
    ∑ m : Fin (k + 1),
      if h : r.val ≤ m.val then P.coeff m.val • Ym m ⟨r.val, by omega⟩ else 0
  refine ⟨Y, ?_⟩
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_range]
  have hterm (m : Fin (k + 1)) :
      P.coeff m.val • (A ⊗ₖ (1 : Matrix β β ℂ) + B ⊗ₖ C) ^ m.val =
        ∑ r : Fin (k + 1),
          (if h : r.val ≤ m.val then P.coeff m.val • Ym m ⟨r.val, by omega⟩ else 0) ⊗ₖ
            (C ^ r.val) := by
    rw [hYm m, Finset.smul_sum]
    have hsplit :
        ∑ r : Fin (k + 1),
          (if h : r.val ≤ m.val then P.coeff m.val • Ym m ⟨r.val, by omega⟩ else 0) ⊗ₖ
            (C ^ r.val) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ r.val ≤ m.val),
            (if h : r.val ≤ m.val then P.coeff m.val • Ym m ⟨r.val, by omega⟩ else 0) ⊗ₖ
              (C ^ r.val) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun r : Fin (k + 1) ↦ r.val ≤ m.val)]
      have hzero :
          ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ ¬r.val ≤ m.val),
            (if h : r.val ≤ m.val then P.coeff m.val • Ym m ⟨r.val, by omega⟩ else 0) ⊗ₖ
              (C ^ r.val) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hnot : ¬r.val ≤ m.val := (Finset.mem_filter.mp hr).2
        simp [hnot]
      rw [hzero, add_zero]
    rw [hsplit]
    symm
    refine Finset.sum_bij (fun r hr ↦ (⟨r.val, by
        have hle := (Finset.mem_filter.mp hr).2; omega⟩ : Fin (m.val + 1))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ _ r₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro r _
      have hr : r.val < m.val + 1 := r.isLt
      have hm : m.val < k + 1 := m.isLt
      exact ⟨⟨r.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, show r.val ≤ m.val by omega⟩, rfl⟩
    · intro r hr
      have hle : r.val ≤ m.val := (Finset.mem_filter.mp hr).2
      simp only [dite_eq_left hle, Matrix.smul_kronecker]
  calc
    ∑ m : Fin (k + 1), P.coeff m.val • (A ⊗ₖ (1 : Matrix β β ℂ) + B ⊗ₖ C) ^ m.val
        = ∑ m : Fin (k + 1), ∑ r : Fin (k + 1),
            (if h : r.val ≤ m.val then P.coeff m.val • Ym m ⟨r.val, by omega⟩ else 0) ⊗ₖ
              (C ^ r.val) := Finset.sum_congr rfl fun m _ ↦ hterm m
    _ = ∑ r : Fin (k + 1), ∑ m : Fin (k + 1),
            (if h : r.val ≤ m.val then P.coeff m.val • Ym m ⟨r.val, by omega⟩ else 0) ⊗ₖ
              (C ^ r.val) := Finset.sum_comm
    _ = ∑ r : Fin (k + 1), Y r ⊗ₖ (C ^ r.val) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp only [Y, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

/-! ## Common bond-one middle family on the prescribed interval -/

private theorem card_collar_sdiff_strict_core_le {L a b ell : ℕ}
    (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ L - 1) (hell : 1 ≤ ell) :
    (interval L (a + ell) (b + ell + 1) \ interval L (a + 2 * ell + 1) b).card ≤
      2 * ell + 2 := by
  have hsub :
      interval L (a + ell) (b + ell + 1) \ interval L (a + 2 * ell + 1) b ⊆
        interval L (a + ell) (a + 2 * ell + 1) ∪ interval L b (b + ell + 1) := by
    intro v hv
    rw [Finset.mem_sdiff, mem_interval, mem_interval] at hv
    rw [Finset.mem_union, mem_interval, mem_interval]
    omega
  have h1 : (interval L (a + ell) (a + 2 * ell + 1)).card ≤ ell + 1 := by
    have he := (intervalShiftOrderIso
      (show a + ell ≤ a + 2 * ell + 1 by omega)
      (show a + 2 * ell + 1 ≤ L by omega)).toEquiv
    have hc : (interval L (a + ell) (a + 2 * ell + 1)).card = (a + 2 * ell + 1) - (a + ell) := by
      simpa only [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr he).symm
    omega
  have h2 : (interval L b (b + ell + 1)).card ≤ ell + 1 := by
    have he := (intervalShiftOrderIso
      (show b ≤ b + ell + 1 by omega)
      (show b + ell + 1 ≤ L by omega)).toEquiv
    have hc : (interval L b (b + ell + 1)).card = (b + ell + 1) - b := by
      simpa only [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr he).symm
    omega
  calc
    (interval L (a + ell) (b + ell + 1) \ interval L (a + 2 * ell + 1) b).card
        ≤ (interval L (a + ell) (a + 2 * ell + 1) ∪ interval L b (b + ell + 1)).card :=
          Finset.card_le_card hsub
    _ ≤ (interval L (a + ell) (a + 2 * ell + 1)).card +
          (interval L b (b + ell + 1)).card := Finset.card_union_le _ _
    _ ≤ (ell + 1) + (ell + 1) := Nat.add_le_add h1 h2
    _ = 2 * ell + 2 := by omega

private theorem bond_one_family_card_le_square {q ell k : ℕ}
    (hell : 1 ≤ ell) (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (k + 1) * q ^ (4 * ell + 4) ≤ ((q * k) ^ (18 * ell + 2 * (k / ell))) ^ 2 := by
  have hqk : 2 ≤ q * k := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul hq hk
  have hk1 : k + 1 ≤ q * k := by
    calc
      k + 1 ≤ 2 * k := by omega
      _ ≤ q * k := Nat.mul_le_mul_right k hq
  have hqle : q ≤ q * k := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left q hk
  calc
    (k + 1) * q ^ (4 * ell + 4)
        ≤ (q * k) ^ 1 * (q * k) ^ (4 * ell + 4) := by
          rw [pow_one]
          exact Nat.mul_le_mul hk1 (Nat.pow_le_pow_left hqle _)
    _ = (q * k) ^ (4 * ell + 5) := by
          rw [← pow_add]
          congr 1
          omega
    _ ≤ (q * k) ^ ((18 * ell + 2 * (k / ell)) * 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
    _ = ((q * k) ^ (18 * ell + 2 * (k / ell))) ^ 2 := by
          rw [pow_mul]

/-- Placing a scalar multiple of a single-site product operator on a set of sites gives the product
operator with identity factors at the other sites. -/
private theorem place_placeAlong_smul_singleSiteProductOp {L m q : ℕ} {S : Finset (Fin L)}
    (e : Fin m ≃ S) (c : ℂ) (O : Fin m → Matrix (Fin q) (Fin q) ℂ) :
    ManyBody.place (X := fun _ ↦ Fin q) S
        (ManyBody.placeAlong (X := fun _ ↦ Fin q) e.toEmbedding (c • singleSiteProductOp O)) =
      c • singleSiteProductOp fun v ↦ if hv : v ∈ S then O (e.symm ⟨v, hv⟩) else 1 := by
  let Ofull : Fin L → Matrix (Fin q) (Fin q) ℂ := fun v ↦
    if hv : v ∈ S then O (e.symm ⟨v, hv⟩) else 1
  change _ = c • singleSiteProductOp Ofull
  ext σ τ
  simp only [Matrix.smul_apply, smul_eq_mul, singleSiteProductOp]
  rw [ManyBody.place_apply]
  by_cases hmatch : ∀ v : Fin L, v ∉ S → σ v = τ v
  · rw [ite_eq_left hmatch]
    have hplace : ManyBody.placeAlong (X := fun _ : ↥S ↦ Fin q)
        e.toEmbedding (c • singleSiteProductOp O)
        (fun v : S ↦ σ v.val) (fun v : S ↦ τ v.val) =
        (c • singleSiteProductOp O) (fun u ↦ σ (e u)) (fun u ↦ τ (e u)) := by
      rw [ManyBody.placeAlong_apply]
      have hall : ∀ v : S,
          (∀ u, e.toEmbedding u ≠ v) → σ v.val = τ v.val :=
        fun v hv ↦ absurd (e.apply_symm_apply v) (hv (e.symm v))
      rw [ite_eq_left hall]
      rfl
    rw [hplace, Matrix.smul_apply, smul_eq_mul, singleSiteProductOp]
    congr 1
    rw [← Finset.prod_mul_prod_compl S (fun v : Fin L ↦ Ofull v (σ v) (τ v))]
    have hout : ∏ v ∈ Sᶜ, Ofull v (σ v) (τ v) = 1 := by
      refine Finset.prod_eq_one fun v hv ↦ ?_
      have hv' : v ∉ S := Finset.mem_compl.mp hv
      simp [Ofull, hv', hmatch v hv']
    rw [hout, mul_one, ← Finset.prod_coe_sort S (fun v : Fin L ↦ Ofull v (σ v) (τ v))]
    refine Fintype.prod_equiv e _ _ fun u ↦ ?_
    simp [Ofull]
  · rw [ite_eq_right hmatch]
    push Not at hmatch
    obtain ⟨v₀, hv₀, hne⟩ := hmatch
    have hzero : ∏ v : Fin L, Ofull v (σ v) (τ v) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [Ofull, hv₀, hne])
    rw [hzero, mul_zero]

/-- The coordinates of a configuration outside and inside the set `Z`. -/
private abbrev outInEquiv {L : ℕ} (q : ℕ) (Z : Finset (Fin L)) :
    (Fin L → Fin q) ≃ (({v : Fin L // v ∉ Z} → Fin q) × (Z → Fin q)) :=
  (ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) Z).trans (Equiv.prodComm _ _)

/-- An operator supported outside `Z` acts as the identity on the sites of `Z`. -/
private theorem exists_reindex_eq_kronecker_one {L q : ℕ} (q0 : Fin q) {Z : Finset (Fin L)}
    {H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ} (hH : ManyBody.IsSupportedOn H Zᶜ) :
    ∃ A : Matrix ({v : Fin L // v ∉ Z} → Fin q) ({v : Fin L // v ∉ Z} → Fin q) ℂ,
      H.reindex (outInEquiv q Z) (outInEquiv q Z) =
        A ⊗ₖ (1 : Matrix (Z → Fin q) (Z → Fin q) ℂ) := by
  let eZ := outInEquiv q Z
  let Aext : Matrix ({v : Fin L // v ∉ Z} → Fin q) ({v : Fin L // v ∉ Z} → Fin q) ℂ :=
    fun σL τL ↦ H (eZ.symm (σL, fun _ ↦ q0)) (eZ.symm (τL, fun _ ↦ q0))
  refine ⟨Aext, ?_⟩
  ext ⟨σL, σZ⟩ ⟨τL, τZ⟩
  change H (eZ.symm (σL, σZ)) (eZ.symm (τL, τZ)) =
    Aext σL τL * (1 : Matrix (Z → Fin q) (Z → Fin q) ℂ) σZ τZ
  rw [Matrix.one_apply]
  by_cases hσZ : σZ = τZ
  · subst hσZ
    rw [ite_eq_left rfl, mul_one]
    refine hH.2 _ _ _ _ ?_ ?_ ?_ ?_
    · intro v hv
      have hvZ : v ∉ Z := Finset.mem_compl.mp hv
      simp [eZ, ManyBody.cutEquiv, hvZ]
    · intro v hv
      have hvZ : v ∉ Z := Finset.mem_compl.mp hv
      simp [eZ, ManyBody.cutEquiv, hvZ]
    · intro v hv
      have hvZ : v ∈ Z := by simpa using hv
      simp [eZ, ManyBody.cutEquiv, hvZ]
    · intro v hv
      have hvZ : v ∈ Z := by simpa using hv
      simp [eZ, ManyBody.cutEquiv, hvZ]
  · rw [ite_eq_right hσZ, mul_zero]
    obtain ⟨v, hvne⟩ := Function.ne_iff.mp hσZ
    refine hH.1 _ _ ⟨v.val, by simp [v.property], ?_⟩
    simpa [eZ, ManyBody.cutEquiv, v.property] using hvne

/-- A single-site product operator factors across the cut between `Z` and its complement. -/
private theorem reindex_smul_singleSiteProductOp {L q : ℕ} (c : ℂ)
    (O : Fin L → Matrix (Fin q) (Fin q) ℂ) (Z : Finset (Fin L)) :
    (c • singleSiteProductOp O).reindex (outInEquiv q Z) (outInEquiv q Z) =
      (c • singleSiteProductOp fun v : {v : Fin L // v ∉ Z} ↦ O v.val) ⊗ₖ
        singleSiteProductOp fun v : Z ↦ O v.val := by
  ext ⟨σL, σZ⟩ ⟨τL, τZ⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul, singleSiteProductOp]
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_mul_prod_compl Z, mul_comm, ← Finset.prod_coe_sort Z,
    ← Finset.prod_coe_sort Zᶜ]
  congr 1
  · refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun v ↦ Finset.mem_compl)
      _ _ fun v ↦ ?_
    have hv : v.val ∉ Z := Finset.mem_compl.mp v.property
    simp [outInEquiv, ManyBody.cutEquiv, hv]
    rfl
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp [outInEquiv, ManyBody.cutEquiv, v.property]

/-- The product operator on `J` with factors `O v` at the sites of `Z` and matrix units at the
collar sites `J \ Z`. -/
private def collarOp {L q : ℕ} (J Z : Finset (Fin L)) (O : Fin L → Matrix (Fin q) (Fin q) ℂ)
    (η θ : ↥(J \ Z) → Fin q) : Matrix (J → Fin q) (J → Fin q) ℂ :=
  singleSiteProductOp fun v : J ↦
    if hv : v.val ∈ Z then O v.val
    else Matrix.single (η ⟨v.val, Finset.mem_sdiff.mpr ⟨v.property, hv⟩⟩)
      (θ ⟨v.val, Finset.mem_sdiff.mpr ⟨v.property, hv⟩⟩) (1 : ℂ)

private theorem collarOp_apply {L q : ℕ} {J Z : Finset (Fin L)} (hZJ : Z ⊆ J)
    (O : Fin L → Matrix (Fin q) (Fin q) ℂ) (η θ : ↥(J \ Z) → Fin q) (σ τ : Fin L → Fin q) :
    collarOp J Z O η θ (fun v ↦ σ v.val) (fun v ↦ τ v.val) =
      (if η = (fun v ↦ σ v.val) ∧ θ = (fun v ↦ τ v.val) then 1 else 0) *
        ∏ v : Z, O v.val (σ v.val) (τ v.val) := by
  simp only [collarOp, singleSiteProductOp]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : J ↦ v.val ∈ Z), mul_comm]
  congr 1
  · by_cases hmatch : η = (fun v ↦ σ v.val) ∧ θ = (fun v ↦ τ v.val)
    · obtain ⟨rfl, rfl⟩ := hmatch
      rw [ite_eq_left ⟨rfl, rfl⟩]
      refine Finset.prod_eq_one fun v _ ↦ ?_
      simp [v.property]
    · rw [ite_eq_right hmatch]
      have hex : ∃ v : ↥(J \ Z), ¬(η v = σ v.val ∧ θ v = τ v.val) := by
        by_contra hall
        push Not at hall
        exact hmatch ⟨funext fun v ↦ (hall v).1, funext fun v ↦ (hall v).2⟩
      obtain ⟨v, hv⟩ := hex
      have hvJ : v.val ∈ J := (Finset.mem_sdiff.mp v.property).1
      have hvZ : v.val ∉ Z := (Finset.mem_sdiff.mp v.property).2
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨⟨v.val, hvJ⟩, hvZ⟩) ?_
      simp [hvZ, hv]
  · let eJZ : {v : J // v.val ∈ Z} ≃ ↥Z :=
      { toFun := fun v ↦ ⟨v.val.val, v.property⟩
        invFun := fun z ↦ ⟨⟨z.val, hZJ z.property⟩, z.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine Fintype.prod_equiv eJZ _ _ fun v ↦ ?_
    simp [v.property, eJZ]

/-- **Positive side (`B = 1`) of the sharp dichotomy for ALVV Proposition 5.7:** under the exact
hypotheses of `exists_common_physical_aeval_mpo_family_fin` with `B = 1`, there exists a common
middle family of size `N ≤ D ^ 2` (in fact `N ≤ (k + 1) * q ^ (4 * ell + 4)`) whose members all
have exact open-boundary matrix product bond dimension `1 = 1 ^ k` (without the `+ 2` additive
term from the two windows), representing `Polynomial.aeval (∑ a, F a) P` for every supported
exterior pair `(PL, PR)` and every polynomial `P` of degree at most `k`.

Source: ALVV, arXiv:1602.08828v2, Proposition 5.7 (`prop:Cheby-AGSP-eff`), lines 1311–1333;
documented in `docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`. -/
theorem exists_common_physical_aeval_mpo_family_fin_bond_one
    {L q ell a b k : ℕ}
    (WL WR : Fin (2 * ell) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hleft : ∀ r, ManyBody.IsSupportedOn (WL r)
      (interval L (a + r.val) (a + r.val + 2)))
    (hright : ∀ r, ManyBody.IsSupportedOn (WR r)
      (interval L (b + r.val) (b + r.val + 2)))
    (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ L - 1)
    (hell : 1 ≤ ell) (hq : 2 ≤ q) (hk : 1 ≤ k)
    (Mcore : Matrix (Fin ((b + 1) - (a + 2 * ell)) → Fin q)
      (Fin ((b + 1) - (a + 2 * ell)) → Fin q) ℂ)
    (hMcore : IsOpenMPS ((b + 1) - (a + 2 * ell)) (q * q) 1 (fun w ↦ Mcore
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2))) :
  let Ksites := interval L (a + 2 * ell) (b + 1)
  let eK := intervalShiftOrderIso
    (show a + 2 * ell ≤ b + 1 by omega) (show b + 1 ≤ L by omega)
  let Mphys := ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding Mcore
  let Pmid := ManyBody.place (X := fun _ ↦ Fin q) Ksites Mphys
  let J := interval L (a + ell) (b + ell + 1)
  let eJ := intervalShiftOrderIso
    (show a + ell ≤ b + ell + 1 by omega)
    (show b + ell + 1 ≤ L by omega)
  let D := (q * k) ^ (18 * ell + 2 * (k / ell))
  ∃ (N : ℕ) (W : Fin N → Matrix (J → Fin q) (J → Fin q) ℂ),
    N ≤ D ^ 2 ∧
      (∀ r, IsOpenMPS ((b + ell + 1) - (a + ell)) (q * q) 1 (fun w ↦ W r
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).1)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).2))) ∧
      ∀ (PL PR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ),
        ManyBody.IsSupportedOn PL (interval L 0 (a + 1)) →
        ManyBody.IsSupportedOn PR (interval L (b + 2 * ell) L) →
        let F : ((Fin (2 * ell) ⊕ Fin (2 * ell)) ⊕ Fin 3) →
            Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
          Sum.elim (Sum.elim WL WR) ![PL, Pmid, PR]
        ∀ P : Polynomial ℂ, P.natDegree ≤ k →
          ∃ M : Fin N → Matrix ({v // v ∉ J} → Fin q) ({v // v ∉ J} → Fin q) ℂ,
            Polynomial.aeval (∑ a, F a) P =
              (∑ r, M r ⊗ₖ W r).submatrix
                ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) J).trans
                  (Equiv.prodComm _ _))
                ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) J).trans
                  (Equiv.prodComm _ _)) := by
  classical
  let β := fun _ : Fin L ↦ Fin q
  let Ksites := interval L (a + 2 * ell) (b + 1)
  let eK := intervalShiftOrderIso
    (show a + 2 * ell ≤ b + 1 by omega) (show b + 1 ≤ L by omega)
  let Mphys := ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding Mcore
  let Pmid := ManyBody.place (X := fun _ ↦ Fin q) Ksites Mphys
  let J := interval L (a + ell) (b + ell + 1)
  let eJ := intervalShiftOrderIso
    (show a + ell ≤ b + ell + 1 by omega)
    (show b + ell + 1 ≤ L by omega)
  let Z := interval L (a + 2 * ell + 1) b
  let D := (q * k) ^ (18 * ell + 2 * (k / ell))
  have hZJ : Z ⊆ J := fun v hv ↦ by
    rw [mem_interval] at hv ⊢; omega
  obtain ⟨c₀, Ocore, hMcore_eq⟩ := exists_singleSiteProductOp_of_isOpenMPS_one Mcore hMcore
  let Ofull : Fin L → Matrix (Fin q) (Fin q) ℂ := fun v ↦
    if hv : v ∈ Ksites then Ocore (eK.symm ⟨v, hv⟩) else 1
  have hPmid_eq : Pmid = c₀ • singleSiteProductOp Ofull := by
    simp only [Pmid, Mphys, hMcore_eq]
    exact place_placeAlong_smul_singleSiteProductOp eK.toEquiv c₀ Ocore
  let Collar : Finset (Fin L) := J \ Z
  let I := Fin (k + 1) × (↥Collar → Fin q) × (↥Collar → Fin q)
  let N := Fintype.card I
  let enum : I ≃ Fin N := Fintype.equivFin I
  let Widx : I → Matrix (J → Fin q) (J → Fin q) ℂ := fun ⟨r, η, θ⟩ ↦
    collarOp J Z (fun v ↦ Ofull v ^ r.val) η θ
  let W : Fin N → Matrix (J → Fin q) (J → Fin q) ℂ := fun idx ↦ Widx (enum.symm idx)
  have hcardN : N ≤ D ^ 2 := by
    have hcardI : N = (k + 1) * q ^ (2 * Collar.card) := by
      simp only [N, I, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_coe]
      rw [two_mul, pow_add]
    rw [hcardI]
    have hcol : 2 * Collar.card ≤ 4 * ell + 4 := by
      have h : Collar.card ≤ 2 * ell + 2 := card_collar_sdiff_strict_core_le (L := L) hab hb hell
      omega
    exact (Nat.mul_le_mul_left (k + 1) (Nat.pow_le_pow_right (by omega) hcol)).trans
      (bond_one_family_card_le_square hell hq hk)
  have hWbond : ∀ idx : Fin N, IsOpenMPS ((b + ell + 1) - (a + ell)) (q * q) 1 (fun w ↦ W idx
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).2)) := by
    intro idx
    rcases hidx : enum.symm idx with ⟨r, η, θ⟩
    simp only [W, hidx, Widx, collarOp]
    exact isOpenMPS_one_singleSiteProductOp_equiv eJ.toEquiv _
  refine ⟨N, W, hcardN, hWbond, ?_⟩
  intro PL PR hPL hPR F P hP
  let eZ := outInEquiv q Z
  let Hext : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
    PL + PR + (∑ r : Fin (2 * ell), WL r) + (∑ r : Fin (2 * ell), WR r)
  have hsumF : ∑ t, F t = Hext + Pmid := by
    simp only [F, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Hext]
    abel
  have hHext_supp : ManyBody.IsSupportedOn Hext Zᶜ := by
    change Hext ∈ ManyBody.supportedOperators β Zᶜ
    have hPL' : PL ∈ ManyBody.supportedOperators β Zᶜ :=
      hPL.mono fun v hv ↦ by
        rw [Finset.mem_compl, mem_interval]; rw [mem_interval] at hv; omega
    have hPR' : PR ∈ ManyBody.supportedOperators β Zᶜ :=
      hPR.mono fun v hv ↦ by
        rw [Finset.mem_compl, mem_interval]; rw [mem_interval] at hv; omega
    have hWL' : (∑ r : Fin (2 * ell), WL r) ∈ ManyBody.supportedOperators β Zᶜ :=
      sum_mem fun r _ ↦ (hleft r).mono fun v hv ↦ by
        have hr := r.isLt
        rw [Finset.mem_compl, mem_interval]; rw [mem_interval] at hv; omega
    have hWR' : (∑ r : Fin (2 * ell), WR r) ∈ ManyBody.supportedOperators β Zᶜ :=
      sum_mem fun r _ ↦ (hright r).mono fun v hv ↦ by
        rw [Finset.mem_compl, mem_interval]; rw [mem_interval] at hv; omega
    exact add_mem (add_mem (add_mem hPL' hPR') hWL') hWR'
  obtain ⟨Aext, hHext_cut⟩ := exists_reindex_eq_kronecker_one ⟨0, by omega⟩ hHext_supp
  let Bmid : Matrix ({v : Fin L // v ∉ Z} → Fin q) ({v : Fin L // v ∉ Z} → Fin q) ℂ :=
    c₀ • singleSiteProductOp (fun v : {v : Fin L // v ∉ Z} ↦ Ofull v.val)
  let PZ : Matrix (Z → Fin q) (Z → Fin q) ℂ :=
    singleSiteProductOp (fun v : Z ↦ Ofull v.val)
  have hPmid_cut : Pmid.reindex eZ eZ = Bmid ⊗ₖ PZ := by
    rw [hPmid_eq]
    exact reindex_smul_singleSiteProductOp c₀ Ofull Z
  let φ := Matrix.reindexAlgEquiv ℂ ℂ eZ
  have hH_cut :
      φ (∑ t, F t) =
        Aext ⊗ₖ (1 : Matrix (Z → Fin q) (Z → Fin q) ℂ) + Bmid ⊗ₖ PZ := by
    rw [hsumF, map_add]
    exact congrArg₂ (· + ·) hHext_cut hPmid_cut
  obtain ⟨Y, hY⟩ := aeval_kronecker_one_add_kronecker Aext Bmid PZ P hP
  have haeval_cut : φ (Polynomial.aeval (∑ t, F t) P) =
      ∑ r : Fin (k + 1), Y r ⊗ₖ (PZ ^ r.val) := by
    rw [← Polynomial.aeval_algHom_apply φ, hH_cut, hY]
  let glueZc : ({v : Fin L // v ∉ J} → Fin q) → (↥Collar → Fin q) →
      ({v : Fin L // v ∉ Z} → Fin q) := fun σOut η v ↦
    if hv : v.val ∈ J then η ⟨v.val, Finset.mem_sdiff.mpr ⟨hv, v.property⟩⟩
    else σOut ⟨v.val, hv⟩
  let Midx : I → Matrix ({v // v ∉ J} → Fin q) ({v // v ∉ J} → Fin q) ℂ :=
    fun ⟨r, η, θ⟩ σOut τOut ↦ Y r (glueZc σOut η) (glueZc τOut θ)
  refine ⟨fun idx ↦ Midx (enum.symm idx), ?_⟩
  ext σ τ
  have hLHS : Polynomial.aeval (∑ t, F t) P σ τ =
      ∑ r : Fin (k + 1), Y r (fun v ↦ σ v.val) (fun v ↦ τ v.val) *
        ∏ v : Z, (Ofull v.val ^ r.val) (σ v.val) (τ v.val) := by
    have hent := congrFun (congrFun haeval_cut (eZ σ)) (eZ τ)
    have h1 : φ (Polynomial.aeval (∑ t, F t) P) (eZ σ) (eZ τ) =
        Polynomial.aeval (∑ t, F t) P σ τ := by
      simp [φ]
    rw [← h1, hent]
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, PZ, singleSiteProductOp_pow,
      singleSiteProductOp]
    rfl
  rw [hLHS, Matrix.submatrix_apply, Matrix.sum_apply]
  have hsum_eq :
      ∑ idx : Fin N, (Midx (enum.symm idx) ⊗ₖ W idx)
          (((ManyBody.cutEquiv β J).trans (Equiv.prodComm _ _)) σ)
          (((ManyBody.cutEquiv β J).trans (Equiv.prodComm _ _)) τ) =
        ∑ i : I, (Midx i ⊗ₖ Widx i)
          (((ManyBody.cutEquiv β J).trans (Equiv.prodComm _ _)) σ)
          (((ManyBody.cutEquiv β J).trans (Equiv.prodComm _ _)) τ) :=
    Equiv.sum_comp enum.symm (fun i ↦ (Midx i ⊗ₖ Widx i)
      (((ManyBody.cutEquiv β J).trans (Equiv.prodComm _ _)) σ)
      (((ManyBody.cutEquiv β J).trans (Equiv.prodComm _ _)) τ))
  rw [hsum_eq]
  simp only [I, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let η₀ : ↥Collar → Fin q := fun v ↦ σ v.val
  let θ₀ : ↥Collar → Fin q := fun v ↦ τ v.val
  have hWsplit (η θ : ↥Collar → Fin q) :
      Widx (r, η, θ) (fun v : J ↦ σ v.val) (fun v : J ↦ τ v.val) =
        (if η = η₀ ∧ θ = θ₀ then 1 else 0) *
          ∏ v : Z, (Ofull v.val ^ r.val) (σ v.val) (τ v.val) :=
    collarOp_apply hZJ (fun v ↦ Ofull v ^ r.val) η θ σ τ
  have hglueσ :
      glueZc (fun v : {v : Fin L // v ∉ J} ↦ σ v.val) η₀ = fun v ↦ σ v.val := by
    funext v
    by_cases hv : v.val ∈ J <;> simp [glueZc, hv, η₀]
  have hglueτ :
      glueZc (fun v : {v : Fin L // v ∉ J} ↦ τ v.val) θ₀ = fun v ↦ τ v.val := by
    funext v
    by_cases hv : v.val ∈ J <;> simp [glueZc, hv, θ₀]
  symm
  rw [Finset.sum_eq_single η₀]
  · rw [Finset.sum_eq_single θ₀]
    · change Y r (glueZc (fun v : {v : Fin L // v ∉ J} ↦ σ v.val) η₀)
          (glueZc (fun v : {v : Fin L // v ∉ J} ↦ τ v.val) θ₀) *
          Widx (r, η₀, θ₀) (fun v : J ↦ σ v.val) (fun v : J ↦ τ v.val) = _
      rw [hglueσ, hglueτ, hWsplit η₀ θ₀, ite_eq_left ⟨rfl, rfl⟩, one_mul]
    · intro θ _ hθ
      change Midx (r, η₀, θ) (fun v : {v : Fin L // v ∉ J} ↦ σ v.val)
          (fun v : {v : Fin L // v ∉ J} ↦ τ v.val) *
          Widx (r, η₀, θ) (fun v : J ↦ σ v.val) (fun v : J ↦ τ v.val) = 0
      rw [hWsplit η₀ θ, ite_eq_right (fun h ↦ hθ h.2), zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ θ₀) h
  · intro η _ hη
    refine Finset.sum_eq_zero fun θ _ ↦ ?_
    change Midx (r, η, θ) (fun v : {v : Fin L // v ∉ J} ↦ σ v.val)
        (fun v : {v : Fin L // v ∉ J} ↦ τ v.val) *
        Widx (r, η, θ) (fun v : J ↦ σ v.val) (fun v : J ↦ τ v.val) = 0
    rw [hWsplit η θ, ite_eq_right (fun h ↦ hη h.1), zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ η₀) h

/-- Identity-cap trace-chain presentation of the bond-one common middle family at exact virtual
dimension `1`. Supporting the `B = 1` case of ALVV, arXiv:1602.08828v2, Proposition 5.7,
lines 1311–1333. -/
theorem exists_common_physical_aeval_periodic_family_fin_bond_one
    {L q ell a b k : ℕ}
    (WL WR : Fin (2 * ell) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hleft : ∀ r, ManyBody.IsSupportedOn (WL r)
      (interval L (a + r.val) (a + r.val + 2)))
    (hright : ∀ r, ManyBody.IsSupportedOn (WR r)
      (interval L (b + r.val) (b + r.val + 2)))
    (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ L - 1)
    (hell : 1 ≤ ell) (hq : 2 ≤ q) (hk : 1 ≤ k)
    (Mcore : Matrix (Fin ((b + 1) - (a + 2 * ell)) → Fin q)
      (Fin ((b + 1) - (a + 2 * ell)) → Fin q) ℂ)
    (hMcore : IsOpenMPS ((b + 1) - (a + 2 * ell)) (q * q) 1 (fun w ↦ Mcore
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2))) :
  let Ksites := interval L (a + 2 * ell) (b + 1)
  let eK := intervalShiftOrderIso
    (show a + 2 * ell ≤ b + 1 by omega) (show b + 1 ≤ L by omega)
  let Mphys := ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding Mcore
  let Pmid := ManyBody.place (X := fun _ ↦ Fin q) Ksites Mphys
  let J := interval L (a + ell) (b + ell + 1)
  let eJ := intervalShiftOrderIso
    (show a + ell ≤ b + ell + 1 by omega)
    (show b + ell + 1 ≤ L by omega)
  let D := (q * k) ^ (18 * ell + 2 * (k / ell))
  ∃ (N : ℕ) (W : Fin N → Matrix (J → Fin q) (J → Fin q) ℂ),
    N ≤ D ^ 2 ∧
      (∀ r, IsOpenMPS ((b + ell + 1) - (a + ell)) (q * q) 1 (fun w ↦ W r
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).1)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).2))) ∧
      (∀ r : Fin N,
        ∃ Ar : Fin ((b + ell + 1) - (a + ell)) → MPOTensor q 1,
          (W r).submatrix (fun σ z ↦ σ (eJ.symm z))
            (fun σ z ↦ σ (eJ.symm z)) =
              MPOTensor.traceChainOperator Ar
                (1 : Matrix (Fin 1) (Fin 1) ℂ)) ∧
      ∀ (PL PR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ),
        ManyBody.IsSupportedOn PL (interval L 0 (a + 1)) →
        ManyBody.IsSupportedOn PR (interval L (b + 2 * ell) L) →
        let F : ((Fin (2 * ell) ⊕ Fin (2 * ell)) ⊕ Fin 3) →
            Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
          Sum.elim (Sum.elim WL WR) ![PL, Pmid, PR]
        ∀ P : Polynomial ℂ, P.natDegree ≤ k →
          ∃ M : Fin N → Matrix ({v // v ∉ J} → Fin q) ({v // v ∉ J} → Fin q) ℂ,
            Polynomial.aeval (∑ a, F a) P =
              (∑ r, M r ⊗ₖ W r).submatrix
                ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) J).trans
                  (Equiv.prodComm _ _))
                ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) J).trans
                  (Equiv.prodComm _ _)) := by
  obtain ⟨N, W, hN, hW, hdecomp⟩ :=
    exists_common_physical_aeval_mpo_family_fin_bond_one
      WL WR hleft hright hab hb hell hq hk Mcore hMcore
  refine ⟨N, W, hN, hW, ?_, hdecomp⟩
  intro r
  exact MPOTensor.exists_traceChainOperator_of_isOpenMPS_paired
    (by omega) le_rfl
    ((W r).submatrix (fun σ z ↦ σ (intervalShiftOrderIso
      (show a + ell ≤ b + ell + 1 by omega)
      (show b + ell + 1 ≤ L by omega) |>.symm z))
      (fun σ z ↦ σ (intervalShiftOrderIso
      (show a + ell ≤ b + ell + 1 by omega)
      (show b + ell + 1 ≤ L by omega) |>.symm z)))
    (hW r)

end TNLean.MPS.AreaLaw

end
