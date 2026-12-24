/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousPreparation
public import QICLean.Circuit.Protocol.GHZ
import QICLean.Analysis.Isometry.UnitaryExpectation
import QICLean.Circuit.Model.UnitaryRing
import QICLean.Circuit.Protocol.WeightedGHZ
import TNLean.MPS.Preparation.Circuit.StateApproximationError
import Mathlib.Topology.GDelta.MetrizableSpace
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.ManyBody.Sites.Lattice.Ring

/-!
# Rate obstruction for inhomogeneous matrix product state preparation

In arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS", a sequence of
inhomogeneous matrix product states with bond dimension at most `D` is said to have finite
correlation length if, after blocking `q = O(log N)` sites, the positive-part state `|φ_pos⟩`
is approximated by a product `|Ω⟩` of nearest-neighbour pairs with error `ε(Ω, φ_pos) → 0` as
`N → ∞`; the paragraph then asserts total preparation depth `O(log(N / ε))`.

This file constructs an explicit inhomogeneous qubit sequence of constant bond dimension `2`
proving that qualitative convergence `δ_N → 0` — even at rate `O(1 / N²)` uniformly across
every positive-block partition — does not imply accuracy-dependent depth `O(log(N / ε))`. For
`N ≥ 1` and `s ∈ [0, 1]` with `c = √(1 - s²)`, `skewedGHZChain N s` places `diag(c, 0)` and
`diag(0, s)` at site `0` and `diag(1, 0)` and `diag(0, 1)` at every other site, generating
`c |0ᴺ⟩ + s |1ᴺ⟩`. Every positive-block partition satisfies `IsPairApproximable` with error
`1 - c ≤ s²`, whereas connected correlations of separated Pauli-`Z` observables force
`1 - |⟨ψ | φ⟩| ≥ (2 / 9) (1 - s²)² s⁴` for `4T + 4 < N`. Choosing `s_n = 1 / (n + 3)` and
`ε_n = 1 / (16 (n + 3)⁴)` forces linear depth while `δ_n = 1 / (n + 3)² → 0`, showing that the
uniform exponential decay rate in `exists_isPreparedInDepth_inhomogeneous_le_log_of_uniform_rate`
is genuinely required. See `docs/paper-gaps/mswc24_inhomogeneous_scope.tex`.

## Main results

* `MPSPreparation.skewedGHZChain` — bond-dimension-`2` chain generating `√(1 - s²) |0ᴺ⟩ + s |1ᴺ⟩`.
* `MPSPreparation.state_skewedGHZChain`, `MPSPreparation.norm_state_skewedGHZChain` — exact
  state identification and unit norm.
* `MPSPreparation.isPairApproximable_skewedGHZChain`,
  `MPSPreparation.isPairApproximable_skewedGHZChain_sq` — pair approximation across every
  positive-block partition with error `1 - √(1 - s²) ≤ s²`.
* `MPSPreparation.skewedGHZChain_infidelity_lower_bound`,
  `MPSPreparation.length_le_of_skewedGHZChain_infidelity_lt`,
  `MPSPreparation.le_depth_of_skewedGHZChain_infidelity_le` — infidelity and linear depth bounds.
* `MPSPreparation.exists_inhomogeneous_tendsto_zero_not_log_depth` — qualitative convergence
  `δ_N → 0` does not imply `O(log(N / ε))` preparation depth.

## References

* arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS" and Supplemental
  Material, proof of Theorem 1 (vanishing connected correlations beyond ring distance `2T`).
* `docs/paper-gaps/mswc24_inhomogeneous_scope.tex`.
-/

@[expose] public section

open Matrix MPSTensor QuantumCircuit VaryingBondChain
open scoped BigOperators InnerProductSpace MatrixOrder ComplexOrder

namespace MPSPreparation

/-! ### The skewed GHZ inhomogeneous chain -/

/-- Site-dependent diagonal weight of the skewed GHZ chain: site `0` carries `√(1 - s²)` on
`|0⟩` and `s` on `|1⟩`, while every other site carries `1` on both physical basis states. -/
noncomputable def skewedGHZWeight (N : ℕ) [NeZero N] (s : ℝ) (k : Fin N) (a : Fin 2) : ℝ :=
  if k = 0 then (if a = 0 then Real.sqrt (1 - s ^ 2) else s) else 1

/-- The `MPSChainTensor` on `N` qubits with bond dimension `2` whose site `k` carries
`diag(w_{k,0}, 0)` for `a = 0` and `diag(0, w_{k,1})` for `a = 1`. -/
noncomputable def skewedGHZChainTensor (N : ℕ) [NeZero N] (s : ℝ) :
    MPSChainTensor (Fin 2) (Fin 2) N :=
  fun k a => Matrix.single a a (skewedGHZWeight N s k a : ℂ)

/-- The skewed GHZ inhomogeneous chain on `N ≥ 1` qubits with constant bond dimension `2`:
site `0` carries `A₀⁰ = diag(√(1 - s²), 0)` and `A₀¹ = diag(0, s)`, while every site `k ≠ 0`
carries `A_k⁰ = diag(1, 0)` and `A_k¹ = diag(0, 1)`. -/
noncomputable def skewedGHZChain (N : ℕ) [NeZero N] (s : ℝ) : VaryingBondChain 2 2 N :=
  VaryingBondChain.ofChain (skewedGHZChainTensor N s)

/-- Ordered product of diagonal single-entry matrices of positive length: nonzero only when all
chosen diagonal positions agree, in which case the entries multiply. -/
private theorem prod_ofFn_single_diag :
    ∀ {m : ℕ} (a : Fin (m + 1) → Fin 2) (w : Fin (m + 1) → ℂ),
      (List.ofFn fun j => Matrix.single (a j) (a j) (w j)).prod =
        if ∀ j, a j = a 0 then Matrix.single (a 0) (a 0) (∏ j, w j) else 0
  | 0, a, w => by
    have hconst : ∀ j : Fin 1, a j = a 0 := fun j => congrArg a (Subsingleton.elim j 0)
    simp [hconst]
  | m + 1, a, w => by
    rw [List.ofFn_succ, List.prod_cons,
      prod_ofFn_single_diag (fun j : Fin (m + 1) => a j.succ) (fun j => w j.succ)]
    by_cases htail : ∀ j : Fin (m + 1), a j.succ = a (Fin.succ 0)
    · rw [ite_eq_left htail]
      by_cases h01 : a 0 = a (Fin.succ 0)
      · have hall : ∀ j : Fin (m + 2), a j = a 0 :=
          Fin.cases rfl (fun j => (htail j).trans h01.symm)
        rw [ite_eq_left hall, h01, Matrix.single_mul_single_same, ← Fin.prod_univ_succ]
      · have hnot : ¬ ∀ j : Fin (m + 2), a j = a 0 := fun h => h01 (h (Fin.succ 0)).symm
        rw [ite_eq_right hnot, Matrix.single_mul_single_of_ne _ _ _ _ h01]
    · have hnot : ¬ ∀ j : Fin (m + 2), a j = a 0 := fun h =>
        htail fun j => (h j.succ).trans (h (Fin.succ 0)).symm
      rw [ite_eq_right htail, ite_eq_right hnot, Matrix.mul_zero]

/-- Product of `skewedGHZWeight` over all sites at a fixed physical label `a`. -/
private theorem prod_skewedGHZWeight (N : ℕ) [NeZero N] (s : ℝ) (a : Fin 2) :
    ∏ k : Fin N, (skewedGHZWeight N s k a : ℂ) =
      ![(Real.sqrt (1 - s ^ 2) : ℂ), (s : ℂ)] a := by
  rw [Finset.prod_eq_single (0 : Fin N)]
  · fin_cases a <;> simp [skewedGHZWeight]
  · intro k _ hk; simp [skewedGHZWeight, hk]
  · simp

/-- The periodic state of `skewedGHZChain N s` is `√(1 - s²) |0ᴺ⟩ + s |1ᴺ⟩`. -/
theorem state_skewedGHZChain (N : ℕ) [NeZero N] (s : ℝ) :
    state (skewedGHZChain N s) =
      WithLp.toLp 2 (ghzState (ι := Fin N) ![(Real.sqrt (1 - s ^ 2) : ℂ), (s : ℂ)]) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  ext σ
  rw [state_eq_chainState_zeroPad, skewedGHZChain, zeroPad_ofChain, MPSChainTensor.coeff_eq,
    MPSChainTensor.eval_eq_prod_ofFn]
  change Matrix.trace (List.ofFn fun k =>
      Matrix.single (σ k) (σ k) (skewedGHZWeight (m + 1) s k (σ k) : ℂ)).prod =
    ghzState (ι := Fin (m + 1)) ![(Real.sqrt (1 - s ^ 2) : ℂ), (s : ℂ)] σ
  rw [prod_ofFn_single_diag, ghzState_apply _ _ 0]
  split_ifs with h
  · rw [Matrix.trace_single_eq_same,
      Finset.prod_congr rfl fun j _ => by rw [h j], prod_skewedGHZWeight]
  · rw [Matrix.trace_zero]

/-- For `s ∈ [0, 1]`, the periodic state of `skewedGHZChain N s` is a unit vector. -/
theorem norm_state_skewedGHZChain (N : ℕ) [NeZero N] {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖state (skewedGHZChain N s)‖ = 1 := by
  rw [state_skewedGHZChain]
  refine norm_ghzState_two ?_
  have hsq : Real.sqrt (1 - s ^ 2) * Real.sqrt (1 - s ^ 2) = 1 - s ^ 2 :=
    Real.mul_self_sqrt (by nlinarith)
  simp only [Complex.star_def, Complex.conj_ofReal]
  norm_cast
  linarith [hsq]

/-! ### Positive-part pair approximation across every positive-block partition -/

/-- Every entry of `skewedGHZWeight N s` is nonnegative when `0 ≤ s`. -/
private theorem skewedGHZWeight_nonneg (N : ℕ) [NeZero N] {s : ℝ} (hs0 : 0 ≤ s)
    (k : Fin N) (a : Fin 2) : 0 ≤ skewedGHZWeight N s k a := by
  unfold skewedGHZWeight
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact hs0
  · exact zero_le_one

/-- On any block of positive length, the blocked tensor of `skewedGHZChainTensor N s` evaluates
to a single diagonal matrix unit on constant words and zero on all others. -/
private theorem eval_block_skewedGHZ {N M : ℕ} [NeZero N] (s : ℝ) {ℓ : Fin M → ℕ}
    (hN : ∑ k, ℓ k = N) {k : Fin M} (hk : 0 < ℓ k) (σ : Fin (ℓ k) → Fin 2) :
    chainBlockTensor (skewedGHZChainTensor N s) hN k σ =
      if ∀ j, σ j = σ ⟨0, hk⟩ then
        Matrix.single (σ ⟨0, hk⟩) (σ ⟨0, hk⟩)
          ((∏ j : Fin (ℓ k),
            skewedGHZWeight N s (blockSite hN k j) (σ ⟨0, hk⟩) : ℝ) : ℂ)
      else 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [chainBlockTensor, MPSChainTensor.eval_eq_prod_ofFn]
  have hcast : ∀ (f : Fin (ℓ k) → Matrix (Fin 2) (Fin 2) ℂ),
      List.ofFn f = List.ofFn (fun j : Fin (m + 1) => f (j.cast hm.symm)) := fun f =>
    List.ext_getElem (by simp only [List.length_ofFn, hm]) fun i hi _ => by
      simp only [List.getElem_ofFn]; rfl
  rw [hcast]
  change (List.ofFn fun j : Fin (m + 1) =>
      Matrix.single (σ (j.cast hm.symm)) (σ (j.cast hm.symm))
        (skewedGHZWeight N s (blockSite hN k (j.cast hm.symm))
          (σ (j.cast hm.symm)) : ℂ)).prod = _
  rw [prod_ofFn_single_diag]
  have h0eq : (0 : Fin (m + 1)).cast hm.symm = ⟨0, hk⟩ := rfl
  have hiff : (∀ j : Fin (m + 1), σ (j.cast hm.symm) = σ ((0 : Fin (m + 1)).cast hm.symm)) ↔
      (∀ j : Fin (ℓ k), σ j = σ ⟨0, hk⟩) := by
    rw [h0eq]
    exact ⟨fun h j => by simpa using h (j.cast hm), fun h j => h (j.cast hm.symm)⟩
  by_cases h2 : ∀ j : Fin (ℓ k), σ j = σ ⟨0, hk⟩
  · rw [ite_eq_left (hiff.mpr h2), ite_eq_left h2, h0eq]
    congr 1
    push_cast
    exact Fintype.prod_equiv (finCongr hm.symm) _ _ fun j => by
      have hj := h2 (j.cast hm.symm)
      simp only [finCongr_apply, hj]
  · rw [ite_eq_right (fun h => h2 (hiff.mp h)), ite_eq_right h2]

/-- On any block of positive length, the physical Gram matrix of `chainBlockTensor` for
`skewedGHZChainTensor N s` is diagonal with squared block weights at `(0, 0)` and `(1, 1)`. -/
private theorem gram_chainBlockTensor_skewedGHZ {N M : ℕ} [NeZero N] (s : ℝ)
    {ℓ : Fin M → ℕ} (hN : ∑ k, ℓ k = N) {k : Fin M} (hk : 0 < ℓ k) :
    let B := chainBlockTensor (skewedGHZChainTensor N s) hN k
    let α₀ : ℝ := ∏ j : Fin (ℓ k), skewedGHZWeight N s (blockSite hN k j) 0
    let α₁ : ℝ := ∏ j : Fin (ℓ k), skewedGHZWeight N s (blockSite hN k j) 1
    (physicalMatrix B)ᴴ * physicalMatrix B =
      Matrix.diagonal (fun p : Fin 2 × Fin 2 =>
        ((if p = (0, 0) then α₀ ^ 2 else if p = (1, 1) then α₁ ^ 2 else 0 : ℝ) : ℂ)) := by
  intro B α₀ α₁
  let σ₀ : Fin (ℓ k) → Fin 2 := fun _ => 0
  let σ₁ : Fin (ℓ k) → Fin 2 := fun _ => 1
  have h01 : σ₀ ≠ σ₁ := fun h => zero_ne_one (congrFun h ⟨0, hk⟩)
  ext p q
  rw [Matrix.mul_apply]
  have hzero : ∀ σ : Fin (ℓ k) → Fin 2, σ ≠ σ₀ → σ ≠ σ₁ →
      (physicalMatrix B)ᴴ p σ * physicalMatrix B σ q = 0 := by
    intro σ hσ0 hσ1
    have hnot : ¬ ∀ j, σ j = σ ⟨0, hk⟩ := by
      intro h
      generalize σ ⟨0, hk⟩ = a at h
      fin_cases a
      · exact hσ0 (funext fun j => h j)
      · exact hσ1 (funext fun j => h j)
    have hB : B σ = 0 := by
      dsimp [B]
      rw [eval_block_skewedGHZ s hN hk σ, ite_eq_right hnot]
    simp [physicalMatrix, Matrix.conjTranspose_apply, hB]
  rw [Finset.sum_eq_add σ₀ σ₁ h01 (fun σ _ hne => hzero σ hne.1 hne.2) (by simp) (by simp)]
  have hB0 : B σ₀ = Matrix.single 0 0 (α₀ : ℂ) := by
    dsimp [B, σ₀, α₀]; rw [eval_block_skewedGHZ s hN hk, ite_eq_left (fun _ => rfl)]
  have hB1 : B σ₁ = Matrix.single 1 1 (α₁ : ℂ) := by
    dsimp [B, σ₁, α₁]; rw [eval_block_skewedGHZ s hN hk, ite_eq_left (fun _ => rfl)]
  simp only [Matrix.conjTranspose_apply, physicalMatrix, hB0, hB1, Matrix.diagonal_apply]
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;> simp [pow_two]

/-- At the physical pair `(0, 0)`, the positive-part tensor of a positive-length block of
`skewedGHZChainTensor N s` is the single matrix unit `α₀ • |0⟩⟨0|`. -/
private theorem polarPosTensor_skewedGHZ_zero {N M : ℕ} [NeZero N] {s : ℝ} (hs0 : 0 ≤ s)
    {ℓ : Fin M → ℕ} (hN : ∑ k, ℓ k = N) {k : Fin M} (hk : 0 < ℓ k) :
    polarPosTensor (chainBlockTensor (skewedGHZChainTensor N s) hN k) (finProdFinEquiv (0, 0)) =
      Matrix.single 0 0
        ((∏ j : Fin (ℓ k), skewedGHZWeight N s (blockSite hN k j) 0 : ℝ) : ℂ) := by
  let B := chainBlockTensor (skewedGHZChainTensor N s) hN k
  let α₀ : ℝ := ∏ j : Fin (ℓ k), skewedGHZWeight N s (blockSite hN k j) 0
  let α₁ : ℝ := ∏ j : Fin (ℓ k), skewedGHZWeight N s (blockSite hN k j) 1
  let d : Fin 2 × Fin 2 → ℝ := fun p =>
    if p = (0, 0) then α₀ ^ 2 else if p = (1, 1) then α₁ ^ 2 else 0
  have hd_nonneg : ∀ p, 0 ≤ d p := fun p => by dsimp [d]; split_ifs <;> positivity
  have hdiag_psd : (Matrix.diagonal (fun p => (d p : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal fun p => (RCLike.ofReal_nonneg (K := ℂ)).2 (hd_nonneg p)
  have hpos : Matrix.polarPos (physicalMatrix B) =
      Matrix.diagonal (fun p => (Real.sqrt (d p) : ℂ)) := by
    rw [Matrix.polarPos, gram_chainBlockTensor_skewedGHZ s hN hk,
      CFC.sqrt_eq_real_sqrt _ hdiag_psd.nonneg, cfcₙ_eq_cfc,
      Matrix.cfc_diagonal d Real.sqrt ((Set.finite_range d).continuousOn Real.sqrt)]
  have hα₀ : 0 ≤ α₀ := Finset.prod_nonneg fun j _ => skewedGHZWeight_nonneg N hs0 _ _
  ext a b
  change (Matrix.polarPos (physicalMatrix B))
      (virtualPairEquiv 2 (finProdFinEquiv (0, 0))) (a, b) =
    Matrix.single (0 : Fin 2) 0 (α₀ : ℂ) a b
  rw [hpos, virtualPairEquiv, Equiv.symm_apply_apply, Matrix.diagonal_apply]
  fin_cases a <;> fin_cases b <;> simp [d, Real.sqrt_sq hα₀]

/-- **Pair approximation of the skewed GHZ chain at every positive-block partition.**
For `s ∈ [0, 1]` and any partition of the `N ≥ 1` sites into blocks of positive length, the
positive-part state is approximated by `|00⟩^{⊗M}` with error `1 - √(1 - s²)`. -/
theorem isPairApproximable_skewedGHZChain {N M : ℕ} [NeZero N] {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ℓ : Fin M → ℕ) (hN : ∑ k, ℓ k = N)
    (hℓ : ∀ k, 0 < ℓ k) :
    IsPairApproximable (skewedGHZChain N s) hN (1 - Real.sqrt (1 - s ^ 2)) := by
  have hMpos : 0 < M := by
    by_contra hM
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos hM
    subst hM0
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hN
    exact NeZero.ne N hN.symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hMpos.ne'
  have hnorm_pos : ‖chainPosState (zeroPad (skewedGHZChain N s)) hN‖ = 1 := by
    rw [← norm_chainState_eq, ← state_eq_chainState, norm_state_skewedGHZChain N hs0 hs1]
  have hne : chainPosState (zeroPad (skewedGHZChain N s)) hN ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hnorm_pos]; exact one_ne_zero)
  let ω₀ : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 0) then 1 else 0
  let ω : ∀ k : Fin (m + 1), Fin (rightBond (skewedGHZChain N s) ℓ k) ×
      Fin (rightBond (skewedGHZChain N s) ℓ k) → ℂ := fun _ => ω₀
  have hω : ∀ k, ∑ p, star (ω k p) * ω k p = 1 := fun k => by
    change ∑ p : Fin 2 × Fin 2, star (ω₀ p) * ω₀ p = 1
    rw [Finset.sum_eq_single (0, 0)]
    · simp [ω₀]
    · intro p _ hp; simp [ω₀, hp]
    · simp
  have hpad : padPairs (skewedGHZChain N s) ℓ ω = fun _ => ω₀ := by
    funext k p
    simp [padPairs, padPair, Matrix.zeroPad, ω, skewedGHZChain, rightBond, leftBond, ofChain,
      p.1.isLt, p.2.isLt]
    rfl
  refine ⟨hne, ω, hω, ?_⟩
  rw [hnorm_pos, hpad]
  simp only [Complex.ofReal_one, inv_one, one_smul]
  let τ₀ : Cfg (2 * 2) (m + 1) := fun _ => finProdFinEquiv (0, 0)
  have hpair_eq : ∀ τ : Cfg (2 * 2) (m + 1),
      pairFamilyVector (fun _ : Fin (m + 1) => ω₀) τ = if τ = τ₀ then 1 else 0 := by
    intro τ
    rw [pairFamilyVector_apply, pairFamilyState]
    by_cases hτ : τ = τ₀
    · subst hτ
      rw [ite_eq_left rfl]
      exact Finset.prod_eq_one fun k _ => by simp [τ₀, ω₀]
    · rw [ite_eq_right hτ]
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hτ
      have hpair_ne : finProdFinEquiv.symm (τ k) ≠ (0, 0) := fun h =>
        hk (by simpa [τ₀] using congrArg finProdFinEquiv h)
      rcases not_and_or.mp (fun h => hpair_ne (Prod.ext h.1 h.2)) with h1 | h2
      · refine Finset.prod_eq_zero (Finset.mem_univ ((finRotate (m + 1)).symm k)) ?_
        simp only [ω₀, Equiv.apply_symm_apply, Prod.mk.injEq]
        exact ite_eq_right fun h => h1 h.2
      · refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        simp only [ω₀, Prod.mk.injEq]
        exact ite_eq_right fun h => h2 h.1
  have hinner : ⟪pairFamilyVector (fun _ : Fin (m + 1) => ω₀),
      chainPosState (zeroPad (skewedGHZChain N s)) hN⟫_ℂ =
      (Real.sqrt (1 - s ^ 2) : ℂ) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, hpair_eq]
    rw [Finset.sum_eq_single τ₀]
    · simp only [ite_true, map_one, mul_one, chainPosState_apply, mpvFamily,
        skewedGHZChain, zeroPad_ofChain, τ₀]
      have hlist : (List.ofFn fun k : Fin (m + 1) =>
          polarPosTensor (chainBlockTensor (skewedGHZChainTensor N s) hN k)
            (finProdFinEquiv (0, 0))) =
          List.ofFn fun k : Fin (m + 1) =>
            Matrix.single (0 : Fin 2) 0
              ((∏ j : Fin (ℓ k), skewedGHZWeight N s (blockSite hN k j) 0 : ℝ) : ℂ) :=
        List.ofFn_inj.mpr (funext fun k => polarPosTensor_skewedGHZ_zero hs0 hN (hℓ k))
      rw [hlist, prod_ofFn_single_diag, ite_eq_left (fun _ => rfl), Matrix.trace_single_eq_same]
      have hprod : (∏ k : Fin (m + 1),
          ((∏ j : Fin (ℓ k), skewedGHZWeight N s (blockSite hN k j) 0 : ℝ) : ℂ)) =
          ∏ i : Fin N, (skewedGHZWeight N s i 0 : ℂ) := by
        push_cast
        rw [← Fintype.prod_sigma (fun p : Σ k : Fin (m + 1), Fin (ℓ k) =>
          (skewedGHZWeight N s (blockSite hN p.1 p.2) 0 : ℂ))]
        exact Fintype.prod_equiv (blockSigmaEquiv hN) _ _ fun _ => rfl
      rw [hprod, prod_skewedGHZWeight]
      rfl
    · intro τ _ hτ; simp [hτ]
    · simp
  rw [hinner, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- **Quadratic error bound for pair approximation of `skewedGHZChain N s`:**
for every `s ∈ [0, 1]` and every positive-block partition, `1 - √(1 - s²) ≤ s²`. -/
theorem isPairApproximable_skewedGHZChain_sq {N M : ℕ} [NeZero N] {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ℓ : Fin M → ℕ) (hN : ∑ k, ℓ k = N)
    (hℓ : ∀ k, 0 < ℓ k) :
    IsPairApproximable (skewedGHZChain N s) hN (s ^ 2) := by
  obtain ⟨hne, ω, hω, hδ⟩ := isPairApproximable_skewedGHZChain hs0 hs1 ℓ hN hℓ
  refine ⟨hne, ω, hω, hδ.trans ?_⟩
  have ht0 : 0 ≤ 1 - s ^ 2 := by nlinarith only [hs0, hs1]
  have hle : 1 - s ^ 2 ≤ Real.sqrt (1 - s ^ 2) := by
    simpa [Real.sqrt_sq ht0] using Real.sqrt_le_sqrt (by
        nlinarith only [ht0] : (1 - s ^ 2) ^ 2 ≤ 1 - s ^ 2)
  linarith

/-! ### Connected-correlation infidelity and linear depth lower bounds -/

/-- **Infidelity lower bound for shallow circuits preparing `skewedGHZChain N s`.**
On a ring with `N > 4T + 4`, every unit state `ψ` prepared in depth `T` satisfies
`1 - |⟨ψ | φ_N⟩| ≥ (2 / 9) (1 - s²)² s⁴`, as separated Pauli-`Z` observables have connected
correlation `4 (1 - s²) s²` in `√(1 - s²) |0ᴺ⟩ + s |1ᴺ⟩` and zero in `ψ`.

Source: arXiv:2307.01696, Supplemental Material, proof of Theorem 1 (vanishing connected
correlations beyond ring distance `2T`). -/
theorem skewedGHZChain_infidelity_lower_bound {N T : ℕ} [NeZero N] {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {ψ : MPVSpace (Fin 2) N} (hψ : ‖ψ‖ = 1)
    (hprep : IsPreparedInDepth (Geometry.ring N) T (fun σ => ψ σ)) (hN : 4 * T + 4 < N) :
    (2 : ℝ) / 9 * (1 - s ^ 2) ^ 2 * s ^ 4 ≤
      1 - ‖⟪ψ, (‖state (skewedGHZChain N s)‖ : ℂ)⁻¹ •
        state (skewedGHZChain N s)⟫_ℂ‖ := by
  have hnormA : ‖state (skewedGHZChain N s)‖ = 1 := norm_state_skewedGHZChain N hs0 hs1
  rw [hnormA, Complex.ofReal_one, inv_one, one_smul, state_skewedGHZChain]
  let c : ℝ := Real.sqrt (1 - s ^ 2)
  let φ : (Fin N → Fin 2) → ℂ := ghzState (ι := Fin N) ![(c : ℂ), (s : ℂ)]
  have hc2 : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith only [hs0, hs1])
  have hcs : star (c : ℂ) * (c : ℂ) + star (s : ℂ) * (s : ℂ) = 1 := by
    simp only [Complex.star_def, Complex.conj_ofReal]
    norm_cast
    linarith only [hc2]
  have hφ : ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ (Fin N → Fin 2))‖ = 1 :=
    norm_ghzState_two hcs
  have hψ' : ‖(WithLp.toLp 2 (fun σ => ψ σ) : EuclideanSpace ℂ (Fin N → Fin 2))‖ = 1 := by
    simpa using hψ
  have hψdot : star (fun σ => ψ σ) ⬝ᵥ (fun σ => ψ σ) = 1 := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ
    rw [hψ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    simpa using h1
  obtain ⟨i, j, -, hsep, -⟩ := ManyBody.exists_isGraphSeparated_cycleGraph_singletons_notMem hN
  let Z (l : Fin N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
    diagonal (fun σ => if σ l = 0 then 1 else -1)
  have hZu (l : Fin N) : Z l ∈ unitary _ := by
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
    simp only [Z, diagonal_conjTranspose, diagonal_mul_diagonal]
    convert (diagonal_one : diagonal (fun _ : Fin N → Fin 2 => (1 : ℂ)) = 1) using 1
    congr 1; funext σ; split_ifs with h <;> simp [h]
  have hZs (l : Fin N) : Z l ∈ ManyBody.supportedOperators (fun _ => Fin 2) {l} :=
    ManyBody.diagonal_mem_supportedOperators fun σ τ h => by
      simp only [h l (Finset.mem_singleton_self l)]
  have hcovψ : star (fun σ => ψ σ) ⬝ᵥ ((Z i * Z j) *ᵥ (fun σ => ψ σ)) -
      star (fun σ => ψ σ) ⬝ᵥ (Z i *ᵥ (fun σ => ψ σ)) *
        star (fun σ => ψ σ) ⬝ᵥ (Z j *ᵥ (fun σ => ψ σ)) = 0 :=
    sub_eq_zero.mpr (hprep.dotProduct_mul_eq_of_isGraphSeparated hψdot hsep (hZs i) (hZs j))
  have hZφ (l : Fin N) : star φ ⬝ᵥ (Z l *ᵥ φ) = ((c ^ 2 - s ^ 2 : ℝ) : ℂ) := by
    change star (ghzState (ι := Fin N) ![(c : ℂ), (s : ℂ)]) ⬝ᵥ
      (diagonal (fun σ : Fin N → Fin 2 => if σ l = 0 then (1 : ℂ) else -1) *ᵥ
        ghzState (ι := Fin N) ![(c : ℂ), (s : ℂ)]) = _
    rw [dotProduct_ghzState_diagonal_mulVec, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal,
      ite_true, one_ne_zero, ite_false]
    push_cast; ring
  have hZZφ : star φ ⬝ᵥ ((Z i * Z j) *ᵥ φ) = 1 := by
    change star (ghzState (ι := Fin N) ![(c : ℂ), (s : ℂ)]) ⬝ᵥ
      ((diagonal _ * diagonal _) *ᵥ ghzState (ι := Fin N) ![(c : ℂ), (s : ℂ)]) = 1
    rw [diagonal_mul_diagonal, dotProduct_ghzState_diagonal_mulVec, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal,
      ite_true, one_ne_zero, ite_false, mul_one, neg_mul, one_mul, neg_neg]
    exact_mod_cast (by linarith only [hc2] : c * c + s * s = 1)
  have hcovφ : star φ ⬝ᵥ ((Z i * Z j) *ᵥ φ) -
      star φ ⬝ᵥ (Z i *ᵥ φ) * star φ ⬝ᵥ (Z j *ᵥ φ) =
      ((4 * (1 - s ^ 2) * s ^ 2 : ℝ) : ℂ) := by
    rw [hZZφ, hZφ i, hZφ j]; norm_cast; nlinarith only [hc2]
  obtain ⟨u, hu, heq⟩ := exists_norm_sub_smul_sq_eq hψ hφ
  have huφ : ‖(WithLp.toLp 2 (u • φ) : EuclideanSpace ℂ (Fin N → Fin 2))‖ = 1 := by
    change ‖u • (WithLp.toLp 2 φ : EuclideanSpace ℂ (Fin N → Fin 2))‖ = 1
    rw [norm_smul, hu, hφ, mul_one]
  let η := ‖(WithLp.toLp 2 (fun σ => ψ σ) - WithLp.toLp 2 (u • φ) :
    EuclideanSpace ℂ (Fin N → Fin 2))‖
  have hdiff := norm_covariance_sub_le hψ' huφ (hZu i) (hZu j)
  simp only [star_smul_dotProduct_mulVec_smul hu, hcovψ, hcovφ, zero_sub, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
        nlinarith only [hc2] : 0 ≤ 4 * (1 - s ^ 2) * s ^ 2)]
    at hdiff
  have hη : (2 : ℝ) / 3 * (1 - s ^ 2) * s ^ 2 ≤ η := by linarith only [hdiff]
  have hηsq : ((2 : ℝ) / 3 * (1 - s ^ 2) * s ^ 2) ^ 2 ≤ η ^ 2 :=
    pow_le_pow_left₀ (by nlinarith only [hc2]) hη 2
  have heq' : η ^ 2 = 2 * (1 - ‖⟪ψ, WithLp.toLp 2 φ⟫_ℂ‖) := heq
  linarith only [heq', hηsq]

/-- Preparing `skewedGHZChain N s` to overlap error strictly below `(2 / 9) (1 - s²)² s⁴` forces
`N ≤ 4T + 4`. -/
theorem length_le_of_skewedGHZChain_infidelity_lt {N T : ℕ} [NeZero N] {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {ψ : MPVSpace (Fin 2) N} (hψ : ‖ψ‖ = 1)
    (hprep : IsPreparedInDepth (Geometry.ring N) T (fun σ => ψ σ))
    (herr : 1 - ‖⟪ψ, (‖state (skewedGHZChain N s)‖ : ℂ)⁻¹ •
      state (skewedGHZChain N s)⟫_ℂ‖ < (2 : ℝ) / 9 * (1 - s ^ 2) ^ 2 * s ^ 4) :
    N ≤ 4 * T + 4 := by
  by_contra hlt
  exact not_le_of_gt herr (skewedGHZChain_infidelity_lower_bound hs0 hs1 hψ hprep (by omega))

/-- **Quantitative linear depth lower bound for `skewedGHZChain N s`.**
For any `s ∈ [0, 1]` and requested accuracy `ε < (2 / 9) (1 - s²)² s⁴`, preparing
`skewedGHZChain N s` to overlap error at most `ε` requires depth at least `(N - 4) / 4`. -/
theorem le_depth_of_skewedGHZChain_infidelity_le {N T : ℕ} [NeZero N] {s ε : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : ε < (2 : ℝ) / 9 * (1 - s ^ 2) ^ 2 * s ^ 4)
    {ψ : MPVSpace (Fin 2) N} (hψ : ‖ψ‖ = 1)
    (hprep : IsPreparedInDepth (Geometry.ring N) T (fun σ => ψ σ))
    (herr : 1 - ‖⟪ψ, (‖state (skewedGHZChain N s)‖ : ℂ)⁻¹ •
      state (skewedGHZChain N s)⟫_ℂ‖ ≤ ε) :
    ((N : ℝ) - 4) / 4 ≤ T := by
  have hle : (N : ℝ) ≤ 4 * (T : ℝ) + 4 := by
    exact_mod_cast length_le_of_skewedGHZChain_infidelity_lt hs0 hs1 hψ hprep (herr.trans_lt hε)
  linarith only [hle]

/-! ### Insufficiency of qualitative convergence for logarithmic depth -/

/-- **Qualitative convergence `δ_N → 0` does not imply `O(log(N / ε))` preparation depth.**
There exist an inhomogeneous qubit sequence `A_n` of constant bond dimension `2` on `n + 1` sites
and errors `δ_n → 0` (namely `δ_n = 1 / (n + 3)²`) such that:

1. Every state `state (A_n)` has norm `1`.
2. For every `n` and every partition of the `n + 1` sites into blocks of positive length, `A_n`
   satisfies `IsPairApproximable` with error `δ_n`.
3. No constants `C` and `N₀` allow every `n + 1 ≥ N₀` and accuracy `ε ∈ (0, 1]` to be prepared
   to overlap error at most `ε` in depth at most `C log((n + 1) / ε)`.

Thus the uniform exponential decay rate in the block length assumed by
`MPSPreparation.exists_isPreparedInDepth_inhomogeneous_le_log_of_uniform_rate` is genuinely
necessary. Documented in `docs/paper-gaps/mswc24_inhomogeneous_scope.tex`. -/
theorem exists_inhomogeneous_tendsto_zero_not_log_depth :
    ∃ (A : ∀ n : ℕ, VaryingBondChain 2 2 (n + 1)) (δ : ℕ → ℝ),
      Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      (∀ n, ‖state (A n)‖ = 1) ∧
      (∀ (n M : ℕ) (ℓ : Fin M → ℕ) (hN : ∑ k, ℓ k = n + 1),
        (∀ k, 0 < ℓ k) → IsPairApproximable (A n) hN (δ n)) ∧
      ¬ ∃ (C : ℝ) (N₀ : ℕ), ∀ (n : ℕ), N₀ ≤ n + 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (ψ : MPVSpace (Fin 2) (n + 1)) (T : ℕ),
          ‖ψ‖ = 1 ∧ (T : ℝ) ≤ C * Real.log (((n + 1 : ℕ) : ℝ) / ε) ∧
          IsPreparedInDepth (Geometry.ring (n + 1)) T (fun σ => ψ σ) ∧
          1 - ‖⟪ψ, (‖state (A n)‖ : ℂ)⁻¹ • state (A n)⟫_ℂ‖ ≤ ε := by
  let s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 3)
  let A : ∀ n : ℕ, VaryingBondChain 2 2 (n + 1) := fun n => skewedGHZChain (n + 1) (s n)
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 3) ^ 2
  have hs0 : ∀ n, 0 ≤ s n := fun n => by dsimp [s]; positivity
  have hs1 : ∀ n, s n ≤ 1 := fun n => by
    dsimp [s]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hδ_eq : ∀ n, δ n = s n ^ 2 := fun n => by simp [δ, s]
  refine ⟨A, δ, ?_, fun n => norm_state_skewedGHZChain (n + 1) (hs0 n) (hs1 n),
    fun n M ℓ hN hℓ => by
      rw [hδ_eq n]
      exact isPairApproximable_skewedGHZChain_sq (hs0 n) (hs1 n) ℓ hN hℓ, ?_⟩
  · have hlin : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 3) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop
      (by simpa only [pow_two] using hlin.atTop_mul_atTop₀ hlin)
  · rintro ⟨C, N₀, hC⟩
    let K : ℝ := max C 0
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (160 * K + 10)
    let m : ℕ := max (max N₀ 2) m₀
    have hmN₀ : N₀ ≤ m := (le_max_left N₀ 2).trans (le_max_left _ _)
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (le_max_right N₀ 2).trans (le_max_left _ _)
    have hmK : 160 * K + 10 < (m : ℝ) :=
      hm₀.trans_le (by exact_mod_cast le_max_right (max N₀ 2) m₀)
    let n : ℕ := m ^ 2
    have hnN₀ : N₀ ≤ n + 1 := by
      have : m ≤ m ^ 2 := by nlinarith only []
      omega
    let ε : ℝ := 1 / (16 * ((n : ℝ) + 3) ^ 4)
    have hεpos : 0 < ε := by dsimp [ε]; positivity
    have hεle1 : ε ≤ 1 := by
      dsimp [ε]
      rw [div_le_one (by positivity)]
      have hpow : (1 : ℝ) ≤ ((n : ℝ) + 3) ^ 4 :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith only [hpow]
    obtain ⟨ψ, T, hψ, hT, hprep, herr⟩ := hC n hnN₀ ε hεpos hεle1
    have hsn3 : s n ≤ 1 / 3 := by
      dsimp [s]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hεlt : ε < (2 : ℝ) / 9 * (1 - s n ^ 2) ^ 2 * s n ^ 4 := by
      have hcoef : (1 : ℝ) / 8 < (2 : ℝ) / 9 * (1 - s n ^ 2) ^ 2 := by nlinarith only [hsn3,
          (hs0 n)]
      have hs4 : s n ^ 4 = 1 / ((n : ℝ) + 3) ^ 4 := by simp [s]
      have h2 : ε < (1 : ℝ) / 8 * s n ^ 4 := by
        rw [hs4]; dsimp [ε]; have : 0 < ((n : ℝ) + 3) ^ 4 := by positivity
        field_simp; linarith only []
      exact h2.trans (mul_lt_mul_of_pos_right hcoef (by rw [hs4]; positivity))
    have hlin_depth : (m : ℝ) ^ 2 + 1 ≤ 4 * (T : ℝ) + 4 := by
      have h := length_le_of_skewedGHZChain_infidelity_lt (hs0 n) (hs1 n) hψ hprep
        (herr.trans_lt hεlt)
      have h' : ((n + 1 : ℕ) : ℝ) ≤ 4 * (T : ℝ) + 4 := by exact_mod_cast h
      have hn_eq : ((n + 1 : ℕ) : ℝ) = (m : ℝ) ^ 2 + 1 := by dsimp [n]; push_cast; ring
      linarith only [h', hn_eq]
    have hratio_le : ((n + 1 : ℕ) : ℝ) / ε ≤ (2 * ((m : ℝ) + 1)) ^ 10 := by
      have hratio : ((n + 1 : ℕ) : ℝ) / ε =
          16 * ((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 3) ^ 4 := by dsimp [ε]; field_simp
      rw [hratio]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
        dsimp [n]; push_cast; linarith only [hmK]
      have hn3 : (n : ℝ) + 3 ≤ ((m : ℝ) + 1) ^ 2 := by dsimp [n]; push_cast; linarith only [hm2]
      calc 16 * ((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 3) ^ 4
          ≤ 2 ^ 10 * ((m : ℝ) + 1) ^ 2 * (((m : ℝ) + 1) ^ 2) ^ 4 := by
            gcongr; norm_num
        _ = (2 * ((m : ℝ) + 1)) ^ 10 := by ring
    have hlog_nonneg : 0 ≤ Real.log (((n + 1 : ℕ) : ℝ) / ε) := by
      refine Real.log_nonneg ?_
      rw [one_le_div hεpos]
      exact hεle1.trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    have hlog_le : Real.log (((n + 1 : ℕ) : ℝ) / ε) ≤ 20 * ((m : ℝ) + 1) := by
      have h1 : Real.log (((n + 1 : ℕ) : ℝ) / ε) ≤ Real.log ((2 * ((m : ℝ) + 1)) ^ 10) :=
        Real.log_le_log (by positivity) hratio_le
      rw [Real.log_pow, Nat.cast_ofNat] at h1
      have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1))
      linarith only [h1, h2]
    have hT_le : (T : ℝ) ≤ 20 * K * ((m : ℝ) + 1) := by
      calc (T : ℝ) ≤ C * Real.log (((n + 1 : ℕ) : ℝ) / ε) := hT
        _ ≤ K * Real.log (((n + 1 : ℕ) : ℝ) / ε) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) hlog_nonneg
        _ ≤ K * (20 * ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left hlog_le (le_max_right C 0)
        _ = 20 * K * ((m : ℝ) + 1) := by ring
    nlinarith only [hmK, hlin_depth, hT_le]

end MPSPreparation
