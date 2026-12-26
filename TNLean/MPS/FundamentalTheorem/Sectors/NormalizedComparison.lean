/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.Blocking
public import TNLean.MPS.CanonicalForm.BNTPresentation.LeftCanonical
import TNLean.MPS.CanonicalForm.BNTPresentation.PreparedBlocksNormalized
import TNLean.MPS.CanonicalForm.BNTPresentation.SectorBlocking
import TNLean.MPS.FundamentalTheorem.Sectors.Fundamental
import TNLean.MPS.FundamentalTheorem.Sectors.CoeffIdentity
import TNLean.MPS.FundamentalTheorem.Sectors.Presentation
import TNLean.MPS.Tensor.Physical.Blocking
import TNLean.MPS.Transfer.Irreducible.CommonBlockingPeriod
import QICLean.Analysis.Order.ComplexPhasePositivity

/-!
# Comparison of normalized presentations by bases of normal tensors

arXiv:1606.00608, line 246, normalizes a canonical form by `|μ_k| ≤ 1` with equality for some `k`.
Two tensors with a nonzero vector at some positive length have, after one common blocking, such
normalized presentations up to a positive scale per site
(`exists_common_blocking_normalized_isLeftCanonicalBNTPresentation_pair`).

If the vectors of two normalized presentations agree up to `γ ^ N`, then `|γ| = 1`, and the
bases and the copy weights match (`normalized_bnt_geometric_proportional_comparison`). In
particular the scales of two tensors with equal vectors agree.

**Local fix (nonzero coefficients):** `SectorDecomposition` retains only nonzero
copy weights; see
`https://sirui-lu.com/QICLean/paper-gaps/cpsv16_bnt_uniqueness_zero_coefficient.pdf`
(pointer in `docs/paper-gaps/cpsv16_bnt_uniqueness_zero_coefficient.tex`).

## References

* arXiv:1606.00608 (`Papers/1606.00608/MPDO-22-12-17-2.tex`): lines 237--246,
  349--361, 1155--1163, 1167--1199.
* `docs/paper-gaps/cpsv16_cf_normalization_and_proportional_comparison.tex`.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators
open Filter Topology

namespace MPSTensor

/-- **Line-246 weight-modulus rigidity across matched sectors.**

If two sector decompositions satisfy line-246 normalization (`‖μ‖ ≤ 1` with a
unit-modulus witness) and their matched copy weights satisfy
`P.weight (β k) (τ k q) = γ * ζ k * Q.weight k q` with `‖ζ k‖ = 1`, then
comparing maximal weight moduli forces `‖γ‖ = 1` (arXiv:1606.00608, line 246
and Appendix A, lines 1184--1188). -/
theorem norm_scale_eq_one_of_normalized_matched_weights {α : Type*}
    {P Q : SectorDecomposition α}
    (hP_le : ∀ j q, ‖P.weight j q‖ ≤ 1) (hP_unit : ∃ j q, ‖P.weight j q‖ = 1)
    (hQ_le : ∀ k q, ‖Q.weight k q‖ ≤ 1) (hQ_unit : ∃ k q, ‖Q.weight k q‖ = 1)
    (β : Fin Q.basisCount ≃ Fin P.basisCount)
    (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)))
    (ζ : Fin Q.basisCount → ℂ) (hζ : ∀ k, ‖ζ k‖ = 1) {γ : ℂ}
    (hWeight : ∀ (k : Fin Q.basisCount) (q : Fin (Q.copies k)),
      P.weight (β k) (τ k q) = γ * ζ k * Q.weight k q) :
    ‖γ‖ = 1 := by
  have hNormRel : ∀ k q, ‖P.weight (β k) (τ k q)‖ = ‖γ‖ * ‖Q.weight k q‖ := fun k q => by
    rw [hWeight k q, norm_mul, norm_mul, hζ k, mul_one]
  have hLe : ‖γ‖ ≤ 1 := by
    obtain ⟨k₀, q₀, hk₀⟩ := hQ_unit
    have h := hNormRel k₀ q₀; rw [hk₀, mul_one] at h
    exact h ▸ hP_le (β k₀) (τ k₀ q₀)
  have hGe : 1 ≤ ‖γ‖ := by
    obtain ⟨j₁, q₁, hj₁⟩ := hP_unit
    obtain ⟨k₁, rfl⟩ := β.surjective j₁
    have h := hNormRel k₁ ((τ k₁).symm q₁)
    rw [(τ k₁).apply_symm_apply, hj₁] at h
    calc (1 : ℝ) = ‖γ‖ * ‖Q.weight k₁ ((τ k₁).symm q₁)‖ := h
      _ ≤ ‖γ‖ * 1 := mul_le_mul_of_nonneg_left (hQ_le k₁ _) (norm_nonneg γ)
      _ = ‖γ‖ := mul_one _
  exact le_antisymm hLe hGe

variable {α : Type*} [Fintype α]

/-- Reblock a single line-246 normalized presentation from `p₁` to `p = p₁ * q`. -/
private lemma reblock_normalized_presentation
    {D p₁ q p : ℕ} (hq : 0 < q) (hp : p = p₁ * q)
    {A : MPTensor α (Fin D)} {m : ℝ} {P₁ : SectorDecomposition (Fin p₁ → α)}
    (hP₁ : IsLeftCanonicalBNTPresentation P₁)
    (hP₁_le : ∀ j r, ‖P₁.weight j r‖ ≤ 1) (hP₁_unit : ∃ j r, ‖P₁.weight j r‖ = 1)
    (hEq : ∀ N : ℕ, 0 < N → ∀ σ : Fin N → Fin p₁ → α,
      mpv (Kraus.block A p₁) σ = (m : ℂ) ^ N * mpv P₁.toTensor σ) :
    ∃ P : SectorDecomposition (Fin p → α), IsLeftCanonicalBNTPresentation P ∧
      (∀ j r, ‖P.weight j r‖ ≤ 1) ∧ (∃ j r, ‖P.weight j r‖ = 1) ∧
      ∀ N : ℕ, 0 < N → ∀ σ : Fin N → Fin p → α,
        mpv (Kraus.block A p) σ = ((m ^ q : ℝ) : ℂ) ^ N * mpv P.toTensor σ := by
  classical
  let e := nestedBlockEquiv α hp
  refine ⟨(P₁.block q).reindexPhysical e,
    SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical
      (SectorDecomposition.IsLeftCanonicalBNTPresentation.block hP₁ hq) e,
    fun j r => by
      change ‖(P₁.weight j r) ^ q‖ ≤ 1
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hP₁_le j r),
    by obtain ⟨j₀, r₀, hu⟩ := hP₁_unit
       exact ⟨j₀, r₀, by change ‖(P₁.weight j₀ r₀) ^ q‖ = 1; rw [norm_pow, hu, one_pow]⟩,
    fun N hN σ => by
      rw [← reindexPhysical_nestedBlockEquiv_block_block A hp, mpv_reindexPhysical,
        mpv_block_eq_mpv_blockConfig, hEq (N * q) (Nat.mul_pos hN hq),
        ← mpv_block_eq_mpv_blockConfig P₁.toTensor q,
        SectorDecomposition.sameMPV_block_toTensor P₁ q N]
      change (m : ℂ) ^ (N * q) * mpv (P₁.block q).toTensor (fun n => e (σ n)) =
        ((m ^ q : ℝ) : ℂ) ^ N * mpv (Kraus.reindexPhysical e (P₁.block q).toTensor) σ
      rw [mpv_reindexPhysical, Complex.ofReal_pow, ← pow_mul, Nat.mul_comm q N]⟩

/-- **Common-blocking line-246 normalized BNT presentations for two tensors.**

For two nonzero-MPV tensors `A, B`, produces a common blocking `p > 0`, scales
`m_A, m_B > 0`, and line-246 normalized left-canonical BNT decompositions `P, Q`
satisfying `V^(N)(A^[p]) = m_A^N V^(N)(P)` and `V^(N)(B^[p]) = m_B^N V^(N)(Q)`
at every positive length `N` (arXiv:1606.00608, lines 237--246 and 271--279;
`docs/paper-gaps/cpsv16_cf_normalization_and_proportional_comparison.tex`). -/
theorem exists_common_blocking_normalized_isLeftCanonicalBNTPresentation_pair
    {DA DB : ℕ} (A : MPTensor α (Fin DA)) (B : MPTensor α (Fin DB))
    (hNZA : ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0)
    (hNZB : ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv B σ ≠ 0) :
    ∃ p : ℕ, 0 < p ∧ ∃ (mA mB : ℝ), 0 < mA ∧ 0 < mB ∧
      ∃ P Q : SectorDecomposition (Fin p → α),
        IsLeftCanonicalBNTPresentation P ∧ IsLeftCanonicalBNTPresentation Q ∧
        (∀ j q, ‖P.weight j q‖ ≤ 1) ∧ (∃ j q, ‖P.weight j q‖ = 1) ∧
        (∀ k q, ‖Q.weight k q‖ ≤ 1) ∧ (∃ k q, ‖Q.weight k q‖ = 1) ∧
        (∀ N : ℕ, 0 < N → ∀ σ : Fin N → Fin p → α,
          mpv (Kraus.block A p) σ = (mA : ℂ) ^ N * mpv P.toTensor σ) ∧
        (∀ N : ℕ, 0 < N → ∀ σ : Fin N → Fin p → α,
          mpv (Kraus.block B p) σ = (mB : ℂ) ^ N * mpv Q.toTensor σ) := by
  obtain ⟨pA, hpA, mA, hmA, PA, hPA, hPA_le, hPA_unit, hEqA⟩ :=
    exists_isLeftCanonicalBNTPresentation_afterBlocking_pos_normalized A hNZA
  obtain ⟨pB, hpB, mB, hmB, PB, hPB, hPB_le, hPB_unit, hEqB⟩ :=
    exists_isLeftCanonicalBNTPresentation_afterBlocking_pos_normalized B hNZB
  obtain ⟨P, hP, hP_le, hP_unit, hPeq⟩ :=
    reblock_normalized_presentation hpB (rfl : pA * pB = pA * pB) hPA hPA_le hPA_unit hEqA
  obtain ⟨Q, hQ, hQ_le, hQ_unit, hQeq⟩ :=
    reblock_normalized_presentation hpA (Nat.mul_comm pA pB) hPB hPB_le hPB_unit hEqB
  exact ⟨pA * pB, Nat.mul_pos hpA hpB, mA ^ pB, mB ^ pA, pow_pos hmA pB, pow_pos hmB pA,
    P, Q, hP, hQ, hP_le, hP_unit, hQ_le, hQ_unit, hPeq, hQeq⟩

/-- **Comparison of normalized presentations with geometrically proportional vectors.**

Let `P` and `Q` be left-canonical presentations by bases of normal tensors, normalized as in
line 246. If `V^(N)(P) = γ^N V^(N)(Q)` for all large `N`, with `γ ≠ 0`, then `‖γ‖ = 1`, the basis
tensors match up to unit phases `ζ_k` and unitary similarities, and the copy weights match up to
`γ ζ_k` (arXiv:1606.00608, line 246 and Appendix A, lines 1155--1199;
`docs/paper-gaps/cpsv16_cf_normalization_and_proportional_comparison.tex`). -/
theorem normalized_bnt_geometric_proportional_comparison
    {P Q : SectorDecomposition α}
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    (hP_le : ∀ j q, ‖P.weight j q‖ ≤ 1) (hP_unit : ∃ j q, ‖P.weight j q‖ = 1)
    (hQ_le : ∀ k q, ‖Q.weight k q‖ ≤ 1) (hQ_unit : ∃ k q, ‖Q.weight k q‖ = 1)
    {γ : ℂ} (hγ : γ ≠ 0)
    (hPQ : ∀ᶠ N : ℕ in atTop, ∀ σ : Fin N → α, mpv P.toTensor σ = γ ^ N * mpv Q.toTensor σ) :
    ‖γ‖ = 1 ∧
      ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
        (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
        (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)))
        (ζ : Fin Q.basisCount → ℂ)
        (U : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ),
        (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
        (∀ (k : Fin Q.basisCount) (i : α),
          Q.basis k i =
            ζ k • ((U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
              (cast (congr_arg (fun n => MPTensor α (Fin n)) (hDim k)) (P.basis (β k))) i *
              (U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ)) ∧
        ∀ (k : Fin Q.basisCount) (q : Fin (Q.copies k)),
          Q.weight k q = (γ * ζ k)⁻¹ * P.weight (β k) (τ k q) := by
  obtain ⟨β, hDim, ζ, U, hζ, hConj, hMpv, -⟩ :=
    fundamentalTheorem_proportional_canonicalForm_unitary hP hQ
      (hPQ.mono fun N hN => ⟨γ ^ N, pow_ne_zero N hγ, hN⟩)
  have hγζ k : γ * ζ k ≠ 0 := mul_ne_zero hγ (Complex.ne_zero_of_norm_eq_one (hζ k))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hPQ
  obtain ⟨N₂, hN₂⟩ := hP.eventually_li
  obtain ⟨τ, hτ⟩ := exists_copyEquiv_of_coeff_identity β (fun k => γ * ζ k) hγζ fun k =>
    ⟨max N₁ N₂, fun N hN => by
      rw [mul_pow]
      exact single_length_coeff_identity_of_linearIndependent β ζ N (γ ^ N) (hN₂ N (by omega))
        (hN₁ N (by omega)) (fun l σ => hMpv l N σ) k⟩
  exact ⟨norm_scale_eq_one_of_normalized_matched_weights hP_le hP_unit hQ_le hQ_unit β τ ζ hζ
    fun k q => by rw [hτ, mul_inv_cancel_left₀ (hγζ k)], β, hDim, τ, ζ, U, hζ, hConj, hτ⟩

end MPSTensor
