/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockCanonicalRigidity
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockZigzag
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockDoubleDualDuality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Multi-Block Global Dimension Positivity (ENO 2005, Theorem 2.3)

Completes the finite-dimensional matrix realization of Etingof–Nikshych–Ostrik 2005, Theorem 2.3
for every fusion ring `hN : MPOTensor.IsFusionRing Nf e dual`, every multiplicity table `M`
satisfying `M e x y = δ_{x,y}`, arbitrary `F : FusionFSymbols Nf` (with no unitarity,
normalization, or pentagon assumption), and every `L ∈ MultiBlockCoupledPentagonLocus F`:

* `MultiBlockWeakHopfData.exists_real_signed_fusion_dims`: normalizes the double-dual intertwiner
  `Φ_{a,b}^c` to an involution `Φ̂_{a,b}^c` with integer trace `Ñ_{a,b}^c = Tr(Φ̂_{a,b}^c) ∈ ℤ`
  satisfying `Ñ_{a,b}^c = Ñ_{a*,c}^b`, proves the character equation `∑_c Ñ_{a,b}^c d_c = d_a d_b`
  for `d_a = β_a γ_{a*}⁻¹` (`d_e = 1`, `d_{a*} = d_a`), and applies the Rayleigh quotient identity
  `d_a ‖d‖² = d_{a*}* ‖d‖²` to force `d_a ∈ ℝ` and `λ_t(L) = ∑_a d_a² ∈ ℝ_{≥ 1}`.
* `canonicalMultiBlockGlobalDim_eq_of_isFusionRing`: block-independence `λ_{t₁}(L) = λ_{t₂}(L)`.
* `canonicalMultiBlockGlobalDim_real_ge_one`: `λ_t(L) ∈ ℝ` and `1 ≤ λ_t(L)` for every `t : Fin s`.
* `hasNonzeroMultiBlockGlobalDim_of_isFusionRing`: unconditional elimination of
  `HasNonzeroMultiBlockGlobalDim` on the entire `MultiBlockCoupledPentagonLocus F`.

Source: Etingof–Nikshych–Ostrik 2005, Thm. 2.3; Garre-Rubio–Lootens–Molnár,
`arXiv:2203.12563v3`, §3.
-/

@[expose] public section

open MPOTensor
open scoped BigOperators

noncomputable section

namespace MPSTensor.MPOSymmetry

section SignedFusionDimensions

/-- The trace of an idempotent complex matrix equals the rank of its column space. -/
theorem trace_eq_finrank_range_of_mul_self {X : Type*} [Fintype X]
    {M : Matrix X X ℂ} (hM : M * M = M) :
    M.trace = (Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin M)) : ℂ) := by
  classical
  have hid : IsIdempotentElem (Matrix.mulVecLin M) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hM]
  rw [← (LinearMap.IsIdempotentElem.isProj_range _ hid).trace,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ X),
    LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin]

private theorem exists_int_trace_of_mul_self_eq_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A *ₘ A = 1) :
    ∃ k : ℤ, A.trace = (k : ℂ) := by
  let Q : Matrix (Fin n) (Fin n) ℂ := (2 : ℂ)⁻¹ • (1 + A)
  have hQ : Q * Q = Q := by
    dsimp only [Q]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hA]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    ring
  have htrQ := trace_eq_finrank_range_of_mul_self hQ
  have htr : A.trace = 2 * Q.trace - (n : ℂ) := by
    dsimp only [Q]
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul]
    ring
  refine ⟨2 * (Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin Q)) : ℤ) - (n : ℤ), ?_⟩
  rw [htr, htrQ]; push_cast; ring

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
variable {e : Fin r} {dual : Fin r → Fin r} {F : FusionFSymbols Nf}
variable {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}

private theorem exists_beta_sq_eq (hd : MultiBlockWeakHopfData Nf M e dual F L K) :
    ∃ β : Fin r → ℂ,
      (∀ a, β a ≠ 0) ∧
      β e = 1 ∧
      (∀ a, β (dual a) = (β a)⁻¹) ∧
      (∀ a, β a * β a = hd.γ (dual a) * (hd.γ a)⁻¹) := by
  have hsq : ∀ a : Fin r, ∃ z : ℂ, z * z = hd.γ (dual a) * (hd.γ a)⁻¹ := fun a ↦ by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (hd.γ (dual a) * (hd.γ a)⁻¹)
      (by norm_num : 0 < 2)
    exact ⟨z, by simpa [pow_two] using hz⟩
  choose z hz using hsq
  have hz_ne : ∀ a, z a ≠ 0 := fun a h0 ↦ by
    have h1 := hz a; rw [h0, zero_mul] at h1
    exact mul_ne_zero (hd.hγ (dual a)) (inv_ne_zero (hd.hγ a)) h1.symm
  let β : Fin r → ℂ := fun a ↦
    if dual a = a then 1 else if a < dual a then z a else (z (dual a))⁻¹
  refine ⟨β, ?_, ?_, ?_, ?_⟩
  · intro a; dsimp only [β]
    split_ifs
    · exact one_ne_zero
    · exact hz_ne a
    · exact inv_ne_zero (hz_ne (dual a))
  · simp [β, hd.hN.dual_unit]
  · intro a; dsimp only [β]
    by_cases h1 : dual a = a
    · simp [h1]
    · rcases lt_or_gt_of_ne (Ne.symm h1) with hlt | hgt
      · simp only [h1, hlt, hd.hN.dual_dual, ↓reduceIte, not_lt_of_gt hlt, Ne.symm h1]
      · simp only [h1, not_lt_of_gt hgt, hgt, hd.hN.dual_dual, ↓reduceIte, Ne.symm h1, inv_inv]
  · intro a; dsimp only [β]
    by_cases h1 : dual a = a
    · simp only [h1, ↓reduceIte, mul_one, mul_inv_cancel₀ (hd.hγ a)]
    · rcases lt_or_gt_of_ne (Ne.symm h1) with hlt | hgt
      · simp only [h1, hlt, ↓reduceIte]; exact hz a
      · have hnot : ¬ a < dual a := not_lt_of_gt hgt
        simp only [h1, hnot, ↓reduceIte]
        have hzd := hz (dual a)
        rw [hd.hN.dual_dual] at hzd
        rw [← mul_inv, hzd]
        field_simp [hd.hγ a, hd.hγ (dual a)]

/-- **Finite-dimensional ENO Theorem 2.3 on `MultiBlockWeakHopfData`:** there exist real
signed fusion dimensions `d : Fin r → ℝ` with `d e = 1`, `d (dual a) = d a`, and
`λ_t(L) = ∑ a, (d a)²` for every `t : Fin s`. -/
theorem MultiBlockWeakHopfData.exists_real_signed_fusion_dims
    (hd : MultiBlockWeakHopfData Nf M e dual F L K) :
    ∃ d : Fin r → ℝ,
      d e = 1 ∧
      (∀ a, d (dual a) = d a) ∧
      (∀ t : Fin s, canonicalMultiBlockGlobalDim hd.hN hd.hMe L t =
        ((∑ a : Fin r, (d a) ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨β, hβne, hβe, hβdual, hβsq⟩ := exists_beta_sq_eq hd
  let Φhat : ∀ a b c : Fin r, Matrix (Fin (Nf a b c)) (Fin (Nf a b c)) ℂ :=
    fun a b c ↦ (β a * β b * (β c)⁻¹) • doubleDualPhi hd.hN F a b c
  have hΦhat_sq : ∀ a b c, Φhat a b c *ₘ Φhat a b c = 1 := fun a b c ↦ by
    dsimp only [Φhat]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hd.doubleDualPhi_sq, smul_smul]
    have hsc : (β a * β b * (β c)⁻¹) * (β a * β b * (β c)⁻¹) *
        ((hd.γ a * (hd.γ (dual a))⁻¹) * (hd.γ b * (hd.γ (dual b))⁻¹) *
          (hd.γ c * (hd.γ (dual c))⁻¹)⁻¹) = 1 := by
      have h1 : (β a * β b * (β c)⁻¹) * (β a * β b * (β c)⁻¹) =
          (β a * β a) * (β b * β b) * (β c * β c)⁻¹ := by
        field_simp [hβne a, hβne b, hβne c]
      rw [h1, hβsq a, hβsq b, hβsq c]
      field_simp [hd.hγ a, hd.hγ (dual a), hd.hγ b, hd.hγ (dual b), hd.hγ c, hd.hγ (dual c)]
    rw [hsc, one_smul]
  choose tildeN htildeN using fun a b c ↦ exists_int_trace_of_mul_self_eq_one (hΦhat_sq a b c)
  have htildeN_cyc : ∀ a b c, tildeN a b c = tildeN b (dual c) (dual a) := fun a b c ↦ by
    apply Int.cast_injective (α := ℂ)
    rw [← htildeN a b c, ← htildeN b (dual c) (dual a)]
    dsimp only [Φhat]
    rw [Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      trace_doubleDualPhi_cyclic hd.hN F a b c, hβdual c, hβdual a, inv_inv]
    ring
  have htildeN_dual : ∀ a b c, tildeN a b c = tildeN (dual b) (dual a) (dual c) := fun a b c ↦ by
    apply Int.cast_injective (α := ℂ)
    rw [← htildeN a b c, ← htildeN (dual b) (dual a) (dual c)]
    dsimp only [Φhat]
    rw [Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      hd.trace_doubleDualPhi_dual_inv a b c]
    dsimp only [MultiBlockWeakHopfData.doubleDualPhiInv]
    rw [Matrix.trace_smul, smul_eq_mul, ← mul_assoc]
    congr 1
    simp only [hd.hN.dual_dual, ← hβsq, hβdual]
    field_simp [hβne a, hβne b, hβne c]
  have htildeN_trans : ∀ a b c, tildeN a b c = tildeN (dual a) c b := fun a b c ↦ by
    calc tildeN a b c
        = tildeN b (dual c) (dual a) := htildeN_cyc a b c
      _ = tildeN (dual c) (dual (dual a)) (dual b) := htildeN_cyc b (dual c) (dual a)
      _ = tildeN (dual (dual (dual a))) (dual (dual c)) (dual (dual b)) := htildeN_dual _ _ _
      _ = tildeN (dual a) c b := by simp only [hd.hN.dual_dual]
  let dc : Fin r → ℂ := fun a ↦ β a * (hd.γ (dual a))⁻¹
  have hdc_e : dc e = 1 := by
    dsimp only [dc]; rw [hβe, hd.hN.dual_unit, hd.hγe]; simp
  have hdc_dual : ∀ a, dc (dual a) = dc a := fun a ↦ by
    dsimp only [dc]; rw [hβdual a, hd.hN.dual_dual]
    have h1 := hβsq a
    have h2 : hd.γ (dual a) = β a * β a * hd.γ a := by
      rw [h1, mul_assoc, inv_mul_cancel₀ (hd.hγ a), mul_one]
    rw [h2]; field_simp [hβne a, hd.hγ a]
  have hdc_sq : ∀ a, dc a * dc a = (hd.γ a)⁻¹ * (hd.γ (dual a))⁻¹ := fun a ↦ by
    dsimp only [dc]
    have h1 : β a * (hd.γ (dual a))⁻¹ * (β a * (hd.γ (dual a))⁻¹) =
        (β a * β a) * (hd.γ (dual a))⁻¹ * (hd.γ (dual a))⁻¹ := by ring
    rw [h1, hβsq a]; field_simp [hd.hγ a, hd.hγ (dual a)]
  have hchar : ∀ a b, ∑ c : Fin r, (tildeN a b c : ℂ) * dc c = dc a * dc b := fun a b ↦ by
    have htr_eq : ∑ w : Fin s, (hd.fusPivotalPhiMat a b w hd.t₀).trace =
        ∑ w : Fin s, (hd.seqPivotalMat a b w hd.t₀).trace := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← hd.pivotal_coprod_eq a b w hd.t₀, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        hd.hKL, Matrix.one_mul]
    have hLHS : ∑ w : Fin s, (hd.fusPivotalPhiMat a b w hd.t₀).trace =
        ∑ c : Fin r, (hd.γ (dual c))⁻¹ * (doubleDualPhi hd.hN F a b c).trace := by
      have h1 : ∀ w : Fin s, (hd.fusPivotalPhiMat a b w hd.t₀).trace =
          ∑ c : Fin r, (hd.pivotalMat c w hd.t₀).trace * (doubleDualPhi hd.hN F a b c).trace :=
        fun w ↦ by
          simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sigma, Fintype.sum_prod_type,
            MultiBlockWeakHopfData.fusPivotalPhiMat, ↓reduceDIte]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp only [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← Finset.sum_mul, hd.sum_trace_pivotalMat c hd.t₀]
    have hRHS : ∑ w : Fin s, (hd.seqPivotalMat a b w hd.t₀).trace =
        (hd.γ (dual a))⁻¹ * (hd.γ (dual b))⁻¹ := by
      have h1 : ∀ w : Fin s, (hd.seqPivotalMat a b w hd.t₀).trace =
          ∑ z : Fin s, (hd.pivotalMat a z hd.t₀).trace * (hd.pivotalMat b w z).trace :=
        fun w ↦ by
          simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sigma, Fintype.sum_prod_type,
            MultiBlockWeakHopfData.seqPivotalMat, ↓reduceDIte]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          simp only [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ z : Fin s,
          (∑ w : Fin s, (hd.pivotalMat a z hd.t₀).trace * (hd.pivotalMat b w z).trace) =
            (hd.pivotalMat a z hd.t₀).trace * (hd.γ (dual b))⁻¹ := fun z ↦ by
        rw [← Finset.mul_sum, hd.sum_trace_pivotalMat b z]
      simp_rw [h2, ← Finset.sum_mul, hd.sum_trace_pivotalMat a hd.t₀]
    rw [hLHS, hRHS] at htr_eq
    have hmul := congrArg (fun z ↦ β a * β b * z) htr_eq
    rw [Finset.mul_sum] at hmul
    have hL2 : ∀ c : Fin r, β a * β b * ((hd.γ (dual c))⁻¹ * (doubleDualPhi hd.hN F a b c).trace) =
        (tildeN a b c : ℂ) * dc c := fun c ↦ by
      rw [← htildeN a b c]
      dsimp only [Φhat, dc]
      rw [Matrix.trace_smul, smul_eq_mul]
      have hc : (β c)⁻¹ * β c = 1 := inv_mul_cancel₀ (hβne c)
      linear_combination -(β a * β b * (hd.γ (dual c))⁻¹ *
        (doubleDualPhi hd.hN F a b c).trace) * hc
    simp_rw [hL2] at hmul
    rw [hmul]; dsimp only [dc]; ring
  let S : ℂ := ∑ b : Fin r, starRingEnd ℂ (dc b) * dc b
  have hS_ne : S ≠ 0 := by
    have hre : 0 < S.re := by
      have hre_eq : S.re = ∑ b : Fin r, Complex.normSq (dc b) := by
        dsimp only [S]
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
      rw [hre_eq]
      refine Finset.sum_pos' (fun b _ ↦ Complex.normSq_nonneg (dc b)) ⟨e, Finset.mem_univ e, ?_⟩
      rw [hdc_e, Complex.normSq_one]; exact zero_lt_one
    intro h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl _ hre
  have hdc_real : ∀ a : Fin r, dc a = ((dc a).re : ℂ) := fun a ↦ by
    have hQ1 : (∑ b : Fin r, ∑ c : Fin r, starRingEnd ℂ (dc b) * (tildeN a b c : ℂ) * dc c) =
        dc a * S := by
      have h1 : ∀ b : Fin r, (∑ c : Fin r, starRingEnd ℂ (dc b) * (tildeN a b c : ℂ) * dc c) =
          dc a * (starRingEnd ℂ (dc b) * dc b) := fun b ↦ by
        have hmul : (∑ c : Fin r, starRingEnd ℂ (dc b) * (tildeN a b c : ℂ) * dc c) =
            starRingEnd ℂ (dc b) * ∑ c : Fin r, (tildeN a b c : ℂ) * dc c := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hmul, hchar a b]; ring
      simp_rw [h1, ← Finset.mul_sum]; rfl
    have hQ2 : (∑ b : Fin r, ∑ c : Fin r, starRingEnd ℂ (dc b) * (tildeN a b c : ℂ) * dc c) =
        starRingEnd ℂ (dc a) * S := by
      rw [Finset.sum_comm]
      have h1 : ∀ c : Fin r, (∑ b : Fin r, starRingEnd ℂ (dc b) * (tildeN a b c : ℂ) * dc c) =
          starRingEnd ℂ (dc a) * (starRingEnd ℂ (dc c) * dc c) := fun c ↦ by
        have hconj : starRingEnd ℂ (∑ b : Fin r, (tildeN (dual a) c b : ℂ) * dc b) =
            ∑ b : Fin r, starRingEnd ℂ (dc b) * (tildeN a b c : ℂ) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [map_mul, map_intCast, htildeN_trans a b c, mul_comm]
        have hsum : (∑ b : Fin r, starRingEnd ℂ (dc b) * (tildeN a b c : ℂ) * dc c) =
            (∑ b : Fin r, starRingEnd ℂ (dc b) * (tildeN a b c : ℂ)) * dc c := by
          rw [Finset.sum_mul]
        rw [hsum, ← hconj, hchar (dual a) c, map_mul, hdc_dual a]
        ring
      simp_rw [h1, ← Finset.mul_sum]; rfl
    have hconj_eq : starRingEnd ℂ (dc a) = dc a :=
      mul_right_cancel₀ hS_ne (hQ2.symm.trans hQ1)
    apply Complex.ext
    · simp
    · have him := congrArg Complex.im hconj_eq
      simp only [Complex.conj_im] at him
      rw [Complex.ofReal_im]; linarith
  refine ⟨fun a ↦ (dc a).re, ?_, ?_, ?_⟩
  · dsimp only; rw [hdc_e, Complex.one_re]
  · intro a; dsimp only; rw [hdc_dual a]
  · intro t
    rw [hd.canonicalMultiBlockGlobalDim_eq_sum_gamma t]
    push_cast
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← hdc_sq a, hdc_real a, pow_two]; rfl

end SignedFusionDimensions

section MainGlobalDimPos

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
variable {e : Fin r} {dual : Fin r → Fin r}

/-- **Block-independence of canonical global dimension:** for every fusion ring and every
`L ∈ MultiBlockCoupledPentagonLocus F`, `λ_{t₁}(L) = λ_{t₂}(L)` for all `t₁, t₂ : Fin s`. -/
theorem canonicalMultiBlockGlobalDim_eq_of_isFusionRing (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (t₁ t₂ : Fin s) :
    canonicalMultiBlockGlobalDim hN hMe L t₁ = canonicalMultiBlockGlobalDim hN hMe L t₂ := by
  obtain ⟨K, ⟨hd⟩⟩ := exists_multiBlockWeakHopfData hN hMe t₁ hL
  rw [hd.canonicalMultiBlockGlobalDim_eq_sum_gamma t₁,
    hd.canonicalMultiBlockGlobalDim_eq_sum_gamma t₂]

/-- **ENO 2005, Theorem 2.3 (multi-block global dimension positivity):** for every fusion ring,
every multiplicity table `M` with `M e x y = δ_{x,y}`, arbitrary `F : FusionFSymbols Nf`, and
every `L ∈ MultiBlockCoupledPentagonLocus F`, each canonical block global dimension `λ_t(L)` is
a real number satisfying `1 ≤ λ_t(L)`. -/
theorem canonicalMultiBlockGlobalDim_real_ge_one (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (t : Fin s) :
    ∃ D : ℝ, 1 ≤ D ∧ canonicalMultiBlockGlobalDim hN hMe L t = (D : ℂ) := by
  obtain ⟨K, ⟨hd⟩⟩ := exists_multiBlockWeakHopfData hN hMe t hL
  obtain ⟨d, hde, _, hdim⟩ := hd.exists_real_signed_fusion_dims
  refine ⟨∑ a : Fin r, (d a) ^ 2, ?_, hdim t⟩
  have hge := Finset.single_le_sum (f := fun a : Fin r ↦ (d a) ^ 2)
    (fun a _ ↦ sq_nonneg (d a)) (Finset.mem_univ e)
  rw [hde, one_pow] at hge
  exact hge

/-- **Unconditional nonvanishing of canonical multi-block global dimension:** every fusion-ring
coupled-pentagon solution automatically satisfies `HasNonzeroMultiBlockGlobalDim` (without
unitarity, unitarizability, Haar cointegral, or pentagon assumptions on `F`). -/
theorem hasNonzeroMultiBlockGlobalDim_of_isFusionRing (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) :
    HasNonzeroMultiBlockGlobalDim hN hMe L := fun t ↦ by
  obtain ⟨D, hDge, hDeq⟩ := canonicalMultiBlockGlobalDim_real_ge_one hN hMe hL t
  rw [hDeq]
  exact Complex.ofReal_ne_zero.mpr (by linarith)

end MainGlobalDimPos
end MPSTensor.MPOSymmetry
