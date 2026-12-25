/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.QuarticWordExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.LineCompression
import TNLean.MPS.FundamentalTheorem.Refinement.LowDimWordExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.NondecreasingExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.FaithfulBlockDecomp
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularLowRank
import TNLean.MPS.FundamentalTheorem.Refinement.RectRankTwoCompression

/-!
# All-singular classification on `M_3(ℂ)` and low-dimension / rank-two word expansion

Proves the Dieudonné / Atkinson--Lloyd classification of all-singular subspaces of `M_3(ℂ)`
(`Matrix.allSingular_classification_fin_three`), delegating the rank-`≤ 1` dichotomy and rank-`2`
normal form to `RectRankTwoCompression`, and derives full `HasWordExpansion` for all irreducible
subspaces of dimension `d ≤ 4` (`Matrix.hasWordExpansion_of_irreducible_le_four`, combining
`hasWordExpansion_of_nondecreasing` and `hasWordExpansion_of_compressed_line`; the
classification is not used) and all arbitrary-dimension irreducible matrix-rank-`≤ 2` subspaces
(`Matrix.hasWordExpansion_of_irreducible_rank_le_two`). Channel and Theorem 4.1 consequences for
`D ≤ 4` (including all `D = 3` irreducible and multi-block targets) live in `QuarticRootRank`.

**Scope restriction (qutrit classification and `d ≤ 4` / rank-`≤ 2` word expansion):**
Resolves all-singular subspaces of `M_3(ℂ)` and establishes `HasWordExpansion` for irreducible
subspaces of dimension `d ≤ 4` and arbitrary-dimension irreducible rank-`≤ 2` subspaces for
arXiv:1708.00029, Theorem 4.1, lines 715--818; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open LinearMap (range)
open scoped Matrix BigOperators Pointwise

section QutritAllSingular
namespace Matrix

private abbrev QutritMat := Matrix (Fin 3) (Fin 3) ℂ
private abbrev QutritVec := Fin 3 → ℂ
private abbrev AllSingularCase (S : Submodule ℂ QutritMat) : Prop :=
  (∃ x : QutritVec, x ≠ 0 ∧ ∀ M ∈ S, M *ᵥ x = 0) ∨
  (∃ y : QutritVec, y ≠ 0 ∧ ∀ M ∈ S, Mᵀ *ᵥ y = 0) ∨
  (∃ V W : Submodule ℂ QutritVec, Module.finrank ℂ V = 2 ∧ Module.finrank ℂ W = 1 ∧
    ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
  (∃ P Q : QutritMat, IsUnit P ∧ IsUnit Q ∧ ∀ K : QutritMat, Kᵀ = -K ↔ ∃ M ∈ S, P * M * Q = K)

/-! ## Elementary helpers -/

private def lrMap (P Q : QutritMat) : QutritMat →ₗ[ℂ] QutritMat :=
  ⟨⟨fun M => P * M * Q, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => by simp⟩
private def ent (S : Submodule ℂ QutritMat) (i j : Fin 3) : S →ₗ[ℂ] ℂ :=
  ⟨⟨fun B => B.val i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
private def uMap (S : Submodule ℂ QutritMat) : S →ₗ[ℂ] (Fin 2 → ℂ) :=
  ⟨⟨fun B i => B.val i.castSucc 2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
private def vMap (S : Submodule ℂ QutritMat) : S →ₗ[ℂ] (Fin 2 → ℂ) :=
  ⟨⟨fun B i => B.val 2 i.castSucc, fun _ _ => rfl⟩, fun _ _ => rfl⟩
private theorem single_ne_zero (i : Fin 3) : (Pi.single i (1 : ℂ) : QutritVec) ≠ 0 := fun h =>
  (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h i)
private theorem eq_zero_of_two_mul {z : ℂ} (h : 2 * z = 0) : z = 0 :=
  (mul_eq_zero.mp h).resolve_left two_ne_zero
private theorem isUnit_iff_det_ne_zero' {M : QutritMat} : IsUnit M ↔ M.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
private theorem mulVecLin_inj_of_left_inv {M Mi : QutritMat} (h : Mi * M = 1) :
    Function.Injective M.mulVecLin := fun _ _ hEq => by
  simpa [Matrix.mulVec_mulVec, h] using congrArg (Mi *ᵥ ·) hEq
private theorem finrank_pos_of_ne_bot {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {W : Submodule ℂ V} (h : W ≠ ⊥) : 0 < finrank ℂ W :=
  Nat.pos_of_ne_zero fun h0 => h (Submodule.finrank_eq_zero.mp h0)
private theorem span_eq_of_finrank_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {W : Submodule ℂ V} (hW : finrank ℂ W = 1)
    {v : V} (hv : v ∈ W) (hv0 : v ≠ 0) : Submodule.span ℂ {v} = W :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
    (by rw [finrank_span_singleton hv0, hW])

/-! ## Rank-one branch via `RectRankTwoCompression` -/

private theorem allSingular_rank_le_one (S : Submodule ℂ QutritMat)
    (hRank : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 1) :
    (∃ x : QutritVec, x ≠ 0 ∧ ∀ M ∈ S, M *ᵥ x = 0) ∨
    (∃ y : QutritVec, y ≠ 0 ∧ ∀ M ∈ S, Mᵀ *ᵥ y = 0) := by
  rcases rank_le_one_dichotomy_rect S hRank with ⟨a, _, hImg⟩ | ⟨V, hV, hKer⟩
  · right
    obtain ⟨y, hy0, hya⟩ : ∃ y : QutritVec, y ≠ 0 ∧ y ⬝ᵥ a = 0 := by
      by_cases h0 : a 0 = 0
      · exact ⟨![1, 0, 0], fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 0),
          by simp [dotProduct, Fin.sum_univ_three, h0]⟩
      · exact ⟨![-a 1, a 0, 0], fun h => h0 (by simpa using congrFun h 1),
          by simp [dotProduct, Fin.sum_univ_three]; ring⟩
    exact ⟨y, hy0, fun B hB => by
      ext j; rw [show (Bᵀ *ᵥ y) j = y ⬝ᵥ (B *ᵥ Pi.single j 1) by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_single, mul_one]]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hImg B hB ⟨Pi.single j 1, rfl⟩)
      rw [← show c • a = B *ᵥ Pi.single j 1 from hc, dotProduct_smul, hya, smul_zero]; rfl⟩
  · left
    obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := V)
      fun hb => by rw [hb, finrank_bot] at hV; omega
    exact ⟨x, hx0, fun M hM => hKer M hM x hxV⟩

/-! ## All-singular classification on `M_3(ℂ)` -/

private theorem allSingular_pullback {S : Submodule ℂ QutritMat} {P Q : QutritMat}
    (hP : IsUnit P) (hQ : IsUnit Q) (hClass : AllSingularCase (S.map (lrMap P Q))) :
    AllSingularCase S := by
  obtain ⟨⟨P, Pi, hPPi, hPiP⟩, rfl⟩ := hP; obtain ⟨⟨Q, Qi, hQQi, hQiQ⟩, rfl⟩ := hQ
  change (∃ x, _) ∨ _ at hClass ⊢
  rcases hClass with ⟨x, hx0, hx⟩ | ⟨y, hy0, hy⟩ | ⟨V, W, hV, hW, hVW⟩ | ⟨P₁, Q₁, hP₁, hQ₁, hSk⟩
  · refine Or.inl ⟨Q *ᵥ x, fun h => hx0 (by
      simpa [Matrix.mulVec_mulVec, hQiQ] using congrArg (Qi *ᵥ ·) h), fun M hM => by
      have h1 := congrArg (Pi *ᵥ ·) (hx (P * M * Q) (Submodule.mem_map.mpr ⟨M, hM, rfl⟩))
      simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPiP] using h1⟩
  · refine Or.inr (Or.inl ⟨Pᵀ *ᵥ y, fun h => hy0 (by
      simpa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPPi] using congrArg (Piᵀ *ᵥ ·) h),
      fun M hM => by
      have h1 := congrArg (Qiᵀ *ᵥ ·) (hy (P * M * Q) (Submodule.mem_map.mpr ⟨M, hM, rfl⟩))
      rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_zero,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hQQi,
        Matrix.transpose_one, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨V.map Q.mulVecLin, W.map Pi.mulVecLin,
      (Submodule.equivMapOfInjective _ (mulVecLin_inj_of_left_inv hQiQ) V).symm.finrank_eq.trans hV,
      (Submodule.equivMapOfInjective _ (mulVecLin_inj_of_left_inv hPPi) W).symm.finrank_eq.trans hW,
      fun M hM _ ⟨v, hv, hEq⟩ => hEq ▸ Submodule.mem_map.mpr ⟨(P * M * Q) *ᵥ v,
        hVW _ (Submodule.mem_map.mpr ⟨M, hM, rfl⟩) v hv, by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPiP, Matrix.one_mul]⟩⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨P₁ * P, Q * Q₁, hP₁.mul ⟨⟨P, Pi, hPPi, hPiP⟩, rfl⟩,
      IsUnit.mul ⟨⟨Q, Qi, hQQi, hQiQ⟩, rfl⟩ hQ₁,
      fun K => (hSk K).trans ⟨fun ⟨_, ⟨M, hM, rfl⟩, hEq⟩ => ⟨M, hM, ?_⟩,
        fun ⟨M, hM, hEq⟩ => ⟨lrMap P Q M, ⟨M, hM, rfl⟩, ?_⟩⟩⟩)) <;>
      (rw [← hEq]; simp only [lrMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc])

/-- The coefficients of a two-variable cubic polynomial that vanishes identically. -/
private theorem coeff_eq_zero_of_cubic {k₁ k₂ k₃ a₁ a₂ a₃ b₁ b₂ b₃ : ℂ}
    (ev : ∀ s t : ℂ, (k₁ + s * a₁ + t * b₁) * s ^ 2 + (k₂ + s * a₂ + t * b₂) * s * t -
      (k₃ + s * a₃ + t * b₃) * t ^ 2 = 0) :
    (k₁ = 0 ∧ k₃ = 0 ∧ k₂ = 0) ∧ a₁ = 0 ∧ b₃ = 0 ∧ b₁ + a₂ = 0 ∧ b₂ - a₃ = 0 := by
  have h₁ : k₁ = 0 := eq_zero_of_two_mul (by linear_combination ev 1 0 + ev (-1) 0)
  have h₂ : a₁ = 0 := eq_zero_of_two_mul (by linear_combination ev 1 0 - ev (-1) 0)
  have h₃ : k₃ = 0 := eq_zero_of_two_mul (by linear_combination -(ev 0 1 + ev 0 (-1)))
  have h₄ : b₃ = 0 := eq_zero_of_two_mul (by linear_combination -(ev 0 1 - ev 0 (-1)))
  have h₅ : b₁ + a₂ = 0 := eq_zero_of_two_mul (by
    linear_combination ev 1 1 + ev (-1) 1 - 2 * h₁ + 2 * h₃ + 2 * h₄)
  have h₆ : b₂ - a₃ = 0 := eq_zero_of_two_mul (by
    linear_combination ev 1 1 + ev 1 (-1) - 2 * h₁ - 2 * h₂ + 2 * h₃)
  exact ⟨⟨h₁, h₃, by linear_combination ev 1 1 - h₁ - h₂ - h₅ - h₆ + h₃ + h₄⟩, h₂, h₄, h₅, h₆⟩

private theorem eta_skew_three {K : QutritMat} (hK : Kᵀ = -K) :
    K = !![0, K 0 1, K 0 2; -K 0 1, 0, K 1 2; -K 0 2, -K 1 2, 0] := by
  have hoff (i j : Fin 3) : K j i = -K i j := congrFun (congrFun hK i) j
  have hdiag (i : Fin 3) : K i i = 0 := self_eq_neg.mp (hoff i i)
  conv_lhs => rw [Matrix.eta_fin_three K, hoff 0 1, hoff 0 2, hoff 1 2, hdiag, hdiag, hdiag]

private theorem transpose_skew_three (a b c : ℂ) :
    (!![0, a, b; -a, 0, c; -b, -c, 0] : QutritMat)ᵀ = -!![0, a, b; -a, 0, c; -b, -c, 0] :=
  Matrix.ext fun
    | 0, 0 | 1, 1 | 2, 2 => neg_zero.symm
    | 0, 1 | 0, 2 | 1, 2 => rfl
    | 1, 0 | 2, 0 | 2, 1 => (neg_neg _).symm

/-- Left multiplication by an explicit matrix turns the span of `diag(1, 1, 0)` and two bordered
matrices into the skew-symmetric matrices. -/
private theorem mul_combination_eq_skew {κ : ℂ} (hκ : κ ≠ 0) (p q a b c : ℂ) :
    (!![0, 1, p * κ⁻¹; -1, 0, -(q * κ⁻¹); 0, 0, κ⁻¹] : QutritMat) *
      (a • Matrix.diagonal ![1, 1, 0] + b • !![0, -q, 1; 0, -p, 0; 0, κ, 0] +
        c • !![q, 0, 0; p, 0, 1; -κ, 0, 0]) = !![0, a, c; -a, 0, -b; -c, b, 0] := by
  have hsum : a • Matrix.diagonal ![1, 1, 0] + b • (!![0, -q, 1; 0, -p, 0; 0, κ, 0] : QutritMat) +
      c • !![q, 0, 0; p, 0, 1; -κ, 0, 0] =
      !![a + c * q, -(b * q), b; c * p, a - b * p, c; -(c * κ), b * κ, 0] :=
    Matrix.ext fun
      | 0, 0 => by change a * 1 + b * 0 + c * q = a + c * q; ring
      | 0, 1 => by change a * 0 + b * -q + c * 0 = -(b * q); ring
      | 0, 2 => by change a * 0 + b * 1 + c * 0 = b; ring
      | 1, 0 => by change a * 0 + b * 0 + c * p = c * p; ring
      | 1, 1 => by change a * 1 + b * -p + c * 0 = a - b * p; ring
      | 1, 2 => by change a * 0 + b * 0 + c * 1 = c; ring
      | 2, 0 => by change a * 0 + b * 0 + c * -κ = -(c * κ); ring
      | 2, 1 => by change a * 0 + b * κ + c * 0 = b * κ; ring
      | 2, 2 => by change a * 0 + b * 0 + c * 0 = 0; ring
  have hκ' : κ⁻¹ * κ = 1 := inv_mul_cancel₀ hκ
  rw [hsum, Matrix.mul_fin_three]
  exact Matrix.ext fun
    | 0, 0 => by change 0 * _ + 1 * _ + p * κ⁻¹ * _ = 0; linear_combination -(p * c) * hκ'
    | 0, 1 => by change 0 * _ + 1 * _ + p * κ⁻¹ * _ = a; linear_combination p * b * hκ'
    | 0, 2 => by change 0 * _ + 1 * _ + p * κ⁻¹ * _ = c; ring
    | 1, 0 => by change -1 * _ + 0 * _ + -(q * κ⁻¹) * _ = -a; linear_combination q * c * hκ'
    | 1, 1 => by change -1 * _ + 0 * _ + -(q * κ⁻¹) * _ = 0; linear_combination -(q * b) * hκ'
    | 1, 2 => by change -1 * _ + 0 * _ + -(q * κ⁻¹) * _ = -b; ring
    | 2, 0 => by change 0 * _ + 0 * _ + κ⁻¹ * _ = -c; linear_combination -c * hκ'
    | 2, 1 => by change 0 * _ + 0 * _ + κ⁻¹ * _ = b; linear_combination b * hκ'
    | 2, 2 => by change 0 * _ + 0 * _ + κ⁻¹ * _ = 0; ring

private theorem allSingular_with_diag110 (S : Submodule ℂ QutritMat)
    (hE : Matrix.diagonal ![1, 1, 0] ∈ S) (hDet : ∀ M ∈ S, M.det = 0) : AllSingularCase S := by
  let E : QutritMat := Matrix.diagonal ![1, 1, 0]
  have hBasic (B : QutritMat) (hB : B ∈ S) : B 2 2 = 0 ∧ B 2 0 * B 0 2 + B 2 1 * B 1 2 = 0 ∧
      B 2 0 * B 0 1 * B 1 2 - B 2 0 * B 1 1 * B 0 2 -
        B 2 1 * B 0 0 * B 1 2 + B 2 1 * B 1 0 * B 0 2 = 0 := by
    have h0 := hDet B hB; have h1 := hDet (E + B) (S.add_mem hE hB)
    have hm1 := hDet ((-1 : ℂ) • E + B) (S.add_mem (S.smul_mem (-1) hE) hB)
    rw [Matrix.det_fin_three] at h0 h1 hm1
    simp only [E, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, ↓reduceIte, zero_add, mul_zero] at h1 hm1
    have hc : B 2 2 = 0 := eq_zero_of_two_mul (by linear_combination h1 + hm1 - 2 * h0)
    have hdot : B 2 0 * B 0 2 + B 2 1 * B 1 2 = 0 :=
      eq_zero_of_two_mul (by linear_combination -(h1 - hm1 - 2 * (B 0 0 + B 1 1) * hc))
    exact ⟨hc, hdot, by linear_combination h0 - (B 0 0 * B 1 1 - B 0 1 * B 1 0) * hc⟩
  have hPolar (B₁ B₂ : QutritMat) (h1 : B₁ ∈ S) (h2 : B₂ ∈ S) :
      B₁ 2 0 * B₂ 0 2 + B₁ 2 1 * B₂ 1 2 + B₂ 2 0 * B₁ 0 2 + B₂ 2 1 * B₁ 1 2 = 0 := by
    have h12 := (hBasic (B₁ + B₂) (S.add_mem h1 h2)).2.1; simp only [Matrix.add_apply] at h12
    linear_combination h12 - (hBasic B₁ h1).2.1 - (hBasic B₂ h2).2.1
  by_cases hU0 : LinearMap.range (uMap S) = ⊥
  · exact Or.inl ⟨Pi.single 2 1, single_ne_zero 2, fun B hB => by
      have hu : uMap S ⟨B, hB⟩ = 0 := (Submodule.mem_bot (R := ℂ)).mp (hU0 ▸ ⟨⟨B, hB⟩, rfl⟩)
      ext i; rw [Matrix.mulVec_single_one]; fin_cases i <;>
        first | exact congrFun hu 0 | exact congrFun hu 1 | exact (hBasic B hB).1⟩
  by_cases hV0 : LinearMap.range (vMap S) = ⊥
  · exact Or.inr (Or.inl ⟨Pi.single 2 1, single_ne_zero 2, fun B hB => by
      have hv : vMap S ⟨B, hB⟩ = 0 := (Submodule.mem_bot (R := ℂ)).mp (hV0 ▸ ⟨⟨B, hB⟩, rfl⟩)
      ext j; rw [Matrix.mulVec_single_one]; change B 2 j = 0; fin_cases j <;>
        first | exact congrFun hv 0 | exact congrFun hv 1 | exact (hBasic B hB).1⟩)
  have hUle2 : Module.finrank ℂ (LinearMap.range (uMap S)) ≤ 2 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range (uMap S))
  by_cases hU1 : Module.finrank ℂ (LinearMap.range (uMap S)) = 1
  · obtain ⟨_, ⟨B₀, rfl⟩, hB₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
    obtain ⟨_, ⟨Bv, rfl⟩, hBvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
    have hUspan := span_eq_of_finrank_one hU1 ⟨B₀, rfl⟩ hB₀ne
    let u₀ : ℂ := B₀.val 0 2; let u₁ : ℂ := B₀.val 1 2
    obtain ⟨s₀, s₁, hδ⟩ : ∃ s₀ s₁ : ℂ, s₀ * u₀ + s₁ * u₁ ≠ 0 := by
      by_cases h0 : u₀ = 0
      · exact ⟨0, 1, by simpa [h0] using fun h1 => hB₀ne (by ext i; fin_cases i <;> assumption)⟩
      · exact ⟨1, 0, by simpa using h0⟩
    have hUmult (B : S) : ∃ c : ℂ, B.val 0 2 = c * u₀ ∧ B.val 1 2 = c * u₁ := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by rw [hUspan]; exact ⟨B, rfl⟩)
      exact ⟨c, (congrFun hc 0).symm, (congrFun hc 1).symm⟩
    have hvOrtho (B : S) : B.val 2 0 * u₀ + B.val 2 1 * u₁ = 0 := by
      obtain ⟨c, h0, h1⟩ := hUmult B
      by_cases hc0 : c = 0
      · have hp := hPolar B₀.val B.val B₀.property B.property
        simp only [h0, h1, hc0] at hp; linear_combination hp
      · have hd := (hBasic B.val B.property).2.1; rw [h0, h1] at hd
        exact (mul_eq_zero.mp (show c * (B.val 2 0 * u₀ + B.val 2 1 * u₁) = 0 by
          linear_combination hd)).resolve_left hc0
    let P₂ : QutritMat := ![![s₀, s₁, 0], ![-u₁, u₀, 0], ![0, 0, 1]]
    let Q₂ : QutritMat := ![![u₀, -s₁, 0], ![u₁, s₀, 0], ![0, 0, 1]]
    have hP₂ : IsUnit P₂ := isUnit_iff_det_ne_zero'.mpr
      (by rwa [show P₂.det = s₀ * u₀ + s₁ * u₁ by rw [Matrix.det_fin_three]; simp [P₂]])
    have hQ₂ : IsUnit Q₂ := isUnit_iff_det_ne_zero'.mpr
      (by rwa [show Q₂.det = s₀ * u₀ + s₁ * u₁ by rw [Matrix.det_fin_three]; simp [Q₂]; ring])
    have hEnt (B : QutritMat) : (P₂ * B * Q₂) 2 2 = B 2 2 ∧
        (P₂ * B * Q₂) 0 2 = s₀ * B 0 2 + s₁ * B 1 2 ∧ (P₂ * B * Q₂) 1 2 = -u₁ * B 0 2 + u₀ * B 1 2 ∧
        (P₂ * B * Q₂) 2 0 = B 2 0 * u₀ + B 2 1 * u₁ ∧
        (P₂ * B * Q₂) 2 1 = -(B 2 0 * s₁) + B 2 1 * s₀ := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [Matrix.mul_apply, Fin.sum_univ_three]; simp [P₂, Q₂])
    let S' : Submodule ℂ QutritMat := S.map (lrMap P₂ Q₂)
    have hS'zero (M : QutritMat) (hM : M ∈ S') : M 2 2 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 := by
      obtain ⟨B, hBS, rfl⟩ := Submodule.mem_map.mp hM; obtain ⟨c, h0, h1⟩ := hUmult ⟨B, hBS⟩
      obtain ⟨e22, _, e12, e20, _⟩ := hEnt B
      refine ⟨e22.trans (hBasic B hBS).1, ?_, e20.trans (hvOrtho ⟨B, hBS⟩)⟩
      change B 0 2 = c * u₀ at h0; change B 1 2 = c * u₁ at h1
      rw [show lrMap P₂ Q₂ B 1 2 = -u₁ * B 0 2 + u₀ * B 1 2 from e12, h0, h1]; ring
    have hM10 (M : S') : M.val 1 0 = 0 := mul_three_lin_force_third (ent S' 0 2) (ent S' 2 1)
      (ent S' 1 0) (fun M => by
        obtain ⟨B, hBS, hEq⟩ := Submodule.mem_map.mp M.property
        obtain ⟨h22, h12, h20⟩ := hS'zero M.val M.property
        have hdet : M.val.det = 0 := by rw [← hEq]; simp [lrMap, Matrix.det_mul, hDet B hBS]
        rw [Matrix.det_fin_three, h22, h12, h20] at hdet
        change M.val 0 2 * M.val 2 1 * M.val 1 0 = 0
        linear_combination hdet)
      ⟨⟨P₂ * B₀.val * Q₂, ⟨B₀.val, B₀.property, rfl⟩⟩, by
        change (P₂ * B₀.val * Q₂) 0 2 ≠ 0; rw [(hEnt B₀.val).2.1]; exact hδ⟩
      ⟨⟨P₂ * Bv.val * Q₂, ⟨Bv.val, Bv.property, rfl⟩⟩, fun h0 => by
        change (P₂ * Bv.val * Q₂) 2 1 = 0 at h0; rw [(hEnt Bv.val).2.2.2.2] at h0
        have hvo := hvOrtho Bv
        exact hBvne (by ext i; fin_cases i <;> first
          | exact (mul_eq_zero.mp (show (s₀ * u₀ + s₁ * u₁) * Bv.val 2 0 = 0 by
              linear_combination s₀ * hvo - u₁ * h0)).resolve_left hδ
          | exact (mul_eq_zero.mp (show (s₀ * u₀ + s₁ * u₁) * Bv.val 2 1 = 0 by
              linear_combination s₁ * hvo + u₀ * h0)).resolve_left hδ)⟩ M
    let pr : QutritVec →ₗ[ℂ] ℂ := LinearMap.proj 1
    refine allSingular_pullback hP₂ hQ₂ (Or.inr (Or.inr (Or.inl ⟨LinearMap.ker pr,
      Submodule.span ℂ {(Pi.single (0 : Fin 3) (1 : ℂ) : QutritVec)}, ?_,
      finrank_span_singleton (single_ne_zero 0), fun M hM v hv => ?_⟩)))
    · have hr := LinearMap.finrank_range_add_finrank_ker pr
      rw [LinearMap.range_eq_top.mpr fun c => ⟨Pi.single 1 c, by simp [pr]⟩,
        finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hr; omega
    · obtain ⟨h22, h12, h20⟩ := hS'zero M hM
      have h10 : M 1 0 = 0 := hM10 ⟨M, hM⟩; have hv1 : v 1 = 0 := LinearMap.mem_ker.mp hv
      exact Submodule.mem_span_singleton.mpr ⟨M 0 0 * v 0 + M 0 2 * v 2, by ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv1, h10, h12, h20, h22]⟩
  · have hUtop : LinearMap.range (uMap S) = ⊤ := Submodule.eq_top_of_finrank_eq (by
      have := finrank_pos_of_ne_bot hU0; rw [Module.finrank_fin_fun]; omega)
    obtain ⟨⟨A₀, hA₀S⟩, hA₀u⟩ := (LinearMap.range_eq_top.mp hUtop) ![1, 0]
    obtain ⟨⟨A₁, hA₁S⟩, hA₁u⟩ := (LinearMap.range_eq_top.mp hUtop) ![0, 1]
    have hA₀02 : A₀ 0 2 = 1 := congrFun hA₀u 0; have hA₀12 : A₀ 1 2 = 0 := congrFun hA₀u 1
    have hA₁02 : A₁ 0 2 = 0 := congrFun hA₁u 0; have hA₁12 : A₁ 1 2 = 1 := congrFun hA₁u 1
    let κ : ℂ := A₀ 2 1
    have hA₀20 : A₀ 2 0 = 0 := by simpa [hA₀02, hA₀12] using (hBasic A₀ hA₀S).2.1
    have hA₁21 : A₁ 2 1 = 0 := by simpa [hA₁02, hA₁12] using (hBasic A₁ hA₁S).2.1
    have hA₁20 : A₁ 2 0 = -κ := by
      have h := hPolar A₀ A₁ hA₀S hA₁S; simp only [hA₀02, hA₀12, hA₁02, hA₁12] at h
      linear_combination h
    have hvFormula (B : QutritMat) (hB : B ∈ S) : B 2 0 = -κ * B 1 2 ∧ B 2 1 = κ * B 0 2 := by
      have hp0 := hPolar B A₀ hB hA₀S; have hp1 := hPolar B A₁ hB hA₁S
      simp only [hA₀02, hA₀12, hA₀20, hA₁02, hA₁12, hA₁20, hA₁21] at hp0 hp1
      exact ⟨by linear_combination hp0, by linear_combination hp1⟩
    have hκ : κ ≠ 0 := fun h0 => hV0 ((Submodule.eq_bot_iff _).mpr fun _ ⟨⟨B, hB⟩, hEq⟩ => by
      obtain ⟨hv0, hv1⟩ := hvFormula B hB; rw [← hEq]; ext i; fin_cases i
      · change B 2 0 = 0; simp [hv0, h0]
      · change B 2 1 = 0; simp [hv1, h0])
    have hCubic (B : QutritMat) (hB : B ∈ S) :
        B 1 0 * (B 0 2) ^ 2 + (B 1 1 - B 0 0) * B 0 2 * B 1 2 - B 0 1 * (B 1 2) ^ 2 = 0 := by
      have hd := (hBasic B hB).2.2; obtain ⟨hv0, hv1⟩ := hvFormula B hB; rw [hv0, hv1] at hd
      exact (mul_eq_zero.mp (show κ * (B 1 0 * (B 0 2) ^ 2 + (B 1 1 - B 0 0) * B 0 2 * B 1 2 -
        B 0 1 * (B 1 2) ^ 2) = 0 by linear_combination hd)).resolve_left hκ
    let M₀ : QutritMat := A₀ - (A₀ 0 0) • E; let M₁ : QutritMat := A₁ - (A₁ 1 1) • E
    have hM₀S : M₀ ∈ S := S.sub_mem hA₀S (S.smul_mem _ hE)
    have hM₁S : M₁ ∈ S := S.sub_mem hA₁S (S.smul_mem _ hE)
    have hM₀u : M₀ 0 2 = 1 ∧ M₀ 1 2 = 0 ∧ M₀ 0 0 = 0 := by simp [M₀, E, hA₀02, hA₀12]
    have hM₁u : M₁ 0 2 = 0 ∧ M₁ 1 2 = 1 ∧ M₁ 1 1 = 0 := by simp [M₁, E, hA₁02, hA₁12]
    have hKerAndGen (K : QutritMat) (hKS : K ∈ S) (hK02 : K 0 2 = 0) (hK12 : K 1 2 = 0) :
        (K 1 0 = 0 ∧ K 0 1 = 0 ∧ K 1 1 = K 0 0) ∧
        (M₀ 1 0 = 0 ∧ M₁ 0 1 = 0 ∧ M₁ 1 0 + M₀ 1 1 = 0 ∧ -M₁ 0 0 - M₀ 0 1 = 0) := by
      have ev (s t : ℂ) : (K 1 0 + s * M₀ 1 0 + t * M₁ 1 0) * s ^ 2 +
          ((K 1 1 - K 0 0) + s * M₀ 1 1 + t * (-M₁ 0 0)) * s * t -
          (K 0 1 + s * M₀ 0 1 + t * M₁ 0 1) * t ^ 2 = 0 := by
        have h := hCubic (K + s • M₀ + t • M₁)
          (S.add_mem (S.add_mem hKS (S.smul_mem s hM₀S)) (S.smul_mem t hM₁S))
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hK02, hK12, hM₀u.1, hM₀u.2.1,
          hM₀u.2.2, hM₁u.1, hM₁u.2.1, hM₁u.2.2] at h; linear_combination h
      obtain ⟨⟨h₁, h₂, h₃⟩, h⟩ := coeff_eq_zero_of_cubic ev
      exact ⟨⟨h₁, h₂, sub_eq_zero.mp h₃⟩, h⟩
    obtain ⟨_, hM010, hM101, hC1, hC2⟩ := hKerAndGen 0 S.zero_mem rfl rfl
    let p : ℂ := M₁ 1 0; let q : ℂ := M₁ 0 0
    have hM₀_eq : M₀ = !![0, -q, 1; 0, -p, 0; 0, κ, 0] := by
      obtain ⟨hv0, hv1⟩ := hvFormula M₀ hM₀S; have h01 : M₀ 0 1 = -q := by linear_combination -hC2
      have h11 : M₀ 1 1 = -p := (by linear_combination hC1)
      rw [hM₀u.2.1, mul_zero] at hv0; rw [hM₀u.1, mul_one] at hv1
      conv_lhs => rw [Matrix.eta_fin_three M₀, hM₀u.1, hM₀u.2.1, hM₀u.2.2, hM010, h01, h11, hv0,
        hv1, (hBasic M₀ hM₀S).1]
    have hM₁_eq : M₁ = !![q, 0, 0; p, 0, 1; -κ, 0, 0] := by
      obtain ⟨hv0, hv1⟩ := hvFormula M₁ hM₁S
      rw [hM₁u.2.1, mul_one] at hv0; rw [hM₁u.1, mul_zero] at hv1
      conv_lhs => rw [Matrix.eta_fin_three M₁, hM₁u.1, hM₁u.2.1, hM₁u.2.2, hM101, hv0, hv1,
        (hBasic M₁ hM₁S).1]
    let P₁ : QutritMat := !![0, 1, p * κ⁻¹; -1, 0, -(q * κ⁻¹); 0, 0, κ⁻¹]
    have hP₁ : IsUnit P₁ := isUnit_iff_det_ne_zero'.mpr
      (by rw [show P₁.det = κ⁻¹ by rw [Matrix.det_fin_three]; simp [P₁]]; exact inv_ne_zero hκ)
    have hLinComb (a b c : ℂ) :
        P₁ * (a • E + b • M₀ + c • M₁) = !![0, a, c; -a, 0, -b; -c, b, 0] := by
      rw [hM₀_eq, hM₁_eq]; exact mul_combination_eq_skew hκ p q a b c
    refine Or.inr (Or.inr (Or.inr ⟨P₁, 1, hP₁, isUnit_one, fun K => ⟨fun hK => ?_, ?_⟩⟩))
    · refine ⟨K 0 1 • E + (-K 1 2) • M₀ + K 0 2 • M₁,
        S.add_mem (S.add_mem (S.smul_mem _ hE) (S.smul_mem _ hM₀S)) (S.smul_mem _ hM₁S), ?_⟩
      rw [Matrix.mul_one, hLinComb, neg_neg]; exact (eta_skew_three hK).symm
    · rintro ⟨B, hBS, rfl⟩; let K₀ : QutritMat := B - B 0 2 • M₀ - B 1 2 • M₁
      have hK₀S : K₀ ∈ S := S.sub_mem (S.sub_mem hBS (S.smul_mem _ hM₀S)) (S.smul_mem _ hM₁S)
      have hK₀u : K₀ 0 2 = 0 ∧ K₀ 1 2 = 0 := by simp [K₀, hM₀u.1, hM₀u.2.1, hM₁u.1, hM₁u.2.1]
      obtain ⟨⟨h10, h01, h11⟩, _⟩ := hKerAndGen K₀ hK₀S hK₀u.1 hK₀u.2
      obtain ⟨hv0, hv1⟩ := hvFormula K₀ hK₀S
      have hBeq : B = K₀ 0 0 • E + B 0 2 • M₀ + B 1 2 • M₁ := by
        have hK₀E : K₀ 0 0 • E = K₀ := by
          rw [hK₀u.2, mul_zero] at hv0; rw [hK₀u.1, mul_zero] at hv1
          conv_rhs => rw [Matrix.eta_fin_three K₀, h10, h01, h11, hv0, hv1, hK₀u.1, hK₀u.2,
            (hBasic K₀ hK₀S).1]
          exact Matrix.ext fun
            | 0, 0 | 1, 1 => mul_one _
            | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => mul_zero _
        rw [hK₀E]; ext i j; simp only [K₀, Matrix.sub_apply, Matrix.add_apply]; ring
      rw [hBeq, Matrix.mul_one, hLinComb]
      simpa only [neg_neg] using transpose_skew_three (K₀ 0 0) (B 1 2) (-B 0 2)

/-- **Dieudonné / Atkinson--Lloyd classification of all-singular subspaces of `M_3(ℂ)`.**
Every complex subspace `S ⊆ M_3(ℂ)` of singular matrices has a nonzero common right kernel,
a nonzero common left kernel, a `(2, 1)`-compression, or is left-right equivalent to `Skew_3(ℂ)`.
Source context: `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem allSingular_classification_fin_three
    (S : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)) (hDet : ∀ M ∈ S, M.det = 0) :
    (∃ x : Fin 3 → ℂ, x ≠ 0 ∧ ∀ M ∈ S, M *ᵥ x = 0) ∨
    (∃ y : Fin 3 → ℂ, y ≠ 0 ∧ ∀ M ∈ S, Mᵀ *ᵥ y = 0) ∨
    (∃ V W : Submodule ℂ (Fin 3 → ℂ),
      Module.finrank ℂ V = 2 ∧ Module.finrank ℂ W = 1 ∧ ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
    (∃ P Q : Matrix (Fin 3) (Fin 3) ℂ, IsUnit P ∧ IsUnit Q ∧
      ∀ K : Matrix (Fin 3) (Fin 3) ℂ, Kᵀ = -K ↔ ∃ M ∈ S, P * M * Q = K) := by
  by_cases hAllLe1 : ∀ M ∈ S, Module.finrank ℂ (LinearMap.range M.mulVecLin) ≤ 1
  · exact (allSingular_rank_le_one S hAllLe1).elim Or.inl (Or.inr ∘ Or.inl)
  · push Not at hAllLe1; obtain ⟨A, hAS, hAgt1⟩ := hAllLe1
    have hA2 : Module.finrank ℂ (LinearMap.range A.mulVecLin) = 2 := by
      obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hDet A hAS)
      have := finrank_pos_of_ne_bot (W := LinearMap.ker A.mulVecLin) fun hbot =>
        hv0 ((Submodule.mem_bot (R := ℂ)).mp (hbot ▸ LinearMap.mem_ker.mpr hAv))
      have := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      rw [Module.finrank_fin_fun] at this; omega
    obtain ⟨P, Q, hP, hQ, hPAQ⟩ := exists_units_mul_eq_diag11_rect hA2
    have hPAQ' : P * A * Q = Matrix.diagonal ![1, 1, 0] := by
      rw [hPAQ]; ext i j; fin_cases i <;> fin_cases j <;> simp
    exact allSingular_pullback hP hQ (allSingular_with_diag110 (S.map (lrMap P Q))
      ⟨A, hAS, hPAQ'⟩ (by rintro _ ⟨M, hM, rfl⟩; simp [lrMap, Matrix.det_mul, hDet M hM]))

/-! ## Word expansion for `d ≤ 3` and arbitrary-dimension rank-`≤ 2` irreducible subspaces -/

/-- **Word expansion for all irreducible matrix subspaces of dimension `d ≤ 4`.**
For `d ≥ 2`, such a subspace decreases the dimension of no subspace
(`hasWordExpansion_of_nondecreasing`), or it sends a subspace `V` into a smaller one `W`. Then
either `W` is a line, so `hasWordExpansion_of_compressed_line` applies, or `(dim V, dim W) = (3, 2)`
with `d = 4`, and the transpose sends a plane into a line. Source: arXiv:1708.00029, Theorem 4.1,
lines 715--818. -/
theorem hasWordExpansion_of_irreducible_le_four {d : ℕ} (hd : d ≤ 4)
    (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    HasWordExpansion S := by
  rcases (by omega : d ≤ 1 ∨ 2 ≤ d) with hd1 | hd2
  · exact hasWordExpansion_of_irreducible_finrank_le_four S hIrr
      (S.finrank_le.trans (by
        rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin]; nlinarith))
  rcases nondecreasing_or_exists_compression S (no_right_ker_of_irreducible hd2 hIrr)
    (no_left_ker_of_irreducible hd2 hIrr) with h | ⟨V, W, hW1, hWV, hV, hComp⟩
  · exact hasWordExpansion_of_nondecreasing S h
  by_cases hW' : finrank ℂ W = 1
  · exact hasWordExpansion_of_compressed_line S hIrr V W (by omega) hV (by omega) hW' hComp
  -- The transpose sends the annihilator of `W` into the annihilator of `V`.
  obtain ⟨V', hV', hV'd⟩ := exists_dotProduct_annihilator V
  obtain ⟨W', hW'', hW'd⟩ := exists_dotProduct_annihilator W
  refine (hasWordExpansion_iff_transpose S).mpr
    (hasWordExpansion_of_compressed_line _ ((isIrreducible_iff_transpose S).mp hIrr)
      W' V' (by omega) (by omega) (by omega) (by omega) ?_)
  rintro _ ⟨M, hMS, rfl⟩ w hw
  refine (hV' _).mpr fun v hv ↦ ?_
  change v ⬝ᵥ (Mᵀ *ᵥ w) = 0
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
  exact (hW'' w).mp hw _ (hComp M hMS v hv)

/-- **Arbitrary-dimension word expansion for irreducible rank-`≤ 2` subspaces.** Every irreducible
complex subspace `S ≤ M_d(ℂ)` (`d ∈ ℕ`) whose elements all have rank at most `2` satisfies
`HasWordExpansion S`. Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem hasWordExpansion_of_irreducible_rank_le_two {d : ℕ}
    (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hRank : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 2) :
    HasWordExpansion S := by
  by_cases hd : d ≤ 3
  · exact hasWordExpansion_of_irreducible_le_four (by omega) S hIrr
  · obtain ⟨V, W, hV, hW, hComp⟩ := allSingular_rank_le_two_compressed_pred_one (by omega) S
      (no_right_ker_of_irreducible (by omega) hIrr)
      (no_left_ker_of_irreducible (by omega) hIrr) hRank
    exact hasWordExpansion_of_compressed_pred_one (by omega) S hIrr V W hV hW hComp

end Matrix
end QutritAllSingular
