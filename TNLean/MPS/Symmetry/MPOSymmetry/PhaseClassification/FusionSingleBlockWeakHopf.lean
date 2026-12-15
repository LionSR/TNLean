/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockGlobalDimPos
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionHaarCointegral

/-!
# Single-Block (`s = 1`) Specialization of `MultiBlockWeakHopfData`

Specializes the multi-block weak-Hopf algebra `MultiBlockWeakHopfAlg M` and its canonical
cointegrals, Fourier transform, and modular element (`MultiBlockWeakHopfData`) to a single block
`s = 1` (`M c _ _ = m c`), deriving all single-block Hopf identities needed for the Larson–Radford
trace collapse directly from ENO Theorem 2.3 global-dimension positivity
(`FusionMultiBlockGlobalDimPos`):

* `singleMBMult`, `mbSingleToAlg`, `mbSingleWeakHopfBasis`, `mbSingleTraceStateLM`: single-block
  multiplicity table, algebra identification, matrix-unit basis, and tracial state.
* `MultiBlockWeakHopfData.leftCoint_eq_rightCoint_single`: unimodularity `ρ^L_{0,0} = ρ^R_{0,0}`
  directly from `hasNonzeroMultiBlockGlobalDim_of_isFusionRing`.
* `MultiBlockWeakHopfData.pivotalMat_sq_single`, `antipode_pow_four_single`: modular triviality
  `A_{0 → 0} = 1`, `G_{a,0,0}² = (γ_a / γ_{ā}) • 1`, and `S⁴ = id`.
* `MultiBlockWeakHopfData.thetaR_rightCoint_mul_single`, `antipode_weakHopfIntegral_single`,
  `coprod_eq_singleBlockCoprod`: Fourier right-cointegral identity, antipode invariance of `Λ_e`,
  and exact bridge to `singleBlockCoprod`.

Source: Etingof–Nikshych–Ostrik 2005, Thm. 2.3; Larson–Radford 1988, §§2–3;
Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §3.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open MPOTensor MPSTensor
open scoped BigOperators Matrix

namespace MPSTensor.MPOSymmetry

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

section SingleBlockWeakHopfHelpers

variable {r : ℕ} {m : Fin r → ℕ}

/-- Single-block (`s = 1`) multi-block multiplicity table `M c _ _ = m c`. -/
abbrev singleMBMult (m : Fin r → ℕ) : Fin r → Fin 1 → Fin 1 → ℕ :=
  fun c _ _ ↦ m c

/-- Coordinate projection from `MultiBlockWeakHopfAlg (singleMBMult m)` to
`SingleBlockBlockAlg m`. -/
def mbSingleToAlg (X : MultiBlockWeakHopfAlg (singleMBMult m)) : SingleBlockBlockAlg m :=
  fun a i j ↦ X a ⟨0, 0, i⟩ ⟨0, 0, j⟩

/-- Standard matrix-unit basis of `MultiBlockWeakHopfAlg (singleMBMult m)`. -/
def mbSingleWeakHopfBasis (m : Fin r → ℕ) :
    Module.Basis (MultiBlockWeakHopfBasisIdx (singleMBMult m)) ℂ
      (MultiBlockWeakHopfAlg (singleMBMult m)) :=
  Module.Basis.ofEquivFun
    { toFun := fun X p ↦ mbWeakHopfDual p X
      invFun := fun c a p₁ p₂ ↦ c ⟨a, p₁, p₂⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Faithful tracial state `τ` on `MultiBlockWeakHopfAlg (singleMBMult m)` as a linear map. -/
def mbSingleTraceStateLM (m : Fin r → ℕ) :
    MultiBlockWeakHopfAlg (singleMBMult m) →ₗ[ℂ] ℂ where
  toFun X := singleBlockBlockTraceState (mbSingleToAlg X)
  map_add' _ _ := by
    simp only [singleBlockBlockTraceState, Matrix.trace, Matrix.diag_apply, mbSingleToAlg,
      Pi.add_apply, Matrix.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' _ _ := by
    simp only [singleBlockBlockTraceState, Matrix.trace, Matrix.diag_apply, mbSingleToAlg,
      Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem mbSingleBlockProj_eq_one :
    mbWeakHopfBlockProj (singleMBMult m) 0 0 = 1 := by
  funext a; ext ⟨x₁, y₁, i₁⟩ ⟨x₂, y₂, i₂⟩
  obtain rfl := Fin.eq_zero x₁; obtain rfl := Fin.eq_zero y₁
  obtain rfl := Fin.eq_zero x₂; obtain rfl := Fin.eq_zero y₂
  simp [mbWeakHopfBlockProj, Matrix.one_apply]

theorem mbSingleSrcProj_eq_one :
    mbWeakHopfSrcProj (singleMBMult m) 0 = 1 := by
  funext a; ext ⟨x₁, y₁, i₁⟩ ⟨x₂, y₂, i₂⟩
  obtain rfl := Fin.eq_zero x₁; obtain rfl := Fin.eq_zero y₁
  obtain rfl := Fin.eq_zero x₂; obtain rfl := Fin.eq_zero y₂
  simp [mbWeakHopfSrcProj, Matrix.one_apply]

theorem mbSingleWeakHopfBasis_apply (p : MultiBlockWeakHopfBasisIdx (singleMBMult m)) :
    mbSingleWeakHopfBasis m p = mbWeakHopfUnit p := by
  apply (mbSingleWeakHopfBasis m).repr.injective
  ext q
  simp only [mbSingleWeakHopfBasis, Module.Basis.repr_self, Finsupp.single_apply,
    Module.Basis.ofEquivFun_repr_apply]
  change (if p = q then (1 : ℂ) else 0) = mbWeakHopfDual q (mbWeakHopfUnit p)
  simp [mbWeakHopfDual, mbWeakHopfUnit_apply]

theorem mbSingleLinear_apply_eq_sum {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : MultiBlockWeakHopfAlg (singleMBMult m) →ₗ[ℂ] V)
    (X : MultiBlockWeakHopfAlg (singleMBMult m)) :
    f X = ∑ p, mbWeakHopfDual p X • f (mbWeakHopfUnit p) := by
  conv_lhs => rw [mbWeakHopfAlg_eq_sum_unit X]
  simp only [map_sum, map_smul]

theorem mbSingleDual_linear (p : MultiBlockWeakHopfBasisIdx (singleMBMult m))
    (X : MultiBlockWeakHopfAlg (singleMBMult m)) :
    mbWeakHopfDual p X = ∑ q, mbWeakHopfDual q X * mbWeakHopfDual p (mbWeakHopfUnit q) := by
  rw [Finset.sum_eq_single p (fun q _ hq ↦ by
    simp [mbWeakHopfDual, mbWeakHopfUnit_apply, hq]) (by simp)]
  simp [mbWeakHopfDual, mbWeakHopfUnit_apply]

theorem mbSingleTraceState_unit (p : MultiBlockWeakHopfBasisIdx (singleMBMult m)) :
    mbSingleTraceStateLM m (mbWeakHopfUnit p) =
      (singleBlockDimSq m : ℂ)⁻¹ * (if p.2.1 = p.2.2 then (m p.1 : ℂ) else 0) := by
  rcases p with ⟨b, ⟨x₁, y₁, j₁⟩, ⟨x₂, y₂, j₂⟩⟩
  obtain rfl := Fin.eq_zero x₁; obtain rfl := Fin.eq_zero y₁
  obtain rfl := Fin.eq_zero x₂; obtain rfl := Fin.eq_zero y₂
  change singleBlockBlockTraceState
    (mbSingleToAlg (mbWeakHopfUnit ⟨b, ⟨0, 0, j₁⟩, ⟨0, 0, j₂⟩⟩)) = _
  simp only [singleBlockBlockTraceState, Matrix.trace, Matrix.diag_apply, mbSingleToAlg]
  congr 1
  rw [Finset.sum_eq_single b (fun c _ hc ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ by
    simp [mbWeakHopfUnit_apply, Ne.symm hc])) (by simp)]
  simp only [mbWeakHopfUnit_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq]
  by_cases hj : j₁ = j₂
  · subst hj; simp [Finset.sum_ite_eq]
  · simp [hj, Ne.symm hj]

end SingleBlockWeakHopfHelpers

namespace MultiBlockWeakHopfData

variable {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
  {e : Fin r} {dual : Fin r → Fin r} {F : FusionFSymbols Nf}
  {L : SingleBlockLSymbols Nf m} {K : MultiBlockLSymbolInv Nf (singleMBMult m)}

private theorem rightCoint_linear_single
    (hd : MultiBlockWeakHopfData Nf (singleMBMult m) e dual F (fun a b _ _ ↦ L a b) K)
    (X : MultiBlockWeakHopfAlg (singleMBMult m)) :
    hd.rightCoint 0 0 X = ∑ p, mbWeakHopfDual p X * hd.rightCoint 0 0 (mbWeakHopfUnit p) := by
  let f : MultiBlockWeakHopfAlg (singleMBMult m) →ₗ[ℂ] ℂ :=
    { toFun := hd.rightCoint 0 0
      map_add' := fun X Y ↦ by
        simp [rightCoint, mul_add, Finset.sum_add_distrib]
      map_smul' := fun α X ↦ by
        simp only [rightCoint, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring }
  have h := mbSingleLinear_apply_eq_sum f X
  simp only [smul_eq_mul] at h
  exact h

private theorem leftCoint_linear_single
    (hd : MultiBlockWeakHopfData Nf (singleMBMult m) e dual F (fun a b _ _ ↦ L a b) K)
    (X : MultiBlockWeakHopfAlg (singleMBMult m)) :
    hd.leftCoint 0 0 X = ∑ p, mbWeakHopfDual p X * hd.leftCoint 0 0 (mbWeakHopfUnit p) := by
  let f : MultiBlockWeakHopfAlg (singleMBMult m) →ₗ[ℂ] ℂ :=
    { toFun := hd.leftCoint 0 0
      map_add' := fun X Y ↦ by
        simp [leftCoint, hd.antipode_add, rightCoint, mul_add, Finset.sum_add_distrib]
      map_smul' := fun α X ↦ by
        simp only [leftCoint, hd.antipode_smul, rightCoint, Pi.smul_apply, Matrix.smul_apply,
          RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring }
  have h := mbSingleLinear_apply_eq_sum f X
  simp only [smul_eq_mul] at h
  exact h

/-- At `s = 1`, `ρ^R_{0,0}(1)` equals the canonical global dimension `λ_0(L)`. -/
theorem rightCoint_one_eq_globalDim_single
    (hd : MultiBlockWeakHopfData Nf (singleMBMult m) e dual F (fun a b _ _ ↦ L a b) K) :
    hd.rightCoint 0 0 1 =
      canonicalMultiBlockGlobalDim hd.hN hd.hMe (fun a b _ _ ↦ L a b) 0 := by
  simp only [rightCoint, canonicalMultiBlockGlobalDim, Fin.sum_univ_one, Matrix.trace,
    Matrix.diag_apply, Pi.one_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.sum_eq_single k₁ (fun k₂ _ h ↦ by simp [Ne.symm h]) (by simp)]
  simp

/-- **Unimodularity at `s = 1`:** `ρ^L_{0,0} = ρ^R_{0,0}`, proved directly from
`hasNonzeroMultiBlockGlobalDim_of_isFusionRing`. -/
theorem leftCoint_eq_rightCoint_single
    (hd : MultiBlockWeakHopfData Nf (singleMBMult m) e dual F (fun a b _ _ ↦ L a b) K)
    (X : MultiBlockWeakHopfAlg (singleMBMult m)) :
    hd.leftCoint 0 0 X = hd.rightCoint 0 0 X := by
  have hR1_ne : hd.rightCoint 0 0 1 ≠ 0 := by
    rw [hd.rightCoint_one_eq_globalDim_single]
    exact hasNonzeroMultiBlockGlobalDim_of_isFusionRing hd.hN hd.hMe hd.mem_locus 0
  have hL1 : hd.leftCoint 0 0 1 = hd.rightCoint 0 0 1 := by
    simp only [leftCoint, hd.antipode_one]
  have h1 := hd.dualConv_rightCoint hd.leftCoint_linear_single 0 0 X
  have h2 := hd.leftCoint_dualConv hd.rightCoint_linear_single 0 0 X
  simp only [Fin.sum_univ_one, mbSingleBlockProj_eq_one, hL1] at h1 h2
  exact mul_left_cancel₀ hR1_ne (h2.symm.trans h1)

/-- **Modular triviality and `S⁴ = id` at `s = 1`:** unimodularity forces `A_{0 → 0} = 1`,
`G_{a,0,0}² = (γ_a / γ_{ā}) • 1`, and `S⁴ = id`. -/
theorem pivotalMat_sq_and_antipode_pow_four_single
    (hd : MultiBlockWeakHopfData Nf (singleMBMult m) e dual F (fun a b _ _ ↦ L a b) K) :
    (∀ a, hd.pivotalMat a 0 0 * hd.pivotalMat a 0 0 = (hd.γ a * (hd.γ (dual a))⁻¹) • 1) ∧
    (∀ X, hd.antipode (hd.antipode (hd.antipode (hd.antipode X))) = X) := by
  have hmod : hd.modularBlock 0 0 = 1 := by
    funext a; ext p₁ p₂
    let p : MultiBlockWeakHopfBasisIdx (singleMBMult m) := ⟨a, p₁, p₂⟩
    have hL := hd.dualConv_leftCoint (mbSingleDual_linear p) 0 0 hd.weakHopfIntegral
    have hR := hd.dualConv_rightCoint (mbSingleDual_linear p) 0 0 hd.weakHopfIntegral
    have hLR : hd.dualConv (mbWeakHopfDual p) (hd.leftCoint 0 0) hd.weakHopfIntegral =
        hd.dualConv (mbWeakHopfDual p) (hd.rightCoint 0 0) hd.weakHopfIntegral := by
      dsimp only [dualConv]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        rw [hd.leftCoint_eq_rightCoint_single]
    have hRΛ : hd.rightCoint 0 0 hd.weakHopfIntegral = 1 := by
      rw [← hd.leftCoint_eq_rightCoint_single, hd.leftCoint_weakHopfIntegral]; simp
    simp only [Fin.sum_univ_one, hd.leftCoint_weakHopfIntegral, ↓reduceIte, mul_one,
      mbSingleBlockProj_eq_one, hRΛ] at hL hR
    exact hL.symm.trans (hLR.trans hR)
  have hgSq : ∀ a, hd.pivotalMat a 0 0 * hd.pivotalMat a 0 0 =
      (hd.γ a * (hd.γ (dual a))⁻¹) • 1 := fun a ↦ Matrix.ext fun i j ↦ by
    have h := congrFun (congrFun (congrFun hmod a) ⟨0, 0, i⟩) ⟨0, 0, j⟩
    simp only [modularBlock, and_self, ↓reduceDIte, Pi.one_apply, Matrix.one_apply,
      Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
    have h' := congrArg (hd.γ a * (hd.γ (dual a))⁻¹ * ·) h
    have hc : hd.γ a * (hd.γ (dual a))⁻¹ * (hd.γ (dual a) * (hd.γ a)⁻¹) = 1 := by
      field_simp [hd.hγ a, hd.hγ (dual a)]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    calc (hd.pivotalMat a 0 0 * hd.pivotalMat a 0 0) i j
        = hd.γ a * (hd.γ (dual a))⁻¹ *
            (hd.γ (dual a) * (hd.γ a)⁻¹ * (hd.pivotalMat a 0 0 *ₘ hd.pivotalMat a 0 0) i j) := by
          linear_combination -(hd.pivotalMat a 0 0 *ₘ hd.pivotalMat a 0 0) i j * hc
      _ = _ := by simpa [mul_ite] using h'
  refine ⟨hgSq, fun X ↦ ?_⟩
  rw [hd.antipode_sq, hd.antipode_sq]
  have hG2 : ∀ a, hd.pivotalElem a * hd.pivotalElem a =
      (hd.γ a * (hd.γ (dual a))⁻¹) • (1 : Matrix _ _ ℂ) := fun a ↦ by
    ext ⟨x₁, y₁, i₁⟩ ⟨x₂, y₂, i₂⟩
    obtain rfl := Fin.eq_zero x₁; obtain rfl := Fin.eq_zero y₁
    obtain rfl := Fin.eq_zero x₂; obtain rfl := Fin.eq_zero y₂
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_one, pivotalElem, ↓reduceDIte,
      Matrix.smul_apply, Matrix.one_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and, smul_eq_mul]
    simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using
      congrFun (congrFun (hgSq a) i₁) i₂
  have hGi2 : ∀ a, hd.pivotalElemInv a * hd.pivotalElemInv a =
      ((hd.γ a)⁻¹ * hd.γ (dual a)) • (1 : Matrix _ _ ℂ) := fun a ↦ by
    have hmul : (hd.pivotalElem a * hd.pivotalElem a) *
        (hd.pivotalElemInv a * hd.pivotalElemInv a) = 1 := by
      have h1 : hd.pivotalElem a * hd.pivotalElemInv a = 1 :=
        congrFun hd.pivotalElem_mul_inv a
      calc (hd.pivotalElem a * hd.pivotalElem a) *
              (hd.pivotalElemInv a * hd.pivotalElemInv a)
          = hd.pivotalElem a * (hd.pivotalElem a * hd.pivotalElemInv a) *
              hd.pivotalElemInv a := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1, Matrix.mul_one, h1]
    rw [hG2 a, Matrix.smul_mul, Matrix.one_mul] at hmul
    have hc : (hd.γ a)⁻¹ * hd.γ (dual a) * (hd.γ a * (hd.γ (dual a))⁻¹) = 1 := by
      field_simp [hd.hγ a, hd.hγ (dual a)]
    simpa [smul_smul, hc] using congrArg (((hd.γ a)⁻¹ * hd.γ (dual a)) • ·) hmul
  funext a
  have hc : (hd.γ a)⁻¹ * hd.γ (dual a) * (hd.γ a * (hd.γ (dual a))⁻¹) = 1 := by
    field_simp [hd.hγ a, hd.hγ (dual a)]
  calc (hd.pivotalElem * (hd.pivotalElem * X * hd.pivotalElemInv) * hd.pivotalElemInv) a
      = (hd.pivotalElem a * hd.pivotalElem a) * X a *
          (hd.pivotalElemInv a * hd.pivotalElemInv a) := by
        simp only [Pi.mul_apply, Matrix.mul_assoc]
    _ = X a := by
        rw [hG2 a, hGi2 a, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hc,
          one_smul, Matrix.one_mul, Matrix.mul_one]

/-- Fourier right-cointegral identity at `s = 1`:
`∑_q c^{Λ_e}_{p,q} ρ^R_{0,0}(Y E_q) = δ_p(S(Y))`. -/
theorem thetaR_rightCoint_mul_single
    (hd : MultiBlockWeakHopfData Nf (singleMBMult m) e dual F (fun a b _ _ ↦ L a b) K)
    (Y : MultiBlockWeakHopfAlg (singleMBMult m))
    (p : MultiBlockWeakHopfBasisIdx (singleMBMult m)) :
    (∑ q, hd.coprodCoeff hd.weakHopfIntegral p q *
        hd.rightCoint 0 0 (Y * mbWeakHopfUnit q)) =
      mbWeakHopfDual p (hd.antipode Y) := by
  rcases p with ⟨a, ⟨x₁, y₁, i₁⟩, ⟨x₂, y₂, i₂⟩⟩
  obtain rfl := Fin.eq_zero x₁; obtain rfl := Fin.eq_zero y₁
  obtain rfl := Fin.eq_zero x₂; obtain rfl := Fin.eq_zero y₂
  have hGP_Ci : (hd.pivotalMat (dual a) 0 0)ᵀ *ₘ (hd.pairCDualInv a 0 0)ᵀ = hd.Ci a 0 0 := by
    have h1 : multiBlockPairC hd.hN hd.hMe (fun a b _ _ ↦ L a b) a 0 0 *ₘ
        (hd.pivotalMat (dual a) 0 0)ᵀ = (hd.pairCDual a 0 0)ᵀ := by
      have hconj := hd.pivotalMat_dual_conj a 0 0
      dsimp only [pivotalMatInv] at hconj
      rw [mul_inv_cancel₀ (hd.hlam 0), one_smul] at hconj
      have hr := congrArg (· *ₘ multiBlockPairC hd.hN hd.hMe (fun a b _ _ ↦ L a b) a 0 0) hconj
      simpa only [Matrix.mul_assoc, hd.hCiC a 0 0, Matrix.mul_one] using hr
    have h2 : multiBlockPairC hd.hN hd.hMe (fun a b _ _ ↦ L a b) a 0 0 *ₘ
        ((hd.pivotalMat (dual a) 0 0)ᵀ *ₘ (hd.pairCDualInv a 0 0)ᵀ) = 1 := by
      rw [← Matrix.mul_assoc, h1, ← Matrix.transpose_mul, hd.pairCDualInv_mul,
        Matrix.transpose_one]
    calc (hd.pivotalMat (dual a) 0 0)ᵀ *ₘ (hd.pairCDualInv a 0 0)ᵀ
        = hd.Ci a 0 0 *ₘ (multiBlockPairC hd.hN hd.hMe (fun a b _ _ ↦ L a b) a 0 0 *ₘ
            ((hd.pivotalMat (dual a) 0 0)ᵀ *ₘ (hd.pairCDualInv a 0 0)ᵀ)) := by
          rw [← Matrix.mul_assoc, hd.hCiC a 0 0, Matrix.one_mul]
      _ = hd.Ci a 0 0 := by rw [h2, Matrix.mul_one]
  rw [Fintype.sum_sigma]; simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (dual a) (fun b _ hb ↦ Finset.sum_eq_zero fun ⟨_, _, _⟩ _ ↦
    Finset.sum_eq_zero fun ⟨_, _, _⟩ _ ↦ by
      simp [coprodCoeff, hd.coprod_weakHopfIntegral, hb]) (by simp)]
  simp only [Fintype.sum_sigma, Fin.sum_univ_one, coprodCoeff, hd.coprod_weakHopfIntegral,
    ↓reduceDIte, mul_inv_cancel₀ (hd.hlam 0), one_mul]
  have hrc : ∀ j₁ j₂ : Fin (m (dual a)),
      hd.rightCoint 0 0 (Y * mbWeakHopfUnit ⟨dual a, ⟨0, 0, j₁⟩, ⟨0, 0, j₂⟩⟩) =
        (hd.γ (dual a))⁻¹ * ∑ k : Fin (m (dual a)),
          hd.pivotalMat (dual a) 0 0 j₂ k * Y (dual a) ⟨0, 0, k⟩ ⟨0, 0, j₁⟩ := fun j₁ j₂ ↦ by
    dsimp only [rightCoint]
    rw [Finset.sum_eq_single (dual a) (fun c _ hc ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by
        simp [Pi.mul_apply, Matrix.mul_apply, mbWeakHopfUnit_apply, Ne.symm hc]) (by simp)]
    simp_rw [hd.canonicalMultiBlockCointegralWeight_eq_pivotalMat, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_eq_single j₂ (fun k₂ _ hk₂ ↦ by
      simp only [Pi.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_one]
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦ by
        simp [mbWeakHopfUnit_apply, Ne.symm hk₂])) (by simp)]
    simp only [Pi.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_one]
    rw [Finset.sum_eq_single j₁ (fun u _ hu ↦ by simp [mbWeakHopfUnit_apply, Ne.symm hu]) (by simp)]
    simp only [mbWeakHopfUnit_apply, ↓reduceIte, mul_one]; ring
  simp_rw [hrc, hd.pairB_eq_smul_pairCDualInv_transpose a 0 0, mul_inv_cancel₀ (hd.hlam 0),
    one_mul, Matrix.smul_apply, smul_eq_mul]
  have hmat : ∀ j₁ k : Fin (m (dual a)),
      (∑ j₂ : Fin (m (dual a)),
        multiBlockPairC hd.hN hd.hMe (fun a b _ _ ↦ L a b) a 0 0 i₁ j₁ *
          (hd.γ (dual a) * (hd.pairCDualInv a 0 0)ᵀ j₂ i₂) *
          ((hd.γ (dual a))⁻¹ * (hd.pivotalMat (dual a) 0 0 j₂ k *
            Y (dual a) ⟨0, 0, k⟩ ⟨0, 0, j₁⟩))) =
      multiBlockPairC hd.hN hd.hMe (fun a b _ _ ↦ L a b) a 0 0 i₁ j₁ *
        Y (dual a) ⟨0, 0, k⟩ ⟨0, 0, j₁⟩ * hd.Ci a 0 0 k i₂ := fun j₁ k ↦ by
    have hCi := congrFun (congrFun hGP_Ci k) i₂
    rw [Matrix.mul_apply] at hCi
    rw [← hCi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    have hγc : hd.γ (dual a) * (hd.γ (dual a))⁻¹ = 1 := mul_inv_cancel₀ (hd.hγ (dual a))
    simp only [Matrix.transpose_apply]
    linear_combination multiBlockPairC hd.hN hd.hMe (fun a b _ _ ↦ L a b) a 0 0 i₁ j₁ *
      (hd.pairCDualInv a 0 0 i₂ j₂ * hd.pivotalMat (dual a) 0 0 j₂ k *
        Y (dual a) ⟨0, 0, k⟩ ⟨0, 0, j₁⟩) * hγc
  simp only [mbWeakHopfDual, antipode, mul_inv_cancel₀ (hd.hlam 0), one_mul]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  have hswap : (∑ j₂ : Fin (m (dual a)),
      multiBlockPairC hd.hN hd.hMe (fun a b _ _ ↦ L a b) a 0 0 i₁ j₁ *
        (hd.γ (dual a) * (hd.pairCDualInv a 0 0)ᵀ j₂ i₂) *
        ((hd.γ (dual a))⁻¹ * ∑ k : Fin (m (dual a)),
          hd.pivotalMat (dual a) 0 0 j₂ k * Y (dual a) ⟨0, 0, k⟩ ⟨0, 0, j₁⟩)) =
      ∑ k : Fin (m (dual a)), ∑ j₂ : Fin (m (dual a)),
        multiBlockPairC hd.hN hd.hMe (fun a b _ _ ↦ L a b) a 0 0 i₁ j₁ *
          (hd.γ (dual a) * (hd.pairCDualInv a 0 0)ᵀ j₂ i₂) *
          ((hd.γ (dual a))⁻¹ * (hd.pivotalMat (dual a) 0 0 j₂ k *
            Y (dual a) ⟨0, 0, k⟩ ⟨0, 0, j₁⟩)) := by
    simp only [Finset.mul_sum]; exact Finset.sum_comm
  rw [hswap]; exact Finset.sum_congr rfl fun k _ ↦ hmat j₁ k

/-- Antipode invariance of the two-sided integral `S(Λ_e) = Λ_e` at `s = 1`. -/
theorem antipode_weakHopfIntegral_single
    (hd : MultiBlockWeakHopfData Nf (singleMBMult m) e dual F (fun a b _ _ ↦ L a b) K) :
    hd.antipode hd.weakHopfIntegral = hd.weakHopfIntegral := by
  funext a; ext ⟨x₁, y₁, i₁⟩ ⟨x₂, y₂, i₂⟩
  obtain rfl := Fin.eq_zero x₁; obtain rfl := Fin.eq_zero y₁
  obtain rfl := Fin.eq_zero x₂; obtain rfl := Fin.eq_zero y₂
  simp only [antipode, weakHopfIntegral, mul_inv_cancel₀ (hd.hlam 0), one_mul]
  rcases eq_or_ne a e with rfl | ha
  · have hme : m a = 1 := by simpa [singleMBMult] using hd.hMe 0 0
    have hdual : dual a = a := hd.hN.dual_unit
    have h0 : ∀ i : Fin (m a), i = ⟨0, by omega⟩ := fun i ↦ Fin.ext (by have := i.isLt; omega)
    have hi1 : i₁ = i₂ := (h0 i₁).trans (h0 i₂).symm
    subst hi1
    simp only [hdual, ↓reduceIte, mul_one]
    have hCC := congrFun (congrFun (hd.hCCi a 0 0) i₁) i₁
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hCC
    rw [← hCC]
    have hmd : m (dual a) = 1 := by rw [hdual, hme]
    have hsum1 : ∀ j₁ : Fin (m (dual a)),
        (∑ j₂ : Fin (m (dual a)),
          multiBlockPairC hd.hN hd.hMe (fun a b _ _ ↦ L a b) a 0 0 i₁ j₁ * hd.Ci a 0 0 j₂ i₁) =
        multiBlockPairC hd.hN hd.hMe (fun a b _ _ ↦ L a b) a 0 0 i₁ j₁ * hd.Ci a 0 0 j₁ i₁ :=
      fun j₁ ↦ by
        rw [Finset.sum_eq_single j₁ (fun j₂ _ hj ↦ absurd
          (Fin.ext (by have h1 := j₁.isLt; have h2 := j₂.isLt; omega)) hj) (by simp)]
    simp only [hsum1]
  · have hda : dual a ≠ e := fun h ↦ ha (by rw [← hd.hN.dual_dual a, h, hd.hN.dual_unit])
    simp [ha, hda]

/-- Exact entrywise identification of `MultiBlockWeakHopfData.coprod` at `s = 1` with
`singleBlockCoprod`. -/
theorem coprod_eq_singleBlockCoprod
    (hd : MultiBlockWeakHopfData Nf (singleMBMult m) e dual F (fun a b _ _ ↦ L a b) K)
    (X : MultiBlockWeakHopfAlg (singleMBMult m)) (a b : Fin r)
    (i₁ i₂ : Fin (m a)) (j₁ j₂ : Fin (m b)) :
    hd.coprod X a b (⟨0, 0, i₁⟩, ⟨0, 0, j₁⟩) (⟨0, 0, i₂⟩, ⟨0, 0, j₂⟩) =
      singleBlockCoprod L (fun a b ↦ K a b 0 0) (mbSingleToAlg X) a b ⟨0, i₁, j₁⟩ ⟨0, i₂, j₂⟩ := by
  simp only [coprod, ↓reduceDIte, singleBlockCoprod, Matrix.mul_apply, singleBlockFusDiag,
    mbSingleToAlg, Fintype.sum_sigma, Fintype.sum_prod_type]
  have h1 : ∀ (c : Fin r) (l₂ : Fin (m c)) (μ : Fin (Nf a b c)),
      (∑ d : Fin r, ∑ l₁ : Fin (m d), ∑ ν : Fin (Nf a b d),
        L a b ⟨0, i₁, j₁⟩ ⟨d, l₁, ν⟩ *
          (if hc : d = c then if ν = hc ▸ μ then X d ⟨0, 0, l₁⟩ ⟨0, 0, hc ▸ l₂⟩ else 0 else 0)) *
        K a b 0 0 ⟨c, l₂, μ⟩ ⟨0, i₂, j₂⟩ =
      ∑ l₁ : Fin (m c),
        L a b ⟨0, i₁, j₁⟩ ⟨c, l₁, μ⟩ * X c ⟨0, 0, l₁⟩ ⟨0, 0, l₂⟩ *
          K a b 0 0 ⟨c, l₂, μ⟩ ⟨0, i₂, j₂⟩ := fun c l₂ μ ↦ by
    rw [Finset.sum_eq_single c (fun d _ hd' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [hd']) (by simp)]
    simp only [↓reduceDIte, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [Finset.sum_eq_single μ (fun ν _ hν ↦ by simp [hν]) (by simp)]
    simp
  simp_rw [h1]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

end MultiBlockWeakHopfData
end MPSTensor.MPOSymmetry
